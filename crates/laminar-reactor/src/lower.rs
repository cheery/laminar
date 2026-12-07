//! Whole-tag `step_tag` lowering to deterministic `LPVM_L` Horn clauses
//! (`specs/002-reactor-ownership.md` §4.3) and executable superdense runtime
//! `EventQueue<V>` (`specs/002-reactor-ownership.md` §3.3).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{CmpOp, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, Span, TypedReg};

use crate::causality::CausalitySchedule;
use crate::model::{
    ActionDecl, ActionNodeId, ActionOrigin, FlattenedHierarchy, InstanceId, PortDirection,
    PortNodeId, PortRef, ReactionBlock, ReactionEnd, ReactionInstance, ReactionNodeId, ReactionOp,
    SpacingPolicy, Tag, TriggerRef, DEFAULT_PHYSICAL_CAPACITY,
};
use crate::ownership::OwnershipSummary;

// ============================================================================
// Superdense Runtime Event Queue (`Q_E`, `specs/002` §3.3 & `specs/007` §4.1–§4.2)
// ============================================================================

/// Result of scheduling an event onto [`EventQueue`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScheduleOutcome<V> {
    /// Event inserted at resolved superdense tag `Tag`.
    Scheduled(Tag),
    /// Newly scheduled payload discarded under [`SpacingPolicy::Drop`].
    Dropped(V),
    /// Existing pending payload at `Tag` overwritten under [`SpacingPolicy::Replace`],
    /// returning the displaced payload.
    Replaced { tag: Tag, displaced: V },
}

/// Non-dropping outcome of pushing an external payload `T` onto a bounded `physical action`
/// (`Tag ⊕ T` linear sum; `specs/002-reactor-ownership.md` §3.3 & `specs/007-host-ffi.md` §4.1).
#[must_use]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PushOutcome<T> {
    /// Accepted into [`EventQueue`] (`Q_E`) at resolved superdense tag `g` (`inl(g)`).
    Scheduled(Tag),
    /// Pending unexecuted tags for this physical action have reached `capacity`;
    /// ownership of `returned` transfers intact back to the host caller (`inr(returned)`).
    Full { capacity: usize, returned: T },
    /// Queue ingress has been sealed for `shutdown`; ownership of `returned`
    /// transfers intact back to the host caller (`inr(returned)`).
    Closed { returned: T },
    /// `Unrestricted` physical action configured with [`SpacingPolicy::Drop`] discarded the arrival
    /// due to a `min_spacing` / same-tag collision (statically unreachable for linear
    /// payloads `¬Unrestricted(T)` by `E-REACTOR-LINEAR-DROP-POLICY`).
    Dropped { conflict_tag: Tag, returned: T },
}

/// Clamps a physical host timestamp `t_phys` to a monotonic superdense floor tag `g_floor`
/// (`specs/007-host-ffi.md` §4.2):
/// - `(0, 1)` when `last_tag.is_none() && has_startup && t_phys == 0` (preserving `Tag::ORIGIN = (0, 0)` for `startup`),
/// - `(t_phys, 0)` when `last_tag.is_none()` otherwise, or when `t_phys > prev.t`,
/// - `(prev.t, prev.m + 1)` when `t_phys <= prev.t` (same-tick burst or clock skew).
pub const fn clamp_physical_floor(t_phys: u64, last_tag: Option<Tag>, has_startup: bool) -> Tag {
    match last_tag {
        None => {
            if has_startup && t_phys == 0 {
                Tag::new(0, 1)
            } else {
                Tag::new(t_phys, 0)
            }
        }
        Some(prev) => {
            if t_phys > prev.t {
                Tag::new(t_phys, 0)
            } else {
                Tag::new(prev.t, prev.m.saturating_add(1))
            }
        }
    }
}

#[derive(Clone, Debug)]
struct ActionRuntimeState {
    origin: ActionOrigin,
    min_delay: u64,
    min_spacing: u64,
    policy: SpacingPolicy,
    capacity: Option<usize>,
    /// Largest tag `g_last(a)` scheduled or fired so far for this action.
    last_tag: Option<Tag>,
}

/// Deterministic superdense logical event queue `Q_E` (`specs/002-reactor-ownership.md` §3.3
/// & `specs/007-host-ffi.md` §4.1–§4.3).
///
/// Enforces `Tag::advance` (`d == 0 => (t, m + 1)`, `d > 0 => (t + d, 0)`), bounded physical
/// ingress backpressure, and deterministic collision/spacing resolution (`Defer`, `Drop`, `Replace`).
#[derive(Clone, Debug)]
pub struct EventQueue<V> {
    actions: BTreeMap<String, ActionRuntimeState>,
    queue: BTreeMap<Tag, BTreeMap<String, V>>,
    closed: bool,
}

impl<V> Default for EventQueue<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> EventQueue<V> {
    /// Creates an empty superdense event queue.
    pub fn new() -> Self {
        Self {
            actions: BTreeMap::new(),
            queue: BTreeMap::new(),
            closed: false,
        }
    }

    /// Registers an action configuration `(origin, min_delay, min_spacing, policy, capacity)` with `Q_E`.
    pub fn register_action(&mut self, name: impl Into<String>, decl: &ActionDecl) {
        self.actions.insert(
            name.into(),
            ActionRuntimeState {
                origin: decl.origin,
                min_delay: decl.min_delay,
                min_spacing: decl.min_spacing,
                policy: decl.policy,
                capacity: decl.effective_capacity(),
                last_tag: None,
            },
        );
    }

    /// Registers all instantiated actions in `hierarchy` using their qualified names.
    pub fn from_hierarchy(hierarchy: &FlattenedHierarchy) -> Self {
        let mut q = Self::new();
        for a in &hierarchy.actions {
            q.register_action(a.qualified_name.clone(), &a.decl);
        }
        q
    }

    /// Seals external physical ingress (`shutdown`); subsequent [`Self::push_physical`] calls
    /// return [`PushOutcome::Closed`] with ownership of the payload intact.
    pub fn close(&mut self) {
        self.closed = true;
    }

    /// Returns `true` iff external physical ingress has been sealed via [`Self::close`]
    /// or [`Self::drain_for_shutdown`].
    pub const fn is_closed(&self) -> bool {
        self.closed
    }

    /// Returns the number of distinct pending tags currently queued for `action`.
    pub fn pending_for_action(&self, action: &str) -> usize {
        self.queue
            .values()
            .filter(|m| m.contains_key(action))
            .count()
    }

    /// Returns the registered effective capacity for `action`, if registered and bounded.
    pub fn action_capacity(&self, action: &str) -> Option<usize> {
        self.actions.get(action).and_then(|st| st.capacity)
    }

    /// Returns the registered [`ActionOrigin`] for `action`, if registered.
    pub fn action_origin(&self, action: &str) -> Option<ActionOrigin> {
        self.actions.get(action).map(|st| st.origin)
    }

    /// Returns the total number of pending events across all future tags.
    pub fn len(&self) -> usize {
        self.queue.values().map(BTreeMap::len).sum()
    }

    /// Returns `true` iff no future events remain queued.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the earliest pending superdense tag without popping it.
    pub fn peek_next_tag(&self) -> Option<Tag> {
        self.queue.keys().next().copied()
    }

    /// Schedules a logical action event from `current_tag` with non-negative `additional_delay`
    /// (`d_eff = d_min + additional_delay`), resolving spacing/tag collisions deterministically
    /// per `specs/002-reactor-ownership.md` §3.3.
    pub fn schedule_logical(
        &mut self,
        action: &str,
        current_tag: Tag,
        additional_delay: u64,
        payload: V,
    ) -> ScheduleOutcome<V> {
        let state = self
            .actions
            .entry(action.to_string())
            .or_insert(ActionRuntimeState {
                origin: ActionOrigin::Logical,
                min_delay: 0,
                min_spacing: 0,
                policy: SpacingPolicy::Defer,
                capacity: None,
                last_tag: None,
            });

        let d_eff = state.min_delay.saturating_add(additional_delay);
        let g_nom = current_tag.advance(d_eff);

        if let Some(g_last) = state.last_tag {
            let spacing_violation =
                state.min_spacing > 0 && g_nom.t < g_last.t.saturating_add(state.min_spacing);
            let tag_collision = g_nom <= g_last;

            if spacing_violation || tag_collision {
                match state.policy {
                    SpacingPolicy::Defer => {
                        let g_act = if spacing_violation {
                            Tag::new(g_last.t.saturating_add(state.min_spacing), 0)
                        } else {
                            Tag::new(g_last.t, g_last.m.saturating_add(1))
                        };
                        state.last_tag = Some(g_act);
                        self.queue
                            .entry(g_act)
                            .or_default()
                            .insert(action.to_string(), payload);
                        return ScheduleOutcome::Scheduled(g_act);
                    }
                    SpacingPolicy::Drop => {
                        return ScheduleOutcome::Dropped(payload);
                    }
                    SpacingPolicy::Replace => {
                        let has_pending = g_last > current_tag
                            && self
                                .queue
                                .get(&g_last)
                                .is_some_and(|s| s.contains_key(action));
                        if has_pending {
                            let displaced = self
                                .queue
                                .get_mut(&g_last)
                                .expect("checked")
                                .insert(action.to_string(), payload)
                                .expect("checked");
                            return ScheduleOutcome::Replaced {
                                tag: g_last,
                                displaced,
                            };
                        }
                        // `g_last <= current_tag` (spacing violation relative to an already-fired tag):
                        // place at next legal metric tag `(g_last.t + s_min, 0)`.
                        let g_act = if spacing_violation {
                            Tag::new(g_last.t.saturating_add(state.min_spacing), 0)
                        } else {
                            Tag::new(current_tag.t, current_tag.m.saturating_add(1))
                        };
                        state.last_tag = Some(g_act);
                        self.queue
                            .entry(g_act)
                            .or_default()
                            .insert(action.to_string(), payload);
                        return ScheduleOutcome::Scheduled(g_act);
                    }
                }
            }
        }

        state.last_tag = Some(g_nom);
        self.queue
            .entry(g_nom)
            .or_default()
            .insert(action.to_string(), payload);
        ScheduleOutcome::Scheduled(g_nom)
    }

    /// Pushes an external host payload onto bounded `physical action` `action` at clamped
    /// floor tag `stamped_tag`, enforcing the action's registered `capacity` (defaulting to
    /// [`DEFAULT_PHYSICAL_CAPACITY`]) and spacing `policy` (`Defer`, `Drop`, `Replace`)
    /// per `specs/007-host-ffi.md` §4.1–§4.2.
    pub fn push_physical(&mut self, action: &str, stamped_tag: Tag, payload: V) -> PushOutcome<V> {
        self.push_physical_inner(action, stamped_tag, None, payload)
    }

    /// Non-dropping bounded ingress push for `physical action`s with an explicit `max_pending`
    /// override (`specs/002` §3.3): returns `Err(payload)` back to the host caller when rejected
    /// (`Full`, `Closed`, or `Dropped`), preventing silent linear resource drops.
    pub fn try_push_physical(
        &mut self,
        action: &str,
        stamped_tag: Tag,
        max_pending: usize,
        payload: V,
    ) -> Result<Tag, V> {
        match self.push_physical_inner(action, stamped_tag, Some(max_pending), payload) {
            PushOutcome::Scheduled(tag) => Ok(tag),
            PushOutcome::Full { returned, .. }
            | PushOutcome::Closed { returned }
            | PushOutcome::Dropped { returned, .. } => Err(returned),
        }
    }

    fn push_physical_inner(
        &mut self,
        action: &str,
        stamped_tag: Tag,
        capacity_override: Option<usize>,
        payload: V,
    ) -> PushOutcome<V> {
        if self.closed {
            return PushOutcome::Closed { returned: payload };
        }

        let (min_delay, min_spacing, policy, reg_cap, g_last_opt) =
            if let Some(st) = self.actions.get(action) {
                (
                    st.min_delay,
                    st.min_spacing,
                    st.policy,
                    st.capacity,
                    st.last_tag,
                )
            } else {
                (
                    0,
                    0,
                    SpacingPolicy::Defer,
                    Some(DEFAULT_PHYSICAL_CAPACITY),
                    None,
                )
            };

        let cap_eff = capacity_override
            .or(reg_cap)
            .unwrap_or(DEFAULT_PHYSICAL_CAPACITY);

        let base_tag = if min_delay > 0 {
            Tag::new(stamped_tag.t.saturating_add(min_delay), 0)
        } else {
            stamped_tag
        };

        let viol_space = g_last_opt.is_some_and(|g_last| {
            min_spacing > 0 && base_tag.t < g_last.t.saturating_add(min_spacing)
        });
        let viol_coll = g_last_opt.is_some_and(|g_last| base_tag <= g_last);
        let has_conflict = viol_space || viol_coll;

        // `specs/007` §4.2: in-place `Replace` on a pending `g_last` does not increase `pending(p)`.
        let replace_in_place = policy == SpacingPolicy::Replace
            && has_conflict
            && g_last_opt.is_some_and(|g_last| {
                self.queue
                    .get(&g_last)
                    .is_some_and(|m| m.contains_key(action))
            });

        let pending_count = self.pending_for_action(action);
        if !replace_in_place && pending_count >= cap_eff {
            return PushOutcome::Full {
                capacity: cap_eff,
                returned: payload,
            };
        }

        if replace_in_place {
            let g_last = g_last_opt.expect("checked Some");
            self.queue
                .get_mut(&g_last)
                .expect("checked pending")
                .insert(action.to_string(), payload);
            return PushOutcome::Scheduled(g_last);
        }

        if has_conflict {
            let g_last = g_last_opt.expect("conflict implies Some(g_last)");
            match policy {
                SpacingPolicy::Defer => {
                    let g_act = if viol_space {
                        Tag::new(g_last.t.saturating_add(min_spacing), 0)
                    } else {
                        Tag::new(g_last.t, g_last.m.saturating_add(1))
                    };
                    self.record_scheduled_physical(action, g_act, payload);
                    return PushOutcome::Scheduled(g_act);
                }
                SpacingPolicy::Drop => {
                    return PushOutcome::Dropped {
                        conflict_tag: g_last,
                        returned: payload,
                    };
                }
                SpacingPolicy::Replace => {
                    // `g_last` already fired: schedule past `min_spacing` / collision.
                    let g_act = if viol_space {
                        std::cmp::max(base_tag, Tag::new(g_last.t.saturating_add(min_spacing), 0))
                    } else {
                        Tag::new(g_last.t, g_last.m.saturating_add(1))
                    };
                    self.record_scheduled_physical(action, g_act, payload);
                    return PushOutcome::Scheduled(g_act);
                }
            }
        }

        self.record_scheduled_physical(action, base_tag, payload);
        PushOutcome::Scheduled(base_tag)
    }

    fn record_scheduled_physical(&mut self, action: &str, g_act: Tag, payload: V) {
        let state = self
            .actions
            .entry(action.to_string())
            .or_insert(ActionRuntimeState {
                origin: ActionOrigin::Physical,
                min_delay: 0,
                min_spacing: 0,
                policy: SpacingPolicy::Defer,
                capacity: Some(DEFAULT_PHYSICAL_CAPACITY),
                last_tag: None,
            });
        state.last_tag = Some(g_act);
        self.queue
            .entry(g_act)
            .or_default()
            .insert(action.to_string(), payload);
    }

    /// Pops the earliest superdense tag `g_next` and all action payloads scheduled at `g_next`.
    pub fn pop_next_tag(&mut self) -> Option<(Tag, BTreeMap<String, V>)> {
        let (tag, events) = self.queue.pop_first()?;
        for act_name in events.keys() {
            if let Some(st) = self.actions.get_mut(act_name) {
                if st.last_tag.is_none_or(|prev| tag > prev) {
                    st.last_tag = Some(tag);
                }
            }
        }
        Some((tag, events))
    }

    /// Seals ingress and drains all remaining queued events in strict `(Tag, action_name)` order
    /// for deterministic shutdown finalization (`OQ-002-1`, `specs/007` §4.3).
    pub fn drain_for_shutdown(&mut self) -> Vec<(Tag, String, V)> {
        self.closed = true;
        let mut drained = Vec::new();
        while let Some((tag, map)) = self.queue.pop_first() {
            for (act, payload) in map {
                drained.push((tag, act, payload));
            }
        }
        drained
    }
}

// ============================================================================
// Whole-Tag `step_tag` Lowering to `LPVM_L` (`specs/002` §4.3)
// ============================================================================

/// Returns the canonical `LPVM_L` type `1 ⊕ A` (`Maybe(A)`) representing port/action presence.
pub fn maybe_type(payload_ty: &PlainType) -> PlainType {
    PlainType::sum(PlainType::unit(), payload_ty.clone())
}

/// Returns the linear runtime action queue capability type `ActQ<A>`.
pub fn actq_type(payload_ty: &PlainType) -> PlainType {
    PlainType::resource(format!("ActQ<{}>", payload_ty))
}

/// Computes collision-free lowered register base identifiers for stateful reactor instances.
pub fn compute_state_bases(hierarchy: &FlattenedHierarchy) -> BTreeMap<InstanceId, String> {
    let mut state_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                *state_name_counts.entry(st.name.as_str()).or_default() += 1;
            }
        }
    }
    let mut state_bases = BTreeMap::new();
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                let base = if state_name_counts.get(st.name.as_str()).copied().unwrap_or(0) <= 1
                    || inst.path.is_empty()
                {
                    sanitize_ident(&st.name)
                } else {
                    format!(
                        "{}_{}",
                        sanitize_ident(&inst.path.join("_")),
                        sanitize_ident(&st.name)
                    )
                };
                state_bases.insert(inst.id, base);
            }
        }
    }
    state_bases
}

/// Computes collision-free lowered register base identifiers for instantiated actions.
pub fn compute_action_bases(hierarchy: &FlattenedHierarchy) -> BTreeMap<ActionNodeId, String> {
    let mut act_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for act in &hierarchy.actions {
        *act_name_counts.entry(act.decl.name.as_str()).or_default() += 1;
    }
    let mut action_bases = BTreeMap::new();
    for act in &hierarchy.actions {
        let inst = &hierarchy.instances[act.owner.0];
        let base = if act_name_counts
            .get(act.decl.name.as_str())
            .copied()
            .unwrap_or(0)
            <= 1
            || inst.path.is_empty()
        {
            sanitize_ident(&act.decl.name)
        } else {
            format!(
                "{}_{}",
                sanitize_ident(&inst.path.join("_")),
                sanitize_ident(&act.decl.name)
            )
        };
        action_bases.insert(act.id, base);
    }
    action_bases
}

/// Lowers a verified `(hierarchy, ownership, schedule)` triple into a deterministic
/// `LPVM_L` module containing:
/// - First-order reaction procedures `react_<name>` for each regular reaction,
/// - Continuation join procedures `join_<k>` across causal tag stages, and
/// - Composite whole-tag Horn procedure `step_tag_<root>`.
pub fn lower_to_lpvm(
    hierarchy: &FlattenedHierarchy,
    ownership: &OwnershipSummary,
    schedule: &CausalitySchedule,
) -> LpvmModule {
    let mut lowerer = TagLowerer::new(hierarchy, ownership, schedule);
    lowerer.lower()
}

struct TagLowerer<'a> {
    hierarchy: &'a FlattenedHierarchy,
    ownership: &'a OwnershipSummary,
    schedule: &'a CausalitySchedule,
    /// Canonical upstream root port for every port (`0`-instruction wire aliasing).
    canonical_port: Vec<PortNodeId>,
    /// Regular reactions (`¬pure_startup ∧ ¬pure_shutdown`) in topological `γ_N` order.
    regular_order: Vec<ReactionNodeId>,
    /// Unique base identifiers for stateful instances.
    state_bases: BTreeMap<InstanceId, String>,
    /// Unique base identifiers for instantiated actions.
    action_bases: BTreeMap<ActionNodeId, String>,
    /// Actions triggered by at least one regular reaction.
    triggered_actions: BTreeSet<ActionNodeId>,
    /// Actions scheduled (`H(n)`) by at least one regular reaction.
    scheduled_actions: BTreeSet<ActionNodeId>,
    /// Whether any regular reaction mixes `Startup` or `Shutdown` in multi-triggers.
    uses_startup_trig: bool,
    uses_shutdown_trig: bool,
    /// Generated `LpvmProc`s (`react_*`, `step_tag_*`, `join_*`).
    procs: Vec<LpvmProc>,
    used_join_names: BTreeSet<String>,
    fresh_counter: usize,
}

#[derive(Clone, Debug)]
struct StageEnv {
    state_regs: BTreeMap<InstanceId, TypedReg>,
    actq_regs: BTreeMap<ActionNodeId, TypedReg>,
    port_regs: BTreeMap<PortNodeId, TypedReg>,
    act_trig_regs: BTreeMap<ActionNodeId, TypedReg>,
    startup_reg: Option<TypedReg>,
    shutdown_reg: Option<TypedReg>,
}

impl<'a> TagLowerer<'a> {
    fn new(
        hierarchy: &'a FlattenedHierarchy,
        ownership: &'a OwnershipSummary,
        schedule: &'a CausalitySchedule,
    ) -> Self {
        let mut canonical_port = Vec::with_capacity(hierarchy.ports.len());
        for pid_idx in 0..hierarchy.ports.len() {
            let mut cur = PortNodeId(pid_idx);
            let mut hops = 0;
            while let Some(&src) = ownership.wire_driver.get(&cur) {
                cur = src;
                hops += 1;
                if hops > hierarchy.ports.len() {
                    break;
                }
            }
            canonical_port.push(cur);
        }

        let regular_order: Vec<ReactionNodeId> = schedule
            .topological_order
            .iter()
            .copied()
            .filter(|&rid| {
                let r = &hierarchy.reactions[rid.0];
                let pure_startup =
                    r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup;
                let pure_shutdown = r.decl.triggers.len() == 1
                    && r.decl.triggers[0].trigger == TriggerRef::Shutdown;
                let carrier_changing = r
                    .decl
                    .state_flow
                    .as_ref()
                    .is_some_and(|f| f.before != f.after);
                !((pure_startup || pure_shutdown) && carrier_changing)
            })
            .collect();

        let state_bases = compute_state_bases(hierarchy);
        let action_bases = compute_action_bases(hierarchy);

        let mut triggered_actions = BTreeSet::new();
        let mut scheduled_actions = BTreeSet::new();
        let mut uses_startup_trig = false;
        let mut uses_shutdown_trig = false;
        for &rid in &regular_order {
            let r = &hierarchy.reactions[rid.0];
            let inst = &hierarchy.instances[r.owner.0];
            for tb in &r.decl.triggers {
                match &tb.trigger {
                    TriggerRef::Action(aname) => {
                        if let Some(&aid) = inst.actions.get(aname) {
                            triggered_actions.insert(aid);
                        }
                    }
                    TriggerRef::Startup => uses_startup_trig = true,
                    TriggerRef::Shutdown => uses_shutdown_trig = true,
                    TriggerRef::Port(_) => {}
                }
            }
            for ab in &r.decl.actions {
                if let Some(&aid) = inst.actions.get(&ab.action) {
                    if hierarchy.actions[aid.0].decl.origin == ActionOrigin::Logical {
                        scheduled_actions.insert(aid);
                    }
                }
            }
        }

        Self {
            hierarchy,
            ownership,
            schedule,
            canonical_port,
            regular_order,
            state_bases,
            action_bases,
            triggered_actions,
            scheduled_actions,
            uses_startup_trig,
            uses_shutdown_trig,
            procs: Vec::new(),
            used_join_names: BTreeSet::new(),
            fresh_counter: 0,
        }
    }

    fn fresh_reg(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        format!("{}_{}", prefix, id)
    }

    fn react_proc_name(&self, rid: ReactionNodeId) -> String {
        let r = &self.hierarchy.reactions[rid.0];
        // Use `react_<decl_name>` when unique across regular reactions, else `react_<qualified>`.
        let same_short = self
            .regular_order
            .iter()
            .filter(|&&other| self.hierarchy.reactions[other.0].decl.name == r.decl.name)
            .count();
        if same_short <= 1 {
            format!("react_{}", sanitize_ident(&r.decl.name))
        } else {
            format!("react_{}", sanitize_ident(&r.qualified_name))
        }
    }

    fn join_proc_name(&mut self, stage_idx: usize) -> String {
        let rid = self.regular_order[stage_idx];
        let r = &self.hierarchy.reactions[rid.0];
        let inst = &self.hierarchy.instances[r.owner.0];
        let suffix = if !inst.path.is_empty() {
            sanitize_ident(&inst.path.join("_"))
        } else {
            sanitize_ident(&r.decl.name)
        };
        let candidate = format!("join_{}", suffix);
        let collides = self.used_join_names.contains(&candidate)
            || self.procs.iter().any(|p| p.name == candidate);
        let chosen = if collides {
            format!("join_{}_{}", stage_idx, suffix)
        } else {
            candidate
        };
        self.used_join_names.insert(chosen.clone());
        chosen
    }

    fn total_writers(&self, canon_pid: PortNodeId) -> usize {
        self.ownership
            .reaction_writers
            .get(&canon_pid)
            .map_or(0, Vec::len)
    }

    fn port_needed_from_stage(&self, canon_pid: PortNodeId, from_stage: usize) -> bool {
        // Needed if wired to a root output port.
        let root_inst = &self.hierarchy.instances[self.hierarchy.root_id.0];
        for &out_pid in root_inst.outputs.values() {
            if self.canonical_port[out_pid.0] == canon_pid {
                return true;
            }
        }
        // Or read (trigger/source) or multi-writer updated by any regular reaction at `>= from_stage`.
        for &rid in &self.regular_order[from_stage..] {
            let r = &self.hierarchy.reactions[rid.0];
            for tb in &r.decl.triggers {
                if let TriggerRef::Port(ref pref) = tb.trigger {
                    if let Some(pid) = self.hierarchy.resolve_port_ref(r.owner, pref) {
                        if self.canonical_port[pid.0] == canon_pid {
                            return true;
                        }
                    }
                }
            }
            for sb in &r.decl.sources {
                if let Some(pid) = self.hierarchy.resolve_port_ref(r.owner, &sb.port) {
                    if self.canonical_port[pid.0] == canon_pid {
                        return true;
                    }
                }
            }
            if self.total_writers(canon_pid) >= 2 {
                for eb in &r.decl.effects {
                    if let Some(pid) = self.hierarchy.resolve_port_ref(r.owner, &eb.port) {
                        if self.canonical_port[pid.0] == canon_pid {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn action_trig_needed_from_stage(&self, aid: ActionNodeId, from_stage: usize) -> bool {
        for &rid in &self.regular_order[from_stage..] {
            let r = &self.hierarchy.reactions[rid.0];
            let inst = &self.hierarchy.instances[r.owner.0];
            for tb in &r.decl.triggers {
                if let TriggerRef::Action(ref aname) = tb.trigger {
                    if inst.actions.get(aname).copied() == Some(aid) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn lower(&mut self) -> LpvmModule {
        // 1. Emit first-order `react_*` procedures for each regular reaction.
        let regular_copy = self.regular_order.clone();
        for rid in regular_copy {
            let proc_ir = self.lower_reaction_proc(rid);
            self.procs.push(proc_ir);
        }

        // 2. Build `step_tag_<root>` head inputs, final outputs, and initial `StageEnv`.
        let mut head_inputs = Vec::new();
        let mut final_outputs = Vec::new();
        let mut env = StageEnv {
            state_regs: BTreeMap::new(),
            actq_regs: BTreeMap::new(),
            port_regs: BTreeMap::new(),
            act_trig_regs: BTreeMap::new(),
            startup_reg: None,
            shutdown_reg: None,
        };
        let mut final_state_outs = BTreeMap::new();
        let mut final_actq_outs = BTreeMap::new();
        let mut final_port_outs = BTreeMap::new();

        for (&inst_id, base) in &self.state_bases {
            let st_ty = self.hierarchy.instances[inst_id.0]
                .state
                .as_ref()
                .expect("state exists")
                .ty
                .clone();
            let in_reg = TypedReg::new(format!("{}_0", base), st_ty.clone());
            let out_reg = TypedReg::new(format!("{}_out", base), st_ty);
            head_inputs.push(in_reg.clone());
            final_outputs.push(out_reg.clone());
            env.state_regs.insert(inst_id, in_reg);
            final_state_outs.insert(inst_id, out_reg);
        }

        if self.uses_startup_trig {
            let reg = TypedReg::new("startup_in", maybe_type(&PlainType::unit()));
            head_inputs.push(reg.clone());
            env.startup_reg = Some(reg);
        }
        if self.uses_shutdown_trig {
            let reg = TypedReg::new("shutdown_in", maybe_type(&PlainType::unit()));
            head_inputs.push(reg.clone());
            env.shutdown_reg = Some(reg);
        }

        for &aid in &self.triggered_actions {
            let base = &self.action_bases[&aid];
            let m_ty = maybe_type(&self.hierarchy.actions[aid.0].decl.payload_ty);
            let in_reg = TypedReg::new(format!("{}_in", base), m_ty);
            head_inputs.push(in_reg.clone());
            env.act_trig_regs.insert(aid, in_reg);
        }

        for &aid in &self.scheduled_actions {
            let base = &self.action_bases[&aid];
            let q_ty = actq_type(&self.hierarchy.actions[aid.0].decl.payload_ty);
            let in_reg = TypedReg::new(format!("actq_{}_0", base), q_ty.clone());
            let out_reg = TypedReg::new(format!("actq_{}_out", base), q_ty);
            head_inputs.push(in_reg.clone());
            final_outputs.push(out_reg.clone());
            env.actq_regs.insert(aid, in_reg);
            final_actq_outs.insert(aid, out_reg);
        }

        let root_inst = &self.hierarchy.instances[self.hierarchy.root_id.0];
        for &in_pid in root_inst.inputs.values() {
            let p = &self.hierarchy.ports[in_pid.0];
            let m_ty = maybe_type(&p.ty);
            let in_reg = TypedReg::new(format!("{}_in", sanitize_ident(&p.name)), m_ty);
            head_inputs.push(in_reg.clone());
            if self.port_needed_from_stage(in_pid, 0) {
                env.port_regs.insert(in_pid, in_reg);
            } else if p.ty.is_linear() {
                // Defensive cleanup (ownership already forbids unconnected linear root inputs).
                env.port_regs.insert(in_pid, in_reg);
            }
        }

        for &out_pid in root_inst.outputs.values() {
            let p = &self.hierarchy.ports[out_pid.0];
            let m_ty = maybe_type(&p.ty);
            let out_reg = TypedReg::new(format!("{}_out", sanitize_ident(&p.name)), m_ty);
            final_outputs.push(out_reg.clone());
            final_port_outs.insert(out_pid, out_reg);
        }

        // Pre-initialize any needed 0-writer or multi-writer (>= 2) canonical ports to `Absent` (`pack_inl`).
        let mut init_goals = Vec::new();
        for p in &self.hierarchy.ports {
            if self.canonical_port[p.id.0] != p.id {
                continue;
            }
            let is_root_in = p.owner == self.hierarchy.root_id && p.direction == PortDirection::Input;
            if is_root_in || !self.port_needed_from_stage(p.id, 0) {
                continue;
            }
            let writers = self.total_writers(p.id);
            if writers == 0 || writers >= 2 {
                let m_ty = maybe_type(&p.ty);
                let init_reg = TypedReg::new(
                    self.fresh_reg(&sanitize_ident(&p.name)),
                    m_ty,
                );
                init_goals.push(LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: init_reg.clone(),
                });
                env.port_regs.insert(p.id, init_reg);
            }
        }

        let step_name = format!("step_tag_{}", sanitize_ident(&self.hierarchy.root_decl_name));
        let root_span = self.hierarchy.instances[self.hierarchy.root_id.0].span.clone();

        // Build stages backwards or forwards (`step_tag` calls `join_1`, `join_1` calls `join_2`, ...).
        let mut join_procs = Vec::new();
        let step_body = self.lower_stage(
            0,
            init_goals,
            env,
            &final_outputs,
            &final_state_outs,
            &final_actq_outs,
            &final_port_outs,
            &mut join_procs,
        );

        let step_proc = LpvmProc::new(step_name, head_inputs, final_outputs, step_body)
            .with_span(root_span);
        self.procs.push(step_proc);
        self.procs.extend(join_procs);

        let _ = self.schedule.max_level;
        LpvmModule {
            procs: std::mem::take(&mut self.procs),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_stage(
        &mut self,
        stage_idx: usize,
        mut prefix_goals: Vec<LpvmGoal>,
        mut env: StageEnv,
        final_outputs: &[TypedReg],
        final_state_outs: &BTreeMap<InstanceId, TypedReg>,
        final_actq_outs: &BTreeMap<ActionNodeId, TypedReg>,
        final_port_outs: &BTreeMap<PortNodeId, TypedReg>,
        join_procs: &mut Vec<LpvmProc>,
    ) -> LpvmBody {
        if stage_idx >= self.regular_order.len() {
            self.bind_final_outputs(
                &mut prefix_goals,
                &env,
                final_state_outs,
                final_actq_outs,
                final_port_outs,
            );
            return LpvmBody::done(prefix_goals);
        }

        let rid = self.regular_order[stage_idx];
        let r = &self.hierarchy.reactions[rid.0];
        let inst = &self.hierarchy.instances[r.owner.0];
        let is_last_stage = stage_idx + 1 == self.regular_order.len();

        // If more stages follow, pre-allocate the `join_{stage_idx+1}` continuation signature
        // based on what will be live entering `stage_idx + 1`.
        let next_join_name = if !is_last_stage {
            Some(self.join_proc_name(stage_idx + 1))
        } else {
            None
        };

        // Inspect all triggers of `r`.
        struct InspectedTrig {
            sum_after: TypedReg,
            payload_ty: PlainType,
            param_reg: Option<String>,
            keep_after_stage: bool,
        }

        let mut tag_regs = Vec::new();
        let mut inspected = Vec::new();

        for tb in &r.decl.triggers {
            match &tb.trigger {
                TriggerRef::Port(pref) => {
                    let pid = self
                        .hierarchy
                        .resolve_port_ref(r.owner, pref)
                        .expect("verified port");
                    let canon = self.canonical_port[pid.0];
                    let p_ty = self.hierarchy.ports[canon.0].ty.clone();
                    let cur_reg = env.port_regs.get(&canon).expect("port reg live").clone();
                    let tag_reg = TypedReg::new(
                        self.fresh_reg(&format!("tag_{}", sanitize_ident(&self.hierarchy.ports[canon.0].name))),
                        PlainType::int(),
                    );
                    let sum_after = TypedReg::new(
                        self.fresh_reg(&sanitize_ident(&self.hierarchy.ports[canon.0].name)),
                        cur_reg.ty.clone(),
                    );
                    prefix_goals.push(LpvmGoal::InspectTag {
                        sum_in: cur_reg.name,
                        tag_out: tag_reg.clone(),
                        sum_out: sum_after.clone(),
                    });
                    let keep = self.port_needed_from_stage(canon, stage_idx + 1);
                    if keep {
                        env.port_regs.insert(canon, sum_after.clone());
                    } else {
                        env.port_regs.remove(&canon);
                    }
                    tag_regs.push(tag_reg);
                    inspected.push(InspectedTrig {
                        sum_after,
                        payload_ty: p_ty,
                        param_reg: tb.param_reg.clone(),
                        keep_after_stage: keep,
                    });
                }
                TriggerRef::Action(aname) => {
                    let aid = inst.actions[aname];
                    let a_ty = self.hierarchy.actions[aid.0].decl.payload_ty.clone();
                    let cur_reg = env.act_trig_regs.get(&aid).expect("action reg live").clone();
                    let tag_reg = TypedReg::new(
                        self.fresh_reg(&format!("tag_{}", sanitize_ident(aname))),
                        PlainType::int(),
                    );
                    let sum_after = TypedReg::new(
                        self.fresh_reg(&sanitize_ident(aname)),
                        cur_reg.ty.clone(),
                    );
                    prefix_goals.push(LpvmGoal::InspectTag {
                        sum_in: cur_reg.name,
                        tag_out: tag_reg.clone(),
                        sum_out: sum_after.clone(),
                    });
                    let keep = self.action_trig_needed_from_stage(aid, stage_idx + 1);
                    if keep {
                        env.act_trig_regs.insert(aid, sum_after.clone());
                    } else {
                        env.act_trig_regs.remove(&aid);
                    }
                    tag_regs.push(tag_reg);
                    inspected.push(InspectedTrig {
                        sum_after,
                        payload_ty: a_ty,
                        param_reg: tb.param_reg.clone(),
                        keep_after_stage: keep,
                    });
                }
                TriggerRef::Startup => {
                    let cur_reg = env.startup_reg.clone().expect("startup reg live");
                    let tag_reg = TypedReg::new(self.fresh_reg("tag_startup"), PlainType::int());
                    let sum_after = TypedReg::new(self.fresh_reg("startup"), cur_reg.ty.clone());
                    prefix_goals.push(LpvmGoal::InspectTag {
                        sum_in: cur_reg.name,
                        tag_out: tag_reg.clone(),
                        sum_out: sum_after.clone(),
                    });
                    let keep = self.regular_order[(stage_idx + 1)..].iter().any(|&nxt| {
                        self.hierarchy.reactions[nxt.0]
                            .decl
                            .triggers
                            .iter()
                            .any(|t| t.trigger == TriggerRef::Startup)
                    });
                    env.startup_reg = keep.then(|| sum_after.clone());
                    tag_regs.push(tag_reg);
                    inspected.push(InspectedTrig {
                        sum_after,
                        payload_ty: PlainType::unit(),
                        param_reg: tb.param_reg.clone(),
                        keep_after_stage: keep,
                    });
                }
                TriggerRef::Shutdown => {
                    let cur_reg = env.shutdown_reg.clone().expect("shutdown reg live");
                    let tag_reg = TypedReg::new(self.fresh_reg("tag_shutdown"), PlainType::int());
                    let sum_after = TypedReg::new(self.fresh_reg("shutdown"), cur_reg.ty.clone());
                    prefix_goals.push(LpvmGoal::InspectTag {
                        sum_in: cur_reg.name,
                        tag_out: tag_reg.clone(),
                        sum_out: sum_after.clone(),
                    });
                    let keep = self.regular_order[(stage_idx + 1)..].iter().any(|&nxt| {
                        self.hierarchy.reactions[nxt.0]
                            .decl
                            .triggers
                            .iter()
                            .any(|t| t.trigger == TriggerRef::Shutdown)
                    });
                    env.shutdown_reg = keep.then(|| sum_after.clone());
                    tag_regs.push(tag_reg);
                    inspected.push(InspectedTrig {
                        sum_after,
                        payload_ty: PlainType::unit(),
                        param_reg: tb.param_reg.clone(),
                        keep_after_stage: keep,
                    });
                }
            }
        }

        let cond_tag = if tag_regs.len() == 1 {
            tag_regs[0].name.clone()
        } else {
            let any_reg = TypedReg::new(self.fresh_reg("any_trig"), PlainType::int());
            prefix_goals.push(LpvmGoal::PrimOp {
                op: "or_int".into(),
                inputs: tag_regs.iter().map(|tr| LpvmVal::Reg(tr.name.clone())).collect(),
                outputs: vec![any_reg.clone()],
            });
            any_reg.name
        };

        // Determine effect canonical ports written by `r` that need registers after `r`.
        let mut single_writer_effects = Vec::new();
        for eb in &r.decl.effects {
            let pid = self
                .hierarchy
                .resolve_port_ref(r.owner, &eb.port)
                .expect("verified effect port");
            let canon = self.canonical_port[pid.0];
            if self.total_writers(canon) == 1 {
                single_writer_effects.push(canon);
            }
        }

        // Build `true` (`Absent` -> reaction `r` skipped) branch.
        let mut true_goals = Vec::new();
        let mut true_env = env.clone();
        for trig in &inspected {
            if trig.payload_ty.is_linear() && !trig.keep_after_stage {
                // `T05`: Explicitly consume linear `1 ⊕ A` on `Absent` path via `unpack_inl(p_1 ; )`!
                true_goals.push(LpvmGoal::UnpackInl {
                    sum_in: trig.sum_after.name.clone(),
                    out: None,
                });
            }
        }
        for &canon in &single_writer_effects {
            let p = &self.hierarchy.ports[canon.0];
            let m_ty = maybe_type(&p.ty);
            let q_reg = TypedReg::new(self.fresh_reg(&sanitize_ident(&p.name)), m_ty);
            true_goals.push(LpvmGoal::PackInl {
                in_val: None,
                sum_out: q_reg.clone(),
            });
            if self.port_needed_from_stage(canon, stage_idx + 1) {
                true_env.port_regs.insert(canon, q_reg);
            } else if p.ty.is_linear() {
                true_goals.push(LpvmGoal::UnpackInl {
                    sum_in: q_reg.name,
                    out: None,
                });
            }
        }

        // Build `false` (`Present` -> reaction `r` executes) branch.
        let mut false_goals = Vec::new();
        let mut false_env = env;
        let mut call_inputs = Vec::new();
        let mut call_outputs = Vec::new();

        // 1. State input/output on `react_r`.
        if let Some(flow) = &r.decl.state_flow {
            if !flow.before.is_unit_erased() {
                let st_in = false_env.state_regs[&r.owner].clone();
                call_inputs.push(LpvmVal::Reg(st_in.name));
            }
            if !flow.after.is_unit_erased() {
                let st_out = if is_last_stage {
                    final_state_outs[&r.owner].clone()
                } else {
                    let s_base = self.state_bases[&r.owner].clone();
                    TypedReg::new(self.fresh_reg(&s_base), flow.after.clone())
                };
                call_outputs.push(st_out.clone());
                false_env.state_regs.insert(r.owner, st_out);
            }
        }

        // 2. Trigger inputs on `react_r`.
        if inspected.len() == 1 {
            let trig = &inspected[0];
            if !trig.payload_ty.is_unit_erased() {
                let val_name = trig
                    .param_reg
                    .as_deref()
                    .map(|s| self.fresh_reg(&sanitize_ident(s)))
                    .unwrap_or_else(|| self.fresh_reg("trig_val"));
                let val_reg = TypedReg::new(val_name, trig.payload_ty.clone());
                false_goals.push(LpvmGoal::UnpackInr {
                    sum_in: trig.sum_after.name.clone(),
                    out: Some(val_reg.clone()),
                });
                call_inputs.push(LpvmVal::Reg(val_reg.name));
            } else if trig.payload_ty.is_linear() {
                false_goals.push(LpvmGoal::UnpackInr {
                    sum_in: trig.sum_after.name.clone(),
                    out: None,
                });
            }
        } else {
            for trig in &inspected {
                call_inputs.push(LpvmVal::Reg(trig.sum_after.name.clone()));
            }
        }

        // 3. Source inputs on `react_r`.
        for sb in &r.decl.sources {
            let pid = self
                .hierarchy
                .resolve_port_ref(r.owner, &sb.port)
                .expect("verified source");
            let canon = self.canonical_port[pid.0];
            let src_reg = false_env.port_regs[&canon].clone();
            call_inputs.push(LpvmVal::Reg(src_reg.name));
            if !self.port_needed_from_stage(canon, stage_idx + 1) {
                false_env.port_regs.remove(&canon);
            }
        }

        // 4. Multi-writer shared effect inputs & all effect outputs on `react_r`.
        for eb in &r.decl.effects {
            let pid = self
                .hierarchy
                .resolve_port_ref(r.owner, &eb.port)
                .expect("verified effect");
            let canon = self.canonical_port[pid.0];
            let p = &self.hierarchy.ports[canon.0];
            if p.ty.is_unrestricted() && self.total_writers(canon) >= 2 {
                let prev_reg = false_env.port_regs[&canon].clone();
                call_inputs.push(LpvmVal::Reg(prev_reg.name));
            }
            let out_reg = if is_last_stage
                && p.owner == self.hierarchy.root_id
                && p.direction == PortDirection::Output
            {
                final_port_outs[&canon].clone()
            } else {
                TypedReg::new(self.fresh_reg(&sanitize_ident(&p.name)), maybe_type(&p.ty))
            };
            call_outputs.push(out_reg.clone());
            if self.port_needed_from_stage(canon, stage_idx + 1)
                || (is_last_stage
                    && p.owner == self.hierarchy.root_id
                    && p.direction == PortDirection::Output)
            {
                false_env.port_regs.insert(canon, out_reg);
            }
        }

        // 5. Action queue inputs & outputs on `react_r`.
        for ab in &r.decl.actions {
            let aid = inst.actions[&ab.action];
            let prev_q = false_env.actq_regs[&aid].clone();
            call_inputs.push(LpvmVal::Reg(prev_q.name));
            let next_q = if is_last_stage {
                final_actq_outs[&aid].clone()
            } else {
                let a_base = format!("actq_{}", self.action_bases[&aid]);
                TypedReg::new(self.fresh_reg(&a_base), prev_q.ty)
            };
            call_outputs.push(next_q.clone());
            false_env.actq_regs.insert(aid, next_q);
        }

        let callee_name = self.react_proc_name(rid);
        false_goals.push(LpvmGoal::Call {
            callee: callee_name,
            inputs: call_inputs,
            outputs: call_outputs,
        });

        // Prune any non-triggered ports in `true_env` / `false_env` no longer needed at `stage_idx + 1`.
        if !is_last_stage {
            true_env
                .port_regs
                .retain(|&canon, _| self.port_needed_from_stage(canon, stage_idx + 1));
            false_env
                .port_regs
                .retain(|&canon, _| self.port_needed_from_stage(canon, stage_idx + 1));
            true_env
                .act_trig_regs
                .retain(|&aid, _| self.action_trig_needed_from_stage(aid, stage_idx + 1));
            false_env
                .act_trig_regs
                .retain(|&aid, _| self.action_trig_needed_from_stage(aid, stage_idx + 1));
        }

        if is_last_stage {
            self.bind_final_outputs(
                &mut true_goals,
                &true_env,
                final_state_outs,
                final_actq_outs,
                final_port_outs,
            );
            self.bind_final_outputs(
                &mut false_goals,
                &false_env,
                final_state_outs,
                final_actq_outs,
                final_port_outs,
            );
            LpvmBody::switch_cmp(
                prefix_goals,
                CmpOp::Eq,
                LpvmVal::Reg(cond_tag),
                LpvmVal::IntLit(0),
                LpvmBody::done(true_goals),
                LpvmBody::done(false_goals),
            )
        } else {
            let j_name = next_join_name.expect("has next join");
            let (join_head_ins, join_env) = self.make_join_signature(&true_env);

            let true_args = Self::collect_env_args(&true_env);
            true_goals.push(LpvmGoal::Call {
                callee: j_name.clone(),
                inputs: true_args,
                outputs: final_outputs.to_vec(),
            });

            let false_args = Self::collect_env_args(&false_env);
            false_goals.push(LpvmGoal::Call {
                callee: j_name.clone(),
                inputs: false_args,
                outputs: final_outputs.to_vec(),
            });

            let next_span = self.hierarchy.reactions[self.regular_order[stage_idx + 1].0]
                .decl
                .span
                .clone();
            let join_body = self.lower_stage(
                stage_idx + 1,
                Vec::new(),
                join_env,
                final_outputs,
                final_state_outs,
                final_actq_outs,
                final_port_outs,
                join_procs,
            );
            join_procs.insert(
                0,
                LpvmProc::new(j_name, join_head_ins, final_outputs.to_vec(), join_body)
                    .with_span(next_span),
            );

            LpvmBody::switch_cmp(
                prefix_goals,
                CmpOp::Eq,
                LpvmVal::Reg(cond_tag),
                LpvmVal::IntLit(0),
                LpvmBody::done(true_goals),
                LpvmBody::done(false_goals),
            )
        }
    }

    fn make_join_signature(&mut self, template: &StageEnv) -> (Vec<TypedReg>, StageEnv) {
        let mut head_ins = Vec::new();
        let mut j_env = StageEnv {
            state_regs: BTreeMap::new(),
            actq_regs: BTreeMap::new(),
            port_regs: BTreeMap::new(),
            act_trig_regs: BTreeMap::new(),
            startup_reg: None,
            shutdown_reg: None,
        };

        for (&inst_id, reg) in &template.state_regs {
            let base = self.state_bases[&inst_id].clone();
            let p_reg = TypedReg::new(self.fresh_reg(&base), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.state_regs.insert(inst_id, p_reg);
        }
        if let Some(reg) = &template.startup_reg {
            let p_reg = TypedReg::new(self.fresh_reg("startup"), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.startup_reg = Some(p_reg);
        }
        if let Some(reg) = &template.shutdown_reg {
            let p_reg = TypedReg::new(self.fresh_reg("shutdown"), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.shutdown_reg = Some(p_reg);
        }
        for (&aid, reg) in &template.act_trig_regs {
            let base = self.action_bases[&aid].clone();
            let p_reg = TypedReg::new(self.fresh_reg(&base), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.act_trig_regs.insert(aid, p_reg);
        }
        for (&aid, reg) in &template.actq_regs {
            let base = format!("actq_{}", self.action_bases[&aid]);
            let p_reg = TypedReg::new(self.fresh_reg(&base), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.actq_regs.insert(aid, p_reg);
        }
        for (&pid, reg) in &template.port_regs {
            let base = sanitize_ident(&self.hierarchy.ports[pid.0].name);
            let p_reg = TypedReg::new(self.fresh_reg(&base), reg.ty.clone());
            head_ins.push(p_reg.clone());
            j_env.port_regs.insert(pid, p_reg);
        }

        (head_ins, j_env)
    }

    fn collect_env_args(env: &StageEnv) -> Vec<LpvmVal> {
        let mut args = Vec::new();
        for reg in env.state_regs.values() {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        if let Some(reg) = &env.startup_reg {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        if let Some(reg) = &env.shutdown_reg {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        for reg in env.act_trig_regs.values() {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        for reg in env.actq_regs.values() {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        for reg in env.port_regs.values() {
            args.push(LpvmVal::Reg(reg.name.clone()));
        }
        args
    }

    fn bind_final_outputs(
        &self,
        goals: &mut Vec<LpvmGoal>,
        env: &StageEnv,
        final_state_outs: &BTreeMap<InstanceId, TypedReg>,
        final_actq_outs: &BTreeMap<ActionNodeId, TypedReg>,
        final_port_outs: &BTreeMap<PortNodeId, TypedReg>,
    ) {
        for (&inst_id, out_reg) in final_state_outs {
            let cur = &env.state_regs[&inst_id];
            if cur.name != out_reg.name {
                emit_bind_val(goals, LpvmVal::Reg(cur.name.clone()), out_reg.clone());
            }
        }
        for (&aid, out_reg) in final_actq_outs {
            let cur = &env.actq_regs[&aid];
            if cur.name != out_reg.name {
                emit_bind_val(goals, LpvmVal::Reg(cur.name.clone()), out_reg.clone());
            }
        }
        for (&out_pid, out_reg) in final_port_outs {
            let canon = self.canonical_port[out_pid.0];
            if let Some(cur) = env.port_regs.get(&canon) {
                if cur.name != out_reg.name {
                    emit_bind_val(goals, LpvmVal::Reg(cur.name.clone()), out_reg.clone());
                }
            } else {
                goals.push(LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: out_reg.clone(),
                });
            }
        }
    }

    fn lower_reaction_proc(&mut self, rid: ReactionNodeId) -> LpvmProc {
        let r = &self.hierarchy.reactions[rid.0];
        let inst = &self.hierarchy.instances[r.owner.0];
        let proc_name = self.react_proc_name(rid);

        let mut inputs = Vec::new();
        let mut outputs = Vec::new();

        let mut cur_state: Option<LpvmVal> = None;
        let mut state_out_reg: Option<TypedReg> = None;

        if let Some(flow) = &r.decl.state_flow {
            let st_base = self
                .state_bases
                .get(&r.owner)
                .cloned()
                .unwrap_or_else(|| "state".to_string());
            if !flow.before.is_unit_erased() {
                let s_in_name = r
                    .decl
                    .body
                    .state_in_reg
                    .clone()
                    .unwrap_or_else(|| format!("{}_0", st_base));
                inputs.push(TypedReg::new(s_in_name.clone(), flow.before.clone()));
                cur_state = Some(LpvmVal::Reg(s_in_name));
            }
            if !flow.after.is_unit_erased() {
                let s_out = TypedReg::new(format!("{}_out", st_base), flow.after.clone());
                outputs.push(s_out.clone());
                state_out_reg = Some(s_out);
            }
        }

        if r.decl.triggers.len() == 1 {
            let tb = &r.decl.triggers[0];
            let p_ty = self.trigger_payload_ty(r, &tb.trigger);
            if !p_ty.is_unit_erased() {
                let reg_name = tb
                    .param_reg
                    .clone()
                    .unwrap_or_else(|| "trig_0".to_string());
                inputs.push(TypedReg::new(reg_name, p_ty));
            }
        } else {
            for (idx, tb) in r.decl.triggers.iter().enumerate() {
                let p_ty = self.trigger_payload_ty(r, &tb.trigger);
                let reg_name = tb
                    .param_reg
                    .clone()
                    .unwrap_or_else(|| format!("trig_{}", idx));
                inputs.push(TypedReg::new(reg_name, maybe_type(&p_ty)));
            }
        }

        for sb in &r.decl.sources {
            let pid = self
                .hierarchy
                .resolve_port_ref(r.owner, &sb.port)
                .expect("verified source");
            let p_ty = &self.hierarchy.ports[pid.0].ty;
            inputs.push(TypedReg::new(sb.param_reg.clone(), maybe_type(p_ty)));
        }

        let mut effect_in_regs: BTreeMap<PortRef, String> = BTreeMap::new();
        let mut effect_out_regs: Vec<(PortRef, TypedReg)> = Vec::new();
        for eb in &r.decl.effects {
            let pid = self
                .hierarchy
                .resolve_port_ref(r.owner, &eb.port)
                .expect("verified effect");
            let canon = self.canonical_port[pid.0];
            let p = &self.hierarchy.ports[canon.0];
            let m_ty = maybe_type(&p.ty);
            if p.ty.is_unrestricted() && self.total_writers(canon) >= 2 {
                let in_name = format!("{}_in", sanitize_ident(&eb.port.to_string()));
                inputs.push(TypedReg::new(in_name.clone(), m_ty.clone()));
                effect_in_regs.insert(eb.port.clone(), in_name);
            }
            let out_name = format!("{}_out", sanitize_ident(&eb.port.to_string()));
            let out_reg = TypedReg::new(out_name, m_ty);
            outputs.push(out_reg.clone());
            effect_out_regs.push((eb.port.clone(), out_reg));
        }

        let mut cur_actqs: BTreeMap<String, String> = BTreeMap::new();
        let mut actq_out_regs: Vec<(String, TypedReg)> = Vec::new();
        for ab in &r.decl.actions {
            let aid = inst.actions[&ab.action];
            let q_ty = actq_type(&self.hierarchy.actions[aid.0].decl.payload_ty);
            let in_name = format!("actq_{}_in", sanitize_ident(&ab.action));
            let out_name = format!("actq_{}_out", sanitize_ident(&ab.action));
            inputs.push(TypedReg::new(in_name.clone(), q_ty.clone()));
            let out_reg = TypedReg::new(out_name, q_ty);
            outputs.push(out_reg.clone());
            cur_actqs.insert(ab.action.clone(), in_name);
            actq_out_regs.push((ab.action.clone(), out_reg));
        }

        let body = self.lower_reaction_block(
            r,
            &r.decl.body.block,
            cur_state,
            effect_in_regs.clone(),
            cur_actqs,
            &state_out_reg,
            &effect_in_regs,
            &effect_out_regs,
            &actq_out_regs,
        );

        LpvmProc::new(proc_name, inputs, outputs, body).with_span(r.decl.span.clone())
    }

    fn trigger_payload_ty(&self, r: &ReactionInstance, trig: &TriggerRef) -> PlainType {
        match trig {
            TriggerRef::Startup | TriggerRef::Shutdown => PlainType::unit(),
            TriggerRef::Port(pref) => {
                let pid = self
                    .hierarchy
                    .resolve_port_ref(r.owner, pref)
                    .expect("verified trigger port");
                self.hierarchy.ports[pid.0].ty.clone()
            }
            TriggerRef::Action(aname) => {
                let inst = &self.hierarchy.instances[r.owner.0];
                let aid = inst.actions[aname];
                self.hierarchy.actions[aid.0].decl.payload_ty.clone()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_reaction_block(
        &mut self,
        r: &ReactionInstance,
        block: &ReactionBlock,
        mut cur_state: Option<LpvmVal>,
        mut cur_effects: BTreeMap<PortRef, String>,
        mut cur_actqs: BTreeMap<String, String>,
        state_out_reg: &Option<TypedReg>,
        effect_in_regs: &BTreeMap<PortRef, String>,
        effect_out_regs: &[(PortRef, TypedReg)],
        actq_out_regs: &[(String, TypedReg)],
    ) -> LpvmBody {
        let inst = &self.hierarchy.instances[r.owner.0];
        let mut goals = Vec::new();

        for op in &block.ops {
            match op {
                ReactionOp::PrimOp {
                    op,
                    inputs,
                    outputs,
                    ..
                } => {
                    goals.push(LpvmGoal::PrimOp {
                        op: op.clone(),
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                    });
                }
                ReactionOp::CallStepProc {
                    callee,
                    inputs,
                    outputs,
                    ..
                } => {
                    goals.push(LpvmGoal::Call {
                        callee: callee.clone(),
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                    });
                }
                ReactionOp::InspectTag {
                    sum_in,
                    tag_out,
                    sum_out,
                    ..
                } => {
                    goals.push(LpvmGoal::InspectTag {
                        sum_in: sum_in.clone(),
                        tag_out: tag_out.clone(),
                        sum_out: sum_out.clone(),
                    });
                }
                ReactionOp::UnpackInl { sum_in, out, .. } => {
                    goals.push(LpvmGoal::UnpackInl {
                        sum_in: sum_in.clone(),
                        out: out.clone(),
                    });
                }
                ReactionOp::UnpackInr { sum_in, out, .. } => {
                    goals.push(LpvmGoal::UnpackInr {
                        sum_in: sum_in.clone(),
                        out: out.clone(),
                    });
                }
                ReactionOp::WriteState { val, .. } => {
                    cur_state = Some(val.clone());
                }
                ReactionOp::SendPort { port, val, .. }
                | ReactionOp::SetSharedPort { port, val, .. } => {
                    let pid = self
                        .hierarchy
                        .resolve_port_ref(r.owner, port)
                        .expect("verified effect port");
                    let p_ty = &self.hierarchy.ports[pid.0].ty;
                    let tmp_name = self.fresh_reg(&sanitize_ident(&port.to_string()));
                    let in_val = if p_ty.is_unit_erased() {
                        None
                    } else {
                        val.clone()
                    };
                    goals.push(LpvmGoal::PackInr {
                        in_val,
                        sum_out: TypedReg::new(tmp_name.clone(), maybe_type(p_ty)),
                    });
                    cur_effects.insert(port.clone(), tmp_name);
                }
                ReactionOp::OmitPort { port, .. } => {
                    let pid = self
                        .hierarchy
                        .resolve_port_ref(r.owner, port)
                        .expect("verified effect port");
                    let p_ty = &self.hierarchy.ports[pid.0].ty;
                    let tmp_name = self.fresh_reg(&sanitize_ident(&port.to_string()));
                    goals.push(LpvmGoal::PackInl {
                        in_val: None,
                        sum_out: TypedReg::new(tmp_name.clone(), maybe_type(p_ty)),
                    });
                    cur_effects.insert(port.clone(), tmp_name);
                }
                ReactionOp::ScheduleAction {
                    action,
                    delay,
                    payload,
                    ..
                } => {
                    let aid = inst.actions[action];
                    let act_decl = &self.hierarchy.actions[aid.0].decl;
                    let prev_q = cur_actqs[action].clone();
                    let next_q = self.fresh_reg(&format!("actq_{}", sanitize_ident(action)));
                    let mut op_ins = vec![LpvmVal::Reg(prev_q), delay.clone()];
                    if !act_decl.payload_ty.is_unit_erased() {
                        if let Some(v) = payload {
                            op_ins.push(v.clone());
                        }
                    }
                    goals.push(LpvmGoal::PrimOp {
                        op: format!("schedule_{}", sanitize_ident(action)),
                        inputs: op_ins,
                        outputs: vec![TypedReg::new(
                            next_q.clone(),
                            actq_type(&act_decl.payload_ty),
                        )],
                    });
                    cur_actqs.insert(action.clone(), next_q);
                }
                ReactionOp::AccessSymbol { .. } | ReactionOp::CaptureInClosure { .. } => {}
            }
        }

        match &block.end {
            ReactionEnd::Done => {
                // Bind state output.
                if let Some(st_out) = state_out_reg {
                    match &cur_state {
                        Some(LpvmVal::Reg(cur_name)) => {
                            if cur_name != &st_out.name
                                && !try_rename_local_def(&mut goals, cur_name, &st_out.name)
                            {
                                emit_bind_val(
                                    &mut goals,
                                    LpvmVal::Reg(cur_name.clone()),
                                    st_out.clone(),
                                );
                            }
                        }
                        Some(lit) => {
                            emit_bind_val(&mut goals, lit.clone(), st_out.clone());
                        }
                        None => {}
                    }
                }

                // Bind effect outputs.
                let _ = effect_in_regs;
                for (port, eff_out) in effect_out_regs {
                    if let Some(cur_name) = cur_effects.get(port) {
                        if cur_name != &eff_out.name
                            && !try_rename_local_def(&mut goals, cur_name, &eff_out.name)
                        {
                            emit_bind_val(
                                &mut goals,
                                LpvmVal::Reg(cur_name.clone()),
                                eff_out.clone(),
                            );
                        }
                    } else {
                        // Single-writer `OutShare` untouched on this branch -> `Absent` (`pack_inl`).
                        goals.push(LpvmGoal::PackInl {
                            in_val: None,
                            sum_out: eff_out.clone(),
                        });
                    }
                }

                // Bind action queue outputs.
                for (act, q_out) in actq_out_regs {
                    let cur_name = &cur_actqs[act];
                    if cur_name != &q_out.name
                        && !try_rename_local_def(&mut goals, cur_name, &q_out.name)
                    {
                        emit_bind_val(&mut goals, LpvmVal::Reg(cur_name.clone()), q_out.clone());
                    }
                }

                LpvmBody::done(goals)
            }
            ReactionEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true,
                on_false,
                ..
            } => {
                let true_body = self.lower_reaction_block(
                    r,
                    on_true,
                    cur_state.clone(),
                    cur_effects.clone(),
                    cur_actqs.clone(),
                    state_out_reg,
                    effect_in_regs,
                    effect_out_regs,
                    actq_out_regs,
                );
                let false_body = self.lower_reaction_block(
                    r,
                    on_false,
                    cur_state,
                    cur_effects,
                    cur_actqs,
                    state_out_reg,
                    effect_in_regs,
                    effect_out_regs,
                    actq_out_regs,
                );
                LpvmBody::switch_cmp(goals, *op, lhs.clone(), rhs.clone(), true_body, false_body)
            }
        }
    }
}

fn emit_bind_val(goals: &mut Vec<LpvmGoal>, src: LpvmVal, dst: TypedReg) {
    let op = match &dst.ty {
        p if *p == PlainType::int() => "copy_int",
        p if *p == PlainType::bool_ty() => "copy_bool",
        _ => "move_val",
    };
    goals.push(LpvmGoal::PrimOp {
        op: op.into(),
        inputs: vec![src],
        outputs: vec![dst],
    });
}

/// If `old_name` was defined as an output of a goal in `goals` and never read by any
/// subsequent goal in `goals`, renames that definition directly to `new_name` in-place
/// (avoiding an administrative copy/move goal).
fn try_rename_local_def(goals: &mut [LpvmGoal], old_name: &str, new_name: &str) -> bool {
    let mut def_idx = None;
    for (idx, g) in goals.iter().enumerate() {
        if g.defined_regs().iter().any(|r| r.name == old_name) {
            def_idx = Some(idx);
            break;
        }
    }
    let Some(d_idx) = def_idx else {
        return false;
    };
    for g in &goals[(d_idx + 1)..] {
        if g.input_regs().contains(&old_name) {
            return false;
        }
    }

    match &mut goals[d_idx] {
        LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
            for r in outputs {
                if r.name == old_name {
                    r.name = new_name.to_string();
                }
            }
        }
        LpvmGoal::InspectTag {
            tag_out, sum_out, ..
        } => {
            if tag_out.name == old_name {
                tag_out.name = new_name.to_string();
            }
            if sum_out.name == old_name {
                sum_out.name = new_name.to_string();
            }
        }
        LpvmGoal::UnpackInl { out: Some(r), .. } | LpvmGoal::UnpackInr { out: Some(r), .. } => {
            if r.name == old_name {
                r.name = new_name.to_string();
            }
        }
        LpvmGoal::PackInl { sum_out, .. } | LpvmGoal::PackInr { sum_out, .. } => {
            if sum_out.name == old_name {
                sum_out.name = new_name.to_string();
            }
        }
        LpvmGoal::PackPair { pair_out, .. } => {
            if pair_out.name == old_name {
                pair_out.name = new_name.to_string();
            }
        }
        LpvmGoal::UnpackPair {
            left_out,
            right_out,
            ..
        } => {
            if left_out.name == old_name {
                left_out.name = new_name.to_string();
            }
            if right_out.name == old_name {
                right_out.name = new_name.to_string();
            }
        }
        LpvmGoal::AssertCmp { .. }
        | LpvmGoal::UnpackInl { out: None, .. }
        | LpvmGoal::UnpackInr { out: None, .. } => return false,
    }
    true
}

fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

/// Convenience helper for synthetic spans in lowered artifacts when needed.
#[allow(dead_code)]
fn synthetic_proc_span(name: &str) -> Span {
    Span::synthetic(name.to_string())
}
