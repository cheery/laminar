//! Deterministic `LPVM_L` procedure runner and multi-tag superdense `ReactorSim`
//! execution engine (`specs/001-flow-to-lpvm.md` §2 & `specs/002-reactor-ownership.md` §3–§4).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use laminar_core::{PlainType, ScalarType};
use laminar_lpvm::{eval_proc, EvalError, ExecTrace, RtVal, ZipVal};
use laminar_reactor::{
    ActionNodeId, EventQueue, InstanceId, PortNodeId, ScheduleOutcome, Tag, TriggerRef,
    VerifiedReactorModule,
};

use crate::pipeline::CompiledArtifact;

/// Default intra-procedure goal/guard step budget per invocation or tag.
pub const DEFAULT_STEP_BUDGET: usize = 10_000;

/// Default maximum superdense tag steps per simulation run (`T03` Zeno guard).
pub const DEFAULT_MAX_TAG_STEPS: usize = 1_024;

/// Evaluates `entry(args)` deterministically in `artifact.lpvm` with zero
/// backtracking, bounded by `step_budget` goal/guard steps.
pub fn run_proc(
    artifact: &CompiledArtifact,
    entry: &str,
    args: Vec<RtVal>,
    step_budget: usize,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    eval_proc(&artifact.lpvm, entry, args, step_budget)
}

/// Constructs an `Absent` port stimulus (`inl(()) : 1 ⊕ A`).
pub const fn port_absent() -> RtVal {
    RtVal::Inl(None)
}

/// Constructs a `Present` unit-typed port stimulus (`inr(()) : 1 ⊕ 1`).
pub const fn port_present_unit() -> RtVal {
    RtVal::Inr(None)
}

/// Constructs a `Present` payload-carrying port stimulus (`inr(val) : 1 ⊕ A`).
pub fn port_present(payload: RtVal) -> RtVal {
    RtVal::Inr(Some(Box::new(payload)))
}

/// Runtime error returned by [`ReactorSim`] when a simulation configuration or
/// superdense execution invariant fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReactorSimError {
    /// `CompiledArtifact` was compiled without `ProgramUnit::reactors`.
    MissingReactorArtifact,
    /// Initial `state` vector length does not match stateful reactor instances.
    StateArityMismatch { expected: usize, actual: usize },
    /// External root-input vector length at `tag` does not match root input ports.
    RootInputArityMismatch {
        tag: Tag,
        expected: usize,
        actual: usize,
    },
    /// Attempted to step at `attempted <= previous`, violating strict superdense
    /// logical time monotonicity `(t_0, m_0) < (t_1, m_1) < ...`.
    NonMonotonicTag { previous: Tag, attempted: Tag },
    /// Exceeded `max_tag_steps` (guards against Zeno `delay = 0` microstep loops, `T03`).
    TagBudgetExceeded { max_tag_steps: usize },
    /// Underlying `LPVM_L` evaluation fault during `step_tag_<root>`.
    Eval { tag: Tag, source: EvalError },
    /// Malformed scheduled action accumulator returned from `step_tag_<root>`.
    MalformedActionSchedule { tag: Tag, detail: String },
}

impl fmt::Display for ReactorSimError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingReactorArtifact => {
                f.write_str("compiled artifact does not contain a `VerifiedReactorModule`")
            }
            Self::StateArityMismatch { expected, actual } => write!(
                f,
                "reactor initial state arity mismatch: expected {expected} stateful values, got {actual}"
            ),
            Self::RootInputArityMismatch {
                tag,
                expected,
                actual,
            } => write!(
                f,
                "root input port arity mismatch at tag {tag}: expected {expected} values, got {actual}"
            ),
            Self::NonMonotonicTag {
                previous,
                attempted,
            } => write!(
                f,
                "non-monotonic superdense tag progression: {attempted} is not strictly greater than previous tag {previous}"
            ),
            Self::TagBudgetExceeded { max_tag_steps } => write!(
                f,
                "simulation exceeded maximum tag budget of {max_tag_steps} superdense steps (`T03` Zeno microstep guard)"
            ),
            Self::Eval { tag, source } => {
                write!(f, "`LPVM_L` evaluation error at tag {tag}: {source}")
            }
            Self::MalformedActionSchedule { tag, detail } => {
                write!(f, "malformed action schedule at tag {tag}: {detail}")
            }
        }
    }
}

impl std::error::Error for ReactorSimError {}

/// Post-tag snapshot recorded after executing a single superdense tag `g = (t, m)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TagStepRecord {
    /// Superdense tag `g = (t, m)` executed.
    pub tag: Tag,
    /// Persistent reactor states immediately after completing tag `g`.
    pub state_after: Vec<RtVal>,
    /// Root output port `1 ⊕ A` values emitted during tag `g`.
    pub root_outputs: Vec<RtVal>,
    /// Dynamic `LPVM_L` step count, branch trace, and linear resource ledger for tag `g`.
    pub exec_trace: ExecTrace,
}

/// Complete trace of a multi-tag [`ReactorSim::run_timed`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorSimTrace {
    /// Ordered sequence of executed superdense tag snapshots (`g_0 < g_1 < ...`).
    pub steps: Vec<TagStepRecord>,
    /// Final persistent reactor state vector after the last executed tag.
    pub final_state: Vec<RtVal>,
}

impl ReactorSimTrace {
    /// Returns `(tag, state_after)` pairs in strict monotonic tag order.
    pub fn state_history(&self) -> Vec<(Tag, Vec<RtVal>)> {
        self.steps
            .iter()
            .map(|s| (s.tag, s.state_after.clone()))
            .collect()
    }
}

#[derive(Clone, Debug)]
struct StepTagAbi {
    step_proc_name: String,
    stateful_instances: Vec<InstanceId>,
    uses_startup_trig: bool,
    uses_shutdown_trig: bool,
    triggered_actions: Vec<ActionNodeId>,
    scheduled_actions: Vec<ActionNodeId>,
    root_inputs: Vec<PortNodeId>,
    root_outputs: Vec<PortNodeId>,
}

impl StepTagAbi {
    fn from_verified(verified: &VerifiedReactorModule, step_proc_name: String) -> Self {
        let hierarchy = &verified.hierarchy;
        let regular_order: Vec<_> = verified
            .schedule
            .topological_order
            .iter()
            .copied()
            .filter(|&rid| {
                let r = &hierarchy.reactions[rid.0];
                let pure_startup = r.decl.triggers.len() == 1
                    && r.decl.triggers[0].trigger == TriggerRef::Startup;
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

        let mut stateful_instances = Vec::new();
        for inst in &hierarchy.instances {
            if let Some(st) = &inst.state {
                if !st.ty.is_unit_erased() {
                    stateful_instances.push(inst.id);
                }
            }
        }

        let mut trig_acts = BTreeSet::new();
        let mut sched_acts = BTreeSet::new();
        let mut uses_startup_trig = false;
        let mut uses_shutdown_trig = false;

        for &rid in &regular_order {
            let r = &hierarchy.reactions[rid.0];
            let inst = &hierarchy.instances[r.owner.0];
            for tb in &r.decl.triggers {
                match &tb.trigger {
                    TriggerRef::Action(aname) => {
                        if let Some(&aid) = inst.actions.get(aname) {
                            trig_acts.insert(aid);
                        }
                    }
                    TriggerRef::Startup => uses_startup_trig = true,
                    TriggerRef::Shutdown => uses_shutdown_trig = true,
                    TriggerRef::Port(_) => {}
                }
            }
            for ab in &r.decl.actions {
                if let Some(&aid) = inst.actions.get(&ab.action) {
                    sched_acts.insert(aid);
                }
            }
        }

        let root_inst = &hierarchy.instances[hierarchy.root_id.0];
        let root_inputs = root_inst.inputs.values().copied().collect();
        let root_outputs = root_inst.outputs.values().copied().collect();

        Self {
            step_proc_name,
            stateful_instances,
            uses_startup_trig,
            uses_shutdown_trig,
            triggered_actions: trig_acts.into_iter().collect(),
            scheduled_actions: sched_acts.into_iter().collect(),
            root_inputs,
            root_outputs,
        }
    }
}

/// Deterministic superdense multi-tag reactor execution driver uniting
/// [`VerifiedReactorModule`], [`EventQueue<RtVal>`], persistent reactor states,
/// and `laminar_lpvm::eval_proc` on `step_tag_<root>`.
#[derive(Clone, Debug)]
pub struct ReactorSim<'a> {
    artifact: &'a CompiledArtifact,
    verified: &'a VerifiedReactorModule,
    abi: StepTagAbi,
    event_queue: EventQueue<RtVal>,
    state: Vec<RtVal>,
    last_tag: Option<Tag>,
    step_budget_per_tag: usize,
    max_tag_steps: usize,
    next_resource_id: u64,
}

impl<'a> ReactorSim<'a> {
    /// Creates a new deterministic [`ReactorSim`] initialized with `initial_state`.
    pub fn new(
        artifact: &'a CompiledArtifact,
        initial_state: Vec<RtVal>,
        step_budget_per_tag: usize,
    ) -> Result<Self, ReactorSimError> {
        let verified = artifact
            .verified_reactors
            .as_ref()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let step_name = artifact
            .step_proc_name
            .clone()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let abi = StepTagAbi::from_verified(verified, step_name);

        if initial_state.len() != abi.stateful_instances.len() {
            return Err(ReactorSimError::StateArityMismatch {
                expected: abi.stateful_instances.len(),
                actual: initial_state.len(),
            });
        }

        let mut next_resource_id = 1u64;
        for val in &initial_state {
            observe_max_id(val, &mut next_resource_id);
        }

        Ok(Self {
            artifact,
            verified,
            abi,
            event_queue: EventQueue::from_hierarchy(&verified.hierarchy),
            state: initial_state,
            last_tag: None,
            step_budget_per_tag,
            max_tag_steps: DEFAULT_MAX_TAG_STEPS,
            next_resource_id,
        })
    }

    /// Creates a [`ReactorSim`] initializing all default-initialized scalar
    /// states (`Int` -> `0`, `Bool` -> `false`) automatically.
    pub fn with_default_states(
        artifact: &'a CompiledArtifact,
        step_budget_per_tag: usize,
    ) -> Result<Self, ReactorSimError> {
        let verified = artifact
            .verified_reactors
            .as_ref()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let mut defaults = Vec::new();
        for inst in &verified.hierarchy.instances {
            if let Some(st) = &inst.state {
                if !st.ty.is_unit_erased() && st.has_default_init {
                    match st.ty {
                        PlainType::Scalar(ScalarType::Int) => defaults.push(RtVal::Int(0)),
                        PlainType::Scalar(ScalarType::Bool) => defaults.push(RtVal::Bool(false)),
                        _ => {}
                    }
                }
            }
        }
        Self::new(artifact, defaults, step_budget_per_tag)
    }

    /// Overrides the maximum number of superdense tag steps allowed per
    /// [`Self::run_timed`] call (`T03` Zeno microstep bound).
    pub fn with_max_tag_steps(mut self, max_tag_steps: usize) -> Self {
        self.max_tag_steps = max_tag_steps;
        self
    }

    /// Returns a slice of the current persistent reactor states.
    pub fn state(&self) -> &[RtVal] {
        &self.state
    }

    /// Returns the most recently executed superdense [`Tag`], if any.
    pub const fn last_tag(&self) -> Option<Tag> {
        self.last_tag
    }

    /// Returns a shared reference to the superdense [`EventQueue`].
    pub const fn event_queue(&self) -> &EventQueue<RtVal> {
        &self.event_queue
    }

    /// Executes a timed sequence of external input stimuli `(Tag, Vec<RtVal>)`,
    /// interleaving any earlier or simultaneous queued logical action tags in
    /// strict lexicographic `(t, m)` superdense order.
    pub fn run_timed(
        &mut self,
        stimuli: Vec<(Tag, Vec<RtVal>)>,
    ) -> Result<ReactorSimTrace, ReactorSimError> {
        // Validate strict monotonicity of caller-supplied external stimulus tags up front.
        let mut check_prev = self.last_tag;
        for (tag, _) in &stimuli {
            if let Some(prev) = check_prev {
                if *tag <= prev {
                    return Err(ReactorSimError::NonMonotonicTag {
                        previous: prev,
                        attempted: *tag,
                    });
                }
            }
            check_prev = Some(*tag);
        }

        let mut steps = Vec::with_capacity(stimuli.len());

        for (ext_tag, ext_inputs) in stimuli {
            // Drain any pending logical actions strictly earlier than `ext_tag`.
            while let Some(q_tag) = self.event_queue.peek_next_tag() {
                if q_tag >= ext_tag {
                    break;
                }
                if steps.len() >= self.max_tag_steps {
                    return Err(ReactorSimError::TagBudgetExceeded {
                        max_tag_steps: self.max_tag_steps,
                    });
                }
                let (_, popped) = self.event_queue.pop_next_tag().expect("peeked Some");
                let rec = self.execute_single_tag(q_tag, None, popped)?;
                steps.push(rec);
            }

            if steps.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }

            // Merge simultaneous logical actions scheduled for `ext_tag`, if any.
            let simultaneous_actions = if self.event_queue.peek_next_tag() == Some(ext_tag) {
                self.event_queue
                    .pop_next_tag()
                    .map(|(_, m)| m)
                    .unwrap_or_default()
            } else {
                BTreeMap::new()
            };

            let rec = self.execute_single_tag(ext_tag, Some(ext_inputs), simultaneous_actions)?;
            steps.push(rec);
        }

        // Drain any remaining future logical action events scheduled during the run.
        while let Some((q_tag, popped)) = self.event_queue.pop_next_tag() {
            if steps.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }
            let rec = self.execute_single_tag(q_tag, None, popped)?;
            steps.push(rec);
        }

        Ok(ReactorSimTrace {
            steps,
            final_state: self.state.clone(),
        })
    }

    /// Executes a single external stimulus step at `tag` (first stepping any
    /// strictly earlier queued logical action tags is handled by [`Self::run_timed`];
    /// `step_tag` steps directly at `tag` when no earlier event is pending).
    pub fn step_tag(
        &mut self,
        tag: Tag,
        ext_inputs: Vec<RtVal>,
    ) -> Result<TagStepRecord, ReactorSimError> {
        let simultaneous = if self.event_queue.peek_next_tag() == Some(tag) {
            self.event_queue
                .pop_next_tag()
                .map(|(_, m)| m)
                .unwrap_or_default()
        } else {
            BTreeMap::new()
        };
        self.execute_single_tag(tag, Some(ext_inputs), simultaneous)
    }

    fn execute_single_tag(
        &mut self,
        tag: Tag,
        ext_inputs: Option<Vec<RtVal>>,
        mut popped_actions: BTreeMap<String, RtVal>,
    ) -> Result<TagStepRecord, ReactorSimError> {
        if let Some(prev) = self.last_tag {
            if tag <= prev {
                return Err(ReactorSimError::NonMonotonicTag {
                    previous: prev,
                    attempted: tag,
                });
            }
        }

        let normalized_ports = self.normalize_root_inputs(tag, ext_inputs)?;

        let mut args = Vec::new();
        args.extend(self.state.iter().cloned());

        if self.abi.uses_startup_trig {
            let is_origin = self.last_tag.is_none() && tag == Tag::ORIGIN;
            args.push(if is_origin {
                port_present_unit()
            } else {
                port_absent()
            });
        }
        if self.abi.uses_shutdown_trig {
            args.push(port_absent());
        }

        for &aid in &self.abi.triggered_actions {
            let act_inst = &self.verified.hierarchy.actions[aid.0];
            if let Some(payload) = popped_actions.remove(&act_inst.qualified_name) {
                if act_inst.decl.payload_ty.is_unit_erased() {
                    args.push(port_present_unit());
                } else {
                    args.push(port_present(payload));
                }
            } else {
                args.push(port_absent());
            }
        }

        for _ in &self.abi.scheduled_actions {
            args.push(RtVal::List(Vec::new()));
        }

        args.extend(normalized_ports);

        let mut entry_ids = BTreeSet::new();
        for a in &args {
            observe_max_id(a, &mut self.next_resource_id);
            collect_resource_ids(a, &mut entry_ids);
        }

        let (mut outputs, exec_trace) = eval_proc(
            &self.artifact.lpvm,
            &self.abi.step_proc_name,
            args,
            self.step_budget_per_tag,
        )
        .map_err(|source| ReactorSimError::Eval { tag, source })?;

        // Ensure any freshly minted resource IDs cannot collide with pending
        // payloads already buffered inside `self.event_queue`.
        let mut queued_ids = BTreeSet::new();
        self.collect_queued_ids(&mut queued_ids);
        if !queued_ids.is_empty() {
            for out_val in &mut outputs {
                retag_colliding_fresh_ids(
                    out_val,
                    &entry_ids,
                    &queued_ids,
                    &mut self.next_resource_id,
                );
            }
        } else {
            for out_val in &outputs {
                observe_max_id(out_val, &mut self.next_resource_id);
            }
        }

        let n_state = self.abi.stateful_instances.len();
        let n_sched = self.abi.scheduled_actions.len();
        let n_out_ports = self.abi.root_outputs.len();
        debug_assert_eq!(outputs.len(), n_state + n_sched + n_out_ports);

        let mut out_iter = outputs.into_iter();
        let next_state: Vec<RtVal> = out_iter.by_ref().take(n_state).collect();
        let sched_lists: Vec<RtVal> = out_iter.by_ref().take(n_sched).collect();
        let root_outputs: Vec<RtVal> = out_iter.collect();

        // Enqueue any scheduled logical actions in causal FIFO order (`pack_cons` prepends).
        for (&aid, list_val) in self.abi.scheduled_actions.iter().zip(sched_lists) {
            let act_inst = &self.verified.hierarchy.actions[aid.0];
            let RtVal::List(items) = list_val else {
                return Err(ReactorSimError::MalformedActionSchedule {
                    tag,
                    detail: format!(
                        "expected `RtVal::List` for action `{}`, got `{list_val:?}`",
                        act_inst.qualified_name
                    ),
                });
            };

            for item in items.into_iter().rev() {
                let (delay_i64, payload_val) = if act_inst.decl.payload_ty.is_unit_erased() {
                    let RtVal::Int(d) = item else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `Int` delay for unit action `{}`, got `{item:?}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    (d, RtVal::Int(0))
                } else {
                    let RtVal::Pair(d_box, p_box) = item else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `(delay, payload)` pair for action `{}`, got `{item:?}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    let RtVal::Int(d) = *d_box else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `Int` delay in pair for action `{}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    (d, *p_box)
                };

                let delay_u64 = u64::try_from(delay_i64.max(0)).unwrap_or(0);
                let outcome = self.event_queue.schedule_logical(
                    &act_inst.qualified_name,
                    tag,
                    delay_u64,
                    payload_val,
                );
                let _ = matches!(outcome, ScheduleOutcome::Scheduled(_));
            }
        }

        self.state = next_state.clone();
        self.last_tag = Some(tag);

        Ok(TagStepRecord {
            tag,
            state_after: next_state,
            root_outputs,
            exec_trace,
        })
    }

    fn normalize_root_inputs(
        &self,
        tag: Tag,
        ext_inputs: Option<Vec<RtVal>>,
    ) -> Result<Vec<RtVal>, ReactorSimError> {
        let expected = self.abi.root_inputs.len();
        let Some(raw) = ext_inputs else {
            return Ok(vec![port_absent(); expected]);
        };
        if raw.len() != expected {
            return Err(ReactorSimError::RootInputArityMismatch {
                tag,
                expected,
                actual: raw.len(),
            });
        }

        let mut out = Vec::with_capacity(expected);
        for (&pid, val) in self.abi.root_inputs.iter().zip(raw) {
            let port_ty = &self.verified.hierarchy.ports[pid.0].ty;
            let already_maybe = match &val {
                RtVal::Inl(None) => true,
                RtVal::Inr(None) => port_ty.is_unit_erased(),
                RtVal::Inr(Some(_)) => {
                    !port_ty.is_unit_erased()
                        && !matches!(port_ty, PlainType::Sum(l, _) if l.is_unit_erased())
                }
                _ => false,
            };
            if already_maybe {
                out.push(val);
            } else if port_ty.is_unit_erased() {
                out.push(port_present_unit());
            } else {
                out.push(port_present(val));
            }
        }
        Ok(out)
    }

    fn collect_queued_ids(&self, out: &mut BTreeSet<u64>) {
        let mut cloned = self.event_queue.clone();
        for (_, _, val) in cloned.drain_for_shutdown() {
            collect_resource_ids(&val, out);
        }
    }
}

fn observe_max_id(val: &RtVal, next_id: &mut u64) {
    let mut ids = BTreeSet::new();
    collect_resource_ids(val, &mut ids);
    if let Some(&max_seen) = ids.iter().next_back() {
        if max_seen >= *next_id {
            *next_id = max_seen + 1;
        }
    }
}

fn collect_resource_ids(val: &RtVal, out: &mut BTreeSet<u64>) {
    match val {
        RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => {
            out.insert(*id);
        }
        RtVal::Receipt { id, handle_id, .. } => {
            out.insert(*id);
            out.insert(*handle_id);
        }
        RtVal::Pair(a, b) => {
            collect_resource_ids(a, out);
            collect_resource_ids(b, out);
        }
        RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) | RtVal::Shared(v) => {
            collect_resource_ids(v, out);
        }
        RtVal::List(items) => {
            for item in items {
                collect_resource_ids(item, out);
            }
        }
        RtVal::Zipper(z) => collect_zip_ids(z, out),
        RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => {}
    }
}

fn collect_zip_ids(zip: &ZipVal, out: &mut BTreeSet<u64>) {
    match zip {
        ZipVal::Here { tail } => {
            for item in tail {
                collect_resource_ids(item, out);
            }
        }
        ZipVal::Next { head, rest } => {
            collect_resource_ids(head, out);
            collect_zip_ids(rest, out);
        }
    }
}

fn retag_colliding_fresh_ids(
    val: &mut RtVal,
    entry_ids: &BTreeSet<u64>,
    queued_ids: &BTreeSet<u64>,
    next_id: &mut u64,
) {
    match val {
        RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => {
            if !entry_ids.contains(id) && queued_ids.contains(id) {
                *id = *next_id;
                *next_id += 1;
            } else if *id >= *next_id {
                *next_id = *id + 1;
            }
        }
        RtVal::Receipt { id, .. } => {
            if !entry_ids.contains(id) && queued_ids.contains(id) {
                *id = *next_id;
                *next_id += 1;
            } else if *id >= *next_id {
                *next_id = *id + 1;
            }
        }
        RtVal::Pair(a, b) => {
            retag_colliding_fresh_ids(a, entry_ids, queued_ids, next_id);
            retag_colliding_fresh_ids(b, entry_ids, queued_ids, next_id);
        }
        RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) | RtVal::Shared(v) => {
            retag_colliding_fresh_ids(v, entry_ids, queued_ids, next_id);
        }
        RtVal::List(items) => {
            for item in items {
                retag_colliding_fresh_ids(item, entry_ids, queued_ids, next_id);
            }
        }
        RtVal::Zipper(_)
        | RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => {}
    }
}
