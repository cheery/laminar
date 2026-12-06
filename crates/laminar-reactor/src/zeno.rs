//! Zero-delay logical action graph (`G_0`), Tarjan SCC decomposition,
//! lowest-governing-ancestor `decreases` resolution, and forward-closed
//! component cones `C*(C)` (`specs/010-reactor-zeno-bounds.md` §1–§3 & §4.2).

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use laminar_core::{Diagnostic, LinTerm, LpvmVal, PosTerm, Span, VarExpr};

use crate::causality::DepNode;
use crate::model::{
    ActionDecl, ActionNodeId, ActionOrigin, FlattenedHierarchy, InstanceId, PortNodeId,
    ReactionBlock, ReactionEnd, ReactionNodeId, ReactionOp, ReactorInstance, TriggerRef,
};
use crate::ownership::codes;

/// Canonical error code for unproven or unannotated zero-delay microstep loops (`T03`).
pub const ZENO_MICROSTEP_CODE: &str = "E-VERIFY-ZENO-MICROSTEP";

/// Blind-spot note attached to `E-VERIFY-ZENO-MICROSTEP` diagnostics (`specs/010` `NEG-01`).
pub const ZENO_BLIND_SPOT: &str = "Bounds zero-delay logical-action microstep chains at fixed metric timestamp `t` under `verify_horn == true`; `laminar check` skips Stage 4 `Oct_≠` verification, and metric-advancing `min_delay >= 1` loops remain unbounded without `--steps`.";

/// Returns `true` iff `decl` belongs to `A_L^{0,0}` (`origin == Logical`,
/// `min_delay == 0`, and `min_spacing == 0`), implementing the Finiteness & Spacing
/// Bound Lemmas (`specs/010-reactor-zeno-bounds.md` §1.2).
pub fn is_zero_delay_logical_action(decl: &ActionDecl) -> bool {
    decl.origin == ActionOrigin::Logical && decl.min_delay == 0 && decl.min_spacing == 0
}

/// Directed edge `from ->_0 to` in the zero-delay microstep dependency graph `G_0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroDelayEdge {
    pub from: ActionNodeId,
    pub to: ActionNodeId,
    pub trig_reaction: ReactionNodeId,
    pub sched_reaction: ReactionNodeId,
    pub sched_span: Span,
}

/// Strongly connected component of `G_0 = (A_L^{0,0}, E_0)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroDelayScc {
    /// Action nodes belonging to this SCC, sorted deterministically by `ActionNodeId`.
    pub members: Vec<ActionNodeId>,
    /// `true` iff `members.len() >= 2` or the single member has a self-loop `a ->_0 a`.
    pub is_recursive: bool,
    /// Lowest common ancestor reactor instance of `{ a.owner | a ∈ members }`.
    pub lca_instance: InstanceId,
    /// Deepest ancestor along `[lca_instance, parent, ..., root_id]` declaring `decreases`.
    pub governing_ancestor: Option<InstanceId>,
}

/// Lowered reactor ranking variant `V` bound to a recursive SCC (`specs/010` §3.2 & §4.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedZenoVariant {
    pub governing_instance: InstanceId,
    pub raw_variant: VarExpr,
    pub variant_in: VarExpr,
    pub variant_out: VarExpr,
    pub referenced_states: BTreeSet<InstanceId>,
    pub span: Span,
}

/// Static zero-delay microstep dependency analysis over `FlattenedHierarchy`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroDelayAnalysis {
    /// Vertices `A_L^{0,0}` in deterministic `ActionNodeId` order.
    pub zero_delay_actions: Vec<ActionNodeId>,
    /// Directed edges `E_0` in deterministic order.
    pub edges: Vec<ZeroDelayEdge>,
    /// All SCCs of `G_0` in bottom-up Tarjan order.
    pub sccs: Vec<ZeroDelayScc>,
    /// Recursive SCCs requiring a valid `decreases` ranking variant under `verify_horn == true`.
    pub recursive_sccs: Vec<ZeroDelayScc>,
    /// Reflexive-transitive same-tag port-trigger reachability `r_1 ↝* r_2`
    /// (excluding priority-only and non-triggering `sources` edges).
    pub port_trigger_reachable: Vec<BTreeSet<ReactionNodeId>>,
}

impl ZeroDelayAnalysis {
    /// Constructs `G_0 = (A_L^{0,0}, E_0)` and decomposes it via Tarjan's SCC algorithm.
    pub fn analyze(hierarchy: &FlattenedHierarchy) -> Self {
        analyze_zero_delay(hierarchy)
    }

    /// Returns `true` iff `G_0` contains zero recursive SCCs (`Zeno-Acyclic-FastPath`).
    pub fn is_zeno_free_trivially(&self) -> bool {
        self.recursive_sccs.is_empty()
    }

    /// Returns `true` iff at least one recursive SCC lacks a governing `decreases` variant.
    pub fn has_unbounded_cycles(&self) -> bool {
        self.recursive_sccs
            .iter()
            .any(|scc| scc.governing_ancestor.is_none())
    }

    /// Formats a deterministic, human/LLM-clear closed cycle chain for `scc`,
    /// including any intermediate `[effect] -> [wire]* -> [trigger]` port hops when
    /// `trig_reaction != sched_reaction`.
    pub fn format_cycle(&self, hierarchy: &FlattenedHierarchy, scc: &ZeroDelayScc) -> String {
        if scc.members.is_empty() {
            return String::new();
        }
        let member_set: BTreeSet<ActionNodeId> = scc.members.iter().copied().collect();
        let cycle_edges = self.extract_representative_cycle(&member_set, scc.members[0]);
        if cycle_edges.is_empty() {
            return format!(
                "`{}`",
                hierarchy.actions[scc.members[0].0].qualified_name
            );
        }

        let pt_graph = PortTriggerGraph::build(hierarchy);
        let mut parts: Vec<String> = Vec::new();
        parts.push(format!(
            "`{}`",
            format_reaction_label(hierarchy, cycle_edges[0].trig_reaction)
        ));

        for (idx, edge) in cycle_edges.iter().enumerate() {
            if edge.trig_reaction != edge.sched_reaction {
                if let Some(hops) = pt_graph.shortest_path(edge.trig_reaction, edge.sched_reaction)
                {
                    for node in hops.into_iter().skip(1) {
                        match node {
                            DepNode::Port(pid) => {
                                parts.push(format!("`{}`", hierarchy.ports[pid.0].qualified_name));
                            }
                            DepNode::Reaction(rid) => {
                                parts.push(format!("`{}`", format_reaction_label(hierarchy, rid)));
                            }
                        }
                    }
                } else {
                    parts.push(format!(
                        "`{}`",
                        format_reaction_label(hierarchy, edge.sched_reaction)
                    ));
                }
            }

            let to_act = &hierarchy.actions[edge.to.0];
            parts.push(format!(
                "`{}` (`min_delay: {}, min_spacing: {}`)",
                to_act.qualified_name, to_act.decl.min_delay, to_act.decl.min_spacing
            ));

            let next_rx = if idx + 1 < cycle_edges.len() {
                cycle_edges[idx + 1].trig_reaction
            } else {
                cycle_edges[0].trig_reaction
            };
            parts.push(format!("`{}`", format_reaction_label(hierarchy, next_rx)));
        }

        parts.join(" -> ")
    }

    /// Builds the `E-VERIFY-ZENO-MICROSTEP` diagnostic for a recursive SCC lacking a
    /// governing `decreases` variant (`specs/010` `NEG-01`).
    pub fn missing_variant_diagnostic(
        &self,
        hierarchy: &FlattenedHierarchy,
        scc: &ZeroDelayScc,
    ) -> Diagnostic {
        let lca_inst = &hierarchy.instances[scc.lca_instance.0];
        let cycle_str = self.format_cycle(hierarchy, scc);
        let first_act = &hierarchy.actions[scc.members[0].0];
        let first_sched_rx = self
            .edges
            .iter()
            .find(|e| scc.members.contains(&e.from) && scc.members.contains(&e.to))
            .map(|e| &hierarchy.reactions[e.sched_reaction.0]);

        let violation = format!(
            "Zero-delay microstep cycle detected in `G_0({})`: {}, with no governing `decreases` state ranking variant on `{}` or any ancestor reactor.",
            lca_inst.decl_name, cycle_str, lca_inst.decl_name
        );

        let variant_repair = match &lca_inst.state {
            Some(st) => format!(
                "Add a non-negative ranking variant on `{}` (e.g., `decreases {};`)",
                lca_inst.decl_name, st.name
            ),
            None => format!(
                "Add a non-negative `decreases <VarExpr>;` ranking variant on `{}` or an enclosing ancestor reactor",
                lca_inst.decl_name
            ),
        };
        let attr_repair = format!(
            "set `min_delay: 1` or `min_spacing: 1` on `logical action {}` so metric time advances",
            first_act.decl.name
        );
        let sched_repair = if first_sched_rx.is_some() {
            format!(
                "pass an explicit positive integer delay `schedule(~{}, 1, ...)`",
                first_act.decl.name
            )
        } else {
            format!(
                "pass an explicit positive integer delay `>= 1` when scheduling `{}`",
                first_act.decl.name
            )
        };

        Diagnostic::new(ZENO_MICROSTEP_CODE, lca_inst.span.clone(), violation)
            .with_repairs([variant_repair, attr_repair, sched_repair])
            .with_blind_spot(ZENO_BLIND_SPOT)
    }

    /// Computes the forward-closed component cone `C*(C) ⊆ A_L^{0,0}` for `scc`
    /// given the variant's `referenced_states` (`StateVars(V)`, `specs/010` §4.2).
    pub fn compute_sink_cone(
        &self,
        hierarchy: &FlattenedHierarchy,
        scc: &ZeroDelayScc,
        referenced_states: &BTreeSet<InstanceId>,
    ) -> BTreeSet<ActionNodeId> {
        let mut g0_adj: BTreeMap<ActionNodeId, Vec<ActionNodeId>> = BTreeMap::new();
        for edge in &self.edges {
            g0_adj.entry(edge.from).or_default().push(edge.to);
        }

        let reach_g0 = |seeds: &[ActionNodeId]| -> BTreeSet<ActionNodeId> {
            let mut visited = BTreeSet::new();
            let mut queue = VecDeque::new();
            for &seed in seeds {
                if visited.insert(seed) {
                    queue.push_back(seed);
                }
            }
            while let Some(cur) = queue.pop_front() {
                if let Some(nexts) = g0_adj.get(&cur) {
                    for &nxt in nexts {
                        if visited.insert(nxt) {
                            queue.push_back(nxt);
                        }
                    }
                }
            }
            visited
        };

        let mut cone = reach_g0(&scc.members);
        loop {
            let mut changed = false;
            for other in &self.recursive_sccs {
                let other_reach = reach_g0(&other.members);
                if other_reach.is_subset(&cone) {
                    continue;
                }
                let mutates = other_reach
                    .iter()
                    .any(|&b| self.action_mutates_states(hierarchy, b, referenced_states));
                if mutates {
                    cone.extend(other_reach);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        debug_assert!(
            self.edges
                .iter()
                .all(|e| !cone.contains(&e.from) || cone.contains(&e.to)),
            "Sink Closure Property violated: C* is not forward-closed under E_0"
        );

        cone
    }

    fn action_mutates_states(
        &self,
        hierarchy: &FlattenedHierarchy,
        action: ActionNodeId,
        referenced_states: &BTreeSet<InstanceId>,
    ) -> bool {
        if referenced_states.is_empty() {
            return false;
        }
        for r1 in &hierarchy.reactions {
            let inst1 = &hierarchy.instances[r1.owner.0];
            let triggered_by_action = r1.decl.triggers.iter().any(|tb| {
                matches!(
                    &tb.trigger,
                    TriggerRef::Action(aname) if inst1.actions.get(aname).copied() == Some(action)
                )
            });
            if !triggered_by_action {
                continue;
            }
            for &r2_id in &self.port_trigger_reachable[r1.id.0] {
                let r2 = &hierarchy.reactions[r2_id.0];
                if referenced_states.contains(&r2.owner) && r2.decl.state_flow.is_some() {
                    return true;
                }
            }
        }
        false
    }

    fn extract_representative_cycle(
        &self,
        member_set: &BTreeSet<ActionNodeId>,
        start: ActionNodeId,
    ) -> Vec<&ZeroDelayEdge> {
        if member_set.len() == 1 {
            if let Some(self_edge) = self
                .edges
                .iter()
                .filter(|e| e.from == start && e.to == start)
                .min_by_key(|e| (e.trig_reaction, e.sched_reaction))
            {
                return vec![self_edge];
            }
            return Vec::new();
        }

        let mut adj: BTreeMap<ActionNodeId, Vec<&ZeroDelayEdge>> = BTreeMap::new();
        for edge in &self.edges {
            if member_set.contains(&edge.from) && member_set.contains(&edge.to) {
                adj.entry(edge.from).or_default().push(edge);
            }
        }
        for list in adj.values_mut() {
            list.sort_by_key(|e| (e.to, e.trig_reaction, e.sched_reaction));
        }

        let mut parent: BTreeMap<ActionNodeId, &ZeroDelayEdge> = BTreeMap::new();
        let mut queue = VecDeque::new();
        if let Some(out_edges) = adj.get(&start) {
            for &edge in out_edges {
                if edge.to == start {
                    return vec![edge];
                }
                if let Entry::Vacant(vac) = parent.entry(edge.to) {
                    vac.insert(edge);
                    queue.push_back(edge.to);
                }
            }
        }

        let mut closing_edge: Option<&ZeroDelayEdge> = None;
        while let Some(u) = queue.pop_front() {
            if let Some(out_edges) = adj.get(&u) {
                for &edge in out_edges {
                    if edge.to == start {
                        closing_edge = Some(edge);
                        break;
                    }
                    if let Entry::Vacant(vac) = parent.entry(edge.to) {
                        vac.insert(edge);
                        queue.push_back(edge.to);
                    }
                }
            }
            if closing_edge.is_some() {
                break;
            }
        }

        let Some(last) = closing_edge else {
            return Vec::new();
        };
        let mut rev = vec![last];
        let mut cur = last.from;
        while cur != start {
            let edge = parent[&cur];
            rev.push(edge);
            cur = edge.from;
        }
        rev.reverse();
        rev
    }
}

/// Computes the zero-delay microstep dependency graph `G_0` and Tarjan SCCs for `hierarchy`.
pub fn analyze_zero_delay(hierarchy: &FlattenedHierarchy) -> ZeroDelayAnalysis {
    let zero_delay_actions: Vec<ActionNodeId> = hierarchy
        .actions
        .iter()
        .filter(|act| is_zero_delay_logical_action(&act.decl))
        .map(|act| act.id)
        .collect();
    let zero_delay_set: BTreeSet<ActionNodeId> = zero_delay_actions.iter().copied().collect();

    let pt_graph = PortTriggerGraph::build(hierarchy);
    let port_trigger_reachable = pt_graph.compute_all_reaction_reachability();

    // Precompute zero-delay schedules per reaction `r_2`.
    let mut rx_zero_schedules: Vec<Vec<(ActionNodeId, Span)>> =
        vec![Vec::new(); hierarchy.reactions.len()];
    for rx in &hierarchy.reactions {
        let inst = &hierarchy.instances[rx.owner.0];
        let mut found = Vec::new();
        collect_zero_delay_schedules(&rx.decl.body.block, inst, &zero_delay_set, &mut found);
        rx_zero_schedules[rx.id.0] = found;
    }

    // Build edges `E_0`: `a ∈ T(r_1) ∧ r_1 ↝* r_2 ∧ r_2` schedules `b ∈ A_L^{0,0}` with `<= 0` delay.
    let mut edges: Vec<ZeroDelayEdge> = Vec::new();
    let mut seen_edge_keys: BTreeSet<(ActionNodeId, ActionNodeId, ReactionNodeId, ReactionNodeId)> =
        BTreeSet::new();

    for r1 in &hierarchy.reactions {
        let inst1 = &hierarchy.instances[r1.owner.0];
        let mut trig_actions: Vec<ActionNodeId> = Vec::new();
        for tb in &r1.decl.triggers {
            if let TriggerRef::Action(aname) = &tb.trigger {
                if let Some(&aid) = inst1.actions.get(aname) {
                    if zero_delay_set.contains(&aid) {
                        trig_actions.push(aid);
                    }
                }
            }
        }
        if trig_actions.is_empty() {
            continue;
        }

        for &r2_id in &port_trigger_reachable[r1.id.0] {
            for (to_aid, sched_span) in &rx_zero_schedules[r2_id.0] {
                for &from_aid in &trig_actions {
                    let key = (from_aid, *to_aid, r1.id, r2_id);
                    if seen_edge_keys.insert(key) {
                        edges.push(ZeroDelayEdge {
                            from: from_aid,
                            to: *to_aid,
                            trig_reaction: r1.id,
                            sched_reaction: r2_id,
                            sched_span: sched_span.clone(),
                        });
                    }
                }
            }
        }
    }

    edges.sort_by_key(|e| (e.from, e.to, e.trig_reaction, e.sched_reaction));

    // Build dense adjacency over `zero_delay_actions` for Tarjan's SCC decomposition.
    let n = zero_delay_actions.len();
    let mut aid_to_dense: BTreeMap<ActionNodeId, usize> = BTreeMap::new();
    for (idx, &aid) in zero_delay_actions.iter().enumerate() {
        aid_to_dense.insert(aid, idx);
    }

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_edge = vec![false; n];
    for edge in &edges {
        let u = aid_to_dense[&edge.from];
        let v = aid_to_dense[&edge.to];
        if u == v {
            has_self_edge[u] = true;
        }
        adj[u].push(v);
    }
    for list in &mut adj {
        list.sort_unstable();
        list.dedup();
    }

    let raw_sccs = compute_tarjan_sccs(&adj, &has_self_edge);
    let parent_map = build_parent_map(hierarchy);

    let mut sccs = Vec::with_capacity(raw_sccs.len());
    let mut recursive_sccs = Vec::new();
    for (dense_members, is_recursive) in raw_sccs {
        let mut members: Vec<ActionNodeId> = dense_members
            .into_iter()
            .map(|idx| zero_delay_actions[idx])
            .collect();
        members.sort();

        let owners: BTreeSet<InstanceId> = members
            .iter()
            .map(|aid| hierarchy.actions[aid.0].owner)
            .collect();
        let lca_instance = compute_lca_instance(hierarchy, &parent_map, &owners);
        let governing_ancestor = find_governing_ancestor(hierarchy, &parent_map, lca_instance);

        let scc = ZeroDelayScc {
            members,
            is_recursive,
            lca_instance,
            governing_ancestor,
        };
        if scc.is_recursive {
            recursive_sccs.push(scc.clone());
        }
        sccs.push(scc);
    }

    ZeroDelayAnalysis {
        zero_delay_actions,
        edges,
        sccs,
        recursive_sccs,
        port_trigger_reachable,
    }
}

/// Validates `decreases` scopes on every reactor instance in `hierarchy` (`specs/010` §3.2).
pub fn validate_all_decreases_scopes(
    hierarchy: &FlattenedHierarchy,
    state_bases: &BTreeMap<InstanceId, String>,
) -> Result<(), Vec<Diagnostic>> {
    let mut diags = Vec::new();
    for inst in &hierarchy.instances {
        if let Err(d) = resolve_instance_decreases(hierarchy, inst.id, state_bases) {
            diags.extend(d);
        }
    }
    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

/// Resolves the `decreases` variant bound to `scc.governing_ancestor` onto lowered
/// `_0` / `_out` register names and referenced state instances (`specs/010` §3.2).
pub fn resolve_decreases_for_scc(
    hierarchy: &FlattenedHierarchy,
    scc: &ZeroDelayScc,
    state_bases: &BTreeMap<InstanceId, String>,
) -> Result<Option<ResolvedZenoVariant>, Vec<Diagnostic>> {
    let Some(gov_id) = scc.governing_ancestor else {
        return Ok(None);
    };
    resolve_instance_decreases(hierarchy, gov_id, state_bases)
}

fn resolve_instance_decreases(
    hierarchy: &FlattenedHierarchy,
    owner_id: InstanceId,
    state_bases: &BTreeMap<InstanceId, String>,
) -> Result<Option<ResolvedZenoVariant>, Vec<Diagnostic>> {
    let owner = &hierarchy.instances[owner_id.0];
    let Some((raw_variant, span)) = &owner.decreases else {
        return Ok(None);
    };

    let mut diags = Vec::new();
    let mut referenced_states = BTreeSet::new();

    let variant_in = map_var_expr(
        raw_variant,
        "_0",
        hierarchy,
        owner_id,
        span,
        state_bases,
        &mut referenced_states,
        &mut diags,
    );
    let variant_out = if diags.is_empty() {
        map_var_expr(
            raw_variant,
            "_out",
            hierarchy,
            owner_id,
            span,
            state_bases,
            &mut referenced_states,
            &mut diags,
        )
    } else {
        None
    };

    if !diags.is_empty() {
        return Err(diags);
    }

    Ok(Some(ResolvedZenoVariant {
        governing_instance: owner_id,
        raw_variant: raw_variant.clone(),
        variant_in: variant_in.expect("no diags implies Some"),
        variant_out: variant_out.expect("no diags implies Some"),
        referenced_states,
        span: span.clone(),
    }))
}

#[allow(clippy::too_many_arguments)]
fn map_var_expr(
    expr: &VarExpr,
    suffix: &str,
    hierarchy: &FlattenedHierarchy,
    owner_id: InstanceId,
    span: &Span,
    state_bases: &BTreeMap<InstanceId, String>,
    referenced_states: &mut BTreeSet<InstanceId>,
    diags: &mut Vec<Diagnostic>,
) -> Option<VarExpr> {
    match expr {
        VarExpr::Term(lt) => map_lin_term(
            lt,
            suffix,
            hierarchy,
            owner_id,
            span,
            state_bases,
            referenced_states,
            diags,
        )
        .map(VarExpr::Term),
        VarExpr::Diff(lhs, rhs) => {
            let l = map_pos_term(
                lhs,
                suffix,
                hierarchy,
                owner_id,
                span,
                state_bases,
                referenced_states,
                diags,
            );
            let r = map_pos_term(
                rhs,
                suffix,
                hierarchy,
                owner_id,
                span,
                state_bases,
                referenced_states,
                diags,
            );
            match (l, r) {
                (Some(a), Some(b)) => Some(VarExpr::Diff(a, b)),
                _ => None,
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn map_lin_term(
    lt: &LinTerm,
    suffix: &str,
    hierarchy: &FlattenedHierarchy,
    owner_id: InstanceId,
    span: &Span,
    state_bases: &BTreeMap<InstanceId, String>,
    referenced_states: &mut BTreeSet<InstanceId>,
    diags: &mut Vec<Diagnostic>,
) -> Option<LinTerm> {
    match lt {
        LinTerm::Base(pt) => map_pos_term(
            pt,
            suffix,
            hierarchy,
            owner_id,
            span,
            state_bases,
            referenced_states,
            diags,
        )
        .map(LinTerm::Base),
        LinTerm::VarOffset { reg, offset } => {
            let (iid, base) =
                resolve_state_path(hierarchy, owner_id, reg, span, state_bases, diags)?;
            referenced_states.insert(iid);
            Some(LinTerm::VarOffset {
                reg: format!("{base}{suffix}"),
                offset: *offset,
            })
        }
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => {
            let (iid, base) =
                resolve_state_path(hierarchy, owner_id, reg, span, state_bases, diags)?;
            referenced_states.insert(iid);
            Some(LinTerm::MeasureOffset {
                measure: measure.clone(),
                reg: format!("{base}{suffix}"),
                offset: *offset,
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn map_pos_term(
    pt: &PosTerm,
    suffix: &str,
    hierarchy: &FlattenedHierarchy,
    owner_id: InstanceId,
    span: &Span,
    state_bases: &BTreeMap<InstanceId, String>,
    referenced_states: &mut BTreeSet<InstanceId>,
    diags: &mut Vec<Diagnostic>,
) -> Option<PosTerm> {
    match pt {
        PosTerm::Const(c) => Some(PosTerm::Const(*c)),
        PosTerm::Var(v) => {
            let (iid, base) =
                resolve_state_path(hierarchy, owner_id, v, span, state_bases, diags)?;
            referenced_states.insert(iid);
            Some(PosTerm::Var(format!("{base}{suffix}")))
        }
        PosTerm::Measure { measure, reg } => {
            let (iid, base) =
                resolve_state_path(hierarchy, owner_id, reg, span, state_bases, diags)?;
            referenced_states.insert(iid);
            Some(PosTerm::Measure {
                measure: measure.clone(),
                reg: format!("{base}{suffix}"),
            })
        }
    }
}

fn resolve_state_path<'a>(
    hierarchy: &FlattenedHierarchy,
    owner_id: InstanceId,
    raw: &str,
    span: &Span,
    state_bases: &'a BTreeMap<InstanceId, String>,
    diags: &mut Vec<Diagnostic>,
) -> Option<(InstanceId, &'a str)> {
    let owner = &hierarchy.instances[owner_id.0];

    if raw == "result" || raw.starts_with("post(") {
        let repair = match &owner.state {
            Some(st) => format!(
                "Replace `{raw}` with a `VarExpr` over persistent state `{}` (e.g., `decreases {};`)",
                st.name, st.name
            ),
            None => format!(
                "Replace `{raw}` with a qualified child state path (e.g., `child.state_name`)"
            ),
        };
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reactor `decreases` variant on `{}` references procedure-only `{raw}` instead of persistent `state`.",
                    owner.decl_name
                ),
            )
            .with_repair(repair),
        );
        return None;
    }

    let segs: Vec<&str> = raw.split('.').collect();
    let mut cur_id = owner_id;
    let child_segs = &segs[..segs.len().saturating_sub(1)];
    for &child_seg in child_segs {
        let cur_inst = &hierarchy.instances[cur_id.0];
        if let Some(&cid) = cur_inst.children.get(child_seg) {
            cur_id = cid;
        } else {
            diags.push(
                Diagnostic::new(
                    codes::UNDECLARED_ACCESS,
                    span.clone(),
                    format!(
                        "Reactor `decreases` variant on `{}` references unknown child instance `{child_seg}` in `{raw}`.",
                        owner.decl_name
                    ),
                )
                .with_repair(format!(
                    "Declare `child {child_seg} = <Reactor>;` on `{}` or fix the qualified state path `{raw}`",
                    owner.decl_name
                )),
            );
            return None;
        }
    }

    let field = *segs.last().expect("split always yields at least one segment");
    let target_inst = &hierarchy.instances[cur_id.0];
    let qualified_suggestion = |name: &str| -> String {
        if child_segs.is_empty() {
            name.to_string()
        } else {
            format!("{}.{}", child_segs.join("."), name)
        }
    };

    match &target_inst.state {
        Some(st) if st.name == field => {
            if let Some(base) = state_bases.get(&cur_id) {
                Some((cur_id, base.as_str()))
            } else {
                diags.push(
                    Diagnostic::new(
                        codes::UNDECLARED_ACCESS,
                        span.clone(),
                        format!(
                            "Reactor `decreases` variant on `{}` references unit-erased state `{raw}` (`{}`).",
                            owner.decl_name, st.ty
                        ),
                    )
                    .with_repair(format!(
                        "Use a non-unit integer or container `state` in `decreases` on `{}`.",
                        owner.decl_name
                    )),
                );
                None
            }
        }
        Some(st) => {
            let member_kind = if target_inst.inputs.contains_key(field) {
                Some("an `input` port")
            } else if target_inst.outputs.contains_key(field) {
                Some("an `output` port")
            } else if target_inst.actions.contains_key(field) {
                Some("an `action`")
            } else if field.ends_with("_out") {
                Some("a procedure-only `post(...)` / undeclared target")
            } else {
                None
            };
            let violation = if let Some(kind) = member_kind {
                format!(
                    "Reactor `decreases` variant on `{}` references `{raw}`, which is {kind} rather than persistent `state`; `{}` declares `state {} : {}`.",
                    owner.decl_name, target_inst.decl_name, st.name, st.ty
                )
            } else {
                format!(
                    "Reactor `decreases` variant on `{}` references `{raw}`, but reactor `{}` declares `state {} : {}`.",
                    owner.decl_name, target_inst.decl_name, st.name, st.ty
                )
            };
            let sugg = qualified_suggestion(&st.name);
            diags.push(
                Diagnostic::new(codes::UNDECLARED_ACCESS, span.clone(), violation).with_repair(
                    format!(
                        "Replace `{raw}` with a `VarExpr` over persistent state `{sugg}` (e.g., `decreases {sugg};`)"
                    ),
                ),
            );
            None
        }
        None => {
            let member_kind = if target_inst.inputs.contains_key(field) {
                Some("an `input` port")
            } else if target_inst.outputs.contains_key(field) {
                Some("an `output` port")
            } else if target_inst.actions.contains_key(field) {
                Some("an `action`")
            } else {
                None
            };
            let violation = if let Some(kind) = member_kind {
                format!(
                    "Reactor `decreases` variant on `{}` references `{raw}`, which is {kind} on stateless reactor `{}`.",
                    owner.decl_name, target_inst.decl_name
                )
            } else {
                format!(
                    "Reactor `decreases` variant on `{}` references `{raw}`, but reactor `{}` is stateless.",
                    owner.decl_name, target_inst.decl_name
                )
            };
            diags.push(
                Diagnostic::new(codes::UNDECLARED_ACCESS, span.clone(), violation).with_repair(
                    format!(
                        "Declare `state {field} : Int = 0;` on reactor `{}`",
                        target_inst.decl_name
                    ),
                ),
            );
            None
        }
    }
}

fn collect_zero_delay_schedules(
    block: &ReactionBlock,
    inst: &ReactorInstance,
    zero_delay_set: &BTreeSet<ActionNodeId>,
    out: &mut Vec<(ActionNodeId, Span)>,
) {
    for op in &block.ops {
        if let ReactionOp::ScheduleAction {
            action,
            delay,
            span,
            ..
        } = op
        {
            let may_be_zero = !matches!(delay, LpvmVal::IntLit(c) if *c >= 1);
            if may_be_zero {
                if let Some(&aid) = inst.actions.get(action) {
                    if zero_delay_set.contains(&aid) {
                        out.push((aid, span.clone()));
                    }
                }
            }
        }
    }
    if let ReactionEnd::SwitchCmp {
        on_true, on_false, ..
    } = &block.end
    {
        collect_zero_delay_schedules(on_true, inst, zero_delay_set, out);
        collect_zero_delay_schedules(on_false, inst, zero_delay_set, out);
    }
}

/// Directed port-trigger subgraph (`[effect] -> [wire]* -> [trigger]`) excluding
/// `[priority]` and non-triggering `[source]` edges.
struct PortTriggerGraph {
    num_reactions: usize,
    adj: Vec<Vec<usize>>,
}

impl PortTriggerGraph {
    fn build(hierarchy: &FlattenedHierarchy) -> Self {
        let num_reactions = hierarchy.reactions.len();
        let num_ports = hierarchy.ports.len();
        let mut adj = vec![Vec::new(); num_reactions + num_ports];

        for r in &hierarchy.reactions {
            let r_idx = r.id.0;
            for eb in &r.decl.effects {
                if let Some(pid) = hierarchy.resolve_port_ref(r.owner, &eb.port) {
                    adj[r_idx].push(num_reactions + pid.0);
                }
            }
            for tb in &r.decl.triggers {
                if let TriggerRef::Port(ref pref) = tb.trigger {
                    if let Some(pid) = hierarchy.resolve_port_ref(r.owner, pref) {
                        adj[num_reactions + pid.0].push(r_idx);
                    }
                }
            }
        }

        for w in &hierarchy.wires {
            adj[num_reactions + w.src.0].push(num_reactions + w.dst.0);
        }

        for list in &mut adj {
            list.sort_unstable();
            list.dedup();
        }

        Self { num_reactions, adj }
    }

    fn decode(&self, idx: usize) -> DepNode {
        if idx < self.num_reactions {
            DepNode::Reaction(ReactionNodeId(idx))
        } else {
            DepNode::Port(PortNodeId(idx - self.num_reactions))
        }
    }

    fn compute_all_reaction_reachability(&self) -> Vec<BTreeSet<ReactionNodeId>> {
        let total = self.adj.len();
        let mut out = Vec::with_capacity(self.num_reactions);
        for start in 0..self.num_reactions {
            let mut visited = vec![false; total];
            let mut queue = VecDeque::new();
            visited[start] = true;
            queue.push_back(start);

            let mut reach = BTreeSet::new();
            reach.insert(ReactionNodeId(start));

            while let Some(u) = queue.pop_front() {
                for &v in &self.adj[u] {
                    if !visited[v] {
                        visited[v] = true;
                        if v < self.num_reactions {
                            reach.insert(ReactionNodeId(v));
                        }
                        queue.push_back(v);
                    }
                }
            }
            out.push(reach);
        }
        out
    }

    fn shortest_path(&self, from: ReactionNodeId, to: ReactionNodeId) -> Option<Vec<DepNode>> {
        let start = from.0;
        let goal = to.0;
        if start == goal {
            return Some(vec![DepNode::Reaction(from)]);
        }

        let mut parent = vec![None; self.adj.len()];
        let mut visited = vec![false; self.adj.len()];
        let mut queue = VecDeque::new();
        visited[start] = true;
        queue.push_back(start);

        let mut found = false;
        while let Some(u) = queue.pop_front() {
            for &v in &self.adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = Some(u);
                    if v == goal {
                        found = true;
                        break;
                    }
                    queue.push_back(v);
                }
            }
            if found {
                break;
            }
        }

        if !found {
            return None;
        }
        let mut path = Vec::new();
        let mut cur = goal;
        path.push(self.decode(cur));
        while cur != start {
            cur = parent[cur]?;
            path.push(self.decode(cur));
        }
        path.reverse();
        Some(path)
    }
}

fn compute_tarjan_sccs(adj: &[Vec<usize>], has_self_edge: &[bool]) -> Vec<(Vec<usize>, bool)> {
    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        has_self_edge: &'a [bool],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<(Vec<usize>, bool)>,
    }

    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.adj[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w].unwrap_or(0));
                }
            }

            if Some(self.lowlink[v]) == self.indices[v] {
                let mut members = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                members.sort_unstable();
                let is_recursive =
                    members.len() >= 2 || (members.len() == 1 && self.has_self_edge[members[0]]);
                self.sccs.push((members, is_recursive));
            }
        }
    }

    let n = adj.len();
    let mut tarjan = Tarjan {
        adj,
        has_self_edge,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for v in 0..n {
        if tarjan.indices[v].is_none() {
            tarjan.strongconnect(v);
        }
    }
    tarjan.sccs
}

fn build_parent_map(hierarchy: &FlattenedHierarchy) -> Vec<Option<InstanceId>> {
    let mut parents = vec![None; hierarchy.instances.len()];
    for inst in &hierarchy.instances {
        for &cid in inst.children.values() {
            parents[cid.0] = Some(inst.id);
        }
    }
    parents
}

fn ancestor_chain_from_root(
    parent_map: &[Option<InstanceId>],
    mut inst_id: InstanceId,
) -> Vec<InstanceId> {
    let mut chain = vec![inst_id];
    while let Some(pid) = parent_map[inst_id.0] {
        chain.push(pid);
        inst_id = pid;
    }
    chain.reverse();
    chain
}

fn compute_lca_instance(
    hierarchy: &FlattenedHierarchy,
    parent_map: &[Option<InstanceId>],
    owners: &BTreeSet<InstanceId>,
) -> InstanceId {
    let mut chains = owners
        .iter()
        .map(|&id| ancestor_chain_from_root(parent_map, id));
    let Some(first) = chains.next() else {
        return hierarchy.root_id;
    };
    let mut prefix = first;
    for chain in chains {
        let common_len = prefix
            .iter()
            .zip(chain.iter())
            .take_while(|(a, b)| a == b)
            .count();
        prefix.truncate(common_len);
    }
    prefix.last().copied().unwrap_or(hierarchy.root_id)
}

fn find_governing_ancestor(
    hierarchy: &FlattenedHierarchy,
    parent_map: &[Option<InstanceId>],
    start: InstanceId,
) -> Option<InstanceId> {
    let mut cur = Some(start);
    while let Some(id) = cur {
        if hierarchy.instances[id.0].decreases.is_some() {
            return Some(id);
        }
        cur = parent_map[id.0];
    }
    None
}

fn format_reaction_label(hierarchy: &FlattenedHierarchy, rid: ReactionNodeId) -> String {
    let r = &hierarchy.reactions[rid.0];
    let inst = &hierarchy.instances[r.owner.0];
    if inst.path.is_empty() {
        format!("{}.{}", inst.decl_name, r.decl.name)
    } else {
        r.qualified_name.clone()
    }
}
