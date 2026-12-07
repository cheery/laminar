//! Static causality graph `G_dep` & `γ_N(r_root)`, compositional feedthrough
//! interfaces `δ_r`, minimal deterministic cycle extraction (`E-REACTOR-CAUSALITY-CYCLE`),
//! and Kahn level `l(n)` + 64-bit chain-ID `i_anc(n)` parallel schedule synthesis
//! (`specs/002-reactor-ownership.md` §4.1 & §4.2).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use laminar_core::{Diagnostic, Span};

use crate::model::{
    flatten_hierarchy, FlattenedHierarchy, InstanceId, PortDirection, PortNodeId, Priority,
    ReactionNodeId, ReactorModule, TriggerRef,
};

/// Canonical error code for instantaneous causality loops in `G_dep` / `γ_N`.
pub const CAUSALITY_CYCLE_CODE: &str = "E-REACTOR-CAUSALITY-CYCLE";

/// Blind-spot note required on causality cycle / DAG checks (`specs/002` `NEG-02`, `T03`).
pub const CAUSALITY_BLIND_SPOT: &str = "Acyclicity of `γ_N` guarantees deterministic single-tag fixed points, not termination across infinite `(0, 1)` microstep loops (`T03`).";

/// Vertex in the full instantaneous dependency graph `G_dep = (V_N ∪ V_P, E_dep)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepNode {
    Reaction(ReactionNodeId),
    Port(PortNodeId),
}

/// Annotated directed edge kind in `G_dep` (`specs/002-reactor-ownership.md` §4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepEdgeKind {
    Effect,
    Wire,
    Trigger,
    Source,
    Priority { p1: u32, p2: u32 },
}

impl fmt::Display for DepEdgeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Effect => f.write_str("effect"),
            Self::Wire => f.write_str("wire"),
            Self::Trigger => f.write_str("trigger"),
            Self::Source => f.write_str("source"),
            Self::Priority { p1, p2 } => write!(f, "priority {} < {}", p1, p2),
        }
    }
}

/// Scheduled reaction entry with Kahn topological level `l(n)` and 64-bit ancestor
/// chain bitmasks (`specs/002-reactor-ownership.md` §4.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduledReaction {
    pub id: ReactionNodeId,
    pub qualified_name: String,
    pub instance_id: InstanceId,
    pub priority: Priority,
    /// Kahn topological level `l(n)` (`0` when `pred_γ(n) == ∅`).
    pub level: u32,
    /// Assigned greedy path-cover chain index `c(n) ∈ {0, ..., W - 1}`.
    pub chain_id: u32,
    /// Inclusive 64-bit ancestor chain bitmask `i_anc(n) = (1 << (c(n) % 64)) | anc_mask_strict`.
    pub chain_mask: u64,
    /// Strict causal ancestor chain bitmask `bitwise_or_{p ∈ pred_γ(n)} i_anc(p)`.
    pub anc_mask_strict: u64,
    pub predecessors: Vec<ReactionNodeId>,
    pub successors: Vec<ReactionNodeId>,
}

impl ScheduledReaction {
    /// Returns the single-bit mask `1u64 << (self.chain_id % 64)` representing this reaction's chain.
    pub const fn self_chain_bit(&self) -> u64 {
        1u64 << (self.chain_id % 64)
    }
}

/// Checks in `O(1)` bitwise time whether `reaction` has zero unfinished causal ancestors
/// under `pending_mask` (`specs/002-reactor-ownership.md` §4.2).
///
/// `pending_mask` is the bitwise OR of `(1u64 << (c(u) % 64))` over unfinished reactions `u`
/// at levels `< reaction.level` (or unfinished frontier ancestors).
pub const fn can_run_now(pending_mask: u64, reaction: &ScheduledReaction) -> bool {
    (pending_mask & reaction.anc_mask_strict) == 0
}

/// Compositional causality feedthrough map `δ_r : in_port -> reachable out_ports`.
pub type FeedthroughMap = BTreeMap<String, BTreeSet<String>>;

/// Verified Precedence DAG `γ_N(r_root)`, parallel schedule metadata, and compositional
/// feedthrough interfaces `δ_r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CausalitySchedule {
    /// Reactions indexed by `ReactionNodeId(usize)`.
    pub reactions: Vec<ScheduledReaction>,
    /// Deterministic topological execution order of `ReactionNodeId`s (`(level, id)`).
    pub topological_order: Vec<ReactionNodeId>,
    /// Total number of greedy directed chains `W` covering `γ_N`.
    pub num_chains: u32,
    /// Maximum topological level in `γ_N` (`0` if empty).
    pub max_level: u32,
    /// Compositional feedthrough interface `δ_root : I(r_root) -> P(O(r_root))`.
    pub root_feedthrough: FeedthroughMap,
    /// Per-reactor declaration feedthrough interfaces `reactor_name -> (in_port -> reachable out_ports)`.
    pub interfaces: BTreeMap<String, FeedthroughMap>,
}

impl CausalitySchedule {
    /// Looks up a scheduled reaction by qualified name (e.g., `"Hasher.run"` or `"emit"`).
    pub fn reaction_by_name(&self, qualified_name: &str) -> Option<&ScheduledReaction> {
        self.reactions
            .iter()
            .find(|r| r.qualified_name == qualified_name)
    }

    /// Computes `pending_mask` over an iterator of unfinished upstream [`ReactionNodeId`]s.
    pub fn pending_mask_for<I>(&self, unfinished: I) -> u64
    where
        I: IntoIterator<Item = ReactionNodeId>,
    {
        let mut mask = 0u64;
        for rid in unfinished {
            mask |= self.reactions[rid.0].self_chain_bit();
        }
        mask
    }

    /// Computes strict transitive causal ancestors `anc_star[rid.0]` for every reaction
    /// in `γ_N(r_root)` (`specs/013-parallel-reactor-scheduler.md` §1.2 & §3.2).
    pub fn transitive_ancestors(&self) -> Vec<BTreeSet<ReactionNodeId>> {
        let mut anc_star: Vec<BTreeSet<ReactionNodeId>> = vec![BTreeSet::new(); self.reactions.len()];
        for &rid in &self.topological_order {
            let mut acc = BTreeSet::new();
            for &pred in &self.reactions[rid.0].predecessors {
                acc.insert(pred);
                for &grand in &anc_star[pred.0] {
                    acc.insert(grand);
                }
            }
            anc_star[rid.0] = acc;
        }
        anc_star
    }

    /// Constructs a [`StratifiedPendingMasks`] tracker initialized with all reactions
    /// in this schedule.
    pub fn stratified_pending_masks(&self) -> StratifiedPendingMasks {
        StratifiedPendingMasks::from_schedule(self)
    }
}

/// Stratified per-level 64-bit chain-bucket pending mask tracker (`M_pending(< L)`)
/// supporting non-barrier `(M_pending(< l(n)) & anc_mask_strict(n)) == 0` dispatch for
/// arbitrary `N > 64`, `W > 64` acyclic reaction DAGs (`specs/013-parallel-reactor-scheduler.md` §2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StratifiedPendingMasks {
    pending_counts: Vec<[u32; 64]>,
    level_masks: Vec<u64>,
    prefix_pending: Vec<u64>,
    max_level: u32,
}

impl StratifiedPendingMasks {
    /// Initializes stratified per-level bucket counts and strict-lower-level prefix masks
    /// from an iterator of `(level, chain_id)` pairs.
    pub fn new<I>(max_level: u32, items: I) -> Self
    where
        I: IntoIterator<Item = (u32, u32)>,
    {
        let num_levels = (max_level as usize) + 1;
        let mut pending_counts = vec![[0u32; 64]; num_levels];
        let mut level_masks = vec![0u64; num_levels];

        for (level, chain_id) in items {
            let lvl = level as usize;
            debug_assert!(lvl < num_levels, "reaction level {lvl} exceeds max_level {max_level}");
            if lvl < num_levels {
                let bit = (chain_id % 64) as usize;
                pending_counts[lvl][bit] = pending_counts[lvl][bit].saturating_add(1);
                level_masks[lvl] |= 1u64 << bit;
            }
        }

        let mut prefix_pending = vec![0u64; num_levels];
        for lvl in 1..num_levels {
            prefix_pending[lvl] = prefix_pending[lvl - 1] | level_masks[lvl - 1];
        }

        Self {
            pending_counts,
            level_masks,
            prefix_pending,
            max_level,
        }
    }

    /// Initializes stratified masks directly from a [`CausalitySchedule`].
    pub fn from_schedule(schedule: &CausalitySchedule) -> Self {
        Self::new(
            schedule.max_level,
            schedule.reactions.iter().map(|r| (r.level, r.chain_id)),
        )
    }

    /// Maximum Kahn level tracked by this structure.
    pub const fn max_level(&self) -> u32 {
        self.max_level
    }

    /// Active chain bitmask `M_lvl[level]` of unfinished reactions at exact Kahn `level`.
    pub fn level_mask(&self, level: u32) -> u64 {
        self.level_masks.get(level as usize).copied().unwrap_or(0)
    }

    /// Strict-lower-level prefix pending mask `M_pending(< level)`.
    pub fn prefix_mask_for_level(&self, level: u32) -> u64 {
        let idx = level as usize;
        if let Some(&mask) = self.prefix_pending.get(idx) {
            mask
        } else {
            let last = self.max_level as usize;
            self.prefix_pending[last] | self.level_masks[last]
        }
    }

    /// Remaining unfinished count in bucket `(level, chain_id % 64)`.
    pub fn pending_count(&self, level: u32, chain_id: u32) -> u32 {
        let bit = (chain_id % 64) as usize;
        self.pending_counts
            .get(level as usize)
            .map_or(0, |buckets| buckets[bit])
    }

    /// `O(1)` causality readiness check `(M_pending(< level) & anc_mask_strict) == 0`.
    pub fn can_run(&self, level: u32, anc_mask_strict: u64) -> bool {
        (self.prefix_mask_for_level(level) & anc_mask_strict) == 0
    }

    /// `O(1)` causality readiness check for `reaction` via [`can_run_now`].
    pub fn can_run_reaction(&self, reaction: &ScheduledReaction) -> bool {
        can_run_now(self.prefix_mask_for_level(reaction.level), reaction)
    }

    /// Marks one reaction at `(level, chain_id)` finished.
    ///
    /// Returns `true` iff bucket `(level, chain_id % 64)` dropped from `1 -> 0`,
    /// clearing its bit in `M_lvl[level]` and updating `M_pending(< L)` for all `L > level`.
    pub fn mark_completed(&mut self, level: u32, chain_id: u32) -> bool {
        let lvl = level as usize;
        let Some(buckets) = self.pending_counts.get_mut(lvl) else {
            return false;
        };
        let bit = (chain_id % 64) as usize;
        if buckets[bit] == 0 {
            return false;
        }
        buckets[bit] -= 1;
        if buckets[bit] != 0 {
            return false;
        }

        self.level_masks[lvl] &= !(1u64 << bit);
        let num_levels = self.level_masks.len();
        for next_lvl in (lvl + 1)..num_levels {
            self.prefix_pending[next_lvl] =
                self.prefix_pending[next_lvl - 1] | self.level_masks[next_lvl - 1];
        }
        true
    }
}

/// Computes compositional feedthrough interface `δ_r : I(r) -> P(O(r))` for every
/// reactor declaration in `module` (`in_port -> reachable out_ports` in `G_dep(r)`).
pub fn compute_all_feedthrough(
    module: &ReactorModule,
) -> Result<BTreeMap<String, FeedthroughMap>, Vec<Diagnostic>> {
    let mut out = BTreeMap::new();
    for decl in &module.reactors {
        let sub_mod = ReactorModule::new(module.reactors.clone(), decl.name.clone());
        let sub_hier = flatten_hierarchy(&sub_mod)?;
        let dep = build_dep_graph(&sub_hier);
        out.insert(decl.name.clone(), compute_hierarchy_feedthrough(&sub_hier, &dep));
    }
    Ok(out)
}

/// Computes `δ_r` (`in_port -> reachable out_ports`) for a single named reactor in `module`.
pub fn compute_reactor_feedthrough(
    module: &ReactorModule,
    reactor_name: &str,
) -> Result<FeedthroughMap, Vec<Diagnostic>> {
    let sub_mod = ReactorModule::new(module.reactors.clone(), reactor_name);
    let sub_hier = flatten_hierarchy(&sub_mod)?;
    let dep = build_dep_graph(&sub_hier);
    Ok(compute_hierarchy_feedthrough(&sub_hier, &dep))
}

/// Builds `G_dep` and `γ_N(r_root)` over `hierarchy`, rejects any instantaneous causal or wire
/// cycle with [`CAUSALITY_CYCLE_CODE`], computes compositional interfaces `δ_r`, and synthesizes
/// Kahn levels `l(n)` + 64-bit chain masks `i_anc(n)`.
pub fn analyze_causality(
    module: &ReactorModule,
    hierarchy: &FlattenedHierarchy,
) -> Result<CausalitySchedule, Vec<Diagnostic>> {
    let interfaces = compute_all_feedthrough(module)?;
    let dep = build_dep_graph(hierarchy);

    if let Some(cycle) = find_minimal_cycle(&dep) {
        let diag = build_cycle_diagnostic(hierarchy, &interfaces, &cycle);
        return Err(vec![diag]);
    }

    let root_feedthrough = compute_hierarchy_feedthrough(hierarchy, &dep);
    let schedule = synthesize_schedule(hierarchy, &dep, root_feedthrough, interfaces);
    Ok(schedule)
}

#[derive(Clone, Debug)]
struct DepGraph {
    num_reactions: usize,
    num_ports: usize,
    /// Adjacency list indexed by dense `usize` vertex ID (`0..num_reactions` = reactions,
    /// `num_reactions..num_reactions + num_ports` = ports).
    adj: Vec<Vec<(usize, DepEdgeKind, Span)>>,
}

impl DepGraph {
    fn total_nodes(&self) -> usize {
        self.num_reactions + self.num_ports
    }

    fn reaction_idx(&self, rid: ReactionNodeId) -> usize {
        rid.0
    }

    fn port_idx(&self, pid: PortNodeId) -> usize {
        self.num_reactions + pid.0
    }

    fn decode(&self, idx: usize) -> DepNode {
        if idx < self.num_reactions {
            DepNode::Reaction(ReactionNodeId(idx))
        } else {
            DepNode::Port(PortNodeId(idx - self.num_reactions))
        }
    }
}

fn build_dep_graph(hierarchy: &FlattenedHierarchy) -> DepGraph {
    let num_reactions = hierarchy.reactions.len();
    let num_ports = hierarchy.ports.len();
    let mut g = DepGraph {
        num_reactions,
        num_ports,
        adj: vec![Vec::new(); num_reactions + num_ports],
    };

    // 1. `[effect]`, `[trigger]`, and `[source]` edges (actions contribute zero edges!).
    for r in &hierarchy.reactions {
        let r_idx = g.reaction_idx(r.id);
        for eb in &r.decl.effects {
            if let Some(pid) = hierarchy.resolve_port_ref(r.owner, &eb.port) {
                let p_idx = g.port_idx(pid);
                g.adj[r_idx].push((p_idx, DepEdgeKind::Effect, eb.span.clone()));
            }
        }
        for tb in &r.decl.triggers {
            if let TriggerRef::Port(ref pref) = tb.trigger {
                if let Some(pid) = hierarchy.resolve_port_ref(r.owner, pref) {
                    let p_idx = g.port_idx(pid);
                    g.adj[p_idx].push((r_idx, DepEdgeKind::Trigger, tb.span.clone()));
                }
            }
        }
        for sb in &r.decl.sources {
            if let Some(pid) = hierarchy.resolve_port_ref(r.owner, &sb.port) {
                let p_idx = g.port_idx(pid);
                g.adj[p_idx].push((r_idx, DepEdgeKind::Source, sb.span.clone()));
            }
        }
    }

    // 2. `[wire]` edges `(src -> dst) ∈ Conn`.
    for w in &hierarchy.wires {
        let u = g.port_idx(w.src);
        let v = g.port_idx(w.dst);
        g.adj[u].push((v, DepEdgeKind::Wire, w.span.clone()));
    }

    // 3. `[priority]` edges `n₁ -> n₂` within each reactor instance where `P(n₁) < P(n₂)` (`Z⁺`).
    for inst in &hierarchy.instances {
        let mut ordered: Vec<(u32, ReactionNodeId)> = inst
            .reactions
            .iter()
            .filter_map(|&rid| match hierarchy.reactions[rid.0].decl.priority {
                Priority::Ordered(k) if k > 0 => Some((k, rid)),
                _ => None,
            })
            .collect();
        ordered.sort_by_key(|(k, rid)| (*k, rid.0));

        for i in 0..ordered.len() {
            for j in (i + 1)..ordered.len() {
                let (p1, r1) = ordered[i];
                let (p2, r2) = ordered[j];
                if p1 < p2 {
                    let u = g.reaction_idx(r1);
                    let v = g.reaction_idx(r2);
                    let sp = hierarchy.reactions[r2.0].decl.span.clone();
                    g.adj[u].push((v, DepEdgeKind::Priority { p1, p2 }, sp));
                }
            }
        }
    }

    // Sort adjacency lists deterministically.
    for list in &mut g.adj {
        list.sort_by_key(|a| (a.0, a.1));
        list.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
    }

    g
}

fn compute_hierarchy_feedthrough(
    hierarchy: &FlattenedHierarchy,
    dep: &DepGraph,
) -> BTreeMap<String, BTreeSet<String>> {
    let root_inst = &hierarchy.instances[hierarchy.root_id.0];
    let mut delta: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for (in_name, &in_pid) in &root_inst.inputs {
        let start = dep.port_idx(in_pid);
        let mut visited = vec![false; dep.total_nodes()];
        let mut queue = VecDeque::new();
        visited[start] = true;
        queue.push_back(start);

        let mut reachable_outs = BTreeSet::new();
        while let Some(u) = queue.pop_front() {
            for &(v, _, _) in &dep.adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    if let DepNode::Port(pid) = dep.decode(v) {
                        let p = &hierarchy.ports[pid.0];
                        if p.owner == hierarchy.root_id && p.direction == PortDirection::Output {
                            reachable_outs.insert(p.name.clone());
                        }
                    }
                    queue.push_back(v);
                }
            }
        }
        delta.insert(in_name.clone(), reachable_outs);
    }

    delta
}

#[derive(Clone, Debug)]
struct CycleStep {
    from: DepNode,
    edge: DepEdgeKind,
    to: DepNode,
    span: Span,
}

/// Extracts a minimal deterministic directed cycle in `G_dep`, if any exists.
fn find_minimal_cycle(dep: &DepGraph) -> Option<Vec<CycleStep>> {
    let n = dep.total_nodes();
    let mut best_key: Option<(usize, usize, Vec<usize>)> = None;
    let mut best_steps: Option<Vec<CycleStep>> = None;

    for start in 0..n {
        // BFS for shortest path from `start` back to `start`.
        let mut parent: Vec<Option<(usize, DepEdgeKind, Span)>> = vec![None; n];
        let mut queue = VecDeque::new();

        for &(nxt, kind, ref sp) in &dep.adj[start] {
            if nxt == start {
                let steps = vec![CycleStep {
                    from: dep.decode(start),
                    edge: kind,
                    to: dep.decode(start),
                    span: sp.clone(),
                }];
                let rx_cnt = usize::from(start < dep.num_reactions);
                let key = (if rx_cnt > 0 { rx_cnt } else { usize::MAX }, 1, vec![start]);
                if best_key.as_ref().is_none_or(|bk| key < *bk) {
                    best_key = Some(key);
                    best_steps = Some(steps);
                }
                continue;
            }
            if parent[nxt].is_none() {
                parent[nxt] = Some((start, kind, sp.clone()));
                queue.push_back(nxt);
            }
        }

        let mut found_back = None;
        while let Some(u) = queue.pop_front() {
            for &(v, kind, ref sp) in &dep.adj[u] {
                if v == start {
                    found_back = Some((u, kind, sp.clone()));
                    break;
                }
                if parent[v].is_none() {
                    parent[v] = Some((u, kind, sp.clone()));
                    queue.push_back(v);
                }
            }
            if found_back.is_some() {
                break;
            }
        }

        if let Some((last_u, last_kind, last_sp)) = found_back {
            let mut rev_steps = vec![CycleStep {
                from: dep.decode(last_u),
                edge: last_kind,
                to: dep.decode(start),
                span: last_sp,
            }];
            let mut cur = last_u;
            while cur != start {
                let (prev, kind, sp) = parent[cur].clone().expect("BFS parent exists");
                rev_steps.push(CycleStep {
                    from: dep.decode(prev),
                    edge: kind,
                    to: dep.decode(cur),
                    span: sp,
                });
                cur = prev;
            }
            rev_steps.reverse();
            let steps = canonicalize_cycle_rotation(dep, rev_steps);
            let rx_cnt = steps
                .iter()
                .filter(|s| matches!(s.from, DepNode::Reaction(_)))
                .count();
            let node_seq: Vec<usize> = steps
                .iter()
                .map(|s| match s.from {
                    DepNode::Reaction(r) => dep.reaction_idx(r),
                    DepNode::Port(p) => dep.port_idx(p),
                })
                .collect();
            let rank_rx = if rx_cnt > 0 { rx_cnt } else { usize::MAX };
            let key = (rank_rx, steps.len(), node_seq);
            if best_key.as_ref().is_none_or(|bk| key < *bk) {
                best_key = Some(key);
                best_steps = Some(steps);
            }
        }
    }

    best_steps
}

fn canonicalize_cycle_rotation(dep: &DepGraph, steps: Vec<CycleStep>) -> Vec<CycleStep> {
    if steps.is_empty() {
        return steps;
    }
    let has_rx = steps
        .iter()
        .any(|s| matches!(s.from, DepNode::Reaction(_)));

    let min_pos = steps
        .iter()
        .enumerate()
        .filter(|(_, s)| !has_rx || matches!(s.from, DepNode::Reaction(_)))
        .min_by_key(|(_, s)| match s.from {
            DepNode::Reaction(r) => dep.reaction_idx(r),
            DepNode::Port(p) => dep.port_idx(p),
        })
        .map(|(i, _)| i)
        .unwrap_or(0);

    let mut rotated = Vec::with_capacity(steps.len());
    rotated.extend_from_slice(&steps[min_pos..]);
    rotated.extend_from_slice(&steps[..min_pos]);
    rotated
}

fn format_dep_node(hierarchy: &FlattenedHierarchy, node: DepNode) -> String {
    match node {
        DepNode::Reaction(rid) => hierarchy.reactions[rid.0].qualified_name.clone(),
        DepNode::Port(pid) => hierarchy.ports[pid.0].qualified_name.clone(),
    }
}

fn build_cycle_diagnostic(
    hierarchy: &FlattenedHierarchy,
    _interfaces: &BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    steps: &[CycleStep],
) -> Diagnostic {
    let mut trace = format!("`{}`", format_dep_node(hierarchy, steps[0].from));
    for step in steps {
        trace.push_str(&format!(
            " -[{}]-> `{}`",
            step.edge,
            format_dep_node(hierarchy, step.to)
        ));
    }

    // Reaction-only contracted cycle witness `n_0 -> n_1 -> ... -> n_0`.
    let mut rx_names: Vec<String> = steps
        .iter()
        .filter_map(|s| match s.from {
            DepNode::Reaction(rid) => Some(hierarchy.reactions[rid.0].qualified_name.clone()),
            DepNode::Port(_) => None,
        })
        .collect();
    if let Some(first_rx) = rx_names.first().cloned() {
        rx_names.push(first_rx);
    }

    // Check whether an internal `[priority p1 < p2]` edge induced feedthrough (`NEG-02`).
    let mut prio_info: Option<(usize, u32, u32, ReactionNodeId, ReactionNodeId)> = None;
    for (idx, step) in steps.iter().enumerate() {
        if let (
            DepNode::Reaction(r1),
            DepEdgeKind::Priority { p1, p2 },
            DepNode::Reaction(r2),
        ) = (step.from, step.edge, step.to)
        {
            prio_info = Some((idx, p1, p2, r1, r2));
            break;
        }
    }

    let mut violation = if !rx_names.is_empty() {
        format!(
            "Instantaneous causality cycle detected in `γ_N({})` ({}): {}.",
            hierarchy.root_decl_name,
            rx_names.join(" -> "),
            trace
        )
    } else {
        format!(
            "Instantaneous port connection loop detected in `G_dep({})`: {}.",
            hierarchy.root_decl_name, trace
        )
    };

    let (diag_span, repairs) = if let Some((p_idx, p1, p2, r1_id, r2_id)) = prio_info {
        let r1 = &hierarchy.reactions[r1_id.0];
        let r2 = &hierarchy.reactions[r2_id.0];
        let owner_inst = &hierarchy.instances[r1.owner.0];

        // Look at incoming port before `r1` and outgoing port after `r2` along the cycle.
        let prev_step = &steps[(p_idx + steps.len() - 1) % steps.len()];
        let next_step = &steps[(p_idx + 1) % steps.len()];
        if let (DepNode::Port(in_pid), DepNode::Port(out_pid)) = (prev_step.from, next_step.to) {
            let in_p = &hierarchy.ports[in_pid.0];
            let out_p = &hierarchy.ports[out_pid.0];
            violation.push_str(&format!(
                " Internal priority `{} < {}` induces causality feedthrough `{} ∈ δ_{}({})`.",
                p1, p2, out_p.qualified_name, owner_inst.decl_name, in_p.qualified_name
            ));
        }

        let mut reps = vec![
            format!(
                "Reorder priorities in `{}` so `{}` has `priority {}` and `{}` has `priority {}`",
                owner_inst.decl_name, r2.decl.name, p1, r1.decl.name, p2
            ),
            format!(
                "remove unused `state` from `{}` and mark `{}` as `stateless` (`P = *`)",
                r2.decl.name, r2.decl.name
            ),
            format!(
                "split `{}` state across two disjoint child reactors",
                owner_inst.decl_name
            ),
            "if true feedback is intended, break the feedback wire with a `logical action` (`(0, 1)` microstep delay)".to_string(),
        ];
        if r2.decl.state_flow.is_none() {
            reps.swap(0, 1);
        }
        (r2.decl.span.clone(), reps)
    } else {
        // Find a wire step in the cycle if one exists to offer a concrete feedback action suggestion.
        let wire_desc = steps
            .iter()
            .find(|s| s.edge == DepEdgeKind::Wire)
            .map(|s| {
                format!(
                    "`{} -> {}`",
                    format_dep_node(hierarchy, s.from),
                    format_dep_node(hierarchy, s.to)
                )
            })
            .unwrap_or_else(|| "the feedback path".to_string());
        let span = steps[0].span.clone();
        let reps = vec![
            format!(
                "Break {} with a `logical action` (`(0, 1)` microstep delay) so feedback targets `(t, m + 1)`",
                wire_desc
            ),
            "restructure reaction `triggers`/`sources` and `effects` to eliminate direct algebraic feedthrough".to_string(),
        ];
        (span, reps)
    };

    Diagnostic::new(CAUSALITY_CYCLE_CODE, diag_span, violation)
        .with_repairs(repairs)
        .with_blind_spot(CAUSALITY_BLIND_SPOT)
}

fn synthesize_schedule(
    hierarchy: &FlattenedHierarchy,
    dep: &DepGraph,
    root_feedthrough: BTreeMap<String, BTreeSet<String>>,
    interfaces: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
) -> CausalitySchedule {
    let n_rx = hierarchy.reactions.len();
    let mut preds: Vec<BTreeSet<ReactionNodeId>> = vec![BTreeSet::new(); n_rx];
    let mut succs: Vec<BTreeSet<ReactionNodeId>> = vec![BTreeSet::new(); n_rx];

    // Contract `V_P` in `G_dep` to construct `γ_N`: for each reaction `u`, BFS across port nodes
    // (plus direct reaction->reaction priority edges) to find immediate/reachable downstream reactions.
    for (u_idx, succ_set) in succs.iter_mut().enumerate() {
        let u_rid = ReactionNodeId(u_idx);
        let mut visited_ports = vec![false; dep.num_ports];
        let mut port_q = VecDeque::new();

        for &(nxt, _, _) in &dep.adj[u_idx] {
            match dep.decode(nxt) {
                DepNode::Reaction(v_rid) if v_rid != u_rid => {
                    succ_set.insert(v_rid);
                    preds[v_rid.0].insert(u_rid);
                }
                DepNode::Port(pid) if !visited_ports[pid.0] => {
                    visited_ports[pid.0] = true;
                    port_q.push_back(pid);
                }
                _ => {}
            }
        }

        while let Some(pid) = port_q.pop_front() {
            let p_vtx = dep.port_idx(pid);
            for &(nxt, _, _) in &dep.adj[p_vtx] {
                match dep.decode(nxt) {
                    DepNode::Reaction(v_rid) if v_rid != u_rid => {
                        succ_set.insert(v_rid);
                        preds[v_rid.0].insert(u_rid);
                    }
                    DepNode::Port(next_pid) if !visited_ports[next_pid.0] => {
                        visited_ports[next_pid.0] = true;
                        port_q.push_back(next_pid);
                    }
                    _ => {}
                }
            }
        }
    }

    // Kahn topological sort & level calculation `l(n)`.
    let mut in_deg: Vec<usize> = preds.iter().map(BTreeSet::len).collect();
    let mut levels: Vec<u32> = vec![0; n_rx];
    let mut ready: BTreeSet<ReactionNodeId> = BTreeSet::new();
    for (idx, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            ready.insert(ReactionNodeId(idx));
        }
    }

    let mut topo_order = Vec::with_capacity(n_rx);
    while let Some(u) = ready.pop_first() {
        let lvl = preds[u.0]
            .iter()
            .map(|p| levels[p.0] + 1)
            .max()
            .unwrap_or(0);
        levels[u.0] = lvl;
        topo_order.push(u);

        for &v in &succs[u.0] {
            in_deg[v.0] -= 1;
            if in_deg[v.0] == 0 {
                ready.insert(v);
            }
        }
    }

    // Sort `topo_order` by `(level, id)` so all level-0 reactions appear before level-1, etc.
    topo_order.sort_by_key(|rid| (levels[rid.0], rid.0));

    // Greedy path-cover chain assignment `c(n)` and 64-bit `i_anc(n)` computation:
    // 1. Prefer extending an immediate same-reactor priority predecessor whose chain tail is free.
    // 2. Otherwise extend the highest-level causal predecessor whose chain tail is free.
    // 3. Otherwise allocate a fresh chain ID `W`.
    let mut chain_ids: Vec<u32> = vec![0; n_rx];
    let mut tail_extended: Vec<bool> = vec![false; n_rx];
    let mut chain_masks: Vec<u64> = vec![0; n_rx];
    let mut strict_masks: Vec<u64> = vec![0; n_rx];
    let mut next_chain: u32 = 0;

    for &rid in &topo_order {
        let r_inst = &hierarchy.reactions[rid.0];

        // Candidate 1: same-reactor priority predecessor with maximal priority `< P(rid)`.
        let same_reactor_pred = match r_inst.decl.priority {
            Priority::Ordered(k) => preds[rid.0]
                .iter()
                .copied()
                .filter(|p| {
                    let pr = &hierarchy.reactions[p.0];
                    pr.owner == r_inst.owner
                        && !tail_extended[p.0]
                        && matches!(pr.decl.priority, Priority::Ordered(pk) if pk < k)
                })
                .max_by_key(|p| match hierarchy.reactions[p.0].decl.priority {
                    Priority::Ordered(pk) => pk,
                    Priority::Stateless => 0,
                }),
            Priority::Stateless => None,
        };

        let chosen_pred = same_reactor_pred.or_else(|| {
            preds[rid.0]
                .iter()
                .copied()
                .filter(|p| !tail_extended[p.0])
                .max_by_key(|p| (levels[p.0], std::cmp::Reverse(p.0)))
        });

        let cid = if let Some(p) = chosen_pred {
            tail_extended[p.0] = true;
            chain_ids[p.0]
        } else {
            let c = next_chain;
            next_chain += 1;
            c
        };
        chain_ids[rid.0] = cid;

        let mut anc_strict = 0u64;
        for &p in &preds[rid.0] {
            anc_strict |= chain_masks[p.0];
        }
        let self_bit = 1u64 << (cid % 64);
        strict_masks[rid.0] = anc_strict;
        chain_masks[rid.0] = self_bit | anc_strict;
    }

    let max_level = levels.iter().copied().max().unwrap_or(0);
    let reactions = (0..n_rx)
        .map(|idx| {
            let r = &hierarchy.reactions[idx];
            ScheduledReaction {
                id: r.id,
                qualified_name: r.qualified_name.clone(),
                instance_id: r.owner,
                priority: r.decl.priority,
                level: levels[idx],
                chain_id: chain_ids[idx],
                chain_mask: chain_masks[idx],
                anc_mask_strict: strict_masks[idx],
                predecessors: preds[idx].iter().copied().collect(),
                successors: succs[idx].iter().copied().collect(),
            }
        })
        .collect();

    CausalitySchedule {
        reactions,
        topological_order: topo_order,
        num_chains: next_chain,
        max_level,
        root_feedthrough,
        interfaces,
    }
}
