//! Stage 3 Linearity-Preserving Two-Phase Interprocedural Neededness &
//! Dead-Parameter Elimination (`specs/003-horn-verification.md` §3).
//!
//! Extends Gange et al. (*TPLP*, 2015, §5) to `LPVM_L`'s linear capabilities:
//! - **Phase 1 (Bottom-Up SCC Summary)**: Computes `(has_eff, Imp, Id)` per
//!   procedure with virtual `eff` pseudo-output (`close_handle` and effectful
//!   guards), 2-literal Boolean neededness implications `out_j -> in_i` and
//!   `eff -> in_i`, and linear carrier-identity pairs `(out_j ≡_id in_i)`.
//! - **Phase 2 (Top-Down Backward Marking & Specialization)**: Collapses
//!   unneeded capability-threading observers (`DCE-PureObserver`: `len_buf`,
//!   `len_list`, `get_buf`, `inspect_tag`), strips framed linear passthroughs
//!   (`DCE-CarrierId`) and dead `Unrestricted` inputs/outputs, and retains all
//!   `effect_root` finalizers (`DCE-EffectRoot`) while preserving exact single
//!   consumption of every linear register (`DCE-LinGuard`).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{
    LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, PosTerm,
    ProcContracts, RelAtom, TypedReg,
};

use crate::verifier::{compute_call_sccs, PrimEffectClass, PrimRegistry};

/// Relational Phase-1 neededness and carrier-identity summary for one `LpvmProc`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcNeedSummary {
    /// `true` iff this procedure transitively invokes an `effect_root` primitive.
    pub has_eff: bool,
    /// Input indices `i` implied by `eff` (`(eff -> in_i) ∈ Imp_p`).
    pub imp_eff: BTreeSet<usize>,
    /// For each output `j`, input indices `i` implied by `out_j` (`(out_j -> in_i) ∈ Imp_p`).
    pub imp_out: Vec<BTreeSet<usize>>,
    /// Linear carrier-identity pairs `(out_j, in_i)` (`(out_j ≡_id in_i) ∈ Id_p`).
    pub id_pairs: Vec<(usize, usize)>,
}

impl ProcNeedSummary {
    fn empty(num_outputs: usize) -> Self {
        Self {
            has_eff: false,
            imp_eff: BTreeSet::new(),
            imp_out: vec![BTreeSet::new(); num_outputs],
            id_pairs: Vec::new(),
        }
    }

    fn id_in_for_out(&self, out_j: usize) -> Option<usize> {
        self.id_pairs
            .iter()
            .find_map(|&(oj, ii)| if oj == out_j { Some(ii) } else { None })
    }

    fn has_id_out(&self, out_j: usize) -> bool {
        self.id_in_for_out(out_j).is_some()
    }

    fn has_id_in(&self, in_i: usize) -> bool {
        self.id_pairs.iter().any(|&(_, ii)| ii == in_i)
    }
}

/// Computes Phase-1 bottom-up relational summaries `(has_eff, Imp, Id)` across
/// all procedures in `module`.
pub fn summarize_module_neededness(
    module: &LpvmModule,
    registry: &PrimRegistry,
) -> Vec<ProcNeedSummary> {
    let n = module.procs.len();
    let mut name_to_idx = BTreeMap::new();
    for (idx, p) in module.procs.iter().enumerate() {
        name_to_idx.insert(p.name.as_str(), idx);
    }

    let sccs = compute_call_sccs(module);
    let mut summaries: Vec<ProcNeedSummary> = module
        .procs
        .iter()
        .map(|p| ProcNeedSummary::empty(p.outputs.len()))
        .collect();

    for scc in &sccs {
        // Step 1A: Least fixpoint `μ` for `(has_eff, imp_eff, imp_out)` with `id_pairs = ∅`.
        run_imp_lfp(module, registry, &name_to_idx, &scc.members, &mut summaries);

        // Step 1B: Greatest fixpoint `ν` for linear carrier identities `Id_p`.
        let mut candidate_ids: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for &p_idx in &scc.members {
            let proc_ir = &module.procs[p_idx];
            let sum = &summaries[p_idx];
            let mut cands = Vec::new();
            for (j, out_reg) in proc_ir.outputs.iter().enumerate() {
                if !out_reg.ty.is_linear() {
                    continue;
                }
                for (i, in_reg) in proc_ir.inputs.iter().enumerate() {
                    if in_reg.ty == out_reg.ty
                        && !sum.imp_eff.contains(&i)
                        && sum
                            .imp_out
                            .iter()
                            .enumerate()
                            .all(|(k, deps)| k == j || !deps.contains(&i))
                    {
                        cands.push((j, i));
                    }
                }
            }
            candidate_ids.insert(p_idx, cands);
        }

        loop {
            for (&p_idx, pairs) in &candidate_ids {
                summaries[p_idx].id_pairs = pairs.clone();
            }
            let mut changed = false;
            for &p_idx in &scc.members {
                let proc_ir = &module.procs[p_idx];
                let current = summaries[p_idx].id_pairs.clone();
                let mut filtered = Vec::new();
                let mut used_inputs = BTreeSet::new();

                for (out_j, in_i) in current {
                    if used_inputs.contains(&in_i) {
                        changed = true;
                        continue;
                    }
                    if check_carrier_identity_paths(
                        proc_ir,
                        out_j,
                        in_i,
                        registry,
                        &name_to_idx,
                        &summaries,
                    ) {
                        used_inputs.insert(in_i);
                        filtered.push((out_j, in_i));
                    } else {
                        changed = true;
                    }
                }
                candidate_ids.insert(p_idx, filtered);
            }
            if !changed {
                break;
            }
        }

        for (p_idx, pairs) in candidate_ids {
            summaries[p_idx].id_pairs = pairs;
        }

        // Refresh `(has_eff, imp_eff, imp_out)` incorporating `id_pairs`.
        run_imp_lfp(module, registry, &name_to_idx, &scc.members, &mut summaries);
    }

    debug_assert_eq!(summaries.len(), n);
    summaries
}

fn run_imp_lfp(
    module: &LpvmModule,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    scc_members: &[usize],
    summaries: &mut [ProcNeedSummary],
) {
    loop {
        let mut changed = false;
        for &p_idx in scc_members {
            let proc_ir = &module.procs[p_idx];
            let next_eff = body_has_eff(&proc_ir.body, registry, name_to_idx, summaries);

            let next_imp_eff = if next_eff {
                let (live_eff, _) = sim_body_needed(
                    &proc_ir.body,
                    &BTreeSet::new(),
                    true,
                    registry,
                    name_to_idx,
                    summaries,
                );
                input_indices_in_set(&proc_ir.inputs, &live_eff)
            } else {
                BTreeSet::new()
            };

            let mut next_imp_out = Vec::with_capacity(proc_ir.outputs.len());
            for out_reg in &proc_ir.outputs {
                let mut seed = BTreeSet::new();
                seed.insert(out_reg.name.clone());
                let (live_out, _) = sim_body_needed(
                    &proc_ir.body,
                    &seed,
                    false,
                    registry,
                    name_to_idx,
                    summaries,
                );
                next_imp_out.push(input_indices_in_set(&proc_ir.inputs, &live_out));
            }

            let cur = &mut summaries[p_idx];
            if cur.has_eff != next_eff
                || cur.imp_eff != next_imp_eff
                || cur.imp_out != next_imp_out
            {
                cur.has_eff = next_eff;
                cur.imp_eff = next_imp_eff;
                cur.imp_out = next_imp_out;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn input_indices_in_set(inputs: &[TypedReg], live: &BTreeSet<String>) -> BTreeSet<usize> {
    inputs
        .iter()
        .enumerate()
        .filter_map(|(i, r)| if live.contains(&r.name) { Some(i) } else { None })
        .collect()
}

fn body_has_eff(
    body: &LpvmBody,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
) -> bool {
    for goal in &body.goals {
        match goal {
            LpvmGoal::PrimOp { op, .. } => {
                if registry.effect_class(op) == PrimEffectClass::EffectRoot {
                    return true;
                }
            }
            LpvmGoal::Call { callee, .. } => {
                if let Some(&q_idx) = name_to_idx.get(callee.as_str()) {
                    if summaries[q_idx].has_eff {
                        return true;
                    }
                } else if registry.effect_class(callee) == PrimEffectClass::EffectRoot {
                    return true;
                }
            }
            _ => {}
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        body_has_eff(on_true, registry, name_to_idx, summaries)
            || body_has_eff(on_false, registry, name_to_idx, summaries)
    } else {
        false
    }
}

/// Simulates right-to-left neededness over `body` for Phase-1 summary inference,
/// returning `(live_entry_regs, retained_any_goal_or_switch)`.
fn sim_body_needed(
    body: &LpvmBody,
    seed_out: &BTreeSet<String>,
    need_eff: bool,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
) -> (BTreeSet<String>, bool) {
    let (mut live, mut retained_any) = match &body.end {
        LpvmEnd::Done => (seed_out.clone(), false),
        LpvmEnd::SwitchCmp {
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            let (live_t, ret_t) =
                sim_body_needed(on_true, seed_out, need_eff, registry, name_to_idx, summaries);
            let (live_f, ret_f) =
                sim_body_needed(on_false, seed_out, need_eff, registry, name_to_idx, summaries);
            let switch_active = ret_t || ret_f || live_t != live_f;
            if switch_active {
                let mut merged = live_t;
                merged.extend(live_f);
                add_val_reg(&mut merged, lhs);
                add_val_reg(&mut merged, rhs);
                (merged, true)
            } else {
                (live_t, false)
            }
        }
    };

    for goal in body.goals.iter().rev() {
        match goal {
            LpvmGoal::AssertCmp { lhs, rhs, .. } => {
                // Stage 2 erases `AssertCmp` prior to Stage 3; if still present,
                // keep its scalar operands live.
                retained_any = true;
                add_val_reg(&mut live, lhs);
                add_val_reg(&mut live, rhs);
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                sim_prim_needed(
                    op,
                    inputs,
                    outputs,
                    need_eff,
                    registry,
                    &mut live,
                    &mut retained_any,
                );
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(&q_idx) = name_to_idx.get(callee.as_str()) {
                    let sum_q = &summaries[q_idx];
                    for &(out_j, in_i) in &sum_q.id_pairs {
                        if let (Some(LpvmVal::Reg(in_c)), Some(out_c)) =
                            (inputs.get(in_i), outputs.get(out_j))
                        {
                            if live.remove(&out_c.name) {
                                live.insert(in_c.clone());
                            }
                        }
                    }
                    let needed_outs: Vec<usize> = outputs
                        .iter()
                        .enumerate()
                        .filter(|&(j, o)| !sum_q.has_id_out(j) && live.contains(&o.name))
                        .map(|(j, _)| j)
                        .collect();
                    for o in outputs {
                        live.remove(&o.name);
                    }
                    let eff_active = need_eff && sum_q.has_eff;
                    if eff_active || !needed_outs.is_empty() {
                        retained_any = true;
                        if eff_active {
                            for &in_i in &sum_q.imp_eff {
                                if let Some(v) = inputs.get(in_i) {
                                    add_val_reg(&mut live, v);
                                }
                            }
                        }
                        for j in needed_outs {
                            for &in_i in &sum_q.imp_out[j] {
                                if let Some(v) = inputs.get(in_i) {
                                    add_val_reg(&mut live, v);
                                }
                            }
                        }
                    }
                } else {
                    sim_prim_needed(
                        callee,
                        inputs,
                        outputs,
                        need_eff,
                        registry,
                        &mut live,
                        &mut retained_any,
                    );
                }
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                if !live.contains(&tag_out.name) {
                    if live.remove(&sum_out.name) {
                        live.insert(sum_in.clone());
                    }
                } else {
                    retained_any = true;
                    live.remove(&tag_out.name);
                    live.remove(&sum_out.name);
                    live.insert(sum_in.clone());
                }
            }
            LpvmGoal::UnpackInl { sum_in, out }
            | LpvmGoal::UnpackInr { sum_in, out } => {
                let needed = out.as_ref().is_some_and(|o| live.contains(&o.name));
                if needed {
                    retained_any = true;
                    if let Some(o) = out {
                        live.remove(&o.name);
                    }
                    live.insert(sum_in.clone());
                }
            }
            LpvmGoal::PackInl { in_val, sum_out }
            | LpvmGoal::PackInr { in_val, sum_out } => {
                if live.remove(&sum_out.name) {
                    retained_any = true;
                    if let Some(v) = in_val {
                        add_val_reg(&mut live, v);
                    }
                }
            }
            LpvmGoal::PackPair {
                left,
                right,
                pair_out,
            } => {
                if live.remove(&pair_out.name) {
                    retained_any = true;
                    add_val_reg(&mut live, left);
                    add_val_reg(&mut live, right);
                }
            }
            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } => {
                if live.contains(&left_out.name) || live.contains(&right_out.name) {
                    retained_any = true;
                    live.remove(&left_out.name);
                    live.remove(&right_out.name);
                    live.insert(pair_in.clone());
                }
            }
        }
    }

    (live, retained_any)
}

fn sim_prim_needed(
    op: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    need_eff: bool,
    registry: &PrimRegistry,
    live: &mut BTreeSet<String>,
    retained_any: &mut bool,
) {
    match registry.effect_class(op) {
        PrimEffectClass::EffectRoot => {
            if need_eff {
                *retained_any = true;
                for o in outputs {
                    live.remove(&o.name);
                }
                for v in inputs {
                    add_val_reg(live, v);
                }
            }
        }
        PrimEffectClass::PureObserver {
            carrier_in,
            carrier_out,
        } => {
            let other_needed = outputs
                .iter()
                .enumerate()
                .any(|(k, o)| k != carrier_out && live.contains(&o.name));
            if !other_needed {
                if let (Some(LpvmVal::Reg(in_c)), Some(out_c)) =
                    (inputs.get(carrier_in), outputs.get(carrier_out))
                {
                    if live.remove(&out_c.name) {
                        live.insert(in_c.clone());
                    }
                }
            } else {
                *retained_any = true;
                for o in outputs {
                    live.remove(&o.name);
                }
                for v in inputs {
                    add_val_reg(live, v);
                }
            }
        }
        PrimEffectClass::Pure => {
            let any_needed = outputs.iter().any(|o| live.contains(&o.name));
            if any_needed {
                *retained_any = true;
                for o in outputs {
                    live.remove(&o.name);
                }
                for v in inputs {
                    add_val_reg(live, v);
                }
            }
        }
    }
}

/// Checks whether `proc_ir.outputs[out_j]` is bound exclusively to `proc_ir.inputs[in_i]`
/// along every root-to-leaf path (through direct bindings, unused-observer carriers, or
/// candidate `Id_q` passthroughs).
fn check_carrier_identity_paths(
    proc_ir: &LpvmProc,
    out_j: usize,
    in_i: usize,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
) -> bool {
    // Collect all registers needed inside `proc_ir` for every output `k != out_j` and `eff`.
    let mut other_seed = BTreeSet::new();
    for (k, o) in proc_ir.outputs.iter().enumerate() {
        if k != out_j {
            other_seed.insert(o.name.clone());
        }
    }
    let mut all_needed_other = BTreeSet::new();
    collect_all_needed_at_every_point(
        &proc_ir.body,
        &other_seed,
        true,
        registry,
        name_to_idx,
        summaries,
        &mut all_needed_other,
    );

    let target_out_name = &proc_ir.outputs[out_j].name;
    let mut origin = BTreeMap::new();
    origin.insert(proc_ir.inputs[in_i].name.clone(), in_i);

    verify_carrier_on_body(
        &proc_ir.body,
        target_out_name,
        in_i,
        &all_needed_other,
        registry,
        name_to_idx,
        summaries,
        &origin,
    )
}

fn collect_all_needed_at_every_point(
    body: &LpvmBody,
    seed_out: &BTreeSet<String>,
    need_eff: bool,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
    acc: &mut BTreeSet<String>,
) -> (BTreeSet<String>, bool) {
    acc.extend(seed_out.iter().cloned());
    let (mut live, mut retained_any) = match &body.end {
        LpvmEnd::Done => (seed_out.clone(), false),
        LpvmEnd::SwitchCmp {
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            let (lt, rt) = collect_all_needed_at_every_point(
                on_true,
                seed_out,
                need_eff,
                registry,
                name_to_idx,
                summaries,
                acc,
            );
            let (lf, rf) = collect_all_needed_at_every_point(
                on_false,
                seed_out,
                need_eff,
                registry,
                name_to_idx,
                summaries,
                acc,
            );
            if rt || rf || lt != lf {
                let mut m = lt;
                m.extend(lf);
                add_val_reg(&mut m, lhs);
                add_val_reg(&mut m, rhs);
                acc.extend(m.iter().cloned());
                (m, true)
            } else {
                (lt, false)
            }
        }
    };

    for idx in (0..body.goals.len()).rev() {
        let single_body = LpvmBody {
            goals: vec![body.goals[idx].clone()],
            end: LpvmEnd::Done,
        };
        let (next_live, step_ret) = sim_body_needed(
            &single_body,
            &live,
            need_eff,
            registry,
            name_to_idx,
            summaries,
        );
        if step_ret {
            retained_any = true;
        }
        acc.extend(next_live.iter().cloned());
        live = next_live;
    }

    (live, retained_any)
}

#[allow(clippy::too_many_arguments)]
fn verify_carrier_on_body(
    body: &LpvmBody,
    target_out: &str,
    expected_in: usize,
    all_needed_other: &BTreeSet<String>,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
    origin: &BTreeMap<String, usize>,
) -> bool {
    let mut cur_origin = origin.clone();

    for goal in &body.goals {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                update_carrier_origin_prim(
                    op,
                    inputs,
                    outputs,
                    all_needed_other,
                    registry,
                    &mut cur_origin,
                );
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(&q_idx) = name_to_idx.get(callee.as_str()) {
                    let sum_q = &summaries[q_idx];
                    for &(oj, ii) in &sum_q.id_pairs {
                        if let (Some(LpvmVal::Reg(src)), Some(dst)) =
                            (inputs.get(ii), outputs.get(oj))
                        {
                            if let Some(&orig) = cur_origin.get(src) {
                                cur_origin.insert(dst.name.clone(), orig);
                            }
                        }
                    }
                } else {
                    update_carrier_origin_prim(
                        callee,
                        inputs,
                        outputs,
                        all_needed_other,
                        registry,
                        &mut cur_origin,
                    );
                }
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } if !all_needed_other.contains(&tag_out.name) => {
                if let Some(&orig) = cur_origin.get(sum_in) {
                    cur_origin.insert(sum_out.name.clone(), orig);
                }
            }
            _ => {}
        }
    }

    match &body.end {
        LpvmEnd::Done => cur_origin.get(target_out) == Some(&expected_in),
        LpvmEnd::SwitchCmp {
            on_true, on_false, ..
        } => {
            verify_carrier_on_body(
                on_true,
                target_out,
                expected_in,
                all_needed_other,
                registry,
                name_to_idx,
                summaries,
                &cur_origin,
            ) && verify_carrier_on_body(
                on_false,
                target_out,
                expected_in,
                all_needed_other,
                registry,
                name_to_idx,
                summaries,
                &cur_origin,
            )
        }
    }
}

fn update_carrier_origin_prim(
    op: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    all_needed_other: &BTreeSet<String>,
    registry: &PrimRegistry,
    cur_origin: &mut BTreeMap<String, usize>,
) {
    if let PrimEffectClass::PureObserver {
        carrier_in,
        carrier_out,
    } = registry.effect_class(op)
    {
        let other_used = outputs
            .iter()
            .enumerate()
            .any(|(k, o)| k != carrier_out && all_needed_other.contains(&o.name));
        if !other_used {
            if let (Some(LpvmVal::Reg(src)), Some(dst)) =
                (inputs.get(carrier_in), outputs.get(carrier_out))
            {
                if let Some(&orig) = cur_origin.get(src) {
                    cur_origin.insert(dst.name.clone(), orig);
                }
            }
        }
    }
}

/// Stage 3: Runs 2-phase linearity-preserving neededness & dead-parameter
/// elimination using built-in primitives.
///
/// If `public_roots` is empty, all procedures in `module` are treated as
/// exported roots (preserving external signatures while still applying
/// intra-procedural `DCE-PureObserver` and dead pure-goal elimination).
pub fn optimize_neededness(module: &LpvmModule, public_roots: &[&str]) -> LpvmModule {
    optimize_neededness_with_registry(module, public_roots, &PrimRegistry::with_builtins())
}

/// Stage 3: Runs 2-phase linearity-preserving neededness & dead-parameter
/// elimination using a custom [`PrimRegistry`].
pub fn optimize_neededness_with_registry(
    module: &LpvmModule,
    public_roots: &[&str],
    registry: &PrimRegistry,
) -> LpvmModule {
    if module.procs.is_empty() {
        return module.clone();
    }

    let summaries = summarize_module_neededness(module, registry);
    let mut name_to_idx = BTreeMap::new();
    for (idx, p) in module.procs.iter().enumerate() {
        name_to_idx.insert(p.name.as_str(), idx);
    }

    let root_set: BTreeSet<&str> = if public_roots.is_empty() {
        module.procs.iter().map(|p| p.name.as_str()).collect()
    } else {
        public_roots.iter().copied().collect()
    };

    // Phase 2A: Compute reachable procedures and kept input/output masks via least fixpoint.
    let mut plan = SpecializationPlan::new(module, &summaries, &root_set);
    plan.solve(module, registry, &name_to_idx, &summaries);

    // Phase 2B: Rewrite every reachable procedure body & signature right-to-left.
    let mut out_procs = Vec::new();
    let mut id_helpers: BTreeMap<String, PlainType> = BTreeMap::new();
    for (p_idx, proc_ir) in module.procs.iter().enumerate() {
        if !plan.reachable[p_idx] {
            continue;
        }
        let rewritten = rewrite_proc(
            proc_ir,
            p_idx,
            registry,
            &name_to_idx,
            &summaries,
            &plan,
            &mut id_helpers,
        );
        out_procs.push(rewritten);
    }

    for (helper_name, ty) in id_helpers {
        if !out_procs.iter().any(|p| p.name == helper_name) {
            out_procs.push(LpvmProc::new(
                helper_name,
                vec![TypedReg::new("v_0", ty.clone())],
                vec![TypedReg::new("v_0", ty)],
                LpvmBody::done(Vec::new()),
            ));
        }
    }

    LpvmModule { procs: out_procs }
}

struct SpecializationPlan {
    is_root: Vec<bool>,
    reachable: Vec<bool>,
    kept_in: Vec<Vec<bool>>,
    kept_out: Vec<Vec<bool>>,
    stripped_id: Vec<Vec<(usize, usize)>>,
}

struct PropagateCtx<'a> {
    module: &'a LpvmModule,
    registry: &'a PrimRegistry,
    name_to_idx: &'a BTreeMap<&'a str, usize>,
    summaries: &'a [ProcNeedSummary],
    reg_types: &'a BTreeMap<String, PlainType>,
}

fn collect_reg_types(proc_ir: &LpvmProc) -> BTreeMap<String, PlainType> {
    let mut map = BTreeMap::new();
    for inp in &proc_ir.inputs {
        map.insert(inp.name.clone(), inp.ty.clone());
    }
    collect_reg_types_in_body(&proc_ir.body, &mut map);
    map
}

fn collect_reg_types_in_body(body: &LpvmBody, map: &mut BTreeMap<String, PlainType>) {
    for goal in &body.goals {
        for def in goal.defined_regs() {
            map.insert(def.name.clone(), def.ty.clone());
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_reg_types_in_body(on_true, map);
        collect_reg_types_in_body(on_false, map);
    }
}

/// `DCE-LinSumUnpack` retention predicate (`specs/019-generic-adts.md` §5.2, `BUG-012`):
/// retains `UnpackInl`/`UnpackInr` whenever `sum_in` has a linear `PlainType` (even if
/// the unpacked payload is dead and unrestricted) OR `out` is live/linear.
fn keep_lin_sum_unpack(
    sum_in: &str,
    out: &Option<TypedReg>,
    live: &BTreeSet<String>,
    reg_types: &BTreeMap<String, PlainType>,
) -> bool {
    let sum_is_linear = match reg_types.get(sum_in) {
        Some(ty) => ty.is_linear(),
        None => true,
    };
    sum_is_linear
        || out
            .as_ref()
            .is_some_and(|o| live.contains(&o.name) || o.ty.is_linear())
}

impl SpecializationPlan {
    fn new(
        module: &LpvmModule,
        summaries: &[ProcNeedSummary],
        root_set: &BTreeSet<&str>,
    ) -> Self {
        let n = module.procs.len();
        let mut is_root = vec![false; n];
        let mut reachable = vec![false; n];
        let mut kept_in = Vec::with_capacity(n);
        let mut kept_out = Vec::with_capacity(n);
        let mut stripped_id = Vec::with_capacity(n);

        for (idx, p) in module.procs.iter().enumerate() {
            let root = root_set.contains(p.name.as_str());
            is_root[idx] = root;
            reachable[idx] = root;
            if root {
                kept_in.push(vec![true; p.inputs.len()]);
                kept_out.push(vec![true; p.outputs.len()]);
                stripped_id.push(Vec::new());
            } else {
                let sum = &summaries[idx];
                stripped_id.push(sum.id_pairs.clone());
                // `DCE-LinGuard`: any non-`Id_q` linear input or output must stay kept!
                kept_in.push(
                    p.inputs
                        .iter()
                        .enumerate()
                        .map(|(i, r)| r.ty.is_linear() && !sum.has_id_in(i))
                        .collect(),
                );
                kept_out.push(
                    p.outputs
                        .iter()
                        .enumerate()
                        .map(|(j, r)| r.ty.is_linear() && !sum.has_id_out(j))
                        .collect(),
                );
            }
        }

        Self {
            is_root,
            reachable,
            kept_in,
            kept_out,
            stripped_id,
        }
    }

    fn refresh_inputs(&mut self, p_idx: usize, proc_ir: &LpvmProc, sum: &ProcNeedSummary) -> bool {
        if self.is_root[p_idx] {
            return false;
        }
        let mut changed = false;
        for (i, inp) in proc_ir.inputs.iter().enumerate() {
            if self.stripped_id[p_idx].iter().any(|&(_, ii)| ii == i) {
                continue;
            }
            let should_keep = inp.ty.is_linear()
                || (sum.has_eff && sum.imp_eff.contains(&i))
                || self.kept_out[p_idx]
                    .iter()
                    .enumerate()
                    .any(|(j, &ko)| ko && sum.imp_out[j].contains(&i));
            if should_keep && !self.kept_in[p_idx][i] {
                self.kept_in[p_idx][i] = true;
                changed = true;
            }
        }
        changed
    }

    fn solve(
        &mut self,
        module: &LpvmModule,
        registry: &PrimRegistry,
        name_to_idx: &BTreeMap<&str, usize>,
        summaries: &[ProcNeedSummary],
    ) {
        let n = module.procs.len();
        let proc_reg_types: Vec<BTreeMap<String, PlainType>> =
            module.procs.iter().map(collect_reg_types).collect();
        loop {
            let mut changed = false;
            for p_idx in 0..n {
                if !self.reachable[p_idx] {
                    continue;
                }
                if self.refresh_inputs(p_idx, &module.procs[p_idx], &summaries[p_idx]) {
                    changed = true;
                }
                let proc_ir = &module.procs[p_idx];
                let mut seed = BTreeSet::new();
                for (j, out_reg) in proc_ir.outputs.iter().enumerate() {
                    if self.kept_out[p_idx][j] {
                        seed.insert(out_reg.name.clone());
                    }
                }
                let pctx = PropagateCtx {
                    module,
                    registry,
                    name_to_idx,
                    summaries,
                    reg_types: &proc_reg_types[p_idx],
                };
                if self.propagate_in_body(&proc_ir.body, &seed, &pctx).2 {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn propagate_in_body(
        &mut self,
        body: &LpvmBody,
        seed_out: &BTreeSet<String>,
        pctx: &PropagateCtx<'_>,
    ) -> (BTreeSet<String>, bool, bool) {
        let mut plan_changed = false;
        let (mut live, mut retained_any) = match &body.end {
            LpvmEnd::Done => (seed_out.clone(), false),
            LpvmEnd::SwitchCmp {
                lhs,
                rhs,
                on_true,
                on_false,
                ..
            } => {
                let (lt, rt, ct) = self.propagate_in_body(on_true, seed_out, pctx);
                let (lf, rf, cf) = self.propagate_in_body(on_false, seed_out, pctx);
                plan_changed |= ct || cf;
                if rt || rf || lt != lf {
                    let mut m = lt;
                    m.extend(lf);
                    add_val_reg(&mut m, lhs);
                    add_val_reg(&mut m, rhs);
                    (m, true)
                } else {
                    (lt, false)
                }
            }
        };

        for goal in body.goals.iter().rev() {
            match goal {
                LpvmGoal::Call {
                    callee,
                    inputs,
                    outputs,
                } if pctx.name_to_idx.contains_key(callee.as_str()) => {
                    let q_idx = pctx.name_to_idx[callee.as_str()];
                    let sum_q = &pctx.summaries[q_idx];

                    for &(oj, ii) in &self.stripped_id[q_idx] {
                        if let (Some(LpvmVal::Reg(in_c)), Some(out_c)) =
                            (inputs.get(ii), outputs.get(oj))
                        {
                            if live.remove(&out_c.name) {
                                live.insert(in_c.clone());
                            }
                        }
                    }

                    let site_demanded_outs: Vec<usize> = outputs
                        .iter()
                        .enumerate()
                        .filter(|&(j, o)| {
                            !self.stripped_id[q_idx].iter().any(|&(oj, _)| oj == j)
                                && (live.contains(&o.name) || o.ty.is_linear())
                        })
                        .map(|(j, _)| j)
                        .collect();

                    let has_linear_in = pctx.module.procs[q_idx]
                        .inputs
                        .iter()
                        .enumerate()
                        .any(|(i, r)| {
                            r.ty.is_linear()
                                && !self.stripped_id[q_idx].iter().any(|&(_, ii)| ii == i)
                        });

                    for o in outputs {
                        live.remove(&o.name);
                    }

                    let retain_call =
                        sum_q.has_eff || !site_demanded_outs.is_empty() || has_linear_in;
                    if retain_call {
                        retained_any = true;
                        if !self.reachable[q_idx] {
                            self.reachable[q_idx] = true;
                            plan_changed = true;
                        }
                        if !self.is_root[q_idx] {
                            for j in site_demanded_outs {
                                if !self.kept_out[q_idx][j] {
                                    self.kept_out[q_idx][j] = true;
                                    plan_changed = true;
                                }
                            }
                            if self.refresh_inputs(q_idx, &pctx.module.procs[q_idx], sum_q) {
                                plan_changed = true;
                            }
                        }
                        for (i, keep) in self.kept_in[q_idx].iter().enumerate() {
                            if *keep {
                                if let Some(v) = inputs.get(i) {
                                    add_val_reg(&mut live, v);
                                }
                            }
                        }
                    }
                }
                LpvmGoal::UnpackInl { sum_in, out } | LpvmGoal::UnpackInr { sum_in, out } => {
                    if keep_lin_sum_unpack(sum_in, out, &live, pctx.reg_types) {
                        retained_any = true;
                        if let Some(o) = out {
                            live.remove(&o.name);
                        }
                        live.insert(sum_in.clone());
                    }
                }
                other => {
                    let single = LpvmBody {
                        goals: vec![other.clone()],
                        end: LpvmEnd::Done,
                    };
                    let (next_live, step_ret) = sim_body_needed(
                        &single,
                        &live,
                        true,
                        pctx.registry,
                        pctx.name_to_idx,
                        pctx.summaries,
                    );
                    if step_ret {
                        retained_any = true;
                    }
                    live = next_live;
                }
            }
        }

        (live, retained_any, plan_changed)
    }
}

fn rewrite_proc(
    proc_ir: &LpvmProc,
    p_idx: usize,
    registry: &PrimRegistry,
    name_to_idx: &BTreeMap<&str, usize>,
    summaries: &[ProcNeedSummary],
    plan: &SpecializationPlan,
    id_helpers: &mut BTreeMap<String, PlainType>,
) -> LpvmProc {
    let new_inputs: Vec<TypedReg> = proc_ir
        .inputs
        .iter()
        .enumerate()
        .filter(|&(i, _)| plan.kept_in[p_idx][i])
        .map(|(_, r)| r.clone())
        .collect();

    let mut new_outputs: Vec<TypedReg> = proc_ir
        .outputs
        .iter()
        .enumerate()
        .filter(|&(j, _)| plan.kept_out[p_idx][j])
        .map(|(_, r)| r.clone())
        .collect();

    let mut init_head_map = BTreeMap::new();
    for out_reg in &new_outputs {
        init_head_map.insert(out_reg.name.clone(), out_reg.name.clone());
    }

    let reg_types = collect_reg_types(proc_ir);
    let rctx = RewriteCtx {
        registry,
        name_to_idx,
        summaries,
        plan,
        reg_types: &reg_types,
    };
    let pinned_heads = BTreeSet::new();
    let (new_body, _, final_head_map) = rewrite_body_backward(
        &proc_ir.body,
        &init_head_map,
        &pinned_heads,
        &rctx,
        id_helpers,
    );

    for out_reg in &mut new_outputs {
        if let Some(mapped) = final_head_map.get(&out_reg.name) {
            out_reg.name = mapped.clone();
        }
    }

    let new_contracts = filter_contracts(&proc_ir.contracts, &new_inputs, &new_outputs);

    LpvmProc {
        name: proc_ir.name.clone(),
        span: proc_ir.span.clone(),
        contracts: new_contracts,
        inputs: new_inputs,
        outputs: new_outputs,
        body: new_body,
    }
}

struct RewriteCtx<'a> {
    registry: &'a PrimRegistry,
    name_to_idx: &'a BTreeMap<&'a str, usize>,
    summaries: &'a [ProcNeedSummary],
    plan: &'a SpecializationPlan,
    reg_types: &'a BTreeMap<String, PlainType>,
}

/// Right-to-left body rewriter implementing `DCE-EffectRoot`, `DCE-PureObserver`,
/// `DCE-PureGoal`, `DCE-CarrierId`, `DCE-LinGuard`, and `DCE-LinSumUnpack`.
fn rewrite_body_backward(
    body: &LpvmBody,
    head_map_in: &BTreeMap<String, String>,
    pinned_heads: &BTreeSet<String>,
    rctx: &RewriteCtx<'_>,
    id_helpers: &mut BTreeMap<String, PlainType>,
) -> (LpvmBody, BTreeSet<String>, BTreeMap<String, String>) {
    let (mut cur_end, mut live, mut head_map) = match &body.end {
        LpvmEnd::Done => {
            let live_seed: BTreeSet<String> = head_map_in.values().cloned().collect();
            (LpvmEnd::Done, live_seed, head_map_in.clone())
        }
        LpvmEnd::SwitchCmp {
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let mut sub_helpers = BTreeMap::new();
            let (mut body_t, mut live_t, mut map_t) = rewrite_body_backward(
                on_true,
                head_map_in,
                pinned_heads,
                rctx,
                &mut sub_helpers,
            );
            let (mut body_f, mut live_f, map_f) = rewrite_body_backward(
                on_false,
                head_map_in,
                pinned_heads,
                rctx,
                &mut sub_helpers,
            );

            // Ensure both branches agree on any head-output coalescing; if one
            // branch coalesced a head output while the sibling computed it via a
            // mutating goal, pin the divergent head output and re-sweep cleanly.
            if map_t != map_f {
                sub_helpers.clear();
                let mut next_pinned = pinned_heads.clone();
                for k in head_map_in.keys() {
                    if map_t.get(k) != map_f.get(k) {
                        next_pinned.insert(k.clone());
                    }
                }
                (body_t, live_t, map_t) = rewrite_body_backward(
                    on_true,
                    head_map_in,
                    &next_pinned,
                    rctx,
                    &mut sub_helpers,
                );
                let map_f_re;
                (body_f, live_f, map_f_re) = rewrite_body_backward(
                    on_false,
                    head_map_in,
                    &next_pinned,
                    rctx,
                    &mut sub_helpers,
                );
                debug_assert_eq!(map_t, map_f_re);
            }
            id_helpers.extend(sub_helpers);

            let both_empty = body_t.goals.is_empty()
                && matches!(body_t.end, LpvmEnd::Done)
                && body_f.goals.is_empty()
                && matches!(body_f.end, LpvmEnd::Done)
                && live_t == live_f;

            if both_empty {
                (LpvmEnd::Done, live_t, map_t)
            } else {
                let mut merged_live = live_t;
                merged_live.extend(live_f);
                add_val_reg(&mut merged_live, lhs);
                add_val_reg(&mut merged_live, rhs);
                (
                    LpvmEnd::SwitchCmp {
                        op: *op,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                        on_true: Box::new(body_t),
                        on_false: Box::new(body_f),
                    },
                    merged_live,
                    map_t,
                )
            }
        }
    };

    let mut goals = body.goals.clone();
    let mut kept_rev: Vec<LpvmGoal> = Vec::new();

    for goal_idx in (0..goals.len()).rev() {
        let goal = goals[goal_idx].clone();
        match &goal {
            LpvmGoal::AssertCmp { lhs, rhs, .. } => {
                kept_rev.push(goal.clone());
                add_val_reg(&mut live, lhs);
                add_val_reg(&mut live, rhs);
            }

            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                rewrite_prim_step(
                    &goal,
                    op,
                    inputs,
                    outputs,
                    pinned_heads,
                    rctx.registry,
                    &mut kept_rev,
                    &mut cur_end,
                    &mut live,
                    &mut head_map,
                );
            }

            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(&q_idx) = rctx.name_to_idx.get(callee.as_str()) {
                    let sum_q = &rctx.summaries[q_idx];

                    // 1. Apply `DCE-CarrierId` `[r_j ↦ a_i]` for every stripped linear carrier pair!
                    for &(oj, ii) in &rctx.plan.stripped_id[q_idx] {
                        if let (Some(LpvmVal::Reg(in_c)), Some(out_c)) =
                            (inputs.get(ii), outputs.get(oj))
                        {
                            if is_pinned_target(&out_c.name, &head_map, pinned_heads) {
                                // `BUG-001` fix: `out_c` is pinned by an enclosing `SwitchCmp` join.
                                // First rewrite any downstream uses in `kept_rev`/`cur_end`, while
                                // preserving `head_map`'s pinned target name `out_c.name`.
                                if out_c.name != *in_c {
                                    for g in kept_rev.iter_mut() {
                                        subst_reg_in_goal_inputs(g, &out_c.name, in_c);
                                    }
                                    subst_reg_in_end(&mut cur_end, &out_c.name, in_c);
                                }
                                let used_elsewhere = live.contains(in_c)
                                    || head_map
                                        .iter()
                                        .any(|(_, v)| v == in_c && v != &out_c.name);
                                if !used_elsewhere
                                    && try_rename_earlier_def(&mut goals[..goal_idx], in_c, &out_c.name)
                                {
                                    // Local producer in the same branch block now defines `out_c.name` directly (`0` extra goals).
                                    live.insert(out_c.name.clone());
                                } else if out_c.name != *in_c {
                                    // `in_c` entered from outside this branch block: materialize a 1-to-1 identity move.
                                    let helper = dce_id_helper_name(&out_c.ty);
                                    id_helpers.insert(helper.clone(), out_c.ty.clone());
                                    live.remove(&out_c.name);
                                    live.insert(in_c.clone());
                                    kept_rev.push(LpvmGoal::Call {
                                        callee: helper,
                                        inputs: vec![LpvmVal::Reg(in_c.clone())],
                                        outputs: vec![out_c.clone()],
                                    });
                                }
                            } else {
                                apply_reg_subst_suffix(
                                    &out_c.name,
                                    in_c,
                                    &mut kept_rev,
                                    &mut cur_end,
                                    &mut live,
                                    &mut head_map,
                                );
                            }
                        }
                    }

                    // 2. Check whether this call site is retained (`has_eff_q` or needed kept outputs).
                    let needed_kept_out = outputs
                        .iter()
                        .enumerate()
                        .any(|(j, o)| rctx.plan.kept_out[q_idx][j] && (live.contains(&o.name) || o.ty.is_linear()));
                    let any_kept_linear_in = rctx.plan.kept_in[q_idx]
                        .iter()
                        .enumerate()
                        .any(|(i, &k)| k && inputs.get(i).is_some() && rctx.summaries[q_idx].imp_eff.contains(&i));

                    if sum_q.has_eff || needed_kept_out || any_kept_linear_in {
                        let new_call_inputs: Vec<LpvmVal> = inputs
                            .iter()
                            .enumerate()
                            .filter(|&(i, _)| rctx.plan.kept_in[q_idx][i])
                            .map(|(_, v)| v.clone())
                            .collect();
                        let new_call_outputs: Vec<TypedReg> = outputs
                            .iter()
                            .enumerate()
                            .filter(|&(j, _)| rctx.plan.kept_out[q_idx][j])
                            .map(|(_, r)| r.clone())
                            .collect();

                        for o in &new_call_outputs {
                            live.remove(&o.name);
                        }
                        for v in &new_call_inputs {
                            add_val_reg(&mut live, v);
                        }

                        kept_rev.push(LpvmGoal::Call {
                            callee: callee.clone(),
                            inputs: new_call_inputs,
                            outputs: new_call_outputs,
                        });
                    } else {
                        for (j, o) in outputs.iter().enumerate() {
                            if rctx.plan.kept_out[q_idx][j] {
                                live.remove(&o.name);
                            }
                        }
                    }
                } else {
                    rewrite_prim_step(
                        &goal,
                        callee,
                        inputs,
                        outputs,
                        pinned_heads,
                        rctx.registry,
                        &mut kept_rev,
                        &mut cur_end,
                        &mut live,
                        &mut head_map,
                    );
                }
            }

            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                let sum_pinned = is_pinned_target(&sum_out.name, &head_map, pinned_heads);
                if !live.contains(&tag_out.name) && !sum_pinned {
                    apply_reg_subst_suffix(
                        &sum_out.name,
                        sum_in,
                        &mut kept_rev,
                        &mut cur_end,
                        &mut live,
                        &mut head_map,
                    );
                } else {
                    live.remove(&tag_out.name);
                    live.remove(&sum_out.name);
                    live.insert(sum_in.clone());
                    kept_rev.push(goal.clone());
                }
            }

            LpvmGoal::UnpackInl { sum_in, out }
            | LpvmGoal::UnpackInr { sum_in, out } => {
                // `DCE-LinSumUnpack` (`specs/019-generic-adts.md` §5.2, `BUG-012`):
                // Retain unpacking whenever `sum_in` has a linear `PlainType` (even if
                // `out` is dead and unrestricted) OR `out` is live/linear.
                if keep_lin_sum_unpack(sum_in, out, &live, rctx.reg_types) {
                    if let Some(o) = out {
                        live.remove(&o.name);
                    }
                    live.insert(sum_in.clone());
                    kept_rev.push(goal.clone());
                }
            }

            LpvmGoal::PackInl { in_val, sum_out }
            | LpvmGoal::PackInr { in_val, sum_out } => {
                if live.contains(&sum_out.name) || sum_out.ty.is_linear() {
                    live.remove(&sum_out.name);
                    if let Some(v) = in_val {
                        add_val_reg(&mut live, v);
                    }
                    kept_rev.push(goal.clone());
                }
            }

            LpvmGoal::PackPair {
                left,
                right,
                pair_out,
            } => {
                if live.contains(&pair_out.name) || pair_out.ty.is_linear() {
                    live.remove(&pair_out.name);
                    add_val_reg(&mut live, left);
                    add_val_reg(&mut live, right);
                    kept_rev.push(goal.clone());
                }
            }

            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } => {
                if live.contains(&left_out.name)
                    || live.contains(&right_out.name)
                    || left_out.ty.is_linear()
                    || right_out.ty.is_linear()
                {
                    live.remove(&left_out.name);
                    live.remove(&right_out.name);
                    live.insert(pair_in.clone());
                    kept_rev.push(goal.clone());
                }
            }
        }
    }

    kept_rev.reverse();
    (
        LpvmBody {
            goals: kept_rev,
            end: cur_end,
        },
        live,
        head_map,
    )
}

#[allow(clippy::too_many_arguments)]
fn rewrite_prim_step(
    goal: &LpvmGoal,
    op: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    pinned_heads: &BTreeSet<String>,
    registry: &PrimRegistry,
    kept_rev: &mut Vec<LpvmGoal>,
    cur_end: &mut LpvmEnd,
    live: &mut BTreeSet<String>,
    head_map: &mut BTreeMap<String, String>,
) {
    match registry.effect_class(op) {
        PrimEffectClass::EffectRoot => {
            // `DCE-EffectRoot`: unconditionally retain and demand all input registers.
            for o in outputs {
                live.remove(&o.name);
            }
            for v in inputs {
                add_val_reg(live, v);
            }
            kept_rev.push(goal.clone());
        }
        PrimEffectClass::PureObserver {
            carrier_in,
            carrier_out,
        } => {
            let other_needed = outputs
                .iter()
                .enumerate()
                .any(|(k, o)| k != carrier_out && (live.contains(&o.name) || o.ty.is_linear()));
            let carrier_pinned = outputs
                .get(carrier_out)
                .is_some_and(|oc| is_pinned_target(&oc.name, head_map, pinned_heads));
            let carrier_collision = match (inputs.get(carrier_in), outputs.get(carrier_out)) {
                (Some(LpvmVal::Reg(in_c)), Some(out_c)) => {
                    // Prevent coalescing two distinct head outputs onto the exact same linear register.
                    head_map
                        .values()
                        .filter(|v| v.as_str() == out_c.name || v.as_str() == in_c.as_str())
                        .count()
                        > 1
                        && out_c.ty.is_linear()
                }
                _ => true,
            };

            if !other_needed && !carrier_pinned && !carrier_collision {
                // `DCE-PureObserver`: delete observer goal and coalesce `[out_c ↦ in_c]`!
                if let (Some(LpvmVal::Reg(in_c)), Some(out_c)) =
                    (inputs.get(carrier_in), outputs.get(carrier_out))
                {
                    apply_reg_subst_suffix(
                        &out_c.name,
                        in_c,
                        kept_rev,
                        cur_end,
                        live,
                        head_map,
                    );
                }
            } else {
                for o in outputs {
                    live.remove(&o.name);
                }
                for v in inputs {
                    add_val_reg(live, v);
                }
                kept_rev.push(goal.clone());
            }
        }
        PrimEffectClass::Pure => {
            // `DCE-PureGoal` + `DCE-LinGuard`: retain iff any output is needed or linear.
            let keep = outputs
                .iter()
                .any(|o| live.contains(&o.name) || o.ty.is_linear());
            if keep {
                for o in outputs {
                    live.remove(&o.name);
                }
                for v in inputs {
                    add_val_reg(live, v);
                }
                kept_rev.push(goal.clone());
            }
        }
    }
}

fn is_pinned_target(
    reg_name: &str,
    head_map: &BTreeMap<String, String>,
    pinned_heads: &BTreeSet<String>,
) -> bool {
    head_map
        .iter()
        .any(|(head_k, cur_v)| cur_v == reg_name && pinned_heads.contains(head_k))
}

fn dce_id_helper_name(ty: &PlainType) -> String {
    let raw = ty.to_string();
    let mut clean = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            clean.push(ch);
        } else {
            clean.push('_');
        }
    }
    format!("_dce_id_{}", clean.trim_matches('_'))
}

fn try_rename_earlier_def(prefix_goals: &mut [LpvmGoal], old_name: &str, new_name: &str) -> bool {
    for idx in (0..prefix_goals.len()).rev() {
        let defines_old = prefix_goals[idx]
            .defined_regs()
            .iter()
            .any(|r| r.name == old_name);
        if defines_old {
            // Ensure no intermediate goal between `idx` and the stripped call also read `old_name`.
            let read_between = prefix_goals[(idx + 1)..]
                .iter()
                .any(|g| g.input_regs().contains(&old_name));
            if read_between {
                return false;
            }
            return rename_goal_output(&mut prefix_goals[idx], old_name, new_name);
        }
    }
    false
}

fn rename_goal_output(goal: &mut LpvmGoal, old_name: &str, new_name: &str) -> bool {
    let mut renamed = false;
    let mut rename_reg = |r: &mut TypedReg| {
        if r.name == old_name {
            r.name = new_name.to_string();
            renamed = true;
        }
    };
    match goal {
        LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
            for r in outputs {
                rename_reg(r);
            }
        }
        LpvmGoal::AssertCmp { .. } => {}
        LpvmGoal::InspectTag {
            tag_out, sum_out, ..
        } => {
            rename_reg(tag_out);
            rename_reg(sum_out);
        }
        LpvmGoal::UnpackInl { out: Some(r), .. }
        | LpvmGoal::UnpackInr { out: Some(r), .. }
        | LpvmGoal::PackInl { sum_out: r, .. }
        | LpvmGoal::PackInr { sum_out: r, .. }
        | LpvmGoal::PackPair { pair_out: r, .. } => {
            rename_reg(r);
        }
        LpvmGoal::UnpackInl { out: None, .. } | LpvmGoal::UnpackInr { out: None, .. } => {}
        LpvmGoal::UnpackPair {
            left_out,
            right_out,
            ..
        } => {
            rename_reg(left_out);
            rename_reg(right_out);
        }
    }
    renamed
}

fn apply_reg_subst_suffix(
    from: &str,
    to: &str,
    kept_rev: &mut [LpvmGoal],
    cur_end: &mut LpvmEnd,
    live: &mut BTreeSet<String>,
    head_map: &mut BTreeMap<String, String>,
) {
    if from == to {
        return;
    }
    for g in kept_rev.iter_mut() {
        subst_reg_in_goal_inputs(g, from, to);
    }
    subst_reg_in_end(cur_end, from, to);
    for v in head_map.values_mut() {
        if v == from {
            *v = to.to_string();
        }
    }
    if live.remove(from) {
        live.insert(to.to_string());
    }
}

fn subst_reg_in_val(val: &mut LpvmVal, from: &str, to: &str) {
    if let LpvmVal::Reg(r) = val {
        if r == from {
            *r = to.to_string();
        }
    }
}

fn subst_reg_in_str(s: &mut String, from: &str, to: &str) {
    if s == from {
        *s = to.to_string();
    }
}

fn subst_reg_in_goal_inputs(goal: &mut LpvmGoal, from: &str, to: &str) {
    match goal {
        LpvmGoal::PrimOp { inputs, .. } | LpvmGoal::Call { inputs, .. } => {
            for v in inputs {
                subst_reg_in_val(v, from, to);
            }
        }
        LpvmGoal::AssertCmp { lhs, rhs, .. } => {
            subst_reg_in_val(lhs, from, to);
            subst_reg_in_val(rhs, from, to);
        }
        LpvmGoal::InspectTag { sum_in, .. }
        | LpvmGoal::UnpackInl { sum_in, .. }
        | LpvmGoal::UnpackInr { sum_in, .. } => {
            subst_reg_in_str(sum_in, from, to);
        }
        LpvmGoal::PackInl {
            in_val: Some(v), ..
        }
        | LpvmGoal::PackInr {
            in_val: Some(v), ..
        } => {
            subst_reg_in_val(v, from, to);
        }
        LpvmGoal::PackInl { in_val: None, .. } | LpvmGoal::PackInr { in_val: None, .. } => {}
        LpvmGoal::PackPair { left, right, .. } => {
            subst_reg_in_val(left, from, to);
            subst_reg_in_val(right, from, to);
        }
        LpvmGoal::UnpackPair { pair_in, .. } => {
            subst_reg_in_str(pair_in, from, to);
        }
    }
}

fn subst_reg_in_end(end: &mut LpvmEnd, from: &str, to: &str) {
    if let LpvmEnd::SwitchCmp {
        lhs,
        rhs,
        on_true,
        on_false,
        ..
    } = end
    {
        subst_reg_in_val(lhs, from, to);
        subst_reg_in_val(rhs, from, to);
        subst_reg_in_body(on_true, from, to);
        subst_reg_in_body(on_false, from, to);
    }
}

fn subst_reg_in_body(body: &mut LpvmBody, from: &str, to: &str) {
    for g in &mut body.goals {
        subst_reg_in_goal_inputs(g, from, to);
        if g.defined_regs().iter().any(|r| r.name == from) {
            // Shadowed (should never occur in single-assignment `LPVM_L`, safe stop).
            return;
        }
    }
    subst_reg_in_end(&mut body.end, from, to);
}

fn add_val_reg(set: &mut BTreeSet<String>, val: &LpvmVal) {
    if let LpvmVal::Reg(r) = val {
        set.insert(r.clone());
    }
}

fn filter_contracts(
    contracts: &ProcContracts,
    kept_inputs: &[TypedReg],
    kept_outputs: &[TypedReg],
) -> ProcContracts {
    let valid_in: BTreeSet<&str> = kept_inputs.iter().map(|r| r.name.as_str()).collect();
    let valid_io: BTreeSet<&str> = kept_inputs
        .iter()
        .chain(kept_outputs.iter())
        .map(|r| r.name.as_str())
        .collect();

    let requires = contracts
        .requires
        .iter()
        .filter(|a| atom_regs_in(a, &valid_in))
        .cloned()
        .collect();
    let ensures = contracts
        .ensures
        .iter()
        .filter(|a| atom_regs_in(a, &valid_io))
        .cloned()
        .collect();
    let decreases = contracts.decreases.as_ref().and_then(|d| {
        let ok = match d {
            laminar_core::VarExpr::Term(lt) => lin_term_reg_in(lt, &valid_in),
            laminar_core::VarExpr::Diff(a, b) => {
                pos_term_reg_in(a, &valid_in) && pos_term_reg_in(b, &valid_in)
            }
        };
        if ok {
            Some(d.clone())
        } else {
            None
        }
    });

    ProcContracts {
        requires,
        ensures,
        decreases,
    }
}

fn atom_regs_in(atom: &RelAtom, allowed: &BTreeSet<&str>) -> bool {
    lin_term_reg_in(&atom.lhs, allowed) && lin_term_reg_in(&atom.rhs, allowed)
}

fn lin_term_reg_in(lt: &LinTerm, allowed: &BTreeSet<&str>) -> bool {
    match lt {
        LinTerm::Base(p) => pos_term_reg_in(p, allowed),
        LinTerm::VarOffset { reg, .. } | LinTerm::MeasureOffset { reg, .. } => {
            allowed.contains(reg.as_str())
        }
    }
}

fn pos_term_reg_in(pt: &PosTerm, allowed: &BTreeSet<&str>) -> bool {
    match pt {
        PosTerm::Const(_) => true,
        PosTerm::Var(r) | PosTerm::Measure { reg: r, .. } => allowed.contains(r.as_str()),
    }
}
