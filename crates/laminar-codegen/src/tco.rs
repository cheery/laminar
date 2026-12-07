//! Tail-call graph (`G_tail`) construction and Tarjan SCC detection for mutual-TCO
//! C99 tagged `switch` trampoline lowering (`specs/016-wrapping-compact-tco.md` §3).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc};

use crate::mangle::mangle_slug;

/// A multi-procedure (`members.len() >= 2`) mutually tail-recursive SCC in `G_tail`,
/// sorted ascending by `module.procs` index (`specs/016-wrapping-compact-tco.md` §3.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutualTcoScc {
    /// Deterministic sequential trampoline ID (`0, 1, 2, ...`, ordered by `members[0]`).
    pub scc_id: usize,
    /// Indices into `LpvmModule::procs`, sorted ascending (`members.len() >= 2`).
    pub members: Vec<usize>,
    /// Whether at least one member procedure takes `>= 1` input parameter.
    pub has_any_inputs: bool,
    /// Shared erased output arity across all members (invariant by §3.2 Lemma).
    pub output_arity: usize,
}

/// Tail-call graph analysis result partitioning `LpvmModule::procs` into non-tail,
/// direct self-TCO (`|C| == 1` with self-edge), and mutual-TCO (`|C| >= 2`) groups.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TailCallPlan {
    /// All multi-procedure mutual-TCO SCCs sorted by `members[0]`.
    pub mutual_sccs: Vec<MutualTcoScc>,
    /// Maps `proc_idx -> Some(scc_id)` iff `module.procs[proc_idx]` belongs to a mutual-TCO SCC.
    pub proc_to_scc: Vec<Option<usize>>,
    /// Maps defined procedure name -> index in `module.procs`.
    pub proc_indices: BTreeMap<String, usize>,
}

impl TailCallPlan {
    /// Returns `Some(target_idx)` iff `body` is an eligible tail-call leaf inside
    /// `module.procs[caller_idx]` targeting a member (including self) of mutual-TCO SCC `scc_id`.
    pub fn intra_scc_tail_target(
        &self,
        body: &LpvmBody,
        caller_idx: usize,
        scc_id: usize,
        module: &LpvmModule,
    ) -> Option<usize> {
        let target_idx = eligible_tail_call_target(
            body,
            &module.procs[caller_idx],
            module,
            &self.proc_indices,
        )?;
        if self.proc_to_scc[target_idx] == Some(scc_id) {
            Some(target_idx)
        } else {
            None
        }
    }
}

/// Returns `Some(target_idx)` iff `body` is an eligible tail-call leaf inside `proc_ir`
/// targeting defined procedure `module.procs[target_idx]` (`specs/016-wrapping-compact-tco.md` §3.1):
///
/// 1. `matches!(body.end, LpvmEnd::Done)`.
/// 2. `body.goals.last()` is `LpvmGoal::Call` to a defined procedure `q` in `module.procs`.
/// 3. `args.len() == q.inputs.len()`.
/// 4. `call_outs.len() == proc_ir.outputs.len() && q.outputs.len() == proc_ir.outputs.len()`.
/// 5. Direct head-output binding (`call_outs[r].name == proc_ir.outputs[r].name`) and exact
///    return-type equality (`q.outputs[r].ty == proc_ir.outputs[r].ty`) for all `r`.
pub fn eligible_tail_call_target(
    body: &LpvmBody,
    proc_ir: &LpvmProc,
    module: &LpvmModule,
    proc_indices: &BTreeMap<String, usize>,
) -> Option<usize> {
    if !matches!(body.end, LpvmEnd::Done) {
        return None;
    }
    let Some(LpvmGoal::Call {
        callee,
        inputs,
        outputs,
    }) = body.goals.last()
    else {
        return None;
    };
    let &target_idx = proc_indices.get(callee.as_str())?;
    let target = &module.procs[target_idx];
    let arity_ok = inputs.len() == target.inputs.len()
        && outputs.len() == proc_ir.outputs.len()
        && target.outputs.len() == proc_ir.outputs.len();
    if !arity_ok {
        return None;
    }
    let binding_ok = outputs
        .iter()
        .zip(proc_ir.outputs.iter())
        .all(|(call_o, head_o)| call_o.name == head_o.name);
    let ret_ty_ok = target
        .outputs
        .iter()
        .zip(proc_ir.outputs.iter())
        .all(|(q_o, p_o)| q_o.ty == p_o.ty);
    if binding_ok && ret_ty_ok {
        Some(target_idx)
    } else {
        None
    }
}

/// Builds the directed tail-call graph `G_tail` over `module.procs` and runs Tarjan's
/// strongly connected components algorithm to detect all multi-procedure (`|C| >= 2`)
/// mutual-TCO SCCs (`specs/016-wrapping-compact-tco.md` §§3.1–3.2).
pub fn analyze_tail_call_sccs(module: &LpvmModule) -> TailCallPlan {
    let n = module.procs.len();
    let mut proc_indices = BTreeMap::new();
    for (idx, proc_ir) in module.procs.iter().enumerate() {
        proc_indices.insert(proc_ir.name.clone(), idx);
    }

    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    for proc_ir in &module.procs {
        let mut targets = BTreeSet::new();
        collect_tail_edges(&proc_ir.body, proc_ir, module, &proc_indices, &mut targets);
        adj.push(targets.into_iter().collect());
    }

    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        multi_sccs: Vec<Vec<usize>>,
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
                if members.len() >= 2 {
                    members.sort_unstable();
                    self.multi_sccs.push(members);
                }
            }
        }
    }

    let mut tarjan = Tarjan {
        adj: &adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        multi_sccs: Vec::new(),
    };

    for v in 0..n {
        if tarjan.indices[v].is_none() {
            tarjan.strongconnect(v);
        }
    }

    tarjan.multi_sccs.sort_by_key(|members| members[0]);

    let mut proc_to_scc = vec![None; n];
    let mut mutual_sccs = Vec::with_capacity(tarjan.multi_sccs.len());
    for (scc_id, members) in tarjan.multi_sccs.into_iter().enumerate() {
        for &m in &members {
            proc_to_scc[m] = Some(scc_id);
        }
        let has_any_inputs = members
            .iter()
            .any(|&m| !module.procs[m].inputs.is_empty());
        let output_arity = module.procs[members[0]].outputs.len();
        mutual_sccs.push(MutualTcoScc {
            scc_id,
            members,
            has_any_inputs,
            output_arity,
        });
    }

    TailCallPlan {
        mutual_sccs,
        proc_to_scc,
        proc_indices,
    }
}

fn collect_tail_edges(
    body: &LpvmBody,
    proc_ir: &LpvmProc,
    module: &LpvmModule,
    proc_indices: &BTreeMap<String, usize>,
    targets: &mut BTreeSet<usize>,
) {
    if let Some(target_idx) = eligible_tail_call_target(body, proc_ir, module, proc_indices) {
        targets.insert(target_idx);
        return;
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_tail_edges(on_true, proc_ir, module, proc_indices, targets);
        collect_tail_edges(on_false, proc_ir, module, proc_indices, targets);
    }
}

/// C99 `enum` dispatch tag type name `lam_tco_tag_<scc_id>_t`.
pub fn tco_tag_type(scc_id: usize) -> String {
    format!("lam_tco_tag_{scc_id}_t")
}

/// C99 `enum` dispatch tag variant `LAM_TCO_<scc_id>_<slug>`.
pub fn tco_tag_variant(scc_id: usize, proc_name: &str) -> String {
    format!("LAM_TCO_{scc_id}_{}", mangle_slug(proc_name))
}

/// C99 shared multi-output return struct name `lam_tco_ret_<scc_id>_t`.
pub fn tco_ret_type(scc_id: usize) -> String {
    format!("lam_tco_ret_{scc_id}_t")
}

/// C99 parameter union frame type name `lam_tco_frame_<scc_id>_t`.
pub fn tco_frame_type(scc_id: usize) -> String {
    format!("lam_tco_frame_{scc_id}_t")
}

/// C99 union member field name `p_<slug>` for a procedure with `>= 1` input.
pub fn tco_frame_field(proc_name: &str) -> String {
    format!("p_{}", mangle_slug(proc_name))
}

/// C99 `static` trampoline function name `lam_tco_run_<scc_id>`.
pub fn tco_run_fn(scc_id: usize) -> String {
    format!("lam_tco_run_{scc_id}")
}

#[cfg(test)]
mod tests {
    use laminar_core::{
        CmpOp, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, TypedReg,
    };

    use super::{
        analyze_tail_call_sccs, tco_frame_field, tco_frame_type, tco_ret_type, tco_run_fn,
        tco_tag_type, tco_tag_variant,
    };

    fn make_tail_step(name: &str, callee: &str, ret_ty: PlainType) -> LpvmProc {
        LpvmProc::new(
            name,
            vec![TypedReg::new("n_0", PlainType::int())],
            vec![TypedReg::new("out_0", ret_ty.clone())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: if ret_ty == PlainType::bool_ty() {
                        "const_bool"
                    } else {
                        "const_int"
                    }
                    .into(),
                    inputs: vec![if ret_ty == PlainType::bool_ty() {
                        LpvmVal::BoolLit(true)
                    } else {
                        LpvmVal::IntLit(0)
                    }],
                    outputs: vec![TypedReg::new("out_0", ret_ty.clone())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: callee.into(),
                        inputs: vec![LpvmVal::reg("n_1")],
                        outputs: vec![TypedReg::new("out_0", ret_ty)],
                    },
                ]),
            ),
        )
    }

    #[test]
    fn tarjan_separates_self_tco_multi_sccs_and_mismatched_returns() {
        // 0: self_loop (|C| == 1 with self-edge) -> NOT in mutual_sccs
        // 1, 2, 3: a -> b -> c -> a (|C| == 3) -> SCC 0
        // 4, 5: mismatch_int -> mismatch_bool (mismatched return types) -> NOT in mutual_sccs
        // 6, 7: p <-> q (|C| == 2, 0 inputs) -> SCC 1
        let self_loop = make_tail_step("self_loop", "self_loop", PlainType::int());
        let a = make_tail_step("state_a", "state_b", PlainType::int());
        let b = make_tail_step("state_b", "state_c", PlainType::int());
        let c = make_tail_step("state_c", "state_a", PlainType::int());
        let mismatch_int = make_tail_step("mismatch_int", "mismatch_bool", PlainType::int());
        let mismatch_bool = make_tail_step("mismatch_bool", "mismatch_int", PlainType::bool_ty());
        let zero_p = LpvmProc::new(
            "zero_p",
            vec![],
            vec![],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "zero_q".into(),
                inputs: vec![],
                outputs: vec![],
            }]),
        );
        let zero_q = LpvmProc::new(
            "zero_q",
            vec![],
            vec![],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "zero_p".into(),
                inputs: vec![],
                outputs: vec![],
            }]),
        );

        let module = LpvmModule {
            procs: vec![
                self_loop,
                a,
                b,
                c,
                mismatch_int,
                mismatch_bool,
                zero_p,
                zero_q,
            ],
        };

        let plan = analyze_tail_call_sccs(&module);
        assert_eq!(plan.mutual_sccs.len(), 2);

        assert_eq!(plan.mutual_sccs[0].scc_id, 0);
        assert_eq!(plan.mutual_sccs[0].members, vec![1, 2, 3]);
        assert!(plan.mutual_sccs[0].has_any_inputs);
        assert_eq!(plan.mutual_sccs[0].output_arity, 1);

        assert_eq!(plan.mutual_sccs[1].scc_id, 1);
        assert_eq!(plan.mutual_sccs[1].members, vec![6, 7]);
        assert!(!plan.mutual_sccs[1].has_any_inputs);
        assert_eq!(plan.mutual_sccs[1].output_arity, 0);

        assert_eq!(
            plan.proc_to_scc,
            vec![None, Some(0), Some(0), Some(0), None, None, Some(1), Some(1)]
        );
    }

    #[test]
    fn non_tail_and_one_way_edges_do_not_form_mutual_sccs() {
        // f calls g non-tail; g calls f in tail position -> no cycle in G_tail.
        let f = LpvmProc::new(
            "f",
            vec![TypedReg::new("n_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "g".into(),
                    inputs: vec![LpvmVal::reg("n_0")],
                    outputs: vec![TypedReg::new("sub_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("sub_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        );
        let g = make_tail_step("g", "f", PlainType::int());
        let module = LpvmModule { procs: vec![f, g] };
        let plan = analyze_tail_call_sccs(&module);
        assert!(plan.mutual_sccs.is_empty());
        assert_eq!(plan.proc_to_scc, vec![None, None]);
    }

    #[test]
    fn tco_symbol_names_follow_spec_016() {
        assert_eq!(tco_tag_type(0), "lam_tco_tag_0_t");
        assert_eq!(tco_tag_variant(0, "state_a"), "LAM_TCO_0_state_a");
        assert_eq!(tco_ret_type(1), "lam_tco_ret_1_t");
        assert_eq!(tco_frame_type(2), "lam_tco_frame_2_t");
        assert_eq!(tco_frame_field("ping_buf"), "p_ping_buf");
        assert_eq!(tco_run_fn(3), "lam_tco_run_3");
    }
}
