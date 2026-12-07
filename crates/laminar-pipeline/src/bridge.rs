//! Cross-crate `LPVM_L` seam normalizers bridging `laminar-flow` and
//! `laminar-reactor` lowering forms onto `laminar-verify` (`Oct_≠` + DCE) and
//! the trusted `laminar-lpvm` linear single-consumer kernel.
//!
//! Specifically, this module resolves four representation seams without
//! weakening any linear or relational invariant:
//! 1. **Flow intrinsic assertions & list helpers**: Lowers Flow-declared
//!    `assert_eq`/`assert_ne`/`assert_lt`/`assert_le`/`assert_gt`/`assert_ge`
//!    calls into static [`LpvmGoal::AssertCmp`] proof obligations, maps
//!    `uncons_buf`/`cons_buf` onto canonical `unpack_cons`/`pack_cons`, and
//!    eliminates single-use local `PackPair` -> `UnpackPair` roundtrips.
//! 2. **Iso-recursive lens zippers (`Zip_<name>` -> `Zip(A)`)**: Rewrites
//!    `laminar-flow`'s nominal `fold_Zip_<name>`/`unfold_Zip_<name>` pairs into
//!    `laminar-lpvm`'s canonical `Zip(A)` primitives (`pack_zhere`,
//!    `pack_znext`, `inspect_ztag`, `unpack_zhere`, `unpack_znext`) and
//!    attaches structural `decreases depth(z_in)` termination variants to
//!    synthesized recursive `<name>_put` procedures.
//! 3. **Value-position scalar comparisons & Reactor primitives**: Synthesizes
//!    pure `SwitchCmp` + `const_bool` helpers for value-position boolean/scalar
//!    operators (`lt_int`, `eq_int`, `and_bool`, ...), replaces Reactor
//!    `move_val` with typed `_id_<T>` procedures, lowers multi-trigger `or_int`
//!    to `add_int`, and represents `ActQ<A>` / `schedule_<act>` via linear
//!    `List(...)` event accumulators executable by `laminar_lpvm::eval_proc`.
//! 4. **Whole-tag causal stage specialization**: Unfolds acyclic `react_*` and
//!    `join_*` DAG continuations into `step_tag_<root>` and simplifies known
//!    `PackInl`/`PackInr` -> `InspectTag` -> `SwitchCmp` -> `UnpackInl`/`UnpackInr`
//!    edges, enabling cross-reactor `Oct_≠` conservation proofs (`POS-04`) and
//!    zero-boxing linear `Buf` port handoffs (`POS-01`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use laminar_core::{
    CmpOp, Diagnostic, LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal,
    PlainType, PosTerm, ProcContracts, RelAtom, RetType, ScalarType, TypedReg, VarExpr,
};
use laminar_flow::{ExternProcDecl, FlowModule, FlowProcDecl};
use laminar_lpvm::{is_builtin_prim, list_elem_type, HostPurity};
use laminar_reactor::{
    actq_type, compute_action_bases, compute_state_bases, maybe_type, resolve_decreases_for_scc,
    ActionOrigin, PortNodeId, PortRef, ReactionBlock, ReactionEnd, ReactionInstance,
    ReactionNodeId, ReactionOp, TriggerRef, VerifiedReactorModule,
};
use laminar_verify::{compute_call_sccs, PrimEffectClass, PrimRegistry, PrimSpec, ZenoSpec};

/// Maps an intrinsic Flow assertion procedure name to its [`CmpOp`].
pub fn intrinsic_assert_op(name: &str) -> Option<CmpOp> {
    match name {
        "assert_eq" => Some(CmpOp::Eq),
        "assert_ne" => Some(CmpOp::Ne),
        "assert_lt" => Some(CmpOp::Lt),
        "assert_le" => Some(CmpOp::Le),
        "assert_gt" => Some(CmpOp::Gt),
        "assert_ge" => Some(CmpOp::Ge),
        _ => None,
    }
}

/// Returns `true` if `ext` is a Flow compiler-intrinsic declaration handled
/// directly during IR canonicalization rather than linked as an `ExternSig`.
pub fn is_intrinsic_flow_extern(ext: &ExternProcDecl) -> bool {
    if intrinsic_assert_op(&ext.name).is_some()
        && ext.params.len() == 2
        && ext.ret == RetType::Plain(PlainType::unit())
    {
        return true;
    }
    is_canonical_cons_extern(ext) || is_canonical_uncons_extern(ext)
}

fn is_canonical_cons_extern(ext: &ExternProcDecl) -> bool {
    if ext.name != "cons_buf" || ext.params.len() != 2 {
        return false;
    }
    let RetType::Plain(ret_ty) = &ext.ret else {
        return false;
    };
    let Some(elem_ty) = list_elem_type(ret_ty) else {
        return false;
    };
    let f0 = ext.params[0].ty.as_flow();
    let f1 = ext.params[1].ty.as_flow();
    f0.before == elem_ty
        && f0.after.is_unit_erased()
        && &f1.before == ret_ty
        && f1.after.is_unit_erased()
}

fn is_canonical_uncons_extern(ext: &ExternProcDecl) -> bool {
    if ext.name != "uncons_buf" || ext.params.len() != 1 {
        return false;
    }
    let f0 = ext.params[0].ty.as_flow();
    if !f0.after.is_unit_erased() {
        return false;
    }
    let Some(elem_ty) = list_elem_type(&f0.before) else {
        return false;
    };
    ext.ret == RetType::Plain(PlainType::tensor(elem_ty, f0.before))
}

/// Canonicalizes a freshly lowered Flow [`LpvmModule`] so all intrinsic
/// assertions, list zippers, and value-position comparisons use standard
/// `LPVM_L` primitives.
pub fn canonicalize_flow_lpvm(flow: &FlowModule, module: &mut LpvmModule) {
    let intrinsic_asserts: BTreeSet<String> = flow
        .externs
        .iter()
        .filter(|e| {
            intrinsic_assert_op(&e.name).is_some()
                && e.params.len() == 2
                && e.ret == RetType::Plain(PlainType::unit())
        })
        .map(|e| e.name.clone())
        .collect();
    let has_cons_buf = flow.externs.iter().any(is_canonical_cons_extern);
    let has_uncons_buf = flow.externs.iter().any(is_canonical_uncons_extern);

    for proc_ir in &mut module.procs {
        let mut fresh_idx = max_numeric_suffix_in_proc(proc_ir) + 1;
        rewrite_flow_intrinsics_in_body(
            &mut proc_ir.body,
            &intrinsic_asserts,
            has_cons_buf,
            has_uncons_buf,
            &mut fresh_idx,
        );
        simplify_local_pair_roundtrips(proc_ir);
    }

    canonicalize_zippers(module);
    canonicalize_closures_and_shared(module);

    for proc_ir in &mut module.procs {
        simplify_local_pair_roundtrips(proc_ir);
    }

    canonicalize_scalar_binops_and_moves(module);
}

fn rewrite_flow_intrinsics_in_body(
    body: &mut LpvmBody,
    intrinsic_asserts: &BTreeSet<String>,
    has_cons_buf: bool,
    has_uncons_buf: bool,
    fresh_idx: &mut usize,
) {
    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if intrinsic_asserts.contains(&callee)
                && inputs.len() == 2
                && outputs.is_empty() =>
            {
                let op = intrinsic_assert_op(&callee).expect("checked intrinsic assert");
                new_goals.push(LpvmGoal::AssertCmp {
                    op,
                    lhs: inputs[0].clone(),
                    rhs: inputs[1].clone(),
                });
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if has_cons_buf && callee == "cons_buf" && inputs.len() == 2 && outputs.len() == 1 => {
                new_goals.push(LpvmGoal::PrimOp {
                    op: "pack_cons".to_string(),
                    inputs,
                    outputs,
                });
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if has_uncons_buf
                && callee == "uncons_buf"
                && inputs.len() == 1
                && outputs.len() == 1 =>
            {
                if let PlainType::Tensor(head_ty, tail_ty) = &outputs[0].ty {
                    let h_reg = TypedReg::new(
                        format!("_uncons_h_{}", *fresh_idx),
                        (**head_ty).clone(),
                    );
                    let t_reg = TypedReg::new(
                        format!("_uncons_t_{}", *fresh_idx),
                        (**tail_ty).clone(),
                    );
                    *fresh_idx += 1;
                    new_goals.push(LpvmGoal::PrimOp {
                        op: "unpack_cons".to_string(),
                        inputs,
                        outputs: vec![h_reg.clone(), t_reg.clone()],
                    });
                    new_goals.push(LpvmGoal::PackPair {
                        left: LpvmVal::Reg(h_reg.name),
                        right: LpvmVal::Reg(t_reg.name),
                        pair_out: outputs[0].clone(),
                    });
                } else {
                    new_goals.push(LpvmGoal::Call {
                        callee,
                        inputs,
                        outputs,
                    });
                }
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_flow_intrinsics_in_body(
            on_true,
            intrinsic_asserts,
            has_cons_buf,
            has_uncons_buf,
            fresh_idx,
        );
        rewrite_flow_intrinsics_in_body(
            on_false,
            intrinsic_asserts,
            has_cons_buf,
            has_uncons_buf,
            fresh_idx,
        );
    }
}

/// Eliminates adjacent/block-local single-consumer `PackPair(a, b ; p)` ->
/// `UnpackPair(p ; l, r)` roundtrips inside a procedure when `p` is never read
/// anywhere else (including head outputs).
fn simplify_local_pair_roundtrips(proc_ir: &mut LpvmProc) {
    let mut use_counts: BTreeMap<String, usize> = BTreeMap::new();
    count_uses_in_body(&proc_ir.body, &mut use_counts);
    for out in &proc_ir.outputs {
        *use_counts.entry(out.name.clone()).or_default() += 1;
    }

    let mut reg_subst: BTreeMap<String, LpvmVal> = BTreeMap::new();
    simplify_pairs_in_body(&mut proc_ir.body, &use_counts, &mut reg_subst);

    // If any head output was directly substituted to another register, update
    // head output or materialize immediate constants cleanly.
    if !reg_subst.is_empty() {
        apply_val_subst_to_proc_outputs(proc_ir, &reg_subst);
    }
}

fn count_uses_in_body(body: &LpvmBody, counts: &mut BTreeMap<String, usize>) {
    for goal in &body.goals {
        for r in goal.input_regs() {
            *counts.entry(r.to_string()).or_default() += 1;
        }
    }
    if let LpvmEnd::SwitchCmp {
        lhs,
        rhs,
        on_true,
        on_false,
        ..
    } = &body.end
    {
        for v in [lhs, rhs] {
            if let Some(r) = v.as_reg() {
                *counts.entry(r.to_string()).or_default() += 1;
            }
        }
        count_uses_in_body(on_true, counts);
        count_uses_in_body(on_false, counts);
    }
}

fn simplify_pairs_in_body(
    body: &mut LpvmBody,
    use_counts: &BTreeMap<String, usize>,
    subst: &mut BTreeMap<String, LpvmVal>,
) {
    // Identify local `PackPair` registers in `body.goals` whose sole consumer is
    // an `UnpackPair` in the same `body.goals`.
    let unpacked_in_block: BTreeSet<String> = body
        .goals
        .iter()
        .filter_map(|g| match g {
            LpvmGoal::UnpackPair { pair_in, .. } => {
                let resolved = resolve_reg_name(pair_in, subst);
                (use_counts.get(&resolved).copied().unwrap_or(0) == 1).then_some(resolved)
            }
            _ => None,
        })
        .collect();

    let mut known_pairs: BTreeMap<String, (LpvmVal, LpvmVal)> = BTreeMap::new();
    let mut new_goals = Vec::with_capacity(body.goals.len());

    for mut goal in std::mem::take(&mut body.goals) {
        subst_goal_inputs(&mut goal, subst);
        match goal {
            LpvmGoal::PackPair {
                left,
                right,
                pair_out,
            } if unpacked_in_block.contains(&pair_out.name) => {
                known_pairs.insert(pair_out.name, (left, right));
            }
            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } if known_pairs.contains_key(&pair_in) => {
                let (l_val, r_val) = known_pairs.remove(&pair_in).expect("checked pair");
                bind_or_subst_val(l_val, left_out, &mut new_goals, subst);
                bind_or_subst_val(r_val, right_out, &mut new_goals, subst);
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        lhs,
        rhs,
        on_true,
        on_false,
        ..
    } = &mut body.end
    {
        subst_lpvm_val(lhs, subst);
        subst_lpvm_val(rhs, subst);
        let mut subst_t = subst.clone();
        let mut subst_f = subst.clone();
        simplify_pairs_in_body(on_true, use_counts, &mut subst_t);
        simplify_pairs_in_body(on_false, use_counts, &mut subst_f);
    }
}

fn bind_or_subst_val(
    val: LpvmVal,
    out_reg: TypedReg,
    goals: &mut Vec<LpvmGoal>,
    subst: &mut BTreeMap<String, LpvmVal>,
) {
    match val {
        LpvmVal::Reg(r) => {
            subst.insert(out_reg.name, LpvmVal::Reg(r));
        }
        LpvmVal::IntLit(n) => {
            goals.push(LpvmGoal::PrimOp {
                op: "const_int".to_string(),
                inputs: vec![LpvmVal::IntLit(n)],
                outputs: vec![out_reg],
            });
        }
        LpvmVal::BoolLit(b) => {
            goals.push(LpvmGoal::PrimOp {
                op: "const_bool".to_string(),
                inputs: vec![LpvmVal::BoolLit(b)],
                outputs: vec![out_reg],
            });
        }
        LpvmVal::Bytes(bytes) => {
            goals.push(LpvmGoal::PrimOp {
                op: "const_bytes".to_string(),
                inputs: vec![LpvmVal::Bytes(bytes)],
                outputs: vec![out_reg],
            });
        }
    }
}

fn apply_val_subst_to_proc_outputs(
    proc_ir: &mut LpvmProc,
    subst: &BTreeMap<String, LpvmVal>,
) {
    let mut seen = BTreeSet::new();
    for out in &mut proc_ir.outputs {
        let resolved = resolve_reg_name(&out.name, subst);
        if resolved != out.name && !seen.contains(&resolved) {
            out.name = resolved.clone();
        }
        seen.insert(out.name.clone());
    }
}

/// Canonicalizes `laminar-flow` iso-recursive `Zip_<name>` types and
/// `fold_Zip_<name>` / `unfold_Zip_<name>` operations into native `LPVM_L`
/// `Zip(A)` zipper primitives (or unfolded static types when non-recursive).
fn canonicalize_zippers(module: &mut LpvmModule) {
    // Discover all `unfold_Zip_<name>` sites to determine `(zip_name, raw_zip_ty)`.
    let mut zip_defs: BTreeMap<String, Option<PlainType>> = BTreeMap::new();
    for proc_ir in &module.procs {
        collect_zip_defs_in_body(&proc_ir.body, &mut zip_defs);
    }
    if zip_defs.is_empty() {
        return;
    }

    #[derive(Clone, Debug)]
    enum ZipLowering {
        /// Canonical inductive list zipper `Zip_<name> ≅ List(elem) ⊕ (elem ⊗ Zip_<name>)`.
        ListZipper {
            elem_ty: PlainType,
            canon_zip_ty: PlainType,
        },
        /// Non-recursive static zipper `Zip_<name> ≅ raw_ty` (with `1` mapped to `Int`).
        Static { repr_ty: Option<PlainType> },
    }

    let mut plan: BTreeMap<String, ZipLowering> = BTreeMap::new();
    let mut type_rewrites: BTreeMap<String, PlainType> = BTreeMap::new();

    for (zip_name, opt_raw_ty) in &zip_defs {
        let zip_res_name = format!("Zip_{zip_name}");
        if let Some(elem_ty) = opt_raw_ty
            .as_ref()
            .and_then(|raw| match_canonical_list_zipper(raw, &zip_res_name))
        {
            let canon_zip_ty = PlainType::resource(format!("Zip({elem_ty})"));
            type_rewrites.insert(zip_res_name, canon_zip_ty.clone());
            plan.insert(
                zip_name.clone(),
                ZipLowering::ListZipper {
                    elem_ty,
                    canon_zip_ty,
                },
            );
        } else {
            match opt_raw_ty {
                None => {
                    type_rewrites.insert(zip_res_name, PlainType::int());
                    plan.insert(zip_name.clone(), ZipLowering::Static { repr_ty: None });
                }
                Some(raw_ty) if !type_mentions_resource(raw_ty, &zip_res_name) => {
                    type_rewrites.insert(zip_res_name, raw_ty.clone());
                    plan.insert(
                        zip_name.clone(),
                        ZipLowering::Static {
                            repr_ty: Some(raw_ty.clone()),
                        },
                    );
                }
                Some(_) => {}
            }
        }
    }

    if type_rewrites.is_empty() {
        return;
    }

    // Apply type substitutions to all procedure signatures and bodies.
    for proc_ir in &mut module.procs {
        for r in &mut proc_ir.inputs {
            r.ty = rewrite_plain_type(&r.ty, &type_rewrites);
        }
        for r in &mut proc_ir.outputs {
            r.ty = rewrite_plain_type(&r.ty, &type_rewrites);
        }
        rewrite_types_in_body(&mut proc_ir.body, &type_rewrites);
    }

    // Rewrite `fold_Zip_<name>` and `unfold_Zip_<name>` goals in every procedure.
    for proc_ir in &mut module.procs {
        for (zip_name, mode) in &plan {
            let fold_op = format!("fold_Zip_{zip_name}");
            let unfold_op = format!("unfold_Zip_{zip_name}");
            match mode {
                ZipLowering::ListZipper {
                    elem_ty,
                    canon_zip_ty,
                } => {
                    rewrite_list_zipper_fold_in_body(&mut proc_ir.body, &fold_op, canon_zip_ty);
                    rewrite_list_zipper_unfold_in_body(
                        &mut proc_ir.body,
                        &unfold_op,
                        elem_ty,
                        canon_zip_ty,
                    );
                }
                ZipLowering::Static { repr_ty } => {
                    rewrite_static_zipper_in_body(
                        &mut proc_ir.body,
                        &fold_op,
                        &unfold_op,
                        repr_ty.is_none(),
                    );
                }
            }
        }
    }

    // Synthesize `decreases depth(z_in)` on recursive `<name>_put` procedures that
    // lower a `ListZipper` and do not already carry an explicit `decreases` clause.
    let sccs = compute_call_sccs(module);
    let mut recursive_procs = BTreeSet::new();
    for scc in &sccs {
        if scc.is_recursive {
            for &idx in &scc.members {
                recursive_procs.insert(idx);
            }
        }
    }
    for (idx, proc_ir) in module.procs.iter_mut().enumerate() {
        if !recursive_procs.contains(&idx) || proc_ir.contracts.decreases.is_some() {
            continue;
        }
        if let Some(zip_name) = proc_ir.name.strip_suffix("_put") {
            if matches!(plan.get(zip_name), Some(ZipLowering::ListZipper { .. })) {
                if let Some(first_in) = proc_ir.inputs.first() {
                    proc_ir.contracts.decreases = Some(VarExpr::Term(LinTerm::Base(
                        PosTerm::Measure {
                            measure: "depth".to_string(),
                            reg: first_in.name.clone(),
                        },
                    )));
                }
            }
        }
    }
}

fn collect_zip_defs_in_body(
    body: &LpvmBody,
    out: &mut BTreeMap<String, Option<PlainType>>,
) {
    for g in &body.goals {
        if let LpvmGoal::PrimOp { op, outputs, .. } = g {
            if let Some(name) = op.strip_prefix("unfold_Zip_") {
                let raw_ty = outputs.first().map(|r| r.ty.clone());
                out.insert(name.to_string(), raw_ty);
            } else if let Some(name) = op.strip_prefix("fold_Zip_") {
                out.entry(name.to_string()).or_insert(None);
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_zip_defs_in_body(on_true, out);
        collect_zip_defs_in_body(on_false, out);
    }
}

fn match_canonical_list_zipper(raw_ty: &PlainType, zip_res_name: &str) -> Option<PlainType> {
    let PlainType::Sum(left, right) = raw_ty else {
        return None;
    };
    let elem_ty = list_elem_type(left)?;
    let PlainType::Tensor(head_ty, sub_zip_ty) = right.as_ref() else {
        return None;
    };
    if head_ty.as_ref() == &elem_ty
        && sub_zip_ty.as_ref() == &PlainType::Resource(zip_res_name.to_string())
    {
        Some(elem_ty)
    } else {
        None
    }
}

fn type_mentions_resource(ty: &PlainType, target: &str) -> bool {
    match ty {
        PlainType::Resource(r) => r == target,
        PlainType::Tensor(a, b) | PlainType::Sum(a, b) => {
            type_mentions_resource(a, target) || type_mentions_resource(b, target)
        }
        PlainType::Shared(inner) => type_mentions_resource(inner, target),
        PlainType::Scalar(_) | PlainType::Empty | PlainType::Fn { .. } => false,
    }
}

fn rewrite_plain_type(ty: &PlainType, map: &BTreeMap<String, PlainType>) -> PlainType {
    match ty {
        PlainType::Resource(r) => {
            if let Some(rep) = map.get(r) {
                rep.clone()
            } else {
                ty.clone()
            }
        }
        PlainType::Tensor(a, b) => {
            PlainType::tensor(rewrite_plain_type(a, map), rewrite_plain_type(b, map))
        }
        PlainType::Sum(a, b) => {
            PlainType::sum(rewrite_plain_type(a, map), rewrite_plain_type(b, map))
        }
        PlainType::Shared(inner) => PlainType::shared(rewrite_plain_type(inner, map)),
        PlainType::Scalar(_) | PlainType::Empty | PlainType::Fn { .. } => ty.clone(),
    }
}

fn rewrite_types_in_body(body: &mut LpvmBody, map: &BTreeMap<String, PlainType>) {
    for goal in &mut body.goals {
        match goal {
            LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
                for r in outputs {
                    r.ty = rewrite_plain_type(&r.ty, map);
                }
            }
            LpvmGoal::AssertCmp { .. } => {}
            LpvmGoal::InspectTag {
                tag_out, sum_out, ..
            } => {
                tag_out.ty = rewrite_plain_type(&tag_out.ty, map);
                sum_out.ty = rewrite_plain_type(&sum_out.ty, map);
            }
            LpvmGoal::UnpackInl { out: Some(r), .. }
            | LpvmGoal::UnpackInr { out: Some(r), .. }
            | LpvmGoal::PackInl { sum_out: r, .. }
            | LpvmGoal::PackInr { sum_out: r, .. }
            | LpvmGoal::PackPair { pair_out: r, .. } => {
                r.ty = rewrite_plain_type(&r.ty, map);
            }
            LpvmGoal::UnpackInl { out: None, .. } | LpvmGoal::UnpackInr { out: None, .. } => {}
            LpvmGoal::UnpackPair {
                left_out,
                right_out,
                ..
            } => {
                left_out.ty = rewrite_plain_type(&left_out.ty, map);
                right_out.ty = rewrite_plain_type(&right_out.ty, map);
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_types_in_body(on_true, map);
        rewrite_types_in_body(on_false, map);
    }
}

fn rewrite_list_zipper_fold_in_body(
    body: &mut LpvmBody,
    fold_op: &str,
    canon_zip_ty: &PlainType,
) {
    // Match `[..., PackInl(Some(t) ; z_raw), fold_Zip(z_raw ; z_out)]` -> `pack_zhere(t ; z_out)`
    // and `[..., PackPair(h, z_sub ; z_pair), PackInr(Some(z_pair) ; z_raw), fold_Zip(z_raw ; z_out)]`
    // -> `pack_znext(h, z_sub ; z_out)`.
    let mut pairs: BTreeMap<String, (LpvmVal, LpvmVal)> = BTreeMap::new();
    let mut inls: BTreeMap<String, LpvmVal> = BTreeMap::new();
    let mut inrs: BTreeMap<String, LpvmVal> = BTreeMap::new();

    let fold_targets: BTreeSet<String> = body
        .goals
        .iter()
        .filter_map(|g| match g {
            LpvmGoal::PrimOp { op, inputs, .. } if op == fold_op => {
                inputs.first().and_then(LpvmVal::as_reg).map(str::to_string)
            }
            _ => None,
        })
        .collect();

    if !fold_targets.is_empty() {
        let pair_targets: BTreeSet<String> = body
            .goals
            .iter()
            .filter_map(|g| match g {
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::Reg(p)),
                    sum_out,
                } if fold_targets.contains(&sum_out.name) => Some(p.clone()),
                _ => None,
            })
            .collect();

        let mut new_goals = Vec::with_capacity(body.goals.len());
        for goal in std::mem::take(&mut body.goals) {
            match goal {
                LpvmGoal::PackPair {
                    left,
                    right,
                    pair_out,
                } if pair_targets.contains(&pair_out.name) => {
                    pairs.insert(pair_out.name, (left, right));
                }
                LpvmGoal::PackInl {
                    in_val: Some(tail_val),
                    sum_out,
                } if fold_targets.contains(&sum_out.name) => {
                    inls.insert(sum_out.name, tail_val);
                }
                LpvmGoal::PackInr {
                    in_val: Some(pair_val),
                    sum_out,
                } if fold_targets.contains(&sum_out.name) => {
                    inrs.insert(sum_out.name, pair_val);
                }
                LpvmGoal::PrimOp {
                    op,
                    inputs,
                    outputs,
                } if op == fold_op && inputs.len() == 1 && outputs.len() == 1 => {
                    let raw_name = inputs[0].as_reg().unwrap_or("");
                    let z_out = TypedReg::new(outputs[0].name.clone(), canon_zip_ty.clone());
                    if let Some(tail_val) = inls.remove(raw_name) {
                        new_goals.push(LpvmGoal::PrimOp {
                            op: "pack_zhere".to_string(),
                            inputs: vec![tail_val],
                            outputs: vec![z_out],
                        });
                    } else if let Some(LpvmVal::Reg(p_name)) = inrs.remove(raw_name) {
                        if let Some((head_val, sub_val)) = pairs.remove(&p_name) {
                            new_goals.push(LpvmGoal::PrimOp {
                                op: "pack_znext".to_string(),
                                inputs: vec![head_val, sub_val],
                                outputs: vec![z_out],
                            });
                        }
                    }
                }
                other => new_goals.push(other),
            }
        }
        body.goals = new_goals;
    }

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_list_zipper_fold_in_body(on_true, fold_op, canon_zip_ty);
        rewrite_list_zipper_fold_in_body(on_false, fold_op, canon_zip_ty);
    }
}

fn rewrite_list_zipper_unfold_in_body(
    body: &mut LpvmBody,
    unfold_op: &str,
    elem_ty: &PlainType,
    canon_zip_ty: &PlainType,
) {
    // Match `unfold_Zip(z_in ; z_raw)` + `InspectTag(z_raw ; tag, z_raw_1)` followed by
    // `SwitchCmp ==(tag, 0) { true: UnpackInl(z_raw_1 ; t), false: UnpackInr(z_raw_1 ; p) + UnpackPair(p ; h, z_sub) }`.
    let mut unfolded_map: BTreeMap<String, LpvmVal> = BTreeMap::new();
    let mut mid_zip_regs: BTreeSet<String> = BTreeSet::new();

    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == unfold_op && inputs.len() == 1 && outputs.len() == 1 => {
                unfolded_map.insert(outputs[0].name.clone(), inputs[0].clone());
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } if unfolded_map.contains_key(&sum_in) => {
                let z_in = unfolded_map.remove(&sum_in).expect("checked unfold");
                let z_mid = TypedReg::new(sum_out.name.clone(), canon_zip_ty.clone());
                mid_zip_regs.insert(z_mid.name.clone());
                new_goals.push(LpvmGoal::PrimOp {
                    op: "inspect_ztag".to_string(),
                    inputs: vec![z_in],
                    outputs: vec![tag_out, z_mid],
                });
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        for z_mid in &mid_zip_regs {
            rewrite_zhere_branch(on_true, z_mid);
            rewrite_znext_branch(on_false, z_mid, elem_ty, canon_zip_ty);
        }
        rewrite_list_zipper_unfold_in_body(on_true, unfold_op, elem_ty, canon_zip_ty);
        rewrite_list_zipper_unfold_in_body(on_false, unfold_op, elem_ty, canon_zip_ty);
    }
}

fn rewrite_zhere_branch(body: &mut LpvmBody, z_mid: &str) {
    for goal in &mut body.goals {
        if let LpvmGoal::UnpackInl {
            sum_in,
            out: Some(tail_reg),
        } = goal
        {
            if sum_in == z_mid {
                *goal = LpvmGoal::PrimOp {
                    op: "unpack_zhere".to_string(),
                    inputs: vec![LpvmVal::Reg(z_mid.to_string())],
                    outputs: vec![tail_reg.clone()],
                };
                return;
            }
        }
    }
}

fn rewrite_znext_branch(
    body: &mut LpvmBody,
    z_mid: &str,
    elem_ty: &PlainType,
    canon_zip_ty: &PlainType,
) {
    let mut pair_reg_name: Option<String> = None;
    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::UnpackInr {
                sum_in,
                out: Some(p_reg),
            } if sum_in == z_mid => {
                pair_reg_name = Some(p_reg.name);
            }
            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } if pair_reg_name.as_deref() == Some(pair_in.as_str()) => {
                pair_reg_name = None;
                new_goals.push(LpvmGoal::PrimOp {
                    op: "unpack_znext".to_string(),
                    inputs: vec![LpvmVal::Reg(z_mid.to_string())],
                    outputs: vec![
                        TypedReg::new(left_out.name, elem_ty.clone()),
                        TypedReg::new(right_out.name, canon_zip_ty.clone()),
                    ],
                });
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;
}

fn rewrite_static_zipper_in_body(
    body: &mut LpvmBody,
    fold_op: &str,
    unfold_op: &str,
    is_unit_repr: bool,
) {
    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == fold_op => {
                if is_unit_repr {
                    if let Some(out) = outputs.first() {
                        new_goals.push(LpvmGoal::PrimOp {
                            op: "const_int".to_string(),
                            inputs: vec![LpvmVal::IntLit(0)],
                            outputs: vec![TypedReg::new(out.name.clone(), PlainType::int())],
                        });
                    }
                } else if inputs.len() == 1 && outputs.len() == 1 {
                    new_goals.push(make_move_or_copy_goal(
                        inputs[0].clone(),
                        outputs[0].clone(),
                    ));
                }
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == unfold_op => {
                if !is_unit_repr && inputs.len() == 1 && outputs.len() == 1 {
                    new_goals.push(make_move_or_copy_goal(
                        inputs[0].clone(),
                        outputs[0].clone(),
                    ));
                }
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_static_zipper_in_body(on_true, fold_op, unfold_op, is_unit_repr);
        rewrite_static_zipper_in_body(on_false, fold_op, unfold_op, is_unit_repr);
    }
}

fn make_move_or_copy_goal(src: LpvmVal, dst: TypedReg) -> LpvmGoal {
    let op = if dst.ty == PlainType::int() {
        "copy_int"
    } else if dst.ty == PlainType::bool_ty() {
        "copy_bool"
    } else {
        "move_val"
    };
    LpvmGoal::PrimOp {
        op: op.to_string(),
        inputs: vec![src],
        outputs: vec![dst],
    }
}

// ============================================================================
// First-Class Closure (`Fn(...)`) & `!T` (`promote_shared`) Defunctionalization
// ============================================================================

#[derive(Clone, Debug)]
struct ClosSitePlan {
    site_id: usize,
    fn_key: String,
    cap_tys: Vec<PlainType>,
}

fn canonicalize_closures_and_shared(module: &mut LpvmModule) {
    let mut raw_sites: BTreeMap<usize, (String, usize)> = BTreeMap::new();
    for proc_ir in &module.procs {
        collect_pack_clos_sites(&proc_ir.body, &mut raw_sites);
    }

    let body_inputs_by_site: BTreeMap<usize, Vec<PlainType>> = module
        .procs
        .iter()
        .filter_map(|p| {
            let sid = p
                .name
                .strip_prefix("clos_")?
                .strip_suffix("_body")?
                .parse::<usize>()
                .ok()?;
            Some((sid, p.inputs.iter().map(|r| r.ty.clone()).collect()))
        })
        .collect();

    let mut fn_reprs: BTreeMap<String, PlainType> = BTreeMap::new();
    let mut site_plans: BTreeMap<usize, ClosSitePlan> = BTreeMap::new();

    // Process sites in creation order so nested closure captures resolve cleanly.
    for (&site_id, (fn_key, cap_arity)) in &raw_sites {
        let raw_caps = body_inputs_by_site
            .get(&site_id)
            .map(|ins| ins[..(*cap_arity).min(ins.len())].to_vec())
            .unwrap_or_default();
        let resolved_caps: Vec<PlainType> = raw_caps
            .iter()
            .map(|t| rewrite_fn_and_shared_ty(t, &fn_reprs))
            .collect();
        site_plans.insert(
            site_id,
            ClosSitePlan {
                site_id,
                fn_key: fn_key.clone(),
                cap_tys: resolved_caps,
            },
        );

        // Recompute `fn_reprs[fn_key]` over all sites seen so far for `fn_key`:
        let group_caps: Vec<Vec<PlainType>> = site_plans
            .values()
            .filter(|sp| &sp.fn_key == fn_key)
            .map(|sp| sp.cap_tys.clone())
            .collect();
        fn_reprs.insert(fn_key.clone(), closure_group_repr_ty(&group_caps));
    }

    let mut groups_by_fn: BTreeMap<String, Vec<ClosSitePlan>> = BTreeMap::new();
    for sp in site_plans.values() {
        groups_by_fn
            .entry(sp.fn_key.clone())
            .or_default()
            .push(sp.clone());
    }

    // Rewrite `apply_clos_*` dispatch procedures before erasing `Fn(...)` types on their head input.
    for proc_ir in &mut module.procs {
        if proc_ir.name.starts_with("apply_clos_") {
            if let Some(clos_in) = proc_ir.inputs.first().cloned() {
                let fn_key = clos_in.ty.to_string();
                if let Some(group) = groups_by_fn.get(&fn_key) {
                    let repr_ty = fn_reprs[&fn_key].clone();
                    let param_in = proc_ir.inputs.get(1).cloned();
                    let disp_outs: Vec<TypedReg> = proc_ir
                        .outputs
                        .iter()
                        .map(|r| TypedReg::new(r.name.clone(), rewrite_fn_and_shared_ty(&r.ty, &fn_reprs)))
                        .collect();
                    let mut fresh = 0usize;
                    let clos_head = TypedReg::new(clos_in.name, repr_ty);
                    proc_ir.body = build_ground_clos_dispatch(
                        group,
                        0,
                        &clos_head,
                        param_in.as_ref(),
                        &disp_outs,
                        &mut fresh,
                    );
                }
            }
        }
    }

    // Rewrite all `Fn(...)` and unrestricted `!T` types across every procedure.
    for proc_ir in &mut module.procs {
        for r in &mut proc_ir.inputs {
            r.ty = rewrite_fn_and_shared_ty(&r.ty, &fn_reprs);
        }
        for r in &mut proc_ir.outputs {
            r.ty = rewrite_fn_and_shared_ty(&r.ty, &fn_reprs);
        }
        rewrite_fn_and_shared_in_body(&mut proc_ir.body, &fn_reprs);
    }

    // Lower `pack_clos_<id>`, `promote_shared`, and `unshare_clos` in all procedure bodies.
    for proc_ir in &mut module.procs {
        let mut fresh_idx = max_numeric_suffix_in_proc(proc_ir) + 1;
        rewrite_clos_ops_in_body(&mut proc_ir.body, &site_plans, &groups_by_fn, &mut fresh_idx);
    }
}

fn collect_pack_clos_sites(body: &LpvmBody, out: &mut BTreeMap<usize, (String, usize)>) {
    for goal in &body.goals {
        if let LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } = goal
        {
            if let Some(id_str) = op.strip_prefix("pack_clos_") {
                if let (Ok(sid), Some(clos_out)) = (id_str.parse::<usize>(), outputs.first()) {
                    out.insert(sid, (clos_out.ty.to_string(), inputs.len()));
                }
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_pack_clos_sites(on_true, out);
        collect_pack_clos_sites(on_false, out);
    }
}

fn cap_tuple_ty(caps: &[PlainType]) -> PlainType {
    match caps {
        [] => PlainType::int(),
        [single] => single.clone(),
        [first, rest @ ..] => PlainType::tensor(first.clone(), cap_tuple_ty(rest)),
    }
}

fn closure_group_repr_ty(group_caps: &[Vec<PlainType>]) -> PlainType {
    match group_caps {
        [] => PlainType::int(),
        [single] => cap_tuple_ty(single),
        [first, rest @ ..] => PlainType::sum(cap_tuple_ty(first), closure_group_repr_ty(rest)),
    }
}

fn rewrite_fn_and_shared_ty(ty: &PlainType, fn_reprs: &BTreeMap<String, PlainType>) -> PlainType {
    match ty {
        PlainType::Fn { .. } => fn_reprs
            .get(&ty.to_string())
            .cloned()
            .unwrap_or_else(PlainType::int),
        PlainType::Tensor(a, b) => PlainType::tensor(
            rewrite_fn_and_shared_ty(a, fn_reprs),
            rewrite_fn_and_shared_ty(b, fn_reprs),
        ),
        PlainType::Sum(a, b) => PlainType::sum(
            rewrite_fn_and_shared_ty(a, fn_reprs),
            rewrite_fn_and_shared_ty(b, fn_reprs),
        ),
        PlainType::Shared(inner) => {
            let r_inner = rewrite_fn_and_shared_ty(inner, fn_reprs);
            if r_inner.is_unrestricted() {
                r_inner
            } else {
                PlainType::shared(r_inner)
            }
        }
        PlainType::Resource(_) | PlainType::Scalar(_) | PlainType::Empty => ty.clone(),
    }
}

fn rewrite_fn_and_shared_in_body(body: &mut LpvmBody, fn_reprs: &BTreeMap<String, PlainType>) {
    for goal in &mut body.goals {
        match goal {
            LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
                for r in outputs {
                    r.ty = rewrite_fn_and_shared_ty(&r.ty, fn_reprs);
                }
            }
            LpvmGoal::AssertCmp { .. } => {}
            LpvmGoal::InspectTag {
                tag_out, sum_out, ..
            } => {
                tag_out.ty = rewrite_fn_and_shared_ty(&tag_out.ty, fn_reprs);
                sum_out.ty = rewrite_fn_and_shared_ty(&sum_out.ty, fn_reprs);
            }
            LpvmGoal::UnpackInl { out: Some(r), .. }
            | LpvmGoal::UnpackInr { out: Some(r), .. }
            | LpvmGoal::PackInl { sum_out: r, .. }
            | LpvmGoal::PackInr { sum_out: r, .. }
            | LpvmGoal::PackPair { pair_out: r, .. } => {
                r.ty = rewrite_fn_and_shared_ty(&r.ty, fn_reprs);
            }
            LpvmGoal::UnpackInl { out: None, .. } | LpvmGoal::UnpackInr { out: None, .. } => {}
            LpvmGoal::UnpackPair {
                left_out,
                right_out,
                ..
            } => {
                left_out.ty = rewrite_fn_and_shared_ty(&left_out.ty, fn_reprs);
                right_out.ty = rewrite_fn_and_shared_ty(&right_out.ty, fn_reprs);
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_fn_and_shared_in_body(on_true, fn_reprs);
        rewrite_fn_and_shared_in_body(on_false, fn_reprs);
    }
}

fn rewrite_clos_ops_in_body(
    body: &mut LpvmBody,
    site_plans: &BTreeMap<usize, ClosSitePlan>,
    groups_by_fn: &BTreeMap<String, Vec<ClosSitePlan>>,
    fresh_idx: &mut usize,
) {
    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op.starts_with("pack_clos_") && outputs.len() == 1 => {
                let sid = op
                    .strip_prefix("pack_clos_")
                    .and_then(|s| s.parse::<usize>().ok())
                    .expect("valid site_id");
                let plan = &site_plans[&sid];
                let group = &groups_by_fn[&plan.fn_key];
                let pos = group
                    .iter()
                    .position(|sp| sp.site_id == sid)
                    .expect("site in group");
                let group_caps: Vec<Vec<PlainType>> =
                    group.iter().map(|sp| sp.cap_tys.clone()).collect();
                emit_pack_clos_goals(
                    &inputs,
                    &plan.cap_tys,
                    pos,
                    &group_caps,
                    outputs[0].clone(),
                    fresh_idx,
                    &mut new_goals,
                );
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if (op == "promote_shared" || op == "unshare_clos") && outputs.len() == 1 => {
                if inputs.is_empty() {
                    new_goals.push(LpvmGoal::PrimOp {
                        op: "const_int".to_string(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs,
                    });
                } else {
                    new_goals.push(make_move_or_copy_goal(
                        inputs[0].clone(),
                        outputs[0].clone(),
                    ));
                }
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_clos_ops_in_body(on_true, site_plans, groups_by_fn, fresh_idx);
        rewrite_clos_ops_in_body(on_false, site_plans, groups_by_fn, fresh_idx);
    }
}

fn emit_pack_clos_goals(
    cap_vals: &[LpvmVal],
    cap_tys: &[PlainType],
    pos: usize,
    group_caps: &[Vec<PlainType>],
    clos_out: TypedReg,
    fresh_idx: &mut usize,
    goals: &mut Vec<LpvmGoal>,
) {
    let m = group_caps.len();
    let tuple_ty = cap_tuple_ty(cap_tys);

    // If `m == 1`, write directly into `clos_out` when possible:
    if m == 1 {
        emit_pack_tuple_into(cap_vals, cap_tys, clos_out, fresh_idx, goals);
        return;
    }

    let cap_reg = TypedReg::new(format!("_clos_cap_{}", *fresh_idx), tuple_ty);
    *fresh_idx += 1;
    emit_pack_tuple_into(cap_vals, cap_tys, cap_reg.clone(), fresh_idx, goals);

    // Inject `cap_reg` at `pos` into `S_0 = T_0 ⊕ (T_1 ⊕ ... ⊕ T_{m-1})`:
    let mut cur_val = LpvmVal::Reg(cap_reg.name);
    if pos + 1 < m {
        let sum_at_pos = closure_group_repr_ty(&group_caps[pos..]);
        let dst = if pos == 0 {
            clos_out.clone()
        } else {
            let r = TypedReg::new(format!("_clos_sum_{}", *fresh_idx), sum_at_pos);
            *fresh_idx += 1;
            r
        };
        goals.push(LpvmGoal::PackInl {
            in_val: Some(cur_val),
            sum_out: dst.clone(),
        });
        cur_val = LpvmVal::Reg(dst.name);
    }

    for k in (0..pos).rev() {
        let sum_at_k = closure_group_repr_ty(&group_caps[k..]);
        let dst = if k == 0 {
            clos_out.clone()
        } else {
            let r = TypedReg::new(format!("_clos_sum_{}", *fresh_idx), sum_at_k);
            *fresh_idx += 1;
            r
        };
        goals.push(LpvmGoal::PackInr {
            in_val: Some(cur_val),
            sum_out: dst.clone(),
        });
        cur_val = LpvmVal::Reg(dst.name);
    }
}

fn emit_pack_tuple_into(
    vals: &[LpvmVal],
    tys: &[PlainType],
    dst: TypedReg,
    fresh_idx: &mut usize,
    goals: &mut Vec<LpvmGoal>,
) {
    match (vals, tys) {
        ([], []) => {
            goals.push(LpvmGoal::PrimOp {
                op: "const_int".to_string(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![dst],
            });
        }
        ([v], [_]) => {
            match v {
                LpvmVal::IntLit(n) => goals.push(LpvmGoal::PrimOp {
                    op: "const_int".to_string(),
                    inputs: vec![LpvmVal::IntLit(*n)],
                    outputs: vec![dst],
                }),
                LpvmVal::BoolLit(b) => goals.push(LpvmGoal::PrimOp {
                    op: "const_bool".to_string(),
                    inputs: vec![LpvmVal::BoolLit(*b)],
                    outputs: vec![dst],
                }),
                reg_v => goals.push(make_move_or_copy_goal(reg_v.clone(), dst)),
            }
        }
        ([v_head, v_rest @ ..], [_t_head, t_rest @ ..]) => {
            let rest_ty = cap_tuple_ty(t_rest);
            let rest_reg = TypedReg::new(format!("_clos_tup_{}", *fresh_idx), rest_ty);
            *fresh_idx += 1;
            emit_pack_tuple_into(v_rest, t_rest, rest_reg.clone(), fresh_idx, goals);
            goals.push(LpvmGoal::PackPair {
                left: v_head.clone(),
                right: LpvmVal::Reg(rest_reg.name),
                pair_out: dst,
            });
        }
        _ => unreachable!("capture value/type arity matched"),
    }
}

fn build_ground_clos_dispatch(
    group: &[ClosSitePlan],
    idx: usize,
    clos_reg: &TypedReg,
    param_in: Option<&TypedReg>,
    disp_outputs: &[TypedReg],
    fresh: &mut usize,
) -> LpvmBody {
    let site = &group[idx];
    if idx + 1 == group.len() {
        let mut goals = Vec::new();
        let cap_vals = emit_unpack_tuple(&clos_reg.name, &site.cap_tys, fresh, &mut goals);
        let mut call_inputs = cap_vals;
        if let Some(p_reg) = param_in {
            call_inputs.push(LpvmVal::Reg(p_reg.name.clone()));
        }
        goals.push(LpvmGoal::Call {
            callee: format!("clos_{}_body", site.site_id),
            inputs: call_inputs,
            outputs: disp_outputs.to_vec(),
        });
        return LpvmBody::done(goals);
    }

    let tag_reg = TypedReg::new(format!("_ctag_{}", *fresh), PlainType::int());
    let mid_reg = TypedReg::new(format!("_cmid_{}", *fresh), clos_reg.ty.clone());
    let left_ty = cap_tuple_ty(&site.cap_tys);
    let left_reg = TypedReg::new(format!("_cleft_{}", *fresh), left_ty);
    let rest_caps: Vec<Vec<PlainType>> = group[(idx + 1)..]
        .iter()
        .map(|sp| sp.cap_tys.clone())
        .collect();
    let right_ty = closure_group_repr_ty(&rest_caps);
    let right_reg = TypedReg::new(format!("_cright_{}", *fresh), right_ty);
    *fresh += 1;

    let mut true_goals = vec![LpvmGoal::UnpackInl {
        sum_in: mid_reg.name.clone(),
        out: Some(left_reg.clone()),
    }];
    let cap_vals = emit_unpack_tuple(&left_reg.name, &site.cap_tys, fresh, &mut true_goals);
    let mut call_inputs = cap_vals;
    if let Some(p_reg) = param_in {
        call_inputs.push(LpvmVal::Reg(p_reg.name.clone()));
    }
    true_goals.push(LpvmGoal::Call {
        callee: format!("clos_{}_body", site.site_id),
        inputs: call_inputs,
        outputs: disp_outputs.to_vec(),
    });

    let mut false_sub = build_ground_clos_dispatch(
        group,
        idx + 1,
        &right_reg,
        param_in,
        disp_outputs,
        fresh,
    );
    false_sub.goals.insert(
        0,
        LpvmGoal::UnpackInr {
            sum_in: mid_reg.name.clone(),
            out: Some(right_reg),
        },
    );

    LpvmBody::switch_cmp(
        vec![LpvmGoal::InspectTag {
            sum_in: clos_reg.name.clone(),
            tag_out: tag_reg.clone(),
            sum_out: mid_reg,
        }],
        CmpOp::Eq,
        LpvmVal::Reg(tag_reg.name),
        LpvmVal::IntLit(0),
        LpvmBody::done(true_goals),
        false_sub,
    )
}

fn emit_unpack_tuple(
    tuple_reg_name: &str,
    tys: &[PlainType],
    fresh: &mut usize,
    goals: &mut Vec<LpvmGoal>,
) -> Vec<LpvmVal> {
    match tys {
        [] => Vec::new(),
        [_] => vec![LpvmVal::Reg(tuple_reg_name.to_string())],
        [t_head, t_rest @ ..] => {
            let l_reg = TypedReg::new(format!("_ccap_{}", *fresh), t_head.clone());
            let r_reg = TypedReg::new(format!("_crest_{}", *fresh), cap_tuple_ty(t_rest));
            *fresh += 1;
            goals.push(LpvmGoal::UnpackPair {
                pair_in: tuple_reg_name.to_string(),
                left_out: l_reg.clone(),
                right_out: r_reg.clone(),
            });
            let mut out = vec![LpvmVal::Reg(l_reg.name)];
            out.extend(emit_unpack_tuple(&r_reg.name, t_rest, fresh, goals));
            out
        }
    }
}

/// Canonical `LPVM_L` procedure name for a carrier-changing `startup` (`1 / S_r`)
/// or `shutdown` (`S_r / 1`) lifecycle reaction omitted from `step_tag_<root>`.
pub fn lifecycle_proc_name(is_startup: bool, rid: ReactionNodeId) -> String {
    let kind = if is_startup { "startup" } else { "shutdown" };
    format!("_lifecycle_{kind}_{}", rid.0)
}

/// Synthesizes first-order `LPVM_L` procedures for carrier-changing `startup`
/// (`1 / S_r`) and `shutdown` (`S_r / 1`) lifecycle reactions before running
/// [`canonicalize_reactor_lpvm`].
pub fn canonicalize_verified_reactor_lpvm(
    verified: &VerifiedReactorModule,
    module: &mut LpvmModule,
    preserved_names: &BTreeSet<String>,
) {
    synthesize_lifecycle_procs(verified, module);
    canonicalize_reactor_lpvm(module, preserved_names);
}

/// Runs [`synthesize_lifecycle_procs`] and `ActQ`/`or_int` canonicalization, snapshots
/// all non-`step_tag_*`/non-`join_*` reaction and lifecycle procedures BEFORE
/// `specialize_reactor_step_tag` prunes them, and then specializes `module` identically
/// to [`canonicalize_verified_reactor_lpvm`] (`specs/013-parallel-reactor-scheduler.md` §1.1).
pub fn prepare_verified_reactor_lpvm_with_parallel_snapshot(
    verified: &VerifiedReactorModule,
    module: &mut LpvmModule,
    preserved_names: &BTreeSet<String>,
) -> Vec<LpvmProc> {
    synthesize_lifecycle_procs(verified, module);
    canonicalize_actq_and_or_int(module);
    let parallel_snapshot: Vec<LpvmProc> = module
        .procs
        .iter()
        .filter(|p| !p.name.starts_with("step_tag_") && !p.name.starts_with("join_"))
        .cloned()
        .collect();
    specialize_reactor_step_tag(module, preserved_names);
    canonicalize_scalar_binops_and_moves(module);
    parallel_snapshot
}

/// Canonicalizes `Reactor` IR constructs (`move_val`, `or_int`, `ActQ<A>`,
/// `schedule_<act>`) AND specializes `step_tag_<root>` across its acyclic
/// `react_*` / `join_*` stages so cross-reactor relational `Oct_≠` proofs
/// (`POS-04`) and zero-boxing linear `Buf` handoffs (`POS-01`) succeed.
pub fn canonicalize_reactor_lpvm(
    module: &mut LpvmModule,
    preserved_names: &BTreeSet<String>,
) {
    canonicalize_actq_and_or_int(module);
    specialize_reactor_step_tag(module, preserved_names);
    canonicalize_scalar_binops_and_moves(module);
}

fn synthesize_lifecycle_procs(verified: &VerifiedReactorModule, module: &mut LpvmModule) {
    let hierarchy = &verified.hierarchy;
    let ownership = &verified.ownership;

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

    let mut fresh_counter = 0usize;
    for &rid in &verified.schedule.topological_order {
        let r = &hierarchy.reactions[rid.0];
        let pure_startup =
            r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup;
        let pure_shutdown =
            r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Shutdown;
        let carrier_changing = r
            .decl
            .state_flow
            .as_ref()
            .is_some_and(|f| f.before != f.after);
        if !((pure_startup || pure_shutdown) && carrier_changing) {
            continue;
        }
        let proc_name = lifecycle_proc_name(pure_startup, rid);
        if module.procs.iter().any(|p| p.name == proc_name) {
            continue;
        }
        let proc_ir = lower_lifecycle_reaction_proc(
            verified,
            &canonical_port,
            r,
            proc_name,
            &mut fresh_counter,
        );
        module.procs.push(proc_ir);
    }
}

fn lower_lifecycle_reaction_proc(
    verified: &VerifiedReactorModule,
    canonical_port: &[PortNodeId],
    r: &ReactionInstance,
    proc_name: String,
    fresh_counter: &mut usize,
) -> LpvmProc {
    let hierarchy = &verified.hierarchy;
    let inst = &hierarchy.instances[r.owner.0];
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    let mut cur_state: Option<LpvmVal> = None;
    let mut state_out_reg: Option<TypedReg> = None;

    if let Some(flow) = &r.decl.state_flow {
        let st_base = inst
            .state
            .as_ref()
            .map(|st| sanitize_ident(&st.name))
            .unwrap_or_else(|| "state".to_string());
        if !flow.before.is_unit_erased() {
            let s_in_name = r
                .decl
                .body
                .state_in_reg
                .clone()
                .unwrap_or_else(|| format!("{st_base}_0"));
            inputs.push(TypedReg::new(s_in_name.clone(), flow.before.clone()));
            cur_state = Some(LpvmVal::Reg(s_in_name));
        }
        if !flow.after.is_unit_erased() {
            let s_out = TypedReg::new(format!("{st_base}_out"), flow.after.clone());
            outputs.push(s_out.clone());
            state_out_reg = Some(s_out);
        }
    }

    for sb in &r.decl.sources {
        let pid = hierarchy
            .resolve_port_ref(r.owner, &sb.port)
            .expect("verified source");
        let p_ty = &hierarchy.ports[pid.0].ty;
        inputs.push(TypedReg::new(sb.param_reg.clone(), maybe_type(p_ty)));
    }

    let mut effect_in_regs: BTreeMap<PortRef, String> = BTreeMap::new();
    let mut effect_out_regs: Vec<(PortRef, TypedReg)> = Vec::new();
    for eb in &r.decl.effects {
        let pid = hierarchy
            .resolve_port_ref(r.owner, &eb.port)
            .expect("verified effect");
        let canon = canonical_port[pid.0];
        let p = &hierarchy.ports[canon.0];
        let m_ty = maybe_type(&p.ty);
        let writers = verified
            .ownership
            .reaction_writers
            .get(&canon)
            .map_or(0, Vec::len);
        if p.ty.is_unrestricted() && writers >= 2 {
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
        let q_ty = actq_type(&hierarchy.actions[aid.0].decl.payload_ty);
        let in_name = format!("actq_{}_in", sanitize_ident(&ab.action));
        let out_name = format!("actq_{}_out", sanitize_ident(&ab.action));
        inputs.push(TypedReg::new(in_name.clone(), q_ty.clone()));
        let out_reg = TypedReg::new(out_name, q_ty);
        outputs.push(out_reg.clone());
        cur_actqs.insert(ab.action.clone(), in_name);
        actq_out_regs.push((ab.action.clone(), out_reg));
    }

    let body = lower_lifecycle_block(
        verified,
        r,
        &r.decl.body.block,
        cur_state,
        effect_in_regs,
        cur_actqs,
        &state_out_reg,
        &effect_out_regs,
        &actq_out_regs,
        fresh_counter,
    );

    LpvmProc::new(proc_name, inputs, outputs, body).with_span(r.decl.span.clone())
}

#[allow(clippy::too_many_arguments)]
fn lower_lifecycle_block(
    verified: &VerifiedReactorModule,
    r: &ReactionInstance,
    block: &ReactionBlock,
    mut cur_state: Option<LpvmVal>,
    mut cur_effects: BTreeMap<PortRef, String>,
    mut cur_actqs: BTreeMap<String, String>,
    state_out_reg: &Option<TypedReg>,
    effect_out_regs: &[(PortRef, TypedReg)],
    actq_out_regs: &[(String, TypedReg)],
    fresh_counter: &mut usize,
) -> LpvmBody {
    let hierarchy = &verified.hierarchy;
    let inst = &hierarchy.instances[r.owner.0];
    let mut goals = Vec::new();

    let mut fresh_reg = |prefix: &str| -> String {
        let id = *fresh_counter;
        *fresh_counter += 1;
        format!("_lc_{prefix}_{id}")
    };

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
                let pid = hierarchy
                    .resolve_port_ref(r.owner, port)
                    .expect("verified effect port");
                let p_ty = &hierarchy.ports[pid.0].ty;
                let tmp_name = fresh_reg(&sanitize_ident(&port.to_string()));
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
                let pid = hierarchy
                    .resolve_port_ref(r.owner, port)
                    .expect("verified effect port");
                let p_ty = &hierarchy.ports[pid.0].ty;
                let tmp_name = fresh_reg(&sanitize_ident(&port.to_string()));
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
                let act_decl = &hierarchy.actions[aid.0].decl;
                let prev_q = cur_actqs[action].clone();
                let next_q = fresh_reg(&format!("actq_{}", sanitize_ident(action)));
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
            if let Some(st_out) = state_out_reg {
                match &cur_state {
                    Some(LpvmVal::Reg(cur_name)) => {
                        if cur_name != &st_out.name {
                            goals.push(make_move_or_copy_goal(
                                LpvmVal::Reg(cur_name.clone()),
                                st_out.clone(),
                            ));
                        }
                    }
                    Some(LpvmVal::IntLit(n)) => {
                        goals.push(LpvmGoal::PrimOp {
                            op: "const_int".to_string(),
                            inputs: vec![LpvmVal::IntLit(*n)],
                            outputs: vec![st_out.clone()],
                        });
                    }
                    Some(LpvmVal::BoolLit(b)) => {
                        goals.push(LpvmGoal::PrimOp {
                            op: "const_bool".to_string(),
                            inputs: vec![LpvmVal::BoolLit(*b)],
                            outputs: vec![st_out.clone()],
                        });
                    }
                    Some(LpvmVal::Bytes(bs)) => {
                        goals.push(LpvmGoal::PrimOp {
                            op: "const_bytes".to_string(),
                            inputs: vec![LpvmVal::Bytes(bs.clone())],
                            outputs: vec![st_out.clone()],
                        });
                    }
                    None => {}
                }
            }

            for (port, eff_out) in effect_out_regs {
                if let Some(cur_name) = cur_effects.get(port) {
                    if cur_name != &eff_out.name {
                        goals.push(make_move_or_copy_goal(
                            LpvmVal::Reg(cur_name.clone()),
                            eff_out.clone(),
                        ));
                    }
                } else {
                    goals.push(LpvmGoal::PackInl {
                        in_val: None,
                        sum_out: eff_out.clone(),
                    });
                }
            }

            for (act, q_out) in actq_out_regs {
                let cur_name = &cur_actqs[act];
                if cur_name != &q_out.name {
                    goals.push(make_move_or_copy_goal(
                        LpvmVal::Reg(cur_name.clone()),
                        q_out.clone(),
                    ));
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
            let true_body = lower_lifecycle_block(
                verified,
                r,
                on_true,
                cur_state.clone(),
                cur_effects.clone(),
                cur_actqs.clone(),
                state_out_reg,
                effect_out_regs,
                actq_out_regs,
                fresh_counter,
            );
            let false_body = lower_lifecycle_block(
                verified,
                r,
                on_false,
                cur_state,
                cur_effects,
                cur_actqs,
                state_out_reg,
                effect_out_regs,
                actq_out_regs,
                fresh_counter,
            );
            LpvmBody::switch_cmp(goals, *op, lhs.clone(), rhs.clone(), true_body, false_body)
        }
    }
}

fn canonicalize_actq_and_or_int(module: &mut LpvmModule) {
    // 1. Discover any `ActQ<Payload>` types and rewrite them to `List(Int ⊗ Payload)`
    // (or `List(Int)` when `Payload == 1`).
    let mut actq_rewrites: BTreeMap<String, PlainType> = BTreeMap::new();
    for proc_ir in &module.procs {
        for r in proc_ir.inputs.iter().chain(proc_ir.outputs.iter()) {
            collect_actq_types(&r.ty, &mut actq_rewrites);
        }
        collect_actq_types_in_body(&proc_ir.body, &mut actq_rewrites);
    }

    if !actq_rewrites.is_empty() {
        for proc_ir in &mut module.procs {
            for r in &mut proc_ir.inputs {
                r.ty = rewrite_plain_type(&r.ty, &actq_rewrites);
            }
            for r in &mut proc_ir.outputs {
                r.ty = rewrite_plain_type(&r.ty, &actq_rewrites);
            }
            rewrite_types_in_body(&mut proc_ir.body, &actq_rewrites);
        }
    }

    // 2. Rewrite `schedule_<act>` and `or_int` inside every procedure body.
    for proc_ir in &mut module.procs {
        let mut fresh_idx = max_numeric_suffix_in_proc(proc_ir) + 1;
        rewrite_reactor_ops_in_body(&mut proc_ir.body, &mut fresh_idx);
    }
}

fn collect_actq_types(ty: &PlainType, out: &mut BTreeMap<String, PlainType>) {
    match ty {
        PlainType::Resource(r) => {
            if let Some(inner) = r.strip_prefix("ActQ<").and_then(|s| s.strip_suffix('>')) {
                let inner = inner.trim();
                let list_ty = if inner == "1" {
                    PlainType::resource("List(Int)")
                } else {
                    PlainType::resource(format!("List(Int ⊗ ({inner}))"))
                        .to_string()
                        .pipe(|_| {
                            let payload_ty = parse_actq_payload_ty(inner);
                            let elem = PlainType::tensor(PlainType::int(), payload_ty);
                            PlainType::resource(format!("List({elem})"))
                        })
                };
                out.insert(r.clone(), list_ty);
            }
        }
        PlainType::Tensor(a, b) | PlainType::Sum(a, b) => {
            collect_actq_types(a, out);
            collect_actq_types(b, out);
        }
        PlainType::Shared(inner) => collect_actq_types(inner, out),
        PlainType::Scalar(_) | PlainType::Empty | PlainType::Fn { .. } => {}
    }
}

trait PipeExt: Sized {
    fn pipe<R>(self, f: impl FnOnce(Self) -> R) -> R {
        f(self)
    }
}
impl<T> PipeExt for T {}

fn parse_actq_payload_ty(raw: &str) -> PlainType {
    match raw.trim() {
        "1" => PlainType::unit(),
        "Int" => PlainType::int(),
        "Bool" => PlainType::bool_ty(),
        s if s.starts_with('!') => PlainType::shared(parse_actq_payload_ty(&s[1..])),
        other => PlainType::resource(other),
    }
}

fn collect_actq_types_in_body(body: &LpvmBody, out: &mut BTreeMap<String, PlainType>) {
    for g in &body.goals {
        for r in g.defined_regs() {
            collect_actq_types(&r.ty, out);
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_actq_types_in_body(on_true, out);
        collect_actq_types_in_body(on_false, out);
    }
}

fn rewrite_reactor_ops_in_body(body: &mut LpvmBody, fresh_idx: &mut usize) {
    let mut new_goals = Vec::with_capacity(body.goals.len());
    for goal in std::mem::take(&mut body.goals) {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == "or_int" && !inputs.is_empty() && outputs.len() == 1 => {
                if inputs.len() == 1 {
                    new_goals.push(LpvmGoal::PrimOp {
                        op: "copy_int".to_string(),
                        inputs,
                        outputs,
                    });
                } else {
                    let mut acc = inputs[0].clone();
                    for (idx, item) in inputs.iter().enumerate().skip(1) {
                        let out_reg = if idx + 1 == inputs.len() {
                            outputs[0].clone()
                        } else {
                            let r = TypedReg::new(
                                format!("_or_acc_{}", *fresh_idx),
                                PlainType::int(),
                            );
                            *fresh_idx += 1;
                            r
                        };
                        new_goals.push(LpvmGoal::PrimOp {
                            op: "add_int".to_string(),
                            inputs: vec![acc, item.clone()],
                            outputs: vec![out_reg.clone()],
                        });
                        acc = LpvmVal::Reg(out_reg.name);
                    }
                }
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op.starts_with("schedule_") && inputs.len() >= 2 && outputs.len() == 1 => {
                let prev_q = inputs[0].clone();
                let delay_val = inputs[1].clone();
                let out_q = outputs[0].clone();
                if inputs.len() == 2 {
                    new_goals.push(LpvmGoal::PrimOp {
                        op: "pack_cons".to_string(),
                        inputs: vec![delay_val, prev_q],
                        outputs: vec![out_q],
                    });
                } else {
                    let elem_ty = list_elem_type(&out_q.ty).expect("ActQ rewritten to List(...)");
                    let ev_reg = TypedReg::new(format!("_act_ev_{}", *fresh_idx), elem_ty);
                    *fresh_idx += 1;
                    new_goals.push(LpvmGoal::PackPair {
                        left: delay_val,
                        right: inputs[2].clone(),
                        pair_out: ev_reg.clone(),
                    });
                    new_goals.push(LpvmGoal::PrimOp {
                        op: "pack_cons".to_string(),
                        inputs: vec![LpvmVal::Reg(ev_reg.name), prev_q],
                        outputs: vec![out_q],
                    });
                }
            }
            other => new_goals.push(other),
        }
    }
    body.goals = new_goals;

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_reactor_ops_in_body(on_true, fresh_idx);
        rewrite_reactor_ops_in_body(on_false, fresh_idx);
    }
}

/// Unfolds all non-recursive procedures in `module` whose name starts with `helper_prefix`
/// directly into `target_proc_name` (`BUG-009`: reaction-local `__rxn_*_branch_*` helpers).
pub fn inline_nonrecursive_helpers_into(
    module: &mut LpvmModule,
    target_proc_name: &str,
    helper_prefix: &str,
) {
    let Some(target_idx) = module
        .procs
        .iter()
        .position(|p| p.name == target_proc_name)
    else {
        return;
    };
    let call_sccs = compute_call_sccs(module);
    let mut recursive_idxs = BTreeSet::new();
    for cscc in &call_sccs {
        if cscc.is_recursive {
            for &idx in &cscc.members {
                recursive_idxs.insert(idx);
            }
        }
    }

    let mut inlineable: BTreeMap<String, LpvmProc> = BTreeMap::new();
    for (idx, p) in module.procs.iter().enumerate() {
        if idx != target_idx && !recursive_idxs.contains(&idx) && p.name.starts_with(helper_prefix)
        {
            inlineable.insert(p.name.clone(), p.clone());
        }
    }
    if inlineable.is_empty() {
        return;
    }

    let mut target_proc = module.procs[target_idx].clone();
    let mut fresh_counter = max_numeric_suffix_in_proc(&target_proc) + 1;
    for _ in 0..(inlineable.len() + 2) {
        if !inline_calls_in_body(&mut target_proc.body, &inlineable, &mut fresh_counter) {
            break;
        }
    }
    module.procs[target_idx] = target_proc;
    module.procs.retain(|p| !inlineable.contains_key(&p.name));
}

/// Maximum number of `join_*` continuation stages unfolded into `step_tag_<root>`
/// before retaining the linear-size `O(N)` `join_*` chain (avoids `O(2^N)` branch
/// blowup on wide `N > 64` topologies such as `specs/013` `POS-04`).
const MAX_SPECIALIZE_JOINS: usize = 12;

/// Unfolds acyclic `react_*` and `join_*` procedures into `step_tag_<root>` and
/// reduces statically known sum tags/payloads (`PackInl`/`PackInr` ->
/// `InspectTag` -> `SwitchCmp` -> `UnpackInl`/`UnpackInr`).
fn specialize_reactor_step_tag(
    module: &mut LpvmModule,
    preserved_names: &BTreeSet<String>,
) {
    let Some(step_idx) = module
        .procs
        .iter()
        .position(|p| p.name.starts_with("step_tag_"))
    else {
        return;
    };

    let join_count = module
        .procs
        .iter()
        .filter(|p| p.name.starts_with("join_"))
        .count();
    if join_count > MAX_SPECIALIZE_JOINS {
        return;
    }

    let mut inlineable: BTreeMap<String, LpvmProc> = BTreeMap::new();
    for (idx, p) in module.procs.iter().enumerate() {
        if idx != step_idx
            && (p.name.starts_with("react_") || p.name.starts_with("join_"))
            && p.contracts.requires.is_empty()
            && p.contracts.ensures.is_empty()
            && p.contracts.decreases.is_none()
        {
            inlineable.insert(p.name.clone(), p.clone());
        }
    }

    if inlineable.is_empty() {
        return;
    }

    let mut step_proc = module.procs[step_idx].clone();
    let mut fresh_counter = max_numeric_suffix_in_proc(&step_proc) + 1;

    // Bounded fixed-point unfolding across the finite acyclic reaction DAG.
    for _ in 0..(inlineable.len() + 2) {
        let changed = inline_calls_in_body(&mut step_proc.body, &inlineable, &mut fresh_counter);
        if !changed {
            break;
        }
    }

    for _ in 0..8 {
        let before = step_proc.body.clone();
        reduce_known_sums_in_proc(&mut step_proc);
        if step_proc.body == before {
            break;
        }
    }
    module.procs[step_idx] = step_proc;

    // Retain `step_tag_<root>` plus any explicitly preserved `react_*`/`join_*` procedures.
    module.procs.retain(|p| {
        p.name.starts_with("step_tag_")
            || preserved_names.contains(&p.name)
            || !inlineable.contains_key(&p.name)
    });
}

fn inline_calls_in_body(
    body: &mut LpvmBody,
    inlineable: &BTreeMap<String, LpvmProc>,
    fresh_counter: &mut usize,
) -> bool {
    let mut changed = false;

    // First recurse into existing switch arms.
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        changed |= inline_calls_in_body(on_true, inlineable, fresh_counter);
        changed |= inline_calls_in_body(on_false, inlineable, fresh_counter);
    }

    // Find the first inlineable call in `body.goals`.
    let Some(call_pos) = body.goals.iter().position(|g| {
        matches!(g, LpvmGoal::Call { callee, .. } if inlineable.contains_key(callee))
    }) else {
        return changed;
    };

    let prefix_goals: Vec<LpvmGoal> = body.goals.drain(..call_pos).collect();
    let mut suffix_goals = std::mem::take(&mut body.goals);
    let call_goal = suffix_goals.remove(0);
    let orig_end = std::mem::replace(&mut body.end, LpvmEnd::Done);

    let LpvmGoal::Call {
        callee,
        inputs: actual_ins,
        outputs: actual_outs,
    } = call_goal
    else {
        unreachable!()
    };

    let callee_proc = &inlineable[&callee];
    let continuation = LpvmBody {
        goals: suffix_goals,
        end: orig_end,
    };

    let mut expanded = instantiate_callee_body(
        callee_proc,
        &actual_ins,
        &actual_outs,
        &continuation,
        fresh_counter,
    );
    let mut merged = prefix_goals;
    merged.append(&mut expanded.goals);
    expanded.goals = merged;
    *body = expanded;

    // Continue inlining any remaining calls in the newly spliced body.
    let _ = inline_calls_in_body(body, inlineable, fresh_counter);
    true
}

fn instantiate_callee_body(
    callee: &LpvmProc,
    actual_ins: &[LpvmVal],
    actual_outs: &[TypedReg],
    continuation: &LpvmBody,
    fresh_counter: &mut usize,
) -> LpvmBody {
    let call_id = *fresh_counter;
    *fresh_counter += 1;

    let mut reg_map: BTreeMap<String, LpvmVal> = BTreeMap::new();
    for (formal_in, act_val) in callee.inputs.iter().zip(actual_ins.iter()) {
        reg_map.insert(formal_in.name.clone(), act_val.clone());
    }

    let mut out_rename: BTreeMap<String, TypedReg> = BTreeMap::new();
    for (formal_out, act_out) in callee.outputs.iter().zip(actual_outs.iter()) {
        out_rename.insert(formal_out.name.clone(), act_out.clone());
    }

    splice_inlined_body(
        &callee.body,
        &reg_map,
        &out_rename,
        call_id,
        continuation,
        fresh_counter,
    )
}

fn splice_inlined_body(
    callee_body: &LpvmBody,
    reg_map_in: &BTreeMap<String, LpvmVal>,
    out_rename: &BTreeMap<String, TypedReg>,
    call_id: usize,
    continuation: &LpvmBody,
    fresh_counter: &mut usize,
) -> LpvmBody {
    let mut reg_map = reg_map_in.clone();
    let mut goals = Vec::with_capacity(callee_body.goals.len() + continuation.goals.len());

    for g in &callee_body.goals {
        let mapped = remap_inlined_goal(g, &mut reg_map, out_rename, call_id);
        goals.push(mapped);
    }

    match &callee_body.end {
        LpvmEnd::Done => {
            // Ensure every `actual_out` is bound if `formal_out` came directly from an input
            // (`reg_map` entry that wasn't defined by a local goal).
            for (formal_out_name, act_out_reg) in out_rename {
                if let Some(mapped_val) = reg_map.get(formal_out_name) {
                    let already_named =
                        matches!(mapped_val, LpvmVal::Reg(r) if r == &act_out_reg.name);
                    if !already_named {
                        goals.push(make_move_or_copy_goal(
                            mapped_val.clone(),
                            act_out_reg.clone(),
                        ));
                    }
                }
            }
            let cont_clone = clone_body_with_fresh_defs(continuation, fresh_counter);
            goals.extend(cont_clone.goals);
            LpvmBody {
                goals,
                end: cont_clone.end,
            }
        }
        LpvmEnd::SwitchCmp {
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let mut m_lhs = lhs.clone();
            let mut m_rhs = rhs.clone();
            subst_lpvm_val(&mut m_lhs, &reg_map);
            subst_lpvm_val(&mut m_rhs, &reg_map);

            let true_br = splice_inlined_body(
                on_true,
                &reg_map,
                out_rename,
                call_id,
                continuation,
                fresh_counter,
            );
            let false_br = splice_inlined_body(
                on_false,
                &reg_map,
                out_rename,
                call_id,
                continuation,
                fresh_counter,
            );
            LpvmBody::switch_cmp(goals, *op, m_lhs, m_rhs, true_br, false_br)
        }
    }
}

fn remap_inlined_goal(
    goal: &LpvmGoal,
    reg_map: &mut BTreeMap<String, LpvmVal>,
    out_rename: &BTreeMap<String, TypedReg>,
    call_id: usize,
) -> LpvmGoal {
    let mut g = goal.clone();
    subst_goal_inputs(&mut g, reg_map);

    let remap_def = |def: &mut TypedReg, reg_map: &mut BTreeMap<String, LpvmVal>| {
        let orig = def.name.clone();
        let new_name = if let Some(act_out) = out_rename.get(&orig) {
            act_out.name.clone()
        } else {
            format!("_inl{call_id}_{orig}")
        };
        def.name = new_name.clone();
        reg_map.insert(orig, LpvmVal::Reg(new_name));
    };

    match &mut g {
        LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
            for d in outputs {
                remap_def(d, reg_map);
            }
        }
        LpvmGoal::AssertCmp { .. } => {}
        LpvmGoal::InspectTag {
            tag_out, sum_out, ..
        } => {
            remap_def(tag_out, reg_map);
            remap_def(sum_out, reg_map);
        }
        LpvmGoal::UnpackInl { out: Some(d), .. }
        | LpvmGoal::UnpackInr { out: Some(d), .. }
        | LpvmGoal::PackInl { sum_out: d, .. }
        | LpvmGoal::PackInr { sum_out: d, .. }
        | LpvmGoal::PackPair { pair_out: d, .. } => {
            remap_def(d, reg_map);
        }
        LpvmGoal::UnpackInl { out: None, .. } | LpvmGoal::UnpackInr { out: None, .. } => {}
        LpvmGoal::UnpackPair {
            left_out,
            right_out,
            ..
        } => {
            remap_def(left_out, reg_map);
            remap_def(right_out, reg_map);
        }
    }

    g
}

fn clone_body_with_fresh_defs(body: &LpvmBody, fresh_counter: &mut usize) -> LpvmBody {
    let clone_id = *fresh_counter;
    *fresh_counter += 1;
    let mut rename_map = BTreeMap::new();
    clone_body_rec(body, &mut rename_map, clone_id)
}

fn clone_body_rec(
    body: &LpvmBody,
    rename_map: &mut BTreeMap<String, LpvmVal>,
    clone_id: usize,
) -> LpvmBody {
    // Only rename locally defined registers that are NOT head outputs (Wait: continuation's
    // final goals bind `final_outputs`, so Wait: inside a single root-to-leaf path, distinct
    // branches of `SwitchCmp` CAN define the same register name in `LPVM_L`! In `LPVM_L`,
    // single-assignment is per root-to-leaf path, NOT global across sibling branches!).
    let _ = (rename_map, clone_id);
    body.clone()
}

#[derive(Clone, Debug)]
enum KnownSum {
    Inl(Option<LpvmVal>),
    Inr(Option<LpvmVal>),
}

/// Reduces known `PackInl`/`PackInr` -> `InspectTag` -> `SwitchCmp` ->
/// `UnpackInl`/`UnpackInr` chains along each path of `proc_ir`, deleting dead
/// `PackInl`/`PackInr` definitions whose sum register is no longer referenced.
///
/// To guarantee path-uniform linear single-consumption (`T05`), a packed sum
/// register `s` is eligible for constructor reduction iff `s` (and any
/// capability-threaded `InspectTag` alias of `s`) is never returned as a head
/// output and never passed as an opaque `1 ⊕ A` value to a `Call`, `PrimOp`,
/// or `PackPair`.
fn reduce_known_sums_in_proc(proc_ir: &mut LpvmProc) {
    let head_out_names: BTreeSet<String> =
        proc_ir.outputs.iter().map(|r| r.name.clone()).collect();
    let reducible = collect_reducible_sum_regs(&proc_ir.body, &head_out_names);
    if reducible.is_empty() {
        return;
    }
    let known_sums = BTreeMap::new();
    let known_ints = BTreeMap::new();
    let aliases = BTreeMap::new();

    proc_ir.body = reduce_sums_in_body(
        &proc_ir.body,
        &reducible,
        &known_sums,
        &known_ints,
        &aliases,
        &head_out_names,
    );
}

fn collect_reducible_sum_regs(
    body: &LpvmBody,
    head_out_names: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut candidates = BTreeSet::new();
    let mut inspect_edges: Vec<(String, String)> = Vec::new();
    let mut escaped = head_out_names.clone();

    collect_sum_usage_in_body(body, &mut candidates, &mut inspect_edges, &mut escaped);

    // Propagate escape backward across `InspectTag(sum_in ; tag, sum_out)` edges.
    loop {
        let mut changed = false;
        for (sum_in, sum_out) in &inspect_edges {
            if escaped.contains(sum_out) && escaped.insert(sum_in.clone()) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    candidates
        .into_iter()
        .filter(|s| !escaped.contains(s))
        .collect()
}

fn collect_sum_usage_in_body(
    body: &LpvmBody,
    candidates: &mut BTreeSet<String>,
    inspect_edges: &mut Vec<(String, String)>,
    escaped: &mut BTreeSet<String>,
) {
    for goal in &body.goals {
        match goal {
            LpvmGoal::PackInl { in_val, sum_out } | LpvmGoal::PackInr { in_val, sum_out } => {
                candidates.insert(sum_out.name.clone());
                if let Some(LpvmVal::Reg(r)) = in_val {
                    escaped.insert(r.clone());
                }
            }
            LpvmGoal::InspectTag {
                sum_in, sum_out, ..
            } => {
                inspect_edges.push((sum_in.clone(), sum_out.name.clone()));
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == "move_val"
                && inputs.len() == 1
                && outputs.len() == 1
                && matches!(outputs[0].ty, PlainType::Sum(_, _)) =>
            {
                if let Some(src) = inputs[0].as_reg() {
                    candidates.insert(outputs[0].name.clone());
                    inspect_edges.push((src.to_string(), outputs[0].name.clone()));
                }
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if callee.starts_with("_id_")
                && inputs.len() == 1
                && outputs.len() == 1
                && matches!(outputs[0].ty, PlainType::Sum(_, _)) =>
            {
                if let Some(src) = inputs[0].as_reg() {
                    candidates.insert(outputs[0].name.clone());
                    inspect_edges.push((src.to_string(), outputs[0].name.clone()));
                }
            }
            LpvmGoal::UnpackInl { .. } | LpvmGoal::UnpackInr { .. } => {}
            other => {
                for r in other.input_regs() {
                    escaped.insert(r.to_string());
                }
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        lhs,
        rhs,
        on_true,
        on_false,
        ..
    } = &body.end
    {
        for v in [lhs, rhs] {
            if let Some(r) = v.as_reg() {
                escaped.insert(r.to_string());
            }
        }
        collect_sum_usage_in_body(on_true, candidates, inspect_edges, escaped);
        collect_sum_usage_in_body(on_false, candidates, inspect_edges, escaped);
    }
}

fn reduce_sums_in_body(
    body: &LpvmBody,
    reducible: &BTreeSet<String>,
    known_sums_in: &BTreeMap<String, KnownSum>,
    known_ints_in: &BTreeMap<String, i64>,
    aliases_in: &BTreeMap<String, String>,
    head_out_names: &BTreeSet<String>,
) -> LpvmBody {
    let mut known_sums = known_sums_in.clone();
    let mut known_ints = known_ints_in.clone();
    let mut aliases = aliases_in.clone();
    let mut goals = Vec::with_capacity(body.goals.len());

    let resolve_alias = |name: &str, map: &BTreeMap<String, String>| -> String {
        let mut cur = name.to_string();
        while let Some(nxt) = map.get(&cur) {
            if nxt == &cur {
                break;
            }
            cur = nxt.clone();
        }
        cur
    };

    let resolve_val = |val: &LpvmVal, map: &BTreeMap<String, String>| -> LpvmVal {
        match val {
            LpvmVal::Reg(r) => LpvmVal::Reg(resolve_alias(r, map)),
            other => other.clone(),
        }
    };

    for goal in &body.goals {
        match goal {
            LpvmGoal::PackInl { in_val, sum_out } => {
                let mapped_in = in_val.as_ref().map(|v| resolve_val(v, &aliases));
                if reducible.contains(&sum_out.name) {
                    known_sums.insert(sum_out.name.clone(), KnownSum::Inl(mapped_in.clone()));
                }
                goals.push(LpvmGoal::PackInl {
                    in_val: mapped_in,
                    sum_out: sum_out.clone(),
                });
            }
            LpvmGoal::PackInr { in_val, sum_out } => {
                let mapped_in = in_val.as_ref().map(|v| resolve_val(v, &aliases));
                if reducible.contains(&sum_out.name) {
                    known_sums.insert(sum_out.name.clone(), KnownSum::Inr(mapped_in.clone()));
                }
                goals.push(LpvmGoal::PackInr {
                    in_val: mapped_in,
                    sum_out: sum_out.clone(),
                });
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                let resolved_in = resolve_alias(sum_in, &aliases);
                if let Some(ks) = known_sums.get(&resolved_in).cloned() {
                    let tag_val = match &ks {
                        KnownSum::Inl(_) => 0,
                        KnownSum::Inr(_) => 1,
                    };
                    known_ints.insert(tag_out.name.clone(), tag_val);
                    aliases.insert(sum_out.name.clone(), resolved_in);
                    known_sums.insert(sum_out.name.clone(), ks);
                    goals.push(LpvmGoal::PrimOp {
                        op: "const_int".to_string(),
                        inputs: vec![LpvmVal::IntLit(tag_val)],
                        outputs: vec![tag_out.clone()],
                    });
                } else {
                    goals.push(LpvmGoal::InspectTag {
                        sum_in: resolved_in,
                        tag_out: tag_out.clone(),
                        sum_out: sum_out.clone(),
                    });
                }
            }
            LpvmGoal::UnpackInl { sum_in, out } => {
                let resolved_in = resolve_alias(sum_in, &aliases);
                if let Some(KnownSum::Inl(payload)) = known_sums.get(&resolved_in).cloned() {
                    if let (Some(val), Some(out_reg)) = (payload, out) {
                        goals.push(make_move_or_copy_goal(val, out_reg.clone()));
                    }
                } else {
                    goals.push(LpvmGoal::UnpackInl {
                        sum_in: resolved_in,
                        out: out.clone(),
                    });
                }
            }
            LpvmGoal::UnpackInr { sum_in, out } => {
                let resolved_in = resolve_alias(sum_in, &aliases);
                if let Some(KnownSum::Inr(payload)) = known_sums.get(&resolved_in).cloned() {
                    if let (Some(val), Some(out_reg)) = (payload, out) {
                        match val {
                            LpvmVal::IntLit(n) => goals.push(LpvmGoal::PrimOp {
                                op: "const_int".to_string(),
                                inputs: vec![LpvmVal::IntLit(n)],
                                outputs: vec![out_reg.clone()],
                            }),
                            LpvmVal::BoolLit(b) => goals.push(LpvmGoal::PrimOp {
                                op: "const_bool".to_string(),
                                inputs: vec![LpvmVal::BoolLit(b)],
                                outputs: vec![out_reg.clone()],
                            }),
                            reg_val => {
                                goals.push(make_move_or_copy_goal(reg_val, out_reg.clone()));
                            }
                        }
                    }
                } else {
                    goals.push(LpvmGoal::UnpackInr {
                        sum_in: resolved_in,
                        out: out.clone(),
                    });
                }
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == "move_val"
                && inputs.len() == 1
                && outputs.len() == 1
                && matches!(outputs[0].ty, PlainType::Sum(_, _)) =>
            {
                if let Some(src) = inputs[0].as_reg() {
                    let resolved_src = resolve_alias(src, &aliases);
                    if reducible.contains(&outputs[0].name) {
                        if let Some(ks) = known_sums.get(&resolved_src).cloned() {
                            known_sums.insert(outputs[0].name.clone(), ks.clone());
                            match ks {
                                KnownSum::Inl(in_val) => goals.push(LpvmGoal::PackInl {
                                    in_val,
                                    sum_out: outputs[0].clone(),
                                }),
                                KnownSum::Inr(in_val) => goals.push(LpvmGoal::PackInr {
                                    in_val,
                                    sum_out: outputs[0].clone(),
                                }),
                            }
                            continue;
                        }
                    }
                    goals.push(LpvmGoal::PrimOp {
                        op: op.clone(),
                        inputs: vec![LpvmVal::Reg(resolved_src)],
                        outputs: outputs.clone(),
                    });
                } else {
                    goals.push(goal.clone());
                }
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if callee.starts_with("_id_")
                && inputs.len() == 1
                && outputs.len() == 1
                && matches!(outputs[0].ty, PlainType::Sum(_, _)) =>
            {
                if let Some(src) = inputs[0].as_reg() {
                    let resolved_src = resolve_alias(src, &aliases);
                    if reducible.contains(&outputs[0].name) {
                        if let Some(ks) = known_sums.get(&resolved_src).cloned() {
                            known_sums.insert(outputs[0].name.clone(), ks.clone());
                            match ks {
                                KnownSum::Inl(in_val) => goals.push(LpvmGoal::PackInl {
                                    in_val,
                                    sum_out: outputs[0].clone(),
                                }),
                                KnownSum::Inr(in_val) => goals.push(LpvmGoal::PackInr {
                                    in_val,
                                    sum_out: outputs[0].clone(),
                                }),
                            }
                            continue;
                        }
                    }
                    goals.push(LpvmGoal::Call {
                        callee: callee.clone(),
                        inputs: vec![LpvmVal::Reg(resolved_src)],
                        outputs: outputs.clone(),
                    });
                } else {
                    goals.push(goal.clone());
                }
            }
            other => {
                let mut g = other.clone();
                let val_aliases: BTreeMap<String, LpvmVal> = aliases
                    .iter()
                    .map(|(k, v)| (k.clone(), LpvmVal::Reg(resolve_alias(v, &aliases))))
                    .collect();
                subst_goal_inputs(&mut g, &val_aliases);
                if let LpvmGoal::PrimOp {
                    op,
                    inputs,
                    outputs,
                } = &g
                {
                    if (op == "const_int" || op == "copy_int")
                        && inputs.len() == 1
                        && outputs.len() == 1
                    {
                        if let Some(c) = eval_known_int(&inputs[0], &known_ints) {
                            known_ints.insert(outputs[0].name.clone(), c);
                        }
                    }
                }
                goals.push(g);
            }
        }
    }

    let reduced_tail = match &body.end {
        LpvmEnd::Done => LpvmBody {
            goals,
            end: LpvmEnd::Done,
        },
        LpvmEnd::SwitchCmp {
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let m_lhs = resolve_val(lhs, &aliases);
            let m_rhs = resolve_val(rhs, &aliases);
            if let (Some(lc), Some(rc)) = (
                eval_known_int(&m_lhs, &known_ints),
                eval_known_int(&m_rhs, &known_ints),
            ) {
                let chosen = if op.eval_i64(lc, rc) {
                    on_true
                } else {
                    on_false
                };
                let mut sub = reduce_sums_in_body(
                    chosen,
                    reducible,
                    &known_sums,
                    &known_ints,
                    &aliases,
                    head_out_names,
                );
                goals.append(&mut sub.goals);
                LpvmBody {
                    goals,
                    end: sub.end,
                }
            } else {
                let t_br = reduce_sums_in_body(
                    on_true,
                    reducible,
                    &known_sums,
                    &known_ints,
                    &aliases,
                    head_out_names,
                );
                let f_br = reduce_sums_in_body(
                    on_false,
                    reducible,
                    &known_sums,
                    &known_ints,
                    &aliases,
                    head_out_names,
                );
                LpvmBody::switch_cmp(goals, *op, m_lhs, m_rhs, t_br, f_br)
            }
        }
    };

    prune_dead_packs_and_consts(reduced_tail, head_out_names)
}

fn eval_known_int(val: &LpvmVal, known_ints: &BTreeMap<String, i64>) -> Option<i64> {
    match val {
        LpvmVal::IntLit(n) => Some(*n),
        LpvmVal::BoolLit(b) => Some(i64::from(*b)),
        LpvmVal::Bytes(_) => None,
        LpvmVal::Reg(r) => known_ints.get(r).copied(),
    }
}

fn prune_dead_packs_and_consts(
    mut body: LpvmBody,
    head_out_names: &BTreeSet<String>,
) -> LpvmBody {
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        **on_true = prune_dead_packs_and_consts((**on_true).clone(), head_out_names);
        **on_false = prune_dead_packs_and_consts((**on_false).clone(), head_out_names);
    }

    let mut live_after = BTreeSet::new();
    match &body.end {
        LpvmEnd::Done => {
            live_after.extend(head_out_names.iter().cloned());
        }
        LpvmEnd::SwitchCmp {
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            if let Some(r) = lhs.as_reg() {
                live_after.insert(r.to_string());
            }
            if let Some(r) = rhs.as_reg() {
                live_after.insert(r.to_string());
            }
            let mut sub_uses = BTreeMap::new();
            count_uses_in_body(on_true, &mut sub_uses);
            count_uses_in_body(on_false, &mut sub_uses);
            live_after.extend(sub_uses.into_keys());
            live_after.extend(head_out_names.iter().cloned());
        }
    }

    let mut kept_rev = Vec::with_capacity(body.goals.len());
    for goal in body.goals.into_iter().rev() {
        let drop_goal = match &goal {
            LpvmGoal::PackInl { sum_out, .. } | LpvmGoal::PackInr { sum_out, .. } => {
                !live_after.contains(&sum_out.name)
            }
            LpvmGoal::PrimOp { op, outputs, .. }
                if op == "const_int" && outputs.len() == 1 =>
            {
                !live_after.contains(&outputs[0].name)
            }
            _ => false,
        };
        if !drop_goal {
            for def in goal.defined_regs() {
                live_after.remove(&def.name);
            }
            for inp in goal.input_regs() {
                live_after.insert(inp.to_string());
            }
            kept_rev.push(goal);
        }
    }
    kept_rev.reverse();
    body.goals = kept_rev;
    body
}

/// Replaces any `move_val` goals with typed `_id_<T>` helper calls and lowers
/// value-position scalar boolean/comparison primitives (`lt_int`, `eq_int`,
/// `and_bool`, `or_bool`, ...) into pure `SwitchCmp` + `const_bool` helpers.
pub fn canonicalize_scalar_binops_and_moves(module: &mut LpvmModule) {
    let existing_names: BTreeSet<String> = module.procs.iter().map(|p| p.name.clone()).collect();
    let mut id_helpers: BTreeMap<String, (String, PlainType)> = BTreeMap::new();
    let mut cmp_helpers: BTreeMap<String, LpvmProc> = BTreeMap::new();

    for proc_ir in &mut module.procs {
        rewrite_moves_and_cmps_in_body(
            &mut proc_ir.body,
            &existing_names,
            &mut id_helpers,
            &mut cmp_helpers,
        );
    }

    for (_, (h_name, ty)) in id_helpers {
        if !module.procs.iter().any(|p| p.name == h_name) {
            let reg = TypedReg::new("v_0", ty);
            module.procs.push(LpvmProc::new(
                h_name,
                vec![reg.clone()],
                vec![reg],
                LpvmBody::done(vec![]),
            ));
        }
    }
    for (_, h_proc) in cmp_helpers {
        if !module.procs.iter().any(|p| p.name == h_proc.name) {
            module.procs.push(h_proc);
        }
    }
}

fn rewrite_moves_and_cmps_in_body(
    body: &mut LpvmBody,
    existing_names: &BTreeSet<String>,
    id_helpers: &mut BTreeMap<String, (String, PlainType)>,
    cmp_helpers: &mut BTreeMap<String, LpvmProc>,
) {
    for goal in &mut body.goals {
        if let LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } = goal
        {
            if op == "move_val" && inputs.len() == 1 && outputs.len() == 1 {
                let ty = outputs[0].ty.clone();
                if ty == PlainType::int() {
                    *op = "copy_int".to_string();
                } else if ty == PlainType::bool_ty() {
                    *op = "copy_bool".to_string();
                } else {
                    let key = ty.to_string();
                    let helper_name = id_helpers
                        .entry(key.clone())
                        .or_insert_with(|| (format!("_id_{}", sanitize_ident(&key)), ty))
                        .0
                        .clone();
                    *goal = LpvmGoal::Call {
                        callee: helper_name,
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                    };
                }
            } else if inputs.len() == 2 && outputs.len() == 1 {
                if let Some(h_proc) = synthesize_scalar_bool_op(op, existing_names) {
                    let callee = h_proc.name.clone();
                    cmp_helpers.entry(callee.clone()).or_insert(h_proc);
                    *goal = LpvmGoal::Call {
                        callee,
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                    };
                }
            }
        }
    }

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        rewrite_moves_and_cmps_in_body(on_true, existing_names, id_helpers, cmp_helpers);
        rewrite_moves_and_cmps_in_body(on_false, existing_names, id_helpers, cmp_helpers);
    }
}

fn synthesize_scalar_bool_op(
    op: &str,
    existing_names: &BTreeSet<String>,
) -> Option<LpvmProc> {
    let bool_true_leaf = |out_name: &str| {
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "const_bool".to_string(),
            inputs: vec![LpvmVal::BoolLit(true)],
            outputs: vec![TypedReg::new(out_name, PlainType::bool_ty())],
        }])
    };
    let bool_false_leaf = |out_name: &str| {
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "const_bool".to_string(),
            inputs: vec![LpvmVal::BoolLit(false)],
            outputs: vec![TypedReg::new(out_name, PlainType::bool_ty())],
        }])
    };

    let base_name = format!("_prim_{op}");
    let proc_name = if existing_names.contains(&base_name) {
        format!("__laminar_{op}")
    } else {
        base_name
    };

    match op {
        "eq_int" | "ne_int" | "lt_int" | "le_int" | "gt_int" | "ge_int" => {
            let cmp = match op {
                "eq_int" => CmpOp::Eq,
                "ne_int" => CmpOp::Ne,
                "lt_int" => CmpOp::Lt,
                "le_int" => CmpOp::Le,
                "gt_int" => CmpOp::Gt,
                "ge_int" => CmpOp::Ge,
                _ => unreachable!(),
            };
            Some(LpvmProc::new(
                proc_name,
                vec![
                    TypedReg::new("a_0", PlainType::int()),
                    TypedReg::new("b_0", PlainType::int()),
                ],
                vec![TypedReg::new("out_0", PlainType::bool_ty())],
                LpvmBody::switch_cmp(
                    vec![],
                    cmp,
                    LpvmVal::reg("a_0"),
                    LpvmVal::reg("b_0"),
                    bool_true_leaf("out_0"),
                    bool_false_leaf("out_0"),
                ),
            ))
        }
        "eq_bool" | "ne_bool" => {
            let cmp = if op == "eq_bool" {
                CmpOp::Eq
            } else {
                CmpOp::Ne
            };
            Some(LpvmProc::new(
                proc_name,
                vec![
                    TypedReg::new("a_0", PlainType::bool_ty()),
                    TypedReg::new("b_0", PlainType::bool_ty()),
                ],
                vec![TypedReg::new("out_0", PlainType::bool_ty())],
                LpvmBody::switch_cmp(
                    vec![],
                    cmp,
                    LpvmVal::reg("a_0"),
                    LpvmVal::reg("b_0"),
                    bool_true_leaf("out_0"),
                    bool_false_leaf("out_0"),
                ),
            ))
        }
        "and_bool" => Some(LpvmProc::new(
            proc_name,
            vec![
                TypedReg::new("a_0", PlainType::bool_ty()),
                TypedReg::new("b_0", PlainType::bool_ty()),
            ],
            vec![TypedReg::new("out_0", PlainType::bool_ty())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("a_0"),
                LpvmVal::BoolLit(true),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_bool".to_string(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::bool_ty())],
                }]),
                bool_false_leaf("out_0"),
            ),
        )),
        "or_bool" => Some(LpvmProc::new(
            proc_name,
            vec![
                TypedReg::new("a_0", PlainType::bool_ty()),
                TypedReg::new("b_0", PlainType::bool_ty()),
            ],
            vec![TypedReg::new("out_0", PlainType::bool_ty())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("a_0"),
                LpvmVal::BoolLit(true),
                bool_true_leaf("out_0"),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_bool".to_string(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::bool_ty())],
                }]),
            ),
        )),
        _ => None,
    }
}

/// Builds the extended [`PrimRegistry`] used by `laminar-verify` (`Oct_≠` + DCE),
/// augmenting `PrimRegistry::with_builtins()` with zipper destructors, linear
/// buffer finalizers (`freeze_buf`, `checksum_and_free`), list constructors,
/// and user-declared external procedures (`specs/007-host-ffi.md` §1.2
/// `Extern-Effect-Default`: non-builtin externs default to `EffectRoot`).
pub fn build_pipeline_prim_registry(
    externs: &[(String, Vec<PlainType>, Vec<PlainType>)],
    extern_decls: &[ExternProcDecl],
    contracts_map: &BTreeMap<String, ProcContracts>,
) -> PrimRegistry {
    build_pipeline_prim_registry_with_purities(
        externs,
        extern_decls,
        contracts_map,
        &BTreeMap::new(),
    )
}

/// Builds the extended [`PrimRegistry`] with explicit opt-in [`HostPurity`]
/// overrides for non-builtin `extern proc` declarations (`specs/007-host-ffi.md` §1.2).
pub fn build_pipeline_prim_registry_with_purities(
    externs: &[(String, Vec<PlainType>, Vec<PlainType>)],
    extern_decls: &[ExternProcDecl],
    contracts_map: &BTreeMap<String, ProcContracts>,
    host_purities: &BTreeMap<String, HostPurity>,
) -> PrimRegistry {
    let mut reg = PrimRegistry::with_builtins();

    let var = |s: &str| LinTerm::Base(PosTerm::Var(s.into()));
    let cst = |c: i64| LinTerm::Base(PosTerm::Const(c));
    let meas = |m: &str, r: &str| {
        LinTerm::Base(PosTerm::Measure {
            measure: m.into(),
            reg: r.into(),
        })
    };
    let meas_off = |m: &str, r: &str, off: i64| LinTerm::MeasureOffset {
        measure: m.into(),
        reg: r.into(),
        offset: off,
    };
    let atom = |op: CmpOp, lhs: LinTerm, rhs: LinTerm| RelAtom { op, lhs, rhs };

    // Linear finalizer producing unrestricted `Int` must be `EffectRoot` so DCE
    // never drops it when its unrestricted output is unused (`freeze_buf` is
    // already registered with `EffectRoot` + length `ensures` in `with_builtins()`).
    reg.register(PrimSpec {
        name: "checksum_and_free".into(),
        inputs: vec!["b_0".into()],
        outputs: vec!["sum_0".into()],
        requires: vec![],
        ensures: vec![],
        effect_class: PrimEffectClass::EffectRoot,
    });

    // List constructors & zipper observer/destructors (`T05`).
    reg.register(PrimSpec {
        name: "pack_nil".into(),
        inputs: vec![],
        outputs: vec!["xs_0".into()],
        requires: vec![],
        ensures: vec![atom(CmpOp::Eq, meas("len", "xs_0"), cst(0))],
        effect_class: PrimEffectClass::Pure,
    });
    reg.register(PrimSpec {
        name: "pack_cons".into(),
        inputs: vec!["h_0".into(), "t_0".into()],
        outputs: vec!["xs_0".into()],
        requires: vec![],
        ensures: vec![
            atom(CmpOp::Eq, meas("len", "xs_0"), meas_off("len", "t_0", 1)),
            atom(CmpOp::Le, cst(0), meas("len", "t_0")),
        ],
        effect_class: PrimEffectClass::Pure,
    });
    reg.register(PrimSpec {
        name: "inspect_ztag".into(),
        inputs: vec!["z_0".into()],
        outputs: vec!["tag_0".into(), "z_1".into()],
        requires: vec![],
        ensures: vec![
            atom(CmpOp::Le, cst(0), var("tag_0")),
            atom(CmpOp::Le, var("tag_0"), cst(1)),
            atom(CmpOp::Eq, meas("depth", "z_1"), meas("depth", "z_0")),
            atom(CmpOp::Le, cst(0), meas("depth", "z_0")),
        ],
        effect_class: PrimEffectClass::PureObserver {
            carrier_in: 0,
            carrier_out: 1,
        },
    });
    reg.register(PrimSpec {
        name: "unpack_zhere".into(),
        inputs: vec!["z_0".into()],
        outputs: vec!["t_0".into()],
        requires: vec![],
        ensures: vec![atom(CmpOp::Le, cst(0), meas("len", "t_0"))],
        effect_class: PrimEffectClass::Pure,
    });
    reg.register(PrimSpec {
        name: "unpack_znext".into(),
        inputs: vec!["z_0".into()],
        outputs: vec!["h_0".into(), "z_1".into()],
        requires: vec![],
        ensures: vec![
            atom(
                CmpOp::Eq,
                meas("depth", "z_0"),
                meas_off("depth", "z_1", 1),
            ),
            atom(CmpOp::Le, cst(0), meas("depth", "z_1")),
        ],
        effect_class: PrimEffectClass::Pure,
    });

    let ext_by_name: BTreeMap<&str, &ExternProcDecl> = extern_decls
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();

    // Register user-declared externs without overwriting built-in specs (`Extern-Effect-Default`, `BUG-005`).
    for (name, ins, outs) in externs {
        if is_builtin_prim(name) || reg.get(name).is_some() {
            continue;
        }
        let effect_class = match host_purities.get(name.as_str()).copied().unwrap_or_default() {
            HostPurity::EffectRoot => PrimEffectClass::EffectRoot,
            HostPurity::Pure => PrimEffectClass::Pure,
            HostPurity::PureObserver {
                carrier_in,
                carrier_out,
            } => {
                let valid_carrier = ins
                    .get(carrier_in)
                    .zip(outs.get(carrier_out))
                    .is_some_and(|(in_ty, out_ty)| in_ty == out_ty && in_ty.is_linear());
                let non_carrier_unrestricted = outs
                    .iter()
                    .enumerate()
                    .all(|(idx, ty)| idx == carrier_out || !ty.is_linear());
                if valid_carrier && non_carrier_unrestricted {
                    PrimEffectClass::PureObserver {
                        carrier_in,
                        carrier_out,
                    }
                } else {
                    PrimEffectClass::EffectRoot
                }
            }
        };
        let in_names: Vec<String> = (0..ins.len()).map(|i| format!("in_{i}")).collect();
        let out_names: Vec<String> = (0..outs.len()).map(|j| format!("out_{j}")).collect();

        let (requires, ensures) = match (
            contracts_map.get(name.as_str()),
            ext_by_name.get(name.as_str()),
        ) {
            (Some(raw_c), Some(&ext_decl)) => {
                let resolved = resolve_contracts_for_extern(raw_c, ext_decl, ins, outs);
                (resolved.requires, resolved.ensures)
            }
            _ => (vec![], vec![]),
        };

        reg.register(PrimSpec {
            name: name.clone(),
            inputs: in_names,
            outputs: out_names,
            requires,
            ensures,
            effect_class,
        });
    }

    reg
}

/// Resolves canonical `in_i` / `out_j` relational contracts for a single external
/// procedure declaration (`specs/008-host-contract-monitors.md` §2.1).
pub fn resolve_contracts_for_extern(
    contracts: &ProcContracts,
    ext: &ExternProcDecl,
    ins: &[PlainType],
    outs: &[PlainType],
) -> ProcContracts {
    let inputs: Vec<TypedReg> = ins
        .iter()
        .enumerate()
        .map(|(i, ty)| TypedReg::new(format!("in_{i}"), ty.clone()))
        .collect();
    let outputs: Vec<TypedReg> = outs
        .iter()
        .enumerate()
        .map(|(j, ty)| TypedReg::new(format!("out_{j}"), ty.clone()))
        .collect();
    let synth_proc = LpvmProc::new(ext.name.clone(), inputs, outputs, LpvmBody::done(vec![]));
    let synth_flow = FlowProcDecl {
        name: ext.name.clone(),
        params: ext.params.clone(),
        ret: ext.ret.clone(),
        body: laminar_flow::FlowBody::Plain(laminar_flow::Expr::unit(ext.span.clone())),
        span: ext.span.clone(),
    };
    resolve_contracts_for_proc(contracts, &synth_proc, Some(&synth_flow))
}

/// Resolves canonical parameter/output aliases inside `contracts` onto the
/// concrete head `inputs` and `outputs` register names of `proc_ir`.
///
/// Precedence (`BUG-006`, `specs/008-host-contract-monitors.md` §2.1):
/// 1. Reserved keyword `"result"` (and `"focus"` on lens getters) plus declared
///    `flow_decl` parameter names (`param.name`, `post(param)` -> `{param}_out`)
///    bind **first**, so parameters named `out` or `ret` are never shadowed by
///    internal return register fallbacks.
/// 2. Exact `proc_ir` head input/output register names (`exact_io`).
/// 3. Convenience SSA/stem fallbacks (`<stem>`, `<stem>_1`, `"out"`, `"ret"`).
pub fn resolve_contracts_for_proc(
    contracts: &ProcContracts,
    proc_ir: &LpvmProc,
    flow_decl: Option<&FlowProcDecl>,
) -> ProcContracts {
    let mut exact_io: BTreeSet<&str> = BTreeSet::new();
    for r in proc_ir.inputs.iter().chain(proc_ir.outputs.iter()) {
        exact_io.insert(r.name.as_str());
    }

    let mut primary_map: BTreeMap<String, String> = BTreeMap::new();
    let mut alias_map: BTreeMap<String, String> = BTreeMap::new();

    if let Some(decl) = flow_decl {
        let mut in_cursor = 0usize;
        let mut out_cursor = match &decl.ret {
            RetType::Plain(ret_ty) if !ret_ty.is_unit_erased() => {
                if let Some(ret_reg) = proc_ir.outputs.first() {
                    primary_map.insert("result".to_string(), ret_reg.name.clone());
                }
                1usize
            }
            RetType::Flow(ft) => {
                let focus_slots = usize::from(!ft.before.is_unit_erased());
                if focus_slots == 1 {
                    if let Some(f_reg) = proc_ir.outputs.first() {
                        primary_map.insert("focus".to_string(), f_reg.name.clone());
                    }
                }
                proc_ir.outputs.len()
            }
            RetType::Plain(_) => 0usize,
        };

        for param in &decl.params {
            let ft = param.ty.as_flow();
            if !ft.before.is_unit_erased() {
                if let Some(in_reg) = proc_ir.inputs.get(in_cursor) {
                    primary_map
                        .entry(param.name.clone())
                        .or_insert_with(|| in_reg.name.clone());
                    alias_map
                        .entry(format!("{}_0", param.name))
                        .or_insert_with(|| in_reg.name.clone());
                }
                in_cursor += 1;
            }
            if !ft.after.is_unit_erased() && matches!(decl.ret, RetType::Plain(_)) {
                if let Some(out_reg) = proc_ir.outputs.get(out_cursor) {
                    primary_map
                        .entry(format!("{}_out", param.name))
                        .or_insert_with(|| out_reg.name.clone());
                    for cand in [format!("{}_out_0", param.name), format!("{}_1", param.name)] {
                        alias_map
                            .entry(cand)
                            .or_insert_with(|| out_reg.name.clone());
                    }
                }
                out_cursor += 1;
            }
        }

        // Bind non-keyword return fallbacks AFTER declared parameter names (`BUG-006`).
        match &decl.ret {
            RetType::Plain(ret_ty) if !ret_ty.is_unit_erased() => {
                if let Some(ret_reg) = proc_ir.outputs.first() {
                    for k in ["out", "out_0", "ret"] {
                        if !primary_map.contains_key(k) {
                            alias_map
                                .entry(k.to_string())
                                .or_insert_with(|| ret_reg.name.clone());
                        }
                    }
                }
            }
            RetType::Flow(ft) => {
                let focus_slots = usize::from(!ft.before.is_unit_erased());
                if let Some(z_reg) = proc_ir.outputs.get(focus_slots) {
                    for k in ["z_out", "z_out_0"] {
                        if !primary_map.contains_key(k) {
                            alias_map
                                .entry(k.to_string())
                                .or_insert_with(|| z_reg.name.clone());
                        }
                    }
                }
            }
            RetType::Plain(_) => {}
        }
    }

    // Map `<stem>_0`, `<stem>_1`, `<stem>_out`, `<stem>` from `proc_ir` inputs/outputs
    // without overwriting any primary `flow_decl` parameter or `"result"` binding.
    for inp in &proc_ir.inputs {
        if let Some(stem) = inp.name.strip_suffix("_0") {
            if !primary_map.contains_key(stem) {
                alias_map
                    .entry(stem.to_string())
                    .or_insert_with(|| inp.name.clone());
            }
            if let Some(matching_out) = proc_ir.outputs.iter().find(|o| {
                o.name == format!("{stem}_out")
                    || o.name == format!("{stem}_out_0")
                    || o.name.starts_with(&format!("{stem}_"))
            }) {
                for cand in [
                    format!("{stem}_1"),
                    format!("{stem}_out"),
                    format!("{stem}_out_0"),
                ] {
                    if !primary_map.contains_key(&cand) {
                        alias_map
                            .entry(cand)
                            .or_insert_with(|| matching_out.name.clone());
                    }
                }
            }
        }
    }

    for out in &proc_ir.outputs {
        if let Some(stem) = out.name.strip_suffix("_out") {
            for cand in [format!("{stem}_1"), format!("{stem}_out_0")] {
                if !primary_map.contains_key(&cand) {
                    alias_map.entry(cand).or_insert_with(|| out.name.clone());
                }
            }
        } else if let Some(stem) = out.name.strip_suffix("_0") {
            if !primary_map.contains_key(stem) {
                alias_map
                    .entry(stem.to_string())
                    .or_insert_with(|| out.name.clone());
            }
        }
    }

    let map_name = |name: &str| -> String {
        if let Some(mapped) = primary_map.get(name) {
            mapped.clone()
        } else if exact_io.contains(name) {
            name.to_string()
        } else {
            alias_map
                .get(name)
                .cloned()
                .unwrap_or_else(|| name.to_string())
        }
    };

    let map_pos = |pt: &PosTerm| -> PosTerm {
        match pt {
            PosTerm::Const(c) => PosTerm::Const(*c),
            PosTerm::Var(v) => PosTerm::Var(map_name(v)),
            PosTerm::Measure { measure, reg } => PosTerm::Measure {
                measure: measure.clone(),
                reg: map_name(reg),
            },
        }
    };

    let map_lin = |lt: &LinTerm| -> LinTerm {
        match lt {
            LinTerm::Base(p) => LinTerm::Base(map_pos(p)),
            LinTerm::VarOffset { reg, offset } => LinTerm::VarOffset {
                reg: map_name(reg),
                offset: *offset,
            },
            LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            } => LinTerm::MeasureOffset {
                measure: measure.clone(),
                reg: map_name(reg),
                offset: *offset,
            },
        }
    };

    let map_atom = |a: &RelAtom| -> RelAtom {
        RelAtom {
            op: a.op,
            lhs: map_lin(&a.lhs),
            rhs: map_lin(&a.rhs),
        }
    };

    ProcContracts {
        requires: contracts.requires.iter().map(map_atom).collect(),
        ensures: contracts.ensures.iter().map(map_atom).collect(),
        decreases: contracts.decreases.as_ref().map(|d| match d {
            VarExpr::Term(lt) => VarExpr::Term(map_lin(lt)),
            VarExpr::Diff(a, b) => VarExpr::Diff(map_pos(a), map_pos(b)),
        }),
    }
}

fn resolve_reg_name(name: &str, subst: &BTreeMap<String, LpvmVal>) -> String {
    let mut cur = name.to_string();
    while let Some(LpvmVal::Reg(nxt)) = subst.get(&cur) {
        if nxt == &cur {
            break;
        }
        cur = nxt.clone();
    }
    cur
}

fn subst_lpvm_val(val: &mut LpvmVal, subst: &BTreeMap<String, LpvmVal>) {
    if let LpvmVal::Reg(r) = val {
        let mut cur = LpvmVal::Reg(r.clone());
        while let LpvmVal::Reg(ref name) = cur {
            if let Some(next) = subst.get(name) {
                if next == &cur {
                    break;
                }
                cur = next.clone();
            } else {
                break;
            }
        }
        *val = cur;
    }
}

fn subst_goal_inputs(goal: &mut LpvmGoal, subst: &BTreeMap<String, LpvmVal>) {
    match goal {
        LpvmGoal::PrimOp { inputs, .. } | LpvmGoal::Call { inputs, .. } => {
            for v in inputs {
                subst_lpvm_val(v, subst);
            }
        }
        LpvmGoal::AssertCmp { lhs, rhs, .. } => {
            subst_lpvm_val(lhs, subst);
            subst_lpvm_val(rhs, subst);
        }
        LpvmGoal::InspectTag { sum_in, .. }
        | LpvmGoal::UnpackInl { sum_in, .. }
        | LpvmGoal::UnpackInr { sum_in, .. } => {
            *sum_in = resolve_reg_name(sum_in, subst);
        }
        LpvmGoal::PackInl {
            in_val: Some(v), ..
        }
        | LpvmGoal::PackInr {
            in_val: Some(v), ..
        } => {
            subst_lpvm_val(v, subst);
        }
        LpvmGoal::PackInl { in_val: None, .. } | LpvmGoal::PackInr { in_val: None, .. } => {}
        LpvmGoal::PackPair { left, right, .. } => {
            subst_lpvm_val(left, subst);
            subst_lpvm_val(right, subst);
        }
        LpvmGoal::UnpackPair { pair_in, .. } => {
            *pair_in = resolve_reg_name(pair_in, subst);
        }
    }
}

fn max_numeric_suffix_in_proc(proc_ir: &LpvmProc) -> usize {
    let mut max_id = 0usize;
    for r in proc_ir.inputs.iter().chain(proc_ir.outputs.iter()) {
        max_id = max_id.max(trailing_num(&r.name));
    }
    max_numeric_suffix_in_body(&proc_ir.body, &mut max_id);
    max_id
}

fn max_numeric_suffix_in_body(body: &LpvmBody, max_id: &mut usize) {
    for g in &body.goals {
        for r in g.defined_regs() {
            *max_id = (*max_id).max(trailing_num(&r.name));
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        max_numeric_suffix_in_body(on_true, max_id);
        max_numeric_suffix_in_body(on_false, max_id);
    }
}

fn trailing_num(name: &str) -> usize {
    name.rsplit('_')
        .next()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0)
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    if trimmed.is_empty() {
        "v".to_string()
    } else if trimmed.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("t_{trimmed}")
    } else {
        trimmed.to_string()
    }
}

/// Validates static well-formedness of a canonical `in_i` / `out_j` contract on
/// a non-builtin `extern proc` (`specs/008-host-contract-monitors.md` §2.3).
pub fn validate_canonical_extern_contract(
    ext: &ExternProcDecl,
    ins: &[PlainType],
    outs: &[PlainType],
    resolved: &ProcContracts,
    code: &str,
) -> Result<(), Vec<Diagnostic>> {
    let mut diags = Vec::new();
    for req in &resolved.requires {
        check_extern_contract_term(&req.lhs, ext, ins, outs, false, code, &mut diags);
        check_extern_contract_term(&req.rhs, ext, ins, outs, false, code, &mut diags);
    }
    for ens in &resolved.ensures {
        check_extern_contract_term(&ens.lhs, ext, ins, outs, true, code, &mut diags);
        check_extern_contract_term(&ens.rhs, ext, ins, outs, true, code, &mut diags);
    }
    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn check_extern_contract_term(
    term: &LinTerm,
    ext: &ExternProcDecl,
    ins: &[PlainType],
    outs: &[PlainType],
    allow_outputs: bool,
    code: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match term {
        LinTerm::Base(PosTerm::Const(_)) => {}
        LinTerm::Base(PosTerm::Var(reg)) | LinTerm::VarOffset { reg, .. } => {
            if let Some(ty) = lookup_extern_slot_ty(reg, ext, ins, outs, allow_outputs, code, diags)
            {
                if !supports_scalar_contract_val(ty) {
                    diags.push(
                        Diagnostic::new(
                            code,
                            ext.span.clone(),
                            format!(
                                "Contract on `extern proc {}` uses `{reg}` (`{ty}`) as a bare scalar; only `Int` and `Bool` support direct scalar comparisons.",
                                ext.name
                            ),
                        )
                        .with_repair(format!(
                            "Wrap `{reg}` in a structural measure such as `len(...)` or compare an `Int`/`Bool` parameter instead"
                        )),
                    );
                }
            }
        }
        LinTerm::Base(PosTerm::Measure { measure, reg })
        | LinTerm::MeasureOffset { measure, reg, .. } => {
            if let Some(ty) = lookup_extern_slot_ty(reg, ext, ins, outs, allow_outputs, code, diags)
            {
                let ok = match measure.as_str() {
                    "len" => supports_len_measure(ty),
                    "depth" => supports_depth_measure(ty),
                    _ => false,
                };
                if !ok {
                    diags.push(
                        Diagnostic::new(
                            code,
                            ext.span.clone(),
                            format!(
                                "Contract on `extern proc {}` applies unsupported measure `{measure}({reg})` to type `{ty}`.",
                                ext.name
                            ),
                        )
                        .with_repair(
                            "Use `len(...)` on `Buf`, `!Bytes`, or `List(...)` and `depth(...)` on zipper resources.",
                        ),
                    );
                }
            }
        }
    }
}

fn lookup_extern_slot_ty<'a>(
    reg: &str,
    ext: &ExternProcDecl,
    ins: &'a [PlainType],
    outs: &'a [PlainType],
    allow_outputs: bool,
    code: &str,
    diags: &mut Vec<Diagnostic>,
) -> Option<&'a PlainType> {
    if let Some(sfx) = reg.strip_prefix("in_") {
        if !sfx.is_empty() && sfx.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(idx) = sfx.parse::<usize>() {
                if let Some(ty) = ins.get(idx) {
                    return Some(ty);
                }
            }
        }
    } else if let Some(sfx) = reg.strip_prefix("out_") {
        if !sfx.is_empty() && sfx.bytes().all(|b| b.is_ascii_digit()) {
            if !allow_outputs {
                diags.push(
                    Diagnostic::new(
                        code,
                        ext.span.clone(),
                        format!(
                            "`requires` precondition on `extern proc {}` cannot reference post-call output `{reg}` (`result` / `post(...)`).",
                            ext.name
                        ),
                    )
                    .with_repair(format!(
                        "Move output constraints on `{}` from `requires` into `ensures`",
                        ext.name
                    )),
                );
                return None;
            }
            if let Ok(idx) = sfx.parse::<usize>() {
                if let Some(ty) = outs.get(idx) {
                    return Some(ty);
                }
            }
        }
    }

    diags.push(
        Diagnostic::new(
            code,
            ext.span.clone(),
            format!(
                "Contract on `extern proc {}` references undeclared or out-of-range identifier `{reg}`.",
                ext.name
            ),
        )
        .with_repair(format!(
            "Reference declared parameter names of `{}` (plus `result` or `post(p)` in `ensures`)",
            ext.name
        )),
    );
    None
}

fn supports_scalar_contract_val(ty: &PlainType) -> bool {
    match ty {
        PlainType::Scalar(ScalarType::Int | ScalarType::Bool) => true,
        PlainType::Shared(inner) => supports_scalar_contract_val(inner),
        _ => false,
    }
}

fn supports_len_measure(ty: &PlainType) -> bool {
    match ty {
        PlainType::Resource(r) => {
            r == "Buf" || r == "Bytes" || r == "List" || r.starts_with("List(")
        }
        PlainType::Shared(inner) => supports_len_measure(inner),
        _ => false,
    }
}

fn supports_depth_measure(ty: &PlainType) -> bool {
    match ty {
        PlainType::Resource(r) => r == "ZipNth" || r.starts_with("Zip"),
        PlainType::Shared(inner) => supports_depth_measure(inner),
        _ => false,
    }
}

/// Synthesizes verification-only `_zeno_step_<root>_<k>` `LpvmProc`s and
/// [`ZenoSpec`] obligations for every recursive zero-delay logical-action SCC in
/// `verified.zeno` (`specs/010-reactor-zeno-bounds.md` §4.2–§4.3).
///
/// Returns `Ok((vec![], vec![]))` immediately in `O(1)` when `G_0` is acyclic.
pub fn synthesize_zeno_step_procs(
    verified: &VerifiedReactorModule,
    merged: &LpvmModule,
) -> Result<(Vec<LpvmProc>, Vec<ZenoSpec>), Vec<Diagnostic>> {
    if verified.zeno.is_zeno_free_trivially() {
        return Ok((Vec::new(), Vec::new()));
    }

    let state_bases = compute_state_bases(&verified.hierarchy);
    let action_bases = compute_action_bases(&verified.hierarchy);

    let mut diags = Vec::new();
    let mut resolved_sccs = Vec::new();
    for scc in &verified.zeno.recursive_sccs {
        if scc.governing_ancestor.is_none() {
            diags.push(verified.zeno.missing_variant_diagnostic(&verified.hierarchy, scc));
            continue;
        }
        match resolve_decreases_for_scc(&verified.hierarchy, scc, &state_bases) {
            Ok(Some(variant)) => resolved_sccs.push((scc, variant)),
            Ok(None) => {
                diags.push(verified.zeno.missing_variant_diagnostic(&verified.hierarchy, scc));
            }
            Err(d) => diags.extend(d),
        }
    }
    if !diags.is_empty() {
        return Err(diags);
    }

    let Some(step_proc) = merged
        .procs
        .iter()
        .find(|p| p.name.starts_with("step_tag_"))
    else {
        return Ok((Vec::new(), Vec::new()));
    };

    // Step 1 (`specs/010` §4.2): Unfold non-recursive uncontracted reaction/branch/comparison helpers.
    let call_sccs = compute_call_sccs(merged);
    let mut recursive_idxs = BTreeSet::new();
    for cscc in &call_sccs {
        if cscc.is_recursive {
            for &idx in &cscc.members {
                recursive_idxs.insert(idx);
            }
        }
    }

    let mut inlineable: BTreeMap<String, LpvmProc> = BTreeMap::new();
    for (idx, p) in merged.procs.iter().enumerate() {
        let is_uncontracted = p.contracts.requires.is_empty()
            && p.contracts.ensures.is_empty()
            && p.contracts.decreases.is_none();
        if !recursive_idxs.contains(&idx)
            && p.name != step_proc.name
            && !p.name.starts_with("_lifecycle_")
            && is_uncontracted
        {
            inlineable.insert(p.name.clone(), p.clone());
        }
    }

    let mut unfolded_step = step_proc.clone();
    let mut base_fresh = max_numeric_suffix_in_proc(&unfolded_step) + 1;
    if !inlineable.is_empty() {
        for _ in 0..(inlineable.len() + 4) {
            if !inline_calls_in_body(&mut unfolded_step.body, &inlineable, &mut base_fresh) {
                break;
            }
        }
    }

    let state_in_names: BTreeSet<String> = state_bases
        .values()
        .map(|base| format!("{base}_0"))
        .collect();
    let all_actq_in_names: BTreeSet<String> = action_bases
        .values()
        .map(|base| format!("actq_{base}_0"))
        .collect();

    let root_slug = sanitize_ident(&verified.hierarchy.root_decl_name);
    let fold_rounds = verified.hierarchy.reactions.len() + 3;

    let mut zeno_procs = Vec::with_capacity(resolved_sccs.len());
    let mut zeno_specs = Vec::with_capacity(resolved_sccs.len());

    for (scc_ord, (scc, variant)) in resolved_sccs.into_iter().enumerate() {
        let cone = verified.zeno.compute_sink_cone(
            &verified.hierarchy,
            scc,
            &variant.referenced_states,
        );
        let cone_trig_in_names: BTreeSet<String> = cone
            .iter()
            .filter_map(|aid| action_bases.get(aid).map(|b| format!("{b}_in")))
            .collect();
        let cone_actq_in_names: BTreeSet<String> = cone
            .iter()
            .filter_map(|aid| action_bases.get(aid).map(|b| format!("actq_{b}_0")))
            .collect();

        // Step 2: Keep state inputs, cone action triggers, and `actq_*_0` accumulators;
        // bind all non-`C*` triggers (`startup_in`, `shutdown_in`, root ports, non-`C*` actions)
        // at entry to `Absent` (`PackInl(None)`) and fold known sums to fixed point.
        let mut zeno_proc = unfolded_step.clone();
        zeno_proc.name = if verified.zeno.recursive_sccs.len() == 1 {
            format!("_zeno_step_{root_slug}")
        } else {
            format!("_zeno_step_{root_slug}_{scc_ord}")
        };

        let mut kept_inputs = Vec::with_capacity(zeno_proc.inputs.len());
        let mut absent_binds = Vec::new();
        for inp in std::mem::take(&mut zeno_proc.inputs) {
            if state_in_names.contains(&inp.name)
                || cone_trig_in_names.contains(&inp.name)
                || all_actq_in_names.contains(&inp.name)
            {
                kept_inputs.push(inp);
            } else {
                absent_binds.push(LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: inp,
                });
            }
        }
        zeno_proc.inputs = kept_inputs;
        absent_binds.append(&mut zeno_proc.body.goals);
        zeno_proc.body.goals = absent_binds;

        for _ in 0..fold_rounds {
            let before = zeno_proc.body.clone();
            reduce_known_sums_in_proc(&mut zeno_proc);
            if zeno_proc.body == before {
                break;
            }
        }

        // Step 3: Seed active reactor invariants (`requires` on `step_tag_<root>`) onto `_zeno_step`.
        let kept_in_set: BTreeSet<&str> =
            zeno_proc.inputs.iter().map(|r| r.name.as_str()).collect();
        let seeded_requires: Vec<RelAtom> = unfolded_step
            .contracts
            .requires
            .iter()
            .filter(|a| {
                atom_mentions_only_inputs(&a.lhs, &kept_in_set)
                    && atom_mentions_only_inputs(&a.rhs, &kept_in_set)
            })
            .cloned()
            .collect();
        zeno_proc.contracts = ProcContracts {
            requires: seeded_requires,
            ensures: Vec::new(),
            decreases: None,
        };

        // Step 4: Thread `zeno_fired` and `zeno_cont` flags across the guard tree.
        let mut fresh = max_numeric_suffix_in_proc(&zeno_proc) + 1;
        let init_state = ZenoPathState {
            cone_sum_regs: cone_trig_in_names,
            cone_actq_regs: cone_actq_in_names,
            inspected_tag_of_sum: BTreeMap::new(),
            cone_tag_regs: Vec::new(),
            pair_left_delay: BTreeMap::new(),
            cont_is_one: false,
        };
        zeno_proc.body = instrument_zeno_body(&zeno_proc.body, init_state, &mut fresh);
        zeno_proc
            .outputs
            .push(TypedReg::new("zeno_fired", PlainType::int()));
        zeno_proc
            .outputs
            .push(TypedReg::new("zeno_cont", PlainType::int()));
        zeno_proc.span = variant.span.clone();

        let gov_name = verified.hierarchy.instances[variant.governing_instance.0]
            .decl_name
            .clone();
        let cycle_desc = verified.zeno.format_cycle(&verified.hierarchy, scc);

        zeno_specs.push(ZenoSpec {
            proc_name: zeno_proc.name.clone(),
            reactor_name: gov_name,
            span: variant.span,
            variant_in: variant.variant_in,
            variant_out: variant.variant_out,
            fired_reg: "zeno_fired".to_string(),
            cont_reg: "zeno_cont".to_string(),
            cycle_desc,
        });
        zeno_procs.push(zeno_proc);
    }

    Ok((zeno_procs, zeno_specs))
}

fn atom_mentions_only_inputs(lt: &LinTerm, kept_inputs: &BTreeSet<&str>) -> bool {
    match lt {
        LinTerm::Base(PosTerm::Const(_)) => true,
        LinTerm::Base(PosTerm::Var(r))
        | LinTerm::Base(PosTerm::Measure { reg: r, .. })
        | LinTerm::VarOffset { reg: r, .. }
        | LinTerm::MeasureOffset { reg: r, .. } => kept_inputs.contains(r.as_str()),
    }
}

#[derive(Clone, Debug)]
struct ZenoPathState {
    cone_sum_regs: BTreeSet<String>,
    cone_actq_regs: BTreeSet<String>,
    inspected_tag_of_sum: BTreeMap<String, String>,
    cone_tag_regs: Vec<String>,
    pair_left_delay: BTreeMap<String, LpvmVal>,
    cont_is_one: bool,
}

fn instrument_zeno_body(
    body: &LpvmBody,
    mut st: ZenoPathState,
    fresh: &mut usize,
) -> LpvmBody {
    let mut out_goals = Vec::with_capacity(body.goals.len() + 2);

    for (idx, goal) in body.goals.iter().enumerate() {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == "move_val" && inputs.len() == 1 && outputs.len() == 1 => {
                if let Some(src) = inputs[0].as_reg() {
                    let dst = &outputs[0].name;
                    if st.cone_sum_regs.contains(src) {
                        st.cone_sum_regs.insert(dst.clone());
                    }
                    if st.cone_actq_regs.contains(src) {
                        st.cone_actq_regs.insert(dst.clone());
                    }
                    if let Some(t) = st.inspected_tag_of_sum.get(src).cloned() {
                        st.inspected_tag_of_sum.insert(dst.clone(), t);
                    }
                }
                out_goals.push(goal.clone());
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } if callee.starts_with("_id_") && inputs.len() == 1 && outputs.len() == 1 => {
                if let Some(src) = inputs[0].as_reg() {
                    let dst = &outputs[0].name;
                    if st.cone_sum_regs.contains(src) {
                        st.cone_sum_regs.insert(dst.clone());
                    }
                    if st.cone_actq_regs.contains(src) {
                        st.cone_actq_regs.insert(dst.clone());
                    }
                    if let Some(t) = st.inspected_tag_of_sum.get(src).cloned() {
                        st.inspected_tag_of_sum.insert(dst.clone(), t);
                    }
                }
                out_goals.push(goal.clone());
            }
            LpvmGoal::PackPair {
                left, pair_out, ..
            } => {
                st.pair_left_delay.insert(pair_out.name.clone(), left.clone());
                out_goals.push(goal.clone());
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                out_goals.push(goal.clone());
                if let Some(prev_t) = st.inspected_tag_of_sum.get(sum_in).cloned() {
                    st.inspected_tag_of_sum
                        .insert(sum_out.name.clone(), prev_t.clone());
                    if st.cone_sum_regs.contains(sum_in) {
                        st.cone_sum_regs.insert(sum_out.name.clone());
                    }
                    out_goals.push(LpvmGoal::AssertCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg(tag_out.name.clone()),
                        rhs: LpvmVal::Reg(prev_t),
                    });
                } else {
                    st.inspected_tag_of_sum
                        .insert(sum_in.clone(), tag_out.name.clone());
                    st.inspected_tag_of_sum
                        .insert(sum_out.name.clone(), tag_out.name.clone());
                    if st.cone_sum_regs.contains(sum_in) {
                        st.cone_sum_regs.insert(sum_out.name.clone());
                        if !st.cone_tag_regs.contains(&tag_out.name) {
                            st.cone_tag_regs.push(tag_out.name.clone());
                        }
                    }
                }
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } if op == "pack_cons" && inputs.len() == 2 && outputs.len() == 1 => {
                out_goals.push(goal.clone());
                if let Some(prev_q) = inputs[1].as_reg() {
                    if st.cone_actq_regs.contains(prev_q) {
                        st.cone_actq_regs.insert(outputs[0].name.clone());
                        let d_val = if outputs[0].ty == PlainType::resource("List(Int)") {
                            inputs[0].clone()
                        } else if let Some(ev_r) = inputs[0].as_reg() {
                            st.pair_left_delay
                                .get(ev_r)
                                .cloned()
                                .unwrap_or_else(|| inputs[0].clone())
                        } else {
                            inputs[0].clone()
                        };

                        match d_val {
                            LpvmVal::IntLit(c) if c <= 0 => {
                                st.cont_is_one = true;
                            }
                            LpvmVal::BoolLit(false) => {
                                st.cont_is_one = true;
                            }
                            LpvmVal::IntLit(_) | LpvmVal::BoolLit(true) | LpvmVal::Bytes(_) => {}
                            LpvmVal::Reg(d_reg) if !st.cont_is_one => {
                                let rem = LpvmBody {
                                    goals: body.goals[idx + 1..].to_vec(),
                                    end: body.end.clone(),
                                };
                                let mut st_true = st.clone();
                                st_true.cont_is_one = true;
                                let t_br = instrument_zeno_body(&rem, st_true, fresh);
                                let f_br = instrument_zeno_body(&rem, st, fresh);
                                return LpvmBody::switch_cmp(
                                    out_goals,
                                    CmpOp::Le,
                                    LpvmVal::Reg(d_reg),
                                    LpvmVal::IntLit(0),
                                    t_br,
                                    f_br,
                                );
                            }
                            LpvmVal::Reg(_) => {}
                        }
                    }
                }
            }
            other => {
                out_goals.push(other.clone());
            }
        }
    }

    match &body.end {
        LpvmEnd::SwitchCmp {
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let t_br = instrument_zeno_body(on_true, st.clone(), fresh);
            let f_br = instrument_zeno_body(on_false, st, fresh);
            LpvmBody::switch_cmp(out_goals, *op, lhs.clone(), rhs.clone(), t_br, f_br)
        }
        LpvmEnd::Done => {
            let cont_lit = if st.cont_is_one { 1 } else { 0 };
            out_goals.push(LpvmGoal::PrimOp {
                op: "const_int".to_string(),
                inputs: vec![LpvmVal::IntLit(cont_lit)],
                outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
            });

            match st.cone_tag_regs.as_slice() {
                [] => {
                    out_goals.push(LpvmGoal::PrimOp {
                        op: "const_int".to_string(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    });
                    LpvmBody::done(out_goals)
                }
                [single_tag] => {
                    out_goals.push(LpvmGoal::PrimOp {
                        op: "copy_int".to_string(),
                        inputs: vec![LpvmVal::Reg(single_tag.clone())],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    });
                    LpvmBody::done(out_goals)
                }
                [first, rest @ ..] => {
                    let mut acc = LpvmVal::Reg(first.clone());
                    for t_name in rest {
                        let sum_id = *fresh;
                        *fresh += 1;
                        let sum_reg = TypedReg::new(format!("_zf_sum_{sum_id}"), PlainType::int());
                        out_goals.push(LpvmGoal::PrimOp {
                            op: "add_int".to_string(),
                            inputs: vec![acc, LpvmVal::Reg(t_name.clone())],
                            outputs: vec![sum_reg.clone()],
                        });
                        acc = LpvmVal::Reg(sum_reg.name);
                    }
                    let t_leaf = LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_int".to_string(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    }]);
                    let f_leaf = LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_int".to_string(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    }]);
                    LpvmBody::switch_cmp(out_goals, CmpOp::Ge, acc, LpvmVal::IntLit(1), t_leaf, f_leaf)
                }
            }
        }
    }
}

// ============================================================================
// Parallel Reactor Tag Plan (`specs/013-parallel-reactor-scheduler.md` §1.2)
// ============================================================================

/// Trigger input source for a regular reaction in [`ParallelTagPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DispatchTriggerSource {
    Startup,
    Shutdown,
    Port {
        canon_port: PortNodeId,
        is_linear: bool,
        is_unit_erased: bool,
    },
    Action {
        action_slot: usize,
        is_linear: bool,
        is_unit_erased: bool,
    },
}

/// Writable canonical port target for a regular reaction in [`ParallelTagPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DispatchEffectTarget {
    pub canon_port: PortNodeId,
    /// `true` iff `Unrestricted(ty)` and `total_writers(canon_port) >= 2`
    /// (requires passing the previous `1 ⊕ A` port value as an input to `react_*`).
    pub is_multi_writer_shared: bool,
    pub is_linear: bool,
}

/// Static per-reaction dispatch metadata aligned with `lower_reaction_proc`
/// (`crates/laminar-reactor/src/lower.rs`) and `ScheduledReaction`
/// (`crates/laminar-reactor/src/causality.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactionDispatchAbi {
    /// Canonical index `0..K` in `regular_order` (sorted by `(level, id)`).
    pub topo_rank: usize,
    pub reaction_id: ReactionNodeId,
    pub qualified_name: String,
    /// Exact procedure name `react_<name>` inside `ParallelTagPlan::lpvm`.
    pub proc_name: String,
    /// Kahn topological level `l(n)` (`0` when `pred_γ(n) == ∅`).
    pub level: u32,
    /// Greedy path-cover chain ID `c(n) ∈ {0, ..., W - 1}`.
    pub chain_id: u32,
    /// Strict causal ancestor bitmask `bitwise_or_{p ∈ pred_γ(n)} i_anc(p)`.
    pub anc_mask_strict: u64,
    /// Inclusive 64-bit ancestor chain bitmask `i_anc(n) = (1 << (c(n) % 64)) | anc_mask_strict`.
    pub chain_mask: u64,
    /// Stateful instance slot in `StepTagAbi::stateful_instances`, if `state_flow` reads/writes state.
    pub state_slot: Option<usize>,
    /// Ordered trigger bindings matching `react_<name>`'s parameter ABI (`|T| == 1` unwrapped vs `|T| >= 2` `1 ⊕ A`).
    pub triggers: Vec<DispatchTriggerSource>,
    /// Canonical non-triggering source ports (`Unrestricted` `1 ⊕ A`).
    pub sources: Vec<PortNodeId>,
    /// Ordered writable effect ports matching `react_<name>`'s input/output ABI.
    pub effects: Vec<DispatchEffectTarget>,
    /// Ordered `StepTagAbi::scheduled_actions` indices matching `react_<name>`'s `ActQ` parameters.
    pub scheduled_action_slots: Vec<usize>,
    /// Non-builtin `extern proc` names transitively reachable from `proc_name` in `ParallelTagPlan::lpvm`.
    pub reachable_externs: BTreeSet<String>,
}

/// Immutable, `Send + Sync` parallel execution plan stored on `CompiledArtifact`
/// (`specs/013-parallel-reactor-scheduler.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParallelTagPlan {
    /// Stage-6 translation-validated `LPVM_L` module containing `react_*`, Flow helpers, and `_lifecycle_*`.
    pub lpvm: LpvmModule,
    /// Regular reactions in canonical `regular_order` (`topo_rank = 0..K`).
    pub reactions: Vec<ReactionDispatchAbi>,
    /// Dense map `ReactionNodeId -> Option<topo_rank>` (`None` for carrier-changing lifecycle reactions).
    pub rank_of_reaction: Vec<Option<usize>>,
    /// Canonical upstream port table (`PortNodeId -> PortNodeId`, `0`-instruction wire aliasing).
    pub canonical_port: Vec<PortNodeId>,
    /// Regular-reaction indices grouped by exact Kahn level `0..=max_level`.
    pub reactions_by_level: Vec<Vec<usize>>,
    /// Transitive causal ancestors `anc_star[topo_rank]` (indices `< topo_rank`) for Stage 5.5 effect-race checks.
    pub transitive_ancestors: Vec<BTreeSet<usize>>,
    /// Number of greedy chains `W = schedule.num_chains` (Dilworth upper bound on simultaneous width).
    pub num_chains: u32,
    /// Maximum Kahn level among regular reactions (`0` if empty).
    pub max_level: u32,
}

/// Erases all `LpvmGoal::AssertCmp` goals from `module` after Stage 5 `Oct_≠`
/// has statically proved every reachable assertion (`specs/013` §1.1).
pub fn erase_assert_cmp_in_module(module: &mut LpvmModule) {
    for proc_ir in &mut module.procs {
        erase_assert_cmp_in_body(&mut proc_ir.body);
    }
}

fn erase_assert_cmp_in_body(body: &mut LpvmBody) {
    body.goals
        .retain(|g| !matches!(g, LpvmGoal::AssertCmp { .. }));
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        erase_assert_cmp_in_body(on_true);
        erase_assert_cmp_in_body(on_false);
    }
}

fn sanitize_reactor_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Builds the immutable [`ParallelTagPlan`] for `verified` and its Stage-6
/// translation-validated `parallel_lpvm` (`specs/013-parallel-reactor-scheduler.md` §1.2).
pub fn build_parallel_tag_plan(
    verified: &VerifiedReactorModule,
    parallel_lpvm: LpvmModule,
) -> ParallelTagPlan {
    let hierarchy = &verified.hierarchy;
    let ownership = &verified.ownership;
    let schedule = &verified.schedule;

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

    let mut slot_by_instance = BTreeMap::new();
    let mut next_state_slot = 0usize;
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                slot_by_instance.insert(inst.id, next_state_slot);
                next_state_slot += 1;
            }
        }
    }

    let regular_order: Vec<ReactionNodeId> = schedule
        .topological_order
        .iter()
        .copied()
        .filter(|&rid| {
            let r = &hierarchy.reactions[rid.0];
            let pure_startup =
                r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup;
            let pure_shutdown =
                r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Shutdown;
            let carrier_changing = r
                .decl
                .state_flow
                .as_ref()
                .is_some_and(|f| f.before != f.after);
            !((pure_startup || pure_shutdown) && carrier_changing)
        })
        .collect();

    let mut trig_acts_set = BTreeSet::new();
    let mut sched_acts_set = BTreeSet::new();
    for &rid in &regular_order {
        let r = &hierarchy.reactions[rid.0];
        let inst = &hierarchy.instances[r.owner.0];
        for tb in &r.decl.triggers {
            if let TriggerRef::Action(aname) = &tb.trigger {
                if let Some(&aid) = inst.actions.get(aname) {
                    trig_acts_set.insert(aid);
                }
            }
        }
        for ab in &r.decl.actions {
            if let Some(&aid) = inst.actions.get(&ab.action) {
                if hierarchy.actions[aid.0].decl.origin == ActionOrigin::Logical {
                    sched_acts_set.insert(aid);
                }
            }
        }
    }
    let trig_action_slot: BTreeMap<_, usize> = trig_acts_set
        .into_iter()
        .enumerate()
        .map(|(idx, aid)| (aid, idx))
        .collect();
    let sched_action_slot: BTreeMap<_, usize> = sched_acts_set
        .into_iter()
        .enumerate()
        .map(|(idx, aid)| (aid, idx))
        .collect();

    let proc_map: BTreeMap<&str, &LpvmProc> = parallel_lpvm
        .procs
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let mut rank_of_reaction = vec![None; hierarchy.reactions.len()];
    let mut reactions = Vec::with_capacity(regular_order.len());

    for (topo_rank, &rid) in regular_order.iter().enumerate() {
        rank_of_reaction[rid.0] = Some(topo_rank);
        let r = &hierarchy.reactions[rid.0];
        let inst = &hierarchy.instances[r.owner.0];
        let sched = &schedule.reactions[rid.0];

        let same_short = regular_order
            .iter()
            .filter(|&&other| hierarchy.reactions[other.0].decl.name == r.decl.name)
            .count();
        let proc_name = if same_short <= 1 {
            format!("react_{}", sanitize_reactor_ident(&r.decl.name))
        } else {
            format!("react_{}", sanitize_reactor_ident(&r.qualified_name))
        };
        debug_assert!(
            proc_map.contains_key(proc_name.as_str()),
            "expected `{proc_name}` in parallel_lpvm"
        );

        let state_slot = r.decl.state_flow.as_ref().and_then(|flow| {
            if !flow.before.is_unit_erased() && !flow.after.is_unit_erased() {
                slot_by_instance.get(&r.owner).copied()
            } else {
                None
            }
        });

        let mut triggers = Vec::with_capacity(r.decl.triggers.len());
        for tb in &r.decl.triggers {
            match &tb.trigger {
                TriggerRef::Startup => triggers.push(DispatchTriggerSource::Startup),
                TriggerRef::Shutdown => triggers.push(DispatchTriggerSource::Shutdown),
                TriggerRef::Port(pref) => {
                    let pid = hierarchy
                        .resolve_port_ref(r.owner, pref)
                        .expect("verified trigger port");
                    let canon = canonical_port[pid.0];
                    let p_ty = &hierarchy.ports[canon.0].ty;
                    triggers.push(DispatchTriggerSource::Port {
                        canon_port: canon,
                        is_linear: p_ty.is_linear(),
                        is_unit_erased: p_ty.is_unit_erased(),
                    });
                }
                TriggerRef::Action(aname) => {
                    let aid = inst.actions[aname];
                    let a_ty = &hierarchy.actions[aid.0].decl.payload_ty;
                    triggers.push(DispatchTriggerSource::Action {
                        action_slot: trig_action_slot[&aid],
                        is_linear: a_ty.is_linear(),
                        is_unit_erased: a_ty.is_unit_erased(),
                    });
                }
            }
        }

        let mut sources = Vec::with_capacity(r.decl.sources.len());
        for sb in &r.decl.sources {
            let pid = hierarchy
                .resolve_port_ref(r.owner, &sb.port)
                .expect("verified source port");
            sources.push(canonical_port[pid.0]);
        }

        let mut effects = Vec::with_capacity(r.decl.effects.len());
        for eb in &r.decl.effects {
            let pid = hierarchy
                .resolve_port_ref(r.owner, &eb.port)
                .expect("verified effect port");
            let canon = canonical_port[pid.0];
            let p_ty = &hierarchy.ports[canon.0].ty;
            let writers = ownership.reaction_writers.get(&canon).map_or(0, Vec::len);
            effects.push(DispatchEffectTarget {
                canon_port: canon,
                is_multi_writer_shared: p_ty.is_unrestricted() && writers >= 2,
                is_linear: p_ty.is_linear(),
            });
        }

        let mut scheduled_action_slots = Vec::with_capacity(r.decl.actions.len());
        for ab in &r.decl.actions {
            if let Some(&aid) = inst.actions.get(&ab.action) {
                if let Some(&slot) = sched_action_slot.get(&aid) {
                    scheduled_action_slots.push(slot);
                }
            }
        }

        let reachable_externs = collect_reachable_externs(&proc_name, &proc_map);

        reactions.push(ReactionDispatchAbi {
            topo_rank,
            reaction_id: rid,
            qualified_name: r.qualified_name.clone(),
            proc_name,
            level: sched.level,
            chain_id: sched.chain_id,
            anc_mask_strict: sched.anc_mask_strict,
            chain_mask: sched.chain_mask,
            state_slot,
            triggers,
            sources,
            effects,
            scheduled_action_slots,
            reachable_externs,
        });
    }

    let max_level = reactions.iter().map(|r| r.level).max().unwrap_or(0);
    let mut reactions_by_level = vec![Vec::new(); (max_level as usize) + 1];
    for r in &reactions {
        reactions_by_level[r.level as usize].push(r.topo_rank);
    }

    let raw_ancestors = schedule.transitive_ancestors();
    let mut transitive_ancestors = Vec::with_capacity(reactions.len());
    for r in &reactions {
        let mut anc_ranks = BTreeSet::new();
        for &anc_rid in &raw_ancestors[r.reaction_id.0] {
            if let Some(anc_rank) = rank_of_reaction[anc_rid.0] {
                anc_ranks.insert(anc_rank);
            }
        }
        transitive_ancestors.push(anc_ranks);
    }

    ParallelTagPlan {
        lpvm: parallel_lpvm,
        reactions,
        rank_of_reaction,
        canonical_port,
        reactions_by_level,
        transitive_ancestors,
        num_chains: schedule.num_chains,
        max_level,
    }
}

fn collect_reachable_externs(
    entry_proc: &str,
    proc_map: &BTreeMap<&str, &LpvmProc>,
) -> BTreeSet<String> {
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    let mut externs = BTreeSet::new();

    if visited.insert(entry_proc) {
        queue.push_back(entry_proc);
    }

    while let Some(name) = queue.pop_front() {
        let Some(&proc_ir) = proc_map.get(name) else {
            continue;
        };
        collect_body_callees(&proc_ir.body, proc_map, &mut visited, &mut queue, &mut externs);
    }

    externs
}

fn collect_body_callees<'a>(
    body: &'a LpvmBody,
    proc_map: &BTreeMap<&'a str, &'a LpvmProc>,
    visited: &mut BTreeSet<&'a str>,
    queue: &mut VecDeque<&'a str>,
    externs: &mut BTreeSet<String>,
) {
    for goal in &body.goals {
        match goal {
            LpvmGoal::Call { callee, .. } => {
                if proc_map.contains_key(callee.as_str()) {
                    if visited.insert(callee.as_str()) {
                        queue.push_back(callee.as_str());
                    }
                } else if !is_builtin_prim(callee) {
                    externs.insert(callee.clone());
                }
            }
            LpvmGoal::PrimOp { op, .. }
                if !is_builtin_prim(op) && !proc_map.contains_key(op.as_str()) =>
            {
                externs.insert(op.clone());
            }
            _ => {}
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_body_callees(on_true, proc_map, visited, queue, externs);
        collect_body_callees(on_false, proc_map, visited, queue, externs);
    }
}
