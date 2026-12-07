//! Well-formedness, determinism, and Linear Single-Consumer verifier for `LPVM_L`
//! (`specs/001-flow-to-lpvm.md` §2.2, `T02`, and `T05`).

use std::collections::HashMap;

use laminar_core::{
    CmpOp, Diagnostic, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType,
    ScalarType, Span, TypedReg,
};

use crate::prim::{
    frozen_bytes_type, is_builtin_prim, is_handle_resource, list_elem_type, list_type_of,
    zipper_elem_type, ExternSig,
};

pub const E_LPVM_UNIT_REG: &str = "E-LPVM-UNIT-REG";
pub const E_LPVM_REDEF: &str = "E-LPVM-REDEF";
pub const E_LPVM_UNBOUND_REG: &str = "E-LPVM-UNBOUND-REG";
pub const E_LPVM_TYPE_MISMATCH: &str = "E-LPVM-TYPE-MISMATCH";
pub const E_LPVM_ARITY_MISMATCH: &str = "E-LPVM-ARITY-MISMATCH";
pub const E_LPVM_UNBOUND_OUTPUT: &str = "E-LPVM-UNBOUND-OUTPUT";
pub const E_LPVM_LINEAR_DROP: &str = "E-LPVM-LINEAR-DROP";
pub const E_LPVM_LINEAR_DOUBLE_USE: &str = "E-LPVM-LINEAR-DOUBLE-USE";
pub const E_LPVM_UNKNOWN_CALLEE: &str = "E-LPVM-UNKNOWN-CALLEE";
pub const E_LPVM_UNKNOWN_PRIM: &str = "E-LPVM-UNKNOWN-PRIM";

#[derive(Clone, Debug)]
struct ProcSig {
    inputs: Vec<PlainType>,
    outputs: Vec<PlainType>,
}

#[derive(Clone, Debug)]
struct RegDef {
    name: String,
    ty: PlainType,
    defined_at: String,
    consumers: Vec<String>,
}

struct VerifyCtx<'a> {
    proc_name: &'a str,
    span: &'a Span,
    head_outputs: &'a [TypedReg],
    proc_sigs: &'a HashMap<String, ProcSig>,
    extern_sigs: &'a HashMap<String, ProcSig>,
    diags: Vec<Diagnostic>,
}

impl<'a> VerifyCtx<'a> {
    fn emit(&mut self, diag: Diagnostic) {
        if !self.diags.contains(&diag) {
            self.diags.push(diag);
        }
    }
}

/// Verifies an entire [`LpvmModule`] against all `LPVM_L` structural, type, single-assignment,
/// and Linear Single-Consumer invariants (`specs/001-flow-to-lpvm.md` §2.2).
pub fn verify_module(module: &LpvmModule, externs: &[ExternSig]) -> Result<(), Vec<Diagnostic>> {
    let mut all_diags = Vec::new();
    let mut extern_sigs = HashMap::with_capacity(externs.len());

    for ext in externs {
        let ext_span = Span::synthetic(format!("extern:{}", ext.name));
        for (idx, ty) in ext.inputs.iter().enumerate() {
            if ty.is_unit_erased() {
                push_unique(
                    &mut all_diags,
                    Diagnostic::new(
                        E_LPVM_UNIT_REG,
                        ext_span.clone(),
                        format!(
                            "External signature `{}` declares unit-erased input #{} of type `1`.",
                            ext.name,
                            idx + 1
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Erase `1`-typed parameter #{} from `ExternSig` `{}` via `lower_proc_signature`",
                            idx + 1,
                            ext.name
                        ),
                        "represent optional unit payloads explicitly as `1 ⊕ 1` or `Bool`".into(),
                    ]),
                );
            }
        }
        for (idx, ty) in ext.outputs.iter().enumerate() {
            if ty.is_unit_erased() {
                push_unique(
                    &mut all_diags,
                    Diagnostic::new(
                        E_LPVM_UNIT_REG,
                        ext_span.clone(),
                        format!(
                            "External signature `{}` declares unit-erased output #{} of type `1`.",
                            ext.name,
                            idx + 1
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Erase `1`-typed output #{} from `ExternSig` `{}` via `lower_proc_signature`",
                            idx + 1,
                            ext.name
                        ),
                        "return 0 registers (`outputs: vec![]`) for unit-returning procedures".into(),
                    ]),
                );
            }
        }
        if extern_sigs
            .insert(
                ext.name.clone(),
                ProcSig {
                    inputs: ext.inputs.clone(),
                    outputs: ext.outputs.clone(),
                },
            )
            .is_some()
        {
            push_unique(
                &mut all_diags,
                Diagnostic::new(
                    E_LPVM_REDEF,
                    ext_span,
                    format!("Duplicate external procedure signature `{}`.", ext.name),
                )
                .with_repair(format!(
                    "Keep a single canonical `ExternSig` declaration for `{}`.",
                    ext.name
                )),
            );
        }
    }

    let mut proc_sigs = HashMap::with_capacity(module.procs.len());
    for proc_ir in &module.procs {
        let sig = ProcSig {
            inputs: proc_ir.inputs.iter().map(|r| r.ty.clone()).collect(),
            outputs: proc_ir.outputs.iter().map(|r| r.ty.clone()).collect(),
        };
        if proc_sigs.insert(proc_ir.name.clone(), sig).is_some() {
            push_unique(
                &mut all_diags,
                Diagnostic::new(
                    E_LPVM_REDEF,
                    proc_ir.span.clone(),
                    format!(
                        "Duplicate procedure definition `{}` in `LPVM_L` module.",
                        proc_ir.name
                    ),
                )
                .with_repairs([
                    format!("Rename the duplicate `{}` procedure", proc_ir.name),
                    "factor shared clauses into a single `switch_cmp` guard tree (`T02`)".into(),
                ]),
            );
        }
    }

    for proc_ir in &module.procs {
        let proc_diags = verify_proc_with_tables(proc_ir, &proc_sigs, &extern_sigs);
        for d in proc_diags {
            push_unique(&mut all_diags, d);
        }
    }

    if all_diags.is_empty() {
        Ok(())
    } else {
        Err(all_diags)
    }
}

/// Verifies a single [`LpvmProc`] within the context of `module` and `externs`.
pub fn verify_proc(
    proc_ir: &LpvmProc,
    module: &LpvmModule,
    externs: &[ExternSig],
) -> Result<(), Vec<Diagnostic>> {
    let mut extern_sigs = HashMap::with_capacity(externs.len());
    for ext in externs {
        extern_sigs.insert(
            ext.name.clone(),
            ProcSig {
                inputs: ext.inputs.clone(),
                outputs: ext.outputs.clone(),
            },
        );
    }
    let mut proc_sigs = HashMap::with_capacity(module.procs.len() + 1);
    for p in &module.procs {
        proc_sigs.insert(
            p.name.clone(),
            ProcSig {
                inputs: p.inputs.iter().map(|r| r.ty.clone()).collect(),
                outputs: p.outputs.iter().map(|r| r.ty.clone()).collect(),
            },
        );
    }
    proc_sigs
        .entry(proc_ir.name.clone())
        .or_insert_with(|| ProcSig {
            inputs: proc_ir.inputs.iter().map(|r| r.ty.clone()).collect(),
            outputs: proc_ir.outputs.iter().map(|r| r.ty.clone()).collect(),
        });

    let diags = verify_proc_with_tables(proc_ir, &proc_sigs, &extern_sigs);
    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn verify_proc_with_tables(
    proc_ir: &LpvmProc,
    proc_sigs: &HashMap<String, ProcSig>,
    extern_sigs: &HashMap<String, ProcSig>,
) -> Vec<Diagnostic> {
    let mut ctx = VerifyCtx {
        proc_name: &proc_ir.name,
        span: &proc_ir.span,
        head_outputs: &proc_ir.outputs,
        proc_sigs,
        extern_sigs,
        diags: Vec::new(),
    };

    let mut defs: Vec<RegDef> = Vec::with_capacity(proc_ir.inputs.len() + 8);
    let mut env: HashMap<String, usize> = HashMap::with_capacity(proc_ir.inputs.len() + 8);

    for inp in &proc_ir.inputs {
        if inp.ty.is_unit_erased() {
            ctx.emit(unit_reg_diag(
                ctx.span,
                ctx.proc_name,
                &inp.name,
                "procedure head input",
            ));
        }
        if let Some(&prev_idx) = env.get(&inp.name) {
            let prev_site = defs[prev_idx].defined_at.clone();
            ctx.emit(redef_diag(
                ctx.span,
                ctx.proc_name,
                &inp.name,
                "procedure head input",
                &prev_site,
                "root",
            ));
        } else {
            let idx = defs.len();
            defs.push(RegDef {
                name: inp.name.clone(),
                ty: inp.ty.clone(),
                defined_at: "procedure head input".into(),
                consumers: Vec::new(),
            });
            env.insert(inp.name.clone(), idx);
        }
    }

    for out in &proc_ir.outputs {
        if out.ty.is_unit_erased() {
            ctx.emit(unit_reg_diag(
                ctx.span,
                ctx.proc_name,
                &out.name,
                "procedure head output",
            ));
        }
    }

    let mut path_labels = Vec::new();
    check_body(&mut ctx, &proc_ir.body, defs, env, &mut path_labels);

    ctx.diags
}

fn check_body(
    ctx: &mut VerifyCtx<'_>,
    body: &LpvmBody,
    mut defs: Vec<RegDef>,
    mut env: HashMap<String, usize>,
    path_labels: &mut Vec<String>,
) {
    let path_str = format_path(path_labels);

    for goal in &body.goals {
        let site = format_goal_site(goal);

        // 1. Check all read registers are bound on this path and record each consumption.
        // (`AssertCmp` is a pure compile-time scalar proof obligation and never consumes resources.)
        let is_assert_cmp = matches!(goal, LpvmGoal::AssertCmp { .. });
        for reg_name in goal.input_regs() {
            match env.get(reg_name) {
                Some(&def_idx) => {
                    if !is_assert_cmp {
                        defs[def_idx].consumers.push(site.clone());
                    }
                }
                None => {
                    ctx.emit(unbound_reg_diag(
                        ctx.span,
                        ctx.proc_name,
                        reg_name,
                        &site,
                        &path_str,
                    ));
                }
            }
        }

        // 2. Check arity and operand/output types of the goal against the pre-goal environment.
        check_goal_types(ctx, goal, &defs, &env, &site, &path_str);

        // 3. Check defined output registers for unit-erasure and single-assignment on this path.
        for out_reg in goal.defined_regs() {
            if out_reg.ty.is_unit_erased() {
                ctx.emit(unit_reg_diag(
                    ctx.span,
                    ctx.proc_name,
                    &out_reg.name,
                    &site,
                ));
            }
            if let Some(&prev_idx) = env.get(&out_reg.name) {
                let prev_site = defs[prev_idx].defined_at.clone();
                ctx.emit(redef_diag(
                    ctx.span,
                    ctx.proc_name,
                    &out_reg.name,
                    &site,
                    &prev_site,
                    &path_str,
                ));
            } else {
                let idx = defs.len();
                defs.push(RegDef {
                    name: out_reg.name.clone(),
                    ty: out_reg.ty.clone(),
                    defined_at: site.clone(),
                    consumers: Vec::new(),
                });
                env.insert(out_reg.name.clone(), idx);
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
            let guard_site = format!("switch_cmp {op}({lhs}, {rhs})");
            for operand in [lhs, rhs] {
                if let Some(reg_name) = operand.as_reg() {
                    if !env.contains_key(reg_name) {
                        ctx.emit(unbound_reg_diag(
                            ctx.span,
                            ctx.proc_name,
                            reg_name,
                            &guard_site,
                            &path_str,
                        ));
                    }
                }
            }
            check_scalar_cmp_operands(ctx, *op, lhs, rhs, &defs, &env, &guard_site, &path_str);

            let true_defs = defs.clone();
            let true_env = env.clone();
            path_labels.push(format!("true [{op}({lhs}, {rhs})]"));
            check_body(ctx, on_true, true_defs, true_env, path_labels);
            path_labels.pop();

            let neg_op = op.complement();
            path_labels.push(format!("false [{neg_op}({lhs}, {rhs})]"));
            check_body(ctx, on_false, defs, env, path_labels);
            path_labels.pop();
        }
        LpvmEnd::Done => {
            // Check every head output register is bound with matching PlainType on this leaf,
            // and count head output occurrences toward linear single-consumption.
            for head_out in ctx.head_outputs {
                match env.get(&head_out.name) {
                    None => {
                        ctx.emit(
                            Diagnostic::new(
                                E_LPVM_UNBOUND_OUTPUT,
                                ctx.span.clone(),
                                format!(
                                    "Procedure `{}` reaches leaf on path `{}` without defining head output register `{}` (`{}`).",
                                    ctx.proc_name, path_str, head_out.name, head_out.ty
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Bind `{}` of type `{}` via a goal along path `{}` before reaching the leaf",
                                    head_out.name, head_out.ty, path_str
                                ),
                                format!(
                                    "remove `{}` from `{}`'s output list if no residual/return value is produced",
                                    head_out.name, ctx.proc_name
                                ),
                            ]),
                        );
                    }
                    Some(&def_idx) => {
                        defs[def_idx]
                            .consumers
                            .push(format!("procedure output `{}`", head_out.name));
                        if defs[def_idx].ty != head_out.ty {
                            ctx.emit(
                                Diagnostic::new(
                                    E_LPVM_TYPE_MISMATCH,
                                    ctx.span.clone(),
                                    format!(
                                        "Head output `{}` of procedure `{}` on path `{}` is declared as `{}`, but bound with type `{}` (at {}).",
                                        head_out.name,
                                        ctx.proc_name,
                                        path_str,
                                        head_out.ty,
                                        defs[def_idx].ty,
                                        defs[def_idx].defined_at
                                    ),
                                )
                                .with_repairs([
                                    format!(
                                        "Convert `{}` to `{}` before returning on path `{}`",
                                        head_out.name, head_out.ty, path_str
                                    ),
                                    format!(
                                        "update `{}`'s head output type from `{}` to `{}`",
                                        ctx.proc_name, head_out.ty, defs[def_idx].ty
                                    ),
                                ]),
                            );
                        }
                    }
                }
            }

            // Enforce Exact Linear Single-Consumption (`uses(v, π) == 1` for all `v : A` with `A.is_linear()`).
            for def in &defs {
                if !def.ty.is_linear() {
                    continue;
                }
                let uses = def.consumers.len();
                if uses == 0 {
                    ctx.emit(
                        Diagnostic::new(
                            E_LPVM_LINEAR_DROP,
                            ctx.span.clone(),
                            format!(
                                "Linear register `{}` of type `{}` (`¬Unrestricted({})`, defined at {}) has 0 consumers along path `{}` in procedure `{}`.",
                                def.name, def.ty, def.ty, def.defined_at, path_str, ctx.proc_name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Consume `{}` explicitly on path `{}` via a destructor or finalizer (e.g., `close_handle`, `freeze_buf`, `unpack_inl`, `unpack_pair`)",
                                def.name, path_str
                            ),
                            format!(
                                "thread `{}` out as a residual output of procedure `{}`",
                                def.name, ctx.proc_name
                            ),
                            format!(
                                "wrap immutable sharable data in `!{}` (`Unrestricted`) if silent drop is intended",
                                def.ty
                            ),
                        ])
                        .with_blind_spot(
                            "Enforces leak-free single consumption on all terminating clause paths; recursive termination requires a separate `decreases` proof (`specs/003-horn-verification.md`).",
                        ),
                    );
                } else if uses >= 2 {
                    ctx.emit(
                        Diagnostic::new(
                            E_LPVM_LINEAR_DOUBLE_USE,
                            ctx.span.clone(),
                            format!(
                                "Linear register `{}` of type `{}` (`¬Unrestricted({})`, defined at {}) is consumed {} times along path `{}` in procedure `{}`: [{}].",
                                def.name,
                                def.ty,
                                def.ty,
                                def.defined_at,
                                uses,
                                path_str,
                                ctx.proc_name,
                                def.consumers.join(", ")
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Thread linear capability through non-destructive observers (e.g., `inspect_tag({} ; tag, {}_next)` or `len_buf({} ; n, {}_next)` per `T05`) so each version is consumed once",
                                def.name, def.name, def.name, def.name
                            ),
                            format!(
                                "explicitly clone the underlying resource into a distinct linear register before passing `{}` to multiple consumers",
                                def.name
                            ),
                        ])
                        .with_blind_spot(
                            "Syntactic linear single-use prevents aliasing without runtime reference counting; independent sub-components must be unpacked first.",
                        ),
                    );
                }
            }
        }
    }
}

fn check_goal_types(
    ctx: &mut VerifyCtx<'_>,
    goal: &LpvmGoal,
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    match goal {
        LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } => {
            if let Some(sig) = ctx.extern_sigs.get(op) {
                check_fixed_sig(ctx, op, inputs, outputs, sig, defs, env, site, path_str);
            } else if is_builtin_prim(op) {
                check_builtin_prim(ctx, op, inputs, outputs, defs, env, site, path_str);
            } else {
                ctx.emit(
                    Diagnostic::new(
                        E_LPVM_UNKNOWN_PRIM,
                        ctx.span.clone(),
                        format!(
                            "Unknown primitive operation `{}` at {} on path `{}` in procedure `{}`.",
                            op, site, path_str, ctx.proc_name
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Use a built-in `LPVM_L` primitive (`add_int`, `len_buf`, `append_int`, `freeze_buf`, `close_handle`, etc.) or `LpvmGoal` sum/pair instruction instead of `{}`",
                            op
                        ),
                        format!(
                            "invoke `{}` via `LpvmGoal::Call` with a matching `ExternSig` or module procedure",
                            op
                        ),
                    ]),
                );
            }
        }
        LpvmGoal::Call {
            callee,
            inputs,
            outputs,
        } => {
            if let Some(sig) = ctx
                .proc_sigs
                .get(callee)
                .or_else(|| ctx.extern_sigs.get(callee))
            {
                check_fixed_sig(ctx, callee, inputs, outputs, sig, defs, env, site, path_str);
            } else if is_builtin_prim(callee) {
                check_builtin_prim(ctx, callee, inputs, outputs, defs, env, site, path_str);
            } else {
                ctx.emit(
                    Diagnostic::new(
                        E_LPVM_UNKNOWN_CALLEE,
                        ctx.span.clone(),
                        format!(
                            "Call to undeclared procedure `{}` at {} on path `{}` in procedure `{}`.",
                            callee, site, path_str, ctx.proc_name
                        ),
                    )
                    .with_repairs([
                        format!("Add procedure `{}` to `LpvmModule.procs`", callee),
                        format!(
                            "register `{}` in the `externs: &[ExternSig]` slice passed to `verify_module`",
                            callee
                        ),
                    ]),
                );
            }
        }
        LpvmGoal::AssertCmp { op, lhs, rhs } => {
            check_scalar_cmp_operands(ctx, *op, lhs, rhs, defs, env, site, path_str);
        }
        LpvmGoal::InspectTag {
            sum_in,
            tag_out,
            sum_out,
        } => {
            if tag_out.ty != PlainType::int() {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`inspect_tag` tag output `{}` must have type `Int`, found `{}`",
                        tag_out.name, tag_out.ty
                    ),
                    format!("Change `{}`'s type annotation to `Int`", tag_out.name),
                ));
            }
            if let Some(in_ty) = reg_type(sum_in, defs, env) {
                if !matches!(in_ty, PlainType::Sum(_, _)) {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`inspect_tag` expects input `{}` to have sum type `A ⊕ B`, found `{}`",
                            sum_in, in_ty
                        ),
                        format!(
                            "Pass a sum-typed register (`A ⊕ B`) to `inspect_tag` instead of `{}` (`{}`)",
                            sum_in, in_ty
                        ),
                    ));
                } else if &sum_out.ty != in_ty {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`inspect_tag` capability-threaded output `{}` must preserve input sum type `{}`, found `{}`",
                            sum_out.name, in_ty, sum_out.ty
                        ),
                        format!(
                            "Annotate `{}` with `{}` so `inspect_tag` preserves the inspected sum type (`T05`)",
                            sum_out.name, in_ty
                        ),
                    ));
                }
            } else if !matches!(sum_out.ty, PlainType::Sum(_, _)) {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`inspect_tag` output `{}` must have sum type `A ⊕ B`, found `{}`",
                        sum_out.name, sum_out.ty
                    ),
                    format!("Annotate `{}` with sum type `A ⊕ B`", sum_out.name),
                ));
            }
        }
        LpvmGoal::UnpackInl { sum_in, out } => {
            check_unpack_sum(ctx, true, sum_in, out.as_ref(), defs, env, site, path_str);
        }
        LpvmGoal::UnpackInr { sum_in, out } => {
            check_unpack_sum(ctx, false, sum_in, out.as_ref(), defs, env, site, path_str);
        }
        LpvmGoal::PackInl { in_val, sum_out } => {
            check_pack_sum(
                ctx,
                true,
                in_val.as_ref(),
                sum_out,
                defs,
                env,
                site,
                path_str,
            );
        }
        LpvmGoal::PackInr { in_val, sum_out } => {
            check_pack_sum(
                ctx,
                false,
                in_val.as_ref(),
                sum_out,
                defs,
                env,
                site,
                path_str,
            );
        }
        LpvmGoal::PackPair {
            left,
            right,
            pair_out,
        } => match &pair_out.ty {
            PlainType::Tensor(lhs_ty, rhs_ty) => {
                if let Some(actual_l) = val_type(left, defs, env) {
                    if &actual_l != lhs_ty.as_ref() {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`pack_pair` left operand `{left}` has type `{actual_l}`, expected `{lhs_ty}` for `{}`",
                                pair_out.ty
                            ),
                            format!(
                                "Pass a value of type `{lhs_ty}` as the left operand of `pack_pair` or update `{}`'s type",
                                pair_out.name
                            ),
                        ));
                    }
                }
                if let Some(actual_r) = val_type(right, defs, env) {
                    if &actual_r != rhs_ty.as_ref() {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`pack_pair` right operand `{right}` has type `{actual_r}`, expected `{rhs_ty}` for `{}`",
                                pair_out.ty
                            ),
                            format!(
                                "Pass a value of type `{rhs_ty}` as the right operand of `pack_pair` or update `{}`'s type",
                                pair_out.name
                            ),
                        ));
                    }
                }
            }
            other => {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_pair` output `{}` must have tensor type `A ⊗ B`, found `{other}`",
                        pair_out.name
                    ),
                    format!(
                        "Change `{}`'s output type to a multiplicative pair `A ⊗ B`",
                        pair_out.name
                    ),
                ));
            }
        },
        LpvmGoal::UnpackPair {
            pair_in,
            left_out,
            right_out,
        } => {
            if let Some(in_ty) = reg_type(pair_in, defs, env) {
                match in_ty {
                    PlainType::Tensor(lhs_ty, rhs_ty) => {
                        if &left_out.ty != lhs_ty.as_ref() {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_pair` left output `{}` has type `{}`, expected `{lhs_ty}` from `{pair_in} : {in_ty}`",
                                    left_out.name, left_out.ty
                                ),
                                format!("Change `{}`'s type to `{lhs_ty}`", left_out.name),
                            ));
                        }
                        if &right_out.ty != rhs_ty.as_ref() {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_pair` right output `{}` has type `{}`, expected `{rhs_ty}` from `{pair_in} : {in_ty}`",
                                    right_out.name, right_out.ty
                                ),
                                format!("Change `{}`'s type to `{rhs_ty}`", right_out.name),
                            ));
                        }
                    }
                    other => {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`unpack_pair` expects input `{pair_in}` to have tensor type `A ⊗ B`, found `{other}`"
                            ),
                            format!(
                                "Pass a multiplicative pair (`A ⊗ B`) register to `unpack_pair` instead of `{pair_in}`"
                            ),
                        ));
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_unpack_sum(
    ctx: &mut VerifyCtx<'_>,
    is_left: bool,
    sum_in: &str,
    out: Option<&TypedReg>,
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    let op_name = if is_left { "unpack_inl" } else { "unpack_inr" };
    let side_name = if is_left { "left" } else { "right" };

    let Some(in_ty) = reg_type(sum_in, defs, env) else {
        return;
    };
    let PlainType::Sum(lhs, rhs) = in_ty else {
        ctx.emit(type_mismatch_diag(
            ctx,
            site,
            path_str,
            format!("`{op_name}` expects input `{sum_in}` to have sum type `A ⊕ B`, found `{in_ty}`"),
            format!("Pass a sum-typed register (`A ⊕ B`) to `{op_name}`"),
        ));
        return;
    };

    let summand = if is_left { lhs.as_ref() } else { rhs.as_ref() };
    if summand.is_unit_erased() {
        if let Some(reg) = out {
            if !reg.ty.is_unit_erased() {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`{op_name}` on `{sum_in} : {in_ty}` has unit-erased {side_name} summand `1` requiring 0 outputs (`out: None`), found output `{}`",
                        reg
                    ),
                    format!("Use unit-erased `{op_name}({sum_in} ; )` with `out: None`"),
                ));
            }
        }
    } else {
        match out {
            None => {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`{op_name}` on `{sum_in} : {in_ty}` requires 1 output of {side_name} summand type `{summand}`, found 0 outputs (`out: None`)"
                    ),
                    format!("Bind the unpacked payload register via `{op_name}({sum_in} ; v : {summand})`"),
                ));
            }
            Some(reg) if &reg.ty != summand => {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`{op_name}` output `{}` has type `{}`, expected {side_name} summand `{summand}` of `{in_ty}`",
                        reg.name, reg.ty
                    ),
                    format!("Change `{}`'s type annotation to `{summand}`", reg.name),
                ));
            }
            Some(_) => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_pack_sum(
    ctx: &mut VerifyCtx<'_>,
    is_left: bool,
    in_val: Option<&LpvmVal>,
    sum_out: &TypedReg,
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    let op_name = if is_left { "pack_inl" } else { "pack_inr" };
    let side_name = if is_left { "left" } else { "right" };

    let PlainType::Sum(lhs, rhs) = &sum_out.ty else {
        ctx.emit(type_mismatch_diag(
            ctx,
            site,
            path_str,
            format!(
                "`{op_name}` output `{}` must have sum type `A ⊕ B`, found `{}`",
                sum_out.name, sum_out.ty
            ),
            format!("Change `{}`'s type annotation to `A ⊕ B`", sum_out.name),
        ));
        return;
    };

    let summand = if is_left { lhs.as_ref() } else { rhs.as_ref() };
    if summand.is_unit_erased() {
        if let Some(v) = in_val {
            ctx.emit(arity_mismatch_diag(
                ctx,
                site,
                path_str,
                format!(
                    "`{op_name}` constructing `{}` has unit-erased {side_name} summand `1` requiring 0 inputs (`in_val: None`), found `{v}`",
                    sum_out.ty
                ),
                format!("Use unit-erased `{op_name}( ; {})` with `in_val: None`", sum_out),
            ));
        }
    } else {
        match in_val {
            None => {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`{op_name}` constructing `{}` requires 1 input of {side_name} summand type `{summand}`, found 0 inputs (`in_val: None`)",
                        sum_out.ty
                    ),
                    format!("Pass an operand of type `{summand}` to `{op_name}`"),
                ));
            }
            Some(v) => {
                if let Some(actual_ty) = val_type(v, defs, env) {
                    if &actual_ty != summand {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`{op_name}` operand `{v}` has type `{actual_ty}`, expected {side_name} summand `{summand}` of `{}`",
                                sum_out.ty
                            ),
                            format!(
                                "Pass a value of type `{summand}` to `{op_name}` or update `{}`'s sum type",
                                sum_out.name
                            ),
                        ));
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_scalar_cmp_operands(
    ctx: &mut VerifyCtx<'_>,
    op: CmpOp,
    lhs: &LpvmVal,
    rhs: &LpvmVal,
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    let lhs_ty = val_type(lhs, defs, env);
    let rhs_ty = val_type(rhs, defs, env);

    let mut both_scalar = true;
    for (label, val, opt_ty) in [("left", lhs, &lhs_ty), ("right", rhs, &rhs_ty)] {
        if let Some(ty) = opt_ty {
            if !matches!(
                ty,
                PlainType::Scalar(ScalarType::Int | ScalarType::Bool)
            ) {
                both_scalar = false;
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "Comparison `{op}` {label} operand `{val}` must be unrestricted scalar `Int` or `Bool`, found `{ty}`"
                    ),
                    format!(
                        "Extract an `Int` or `Bool` scalar via a capability-threading observer (`inspect_tag`, `len_buf`) before `{site}`"
                    ),
                ));
            }
        }
    }

    if both_scalar {
        if let (Some(lt), Some(rt)) = (lhs_ty, rhs_ty) {
            if lt != rt {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "Comparison `{op}` operands `{lhs}` (`{lt}`) and `{rhs}` (`{rt}`) have mismatched scalar types"
                    ),
                    format!(
                        "Compare matching scalar types (`Int` with `Int`, or `Bool` with `Bool`) in `{site}`"
                    ),
                ));
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_fixed_sig(
    ctx: &mut VerifyCtx<'_>,
    name: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    sig: &ProcSig,
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    if inputs.len() != sig.inputs.len() || outputs.len() != sig.outputs.len() {
        ctx.emit(arity_mismatch_diag(
            ctx,
            site,
            path_str,
            format!(
                "`{name}` expects ({} inputs ; {} outputs), found ({} inputs ; {} outputs)",
                sig.inputs.len(),
                sig.outputs.len(),
                inputs.len(),
                outputs.len()
            ),
            format!(
                "Match `{name}`'s erased signature `({} ; {})`",
                fmt_type_list(&sig.inputs),
                fmt_type_list(&sig.outputs)
            ),
        ));
        return;
    }

    for (idx, (val, expected)) in inputs.iter().zip(&sig.inputs).enumerate() {
        if let Some(actual) = val_type(val, defs, env) {
            if &actual != expected {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`{name}` input #{} (`{val}`) has type `{actual}`, expected `{expected}`",
                        idx + 1
                    ),
                    format!(
                        "Pass a value of type `{expected}` as argument #{} of `{name}`",
                        idx + 1
                    ),
                ));
            }
        }
    }

    for (idx, (reg, expected)) in outputs.iter().zip(&sig.outputs).enumerate() {
        if &reg.ty != expected {
            ctx.emit(type_mismatch_diag(
                ctx,
                site,
                path_str,
                format!(
                    "`{name}` output #{} (`{}`) is annotated as `{}`, expected `{expected}`",
                    idx + 1,
                    reg.name,
                    reg.ty
                ),
                format!(
                    "Change output register `{}`'s type annotation to `{expected}`",
                    reg.name
                ),
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_builtin_prim(
    ctx: &mut VerifyCtx<'_>,
    op: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    defs: &[RegDef],
    env: &HashMap<String, usize>,
    site: &str,
    path_str: &str,
) {
    let int_ty = PlainType::int();
    let bool_ty = PlainType::bool_ty();
    let buf_ty = PlainType::resource("Buf");
    let bytes_ty = frozen_bytes_type();

    match op {
        "const_int" | "copy_int" => {
            let sig = ProcSig {
                inputs: vec![int_ty.clone()],
                outputs: vec![int_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "const_bool" | "copy_bool" => {
            let sig = ProcSig {
                inputs: vec![bool_ty.clone()],
                outputs: vec![bool_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "const_bytes" | "compact_bytes" => {
            let sig = ProcSig {
                inputs: vec![bytes_ty.clone()],
                outputs: vec![bytes_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "len_bytes" => {
            let sig = ProcSig {
                inputs: vec![bytes_ty],
                outputs: vec![int_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "get_byte" => {
            let sig = ProcSig {
                inputs: vec![bytes_ty, int_ty.clone()],
                outputs: vec![int_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "eq_bytes" => {
            let sig = ProcSig {
                inputs: vec![bytes_ty.clone(), bytes_ty],
                outputs: vec![bool_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "slice_bytes" => {
            let sig = ProcSig {
                inputs: vec![bytes_ty.clone(), int_ty.clone(), int_ty],
                outputs: vec![bytes_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "append_bytes" => {
            let sig = ProcSig {
                inputs: vec![buf_ty.clone(), bytes_ty],
                outputs: vec![buf_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "add_int"
        | "sub_int"
        | "mul_int"
        | "div_int"
        | "wrapping_add_i64"
        | "wrapping_sub_i64"
        | "wrapping_mul_i64"
        | "bitand_i64"
        | "bitor_i64"
        | "bitxor_i64"
        | "shl_i64"
        | "lshr_i64"
        | "rotr_i64" => {
            let sig = ProcSig {
                inputs: vec![int_ty.clone(), int_ty.clone()],
                outputs: vec![int_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "alloc_buf" => {
            if inputs.len() > 1 || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`alloc_buf` expects (0 or 1 inputs ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Call `alloc_buf( ; b_0 : Buf)` or `alloc_buf(seed : Int ; b_0 : Buf)`".into(),
                ));
                return;
            }
            if let Some(seed) = inputs.first() {
                if let Some(actual) = val_type(seed, defs, env) {
                    if actual != int_ty {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!("`alloc_buf` seed `{seed}` has type `{actual}`, expected `Int`"),
                            "Pass an `Int` seed to `alloc_buf` or omit the seed argument".into(),
                        ));
                    }
                }
            }
            if outputs[0].ty != buf_ty {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`alloc_buf` output `{}` has type `{}`, expected `Buf`",
                        outputs[0].name, outputs[0].ty
                    ),
                    format!("Annotate `{}` with linear resource type `Buf`", outputs[0].name),
                ));
            }
        }
        "len_buf" => {
            let sig = ProcSig {
                inputs: vec![buf_ty.clone()],
                outputs: vec![int_ty, buf_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "get_buf" => {
            let sig = ProcSig {
                inputs: vec![buf_ty.clone(), int_ty.clone()],
                outputs: vec![int_ty, buf_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "set_buf" => {
            let sig = ProcSig {
                inputs: vec![buf_ty.clone(), int_ty.clone(), int_ty],
                outputs: vec![buf_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "append_int" => {
            let sig = ProcSig {
                inputs: vec![buf_ty.clone(), int_ty],
                outputs: vec![buf_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "freeze_buf" => {
            let sig = ProcSig {
                inputs: vec![buf_ty],
                outputs: vec![bytes_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "checksum_and_free" => {
            let sig = ProcSig {
                inputs: vec![buf_ty],
                outputs: vec![int_ty],
            };
            check_fixed_sig(ctx, op, inputs, outputs, &sig, defs, env, site, path_str);
        }
        "close_handle" => {
            if inputs.len() != 1 || outputs.len() > 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`close_handle` expects (1 input ; 0 or 1 outputs), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `close_handle(h_0 ; )` or `close_handle(h_0 ; r_0 : ClosedReceipt)`".into(),
                ));
                return;
            }
            if let Some(actual) = val_type(&inputs[0], defs, env) {
                if !is_handle_resource(&actual) {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`close_handle` input `{}` has type `{actual}`, expected `Handle` or `OpenHandle`",
                            inputs[0]
                        ),
                        "Pass a live `Handle` or `OpenHandle` register to `close_handle`".into(),
                    ));
                }
            }
            if let Some(out_reg) = outputs.first() {
                let receipt_ty = PlainType::resource("ClosedReceipt");
                if out_reg.ty != receipt_ty {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`close_handle` output `{}` has type `{}`, expected `ClosedReceipt`",
                            out_reg.name, out_reg.ty
                        ),
                        format!(
                            "Annotate `{}` as `ClosedReceipt` or use 0-output `close_handle({} ; )`",
                            out_reg.name, inputs[0]
                        ),
                    ));
                }
            }
        }
        "pack_nil" => {
            if !inputs.is_empty() || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_nil` expects (0 inputs ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `pack_nil( ; xs_0 : List(A))`".into(),
                ));
                return;
            }
            if list_elem_type(&outputs[0].ty).is_none() {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_nil` output `{}` must have type `List(A)`, found `{}`",
                        outputs[0].name, outputs[0].ty
                    ),
                    format!("Annotate `{}` with a list resource type `List(A)`", outputs[0].name),
                ));
            }
        }
        "len_list" => {
            if inputs.len() != 1 || outputs.len() != 2 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`len_list` expects (1 input ; 2 outputs), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use capability-threading `len_list(xs_0 ; n_0 : Int, xs_1 : List(A))` (`T05`)"
                        .into(),
                ));
                return;
            }
            if outputs[0].ty != int_ty {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`len_list` length output `{}` must have type `Int`, found `{}`",
                        outputs[0].name, outputs[0].ty
                    ),
                    format!("Annotate `{}` as `Int`", outputs[0].name),
                ));
            }
            if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                if list_elem_type(&in_ty).is_none() {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`len_list` input `{}` must have type `List(A)`, found `{in_ty}`",
                            inputs[0]
                        ),
                        "Pass a `List(A)` register to `len_list`".into(),
                    ));
                } else if outputs[1].ty != in_ty {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`len_list` threaded output `{}` has type `{}`, expected `{in_ty}`",
                            outputs[1].name, outputs[1].ty
                        ),
                        format!("Annotate `{}` as `{in_ty}`", outputs[1].name),
                    ));
                }
            }
        }
        "unpack_cons" => {
            if inputs.len() != 1 || outputs.len() != 2 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`unpack_cons` expects (1 input ; 2 outputs), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `unpack_cons(xs_0 ; h_0 : A, t_0 : List(A))`".into(),
                ));
                return;
            }
            if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                match list_elem_type(&in_ty) {
                    None => {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`unpack_cons` input `{}` must have type `List(A)`, found `{in_ty}`",
                                inputs[0]
                            ),
                            "Pass a `List(A)` register to `unpack_cons`".into(),
                        ));
                    }
                    Some(elem_ty) => {
                        if outputs[0].ty != elem_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_cons` head output `{}` has type `{}`, expected element type `{elem_ty}` of `{in_ty}`",
                                    outputs[0].name, outputs[0].ty
                                ),
                                format!("Change `{}`'s type annotation to `{elem_ty}`", outputs[0].name),
                            ));
                        }
                        if outputs[1].ty != in_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_cons` tail output `{}` has type `{}`, expected `{in_ty}`",
                                    outputs[1].name, outputs[1].ty
                                ),
                                format!("Change `{}`'s type annotation to `{in_ty}`", outputs[1].name),
                            ));
                        }
                    }
                }
            }
        }
        "pack_cons" => {
            if inputs.len() != 2 || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_cons` expects (2 inputs ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `pack_cons(h_0, t_0 ; xs_out : List(A))`".into(),
                ));
                return;
            }
            let out_ty = &outputs[0].ty;
            match list_elem_type(out_ty) {
                None => {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`pack_cons` output `{}` must have type `List(A)`, found `{out_ty}`",
                            outputs[0].name
                        ),
                        format!("Change `{}`'s type annotation to `List(A)`", outputs[0].name),
                    ));
                }
                Some(elem_ty) => {
                    if let Some(head_ty) = val_type(&inputs[0], defs, env) {
                        if head_ty != elem_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`pack_cons` head `{}` has type `{head_ty}`, expected `{elem_ty}` for `{out_ty}`",
                                    inputs[0]
                                ),
                                format!("Pass a head element of type `{elem_ty}` to `pack_cons`"),
                            ));
                        }
                    }
                    if let Some(tail_ty) = val_type(&inputs[1], defs, env) {
                        if &tail_ty != out_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`pack_cons` tail `{}` has type `{tail_ty}`, expected `{out_ty}`",
                                    inputs[1]
                                ),
                                format!("Pass a tail list of type `{out_ty}` to `pack_cons`"),
                            ));
                        }
                    }
                }
            }
        }
        "pack_zhere" => {
            if inputs.len() != 1 || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_zhere` expects (1 input ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `pack_zhere(t_0 ; z_out : ZipNth)`".into(),
                ));
                return;
            }
            let zip_ty = &outputs[0].ty;
            match zipper_elem_type(zip_ty) {
                None => {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`pack_zhere` output `{}` must have zipper type (`ZipNth` or `Zip(A)`), found `{zip_ty}`",
                            outputs[0].name
                        ),
                        format!("Annotate `{}` as `ZipNth` or `Zip(A)`", outputs[0].name),
                    ));
                }
                Some(elem_ty) => {
                    let expected_list = list_type_of(&elem_ty);
                    if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                        if in_ty != expected_list {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`pack_zhere` tail `{}` has type `{in_ty}`, expected `{expected_list}` for `{zip_ty}`",
                                    inputs[0]
                                ),
                                format!("Pass a tail list of type `{expected_list}` to `pack_zhere`"),
                            ));
                        }
                    }
                }
            }
        }
        "pack_znext" => {
            if inputs.len() != 2 || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`pack_znext` expects (2 inputs ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `pack_znext(h_0, z_sub ; z_out : ZipNth)`".into(),
                ));
                return;
            }
            let zip_ty = &outputs[0].ty;
            match zipper_elem_type(zip_ty) {
                None => {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`pack_znext` output `{}` must have zipper type (`ZipNth` or `Zip(A)`), found `{zip_ty}`",
                            outputs[0].name
                        ),
                        format!("Annotate `{}` as `ZipNth` or `Zip(A)`", outputs[0].name),
                    ));
                }
                Some(elem_ty) => {
                    if let Some(head_ty) = val_type(&inputs[0], defs, env) {
                        if head_ty != elem_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`pack_znext` head `{}` has type `{head_ty}`, expected `{elem_ty}` for `{zip_ty}`",
                                    inputs[0]
                                ),
                                format!("Pass a head element of type `{elem_ty}` to `pack_znext`"),
                            ));
                        }
                    }
                    if let Some(sub_ty) = val_type(&inputs[1], defs, env) {
                        if &sub_ty != zip_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`pack_znext` inner zipper `{}` has type `{sub_ty}`, expected `{zip_ty}`",
                                    inputs[1]
                                ),
                                format!("Pass a zipper of type `{zip_ty}` as argument 2 of `pack_znext`"),
                            ));
                        }
                    }
                }
            }
        }
        "unpack_zhere" => {
            if inputs.len() != 1 || outputs.len() != 1 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`unpack_zhere` expects (1 input ; 1 output), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `unpack_zhere(z_in ; t_0 : List(A))`".into(),
                ));
                return;
            }
            if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                match zipper_elem_type(&in_ty) {
                    None => {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`unpack_zhere` input `{}` must have zipper type (`ZipNth` or `Zip(A)`), found `{in_ty}`",
                                inputs[0]
                            ),
                            "Pass a zipper register to `unpack_zhere`".into(),
                        ));
                    }
                    Some(elem_ty) => {
                        let expected_list = list_type_of(&elem_ty);
                        if outputs[0].ty != expected_list {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_zhere` output `{}` has type `{}`, expected `{expected_list}`",
                                    outputs[0].name, outputs[0].ty
                                ),
                                format!("Change `{}`'s type annotation to `{expected_list}`", outputs[0].name),
                            ));
                        }
                    }
                }
            }
        }
        "unpack_znext" => {
            if inputs.len() != 1 || outputs.len() != 2 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`unpack_znext` expects (1 input ; 2 outputs), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use `unpack_znext(z_in ; h_0 : A, z_sub : ZipNth)`".into(),
                ));
                return;
            }
            if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                match zipper_elem_type(&in_ty) {
                    None => {
                        ctx.emit(type_mismatch_diag(
                            ctx,
                            site,
                            path_str,
                            format!(
                                "`unpack_znext` input `{}` must have zipper type (`ZipNth` or `Zip(A)`), found `{in_ty}`",
                                inputs[0]
                            ),
                            "Pass a zipper register to `unpack_znext`".into(),
                        ));
                    }
                    Some(elem_ty) => {
                        if outputs[0].ty != elem_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_znext` head output `{}` has type `{}`, expected `{elem_ty}`",
                                    outputs[0].name, outputs[0].ty
                                ),
                                format!("Change `{}`'s type annotation to `{elem_ty}`", outputs[0].name),
                            ));
                        }
                        if outputs[1].ty != in_ty {
                            ctx.emit(type_mismatch_diag(
                                ctx,
                                site,
                                path_str,
                                format!(
                                    "`unpack_znext` inner zipper output `{}` has type `{}`, expected `{in_ty}`",
                                    outputs[1].name, outputs[1].ty
                                ),
                                format!("Change `{}`'s type annotation to `{in_ty}`", outputs[1].name),
                            ));
                        }
                    }
                }
            }
        }
        "inspect_ztag" => {
            if inputs.len() != 1 || outputs.len() != 2 {
                ctx.emit(arity_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`inspect_ztag` expects (1 input ; 2 outputs), found ({} inputs ; {} outputs)",
                        inputs.len(),
                        outputs.len()
                    ),
                    "Use capability-threading `inspect_ztag(z_0 ; tag_0 : Int, z_1 : ZipNth)` (`T05`)"
                        .into(),
                ));
                return;
            }
            if outputs[0].ty != int_ty {
                ctx.emit(type_mismatch_diag(
                    ctx,
                    site,
                    path_str,
                    format!(
                        "`inspect_ztag` tag output `{}` must have type `Int`, found `{}`",
                        outputs[0].name, outputs[0].ty
                    ),
                    format!("Annotate `{}` as `Int`", outputs[0].name),
                ));
            }
            if let Some(in_ty) = val_type(&inputs[0], defs, env) {
                if zipper_elem_type(&in_ty).is_none() {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`inspect_ztag` input `{}` must have zipper type (`ZipNth` or `Zip(A)`), found `{in_ty}`",
                            inputs[0]
                        ),
                        "Pass a zipper register (`ZipNth` or `Zip(A)`) to `inspect_ztag`".into(),
                    ));
                } else if outputs[1].ty != in_ty {
                    ctx.emit(type_mismatch_diag(
                        ctx,
                        site,
                        path_str,
                        format!(
                            "`inspect_ztag` threaded output `{}` has type `{}`, expected `{in_ty}`",
                            outputs[1].name, outputs[1].ty
                        ),
                        format!("Annotate `{}` as `{in_ty}` (`T05`)", outputs[1].name),
                    ));
                }
            }
        }
        _ => {}
    }
}

fn reg_type<'a>(
    reg_name: &str,
    defs: &'a [RegDef],
    env: &HashMap<String, usize>,
) -> Option<&'a PlainType> {
    env.get(reg_name).map(|&idx| &defs[idx].ty)
}

fn val_type(val: &LpvmVal, defs: &[RegDef], env: &HashMap<String, usize>) -> Option<PlainType> {
    match val {
        LpvmVal::IntLit(_) => Some(PlainType::int()),
        LpvmVal::BoolLit(_) => Some(PlainType::bool_ty()),
        LpvmVal::Bytes(_) => Some(crate::prim::frozen_bytes_type()),
        LpvmVal::Reg(name) => reg_type(name, defs, env).cloned(),
    }
}

fn format_path(labels: &[String]) -> String {
    if labels.is_empty() {
        "root".into()
    } else {
        labels.join(" -> ")
    }
}

fn format_goal_site(goal: &LpvmGoal) -> String {
    format!("goal `{goal}`")
}

fn fmt_type_list(tys: &[PlainType]) -> String {
    tys.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn push_unique(diags: &mut Vec<Diagnostic>, diag: Diagnostic) {
    if !diags.contains(&diag) {
        diags.push(diag);
    }
}

fn unit_reg_diag(span: &Span, proc_name: &str, reg_name: &str, site: &str) -> Diagnostic {
    Diagnostic::new(
        E_LPVM_UNIT_REG,
        span.clone(),
        format!(
            "Register `{reg_name} : 1` at {site} in procedure `{proc_name}` has unit-erased type `1` (`Scalar(Unit)`), which is forbidden in `LPVM_L`."
        ),
    )
    .with_repairs([
        format!(
            "Erase `{reg_name} : 1` from `{proc_name}` (`1` lowers to 0 runtime registers via `lower_proc_signature`)"
        ),
        "for `1 ⊕ A` or `A ⊕ 1` unit arms, use unit-erased `pack_inl( ; out)` / `unpack_inl(in ; )` with `None`".into(),
    ])
}

fn redef_diag(
    span: &Span,
    proc_name: &str,
    reg_name: &str,
    site: &str,
    prev_site: &str,
    path_str: &str,
) -> Diagnostic {
    Diagnostic::new(
        E_LPVM_REDEF,
        span.clone(),
        format!(
            "Register `{reg_name}` is redefined at {site} along path `{path_str}` in procedure `{proc_name}` (already defined at {prev_site})."
        ),
    )
    .with_repairs([
        format!(
            "Rename the output register `{reg_name}` at {site} to a fresh clause-local register (e.g., `{reg_name}_next`)"
        ),
        "thread updated values through distinct register names along each root-to-leaf Horn clause path".into(),
    ])
}

fn unbound_reg_diag(
    span: &Span,
    proc_name: &str,
    reg_name: &str,
    site: &str,
    path_str: &str,
) -> Diagnostic {
    Diagnostic::new(
        E_LPVM_UNBOUND_REG,
        span.clone(),
        format!(
            "Unbound register `{reg_name}` read at {site} along path `{path_str}` in procedure `{proc_name}`."
        ),
    )
    .with_repairs([
        format!(
            "Define `{reg_name}` in `{proc_name}`'s head inputs or an earlier goal output along path `{path_str}` before {site}"
        ),
        format!(
            "check whether `{reg_name}` was defined only in a sibling `switch_cmp` branch"
        ),
    ])
}

fn type_mismatch_diag(
    ctx: &VerifyCtx<'_>,
    site: &str,
    path_str: &str,
    detail: String,
    primary_repair: String,
) -> Diagnostic {
    Diagnostic::new(
        E_LPVM_TYPE_MISMATCH,
        ctx.span.clone(),
        format!(
            "Type mismatch at {site} along path `{path_str}` in procedure `{}`: {detail}.",
            ctx.proc_name
        ),
    )
    .with_repairs([
        primary_repair,
        format!(
            "verify erased `LPVM_L` register types in `{}` match the target goal signature",
            ctx.proc_name
        ),
    ])
}

fn arity_mismatch_diag(
    ctx: &VerifyCtx<'_>,
    site: &str,
    path_str: &str,
    detail: String,
    primary_repair: String,
) -> Diagnostic {
    Diagnostic::new(
        E_LPVM_ARITY_MISMATCH,
        ctx.span.clone(),
        format!(
            "Arity mismatch at {site} along path `{path_str}` in procedure `{}`: {detail}.",
            ctx.proc_name
        ),
    )
    .with_repairs([
        primary_repair,
        "ensure `1`-typed inputs and outputs are erased consistently across callers and callees"
            .into(),
    ])
}
