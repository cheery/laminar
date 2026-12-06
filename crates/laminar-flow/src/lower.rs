//! Two-Tier `λ_F⁰ -> LPVM_L` Lowering & Defunctionalization (`specs/001-flow-to-lpvm.md` §3).
//!
//! 1. **Compile-time context framing (§3.1)**: Tracks `ρ : VarName ⇀ (LpvmVal, PlainType)`
//!    without runtime context tuples, erasing `1` (`Scalar(Unit)`) registers completely.
//! 2. **Tier-1 Static Split Lenses (§3.2)**: Lowers local borrows (`~x`, `fst`/`snd`,
//!    `lens`, `LetPairLens`, `CaseSumLens`) inline with zero heap closures and
//!    capability-threaded `inspect_tag` (`T05`).
//! 3. **Tier-2 Defunctionalized Zippers & Closures (§3.2, `POS-04`)**: Compiles
//!    lens-returning procedures `g(...) -> A / A'` into first-order `g_get` and `g_put`
//!    procedures over linear `Zip_<g>`, and owned-capture closures into first-order
//!    constructor and dispatch `LpvmProc`s.

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{
    CmpOp, Diagnostic, FlowType, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal,
    ParamType, PlainType, RetType, Span, TypedReg,
};

use crate::ast::{BinOp, FlowModule, ProcParam};
use crate::check::{
    typecheck_module, CheckedModule, ProcSig, TypedCallArg, TypedExpr, TypedExprKind,
    TypedFlowBody, TypedLens, TypedLensKind, TypedProc,
};

/// Typechecks and lowers a [`FlowModule`] into a deterministic first-order [`LpvmModule`].
pub fn compile_module(module: &FlowModule) -> Result<LpvmModule, Vec<Diagnostic>> {
    let checked = typecheck_module(module)?;
    Ok(lower_checked_module(&checked))
}

/// Lowers an already type-elaborated [`CheckedModule`] into [`LpvmModule`].
pub fn lower_checked_module(checked: &CheckedModule) -> LpvmModule {
    let mut builder = ModuleBuilder {
        sigs: &checked.sigs,
        out_procs: Vec::new(),
        id_helpers: BTreeMap::new(),
        closure_sites: Vec::new(),
        dynamic_lens_counter: 0,
    };

    for proc_decl in &checked.procs {
        builder.lower_proc(proc_decl);
    }

    builder.emit_closure_procs();
    builder.emit_id_helpers();

    LpvmModule {
        procs: builder.out_procs,
    }
}

/// Mechanically verifies all three `LPVM_L` well-formedness invariants (`specs/001` §2.2)
/// across every procedure in `module`:
/// 1. Zero `1`-typed (`is_unit_erased()`) registers.
/// 2. Clause-local single assignment and use-after-def along every root-to-leaf path.
/// 3. Exact syntactic use-count `1` for every linear (`is_linear()`) register on every path.
pub fn verify_lpvm_invariants(module: &LpvmModule) -> Result<(), String> {
    for proc_ir in &module.procs {
        verify_proc_invariants(proc_ir)?;
    }
    Ok(())
}

fn verify_proc_invariants(proc_ir: &LpvmProc) -> Result<(), String> {
    let mut init_defs: BTreeMap<String, PlainType> = BTreeMap::new();
    let mut init_uses: BTreeMap<String, usize> = BTreeMap::new();

    for inp in &proc_ir.inputs {
        if inp.ty.is_unit_erased() {
            return Err(format!(
                "proc `{}` has unit-erased input register `{}`",
                proc_ir.name, inp.name
            ));
        }
        if init_defs.insert(inp.name.clone(), inp.ty.clone()).is_some() {
            return Err(format!(
                "proc `{}` has duplicate input register `{}`",
                proc_ir.name, inp.name
            ));
        }
        init_uses.insert(inp.name.clone(), 0);
    }

    for out in &proc_ir.outputs {
        if out.ty.is_unit_erased() {
            return Err(format!(
                "proc `{}` has unit-erased output register `{}`",
                proc_ir.name, out.name
            ));
        }
    }

    verify_body_paths(
        &proc_ir.name,
        &proc_ir.body,
        &proc_ir.outputs,
        init_defs,
        init_uses,
    )
}

fn verify_body_paths(
    proc_name: &str,
    body: &LpvmBody,
    head_outputs: &[TypedReg],
    mut defs: BTreeMap<String, PlainType>,
    mut uses: BTreeMap<String, usize>,
) -> Result<(), String> {
    for goal in &body.goals {
        for r in goal.input_regs() {
            if !defs.contains_key(r) {
                return Err(format!(
                    "proc `{}` uses undefined register `{}` in goal `{}`",
                    proc_name, r, goal
                ));
            }
            *uses.get_mut(r).expect("defined reg") += 1;
        }
        for def in goal.defined_regs() {
            if def.ty.is_unit_erased() {
                return Err(format!(
                    "proc `{}` defines unit-erased register `{}` in goal `{}`",
                    proc_name, def.name, goal
                ));
            }
            if defs.insert(def.name.clone(), def.ty.clone()).is_some() {
                return Err(format!(
                    "proc `{}` violates single-assignment by redefining `{}` in goal `{}`",
                    proc_name, def.name, goal
                ));
            }
            uses.insert(def.name.clone(), 0);
        }
    }

    match &body.end {
        LpvmEnd::Done => {
            for out in head_outputs {
                match defs.get(&out.name) {
                    None => {
                        return Err(format!(
                            "proc `{}` head output `{}` is undefined on leaf path",
                            proc_name, out.name
                        ));
                    }
                    Some(def_ty) if def_ty != &out.ty => {
                        return Err(format!(
                            "proc `{}` head output `{}` has type `{}`, defined as `{}`",
                            proc_name, out.name, out.ty, def_ty
                        ));
                    }
                    Some(_) => {
                        *uses.get_mut(&out.name).expect("defined reg") += 1;
                    }
                }
            }

            for (reg_name, reg_ty) in &defs {
                if reg_ty.is_linear() {
                    let count = uses.get(reg_name).copied().unwrap_or(0);
                    if count != 1 {
                        return Err(format!(
                            "proc `{}` linear register `{}: {}` has use-count {} (expected 1)",
                            proc_name, reg_name, reg_ty, count
                        ));
                    }
                }
            }
            Ok(())
        }
        LpvmEnd::SwitchCmp {
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            for val in [lhs, rhs] {
                if let Some(r) = val.as_reg() {
                    match defs.get(r) {
                        None => {
                            return Err(format!(
                                "proc `{}` switch_cmp reads undefined register `{}`",
                                proc_name, r
                            ));
                        }
                        Some(ty) if ty.is_linear() => {
                            return Err(format!(
                                "proc `{}` switch_cmp reads linear register `{}: {}` directly",
                                proc_name, r, ty
                            ));
                        }
                        Some(_) => {
                            *uses.get_mut(r).expect("defined reg") += 1;
                        }
                    }
                }
            }
            verify_body_paths(
                proc_name,
                on_true,
                head_outputs,
                defs.clone(),
                uses.clone(),
            )?;
            verify_body_paths(proc_name, on_false, head_outputs, defs, uses)
        }
    }
}

#[derive(Clone, Debug)]
enum Operand {
    Unit,
    Val(LpvmVal, PlainType),
}

impl Operand {
    fn as_lpvm_val(&self) -> Option<LpvmVal> {
        match self {
            Self::Unit => None,
            Self::Val(v, _) => Some(v.clone()),
        }
    }
}

type Env = BTreeMap<String, (LpvmVal, PlainType)>;

#[derive(Clone, Debug, Default)]
struct RegGen {
    stems: BTreeMap<String, usize>,
}

impl RegGen {
    fn fresh_name(&mut self, raw_stem: &str) -> String {
        let stem = sanitize_ident(raw_stem);
        let idx = self.stems.entry(stem.clone()).or_insert(0);
        let name = format!("{}_{}", stem, *idx);
        *idx += 1;
        name
    }

    fn fresh_reg(&mut self, raw_stem: &str, ty: PlainType) -> TypedReg {
        debug_assert!(!ty.is_unit_erased(), "cannot allocate 1-typed register");
        TypedReg::new(self.fresh_name(raw_stem), ty)
    }

    fn sync_max(&mut self, other: &Self) {
        for (k, v) in &other.stems {
            let entry = self.stems.entry(k.clone()).or_insert(0);
            if *v > *entry {
                *entry = *v;
            }
        }
    }
}

#[derive(Clone, Debug)]
struct ClosureSiteRecord {
    site_id: usize,
    fn_ty: PlainType,
    captures: Vec<(String, PlainType)>,
    param_name: String,
    param_ty: ParamType,
    ret_ty: PlainType,
    body: TypedExpr,
    span: Span,
}

struct ModuleBuilder<'a> {
    #[allow(dead_code)]
    sigs: &'a BTreeMap<String, ProcSig>,
    out_procs: Vec<LpvmProc>,
    id_helpers: BTreeMap<String, (String, PlainType)>,
    closure_sites: Vec<ClosureSiteRecord>,
    dynamic_lens_counter: usize,
}

#[derive(Clone, Debug)]
enum ExitTail {
    Leaf {
        goals: Vec<LpvmGoal>,
        results: Vec<Operand>,
    },
    Branch {
        goals: Vec<LpvmGoal>,
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
        on_true: Box<ExitTail>,
        on_false: Box<ExitTail>,
    },
}

#[derive(Clone, Debug)]
enum PutCont {
    Var {
        name: String,
        after_ty: PlainType,
    },
    Fst {
        saved_right: Operand,
        right_ty: PlainType,
        after_left_ty: PlainType,
        inner: Box<PutCont>,
    },
    Snd {
        saved_left: Operand,
        left_ty: PlainType,
        after_right_ty: PlainType,
        inner: Box<PutCont>,
    },
    LensLit {
        saved_mid_env: Env,
        put_var: String,
        put_ty: PlainType,
        put_body: TypedExpr,
    },
    CallLens {
        callee: String,
        zipper_reg: TypedReg,
        after_focus_ty: PlainType,
        sub_lenses: Vec<(String, PlainType, PutCont)>,
    },
    LetPairLens {
        left: String,
        left_after: PlainType,
        right: String,
        right_after: PlainType,
        saved_outer_left: Option<(LpvmVal, PlainType)>,
        saved_outer_right: Option<(LpvmVal, PlainType)>,
        body_cont: Box<PutCont>,
        scrutinee_cont: Box<PutCont>,
    },
    DynamicZipper {
        put_callee: String,
        raw_zip_op: Operand,
        raw_zip_ty: PlainType,
        after_focus_ty: PlainType,
        written_vars_list: Vec<(String, PlainType)>,
    },
}

impl PutCont {
    fn written_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::Var { name, .. } => {
                out.insert(name.clone());
            }
            Self::Fst { inner, .. } | Self::Snd { inner, .. } => inner.written_vars(out),
            Self::LensLit {
                put_var, put_body, ..
            } => {
                let mut bound = BTreeSet::new();
                bound.insert(put_var.clone());
                collect_assigned_vars_expr(put_body, &bound, out);
            }
            Self::CallLens { sub_lenses, .. } => {
                for (_, _, sub) in sub_lenses {
                    sub.written_vars(out);
                }
            }
            Self::LetPairLens { scrutinee_cont, .. } => {
                scrutinee_cont.written_vars(out);
            }
            Self::DynamicZipper {
                written_vars_list, ..
            } => {
                for (v, _) in written_vars_list {
                    out.insert(v.clone());
                }
            }
        }
    }

    fn extract_captures(&self, out: &mut Vec<(Operand, PlainType)>) {
        match self {
            Self::Var { .. } => {}
            Self::Fst {
                saved_right,
                right_ty,
                inner,
                ..
            } => {
                if !right_ty.is_unit_erased() {
                    out.push((saved_right.clone(), right_ty.clone()));
                }
                inner.extract_captures(out);
            }
            Self::Snd {
                saved_left,
                left_ty,
                inner,
                ..
            } => {
                if !left_ty.is_unit_erased() {
                    out.push((saved_left.clone(), left_ty.clone()));
                }
                inner.extract_captures(out);
            }
            Self::LensLit {
                saved_mid_env,
                put_var,
                put_body,
                ..
            } => {
                let needed = needed_mid_vars_for_put(saved_mid_env, put_var, put_body);
                for (v, ty) in needed {
                    let (val, _) = &saved_mid_env[&v];
                    out.push((Operand::Val(val.clone(), ty.clone()), ty));
                }
            }
            Self::CallLens {
                zipper_reg,
                sub_lenses,
                ..
            } => {
                out.push((
                    Operand::Val(LpvmVal::reg(zipper_reg.name.clone()), zipper_reg.ty.clone()),
                    zipper_reg.ty.clone(),
                ));
                for (_, _, sub) in sub_lenses {
                    sub.extract_captures(out);
                }
            }
            Self::LetPairLens {
                body_cont,
                scrutinee_cont,
                ..
            } => {
                body_cont.extract_captures(out);
                scrutinee_cont.extract_captures(out);
            }
            Self::DynamicZipper {
                raw_zip_op,
                raw_zip_ty,
                ..
            } => {
                if !raw_zip_ty.is_unit_erased() {
                    out.push((raw_zip_op.clone(), raw_zip_ty.clone()));
                }
            }
        }
    }

    fn rehydrate(&self, cursor: &mut std::vec::IntoIter<Operand>) -> Self {
        match self {
            Self::Var { name, after_ty } => Self::Var {
                name: name.clone(),
                after_ty: after_ty.clone(),
            },
            Self::Fst {
                right_ty,
                after_left_ty,
                inner,
                ..
            } => {
                let saved_right = if right_ty.is_unit_erased() {
                    Operand::Unit
                } else {
                    cursor.next().expect("rehydrate Fst right")
                };
                Self::Fst {
                    saved_right,
                    right_ty: right_ty.clone(),
                    after_left_ty: after_left_ty.clone(),
                    inner: Box::new(inner.rehydrate(cursor)),
                }
            }
            Self::Snd {
                left_ty,
                after_right_ty,
                inner,
                ..
            } => {
                let saved_left = if left_ty.is_unit_erased() {
                    Operand::Unit
                } else {
                    cursor.next().expect("rehydrate Snd left")
                };
                Self::Snd {
                    saved_left,
                    left_ty: left_ty.clone(),
                    after_right_ty: after_right_ty.clone(),
                    inner: Box::new(inner.rehydrate(cursor)),
                }
            }
            Self::LensLit {
                saved_mid_env,
                put_var,
                put_ty,
                put_body,
            } => {
                let needed = needed_mid_vars_for_put(saved_mid_env, put_var, put_body);
                let mut new_mid = Env::new();
                for (v, ty) in needed {
                    let op = cursor.next().expect("rehydrate LensLit capture");
                    let val = op.as_lpvm_val().expect("non-unit mid var");
                    new_mid.insert(v, (val, ty));
                }
                Self::LensLit {
                    saved_mid_env: new_mid,
                    put_var: put_var.clone(),
                    put_ty: put_ty.clone(),
                    put_body: put_body.clone(),
                }
            }
            Self::CallLens {
                callee,
                zipper_reg,
                after_focus_ty,
                sub_lenses,
            } => {
                let z_op = cursor.next().expect("rehydrate CallLens zipper");
                let z_name = match z_op {
                    Operand::Val(LpvmVal::Reg(r), _) => r,
                    _ => unreachable!("zipper capture is always a register"),
                };
                let new_subs = sub_lenses
                    .iter()
                    .map(|(stem, ty, sub)| (stem.clone(), ty.clone(), sub.rehydrate(cursor)))
                    .collect();
                Self::CallLens {
                    callee: callee.clone(),
                    zipper_reg: TypedReg::new(z_name, zipper_reg.ty.clone()),
                    after_focus_ty: after_focus_ty.clone(),
                    sub_lenses: new_subs,
                }
            }
            Self::LetPairLens {
                left,
                left_after,
                right,
                right_after,
                body_cont,
                scrutinee_cont,
                ..
            } => Self::LetPairLens {
                left: left.clone(),
                left_after: left_after.clone(),
                right: right.clone(),
                right_after: right_after.clone(),
                saved_outer_left: None,
                saved_outer_right: None,
                body_cont: Box::new(body_cont.rehydrate(cursor)),
                scrutinee_cont: Box::new(scrutinee_cont.rehydrate(cursor)),
            },
            Self::DynamicZipper {
                put_callee,
                raw_zip_ty,
                after_focus_ty,
                written_vars_list,
                ..
            } => {
                let raw_zip_op = if raw_zip_ty.is_unit_erased() {
                    Operand::Unit
                } else {
                    cursor.next().expect("rehydrate DynamicZipper")
                };
                Self::DynamicZipper {
                    put_callee: put_callee.clone(),
                    raw_zip_op,
                    raw_zip_ty: raw_zip_ty.clone(),
                    after_focus_ty: after_focus_ty.clone(),
                    written_vars_list: written_vars_list.clone(),
                }
            }
        }
    }
}

struct ProcLowerer<'m, 'a> {
    module: &'m mut ModuleBuilder<'a>,
    proc_name: String,
    reg_gen: RegGen,
    branch_counter: usize,
}

impl<'a> ModuleBuilder<'a> {
    fn register_id_helper(&mut self, ty: &PlainType) -> String {
        let key = ty.to_string();
        if let Some((name, _)) = self.id_helpers.get(&key) {
            return name.clone();
        }
        let helper_name = format!("_id_{}", sanitize_ident(&key));
        self.id_helpers
            .insert(key, (helper_name.clone(), ty.clone()));
        helper_name
    }

    fn emit_id_helpers(&mut self) {
        for (_, (helper_name, ty)) in std::mem::take(&mut self.id_helpers) {
            let reg = TypedReg::new("v_0", ty);
            self.out_procs.push(LpvmProc::new(
                helper_name,
                vec![reg.clone()],
                vec![reg],
                LpvmBody::done(vec![]),
            ));
        }
    }

    fn lower_proc(&mut self, proc_decl: &TypedProc) {
        match (&proc_decl.ret, &proc_decl.body) {
            (RetType::Plain(ret_ty), TypedFlowBody::Plain(body_expr)) => {
                let mut pl = ProcLowerer {
                    module: self,
                    proc_name: proc_decl.name.clone(),
                    reg_gen: RegGen::default(),
                    branch_counter: 0,
                };
                let mut inputs = Vec::new();
                let mut env = Env::new();
                let mut residual_vars = Vec::new();

                for p in &proc_decl.params {
                    let flow = p.ty.as_flow();
                    if !flow.before.is_unit_erased() {
                        let reg = pl.reg_gen.fresh_reg(&p.name, flow.before.clone());
                        env.insert(
                            p.name.clone(),
                            (LpvmVal::reg(reg.name.clone()), flow.before),
                        );
                        inputs.push(reg);
                    }
                    if !flow.after.is_unit_erased() {
                        residual_vars.push((p.name.clone(), flow.after));
                    }
                }

                let mut out_stems = Vec::new();
                let mut out_types = Vec::new();
                if !ret_ty.is_unit_erased() {
                    out_stems.push("out".to_string());
                    out_types.push(ret_ty.clone());
                }
                for (p_name, res_ty) in &residual_vars {
                    out_stems.push(format!("{}_out", p_name));
                    out_types.push(res_ty.clone());
                }

                let tail = pl.lower_tail_expr(
                    body_expr,
                    env,
                    !ret_ty.is_unit_erased(),
                    &residual_vars,
                );
                let (outputs, body) = pl.finalize_exit_tail(tail, &out_stems, &out_types);
                let proc_ir = LpvmProc::new(proc_decl.name.clone(), inputs, outputs, body)
                    .with_span(proc_decl.span.clone());
                self.out_procs.push(proc_ir);
            }
            (RetType::Flow(ret_flow), TypedFlowBody::Lens(body_lens)) => {
                self.lower_lens_proc(
                    &proc_decl.name,
                    &proc_decl.params,
                    ret_flow,
                    body_lens,
                    &proc_decl.span,
                );
            }
            _ => unreachable!("typechecker verified body/ret parity"),
        }
    }

    fn lower_lens_proc(
        &mut self,
        name: &str,
        params: &[ProcParam],
        ret_flow: &FlowType,
        body_lens: &TypedLens,
        span: &Span,
    ) {
        let zip_nominal = PlainType::resource(format!("Zip_{}", name));
        let mut get_pl = ProcLowerer {
            module: self,
            proc_name: format!("{}_get", name),
            reg_gen: RegGen::default(),
            branch_counter: 0,
        };

        let mut get_inputs = Vec::new();
        let mut get_env = Env::new();
        let mut needed_after = Vec::new();

        for p in params {
            let flow = p.ty.as_flow();
            if !flow.before.is_unit_erased() {
                let reg = get_pl.reg_gen.fresh_reg(&p.name, flow.before.clone());
                get_env.insert(
                    p.name.clone(),
                    (LpvmVal::reg(reg.name.clone()), flow.before),
                );
                get_inputs.push(reg);
            }
            if !flow.after.is_unit_erased() {
                needed_after.push((p.name.clone(), flow.after));
            }
        }

        let reified = get_pl.reify_lens(body_lens, get_env, &needed_after);
        let raw_zip_ty = reified.raw_zip_ty.clone();
        let fold_op = format!("fold_Zip_{}", name);

        let wrapped_get_tail = map_exit_tail_leaves(
            reified.get_tail,
            &mut get_pl.reg_gen,
            |goals, results, rg| {
                let mut new_results = Vec::new();
                let mut iter = results.into_iter();
                if !ret_flow.before.is_unit_erased() {
                    new_results.push(iter.next().expect("focus result"));
                }
                let raw_inputs = if raw_zip_ty.is_unit_erased() {
                    Vec::new()
                } else {
                    let raw_op = iter.next().expect("raw zip result");
                    vec![raw_op.as_lpvm_val().expect("non-unit raw zip")]
                };
                let z_reg = rg.fresh_reg("z_out", zip_nominal.clone());
                goals.push(LpvmGoal::PrimOp {
                    op: fold_op.clone(),
                    inputs: raw_inputs,
                    outputs: vec![z_reg.clone()],
                });
                new_results.push(Operand::Val(
                    LpvmVal::reg(z_reg.name),
                    zip_nominal.clone(),
                ));
                new_results
            },
        );

        let mut get_stems = Vec::new();
        let mut get_types = Vec::new();
        if !ret_flow.before.is_unit_erased() {
            get_stems.push("focus".to_string());
            get_types.push(ret_flow.before.clone());
        }
        get_stems.push("z_out".to_string());
        get_types.push(zip_nominal.clone());

        let (get_outputs, get_body) =
            get_pl.finalize_exit_tail(wrapped_get_tail, &get_stems, &get_types);
        let get_proc = LpvmProc::new(format!("{}_get", name), get_inputs, get_outputs, get_body)
            .with_span(span.clone());

        let mut put_pl = ProcLowerer {
            module: self,
            proc_name: format!("{}_put", name),
            reg_gen: RegGen::default(),
            branch_counter: 0,
        };
        let z_in_reg = put_pl.reg_gen.fresh_reg("z_in", zip_nominal);
        let mut put_inputs = vec![z_in_reg.clone()];
        let focus_new_op = if ret_flow.after.is_unit_erased() {
            Operand::Unit
        } else {
            let f_reg = put_pl.reg_gen.fresh_reg("focus_new", ret_flow.after.clone());
            put_inputs.push(f_reg.clone());
            Operand::Val(LpvmVal::reg(f_reg.name), ret_flow.after.clone())
        };

        let mut unfold_goals = Vec::new();
        let raw_zip_op = if raw_zip_ty.is_unit_erased() {
            unfold_goals.push(LpvmGoal::PrimOp {
                op: format!("unfold_Zip_{}", name),
                inputs: vec![LpvmVal::reg(z_in_reg.name)],
                outputs: Vec::new(),
            });
            Operand::Unit
        } else {
            let raw_reg = put_pl.reg_gen.fresh_reg("z_raw", raw_zip_ty.clone());
            unfold_goals.push(LpvmGoal::PrimOp {
                op: format!("unfold_Zip_{}", name),
                inputs: vec![LpvmVal::reg(z_in_reg.name)],
                outputs: vec![raw_reg.clone()],
            });
            Operand::Val(LpvmVal::reg(raw_reg.name), raw_zip_ty)
        };

        let inner_put_tail = put_pl.build_reified_put(&reified.put_plan, raw_zip_op, focus_new_op);
        let full_put_tail = prepend_goals_to_tail(unfold_goals, inner_put_tail);

        let put_stems: Vec<String> = needed_after
            .iter()
            .map(|(p_name, _)| format!("{}_out", p_name))
            .collect();
        let put_types: Vec<PlainType> = needed_after.into_iter().map(|(_, t)| t).collect();

        let (put_outputs, put_body) =
            put_pl.finalize_exit_tail(full_put_tail, &put_stems, &put_types);
        let put_proc = LpvmProc::new(format!("{}_put", name), put_inputs, put_outputs, put_body)
            .with_span(span.clone());

        self.out_procs.push(get_proc);
        self.out_procs.push(put_proc);
    }

    fn closure_dispatch_name(param_ty: &ParamType, ret_ty: &PlainType) -> String {
        let sig_key = format!("{}_{}", param_ty, ret_ty);
        format!("apply_clos_{}", sanitize_ident(&sig_key))
    }

    fn emit_closure_procs(&mut self) {
        // Note: lowering a closure body might itself contain nested closures!
        // Loop until `self.closure_sites` is drained completely.
        let mut groups: BTreeMap<String, Vec<ClosureSiteRecord>> = BTreeMap::new();

        while !self.closure_sites.is_empty() {
            let sites = std::mem::take(&mut self.closure_sites);
            for site in sites {
                let worker_name = format!("clos_{}_body", site.site_id);
                let mut pl = ProcLowerer {
                    module: self,
                    proc_name: worker_name.clone(),
                    reg_gen: RegGen::default(),
                    branch_counter: 0,
                };

                let mut inputs = Vec::new();
                let mut env = Env::new();
                for (cap_name, cap_ty) in &site.captures {
                    let reg = pl.reg_gen.fresh_reg(cap_name, cap_ty.clone());
                    env.insert(
                        cap_name.clone(),
                        (LpvmVal::reg(reg.name.clone()), cap_ty.clone()),
                    );
                    inputs.push(reg);
                }

                let mut residual_vars = Vec::new();
                let p_flow = site.param_ty.as_flow();
                if !p_flow.before.is_unit_erased() {
                    let reg = pl.reg_gen.fresh_reg(&site.param_name, p_flow.before.clone());
                    env.insert(
                        site.param_name.clone(),
                        (LpvmVal::reg(reg.name.clone()), p_flow.before),
                    );
                    inputs.push(reg);
                }
                if !p_flow.after.is_unit_erased() {
                    residual_vars.push((site.param_name.clone(), p_flow.after));
                }

                let mut out_stems = Vec::new();
                let mut out_types = Vec::new();
                if !site.ret_ty.is_unit_erased() {
                    out_stems.push("out".to_string());
                    out_types.push(site.ret_ty.clone());
                }
                for (pn, rty) in &residual_vars {
                    out_stems.push(format!("{}_out", pn));
                    out_types.push(rty.clone());
                }

                let tail = pl.lower_tail_expr(
                    &site.body,
                    env,
                    !site.ret_ty.is_unit_erased(),
                    &residual_vars,
                );
                let (outputs, body) = pl.finalize_exit_tail(tail, &out_stems, &out_types);
                self.out_procs.push(
                    LpvmProc::new(worker_name, inputs, outputs, body).with_span(site.span.clone()),
                );

                let disp_name = Self::closure_dispatch_name(&site.param_ty, &site.ret_ty);
                groups.entry(disp_name).or_default().push(site);
            }
        }

        for (disp_name, group) in groups {
            let first = &group[0];
            let mut rg = RegGen::default();
            let clos_in = rg.fresh_reg("clos", first.fn_ty.clone());
            let mut disp_inputs = vec![clos_in.clone()];

            let p_flow = first.param_ty.as_flow();
            let param_in_reg = if p_flow.before.is_unit_erased() {
                None
            } else {
                let r = rg.fresh_reg("arg", p_flow.before);
                disp_inputs.push(r.clone());
                Some(r)
            };

            let mut disp_outputs = Vec::new();
            if !first.ret_ty.is_unit_erased() {
                disp_outputs.push(rg.fresh_reg("out", first.ret_ty.clone()));
            }
            if !p_flow.after.is_unit_erased() {
                disp_outputs.push(rg.fresh_reg("arg_out", p_flow.after));
            }

            let body = build_closure_dispatch_tree(
                &group,
                0,
                &clos_in,
                param_in_reg.as_ref(),
                &disp_outputs,
                &mut rg,
            );
            self.out_procs
                .push(LpvmProc::new(disp_name, disp_inputs, disp_outputs, body));
        }
    }
}

fn build_closure_dispatch_tree(
    group: &[ClosureSiteRecord],
    idx: usize,
    clos_reg: &TypedReg,
    param_in: Option<&TypedReg>,
    disp_outputs: &[TypedReg],
    rg: &mut RegGen,
) -> LpvmBody {
    let site = &group[idx];
    if idx + 1 == group.len() {
        let mut cap_regs = Vec::with_capacity(site.captures.len());
        let mut call_inputs = Vec::new();
        for (cap_name, cap_ty) in &site.captures {
            let r = rg.fresh_reg(cap_name, cap_ty.clone());
            call_inputs.push(LpvmVal::reg(r.name.clone()));
            cap_regs.push(r);
        }
        if let Some(p_reg) = param_in {
            call_inputs.push(LpvmVal::reg(p_reg.name.clone()));
        }
        return LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: format!("unpack_clos_{}", site.site_id),
                inputs: vec![LpvmVal::reg(clos_reg.name.clone())],
                outputs: cap_regs,
            },
            LpvmGoal::Call {
                callee: format!("clos_{}_body", site.site_id),
                inputs: call_inputs,
                outputs: disp_outputs.to_vec(),
            },
        ]);
    }

    let tag_reg = rg.fresh_reg("tag", PlainType::int());
    let clos_next = rg.fresh_reg("clos", clos_reg.ty.clone());

    let mut cap_regs = Vec::with_capacity(site.captures.len());
    let mut call_inputs = Vec::new();
    for (cap_name, cap_ty) in &site.captures {
        let r = rg.fresh_reg(cap_name, cap_ty.clone());
        call_inputs.push(LpvmVal::reg(r.name.clone()));
        cap_regs.push(r);
    }
    if let Some(p_reg) = param_in {
        call_inputs.push(LpvmVal::reg(p_reg.name.clone()));
    }

    let on_true = LpvmBody::done(vec![
        LpvmGoal::PrimOp {
            op: format!("unpack_clos_{}", site.site_id),
            inputs: vec![LpvmVal::reg(clos_next.name.clone())],
            outputs: cap_regs,
        },
        LpvmGoal::Call {
            callee: format!("clos_{}_body", site.site_id),
            inputs: call_inputs,
            outputs: disp_outputs.to_vec(),
        },
    ]);

    let on_false =
        build_closure_dispatch_tree(group, idx + 1, &clos_next, param_in, disp_outputs, rg);

    LpvmBody::switch_cmp(
        vec![LpvmGoal::PrimOp {
            op: "inspect_clos_tag".to_string(),
            inputs: vec![LpvmVal::reg(clos_reg.name.clone())],
            outputs: vec![tag_reg.clone(), clos_next],
        }],
        CmpOp::Eq,
        LpvmVal::reg(tag_reg.name),
        LpvmVal::IntLit(site.site_id as i64),
        on_true,
        on_false,
    )
}

#[derive(Clone, Debug)]
enum ReifiedPutPlan {
    Var {
        name: String,
        after_ty: PlainType,
        saved_vars: Vec<(String, PlainType)>,
        needed_after: Vec<(String, PlainType)>,
    },
    Proj {
        is_fst: bool,
        sibling_ty: PlainType,
        focus_after_ty: PlainType,
        inner_zip_ty: PlainType,
        inner_plan: Box<ReifiedPutPlan>,
    },
    LensLit {
        saved_vars: Vec<(String, PlainType)>,
        put_var: String,
        put_ty: PlainType,
        put_body: Box<TypedExpr>,
        needed_after: Vec<(String, PlainType)>,
    },
    CallLens {
        callee: String,
        zip_ty: PlainType,
        after_focus_ty: PlainType,
        saved_frame_vars: Vec<(String, PlainType)>,
        capture_tys: Vec<PlainType>,
        sub_lenses: Vec<(String, PlainType, PutCont)>,
        needed_after: Vec<(String, PlainType)>,
    },
    LetPairLens {
        left_after: PlainType,
        right_after: PlainType,
        scrut_zip_ty: PlainType,
        body_zip_ty: PlainType,
        scrut_plan: Box<ReifiedPutPlan>,
        body_plan: Box<ReifiedPutPlan>,
    },
    IfLens {
        then_zip_ty: PlainType,
        else_zip_ty: PlainType,
        then_plan: Box<ReifiedPutPlan>,
        else_plan: Box<ReifiedPutPlan>,
    },
}

struct ReifiedLens {
    raw_zip_ty: PlainType,
    get_tail: ExitTail,
    put_plan: ReifiedPutPlan,
}

impl<'m, 'a> ProcLowerer<'m, 'a> {
    fn with_branch_reg_gen<T>(
        &mut self,
        base_rg: &RegGen,
        f: impl FnOnce(&mut Self) -> T,
    ) -> (T, RegGen) {
        let prev = std::mem::replace(&mut self.reg_gen, base_rg.clone());
        let out = f(self);
        let branch_rg = std::mem::replace(&mut self.reg_gen, prev);
        (out, branch_rg)
    }

    fn ensure_reg_name(
        &mut self,
        op: Operand,
        goals: &mut Vec<LpvmGoal>,
        stem: &str,
    ) -> String {
        match op {
            Operand::Val(LpvmVal::Reg(name), _) => name,
            Operand::Val(imm, ty) => {
                let reg = self.reg_gen.fresh_reg(stem, ty.clone());
                let id_callee = self.module.register_id_helper(&ty);
                goals.push(LpvmGoal::Call {
                    callee: id_callee,
                    inputs: vec![imm],
                    outputs: vec![reg.clone()],
                });
                reg.name
            }
            Operand::Unit => unreachable!("unit-erased operand has no register"),
        }
    }

    fn lower_cond_guard(
        &mut self,
        cond: &TypedExpr,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
    ) -> (CmpOp, LpvmVal, LpvmVal) {
        if let TypedExprKind::BinOp {
            op, lhs, rhs, ..
        } = &cond.kind
        {
            if let Some(cmp_op) = op.as_cmp_op() {
                let l_op = self.lower_expr(lhs, env, goals, None);
                let r_op = self.lower_expr(rhs, env, goals, None);
                return (
                    cmp_op,
                    l_op.as_lpvm_val().expect("scalar lhs"),
                    r_op.as_lpvm_val().expect("scalar rhs"),
                );
            }
        }
        let c_op = self.lower_expr(cond, env, goals, Some("cond"));
        (
            CmpOp::Eq,
            c_op.as_lpvm_val().expect("bool cond"),
            LpvmVal::BoolLit(true),
        )
    }

    fn lower_tail_expr(
        &mut self,
        expr: &TypedExpr,
        mut env: Env,
        include_expr_result: bool,
        residual_vars: &[(String, PlainType)],
    ) -> ExitTail {
        match &expr.kind {
            TypedExprKind::Let { name, value, body } => {
                let mut goals = Vec::new();
                let hint = if name != "_" { Some(name.as_str()) } else { None };
                let val_op = self.lower_expr(value, &mut env, &mut goals, hint);
                if name != "_" {
                    bind_env(&mut env, name, val_op);
                }
                let inner_tail =
                    self.lower_tail_expr(body, env, include_expr_result, residual_vars);
                prepend_goals_to_tail(goals, inner_tail)
            }

            TypedExprKind::LetPair {
                left,
                left_ty,
                right,
                right_ty,
                value,
                body,
            } => {
                let mut goals = Vec::new();
                let val_op = self.lower_expr(value, &mut env, &mut goals, Some("p"));
                let pair_reg = self.ensure_reg_name(val_op, &mut goals, "p");
                let l_reg = self.reg_gen.fresh_reg(
                    if left != "_" { left } else { "fst" },
                    left_ty.clone(),
                );
                let r_reg = self.reg_gen.fresh_reg(
                    if right != "_" { right } else { "snd" },
                    right_ty.clone(),
                );
                goals.push(LpvmGoal::UnpackPair {
                    pair_in: pair_reg,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });
                if left != "_" {
                    env.insert(left.clone(), (LpvmVal::reg(l_reg.name), left_ty.clone()));
                }
                if right != "_" {
                    env.insert(right.clone(), (LpvmVal::reg(r_reg.name), right_ty.clone()));
                }
                let inner_tail =
                    self.lower_tail_expr(body, env, include_expr_result, residual_vars);
                prepend_goals_to_tail(goals, inner_tail)
            }

            TypedExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                let mut goals = Vec::new();
                let (cmp_op, lhs_val, rhs_val) = self.lower_cond_guard(cond, &mut env, &mut goals);
                let base_rg = self.reg_gen.clone();

                let then_env = env.clone();
                let (then_tail, then_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    pl.lower_tail_expr(then_br, then_env, include_expr_result, residual_vars)
                });
                let (else_tail, else_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    pl.lower_tail_expr(else_br, env, include_expr_result, residual_vars)
                });
                self.reg_gen.sync_max(&then_rg);
                self.reg_gen.sync_max(&else_rg);

                ExitTail::Branch {
                    goals,
                    op: cmp_op,
                    lhs: lhs_val,
                    rhs: rhs_val,
                    on_true: Box::new(then_tail),
                    on_false: Box::new(else_tail),
                }
            }

            TypedExprKind::CaseSum {
                scrutinee,
                left_var,
                left_ty,
                left_br,
                right_var,
                right_ty,
                right_br,
            } => {
                let mut goals = Vec::new();
                let scrut_stem = expr_stem(scrutinee).unwrap_or("sum");
                let scrut_op = self.lower_expr(scrutinee, &mut env, &mut goals, Some(scrut_stem));
                let sum_in_name = self.ensure_reg_name(scrut_op, &mut goals, scrut_stem);
                let tag_reg = self.reg_gen.fresh_reg("tag", PlainType::int());
                let sum_mid_reg = self.reg_gen.fresh_reg(scrut_stem, scrutinee.ty.clone());
                goals.push(LpvmGoal::InspectTag {
                    sum_in: sum_in_name,
                    tag_out: tag_reg.clone(),
                    sum_out: sum_mid_reg.clone(),
                });

                let base_rg = self.reg_gen.clone();
                let left_env_init = env.clone();
                let sum_mid_l = sum_mid_reg.name.clone();
                let (left_tail, left_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut l_env = left_env_init;
                    let mut l_unpack = Vec::new();
                    if left_ty.is_unit_erased() {
                        l_unpack.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: None,
                        });
                    } else {
                        let lr = pl.reg_gen.fresh_reg(
                            if left_var != "_" { left_var } else { "inl" },
                            left_ty.clone(),
                        );
                        l_unpack.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: Some(lr.clone()),
                        });
                        if left_var != "_" {
                            l_env.insert(
                                left_var.clone(),
                                (LpvmVal::reg(lr.name), left_ty.clone()),
                            );
                        }
                    }
                    prepend_goals_to_tail(
                        l_unpack,
                        pl.lower_tail_expr(left_br, l_env, include_expr_result, residual_vars),
                    )
                });

                let sum_mid_r = sum_mid_reg.name;
                let (right_tail, right_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut r_env = env;
                    let mut r_unpack = Vec::new();
                    if right_ty.is_unit_erased() {
                        r_unpack.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: None,
                        });
                    } else {
                        let rr = pl.reg_gen.fresh_reg(
                            if right_var != "_" { right_var } else { "inr" },
                            right_ty.clone(),
                        );
                        r_unpack.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: Some(rr.clone()),
                        });
                        if right_var != "_" {
                            r_env.insert(
                                right_var.clone(),
                                (LpvmVal::reg(rr.name), right_ty.clone()),
                            );
                        }
                    }
                    prepend_goals_to_tail(
                        r_unpack,
                        pl.lower_tail_expr(right_br, r_env, include_expr_result, residual_vars),
                    )
                });

                self.reg_gen.sync_max(&left_rg);
                self.reg_gen.sync_max(&right_rg);

                ExitTail::Branch {
                    goals,
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg(tag_reg.name),
                    rhs: LpvmVal::IntLit(0),
                    on_true: Box::new(left_tail),
                    on_false: Box::new(right_tail),
                }
            }

            TypedExprKind::CaseSumLens {
                scrutinee,
                left_var,
                left_before,
                left_after,
                left_br,
                right_var,
                right_before,
                right_after,
                right_br,
                sum_after,
            } => {
                let mut goals = Vec::new();
                let scrut_stem = lens_stem(scrutinee).unwrap_or("sum");
                let (scrut_focus, scrut_cont) =
                    self.emit_tier1_get(scrutinee, &mut env, &mut goals);
                let sum_in_name = self.ensure_reg_name(scrut_focus, &mut goals, scrut_stem);
                let tag_reg = self.reg_gen.fresh_reg("tag", PlainType::int());
                let sum_mid_reg =
                    self.reg_gen.fresh_reg(scrut_stem, scrutinee.flow.before.clone());
                goals.push(LpvmGoal::InspectTag {
                    sum_in: sum_in_name,
                    tag_out: tag_reg.clone(),
                    sum_out: sum_mid_reg.clone(),
                });

                let base_rg = self.reg_gen.clone();
                let left_env_init = env.clone();
                let scrut_cont_l = scrut_cont.clone();
                let sum_mid_l = sum_mid_reg.name.clone();

                let (left_leaf, left_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut l_env = left_env_init;
                    let mut l_goals = Vec::new();
                    let saved_outer_l = if left_before.is_unit_erased() {
                        l_goals.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: None,
                        });
                        l_env.remove(left_var)
                    } else {
                        let lr = pl.reg_gen.fresh_reg(left_var, left_before.clone());
                        l_goals.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: Some(lr.clone()),
                        });
                        l_env.insert(
                            left_var.clone(),
                            (LpvmVal::reg(lr.name), left_before.clone()),
                        )
                    };
                    let l_res = pl.lower_expr(
                        left_br,
                        &mut l_env,
                        &mut l_goals,
                        if include_expr_result { Some("out") } else { None },
                    );
                    let inl_val = if left_after.is_unit_erased() {
                        None
                    } else {
                        Some(l_env.remove(left_var).expect("live focus after left_br").0)
                    };
                    restore_env(&mut l_env, left_var, saved_outer_l);
                    let packed_l = pl.reg_gen.fresh_reg(scrut_stem, sum_after.clone());
                    l_goals.push(LpvmGoal::PackInl {
                        in_val: inl_val,
                        sum_out: packed_l.clone(),
                    });
                    pl.emit_tier1_put(
                        scrut_cont_l,
                        Operand::Val(LpvmVal::reg(packed_l.name), sum_after.clone()),
                        &mut l_env,
                        &mut l_goals,
                    );
                    let results =
                        collect_leaf_results(include_expr_result, l_res, &l_env, residual_vars);
                    ExitTail::Leaf {
                        goals: l_goals,
                        results,
                    }
                });

                let sum_mid_r = sum_mid_reg.name;
                let (right_leaf, right_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut r_env = env;
                    let mut r_goals = Vec::new();
                    let saved_outer_r = if right_before.is_unit_erased() {
                        r_goals.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: None,
                        });
                        r_env.remove(right_var)
                    } else {
                        let rr = pl.reg_gen.fresh_reg(right_var, right_before.clone());
                        r_goals.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: Some(rr.clone()),
                        });
                        r_env.insert(
                            right_var.clone(),
                            (LpvmVal::reg(rr.name), right_before.clone()),
                        )
                    };
                    let r_res = pl.lower_expr(
                        right_br,
                        &mut r_env,
                        &mut r_goals,
                        if include_expr_result { Some("out") } else { None },
                    );
                    let inr_val = if right_after.is_unit_erased() {
                        None
                    } else {
                        Some(
                            r_env
                                .remove(right_var)
                                .expect("live focus after right_br")
                                .0,
                        )
                    };
                    restore_env(&mut r_env, right_var, saved_outer_r);
                    let packed_r = pl.reg_gen.fresh_reg(scrut_stem, sum_after.clone());
                    r_goals.push(LpvmGoal::PackInr {
                        in_val: inr_val,
                        sum_out: packed_r.clone(),
                    });
                    pl.emit_tier1_put(
                        scrut_cont,
                        Operand::Val(LpvmVal::reg(packed_r.name), sum_after.clone()),
                        &mut r_env,
                        &mut r_goals,
                    );
                    let results =
                        collect_leaf_results(include_expr_result, r_res, &r_env, residual_vars);
                    ExitTail::Leaf {
                        goals: r_goals,
                        results,
                    }
                });

                self.reg_gen.sync_max(&left_rg);
                self.reg_gen.sync_max(&right_rg);

                ExitTail::Branch {
                    goals,
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg(tag_reg.name),
                    rhs: LpvmVal::IntLit(0),
                    on_true: Box::new(left_leaf),
                    on_false: Box::new(right_leaf),
                }
            }

            _ => {
                let mut goals = Vec::new();
                let res = self.lower_expr(
                    expr,
                    &mut env,
                    &mut goals,
                    if include_expr_result { Some("out") } else { None },
                );
                let results =
                    collect_leaf_results(include_expr_result, res, &env, residual_vars);
                ExitTail::Leaf { goals, results }
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &TypedExpr,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
        hint: Option<&str>,
    ) -> Operand {
        match &expr.kind {
            TypedExprKind::Unit => Operand::Unit,
            TypedExprKind::Int(v) => Operand::Val(LpvmVal::IntLit(*v), PlainType::int()),
            TypedExprKind::Bool(b) => Operand::Val(LpvmVal::BoolLit(*b), PlainType::bool_ty()),
            TypedExprKind::Bytes(bytes) => {
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("bytes"), expr.ty.clone());
                goals.push(LpvmGoal::PrimOp {
                    op: "const_bytes".to_string(),
                    inputs: vec![LpvmVal::Bytes(bytes.clone())],
                    outputs: vec![out_reg.clone()],
                });
                Operand::Val(LpvmVal::reg(out_reg.name), expr.ty.clone())
            }

            TypedExprKind::Var { name, consumed } => {
                if expr.ty.is_unit_erased() {
                    if *consumed {
                        env.remove(name);
                    }
                    return Operand::Unit;
                }
                let (val, ty) = if *consumed {
                    env.remove(name).expect("live linear var in env")
                } else {
                    env.get(name).expect("live unrestricted var in env").clone()
                };
                Operand::Val(val, ty)
            }

            TypedExprKind::BinOp {
                op,
                lhs,
                rhs,
                operand_ty,
            } => {
                let l_op = self.lower_expr(lhs, env, goals, None);
                let r_op = self.lower_expr(rhs, env, goals, None);
                let prim_name = prim_op_name(*op, operand_ty);
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("t"), expr.ty.clone());
                goals.push(LpvmGoal::PrimOp {
                    op: prim_name.to_string(),
                    inputs: vec![
                        l_op.as_lpvm_val().expect("scalar lhs"),
                        r_op.as_lpvm_val().expect("scalar rhs"),
                    ],
                    outputs: vec![out_reg.clone()],
                });
                Operand::Val(LpvmVal::reg(out_reg.name), expr.ty.clone())
            }

            TypedExprKind::Assign { target, value } => {
                // `specs/001` §3.2: evaluate `value -> v_b` FIRST, then `target.emit_get`,
                // then `target.emit_put(v_b)`, yielding `v_old`!
                let v_new = self.lower_expr(value, env, goals, lens_stem(target));
                let (v_old, cont) = self.emit_tier1_get(target, env, goals);
                self.emit_tier1_put(cont, v_new, env, goals);
                v_old
            }

            TypedExprKind::Call {
                callee,
                args,
                sig_params,
            } => {
                let mut call_inputs = Vec::new();
                let mut lens_conts: Vec<(String, PlainType, PutCont)> = Vec::new();

                for (param, arg) in sig_params.iter().zip(args.iter()) {
                    match (param, arg) {
                        (ParamType::Value(pty), TypedCallArg::Val(ve)) => {
                            let v_op = self.lower_expr(ve, env, goals, None);
                            if !pty.is_unit_erased() {
                                call_inputs.push(v_op.as_lpvm_val().expect("non-unit val arg"));
                            }
                        }
                        (ParamType::Flow(ft), TypedCallArg::Lens(le)) => {
                            let stem = lens_stem(le).unwrap_or("res").to_string();
                            let (focus_op, cont) = self.emit_tier1_get(le, env, goals);
                            if !ft.before.is_unit_erased() {
                                call_inputs
                                    .push(focus_op.as_lpvm_val().expect("non-unit lens focus"));
                            }
                            lens_conts.push((stem, ft.after.clone(), cont));
                        }
                        _ => unreachable!("typechecker matched param/arg kinds"),
                    }
                }

                let mut call_outputs = Vec::new();
                let ret_reg = if expr.ty.is_unit_erased() {
                    None
                } else {
                    let r = self
                        .reg_gen
                        .fresh_reg(hint.unwrap_or("out"), expr.ty.clone());
                    call_outputs.push(r.clone());
                    Some(r)
                };

                let mut res_regs = Vec::with_capacity(lens_conts.len());
                for (stem, after_ty, _) in &lens_conts {
                    if after_ty.is_unit_erased() {
                        res_regs.push(Operand::Unit);
                    } else {
                        let r = self.reg_gen.fresh_reg(stem, after_ty.clone());
                        call_outputs.push(r.clone());
                        res_regs.push(Operand::Val(LpvmVal::reg(r.name), after_ty.clone()));
                    }
                }

                goals.push(LpvmGoal::Call {
                    callee: callee.clone(),
                    inputs: call_inputs,
                    outputs: call_outputs,
                });

                for ((_, _, cont), res_op) in lens_conts.into_iter().zip(res_regs) {
                    self.emit_tier1_put(cont, res_op, env, goals);
                }

                match ret_reg {
                    Some(r) => Operand::Val(LpvmVal::reg(r.name), expr.ty.clone()),
                    None => Operand::Unit,
                }
            }

            TypedExprKind::Let { name, value, body } => {
                let val_hint = if name != "_" { Some(name.as_str()) } else { None };
                let val_op = self.lower_expr(value, env, goals, val_hint);
                let saved = if name != "_" {
                    bind_env(env, name, val_op)
                } else {
                    None
                };
                let res = self.lower_expr(body, env, goals, hint);
                if name != "_" {
                    restore_env(env, name, saved);
                }
                res
            }

            TypedExprKind::LetPair {
                left,
                left_ty,
                right,
                right_ty,
                value,
                body,
            } => {
                let val_op = self.lower_expr(value, env, goals, Some("p"));
                let pair_reg = self.ensure_reg_name(val_op, goals, "p");
                let l_reg = self.reg_gen.fresh_reg(
                    if left != "_" { left } else { "fst" },
                    left_ty.clone(),
                );
                let r_reg = self.reg_gen.fresh_reg(
                    if right != "_" { right } else { "snd" },
                    right_ty.clone(),
                );
                goals.push(LpvmGoal::UnpackPair {
                    pair_in: pair_reg,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });

                let saved_l = if left != "_" {
                    env.insert(left.clone(), (LpvmVal::reg(l_reg.name), left_ty.clone()))
                } else {
                    None
                };
                let saved_r = if right != "_" {
                    env.insert(right.clone(), (LpvmVal::reg(r_reg.name), right_ty.clone()))
                } else {
                    None
                };

                let res = self.lower_expr(body, env, goals, hint);
                if left != "_" {
                    restore_env(env, left, saved_l);
                }
                if right != "_" {
                    restore_env(env, right, saved_r);
                }
                res
            }

            TypedExprKind::LetPairLens {
                left,
                left_before,
                left_after,
                right,
                right_before,
                right_after,
                scrutinee,
                body,
            } => {
                let scrut_stem = lens_stem(scrutinee).unwrap_or("pair");
                let (focus_op, scrut_cont) = self.emit_tier1_get(scrutinee, env, goals);
                let pair_in = self.ensure_reg_name(focus_op, goals, scrut_stem);
                let l_reg = self.reg_gen.fresh_reg(left, left_before.clone());
                let r_reg = self.reg_gen.fresh_reg(right, right_before.clone());
                goals.push(LpvmGoal::UnpackPair {
                    pair_in,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });

                let saved_l =
                    env.insert(left.clone(), (LpvmVal::reg(l_reg.name), left_before.clone()));
                let saved_r = env.insert(
                    right.clone(),
                    (LpvmVal::reg(r_reg.name), right_before.clone()),
                );

                let res = self.lower_expr(body, env, goals, hint);

                let l_after_val = env.remove(left).expect("live focus left after body").0;
                let r_after_val = env.remove(right).expect("live focus right after body").0;
                restore_env(env, left, saved_l);
                restore_env(env, right, saved_r);

                let pair_after_ty = PlainType::tensor(left_after.clone(), right_after.clone());
                let pair_out = self.reg_gen.fresh_reg(scrut_stem, pair_after_ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: l_after_val,
                    right: r_after_val,
                    pair_out: pair_out.clone(),
                });
                self.emit_tier1_put(
                    scrut_cont,
                    Operand::Val(LpvmVal::reg(pair_out.name), pair_after_ty),
                    env,
                    goals,
                );
                res
            }

            TypedExprKind::Pair(lhs, rhs) => {
                let l_op = self.lower_expr(lhs, env, goals, None);
                let r_op = self.lower_expr(rhs, env, goals, None);
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("p"), expr.ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: l_op.as_lpvm_val().expect("non-unit pair lhs"),
                    right: r_op.as_lpvm_val().expect("non-unit pair rhs"),
                    pair_out: out_reg.clone(),
                });
                Operand::Val(LpvmVal::reg(out_reg.name), expr.ty.clone())
            }

            TypedExprKind::Inl { val, sum_ty } => {
                let v_op = self.lower_expr(val, env, goals, None);
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("sum"), sum_ty.clone());
                goals.push(LpvmGoal::PackInl {
                    in_val: v_op.as_lpvm_val(),
                    sum_out: out_reg.clone(),
                });
                Operand::Val(LpvmVal::reg(out_reg.name), sum_ty.clone())
            }

            TypedExprKind::Inr { val, sum_ty } => {
                let v_op = self.lower_expr(val, env, goals, None);
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("sum"), sum_ty.clone());
                goals.push(LpvmGoal::PackInr {
                    in_val: v_op.as_lpvm_val(),
                    sum_out: out_reg.clone(),
                });
                Operand::Val(LpvmVal::reg(out_reg.name), sum_ty.clone())
            }

            // Non-tail branching (`If`, `CaseSum`, `CaseSumLens`): extract framed branch helper
            // procedure (`specs/001` §3.1) so untouched outer variables remain framed in `env`!
            TypedExprKind::If { .. }
            | TypedExprKind::CaseSum { .. }
            | TypedExprKind::CaseSumLens { .. } => {
                self.lower_non_tail_branch(expr, env, goals, hint)
            }

            TypedExprKind::Closure {
                site_id,
                captures,
                param_name,
                param_ty,
                ret_ty,
                body,
            } => {
                let mut cap_inputs = Vec::with_capacity(captures.len());
                for (cap_name, cap_ty) in captures {
                    let (val, _) = if cap_ty.is_linear() {
                        env.remove(cap_name).expect("live linear capture in env")
                    } else {
                        env.get(cap_name)
                            .expect("live unrestricted capture in env")
                            .clone()
                    };
                    cap_inputs.push(val);
                }

                let clos_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("clos"), expr.ty.clone());
                goals.push(LpvmGoal::PrimOp {
                    op: format!("pack_clos_{}", site_id),
                    inputs: cap_inputs,
                    outputs: vec![clos_reg.clone()],
                });

                self.module.closure_sites.push(ClosureSiteRecord {
                    site_id: *site_id,
                    fn_ty: expr.ty.clone(),
                    captures: captures.clone(),
                    param_name: param_name.clone(),
                    param_ty: param_ty.clone(),
                    ret_ty: ret_ty.clone(),
                    body: (**body).clone(),
                    span: expr.span.clone(),
                });

                Operand::Val(LpvmVal::reg(clos_reg.name), expr.ty.clone())
            }

            TypedExprKind::ApplyClosure {
                func,
                is_shared_fn,
                param_ty,
                ret_ty,
                arg,
            } => {
                let func_op = self.lower_expr(func, env, goals, Some("clos"));
                let clos_val = if *is_shared_fn {
                    let fn_ty = PlainType::func(
                        vec![param_ty.clone()],
                        RetType::Plain(ret_ty.clone()),
                    );
                    let unshared_reg = self.reg_gen.fresh_reg("clos", fn_ty);
                    goals.push(LpvmGoal::PrimOp {
                        op: "unshare_clos".to_string(),
                        inputs: vec![func_op.as_lpvm_val().expect("shared fn val")],
                        outputs: vec![unshared_reg.clone()],
                    });
                    LpvmVal::reg(unshared_reg.name)
                } else {
                    func_op.as_lpvm_val().expect("fn val")
                };

                let mut call_inputs = vec![clos_val];
                let mut lens_cont: Option<(String, PlainType, PutCont)> = None;

                match (param_ty, arg.as_ref()) {
                    (ParamType::Value(pty), TypedCallArg::Val(ve)) => {
                        let a_op = self.lower_expr(ve, env, goals, None);
                        if !pty.is_unit_erased() {
                            call_inputs.push(a_op.as_lpvm_val().expect("non-unit clos arg"));
                        }
                    }
                    (ParamType::Flow(ft), TypedCallArg::Lens(le)) => {
                        let stem = lens_stem(le).unwrap_or("res").to_string();
                        let (focus_op, cont) = self.emit_tier1_get(le, env, goals);
                        if !ft.before.is_unit_erased() {
                            call_inputs.push(focus_op.as_lpvm_val().expect("non-unit lens focus"));
                        }
                        lens_cont = Some((stem, ft.after.clone(), cont));
                    }
                    _ => unreachable!("typechecker matched closure arg"),
                }

                let mut call_outputs = Vec::new();
                let out_reg = if ret_ty.is_unit_erased() {
                    None
                } else {
                    let r = self
                        .reg_gen
                        .fresh_reg(hint.unwrap_or("out"), ret_ty.clone());
                    call_outputs.push(r.clone());
                    Some(r)
                };

                let res_op = match &lens_cont {
                    Some((stem, after_ty, _)) if !after_ty.is_unit_erased() => {
                        let r = self.reg_gen.fresh_reg(stem, after_ty.clone());
                        call_outputs.push(r.clone());
                        Operand::Val(LpvmVal::reg(r.name), after_ty.clone())
                    }
                    _ => Operand::Unit,
                };

                let disp_callee = ModuleBuilder::closure_dispatch_name(param_ty, ret_ty);
                goals.push(LpvmGoal::Call {
                    callee: disp_callee,
                    inputs: call_inputs,
                    outputs: call_outputs,
                });

                if let Some((_, _, cont)) = lens_cont {
                    self.emit_tier1_put(cont, res_op, env, goals);
                }

                match out_reg {
                    Some(r) => Operand::Val(LpvmVal::reg(r.name), ret_ty.clone()),
                    None => Operand::Unit,
                }
            }

            TypedExprKind::PromoteShared(inner) => {
                let inner_op = self.lower_expr(inner, env, goals, None);
                let inputs = inner_op.as_lpvm_val().into_iter().collect();
                let out_reg = self
                    .reg_gen
                    .fresh_reg(hint.unwrap_or("shared"), expr.ty.clone());
                goals.push(LpvmGoal::PrimOp {
                    op: "promote_shared".to_string(),
                    inputs,
                    outputs: vec![out_reg.clone()],
                });
                Operand::Val(LpvmVal::reg(out_reg.name), expr.ty.clone())
            }
        }
    }

    fn lower_non_tail_branch(
        &mut self,
        expr: &TypedExpr,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
        hint: Option<&str>,
    ) -> Operand {
        let mut referenced = BTreeSet::new();
        let mut assigned = BTreeSet::new();
        collect_used_vars_expr(expr, &BTreeSet::new(), &mut referenced);
        collect_assigned_vars_expr(expr, &BTreeSet::new(), &mut assigned);

        let helper_id = self.branch_counter;
        self.branch_counter += 1;
        let helper_name = format!("{}_branch_{}", self.proc_name, helper_id);

        let mut helper_pl = ProcLowerer {
            module: self.module,
            proc_name: helper_name.clone(),
            reg_gen: RegGen::default(),
            branch_counter: 0,
        };

        let mut helper_inputs = Vec::new();
        let mut helper_env = Env::new();
        let mut call_inputs = Vec::new();
        let mut passed_vars = BTreeSet::new();

        // Pass only referenced outer variables; untouched variables stay framed in `env`!
        let current_keys: Vec<String> = env.keys().cloned().collect();
        for v in current_keys {
            if !referenced.contains(&v) {
                continue;
            }
            let (val, ty) = if env[&v].1.is_linear() {
                env.remove(&v).expect("live linear var")
            } else {
                env.get(&v).expect("live unrestricted var").clone()
            };
            let in_reg = helper_pl.reg_gen.fresh_reg(&v, ty.clone());
            helper_env.insert(v.clone(), (LpvmVal::reg(in_reg.name.clone()), ty));
            helper_inputs.push(in_reg);
            call_inputs.push(val);
            passed_vars.insert(v);
        }

        // Determine variables that must be returned as updated residuals from `helper_name`.
        let mut residual_vars = Vec::new();
        for (v, after_ty) in &expr.post_live {
            if after_ty.is_unit_erased() {
                continue;
            }
            let was_passed = passed_vars.contains(v);
            let was_live_in_caller = env.contains_key(v) || was_passed;
            if (was_passed && (after_ty.is_linear() || assigned.contains(v)))
                || (!was_live_in_caller && referenced.contains(v))
            {
                residual_vars.push((v.clone(), after_ty.clone()));
            }
        }

        let has_val_out = !expr.ty.is_unit_erased();
        let mut out_stems = Vec::new();
        let mut out_types = Vec::new();
        if has_val_out {
            out_stems.push("out".to_string());
            out_types.push(expr.ty.clone());
        }
        for (v, rty) in &residual_vars {
            out_stems.push(format!("{}_out", v));
            out_types.push(rty.clone());
        }

        let tail = helper_pl.lower_tail_expr(expr, helper_env, has_val_out, &residual_vars);
        let (helper_outputs, helper_body) =
            helper_pl.finalize_exit_tail(tail, &out_stems, &out_types);
        let helper_proc =
            LpvmProc::new(helper_name.clone(), helper_inputs, helper_outputs, helper_body)
                .with_span(expr.span.clone());
        helper_pl.module.out_procs.push(helper_proc);

        let mut call_outputs = Vec::new();
        let val_reg = if has_val_out {
            let r = self
                .reg_gen
                .fresh_reg(hint.unwrap_or("out"), expr.ty.clone());
            call_outputs.push(r.clone());
            Some(r)
        } else {
            None
        };

        let mut updated_bindings = Vec::with_capacity(residual_vars.len());
        for (v, rty) in residual_vars {
            let r = self.reg_gen.fresh_reg(&v, rty.clone());
            call_outputs.push(r.clone());
            updated_bindings.push((v, r.name, rty));
        }

        goals.push(LpvmGoal::Call {
            callee: helper_name,
            inputs: call_inputs,
            outputs: call_outputs,
        });

        for (v, r_name, rty) in updated_bindings {
            env.insert(v, (LpvmVal::reg(r_name), rty));
        }

        match val_reg {
            Some(r) => Operand::Val(LpvmVal::reg(r.name), expr.ty.clone()),
            None => Operand::Unit,
        }
    }

    fn emit_tier1_get(
        &mut self,
        lens: &TypedLens,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
    ) -> (Operand, PutCont) {
        match &lens.kind {
            TypedLensKind::Var { name, resurrected } => {
                let focus = if *resurrected || lens.flow.before.is_unit_erased() {
                    Operand::Unit
                } else if lens.flow.before.is_linear() {
                    let (v, ty) = env.remove(name).expect("live linear var for ~x");
                    Operand::Val(v, ty)
                } else {
                    let (v, ty) = env.get(name).expect("live unrestricted var for ~x").clone();
                    Operand::Val(v, ty)
                };
                (
                    focus,
                    PutCont::Var {
                        name: name.clone(),
                        after_ty: lens.flow.after.clone(),
                    },
                )
            }

            TypedLensKind::Fst { inner, right_ty } => {
                let stem = lens_stem(inner).unwrap_or("p");
                let (pair_op, inner_cont) = self.emit_tier1_get(inner, env, goals);
                let pair_in = self.ensure_reg_name(pair_op, goals, stem);
                let l_reg = self.reg_gen.fresh_reg("fst", lens.flow.before.clone());
                let r_reg = self.reg_gen.fresh_reg("snd", right_ty.clone());
                goals.push(LpvmGoal::UnpackPair {
                    pair_in,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });
                (
                    Operand::Val(LpvmVal::reg(l_reg.name), lens.flow.before.clone()),
                    PutCont::Fst {
                        saved_right: Operand::Val(LpvmVal::reg(r_reg.name), right_ty.clone()),
                        right_ty: right_ty.clone(),
                        after_left_ty: lens.flow.after.clone(),
                        inner: Box::new(inner_cont),
                    },
                )
            }

            TypedLensKind::Snd { inner, left_ty } => {
                let stem = lens_stem(inner).unwrap_or("p");
                let (pair_op, inner_cont) = self.emit_tier1_get(inner, env, goals);
                let pair_in = self.ensure_reg_name(pair_op, goals, stem);
                let l_reg = self.reg_gen.fresh_reg("fst", left_ty.clone());
                let r_reg = self.reg_gen.fresh_reg("snd", lens.flow.before.clone());
                goals.push(LpvmGoal::UnpackPair {
                    pair_in,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });
                (
                    Operand::Val(LpvmVal::reg(r_reg.name), lens.flow.before.clone()),
                    PutCont::Snd {
                        saved_left: Operand::Val(LpvmVal::reg(l_reg.name), left_ty.clone()),
                        left_ty: left_ty.clone(),
                        after_right_ty: lens.flow.after.clone(),
                        inner: Box::new(inner_cont),
                    },
                )
            }

            TypedLensKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
                ..
            } => {
                let focus_op = self.lower_expr(get_expr, env, goals, Some("focus"));
                // Separate variables captured by `put_body` from untouched outer `env` variables!
                let needed_for_put = needed_mid_vars_for_put(env, put_var, put_body);
                let mut saved_mid_env = Env::new();
                for (v, ty) in needed_for_put {
                    let entry = if ty.is_linear() {
                        env.remove(&v).expect("live linear mid var")
                    } else {
                        env.get(&v).expect("live unrestricted mid var").clone()
                    };
                    saved_mid_env.insert(v, entry);
                }
                (
                    focus_op,
                    PutCont::LensLit {
                        saved_mid_env,
                        put_var: put_var.clone(),
                        put_ty: put_ty.clone(),
                        put_body: (**put_body).clone(),
                    },
                )
            }

            TypedLensKind::CallLens {
                callee,
                args,
                sig_params,
            } => {
                let mut get_inputs = Vec::new();
                let mut sub_lenses = Vec::new();

                for (param, arg) in sig_params.iter().zip(args.iter()) {
                    match (param, arg) {
                        (ParamType::Value(pty), TypedCallArg::Val(ve)) => {
                            let op = self.lower_expr(ve, env, goals, None);
                            if !pty.is_unit_erased() {
                                get_inputs.push(op.as_lpvm_val().expect("non-unit val"));
                            }
                        }
                        (ParamType::Flow(ft), TypedCallArg::Lens(le)) => {
                            let sub_stem = lens_stem(le).unwrap_or("res").to_string();
                            let (sub_focus, sub_cont) = self.emit_tier1_get(le, env, goals);
                            if !ft.before.is_unit_erased() {
                                get_inputs.push(sub_focus.as_lpvm_val().expect("non-unit focus"));
                            }
                            sub_lenses.push((sub_stem, ft.after.clone(), sub_cont));
                        }
                        _ => unreachable!(),
                    }
                }

                let mut get_outputs = Vec::new();
                let focus_op = if lens.flow.before.is_unit_erased() {
                    Operand::Unit
                } else {
                    let f_reg = self.reg_gen.fresh_reg("focus", lens.flow.before.clone());
                    get_outputs.push(f_reg.clone());
                    Operand::Val(LpvmVal::reg(f_reg.name), lens.flow.before.clone())
                };

                let zip_ty = PlainType::resource(format!("Zip_{}", callee));
                let z_reg = self.reg_gen.fresh_reg("z", zip_ty);
                get_outputs.push(z_reg.clone());

                goals.push(LpvmGoal::Call {
                    callee: format!("{}_get", callee),
                    inputs: get_inputs,
                    outputs: get_outputs,
                });

                (
                    focus_op,
                    PutCont::CallLens {
                        callee: callee.clone(),
                        zipper_reg: z_reg,
                        after_focus_ty: lens.flow.after.clone(),
                        sub_lenses,
                    },
                )
            }

            TypedLensKind::LetPairLens {
                left,
                left_before,
                left_after,
                right,
                right_before,
                right_after,
                scrutinee,
                body,
            } => {
                let stem = lens_stem(scrutinee).unwrap_or("pair");
                let (pair_op, scrut_cont) = self.emit_tier1_get(scrutinee, env, goals);
                let pair_in = self.ensure_reg_name(pair_op, goals, stem);
                let l_reg = self.reg_gen.fresh_reg(left, left_before.clone());
                let r_reg = self.reg_gen.fresh_reg(right, right_before.clone());
                goals.push(LpvmGoal::UnpackPair {
                    pair_in,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });

                let saved_outer_left =
                    env.insert(left.clone(), (LpvmVal::reg(l_reg.name), left_before.clone()));
                let saved_outer_right = env.insert(
                    right.clone(),
                    (LpvmVal::reg(r_reg.name), right_before.clone()),
                );

                let (focus_op, body_cont) = self.emit_tier1_get(body, env, goals);
                (
                    focus_op,
                    PutCont::LetPairLens {
                        left: left.clone(),
                        left_after: left_after.clone(),
                        right: right.clone(),
                        right_after: right_after.clone(),
                        saved_outer_left,
                        saved_outer_right,
                        body_cont: Box::new(body_cont),
                        scrutinee_cont: Box::new(scrut_cont),
                    },
                )
            }

            TypedLensKind::IfLens { .. } => {
                // Local conditional lens: lower via Tier-2 reified helper pair!
                self.emit_dynamic_local_lens_get(lens, env, goals)
            }
        }
    }

    fn emit_dynamic_local_lens_get(
        &mut self,
        lens: &TypedLens,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
    ) -> (Operand, PutCont) {
        let dyn_id = self.module.dynamic_lens_counter;
        self.module.dynamic_lens_counter += 1;
        let base_name = format!("{}_dynlens_{}", self.proc_name, dyn_id);
        let get_callee = format!("{}_get", base_name);
        let put_callee = format!("{}_put", base_name);

        let mut used_vars = BTreeSet::new();
        let mut assigned_vars = BTreeSet::new();
        collect_used_vars_lens(lens, &BTreeSet::new(), &mut used_vars);
        collect_assigned_vars_lens(lens, &BTreeSet::new(), &mut assigned_vars);

        let mut get_pl = ProcLowerer {
            module: self.module,
            proc_name: get_callee.clone(),
            reg_gen: RegGen::default(),
            branch_counter: 0,
        };

        let mut get_inputs = Vec::new();
        let mut get_env = Env::new();
        let mut call_inputs = Vec::new();
        let mut written_vars_list = Vec::new();

        let keys: Vec<String> = env.keys().cloned().collect();
        for v in keys {
            if !used_vars.contains(&v) {
                continue;
            }
            let is_mut = assigned_vars.contains(&v) || env[&v].1.is_linear();
            let (val, ty) = if is_mut && env[&v].1.is_linear() {
                env.remove(&v).expect("live linear")
            } else {
                env.get(&v).expect("live var").clone()
            };
            let in_reg = get_pl.reg_gen.fresh_reg(&v, ty.clone());
            get_env.insert(v.clone(), (LpvmVal::reg(in_reg.name.clone()), ty.clone()));
            get_inputs.push(in_reg);
            call_inputs.push(val);
            if is_mut {
                written_vars_list.push((v, ty));
            }
        }

        let reified = get_pl.reify_lens(lens, get_env, &written_vars_list);
        let raw_zip_ty = reified.raw_zip_ty.clone();

        let mut get_stems = Vec::new();
        let mut get_types = Vec::new();
        if !lens.flow.before.is_unit_erased() {
            get_stems.push("focus".to_string());
            get_types.push(lens.flow.before.clone());
        }
        if !raw_zip_ty.is_unit_erased() {
            get_stems.push("z_out".to_string());
            get_types.push(raw_zip_ty.clone());
        }

        let (get_outputs, get_body) =
            get_pl.finalize_exit_tail(reified.get_tail, &get_stems, &get_types);
        get_pl.module.out_procs.push(
            LpvmProc::new(get_callee.clone(), get_inputs, get_outputs, get_body)
                .with_span(lens.span.clone()),
        );

        let mut put_pl = ProcLowerer {
            module: self.module,
            proc_name: put_callee.clone(),
            reg_gen: RegGen::default(),
            branch_counter: 0,
        };
        let mut put_inputs = Vec::new();
        let raw_zip_in = if raw_zip_ty.is_unit_erased() {
            Operand::Unit
        } else {
            let zr = put_pl.reg_gen.fresh_reg("z_in", raw_zip_ty.clone());
            put_inputs.push(zr.clone());
            Operand::Val(LpvmVal::reg(zr.name), raw_zip_ty.clone())
        };
        let focus_new_in = if lens.flow.after.is_unit_erased() {
            Operand::Unit
        } else {
            let fr = put_pl.reg_gen.fresh_reg("focus_new", lens.flow.after.clone());
            put_inputs.push(fr.clone());
            Operand::Val(LpvmVal::reg(fr.name), lens.flow.after.clone())
        };
        let put_tail = put_pl.build_reified_put(&reified.put_plan, raw_zip_in, focus_new_in);
        let put_stems: Vec<String> = written_vars_list
            .iter()
            .map(|(v, _)| format!("{}_out", v))
            .collect();
        let put_types: Vec<PlainType> = written_vars_list.iter().map(|(_, t)| t.clone()).collect();
        let (put_outputs, put_body) =
            put_pl.finalize_exit_tail(put_tail, &put_stems, &put_types);
        put_pl.module.out_procs.push(
            LpvmProc::new(put_callee.clone(), put_inputs, put_outputs, put_body)
                .with_span(lens.span.clone()),
        );

        let mut call_get_outs = Vec::new();
        let focus_op = if lens.flow.before.is_unit_erased() {
            Operand::Unit
        } else {
            let fr = self.reg_gen.fresh_reg("focus", lens.flow.before.clone());
            call_get_outs.push(fr.clone());
            Operand::Val(LpvmVal::reg(fr.name), lens.flow.before.clone())
        };
        let raw_zip_op = if raw_zip_ty.is_unit_erased() {
            Operand::Unit
        } else {
            let zr = self.reg_gen.fresh_reg("z", raw_zip_ty.clone());
            call_get_outs.push(zr.clone());
            Operand::Val(LpvmVal::reg(zr.name), raw_zip_ty.clone())
        };

        goals.push(LpvmGoal::Call {
            callee: get_callee,
            inputs: call_inputs,
            outputs: call_get_outs,
        });

        (
            focus_op,
            PutCont::DynamicZipper {
                put_callee,
                raw_zip_op,
                raw_zip_ty,
                after_focus_ty: lens.flow.after.clone(),
                written_vars_list,
            },
        )
    }

    fn emit_tier1_put(
        &mut self,
        cont: PutCont,
        new_val: Operand,
        env: &mut Env,
        goals: &mut Vec<LpvmGoal>,
    ) {
        match cont {
            PutCont::Var { name, after_ty } => {
                if after_ty.is_unit_erased() {
                    env.remove(&name);
                } else {
                    let val = new_val.as_lpvm_val().expect("non-unit lens writeback");
                    env.insert(name, (val, after_ty));
                }
            }

            PutCont::Fst {
                saved_right,
                right_ty,
                after_left_ty,
                inner,
            } => {
                let pair_ty = PlainType::tensor(after_left_ty, right_ty);
                let pair_out = self.reg_gen.fresh_reg("p", pair_ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: new_val.as_lpvm_val().expect("fst new_val"),
                    right: saved_right.as_lpvm_val().expect("saved_right"),
                    pair_out: pair_out.clone(),
                });
                self.emit_tier1_put(
                    *inner,
                    Operand::Val(LpvmVal::reg(pair_out.name), pair_ty),
                    env,
                    goals,
                );
            }

            PutCont::Snd {
                saved_left,
                left_ty,
                after_right_ty,
                inner,
            } => {
                let pair_ty = PlainType::tensor(left_ty, after_right_ty);
                let pair_out = self.reg_gen.fresh_reg("p", pair_ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: saved_left.as_lpvm_val().expect("saved_left"),
                    right: new_val.as_lpvm_val().expect("snd new_val"),
                    pair_out: pair_out.clone(),
                });
                self.emit_tier1_put(
                    *inner,
                    Operand::Val(LpvmVal::reg(pair_out.name), pair_ty),
                    env,
                    goals,
                );
            }

            PutCont::LensLit {
                saved_mid_env,
                put_var,
                put_ty,
                put_body,
            } => {
                for (k, v) in saved_mid_env {
                    env.insert(k, v);
                }
                let saved_outer = if put_var != "_" {
                    if put_ty.is_unit_erased() {
                        env.remove(&put_var)
                    } else {
                        env.insert(
                            put_var.clone(),
                            (new_val.as_lpvm_val().expect("put_var val"), put_ty),
                        )
                    }
                } else {
                    None
                };
                let _ = self.lower_expr(&put_body, env, goals, None);
                if put_var != "_" {
                    restore_env(env, &put_var, saved_outer);
                }
            }

            PutCont::CallLens {
                callee,
                zipper_reg,
                after_focus_ty,
                sub_lenses,
            } => {
                let mut put_inputs = vec![LpvmVal::reg(zipper_reg.name)];
                if !after_focus_ty.is_unit_erased() {
                    put_inputs.push(new_val.as_lpvm_val().expect("focus_new val"));
                }

                let mut put_outputs = Vec::new();
                let mut sub_res_ops = Vec::with_capacity(sub_lenses.len());
                for (sub_stem, sub_after_ty, _) in &sub_lenses {
                    if sub_after_ty.is_unit_erased() {
                        sub_res_ops.push(Operand::Unit);
                    } else {
                        let r = self.reg_gen.fresh_reg(sub_stem, sub_after_ty.clone());
                        put_outputs.push(r.clone());
                        sub_res_ops.push(Operand::Val(LpvmVal::reg(r.name), sub_after_ty.clone()));
                    }
                }

                goals.push(LpvmGoal::Call {
                    callee: format!("{}_put", callee),
                    inputs: put_inputs,
                    outputs: put_outputs,
                });

                for ((_, _, sub_cont), res_op) in sub_lenses.into_iter().zip(sub_res_ops)
                {
                    self.emit_tier1_put(sub_cont, res_op, env, goals);
                }
            }

            PutCont::LetPairLens {
                left,
                left_after,
                right,
                right_after,
                saved_outer_left,
                saved_outer_right,
                body_cont,
                scrutinee_cont,
            } => {
                self.emit_tier1_put(*body_cont, new_val, env, goals);
                let l_val = env.remove(&left).expect("left focus after body put").0;
                let r_val = env.remove(&right).expect("right focus after body put").0;
                restore_env(env, &left, saved_outer_left);
                restore_env(env, &right, saved_outer_right);

                let pair_after_ty = PlainType::tensor(left_after, right_after);
                let pair_reg = self.reg_gen.fresh_reg("pair", pair_after_ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: l_val,
                    right: r_val,
                    pair_out: pair_reg.clone(),
                });
                self.emit_tier1_put(
                    *scrutinee_cont,
                    Operand::Val(LpvmVal::reg(pair_reg.name), pair_after_ty),
                    env,
                    goals,
                );
            }

            PutCont::DynamicZipper {
                put_callee,
                raw_zip_op,
                raw_zip_ty,
                after_focus_ty,
                written_vars_list,
            } => {
                let mut inputs = Vec::new();
                if !raw_zip_ty.is_unit_erased() {
                    inputs.push(raw_zip_op.as_lpvm_val().expect("raw_zip"));
                }
                if !after_focus_ty.is_unit_erased() {
                    inputs.push(new_val.as_lpvm_val().expect("focus_new"));
                }
                let mut outputs = Vec::new();
                let mut rebound = Vec::new();
                for (v, ty) in written_vars_list {
                    let r = self.reg_gen.fresh_reg(&v, ty.clone());
                    outputs.push(r.clone());
                    rebound.push((v, r.name, ty));
                }
                goals.push(LpvmGoal::Call {
                    callee: put_callee,
                    inputs,
                    outputs,
                });
                for (v, rname, ty) in rebound {
                    env.insert(v, (LpvmVal::reg(rname), ty));
                }
            }
        }
    }

    /// Compiles a `TypedLens` into a Tier-2 `ReifiedLens` (`get_tail`, `put_plan`, `raw_zip_ty`).
    fn reify_lens(
        &mut self,
        lens: &TypedLens,
        mut env: Env,
        needed_after: &[(String, PlainType)],
    ) -> ReifiedLens {
        match &lens.kind {
            TypedLensKind::Var { name, resurrected } => {
                let focus_op = if *resurrected || lens.flow.before.is_unit_erased() {
                    Operand::Unit
                } else if lens.flow.before.is_linear() {
                    let (v, ty) = env.remove(name).expect("live linear var");
                    Operand::Val(v, ty)
                } else {
                    let (v, ty) = env.get(name).expect("live var").clone();
                    Operand::Val(v, ty)
                };

                let mut saved_vars = Vec::new();
                let mut pack_items = Vec::new();
                for (v, ty) in needed_after {
                    if v != name && !ty.is_unit_erased() {
                        let (val, actual_ty) = env.remove(v).expect("live frame var");
                        saved_vars.push((v.clone(), actual_ty.clone()));
                        pack_items.push((Operand::Val(val, actual_ty.clone()), actual_ty));
                    }
                }

                let mut goals = Vec::new();
                let (raw_zip_op, raw_zip_ty) =
                    pack_tuple_operands(&pack_items, &mut self.reg_gen, &mut goals, "z_frame");

                let mut results = Vec::new();
                if !lens.flow.before.is_unit_erased() {
                    results.push(focus_op);
                }
                if !raw_zip_ty.is_unit_erased() {
                    results.push(raw_zip_op);
                }

                ReifiedLens {
                    raw_zip_ty,
                    get_tail: ExitTail::Leaf { goals, results },
                    put_plan: ReifiedPutPlan::Var {
                        name: name.clone(),
                        after_ty: lens.flow.after.clone(),
                        saved_vars,
                        needed_after: needed_after.to_vec(),
                    },
                }
            }

            TypedLensKind::Fst { inner, right_ty } => {
                self.reify_proj_lens(
                    true,
                    inner,
                    right_ty,
                    &lens.flow.before,
                    &lens.flow.after,
                    env,
                    needed_after,
                )
            }

            TypedLensKind::Snd { inner, left_ty } => {
                self.reify_proj_lens(
                    false,
                    inner,
                    left_ty,
                    &lens.flow.before,
                    &lens.flow.after,
                    env,
                    needed_after,
                )
            }

            TypedLensKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
                ..
            } => {
                let mut goals = Vec::new();
                let focus_op = self.lower_expr(get_expr, &mut env, &mut goals, Some("focus"));

                let mut put_written = BTreeSet::new();
                let mut bound = BTreeSet::new();
                bound.insert(put_var.clone());
                collect_assigned_vars_expr(put_body, &bound, &mut put_written);

                let mut put_used = BTreeSet::new();
                collect_used_vars_expr(put_body, &bound, &mut put_used);

                let mut saved_vars = Vec::new();
                let mut pack_items = Vec::new();
                let keys: Vec<String> = env.keys().cloned().collect();
                for k in keys {
                    let ty = env[&k].1.clone();
                    let needed_in_frame = needed_after
                        .iter()
                        .any(|(nv, _)| nv == &k && !put_written.contains(&k));
                    if ty.is_linear() || put_used.contains(&k) || needed_in_frame {
                        let (val, actual_ty) = env.remove(&k).expect("mid var");
                        saved_vars.push((k, actual_ty.clone()));
                        pack_items.push((Operand::Val(val, actual_ty.clone()), actual_ty));
                    }
                }

                let (raw_zip_op, raw_zip_ty) =
                    pack_tuple_operands(&pack_items, &mut self.reg_gen, &mut goals, "z_lit");

                let mut results = Vec::new();
                if !lens.flow.before.is_unit_erased() {
                    results.push(focus_op);
                }
                if !raw_zip_ty.is_unit_erased() {
                    results.push(raw_zip_op);
                }

                ReifiedLens {
                    raw_zip_ty,
                    get_tail: ExitTail::Leaf { goals, results },
                    put_plan: ReifiedPutPlan::LensLit {
                        saved_vars,
                        put_var: put_var.clone(),
                        put_ty: put_ty.clone(),
                        put_body: put_body.clone(),
                        needed_after: needed_after.to_vec(),
                    },
                }
            }

            TypedLensKind::CallLens {
                callee,
                args,
                sig_params,
            } => {
                let mut goals = Vec::new();
                let mut get_inputs = Vec::new();
                let mut sub_lenses = Vec::new();
                let mut written_by_subs = BTreeSet::new();

                for (param, arg) in sig_params.iter().zip(args.iter()) {
                    match (param, arg) {
                        (ParamType::Value(pty), TypedCallArg::Val(ve)) => {
                            let op = self.lower_expr(ve, &mut env, &mut goals, None);
                            if !pty.is_unit_erased() {
                                get_inputs.push(op.as_lpvm_val().expect("non-unit arg"));
                            }
                        }
                        (ParamType::Flow(ft), TypedCallArg::Lens(le)) => {
                            let sub_stem = lens_stem(le).unwrap_or("res").to_string();
                            let (sub_focus, sub_cont) =
                                self.emit_tier1_get(le, &mut env, &mut goals);
                            if !ft.before.is_unit_erased() {
                                get_inputs.push(sub_focus.as_lpvm_val().expect("non-unit focus"));
                            }
                            sub_cont.written_vars(&mut written_by_subs);
                            sub_lenses.push((sub_stem, ft.after.clone(), sub_cont));
                        }
                        _ => unreachable!(),
                    }
                }

                let mut get_outputs = Vec::new();
                let focus_op = if lens.flow.before.is_unit_erased() {
                    Operand::Unit
                } else {
                    let fr = self.reg_gen.fresh_reg("focus", lens.flow.before.clone());
                    get_outputs.push(fr.clone());
                    Operand::Val(LpvmVal::reg(fr.name), lens.flow.before.clone())
                };
                let zip_ty = PlainType::resource(format!("Zip_{}", callee));
                let z_sub_reg = self.reg_gen.fresh_reg("z_sub", zip_ty.clone());
                get_outputs.push(z_sub_reg.clone());

                goals.push(LpvmGoal::Call {
                    callee: format!("{}_get", callee),
                    inputs: get_inputs,
                    outputs: get_outputs,
                });

                // Order saved items as `[saved_frame_vars..., z_sub, sub_lens_captures...]`
                // so `POS-04` produces `Buf ⊗ Zip_nth_buf`!
                let mut saved_frame_vars = Vec::new();
                let mut pack_items = Vec::new();
                for (v, ty) in needed_after {
                    if !written_by_subs.contains(v) && !ty.is_unit_erased() {
                        let (val, actual_ty) = env.remove(v).expect("live frame var");
                        saved_frame_vars.push((v.clone(), actual_ty.clone()));
                        pack_items.push((Operand::Val(val, actual_ty.clone()), actual_ty));
                    }
                }

                pack_items.push((
                    Operand::Val(LpvmVal::reg(z_sub_reg.name), zip_ty.clone()),
                    zip_ty.clone(),
                ));

                let mut sub_caps = Vec::new();
                for (_, _, sc) in &sub_lenses {
                    sc.extract_captures(&mut sub_caps);
                }
                let capture_tys: Vec<PlainType> = sub_caps.iter().map(|(_, t)| t.clone()).collect();
                pack_items.extend(sub_caps);

                let (raw_zip_op, raw_zip_ty) =
                    pack_tuple_operands(&pack_items, &mut self.reg_gen, &mut goals, "z_pair");

                let mut results = Vec::new();
                if !lens.flow.before.is_unit_erased() {
                    results.push(focus_op);
                }
                if !raw_zip_ty.is_unit_erased() {
                    results.push(raw_zip_op);
                }

                ReifiedLens {
                    raw_zip_ty,
                    get_tail: ExitTail::Leaf { goals, results },
                    put_plan: ReifiedPutPlan::CallLens {
                        callee: callee.clone(),
                        zip_ty,
                        after_focus_ty: lens.flow.after.clone(),
                        saved_frame_vars,
                        capture_tys,
                        sub_lenses,
                        needed_after: needed_after.to_vec(),
                    },
                }
            }

            TypedLensKind::LetPairLens {
                left,
                left_before,
                left_after,
                right,
                right_before,
                right_after,
                scrutinee,
                body,
            } => {
                // Keep unrestricted outer variables available for `body`!
                let mut outer_unrestricted = Env::new();
                for (k, (v, ty)) in &env {
                    if ty.is_unrestricted() {
                        outer_unrestricted.insert(k.clone(), (v.clone(), ty.clone()));
                    }
                }

                let scrut_reified = self.reify_lens(scrutinee, env, needed_after);
                let scrut_zip_ty = scrut_reified.raw_zip_ty.clone();

                let (mut prefix_goals, pair_op, scrut_zip_op) =
                    self.materialize_scrut_get(scrut_reified.get_tail, &scrutinee.flow.before, &scrut_zip_ty, &scrutinee.span);

                let pair_reg_name = self.ensure_reg_name(pair_op, &mut prefix_goals, "p");
                let l_reg = self.reg_gen.fresh_reg(left, left_before.clone());
                let r_reg = self.reg_gen.fresh_reg(right, right_before.clone());
                prefix_goals.push(LpvmGoal::UnpackPair {
                    pair_in: pair_reg_name,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });

                let mut body_env = outer_unrestricted;
                body_env.insert(left.clone(), (LpvmVal::reg(l_reg.name), left_before.clone()));
                body_env.insert(
                    right.clone(),
                    (LpvmVal::reg(r_reg.name), right_before.clone()),
                );

                let body_needed = vec![
                    (left.clone(), left_after.clone()),
                    (right.clone(), right_after.clone()),
                ];
                let body_reified = self.reify_lens(body, body_env, &body_needed);
                let body_zip_ty = body_reified.raw_zip_ty.clone();

                let has_focus = !lens.flow.before.is_unit_erased();
                let combined_zip_ty = combine_two_zip_types(&scrut_zip_ty, &body_zip_ty);
                let scrut_z_clone = scrut_zip_op;
                let s_zty = scrut_zip_ty.clone();
                let b_zty = body_zip_ty.clone();

                let combined_tail = map_exit_tail_leaves(
                    body_reified.get_tail,
                    &mut self.reg_gen,
                    |leaf_goals, leaf_results, rg| {
                        let mut iter = leaf_results.into_iter();
                        let mut out_res = Vec::new();
                        if has_focus {
                            out_res.push(iter.next().expect("body focus"));
                        }
                        let body_z_op = if b_zty.is_unit_erased() {
                            Operand::Unit
                        } else {
                            iter.next().expect("body zip")
                        };
                        let (comb_op, _) = combine_two_zip_operands(
                            (&scrut_z_clone, &s_zty),
                            (&body_z_op, &b_zty),
                            rg,
                            leaf_goals,
                            "z_let",
                        );
                        if !combined_zip_ty.is_unit_erased() {
                            out_res.push(comb_op);
                        }
                        out_res
                    },
                );

                ReifiedLens {
                    raw_zip_ty: combined_zip_ty,
                    get_tail: prepend_goals_to_tail(prefix_goals, combined_tail),
                    put_plan: ReifiedPutPlan::LetPairLens {
                        left_after: left_after.clone(),
                        right_after: right_after.clone(),
                        scrut_zip_ty,
                        body_zip_ty,
                        scrut_plan: Box::new(scrut_reified.put_plan),
                        body_plan: Box::new(body_reified.put_plan),
                    },
                }
            }

            TypedLensKind::IfLens {
                cond,
                then_lens,
                else_lens,
            } => {
                let mut goals = Vec::new();
                let (cmp_op, lhs_val, rhs_val) = self.lower_cond_guard(cond, &mut env, &mut goals);
                let base_rg = self.reg_gen.clone();

                let then_env = env.clone();
                let (then_reified, then_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    pl.reify_lens(then_lens, then_env, needed_after)
                });
                let (else_reified, else_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    pl.reify_lens(else_lens, env, needed_after)
                });
                self.reg_gen.sync_max(&then_rg);
                self.reg_gen.sync_max(&else_rg);

                let then_zip_ty = then_reified.raw_zip_ty.clone();
                let else_zip_ty = else_reified.raw_zip_ty.clone();
                let sum_zip_ty = PlainType::sum(then_zip_ty.clone(), else_zip_ty.clone());
                let has_focus = !lens.flow.before.is_unit_erased();

                let t_zty = then_zip_ty.clone();
                let s_zty_l = sum_zip_ty.clone();
                let wrapped_then = map_exit_tail_leaves(
                    then_reified.get_tail,
                    &mut self.reg_gen,
                    |lgoals, lres, rg| {
                        let mut iter = lres.into_iter();
                        let mut out_res = Vec::new();
                        if has_focus {
                            out_res.push(iter.next().expect("then focus"));
                        }
                        let in_val = if t_zty.is_unit_erased() {
                            None
                        } else {
                            iter.next().expect("then zip").as_lpvm_val()
                        };
                        let sum_reg = rg.fresh_reg("z_raw", s_zty_l.clone());
                        lgoals.push(LpvmGoal::PackInl {
                            in_val,
                            sum_out: sum_reg.clone(),
                        });
                        out_res.push(Operand::Val(LpvmVal::reg(sum_reg.name), s_zty_l.clone()));
                        out_res
                    },
                );

                let e_zty = else_zip_ty.clone();
                let s_zty_r = sum_zip_ty.clone();
                let wrapped_else = map_exit_tail_leaves(
                    else_reified.get_tail,
                    &mut self.reg_gen,
                    |lgoals, lres, rg| {
                        let mut iter = lres.into_iter();
                        let mut out_res = Vec::new();
                        if has_focus {
                            out_res.push(iter.next().expect("else focus"));
                        }
                        let in_val = if e_zty.is_unit_erased() {
                            None
                        } else {
                            iter.next().expect("else zip").as_lpvm_val()
                        };
                        let sum_reg = rg.fresh_reg("z_raw", s_zty_r.clone());
                        lgoals.push(LpvmGoal::PackInr {
                            in_val,
                            sum_out: sum_reg.clone(),
                        });
                        out_res.push(Operand::Val(LpvmVal::reg(sum_reg.name), s_zty_r.clone()));
                        out_res
                    },
                );

                ReifiedLens {
                    raw_zip_ty: sum_zip_ty,
                    get_tail: ExitTail::Branch {
                        goals,
                        op: cmp_op,
                        lhs: lhs_val,
                        rhs: rhs_val,
                        on_true: Box::new(wrapped_then),
                        on_false: Box::new(wrapped_else),
                    },
                    put_plan: ReifiedPutPlan::IfLens {
                        then_zip_ty,
                        else_zip_ty,
                        then_plan: Box::new(then_reified.put_plan),
                        else_plan: Box::new(else_reified.put_plan),
                    },
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn reify_proj_lens(
        &mut self,
        is_fst: bool,
        inner: &TypedLens,
        sibling_ty: &PlainType,
        focus_before: &PlainType,
        focus_after: &PlainType,
        env: Env,
        needed_after: &[(String, PlainType)],
    ) -> ReifiedLens {
        let inner_reified = self.reify_lens(inner, env, needed_after);
        let inner_zip_ty = inner_reified.raw_zip_ty.clone();
        let outer_zip_ty = combine_two_zip_types(sibling_ty, &inner_zip_ty);

        let sib_ty_c = sibling_ty.clone();
        let foc_ty_c = focus_before.clone();
        let in_zty_c = inner_zip_ty.clone();
        let out_zty_c = outer_zip_ty.clone();

        let get_tail = map_exit_tail_leaves(
            inner_reified.get_tail,
            &mut self.reg_gen,
            |lgoals, lres, rg| {
                let mut iter = lres.into_iter();
                let pair_op = iter.next().expect("inner pair focus");
                let inner_z_op = if in_zty_c.is_unit_erased() {
                    Operand::Unit
                } else {
                    iter.next().expect("inner zip")
                };

                let pair_in = match pair_op {
                    Operand::Val(LpvmVal::Reg(r), _) => r,
                    _ => unreachable!("pair focus is always a register"),
                };

                let (l_ty, r_ty) = if is_fst {
                    (foc_ty_c.clone(), sib_ty_c.clone())
                } else {
                    (sib_ty_c.clone(), foc_ty_c.clone())
                };
                let l_reg = rg.fresh_reg("fst", l_ty.clone());
                let r_reg = rg.fresh_reg("snd", r_ty.clone());
                lgoals.push(LpvmGoal::UnpackPair {
                    pair_in,
                    left_out: l_reg.clone(),
                    right_out: r_reg.clone(),
                });

                let (focus_op, sib_op) = if is_fst {
                    (
                        Operand::Val(LpvmVal::reg(l_reg.name), l_ty),
                        Operand::Val(LpvmVal::reg(r_reg.name), r_ty),
                    )
                } else {
                    (
                        Operand::Val(LpvmVal::reg(r_reg.name), r_ty),
                        Operand::Val(LpvmVal::reg(l_reg.name), l_ty),
                    )
                };

                let (comb_op, _) = combine_two_zip_operands(
                    (&sib_op, &sib_ty_c),
                    (&inner_z_op, &in_zty_c),
                    rg,
                    lgoals,
                    "z_proj",
                );

                let mut out = vec![focus_op];
                if !out_zty_c.is_unit_erased() {
                    out.push(comb_op);
                }
                out
            },
        );

        ReifiedLens {
            raw_zip_ty: outer_zip_ty,
            get_tail,
            put_plan: ReifiedPutPlan::Proj {
                is_fst,
                sibling_ty: sibling_ty.clone(),
                focus_after_ty: focus_after.clone(),
                inner_zip_ty,
                inner_plan: Box::new(inner_reified.put_plan),
            },
        }
    }

    fn materialize_scrut_get(
        &mut self,
        tail: ExitTail,
        focus_ty: &PlainType,
        zip_ty: &PlainType,
        span: &Span,
    ) -> (Vec<LpvmGoal>, Operand, Operand) {
        match tail {
            ExitTail::Leaf { goals, results } => {
                let mut iter = results.into_iter();
                let focus_op = iter.next().expect("scrut pair focus");
                let z_op = if zip_ty.is_unit_erased() {
                    Operand::Unit
                } else {
                    iter.next().expect("scrut zip")
                };
                (goals, focus_op, z_op)
            }
            branch_tail => {
                // Collect live registers read by `branch_tail` and lift into a helper `LpvmProc`.
                let mut free_regs = Vec::new();
                collect_tail_undefined_regs(&branch_tail, &BTreeSet::new(), &mut free_regs);

                let helper_id = self.branch_counter;
                self.branch_counter += 1;
                let helper_name = format!("{}_scrut_{}", self.proc_name, helper_id);

                // Note: `free_regs` aren't typed directly on `LpvmVal::Reg`, so for branching
                // scrutinees (rare), `Leaf` covers 99% of cases (`~p`, `LensLit`, `CallLens`).
                let _ = (free_regs, helper_name, span, focus_ty, branch_tail);
                unreachable!("LetPairLens scrutinee get is straight-line (Var/Fst/Snd/LensLit/CallLens); IfLens uses DynamicZipper")
            }
        }
    }

    fn build_reified_put(
        &mut self,
        plan: &ReifiedPutPlan,
        raw_zip_op: Operand,
        focus_new_op: Operand,
    ) -> ExitTail {
        match plan {
            ReifiedPutPlan::Var {
                name,
                after_ty,
                saved_vars,
                needed_after,
            } => {
                let mut goals = Vec::new();
                let saved_tys: Vec<PlainType> =
                    saved_vars.iter().map(|(_, t)| t.clone()).collect();
                let unpacked =
                    unpack_tuple_operands(raw_zip_op, &saved_tys, &mut self.reg_gen, &mut goals);

                let mut map: BTreeMap<String, Operand> = saved_vars
                    .iter()
                    .zip(unpacked)
                    .map(|((v, _), op)| (v.clone(), op))
                    .collect();
                if !after_ty.is_unit_erased() {
                    map.insert(name.clone(), focus_new_op);
                }

                let results = needed_after
                    .iter()
                    .map(|(v, _)| map.get(v).expect("needed_after var in Var put").clone())
                    .collect();
                ExitTail::Leaf { goals, results }
            }

            ReifiedPutPlan::Proj {
                is_fst,
                sibling_ty,
                focus_after_ty,
                inner_zip_ty,
                inner_plan,
            } => {
                let mut goals = Vec::new();
                let (sib_op, inner_z_op) = split_two_zip_operands(
                    raw_zip_op,
                    sibling_ty,
                    inner_zip_ty,
                    &mut self.reg_gen,
                    &mut goals,
                );
                let (left_val, right_val, pair_ty) = if *is_fst {
                    (
                        focus_new_op.as_lpvm_val().expect("fst new"),
                        sib_op.as_lpvm_val().expect("sib right"),
                        PlainType::tensor(focus_after_ty.clone(), sibling_ty.clone()),
                    )
                } else {
                    (
                        sib_op.as_lpvm_val().expect("sib left"),
                        focus_new_op.as_lpvm_val().expect("snd new"),
                        PlainType::tensor(sibling_ty.clone(), focus_after_ty.clone()),
                    )
                };
                let pair_reg = self.reg_gen.fresh_reg("p_new", pair_ty.clone());
                goals.push(LpvmGoal::PackPair {
                    left: left_val,
                    right: right_val,
                    pair_out: pair_reg.clone(),
                });
                let inner_tail = self.build_reified_put(
                    inner_plan,
                    inner_z_op,
                    Operand::Val(LpvmVal::reg(pair_reg.name), pair_ty),
                );
                prepend_goals_to_tail(goals, inner_tail)
            }

            ReifiedPutPlan::LensLit {
                saved_vars,
                put_var,
                put_ty,
                put_body,
                needed_after,
            } => {
                let mut goals = Vec::new();
                let saved_tys: Vec<PlainType> =
                    saved_vars.iter().map(|(_, t)| t.clone()).collect();
                let unpacked =
                    unpack_tuple_operands(raw_zip_op, &saved_tys, &mut self.reg_gen, &mut goals);

                let mut env = Env::new();
                for ((v, ty), op) in saved_vars.iter().zip(unpacked) {
                    env.insert(v.clone(), (op.as_lpvm_val().expect("saved var"), ty.clone()));
                }
                if put_var != "_" && !put_ty.is_unit_erased() {
                    env.insert(
                        put_var.clone(),
                        (focus_new_op.as_lpvm_val().expect("put_var"), put_ty.clone()),
                    );
                }

                let body_tail = self.lower_tail_expr(put_body, env, false, needed_after);
                prepend_goals_to_tail(goals, body_tail)
            }

            ReifiedPutPlan::CallLens {
                callee,
                zip_ty,
                after_focus_ty,
                saved_frame_vars,
                capture_tys,
                sub_lenses,
                needed_after,
            } => {
                let mut goals = Vec::new();
                let mut all_tys: Vec<PlainType> =
                    saved_frame_vars.iter().map(|(_, t)| t.clone()).collect();
                all_tys.push(zip_ty.clone());
                all_tys.extend(capture_tys.iter().cloned());

                let unpacked =
                    unpack_tuple_operands(raw_zip_op, &all_tys, &mut self.reg_gen, &mut goals);
                let mut iter = unpacked.into_iter();

                let mut env = Env::new();
                for (v, ty) in saved_frame_vars {
                    let op = iter.next().expect("saved frame var");
                    env.insert(v.clone(), (op.as_lpvm_val().expect("frame val"), ty.clone()));
                }

                let z_sub_op = iter.next().expect("z_sub");
                let mut cap_cursor = iter;
                let rehydrated_subs: Vec<(String, PlainType, PutCont)> = sub_lenses
                    .iter()
                    .map(|(stem, ty, sc)| (stem.clone(), ty.clone(), sc.rehydrate(&mut cap_cursor)))
                    .collect();

                let mut put_inputs = vec![z_sub_op.as_lpvm_val().expect("z_sub reg")];
                if !after_focus_ty.is_unit_erased() {
                    put_inputs.push(focus_new_op.as_lpvm_val().expect("focus_new"));
                }

                let mut put_outputs = Vec::new();
                let mut sub_res_ops = Vec::with_capacity(rehydrated_subs.len());
                for (sub_stem, sub_after_ty, _) in &rehydrated_subs {
                    if sub_after_ty.is_unit_erased() {
                        sub_res_ops.push(Operand::Unit);
                    } else {
                        let r = self.reg_gen.fresh_reg(sub_stem, sub_after_ty.clone());
                        put_outputs.push(r.clone());
                        sub_res_ops.push(Operand::Val(LpvmVal::reg(r.name), sub_after_ty.clone()));
                    }
                }

                goals.push(LpvmGoal::Call {
                    callee: format!("{}_put", callee),
                    inputs: put_inputs,
                    outputs: put_outputs,
                });

                for ((_, _, sub_cont), res_op) in rehydrated_subs.into_iter().zip(sub_res_ops) {
                    self.emit_tier1_put(sub_cont, res_op, &mut env, &mut goals);
                }

                let results = collect_leaf_results(false, Operand::Unit, &env, needed_after);
                ExitTail::Leaf { goals, results }
            }

            ReifiedPutPlan::LetPairLens {
                left_after,
                right_after,
                scrut_zip_ty,
                body_zip_ty,
                scrut_plan,
                body_plan,
            } => {
                let mut goals = Vec::new();
                let (scrut_z_op, body_z_op) = split_two_zip_operands(
                    raw_zip_op,
                    scrut_zip_ty,
                    body_zip_ty,
                    &mut self.reg_gen,
                    &mut goals,
                );
                let body_tail = self.build_reified_put(body_plan, body_z_op, focus_new_op);
                let pair_after_ty = PlainType::tensor(left_after.clone(), right_after.clone());

                // Chain every leaf of `body_tail` (`[left_1, right_1]`) into `PackPair` + `scrut_plan`!
                let chained = self.chain_exit_tail(
                    body_tail,
                    &|mut leaf_goals, leaf_res, pl| {
                        let mut it = leaf_res.into_iter();
                        let l_op = it.next().expect("left_1");
                        let r_op = it.next().expect("right_1");
                        let pair_reg = pl.reg_gen.fresh_reg("p_rebuilt", pair_after_ty.clone());
                        leaf_goals.push(LpvmGoal::PackPair {
                            left: l_op.as_lpvm_val().expect("left_1 val"),
                            right: r_op.as_lpvm_val().expect("right_1 val"),
                            pair_out: pair_reg.clone(),
                        });
                        let scrut_tail = pl.build_reified_put(
                            scrut_plan,
                            scrut_z_op.clone(),
                            Operand::Val(LpvmVal::reg(pair_reg.name), pair_after_ty.clone()),
                        );
                        prepend_goals_to_tail(leaf_goals, scrut_tail)
                    },
                );
                prepend_goals_to_tail(goals, chained)
            }

            ReifiedPutPlan::IfLens {
                then_zip_ty,
                else_zip_ty,
                then_plan,
                else_plan,
            } => {
                let mut goals = Vec::new();
                let sum_ty = PlainType::sum(then_zip_ty.clone(), else_zip_ty.clone());
                let sum_in = self.ensure_reg_name(raw_zip_op, &mut goals, "z_raw");
                let tag_reg = self.reg_gen.fresh_reg("tag", PlainType::int());
                let sum_mid = self.reg_gen.fresh_reg("z_raw", sum_ty);
                goals.push(LpvmGoal::InspectTag {
                    sum_in,
                    tag_out: tag_reg.clone(),
                    sum_out: sum_mid.clone(),
                });

                let base_rg = self.reg_gen.clone();
                let focus_t = focus_new_op.clone();
                let sum_mid_l = sum_mid.name.clone();
                let (then_tail, then_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut ugoals = Vec::new();
                    let z_t_op = if then_zip_ty.is_unit_erased() {
                        ugoals.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: None,
                        });
                        Operand::Unit
                    } else {
                        let r = pl.reg_gen.fresh_reg("z_then", then_zip_ty.clone());
                        ugoals.push(LpvmGoal::UnpackInl {
                            sum_in: sum_mid_l,
                            out: Some(r.clone()),
                        });
                        Operand::Val(LpvmVal::reg(r.name), then_zip_ty.clone())
                    };
                    let sub = pl.build_reified_put(then_plan, z_t_op, focus_t);
                    prepend_goals_to_tail(ugoals, sub)
                });

                let sum_mid_r = sum_mid.name;
                let (else_tail, else_rg) = self.with_branch_reg_gen(&base_rg, |pl| {
                    let mut ugoals = Vec::new();
                    let z_e_op = if else_zip_ty.is_unit_erased() {
                        ugoals.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: None,
                        });
                        Operand::Unit
                    } else {
                        let r = pl.reg_gen.fresh_reg("z_else", else_zip_ty.clone());
                        ugoals.push(LpvmGoal::UnpackInr {
                            sum_in: sum_mid_r,
                            out: Some(r.clone()),
                        });
                        Operand::Val(LpvmVal::reg(r.name), else_zip_ty.clone())
                    };
                    let sub = pl.build_reified_put(else_plan, z_e_op, focus_new_op);
                    prepend_goals_to_tail(ugoals, sub)
                });

                self.reg_gen.sync_max(&then_rg);
                self.reg_gen.sync_max(&else_rg);

                ExitTail::Branch {
                    goals,
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg(tag_reg.name),
                    rhs: LpvmVal::IntLit(0),
                    on_true: Box::new(then_tail),
                    on_false: Box::new(else_tail),
                }
            }
        }
    }

    fn chain_exit_tail<F>(&mut self, tail: ExitTail, f: &F) -> ExitTail
    where
        F: Fn(Vec<LpvmGoal>, Vec<Operand>, &mut Self) -> ExitTail,
    {
        match tail {
            ExitTail::Leaf { goals, results } => f(goals, results, self),
            ExitTail::Branch {
                goals,
                op,
                lhs,
                rhs,
                on_true,
                on_false,
            } => {
                let base_rg = self.reg_gen.clone();
                let (new_t, t_rg) =
                    self.with_branch_reg_gen(&base_rg, |pl| pl.chain_exit_tail(*on_true, f));
                let (new_e, e_rg) =
                    self.with_branch_reg_gen(&base_rg, |pl| pl.chain_exit_tail(*on_false, f));
                self.reg_gen.sync_max(&t_rg);
                self.reg_gen.sync_max(&e_rg);
                ExitTail::Branch {
                    goals,
                    op,
                    lhs,
                    rhs,
                    on_true: Box::new(new_t),
                    on_false: Box::new(new_e),
                }
            }
        }
    }

    fn finalize_exit_tail(
        &mut self,
        tail: ExitTail,
        out_stems: &[String],
        out_types: &[PlainType],
    ) -> (Vec<TypedReg>, LpvmBody) {
        match tail {
            ExitTail::Leaf { mut goals, results } => {
                debug_assert_eq!(results.len(), out_types.len());
                let mut head_outputs = Vec::with_capacity(out_types.len());
                let mut used_names = BTreeSet::new();

                for (i, op) in results.into_iter().enumerate() {
                    let ty = &out_types[i];
                    match op {
                        Operand::Val(LpvmVal::Reg(r), _) if !used_names.contains(&r) => {
                            used_names.insert(r.clone());
                            head_outputs.push(TypedReg::new(r, ty.clone()));
                        }
                        Operand::Val(v, _) => {
                            let target = self.reg_gen.fresh_reg(&out_stems[i], ty.clone());
                            let id_callee = self.module.register_id_helper(ty);
                            goals.push(LpvmGoal::Call {
                                callee: id_callee,
                                inputs: vec![v],
                                outputs: vec![target.clone()],
                            });
                            used_names.insert(target.name.clone());
                            head_outputs.push(target);
                        }
                        Operand::Unit => unreachable!("unit output erased"),
                    }
                }
                (head_outputs, LpvmBody::done(goals))
            }

            mut branch_tail => {
                // Collect all register names defined inside branch subtrees (below the root `goals`)
                // so pre-branch framed registers (like `log_1` in `POS-03`) keep their exact name!
                let mut branch_defined_regs = BTreeSet::new();
                if let ExitTail::Branch {
                    on_true, on_false, ..
                } = &branch_tail
                {
                    collect_tail_defined_regs(on_true, &mut branch_defined_regs);
                    collect_tail_defined_regs(on_false, &mut branch_defined_regs);
                }

                let mut all_leaf_vals: Vec<Vec<LpvmVal>> = Vec::new();
                collect_leaf_vals(&branch_tail, &mut all_leaf_vals);

                let mut head_outputs = Vec::with_capacity(out_types.len());
                let mut used_names = BTreeSet::new();
                let mut slot_rewrites: Vec<Option<TypedReg>> =
                    Vec::with_capacity(out_types.len());

                for (i, ty) in out_types.iter().enumerate() {
                    let first_val = &all_leaf_vals[0][i];
                    let same_framed_reg = match first_val {
                        LpvmVal::Reg(r)
                            if !branch_defined_regs.contains(r)
                                && !used_names.contains(r)
                                && all_leaf_vals.iter().all(|lv| &lv[i] == first_val) =>
                        {
                            Some(r.clone())
                        }
                        _ => None,
                    };

                    if let Some(r) = same_framed_reg {
                        used_names.insert(r.clone());
                        head_outputs.push(TypedReg::new(r, ty.clone()));
                        slot_rewrites.push(None);
                    } else {
                        let target = self.reg_gen.fresh_reg(&out_stems[i], ty.clone());
                        used_names.insert(target.name.clone());
                        head_outputs.push(target.clone());
                        slot_rewrites.push(Some(target));
                    }
                }

                unify_branch_leaves(&mut branch_tail, &slot_rewrites, self.module);
                (head_outputs, exit_tail_to_lpvm_body(branch_tail))
            }
        }
    }
}

fn collect_leaf_vals(tail: &ExitTail, out: &mut Vec<Vec<LpvmVal>>) {
    match tail {
        ExitTail::Leaf { results, .. } => {
            out.push(
                results
                    .iter()
                    .map(|op| op.as_lpvm_val().expect("non-unit leaf result"))
                    .collect(),
            );
        }
        ExitTail::Branch {
            on_true, on_false, ..
        } => {
            collect_leaf_vals(on_true, out);
            collect_leaf_vals(on_false, out);
        }
    }
}

fn collect_tail_defined_regs(tail: &ExitTail, out: &mut BTreeSet<String>) {
    match tail {
        ExitTail::Leaf { goals, .. } => {
            for g in goals {
                for r in g.defined_regs() {
                    out.insert(r.name.clone());
                }
            }
        }
        ExitTail::Branch {
            goals,
            on_true,
            on_false,
            ..
        } => {
            for g in goals {
                for r in g.defined_regs() {
                    out.insert(r.name.clone());
                }
            }
            collect_tail_defined_regs(on_true, out);
            collect_tail_defined_regs(on_false, out);
        }
    }
}

fn collect_tail_undefined_regs(
    tail: &ExitTail,
    defined: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut local_def = defined.clone();
    match tail {
        ExitTail::Leaf { goals, results } => {
            for g in goals {
                for r in g.input_regs() {
                    if !local_def.contains(r) && !out.contains(&r.to_string()) {
                        out.push(r.to_string());
                    }
                }
                for d in g.defined_regs() {
                    local_def.insert(d.name.clone());
                }
            }
            for op in results {
                if let Some(LpvmVal::Reg(r)) = op.as_lpvm_val() {
                    if !local_def.contains(&r) && !out.contains(&r) {
                        out.push(r);
                    }
                }
            }
        }
        ExitTail::Branch {
            goals,
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            for g in goals {
                for r in g.input_regs() {
                    if !local_def.contains(r) && !out.contains(&r.to_string()) {
                        out.push(r.to_string());
                    }
                }
                for d in g.defined_regs() {
                    local_def.insert(d.name.clone());
                }
            }
            for v in [lhs, rhs] {
                if let Some(r) = v.as_reg() {
                    if !local_def.contains(r) && !out.contains(&r.to_string()) {
                        out.push(r.to_string());
                    }
                }
            }
            collect_tail_undefined_regs(on_true, &local_def, out);
            collect_tail_undefined_regs(on_false, &local_def, out);
        }
    }
}

fn unify_branch_leaves(
    tail: &mut ExitTail,
    slot_rewrites: &[Option<TypedReg>],
    module: &mut ModuleBuilder<'_>,
) {
    match tail {
        ExitTail::Leaf { goals, results } => {
            for (i, rewrite) in slot_rewrites.iter().enumerate() {
                let Some(target_reg) = rewrite else {
                    continue;
                };
                let cur_val = results[i].as_lpvm_val().expect("non-unit leaf val");
                let can_rename_in_place = match &cur_val {
                    LpvmVal::Reg(r) => {
                        let defined_in_leaf = goals
                            .iter()
                            .any(|g| g.defined_regs().iter().any(|d| d.name == *r));
                        let read_in_leaf = goals
                            .iter()
                            .any(|g| g.input_regs().contains(&r.as_str()));
                        let used_in_other_slot = results.iter().enumerate().any(|(j, other)| {
                            j != i
                                && matches!(other, Operand::Val(LpvmVal::Reg(or), _) if or == r)
                        });
                        defined_in_leaf && !read_in_leaf && !used_in_other_slot
                    }
                    _ => false,
                };

                if can_rename_in_place {
                    if let LpvmVal::Reg(old_name) = &cur_val {
                        rename_defined_reg_in_goals(goals, old_name, &target_reg.name);
                        results[i] = Operand::Val(
                            LpvmVal::reg(target_reg.name.clone()),
                            target_reg.ty.clone(),
                        );
                    }
                } else {
                    let id_callee = module.register_id_helper(&target_reg.ty);
                    goals.push(LpvmGoal::Call {
                        callee: id_callee,
                        inputs: vec![cur_val],
                        outputs: vec![target_reg.clone()],
                    });
                    results[i] = Operand::Val(
                        LpvmVal::reg(target_reg.name.clone()),
                        target_reg.ty.clone(),
                    );
                }
            }
        }
        ExitTail::Branch {
            on_true, on_false, ..
        } => {
            unify_branch_leaves(on_true, slot_rewrites, module);
            unify_branch_leaves(on_false, slot_rewrites, module);
        }
    }
}

fn rename_defined_reg_in_goals(goals: &mut [LpvmGoal], old_name: &str, new_name: &str) {
    for goal in goals {
        match goal {
            LpvmGoal::PrimOp { outputs, .. } | LpvmGoal::Call { outputs, .. } => {
                for r in outputs {
                    if r.name == old_name {
                        r.name = new_name.to_string();
                    }
                }
            }
            LpvmGoal::AssertCmp { .. } => {}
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
            LpvmGoal::UnpackInl { out: Some(r), .. }
            | LpvmGoal::UnpackInr { out: Some(r), .. }
            | LpvmGoal::PackInl { sum_out: r, .. }
            | LpvmGoal::PackInr { sum_out: r, .. }
            | LpvmGoal::PackPair { pair_out: r, .. } => {
                if r.name == old_name {
                    r.name = new_name.to_string();
                }
            }
            LpvmGoal::UnpackInl { out: None, .. } | LpvmGoal::UnpackInr { out: None, .. } => {}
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
        }
    }
}

fn exit_tail_to_lpvm_body(tail: ExitTail) -> LpvmBody {
    match tail {
        ExitTail::Leaf { goals, .. } => LpvmBody::done(goals),
        ExitTail::Branch {
            goals,
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => LpvmBody::switch_cmp(
            goals,
            op,
            lhs,
            rhs,
            exit_tail_to_lpvm_body(*on_true),
            exit_tail_to_lpvm_body(*on_false),
        ),
    }
}

fn prepend_goals_to_tail(mut prefix: Vec<LpvmGoal>, tail: ExitTail) -> ExitTail {
    if prefix.is_empty() {
        return tail;
    }
    match tail {
        ExitTail::Leaf { mut goals, results } => {
            prefix.append(&mut goals);
            ExitTail::Leaf {
                goals: prefix,
                results,
            }
        }
        ExitTail::Branch {
            mut goals,
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            prefix.append(&mut goals);
            ExitTail::Branch {
                goals: prefix,
                op,
                lhs,
                rhs,
                on_true,
                on_false,
            }
        }
    }
}

fn map_exit_tail_leaves<F>(tail: ExitTail, rg: &mut RegGen, mut f: F) -> ExitTail
where
    F: FnMut(&mut Vec<LpvmGoal>, Vec<Operand>, &mut RegGen) -> Vec<Operand>,
{
    map_exit_tail_leaves_ref(tail, rg, &mut f)
}

fn map_exit_tail_leaves_ref<F>(tail: ExitTail, rg: &mut RegGen, f: &mut F) -> ExitTail
where
    F: FnMut(&mut Vec<LpvmGoal>, Vec<Operand>, &mut RegGen) -> Vec<Operand>,
{
    match tail {
        ExitTail::Leaf { mut goals, results } => {
            let new_results = f(&mut goals, results, rg);
            ExitTail::Leaf {
                goals,
                results: new_results,
            }
        }
        ExitTail::Branch {
            goals,
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let mut rg_t = rg.clone();
            let mut rg_e = rg.clone();
            let new_t = map_exit_tail_leaves_ref(*on_true, &mut rg_t, f);
            let new_e = map_exit_tail_leaves_ref(*on_false, &mut rg_e, f);
            rg.sync_max(&rg_t);
            rg.sync_max(&rg_e);
            ExitTail::Branch {
                goals,
                op,
                lhs,
                rhs,
                on_true: Box::new(new_t),
                on_false: Box::new(new_e),
            }
        }
    }
}

fn collect_leaf_results(
    include_expr_result: bool,
    expr_op: Operand,
    env: &Env,
    residual_vars: &[(String, PlainType)],
) -> Vec<Operand> {
    let mut out = Vec::new();
    if include_expr_result {
        out.push(expr_op);
    }
    for (v, _) in residual_vars {
        let (val, ty) = env.get(v).expect("residual variable must be live at exit");
        out.push(Operand::Val(val.clone(), ty.clone()));
    }
    out
}

fn pack_tuple_operands(
    items: &[(Operand, PlainType)],
    rg: &mut RegGen,
    goals: &mut Vec<LpvmGoal>,
    stem: &str,
) -> (Operand, PlainType) {
    match items {
        [] => (Operand::Unit, PlainType::unit()),
        [(op, ty)] => (op.clone(), ty.clone()),
        [(head_op, head_ty), rest @ ..] => {
            let (rest_op, rest_ty) = pack_tuple_operands(rest, rg, goals, stem);
            let pair_ty = PlainType::tensor(head_ty.clone(), rest_ty);
            let pair_reg = rg.fresh_reg(stem, pair_ty.clone());
            goals.push(LpvmGoal::PackPair {
                left: head_op.as_lpvm_val().expect("non-unit tuple head"),
                right: rest_op.as_lpvm_val().expect("non-unit tuple tail"),
                pair_out: pair_reg.clone(),
            });
            (
                Operand::Val(LpvmVal::reg(pair_reg.name), pair_ty.clone()),
                pair_ty,
            )
        }
    }
}

fn unpack_tuple_operands(
    packed: Operand,
    tys: &[PlainType],
    rg: &mut RegGen,
    goals: &mut Vec<LpvmGoal>,
) -> Vec<Operand> {
    match tys {
        [] => Vec::new(),
        [_] => vec![packed],
        [head_ty, rest @ ..] => {
            let rest_ty = tuple_type_of_slice(rest);
            let pair_in = match packed {
                Operand::Val(LpvmVal::Reg(r), _) => r,
                _ => unreachable!("packed tuple is always a register"),
            };
            let l_reg = rg.fresh_reg("c", head_ty.clone());
            let r_reg = rg.fresh_reg("z_rest", rest_ty.clone());
            goals.push(LpvmGoal::UnpackPair {
                pair_in,
                left_out: l_reg.clone(),
                right_out: r_reg.clone(),
            });
            let mut out = vec![Operand::Val(LpvmVal::reg(l_reg.name), head_ty.clone())];
            out.extend(unpack_tuple_operands(
                Operand::Val(LpvmVal::reg(r_reg.name), rest_ty),
                rest,
                rg,
                goals,
            ));
            out
        }
    }
}

fn tuple_type_of_slice(tys: &[PlainType]) -> PlainType {
    match tys {
        [] => PlainType::unit(),
        [single] => single.clone(),
        [head, rest @ ..] => PlainType::tensor(head.clone(), tuple_type_of_slice(rest)),
    }
}

fn combine_two_zip_types(a: &PlainType, b: &PlainType) -> PlainType {
    match (a.is_unit_erased(), b.is_unit_erased()) {
        (true, true) => PlainType::unit(),
        (true, false) => b.clone(),
        (false, true) => a.clone(),
        (false, false) => PlainType::tensor(a.clone(), b.clone()),
    }
}

fn combine_two_zip_operands(
    (op_a, ty_a): (&Operand, &PlainType),
    (op_b, ty_b): (&Operand, &PlainType),
    rg: &mut RegGen,
    goals: &mut Vec<LpvmGoal>,
    stem: &str,
) -> (Operand, PlainType) {
    match (ty_a.is_unit_erased(), ty_b.is_unit_erased()) {
        (true, true) => (Operand::Unit, PlainType::unit()),
        (true, false) => (op_b.clone(), ty_b.clone()),
        (false, true) => (op_a.clone(), ty_a.clone()),
        (false, false) => {
            let pair_ty = PlainType::tensor(ty_a.clone(), ty_b.clone());
            let reg = rg.fresh_reg(stem, pair_ty.clone());
            goals.push(LpvmGoal::PackPair {
                left: op_a.as_lpvm_val().expect("non-unit a"),
                right: op_b.as_lpvm_val().expect("non-unit b"),
                pair_out: reg.clone(),
            });
            (Operand::Val(LpvmVal::reg(reg.name), pair_ty.clone()), pair_ty)
        }
    }
}

fn split_two_zip_operands(
    combined: Operand,
    ty_a: &PlainType,
    ty_b: &PlainType,
    rg: &mut RegGen,
    goals: &mut Vec<LpvmGoal>,
) -> (Operand, Operand) {
    match (ty_a.is_unit_erased(), ty_b.is_unit_erased()) {
        (true, true) => (Operand::Unit, Operand::Unit),
        (true, false) => (Operand::Unit, combined),
        (false, true) => (combined, Operand::Unit),
        (false, false) => {
            let pair_in = match combined {
                Operand::Val(LpvmVal::Reg(r), _) => r,
                _ => unreachable!("combined zip is register"),
            };
            let la = rg.fresh_reg("z_a", ty_a.clone());
            let rb = rg.fresh_reg("z_b", ty_b.clone());
            goals.push(LpvmGoal::UnpackPair {
                pair_in,
                left_out: la.clone(),
                right_out: rb.clone(),
            });
            (
                Operand::Val(LpvmVal::reg(la.name), ty_a.clone()),
                Operand::Val(LpvmVal::reg(rb.name), ty_b.clone()),
            )
        }
    }
}

fn bind_env(env: &mut Env, name: &str, op: Operand) -> Option<(LpvmVal, PlainType)> {
    match op {
        Operand::Unit => env.remove(name),
        Operand::Val(v, ty) => env.insert(name.to_string(), (v, ty)),
    }
}

fn restore_env(env: &mut Env, name: &str, saved: Option<(LpvmVal, PlainType)>) {
    match saved {
        Some(entry) => {
            env.insert(name.to_string(), entry);
        }
        None => {
            env.remove(name);
        }
    }
}

fn prim_op_name(op: BinOp, operand_ty: &PlainType) -> &'static str {
    let is_bool = operand_ty == &PlainType::bool_ty();
    match op {
        BinOp::Add => "add_int",
        BinOp::Sub => "sub_int",
        BinOp::Mul => "mul_int",
        BinOp::Lt => "lt_int",
        BinOp::Le => "le_int",
        BinOp::Gt => "gt_int",
        BinOp::Ge => "ge_int",
        BinOp::And => "and_bool",
        BinOp::Or => "or_bool",
        BinOp::Eq => {
            if is_bool {
                "eq_bool"
            } else {
                "eq_int"
            }
        }
        BinOp::Ne => {
            if is_bool {
                "ne_bool"
            } else {
                "ne_int"
            }
        }
    }
}

fn expr_stem(expr: &TypedExpr) -> Option<&str> {
    match &expr.kind {
        TypedExprKind::Var { name, .. } => Some(name.as_str()),
        _ => None,
    }
}

fn lens_stem(lens: &TypedLens) -> Option<&str> {
    match &lens.kind {
        TypedLensKind::Var { name, .. } => Some(name.as_str()),
        TypedLensKind::Fst { inner, .. } | TypedLensKind::Snd { inner, .. } => lens_stem(inner),
        _ => None,
    }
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
    } else if trimmed.chars().next().unwrap().is_ascii_digit() {
        format!("t_{}", trimmed)
    } else {
        trimmed.to_string()
    }
}

fn needed_mid_vars_for_put(
    mid_env: &Env,
    put_var: &str,
    put_body: &TypedExpr,
) -> Vec<(String, PlainType)> {
    let mut bound = BTreeSet::new();
    bound.insert(put_var.to_string());
    let mut used = BTreeSet::new();
    collect_used_vars_expr(put_body, &bound, &mut used);

    let mut out = Vec::new();
    for (v, (_, ty)) in mid_env {
        if used.contains(v) {
            out.push((v.clone(), ty.clone()));
        }
    }
    out
}

fn collect_used_vars_expr(
    expr: &TypedExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Int(_)
        | TypedExprKind::Bool(_)
        | TypedExprKind::Bytes(_) => {}
        TypedExprKind::Var { name, .. } => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        TypedExprKind::BinOp { lhs, rhs, .. } | TypedExprKind::Pair(lhs, rhs) => {
            collect_used_vars_expr(lhs, bound, out);
            collect_used_vars_expr(rhs, bound, out);
        }
        TypedExprKind::Assign { target, value } => {
            collect_used_vars_expr(value, bound, out);
            collect_used_vars_lens(target, bound, out);
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    TypedCallArg::Val(e) => collect_used_vars_expr(e, bound, out),
                    TypedCallArg::Lens(u) => collect_used_vars_lens(u, bound, out),
                }
            }
        }
        TypedExprKind::Let { name, value, body } => {
            collect_used_vars_expr(value, bound, out);
            let mut nb = bound.clone();
            nb.insert(name.clone());
            collect_used_vars_expr(body, &nb, out);
        }
        TypedExprKind::LetPair {
            left,
            right,
            value,
            body,
            ..
        } => {
            collect_used_vars_expr(value, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_used_vars_expr(body, &nb, out);
        }
        TypedExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
            ..
        } => {
            collect_used_vars_lens(scrutinee, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_used_vars_expr(body, &nb, out);
        }
        TypedExprKind::Inl { val, .. }
        | TypedExprKind::Inr { val, .. }
        | TypedExprKind::PromoteShared(val) => {
            collect_used_vars_expr(val, bound, out);
        }
        TypedExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_used_vars_expr(cond, bound, out);
            collect_used_vars_expr(then_br, bound, out);
            collect_used_vars_expr(else_br, bound, out);
        }
        TypedExprKind::CaseSum {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
            ..
        } => {
            collect_used_vars_expr(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_used_vars_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_used_vars_expr(right_br, &rb, out);
        }
        TypedExprKind::CaseSumLens {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
            ..
        } => {
            collect_used_vars_lens(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_used_vars_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_used_vars_expr(right_br, &rb, out);
        }
        TypedExprKind::Closure {
            captures,
            param_name,
            body,
            ..
        } => {
            for (c, _) in captures {
                if !bound.contains(c) {
                    out.insert(c.clone());
                }
            }
            let mut nb = bound.clone();
            nb.insert(param_name.clone());
            collect_used_vars_expr(body, &nb, out);
        }
        TypedExprKind::ApplyClosure { func, arg, .. } => {
            collect_used_vars_expr(func, bound, out);
            match arg.as_ref() {
                TypedCallArg::Val(e) => collect_used_vars_expr(e, bound, out),
                TypedCallArg::Lens(u) => collect_used_vars_lens(u, bound, out),
            }
        }
    }
}

fn collect_used_vars_lens(
    lens: &TypedLens,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &lens.kind {
        TypedLensKind::Var { name, .. } => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        TypedLensKind::Fst { inner, .. } | TypedLensKind::Snd { inner, .. } => {
            collect_used_vars_lens(inner, bound, out);
        }
        TypedLensKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            collect_used_vars_expr(get_expr, bound, out);
            let mut nb = bound.clone();
            nb.insert(put_var.clone());
            collect_used_vars_expr(put_body, &nb, out);
        }
        TypedLensKind::CallLens { args, .. } => {
            for a in args {
                match a {
                    TypedCallArg::Val(e) => collect_used_vars_expr(e, bound, out),
                    TypedCallArg::Lens(u) => collect_used_vars_lens(u, bound, out),
                }
            }
        }
        TypedLensKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
            ..
        } => {
            collect_used_vars_lens(scrutinee, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_used_vars_lens(body, &nb, out);
        }
        TypedLensKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            collect_used_vars_expr(cond, bound, out);
            collect_used_vars_lens(then_lens, bound, out);
            collect_used_vars_lens(else_lens, bound, out);
        }
    }
}

fn collect_assigned_vars_expr(
    expr: &TypedExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Int(_)
        | TypedExprKind::Bool(_)
        | TypedExprKind::Bytes(_)
        | TypedExprKind::Var { .. } => {}
        TypedExprKind::BinOp { lhs, rhs, .. } | TypedExprKind::Pair(lhs, rhs) => {
            collect_assigned_vars_expr(lhs, bound, out);
            collect_assigned_vars_expr(rhs, bound, out);
        }
        TypedExprKind::Assign { target, value } => {
            collect_assigned_vars_expr(value, bound, out);
            collect_assigned_vars_lens(target, bound, out);
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    TypedCallArg::Val(e) => collect_assigned_vars_expr(e, bound, out),
                    TypedCallArg::Lens(u) => collect_assigned_vars_lens(u, bound, out),
                }
            }
        }
        TypedExprKind::Let { name, value, body } => {
            collect_assigned_vars_expr(value, bound, out);
            let mut nb = bound.clone();
            nb.insert(name.clone());
            collect_assigned_vars_expr(body, &nb, out);
        }
        TypedExprKind::LetPair {
            left,
            right,
            value,
            body,
            ..
        } => {
            collect_assigned_vars_expr(value, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_assigned_vars_expr(body, &nb, out);
        }
        TypedExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
            ..
        } => {
            collect_assigned_vars_lens(scrutinee, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_assigned_vars_expr(body, &nb, out);
        }
        TypedExprKind::Inl { val, .. }
        | TypedExprKind::Inr { val, .. }
        | TypedExprKind::PromoteShared(val) => {
            collect_assigned_vars_expr(val, bound, out);
        }
        TypedExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_assigned_vars_expr(cond, bound, out);
            collect_assigned_vars_expr(then_br, bound, out);
            collect_assigned_vars_expr(else_br, bound, out);
        }
        TypedExprKind::CaseSum {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
            ..
        } => {
            collect_assigned_vars_expr(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_assigned_vars_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_assigned_vars_expr(right_br, &rb, out);
        }
        TypedExprKind::CaseSumLens {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
            ..
        } => {
            collect_assigned_vars_lens(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_assigned_vars_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_assigned_vars_expr(right_br, &rb, out);
        }
        TypedExprKind::Closure { .. } => {}
        TypedExprKind::ApplyClosure { func, arg, .. } => {
            collect_assigned_vars_expr(func, bound, out);
            match arg.as_ref() {
                TypedCallArg::Val(e) => collect_assigned_vars_expr(e, bound, out),
                TypedCallArg::Lens(u) => collect_assigned_vars_lens(u, bound, out),
            }
        }
    }
}

fn collect_assigned_vars_lens(
    lens: &TypedLens,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &lens.kind {
        TypedLensKind::Var { name, .. } => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        TypedLensKind::Fst { inner, .. } | TypedLensKind::Snd { inner, .. } => {
            collect_assigned_vars_lens(inner, bound, out);
        }
        TypedLensKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            collect_assigned_vars_expr(get_expr, bound, out);
            let mut nb = bound.clone();
            nb.insert(put_var.clone());
            collect_assigned_vars_expr(put_body, &nb, out);
        }
        TypedLensKind::CallLens { args, .. } => {
            for a in args {
                match a {
                    TypedCallArg::Val(e) => collect_assigned_vars_expr(e, bound, out),
                    TypedCallArg::Lens(u) => collect_assigned_vars_lens(u, bound, out),
                }
            }
        }
        TypedLensKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
            ..
        } => {
            collect_assigned_vars_lens(scrutinee, bound, out);
            let mut nb = bound.clone();
            nb.insert(left.clone());
            nb.insert(right.clone());
            collect_assigned_vars_lens(body, &nb, out);
        }
        TypedLensKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            collect_assigned_vars_expr(cond, bound, out);
            collect_assigned_vars_lens(then_lens, bound, out);
            collect_assigned_vars_lens(else_lens, bound, out);
        }
    }
}
