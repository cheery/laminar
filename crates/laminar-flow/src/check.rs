//! Bidirectional `λ_F⁰` Flow Typechecker & Elaborator (`specs/001-flow-to-lpvm.md` §1).
//!
//! Tracks stateful variable contexts (`Live`, `Dead`, `Locked`, plus `FlowParam` /
//! `LensFocus` ownership provenance) and emits canonical [`Diagnostic`] records
//! with concrete local repair actions (`specs/000-spec-standard.md` §2).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{Diagnostic, FlowType, ParamType, PlainType, RetType, Span};

use crate::ast::{
    BinOp, CallArg, FlowBody, FlowModule, FlowProcDecl, LensExpr, LensExprKind, ProcParam,
};
use crate::ast::{Expr, ExprKind};

// Diagnostic error codes mandated by `specs/000` and `specs/001`.
pub const E_FLOW_USE_AFTER_CONSUME: &str = "E-FLOW-USE-AFTER-CONSUME";
pub const E_FLOW_BORROW_CONFLICT: &str = "E-FLOW-BORROW-CONFLICT";
pub const E_FLOW_LOCKED_BY_LENS: &str = "E-FLOW-LOCKED-BY-LENS";
pub const E_FLOW_BRANCH_MISMATCH: &str = "E-FLOW-BRANCH-MISMATCH";
pub const E_FLOW_CLOSURE_BORROW: &str = "E-FLOW-CLOSURE-BORROW";
pub const E_FLOW_UNCONSUMED_LINEAR: &str = "E-FLOW-UNCONSUMED-LINEAR";
pub const E_FLOW_RESIDUAL_MISMATCH: &str = "E-FLOW-RESIDUAL-MISMATCH";
pub const E_FLOW_TYPE_MISMATCH: &str = "E-FLOW-TYPE-MISMATCH";

const FLOW_BLIND_SPOT: &str =
    "Enforces single-consumer linearity and disjoint borrows along terminating paths, not recursion termination.";

/// Ownership provenance of an in-scope variable in `Γ`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VarOrigin {
    /// Owned local binding (`let`, `LetPair`, `CaseSum`) or value parameter `A` (`A / 1`).
    Local { decl_span: Span },
    /// Procedure flow lens parameter `A / A'` (`T01`: cannot be captured by an escaping closure,
    /// and must exit the procedure with `required_exit_ty`).
    FlowParam {
        param_span: Span,
        initial_ty: PlainType,
        required_exit_ty: PlainType,
    },
    /// Unpacked focus variable bound by an active `LetPairLens` or `CaseSumLens`.
    LensFocus { bind_span: Span },
}

/// Compile-time state of an in-scope variable in `Γ` (`specs/001-flow-to-lpvm.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VarState {
    /// Variable holds a live plain value of type `PlainType`.
    Live(PlainType),
    /// Variable has been consumed (`x†(span)`).
    Dead {
        consumed_at: Span,
        former_ty: PlainType,
        consumed_by: Option<String>,
    },
    /// Variable is locked (`x🔒(span, A)`) by an enclosing active lens destructuring block.
    Locked {
        locked_at: Span,
        locked_by: String,
        ty: PlainType,
    },
}

/// Full context entry combining ownership provenance and current compile-time state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarEntry {
    pub origin: VarOrigin,
    pub state: VarState,
}

/// Elaborated procedure signature in a checked module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcSig {
    pub params: Vec<ParamType>,
    pub ret: RetType,
    pub is_extern: bool,
    pub span: Span,
}

/// Type-elaborated `λ_F⁰` module ready for deterministic `LPVM_L` lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedModule {
    pub sigs: BTreeMap<String, ProcSig>,
    pub procs: Vec<TypedProc>,
}

/// Type-elaborated user procedure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedProc {
    pub name: String,
    pub params: Vec<ProcParam>,
    pub ret: RetType,
    pub body: TypedFlowBody,
    pub span: Span,
}

/// Elaborated procedure body (`Plain` value expression or `Lens` expression).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedFlowBody {
    Plain(TypedExpr),
    Lens(TypedLens),
}

/// Elaborated call argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedCallArg {
    Val(TypedExpr),
    Lens(TypedLens),
}

/// Elaborated value expression annotated with its synthesized [`PlainType`] and
/// post-evaluation live variable types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedExpr {
    pub ty: PlainType,
    pub span: Span,
    pub post_live: BTreeMap<String, PlainType>,
    pub kind: TypedExprKind,
}

/// Elaborated expression variants carrying static type and linearity metadata for lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedExprKind {
    Unit,
    Int(i64),
    Bool(bool),
    Bytes(Vec<u8>),
    Var {
        name: String,
        consumed: bool,
    },
    BinOp {
        op: BinOp,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
        operand_ty: PlainType,
    },
    Assign {
        target: Box<TypedLens>,
        value: Box<TypedExpr>,
    },
    Call {
        callee: String,
        args: Vec<TypedCallArg>,
        sig_params: Vec<ParamType>,
    },
    Let {
        name: String,
        value: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    LetPair {
        left: String,
        left_ty: PlainType,
        right: String,
        right_ty: PlainType,
        value: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    LetPairLens {
        left: String,
        left_before: PlainType,
        left_after: PlainType,
        right: String,
        right_before: PlainType,
        right_after: PlainType,
        scrutinee: Box<TypedLens>,
        body: Box<TypedExpr>,
    },
    Pair(Box<TypedExpr>, Box<TypedExpr>),
    Inl {
        val: Box<TypedExpr>,
        sum_ty: PlainType,
    },
    Inr {
        val: Box<TypedExpr>,
        sum_ty: PlainType,
    },
    If {
        cond: Box<TypedExpr>,
        then_br: Box<TypedExpr>,
        else_br: Box<TypedExpr>,
    },
    CaseSum {
        scrutinee: Box<TypedExpr>,
        left_var: String,
        left_ty: PlainType,
        left_br: Box<TypedExpr>,
        right_var: String,
        right_ty: PlainType,
        right_br: Box<TypedExpr>,
    },
    CaseSumLens {
        scrutinee: Box<TypedLens>,
        left_var: String,
        left_before: PlainType,
        left_after: PlainType,
        left_br: Box<TypedExpr>,
        right_var: String,
        right_before: PlainType,
        right_after: PlainType,
        right_br: Box<TypedExpr>,
        sum_after: PlainType,
    },
    Closure {
        site_id: usize,
        captures: Vec<(String, PlainType)>,
        param_name: String,
        param_ty: ParamType,
        ret_ty: PlainType,
        body: Box<TypedExpr>,
    },
    ApplyClosure {
        func: Box<TypedExpr>,
        is_shared_fn: bool,
        param_ty: ParamType,
        ret_ty: PlainType,
        arg: Box<TypedCallArg>,
    },
    PromoteShared(Box<TypedExpr>),
}

/// Elaborated lens expression annotated with its [`FlowType`] (`before / after`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedLens {
    pub flow: FlowType,
    pub span: Span,
    pub kind: TypedLensKind,
}

/// Elaborated lens variants carrying static focus/residual types for two-tier lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedLensKind {
    Var {
        name: String,
        resurrected: bool,
    },
    Fst {
        inner: Box<TypedLens>,
        right_ty: PlainType,
    },
    Snd {
        inner: Box<TypedLens>,
        left_ty: PlainType,
    },
    LensLit {
        get_expr: Box<TypedExpr>,
        mid_live: BTreeMap<String, PlainType>,
        put_var: String,
        put_ty: PlainType,
        put_body: Box<TypedExpr>,
    },
    CallLens {
        callee: String,
        args: Vec<TypedCallArg>,
        sig_params: Vec<ParamType>,
    },
    LetPairLens {
        left: String,
        left_before: PlainType,
        left_after: PlainType,
        right: String,
        right_before: PlainType,
        right_after: PlainType,
        scrutinee: Box<TypedLens>,
        body: Box<TypedLens>,
    },
    IfLens {
        cond: Box<TypedExpr>,
        then_lens: Box<TypedLens>,
        else_lens: Box<TypedLens>,
    },
}

/// Typechecks and elaborates a [`FlowModule`], returning either a [`CheckedModule`]
/// or one or more structured repair [`Diagnostic`]s.
pub fn typecheck_module(module: &FlowModule) -> Result<CheckedModule, Vec<Diagnostic>> {
    let mut sigs = BTreeMap::new();
    let mut diagnostics = Vec::new();

    for ext in &module.externs {
        if sigs.contains_key(&ext.name) {
            diagnostics.push(
                Diagnostic::new(
                    E_FLOW_TYPE_MISMATCH,
                    ext.span.clone(),
                    format!("Duplicate procedure declaration `{}`.", ext.name),
                )
                .with_repair(format!(
                    "Rename `{}` or remove the duplicate extern declaration",
                    ext.name
                ))
                .with_blind_spot(FLOW_BLIND_SPOT),
            );
        } else {
            sigs.insert(
                ext.name.clone(),
                ProcSig {
                    params: ext.params.iter().map(|p| p.ty.clone()).collect(),
                    ret: ext.ret.clone(),
                    is_extern: true,
                    span: ext.span.clone(),
                },
            );
        }
    }

    for proc_decl in &module.procs {
        if sigs.contains_key(&proc_decl.name) {
            diagnostics.push(
                Diagnostic::new(
                    E_FLOW_TYPE_MISMATCH,
                    proc_decl.span.clone(),
                    format!("Duplicate procedure declaration `{}`.", proc_decl.name),
                )
                .with_repair(format!(
                    "Give procedure `{}` a unique name within the module",
                    proc_decl.name
                ))
                .with_blind_spot(FLOW_BLIND_SPOT),
            );
        } else {
            sigs.insert(
                proc_decl.name.clone(),
                ProcSig {
                    params: proc_decl.params.iter().map(|p| p.ty.clone()).collect(),
                    ret: proc_decl.ret.clone(),
                    is_extern: false,
                    span: proc_decl.span.clone(),
                },
            );
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }

    let mut next_closure_id = 0usize;
    let mut typed_procs = Vec::with_capacity(module.procs.len());

    for proc_decl in &module.procs {
        let mut checker = Checker {
            sigs: &sigs,
            next_closure_id: &mut next_closure_id,
            vars: BTreeMap::new(),
            current_consumer: None,
        };
        match checker.check_proc(proc_decl) {
            Ok(tp) => typed_procs.push(tp),
            Err(diags) => diagnostics.extend(diags),
        }
    }

    if diagnostics.is_empty() {
        Ok(CheckedModule {
            sigs,
            procs: typed_procs,
        })
    } else {
        Err(diagnostics)
    }
}

/// Validates a [`FlowModule`] without returning the elaborated tree.
pub fn check_module(module: &FlowModule) -> Result<(), Vec<Diagnostic>> {
    typecheck_module(module).map(|_| ())
}

#[derive(Debug)]
struct Checker<'a> {
    sigs: &'a BTreeMap<String, ProcSig>,
    // Shared counter handled via local copy/bump during sequential checking;
    // for branch clones we pass a local counter and sync back.
    next_closure_id: &'a mut usize,
    vars: BTreeMap<String, VarEntry>,
    current_consumer: Option<String>,
}

/// Half-checked lens produced by the `get` phase (`synth_lens_get`), awaiting the
/// consumer's replacement type `after_ty` in `finish_lens_put`.
enum PendingLens {
    Var {
        name: String,
        span: Span,
        before_ty: PlainType,
        resurrected: bool,
    },
    Fst {
        span: Span,
        left_before: PlainType,
        right_ty: PlainType,
        inner: Box<PendingLens>,
    },
    Snd {
        span: Span,
        left_ty: PlainType,
        right_before: PlainType,
        inner: Box<PendingLens>,
    },
    LensLit {
        span: Span,
        before_ty: PlainType,
        typed_get: TypedExpr,
        mid_live: BTreeMap<String, PlainType>,
        put_var: String,
        put_ty: PlainType,
        put_body: Expr,
    },
    CallLens {
        span: Span,
        callee: String,
        sig_params: Vec<ParamType>,
        ret_flow: FlowType,
        pending_args: Vec<PendingCallArg>,
    },
    LetPairLens {
        span: Span,
        left: String,
        left_before: PlainType,
        right: String,
        right_before: PlainType,
        saved_outer_left: Option<VarEntry>,
        saved_outer_right: Option<VarEntry>,
        saved_locked_mid: BTreeMap<String, VarEntry>,
        scrutinee: Box<PendingLens>,
        body: Box<PendingLens>,
    },
    IfLens {
        span: Span,
        before_ty: PlainType,
        typed_cond: TypedExpr,
        then_vars: BTreeMap<String, VarEntry>,
        then_pending: Box<PendingLens>,
        else_vars: BTreeMap<String, VarEntry>,
        else_pending: Box<PendingLens>,
    },
}

enum PendingCallArg {
    Val(Box<TypedExpr>),
    Lens {
        pending: Box<PendingLens>,
        after_ty: PlainType,
    },
}

impl PendingLens {
    fn before_ty(&self) -> PlainType {
        match self {
            Self::Var { before_ty, .. }
            | Self::LensLit { before_ty, .. }
            | Self::IfLens { before_ty, .. } => before_ty.clone(),
            Self::Fst { left_before, .. } => left_before.clone(),
            Self::Snd { right_before, .. } => right_before.clone(),
            Self::CallLens { ret_flow, .. } => ret_flow.before.clone(),
            Self::LetPairLens { body, .. } => body.before_ty(),
        }
    }
}

impl<'a> Checker<'a> {
    fn live_plain_types(&self) -> BTreeMap<String, PlainType> {
        let mut out = BTreeMap::new();
        for (name, entry) in &self.vars {
            if let VarState::Live(ty) = &entry.state {
                out.insert(name.clone(), ty.clone());
            }
        }
        out
    }

    fn check_proc(&mut self, proc_decl: &FlowProcDecl) -> Result<TypedProc, Vec<Diagnostic>> {
        let mut seen_params = BTreeSet::new();
        for p in &proc_decl.params {
            if !seen_params.insert(p.name.clone()) {
                return Err(vec![Diagnostic::new(
                    E_FLOW_TYPE_MISMATCH,
                    p.span.clone(),
                    format!(
                        "Duplicate parameter `{}` in procedure `{}`.",
                        p.name, proc_decl.name
                    ),
                )
                .with_repair(format!("Give each parameter of `{}` a distinct name", proc_decl.name))
                .with_blind_spot(FLOW_BLIND_SPOT)]);
            }

            let entry = match &p.ty {
                ParamType::Value(pty) => VarEntry {
                    origin: VarOrigin::Local {
                        decl_span: p.span.clone(),
                    },
                    state: VarState::Live(pty.clone()),
                },
                ParamType::Flow(ft) => VarEntry {
                    origin: VarOrigin::FlowParam {
                        param_span: p.span.clone(),
                        initial_ty: ft.before.clone(),
                        required_exit_ty: ft.after.clone(),
                    },
                    state: VarState::Live(ft.before.clone()),
                },
            };
            self.vars.insert(p.name.clone(), entry);
        }

        let typed_body = match (&proc_decl.ret, &proc_decl.body) {
            (RetType::Plain(expected_ret), FlowBody::Plain(expr)) => {
                let typed_expr = self.check_expr(expr, expected_ret)?;
                TypedFlowBody::Plain(typed_expr)
            }
            (RetType::Flow(expected_flow), FlowBody::Lens(lens_expr)) => {
                let pending = self.synth_lens_get(lens_expr)?;
                if pending.before_ty() != expected_flow.before {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens_expr.span.clone(),
                        format!(
                            "Lens procedure `{}` focuses on `{}`, but return signature expects `{}`.",
                            proc_decl.name,
                            pending.before_ty(),
                            expected_flow
                        ),
                    )
                    .with_repair(format!(
                        "Return a lens focusing on `{}` or update `{}` return type to `{} / {}`",
                        expected_flow.before,
                        proc_decl.name,
                        pending.before_ty(),
                        expected_flow.after
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                let typed_lens = self.finish_lens_put(pending, &expected_flow.after)?;
                TypedFlowBody::Lens(typed_lens)
            }
            (RetType::Plain(expected_ret), FlowBody::Lens(lens_expr)) => {
                return Err(vec![Diagnostic::new(
                    E_FLOW_TYPE_MISMATCH,
                    lens_expr.span.clone(),
                    format!(
                        "Procedure `{}` declares plain return type `{}`, but body is a flow lens.",
                        proc_decl.name, expected_ret
                    ),
                )
                .with_repair(format!(
                    "Return a plain `{}` value expression or change `{}` return type to a flow lens `A / A'`",
                    expected_ret, proc_decl.name
                ))
                .with_blind_spot(FLOW_BLIND_SPOT)]);
            }
            (RetType::Flow(expected_flow), FlowBody::Plain(expr)) => {
                return Err(vec![Diagnostic::new(
                    E_FLOW_TYPE_MISMATCH,
                    expr.span.clone(),
                    format!(
                        "Procedure `{}` declares lens return type `{}`, but body is a plain expression.",
                        proc_decl.name, expected_flow
                    ),
                )
                .with_repair(format!(
                    "Return a lens expression (e.g., `~x` or `lens ...`) of type `{}`",
                    expected_flow
                ))
                .with_blind_spot(FLOW_BLIND_SPOT)]);
            }
        };

        // Check scope exit invariants on all parameters!
        let mut exit_diags = Vec::new();
        for p in &proc_decl.params {
            if let Some(entry) = self.vars.get(&p.name) {
                match (&entry.origin, &entry.state) {
                    (VarOrigin::Local { .. }, VarState::Live(ty)) if ty.is_linear() => {
                        exit_diags.push(
                            Diagnostic::new(
                                E_FLOW_UNCONSUMED_LINEAR,
                                p.span.clone(),
                                format!(
                                    "Linear value parameter `{}` (`{}`) is still live at exit of `{}`.",
                                    p.name, ty, proc_decl.name
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Consume `{}` before `{}` returns (e.g., pass `{}` to a destructor or return it)",
                                    p.name, proc_decl.name, p.name
                                ),
                                format!(
                                    "change parameter `{}` to a non-destructive flow borrow `{} / {}`",
                                    p.name, ty, ty
                                ),
                            ])
                            .with_blind_spot(FLOW_BLIND_SPOT),
                        );
                    }
                    (
                        VarOrigin::FlowParam {
                            initial_ty,
                            required_exit_ty,
                            ..
                        },
                        state,
                    ) => {
                        if required_exit_ty.is_unit_erased() {
                            if let VarState::Live(actual_ty) = state {
                                if !actual_ty.is_unit_erased() {
                                    exit_diags.push(
                                        Diagnostic::new(
                                            E_FLOW_RESIDUAL_MISMATCH,
                                            proc_decl.span.clone(),
                                            format!(
                                                "Flow parameter `{}` (`{} / 1`) exits `{}` with live type `{}` instead of `1`.",
                                                p.name, initial_ty, proc_decl.name, actual_ty
                                            ),
                                        )
                                        .with_repair(format!(
                                            "Consume `{}` before returning or change parameter `{}` to `{} / {}`",
                                            p.name, p.name, initial_ty, actual_ty
                                        ))
                                        .with_blind_spot(FLOW_BLIND_SPOT),
                                    );
                                }
                            }
                        } else {
                            match state {
                                VarState::Live(actual_ty) if actual_ty == required_exit_ty => {}
                                VarState::Live(actual_ty) => {
                                    exit_diags.push(
                                        Diagnostic::new(
                                            E_FLOW_RESIDUAL_MISMATCH,
                                            proc_decl.span.clone(),
                                            format!(
                                                "Flow parameter `{}` (`{} / {}`) exits `{}` with type `{}`, expected residual `{}`.",
                                                p.name, initial_ty, required_exit_ty, proc_decl.name, actual_ty, required_exit_ty
                                            ),
                                        )
                                        .with_repairs([
                                            format!(
                                                "Transition `~{}` to `{}` before returning from `{}`",
                                                p.name, required_exit_ty, proc_decl.name
                                            ),
                                            format!(
                                                "update parameter `{}` signature to `{} / {}`",
                                                p.name, initial_ty, actual_ty
                                            ),
                                        ])
                                        .with_blind_spot(FLOW_BLIND_SPOT),
                                    );
                                }
                                VarState::Dead { consumed_at, .. } => {
                                    exit_diags.push(
                                        Diagnostic::new(
                                            E_FLOW_RESIDUAL_MISMATCH,
                                            proc_decl.span.clone(),
                                            format!(
                                                "Flow parameter `{}` (`{} / {}`) was consumed at `{}` (`{}†`), leaving `1` instead of required residual `{}`.",
                                                p.name, initial_ty, required_exit_ty, consumed_at, p.name, required_exit_ty
                                            ),
                                        )
                                        .with_repairs([
                                            format!(
                                                "Borrow `~{}` instead of consuming `{}` at `{}`",
                                                p.name, p.name, consumed_at
                                            ),
                                            format!(
                                                "resurrect `~{} := new_val` with a `{}` value before returning",
                                                p.name, required_exit_ty
                                            ),
                                            format!(
                                                "change parameter `{}` to owned `{}` (`{} / 1`)",
                                                p.name, initial_ty, initial_ty
                                            ),
                                        ])
                                        .with_blind_spot(FLOW_BLIND_SPOT),
                                    );
                                }
                                VarState::Locked { locked_at, .. } => {
                                    exit_diags.push(
                                        Diagnostic::new(
                                            E_FLOW_LOCKED_BY_LENS,
                                            proc_decl.span.clone(),
                                            format!(
                                                "Flow parameter `{}` remained locked (`{}🔒` from `{}`) at procedure exit.",
                                                p.name, p.name, locked_at
                                            ),
                                        )
                                        .with_repair(format!(
                                            "Ensure the lens borrow over `{}` closes before returning",
                                            p.name
                                        ))
                                        .with_blind_spot(FLOW_BLIND_SPOT),
                                    );
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if !exit_diags.is_empty() {
            return Err(exit_diags);
        }

        Ok(TypedProc {
            name: proc_decl.name.clone(),
            params: proc_decl.params.clone(),
            ret: proc_decl.ret.clone(),
            body: typed_body,
            span: proc_decl.span.clone(),
        })
    }

    fn check_expr(
        &mut self,
        expr: &Expr,
        expected: &PlainType,
    ) -> Result<TypedExpr, Vec<Diagnostic>> {
        let typed = self.synth_expr(expr)?;
        if &typed.ty != expected {
            return Err(vec![Diagnostic::new(
                E_FLOW_TYPE_MISMATCH,
                expr.span.clone(),
                format!(
                    "Expected expression of type `{}`, but synthesized `{}`.",
                    expected, typed.ty
                ),
            )
            .with_repair(format!(
                "Change expression at `{}` to produce `{}` or update the enclosing type annotation to `{}`",
                expr.span, expected, typed.ty
            ))
            .with_blind_spot(FLOW_BLIND_SPOT)]);
        }
        Ok(typed)
    }

    fn synth_expr(&mut self, expr: &Expr) -> Result<TypedExpr, Vec<Diagnostic>> {
        let (ty, kind) = match &expr.kind {
            ExprKind::Unit => (PlainType::unit(), TypedExprKind::Unit),
            ExprKind::Int(v) => (PlainType::int(), TypedExprKind::Int(*v)),
            ExprKind::Bool(b) => (PlainType::bool_ty(), TypedExprKind::Bool(*b)),
            ExprKind::Bytes(bytes) => (
                PlainType::shared(PlainType::resource("Bytes")),
                TypedExprKind::Bytes(bytes.clone()),
            ),

            ExprKind::Var(name) => {
                let consumer = self.current_consumer.clone();
                let entry = self.vars.get_mut(name).ok_or_else(|| {
                    vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!("Unbound variable `{}`.", name),
                    )
                    .with_repair(format!(
                        "Bind `{}` via `let {} = ...` or add `{}` to the procedure parameters",
                        name, name, name
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]
                })?;

                match &entry.state {
                    VarState::Locked {
                        locked_at,
                        locked_by,
                        ty,
                    } => {
                        return Err(vec![locked_var_diagnostic(
                            name,
                            &expr.span,
                            locked_at,
                            locked_by,
                            ty,
                        )]);
                    }
                    VarState::Dead {
                        consumed_at,
                        former_ty,
                        consumed_by,
                    } => {
                        return Err(vec![use_after_consume_diagnostic(
                            name,
                            &expr.span,
                            consumed_at,
                            former_ty,
                            consumed_by.as_deref(),
                            consumer.as_deref(),
                        )]);
                    }
                    VarState::Live(ty) => {
                        let out_ty = ty.clone();
                        let consumed = out_ty.is_linear();
                        if consumed {
                            entry.state = VarState::Dead {
                                consumed_at: expr.span.clone(),
                                former_ty: out_ty.clone(),
                                consumed_by: consumer,
                            };
                        }
                        (out_ty, TypedExprKind::Var {
                            name: name.clone(),
                            consumed,
                        })
                    }
                }
            }

            ExprKind::BinOp { op, lhs, rhs } => {
                let typed_lhs = self.synth_expr(lhs)?;
                let typed_rhs = self.synth_expr(rhs)?;
                let (operand_ty, out_ty) = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        self.expect_scalar_pair(&expr.span, *op, &typed_lhs, &typed_rhs, &PlainType::int())?;
                        (PlainType::int(), PlainType::int())
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        self.expect_scalar_pair(&expr.span, *op, &typed_lhs, &typed_rhs, &PlainType::int())?;
                        (PlainType::int(), PlainType::bool_ty())
                    }
                    BinOp::And | BinOp::Or => {
                        self.expect_scalar_pair(
                            &expr.span,
                            *op,
                            &typed_lhs,
                            &typed_rhs,
                            &PlainType::bool_ty(),
                        )?;
                        (PlainType::bool_ty(), PlainType::bool_ty())
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if typed_lhs.ty != typed_rhs.ty
                            || (typed_lhs.ty != PlainType::int()
                                && typed_lhs.ty != PlainType::bool_ty())
                        {
                            return Err(vec![Diagnostic::new(
                                E_FLOW_TYPE_MISMATCH,
                                expr.span.clone(),
                                format!(
                                    "Comparison `{}` requires matching `Int` or `Bool` operands, found `{}` and `{}`.",
                                    op, typed_lhs.ty, typed_rhs.ty
                                ),
                            )
                            .with_repair(
                                "Ensure both operands of equality comparison have type `Int` or both have type `Bool`",
                            )
                            .with_blind_spot(FLOW_BLIND_SPOT)]);
                        }
                        (typed_lhs.ty.clone(), PlainType::bool_ty())
                    }
                };
                (
                    out_ty,
                    TypedExprKind::BinOp {
                        op: *op,
                        lhs: Box::new(typed_lhs),
                        rhs: Box::new(typed_rhs),
                        operand_ty,
                    },
                )
            }

            ExprKind::Assign { target, value } => {
                // `specs/001` §1.3 `Assign`: synthesize `value => B` first, then `target <= (?A / B)`!
                let typed_val = self.synth_expr(value)?;
                let pending = self.synth_lens_get(target)?;
                let displaced_ty = pending.before_ty();
                let typed_lens = self.finish_lens_put(pending, &typed_val.ty)?;
                (
                    displaced_ty,
                    TypedExprKind::Assign {
                        target: Box::new(typed_lens),
                        value: Box::new(typed_val),
                    },
                )
            }

            ExprKind::Call { callee, args } => {
                let sig = self.sigs.get(callee).cloned().ok_or_else(|| {
                    vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!("Call to undeclared procedure `{}`.", callee),
                    )
                    .with_repair(format!(
                        "Declare `extern proc {}(...)` or `proc {}(...)` in the module",
                        callee, callee
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]
                })?;

                let ret_ty = match &sig.ret {
                    RetType::Plain(plain) => plain.clone(),
                    RetType::Flow(ft) => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            expr.span.clone(),
                            format!(
                                "Procedure `{}` returns a lens `{}`, which cannot be used directly as a plain value expression.",
                                callee, ft
                            ),
                        )
                        .with_repair(format!(
                            "Pass `~{}(...)` as a lens argument or assign through `{}(...) := new_val`",
                            callee, callee
                        ))
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let typed_args = self.check_call_args(callee, &expr.span, &sig.params, &sig.ret, args)?;
                (
                    ret_ty,
                    TypedExprKind::Call {
                        callee: callee.clone(),
                        args: typed_args,
                        sig_params: sig.params,
                    },
                )
            }

            ExprKind::Let { name, value, body } => {
                let typed_val = self.synth_expr(value)?;
                if name == "_" {
                    if typed_val.ty.is_linear() {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_UNCONSUMED_LINEAR,
                            value.span.clone(),
                            format!(
                                "Wildcard binding `let _ = ...` immediately drops linear value of type `{}`.",
                                typed_val.ty
                            ),
                        )
                        .with_repairs([
                            "Bind `let v = ...` and pass `v` to a consuming procedure before scope exit".to_string(),
                            format!("return the `{}` value from the enclosing block", typed_val.ty),
                        ])
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                    let typed_body = self.synth_expr(body)?;
                    (
                        typed_body.ty.clone(),
                        TypedExprKind::Let {
                            name: name.clone(),
                            value: Box::new(typed_val),
                            body: Box::new(typed_body),
                        },
                    )
                } else {
                    let saved = self.vars.insert(
                        name.clone(),
                        VarEntry {
                            origin: VarOrigin::Local {
                                decl_span: expr.span.clone(),
                            },
                            state: VarState::Live(typed_val.ty.clone()),
                        },
                    );
                    let typed_body = self.synth_expr(body)?;
                    self.verify_local_consumed(name, &expr.span)?;
                    restore_var(&mut self.vars, name, saved);
                    (
                        typed_body.ty.clone(),
                        TypedExprKind::Let {
                            name: name.clone(),
                            value: Box::new(typed_val),
                            body: Box::new(typed_body),
                        },
                    )
                }
            }

            ExprKind::LetPair {
                left,
                right,
                value,
                body,
            } => {
                if left == right && left != "_" {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "Duplicate pattern variable `{}` in `let ({}, {}) = ...`.",
                            left, left, right
                        ),
                    )
                    .with_repair("Bind distinct variable names for the left and right pair elements")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                let typed_val = self.synth_expr(value)?;
                let (left_ty, right_ty) = match &typed_val.ty {
                    PlainType::Tensor(l, r) => ((**l).clone(), (**r).clone()),
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            value.span.clone(),
                            format!(
                                "`let ({}, {}) = ...` expects a pair `A ⊗ B`, found `{}`.",
                                left, right, other
                            ),
                        )
                        .with_repair("Match only `A ⊗ B` tensor values with `let (x, y) = ...`")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                if left == "_" && left_ty.is_linear() {
                    return Err(vec![wildcard_drop_diagnostic(&expr.span, &left_ty)]);
                }
                if right == "_" && right_ty.is_linear() {
                    return Err(vec![wildcard_drop_diagnostic(&expr.span, &right_ty)]);
                }

                let saved_left = if left != "_" {
                    self.vars.insert(
                        left.clone(),
                        VarEntry {
                            origin: VarOrigin::Local {
                                decl_span: expr.span.clone(),
                            },
                            state: VarState::Live(left_ty.clone()),
                        },
                    )
                } else {
                    None
                };
                let saved_right = if right != "_" {
                    self.vars.insert(
                        right.clone(),
                        VarEntry {
                            origin: VarOrigin::Local {
                                decl_span: expr.span.clone(),
                            },
                            state: VarState::Live(right_ty.clone()),
                        },
                    )
                } else {
                    None
                };

                let typed_body = self.synth_expr(body)?;
                if left != "_" {
                    self.verify_local_consumed(left, &expr.span)?;
                    restore_var(&mut self.vars, left, saved_left);
                }
                if right != "_" {
                    self.verify_local_consumed(right, &expr.span)?;
                    restore_var(&mut self.vars, right, saved_right);
                }

                (
                    typed_body.ty.clone(),
                    TypedExprKind::LetPair {
                        left: left.clone(),
                        left_ty,
                        right: right.clone(),
                        right_ty,
                        value: Box::new(typed_val),
                        body: Box::new(typed_body),
                    },
                )
            }

            ExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                if left == right || left == "_" || right == "_" {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "Flow pair borrow `let ({}, {}) = ~...` requires two distinct named bindings.",
                            left, right
                        ),
                    )
                    .with_repair("Give distinct identifier names to both unpacked focus bindings")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let pre_vars = self.vars.clone();
                let to_lock = locked_vars_of_lens(scrutinee, &pre_vars);
                let pending_scrut = self.synth_lens_get(scrutinee)?;
                let (left_before, right_before) = match pending_scrut.before_ty() {
                    PlainType::Tensor(l, r) => (*l, *r),
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            scrutinee.span.clone(),
                            format!(
                                "Flow pair borrow `let ({}, {}) = ~...` expects lens focus `A ⊗ B`, found `{}`.",
                                left, right, other
                            ),
                        )
                        .with_repair("Borrow a pair-typed lens `(A ⊗ B) / (A' ⊗ B')`")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let lock_desc = format!(
                    "let ({}, {}) = {}",
                    left,
                    right,
                    describe_lens_short(scrutinee)
                );
                let saved_locked_mid =
                    self.lock_scrutinee_vars(&to_lock, &pre_vars, &scrutinee.span, &lock_desc);

                let saved_outer_left = self.vars.insert(
                    left.clone(),
                    VarEntry {
                        origin: VarOrigin::LensFocus {
                            bind_span: expr.span.clone(),
                        },
                        state: VarState::Live(left_before.clone()),
                    },
                );
                let saved_outer_right = self.vars.insert(
                    right.clone(),
                    VarEntry {
                        origin: VarOrigin::LensFocus {
                            bind_span: expr.span.clone(),
                        },
                        state: VarState::Live(right_before.clone()),
                    },
                );

                let typed_body = self.synth_expr(body)?;
                let left_after = self.extract_focus_after_ty(left, &expr.span)?;
                let right_after = self.extract_focus_after_ty(right, &expr.span)?;

                restore_var(&mut self.vars, left, saved_outer_left);
                restore_var(&mut self.vars, right, saved_outer_right);
                self.unlock_scrutinee_vars(saved_locked_mid);

                let pair_after = PlainType::tensor(left_after.clone(), right_after.clone());
                let typed_scrut = self.finish_lens_put(pending_scrut, &pair_after)?;

                (
                    typed_body.ty.clone(),
                    TypedExprKind::LetPairLens {
                        left: left.clone(),
                        left_before,
                        left_after,
                        right: right.clone(),
                        right_before,
                        right_after,
                        scrutinee: Box::new(typed_scrut),
                        body: Box::new(typed_body),
                    },
                )
            }

            ExprKind::Pair(lhs, rhs) => {
                let typed_lhs = self.synth_expr(lhs)?;
                let typed_rhs = self.synth_expr(rhs)?;
                if typed_lhs.ty.is_unit_erased() || typed_rhs.ty.is_unit_erased() {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "Pair `({}, {})` contains unit type `1`, which erases in `LPVM_L`; pass the non-unit value directly.",
                            typed_lhs.ty, typed_rhs.ty
                        ),
                    )
                    .with_repair("Eliminate redundant `1` component from pair construction")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                let pair_ty = PlainType::tensor(typed_lhs.ty.clone(), typed_rhs.ty.clone());
                (
                    pair_ty,
                    TypedExprKind::Pair(Box::new(typed_lhs), Box::new(typed_rhs)),
                )
            }

            ExprKind::Inl { val, right_ty } => {
                let typed_val = self.synth_expr(val)?;
                let sum_ty = PlainType::sum(typed_val.ty.clone(), right_ty.clone());
                (
                    sum_ty.clone(),
                    TypedExprKind::Inl {
                        val: Box::new(typed_val),
                        sum_ty,
                    },
                )
            }

            ExprKind::Inr { left_ty, val } => {
                let typed_val = self.synth_expr(val)?;
                let sum_ty = PlainType::sum(left_ty.clone(), typed_val.ty.clone());
                (
                    sum_ty.clone(),
                    TypedExprKind::Inr {
                        val: Box::new(typed_val),
                        sum_ty,
                    },
                )
            }

            ExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                let typed_cond = self.check_expr(cond, &PlainType::bool_ty())?;

                let mut then_vars = self.vars.clone();
                let mut else_vars = self.vars.clone();

                let typed_then = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut then_vars),
                        current_consumer: None,
                    };
                    let res = sub.synth_expr(then_br)?;
                    then_vars = sub.vars;
                    res
                };

                let typed_else = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut else_vars),
                        current_consumer: None,
                    };
                    let res = sub.synth_expr(else_br)?;
                    else_vars = sub.vars;
                    res
                };

                self.vars = join_branch_contexts(&expr.span, "then", &then_vars, "else", &else_vars)?;

                if typed_then.ty != typed_else.ty {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "`if` branches return mismatched types: `then` produces `{}`, `else` produces `{}`.",
                            typed_then.ty, typed_else.ty
                        ),
                    )
                    .with_repairs([
                        format!("Make both branches return `{}`", typed_then.ty),
                        format!(
                            "wrap branch results in a sum `{} ⊕ {}` (`inl(...)` / `inr(...)`)",
                            typed_then.ty, typed_else.ty
                        ),
                    ])
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                (
                    typed_then.ty.clone(),
                    TypedExprKind::If {
                        cond: Box::new(typed_cond),
                        then_br: Box::new(typed_then),
                        else_br: Box::new(typed_else),
                    },
                )
            }

            ExprKind::CaseSum {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                let typed_scrut = self.synth_expr(scrutinee)?;
                let (left_ty, right_ty) = match &typed_scrut.ty {
                    PlainType::Sum(l, r) => ((**l).clone(), (**r).clone()),
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            scrutinee.span.clone(),
                            format!(
                                "`case` expects an additive sum `A ⊕ B`, found `{}`.",
                                other
                            ),
                        )
                        .with_repair("Match only `A ⊕ B` sum values with `case ... of inl / inr`")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let mut left_vars = self.vars.clone();
                let mut right_vars = self.vars.clone();

                let typed_left = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut left_vars),
                        current_consumer: None,
                    };
                    if left_var == "_" && left_ty.is_linear() {
                        return Err(vec![wildcard_drop_diagnostic(&left_br.span, &left_ty)]);
                    }
                    let saved = if left_var != "_" {
                        sub.vars.insert(
                            left_var.clone(),
                            VarEntry {
                                origin: VarOrigin::Local {
                                    decl_span: left_br.span.clone(),
                                },
                                state: VarState::Live(left_ty.clone()),
                            },
                        )
                    } else {
                        None
                    };
                    let res = sub.synth_expr(left_br)?;
                    if left_var != "_" {
                        sub.verify_local_consumed(left_var, &left_br.span)?;
                        restore_var(&mut sub.vars, left_var, saved);
                    }
                    left_vars = sub.vars;
                    res
                };

                let typed_right = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut right_vars),
                        current_consumer: None,
                    };
                    if right_var == "_" && right_ty.is_linear() {
                        return Err(vec![wildcard_drop_diagnostic(&right_br.span, &right_ty)]);
                    }
                    let saved = if right_var != "_" {
                        sub.vars.insert(
                            right_var.clone(),
                            VarEntry {
                                origin: VarOrigin::Local {
                                    decl_span: right_br.span.clone(),
                                },
                                state: VarState::Live(right_ty.clone()),
                            },
                        )
                    } else {
                        None
                    };
                    let res = sub.synth_expr(right_br)?;
                    if right_var != "_" {
                        sub.verify_local_consumed(right_var, &right_br.span)?;
                        restore_var(&mut sub.vars, right_var, saved);
                    }
                    right_vars = sub.vars;
                    res
                };

                self.vars = join_branch_contexts(&expr.span, "inl", &left_vars, "inr", &right_vars)?;

                if typed_left.ty != typed_right.ty {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "`case` arms return mismatched types: `inl` produces `{}`, `inr` produces `{}`.",
                            typed_left.ty, typed_right.ty
                        ),
                    )
                    .with_repair(format!("Make both `inl` and `inr` arms return `{}`", typed_left.ty))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                (
                    typed_left.ty.clone(),
                    TypedExprKind::CaseSum {
                        scrutinee: Box::new(typed_scrut),
                        left_var: left_var.clone(),
                        left_ty,
                        left_br: Box::new(typed_left),
                        right_var: right_var.clone(),
                        right_ty,
                        right_br: Box::new(typed_right),
                    },
                )
            }

            ExprKind::CaseSumLens {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                if left_var == "_" || right_var == "_" {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        "Flow sum borrow `case ~... of` requires named arm focus bindings.".to_string(),
                    )
                    .with_repair("Give explicit identifier names to both `inl(x)` and `inr(y)` focus bindings")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let pre_vars = self.vars.clone();
                let to_lock = locked_vars_of_lens(scrutinee, &pre_vars);
                let pending_scrut = self.synth_lens_get(scrutinee)?;
                let (left_before, right_before) = match pending_scrut.before_ty() {
                    PlainType::Sum(l, r) => (*l, *r),
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            scrutinee.span.clone(),
                            format!(
                                "`case ~...` expects a sum lens `(A ⊕ B) / (A' ⊕ B')`, found focus `{}`.",
                                other
                            ),
                        )
                        .with_repair("Borrow a sum-typed lens `(A ⊕ B) / (A' ⊕ B')`")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let lock_desc = format!("case {}", describe_lens_short(scrutinee));
                let saved_locked_mid =
                    self.lock_scrutinee_vars(&to_lock, &pre_vars, &scrutinee.span, &lock_desc);

                let mut left_vars = self.vars.clone();
                let mut right_vars = self.vars.clone();

                let (typed_left, left_after) = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut left_vars),
                        current_consumer: None,
                    };
                    let saved = sub.vars.insert(
                        left_var.clone(),
                        VarEntry {
                            origin: VarOrigin::LensFocus {
                                bind_span: left_br.span.clone(),
                            },
                            state: VarState::Live(left_before.clone()),
                        },
                    );
                    let res = sub.synth_expr(left_br)?;
                    let l_after = sub.extract_focus_after_ty(left_var, &left_br.span)?;
                    restore_var(&mut sub.vars, left_var, saved);
                    left_vars = sub.vars;
                    (res, l_after)
                };

                let (typed_right, right_after) = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut right_vars),
                        current_consumer: None,
                    };
                    let saved = sub.vars.insert(
                        right_var.clone(),
                        VarEntry {
                            origin: VarOrigin::LensFocus {
                                bind_span: right_br.span.clone(),
                            },
                            state: VarState::Live(right_before.clone()),
                        },
                    );
                    let res = sub.synth_expr(right_br)?;
                    let r_after = sub.extract_focus_after_ty(right_var, &right_br.span)?;
                    restore_var(&mut sub.vars, right_var, saved);
                    right_vars = sub.vars;
                    (res, r_after)
                };

                self.vars = join_branch_contexts(&expr.span, "inl", &left_vars, "inr", &right_vars)?;
                self.unlock_scrutinee_vars(saved_locked_mid);

                if typed_left.ty != typed_right.ty {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "`case ~...` arms return mismatched types: `inl` produces `{}`, `inr` produces `{}`.",
                            typed_left.ty, typed_right.ty
                        ),
                    )
                    .with_repair(format!("Make both `inl` and `inr` arms return `{}`", typed_left.ty))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let sum_after = PlainType::sum(left_after.clone(), right_after.clone());
                let typed_scrut = self.finish_lens_put(pending_scrut, &sum_after)?;

                (
                    typed_left.ty.clone(),
                    TypedExprKind::CaseSumLens {
                        scrutinee: Box::new(typed_scrut),
                        left_var: left_var.clone(),
                        left_before,
                        left_after,
                        left_br: Box::new(typed_left),
                        right_var: right_var.clone(),
                        right_before,
                        right_after,
                        right_br: Box::new(typed_right),
                        sum_after,
                    },
                )
            }

            ExprKind::Closure {
                param_name,
                param_ty,
                ret_ty,
                body,
            } => {
                // Collect free variables in deterministic order with their first use span inside `body`.
                let mut fvs = BTreeMap::new();
                let mut bound = BTreeSet::new();
                bound.insert(param_name.clone());
                collect_fv_expr(body, &bound, &mut fvs);

                let mut clos_vars = BTreeMap::new();
                let mut captures = Vec::new();
                let clos_label = format!("fn({}: {})", param_name, param_ty);

                for (cap_name, use_info) in &fvs {
                    let entry = self.vars.get_mut(cap_name).ok_or_else(|| {
                        vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            use_info.first_span.clone(),
                            format!("Unbound variable `{}` inside closure `{}`.", cap_name, clos_label),
                        )
                        .with_repair(format!("Bind `{}` in an enclosing scope before `{}`", cap_name, clos_label))
                        .with_blind_spot(FLOW_BLIND_SPOT)]
                    })?;

                    match (&entry.origin, &entry.state) {
                        (
                            _,
                            VarState::Locked {
                                locked_at,
                                locked_by,
                                ty,
                            },
                        ) => {
                            return Err(vec![locked_var_diagnostic(
                                cap_name,
                                &use_info.first_span,
                                locked_at,
                                locked_by,
                                ty,
                            )]);
                        }
                        (
                            VarOrigin::FlowParam {
                                initial_ty,
                                required_exit_ty,
                                ..
                            },
                            _,
                        ) => {
                            return Err(vec![Diagnostic::new(
                                E_FLOW_CLOSURE_BORROW,
                                use_info.first_span.clone(),
                                format!(
                                    "Closure `{}` attempts to capture flow parameter `{}` (`{} / {}`), but `λ_F` closures take full linear ownership of captures (`Γ₂ ↦ Γ₂†`) and cannot hold suspended borrows across return boundaries.",
                                    clos_label, cap_name, initial_ty, required_exit_ty
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Change the enclosing procedure to consume owned `{}: {}` and return the updated `{}` from the closure (`Fn({}, {})`)",
                                    cap_name, initial_ty, initial_ty, param_ty, initial_ty
                                ),
                                "apply the operation immediately without escaping a closure".to_string(),
                            ])
                            .with_blind_spot(FLOW_BLIND_SPOT)]);
                        }
                        (VarOrigin::LensFocus { .. }, VarState::Live(focus_ty)) => {
                            return Err(vec![Diagnostic::new(
                                E_FLOW_CLOSURE_BORROW,
                                use_info.first_span.clone(),
                                format!(
                                    "Closure `{}` attempts to capture active lens focus `{}` (`{}`), which must remain owned by its enclosing borrow block.",
                                    clos_label, cap_name, focus_ty
                                ),
                            )
                            .with_repairs([
                                format!("Perform the mutation on `~{}` directly inside the borrow block", cap_name),
                                "unpack an owned pair `let (a, b) = ...` instead of borrowing `~...` if the closure must own the capture".to_string(),
                            ])
                            .with_blind_spot(FLOW_BLIND_SPOT)]);
                        }
                        (
                            _,
                            VarState::Dead {
                                consumed_at,
                                former_ty,
                                consumed_by,
                            },
                        ) => {
                            return Err(vec![use_after_consume_diagnostic(
                                cap_name,
                                &use_info.first_span,
                                consumed_at,
                                former_ty,
                                consumed_by.as_deref(),
                                Some(&clos_label),
                            )]);
                        }
                        (VarOrigin::Local { .. }, VarState::Live(cap_ty)) => {
                            let captured_ty = cap_ty.clone();
                            if captured_ty.is_linear() {
                                entry.state = VarState::Dead {
                                    consumed_at: use_info.first_span.clone(),
                                    former_ty: captured_ty.clone(),
                                    consumed_by: Some(format!("closure `{}`", clos_label)),
                                };
                            }
                            if !captured_ty.is_unit_erased() {
                                captures.push((cap_name.clone(), captured_ty.clone()));
                            }
                            clos_vars.insert(
                                cap_name.clone(),
                                VarEntry {
                                    origin: VarOrigin::Local {
                                        decl_span: use_info.first_span.clone(),
                                    },
                                    state: VarState::Live(captured_ty),
                                },
                            );
                        }
                    }
                }

                // Bind closure's formal parameter inside `clos_vars`.
                let param_entry = match param_ty {
                    ParamType::Value(pty) => VarEntry {
                        origin: VarOrigin::Local {
                            decl_span: expr.span.clone(),
                        },
                        state: VarState::Live(pty.clone()),
                    },
                    ParamType::Flow(ft) => VarEntry {
                        origin: VarOrigin::FlowParam {
                            param_span: expr.span.clone(),
                            initial_ty: ft.before.clone(),
                            required_exit_ty: ft.after.clone(),
                        },
                        state: VarState::Live(ft.before.clone()),
                    },
                };
                clos_vars.insert(param_name.clone(), param_entry);

                let typed_body = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: clos_vars,
                        current_consumer: None,
                    };
                    let tb = sub.check_expr(body, ret_ty)?;

                    // Verify parameter exit state inside closure.
                    if let Some(p_entry) = sub.vars.get(param_name) {
                        match (&p_entry.origin, &p_entry.state) {
                            (VarOrigin::Local { .. }, VarState::Live(ty)) if ty.is_linear() => {
                                return Err(vec![Diagnostic::new(
                                    E_FLOW_UNCONSUMED_LINEAR,
                                    expr.span.clone(),
                                    format!(
                                        "Linear closure parameter `{}` (`{}`) is unconsumed at closure exit.",
                                        param_name, ty
                                    ),
                                )
                                .with_repairs([
                                    format!("Consume `{}` inside `{}`", param_name, clos_label),
                                    format!("change `{}` parameter to `{} / {}`", param_name, ty, ty),
                                ])
                                .with_blind_spot(FLOW_BLIND_SPOT)]);
                            }
                            (
                                VarOrigin::FlowParam {
                                    initial_ty,
                                    required_exit_ty,
                                    ..
                                },
                                state,
                            ) => {
                                let ok = if required_exit_ty.is_unit_erased() {
                                    matches!(state, VarState::Dead { .. })
                                        || matches!(state, VarState::Live(t) if t.is_unit_erased())
                                } else {
                                    matches!(state, VarState::Live(t) if t == required_exit_ty)
                                };
                                if !ok {
                                    return Err(vec![Diagnostic::new(
                                        E_FLOW_RESIDUAL_MISMATCH,
                                        expr.span.clone(),
                                        format!(
                                            "Closure flow parameter `{}` (`{} / {}`) does not exit with required residual `{}`.",
                                            param_name, initial_ty, required_exit_ty, required_exit_ty
                                        ),
                                    )
                                    .with_repair(format!(
                                        "Ensure `{}` holds a live `{}` when `{}` returns",
                                        param_name, required_exit_ty, clos_label
                                    ))
                                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                                }
                            }
                            _ => {}
                        }
                    }

                    // Verify all captured linear variables were consumed inside the closure!
                    for (cap_name, cap_ty) in &captures {
                        if cap_name == param_name || !cap_ty.is_linear() {
                            continue;
                        }
                        if let Some(c_entry) = sub.vars.get(cap_name) {
                            if let VarState::Live(rem_ty) = &c_entry.state {
                                let use_info = &fvs[cap_name];
                                if use_info.borrowed_as_lens {
                                    return Err(vec![Diagnostic::new(
                                        E_FLOW_CLOSURE_BORROW,
                                        use_info.first_span.clone(),
                                        format!(
                                            "Closure `{}` borrows captured linear variable `~{}` (`{}`) without consuming or returning `{}`.",
                                            clos_label, cap_name, rem_ty, cap_name
                                        ),
                                    )
                                    .with_repairs([
                                        format!(
                                            "Consume or return `{}` from `{}` (`Fn({}, {})`)",
                                            cap_name, clos_label, param_ty, rem_ty
                                        ),
                                        format!(
                                            "apply the borrow on `~{}` directly without wrapping it in a closure",
                                            cap_name
                                        ),
                                    ])
                                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                                }
                                return Err(vec![Diagnostic::new(
                                    E_FLOW_UNCONSUMED_LINEAR,
                                    use_info.first_span.clone(),
                                    format!(
                                        "Captured linear variable `{}` (`{}`) remains unconsumed at exit of closure `{}`.",
                                        cap_name, rem_ty, clos_label
                                    ),
                                )
                                .with_repair(format!(
                                    "Consume `{}` or return `{}` from `{}`",
                                    cap_name, cap_name, clos_label
                                ))
                                .with_blind_spot(FLOW_BLIND_SPOT)]);
                            }
                        }
                    }

                    tb
                };

                let site_id = *self.next_closure_id;
                *self.next_closure_id += 1;

                let fn_ty = PlainType::func(
                    vec![param_ty.clone()],
                    RetType::Plain(ret_ty.clone()),
                );
                (
                    fn_ty,
                    TypedExprKind::Closure {
                        site_id,
                        captures,
                        param_name: param_name.clone(),
                        param_ty: param_ty.clone(),
                        ret_ty: ret_ty.clone(),
                        body: Box::new(typed_body),
                    },
                )
            }

            ExprKind::ApplyClosure { func, arg } => {
                let typed_func = self.synth_expr(func)?;
                let (is_shared_fn, params, ret) = match &typed_func.ty {
                    PlainType::Fn { params, ret } => (false, params.clone(), (**ret).clone()),
                    PlainType::Shared(inner) => match inner.as_ref() {
                        PlainType::Fn { params, ret } => (true, params.clone(), (**ret).clone()),
                        other => {
                            return Err(vec![Diagnostic::new(
                                E_FLOW_TYPE_MISMATCH,
                                func.span.clone(),
                                format!("Cannot invoke shared non-function value of type `!{}`.", other),
                            )
                            .with_repair("Apply only `Fn(...)` or `!Fn(...)` closure values")
                            .with_blind_spot(FLOW_BLIND_SPOT)]);
                        }
                    },
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            func.span.clone(),
                            format!("Cannot invoke non-function value of type `{}`.", other),
                        )
                        .with_repair("Call a declared procedure or apply a `Fn(...)` closure")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                if params.len() != 1 {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "Closure type `{}` expects {} parameter(s), but `ApplyClosure` supplies 1.",
                            typed_func.ty,
                            params.len()
                        ),
                    )
                    .with_repair("Supply arguments matching the closure's flat parameter list")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let ret_ty = match &ret {
                    RetType::Plain(p) => p.clone(),
                    RetType::Flow(ft) => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            expr.span.clone(),
                            format!("Closures returning lenses (`{}`) cannot be applied as plain expressions.", ft),
                        )
                        .with_repair("Return a plain value from the closure or call a first-order lens procedure")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let param_ty = params[0].clone();
                let mut typed_args = self.check_call_args(
                    "<closure>",
                    &expr.span,
                    std::slice::from_ref(&param_ty),
                    &ret,
                    std::slice::from_ref(arg.as_ref()),
                )?;
                let typed_arg = typed_args.pop().expect("single arg checked");

                (
                    ret_ty.clone(),
                    TypedExprKind::ApplyClosure {
                        func: Box::new(typed_func),
                        is_shared_fn,
                        param_ty,
                        ret_ty,
                        arg: Box::new(typed_arg),
                    },
                )
            }

            ExprKind::PromoteShared(inner) => {
                // `!A` promotion (`specs/001` §1.1): permitted only when `inner` consumes/mutates
                // ZERO linear variables from the outer context AND `inner`'s type is either
                // already `Unrestricted` or `Fn(...)` with all-unrestricted captures.
                let pre_vars = self.vars.clone();
                let typed_inner = self.synth_expr(inner)?;

                for (vname, pre_entry) in &pre_vars {
                    let post_entry = &self.vars[vname];
                    if pre_entry.state != post_entry.state {
                        if let VarState::Live(pre_ty) = &pre_entry.state {
                            if pre_ty.is_linear() {
                                return Err(vec![Diagnostic::new(
                                    E_FLOW_TYPE_MISMATCH,
                                    expr.span.clone(),
                                    format!(
                                        "Shared promotion `!(...)` cannot consume or mutate linear variable `{}` (`{}`); `!A` requires all captured inputs to satisfy `Unrestricted`.",
                                        vname, pre_ty
                                    ),
                                )
                                .with_repairs([
                                    format!(
                                        "Use an explicit freezing procedure (e.g., `freeze_buf({}) -> !Bytes`) to seal linear data",
                                        vname
                                    ),
                                    "keep the closure linear (`Fn(...)`) instead of promoting to `!Fn(...)`".to_string(),
                                ])
                                .with_blind_spot(FLOW_BLIND_SPOT)]);
                            }
                        }
                    }
                }

                let promotable =
                    typed_inner.ty.is_unrestricted() || matches!(typed_inner.ty, PlainType::Fn { .. });
                if !promotable {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        expr.span.clone(),
                        format!(
                            "Cannot promote linear resource type `{}` directly to `!{}` without an explicit freeze operation.",
                            typed_inner.ty, typed_inner.ty
                        ),
                    )
                    .with_repair(format!(
                        "Call an explicit freezing procedure consuming `{}` and returning a `!`-typed value",
                        typed_inner.ty
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let shared_ty = PlainType::shared(typed_inner.ty.clone());
                (shared_ty, TypedExprKind::PromoteShared(Box::new(typed_inner)))
            }
        };

        Ok(TypedExpr {
            ty,
            span: expr.span.clone(),
            post_live: self.live_plain_types(),
            kind,
        })
    }

    fn expect_scalar_pair(
        &self,
        span: &Span,
        op: BinOp,
        lhs: &TypedExpr,
        rhs: &TypedExpr,
        expected: &PlainType,
    ) -> Result<(), Vec<Diagnostic>> {
        if &lhs.ty != expected || &rhs.ty != expected {
            return Err(vec![Diagnostic::new(
                E_FLOW_TYPE_MISMATCH,
                span.clone(),
                format!(
                    "Binary operator `{}` expects `({}, {})`, found `({}, {})`.",
                    op, expected, expected, lhs.ty, rhs.ty
                ),
            )
            .with_repair(format!(
                "Ensure both operands of `{}` have type `{}`",
                op, expected
            ))
            .with_blind_spot(FLOW_BLIND_SPOT)]);
        }
        Ok(())
    }

    fn check_call_args(
        &mut self,
        callee: &str,
        call_span: &Span,
        params: &[ParamType],
        ret: &RetType,
        args: &[CallArg],
    ) -> Result<Vec<TypedCallArg>, Vec<Diagnostic>> {
        let mut pending = self.prepare_call_args(callee, call_span, params, ret, args)?;
        let mut out = Vec::with_capacity(pending.len());
        for item in pending.drain(..) {
            match item {
                PendingCallArg::Val(te) => out.push(TypedCallArg::Val(*te)),
                PendingCallArg::Lens { pending, after_ty } => {
                    let tl = self.finish_lens_put(*pending, &after_ty)?;
                    out.push(TypedCallArg::Lens(tl));
                }
            }
        }
        Ok(out)
    }

    fn prepare_call_args(
        &mut self,
        callee: &str,
        call_span: &Span,
        params: &[ParamType],
        ret: &RetType,
        args: &[CallArg],
    ) -> Result<Vec<PendingCallArg>, Vec<Diagnostic>> {
        if params.len() != args.len() {
            return Err(vec![Diagnostic::new(
                E_FLOW_TYPE_MISMATCH,
                call_span.clone(),
                format!(
                    "Procedure `{}` expects {} argument(s), but {} supplied.",
                    callee,
                    params.len(),
                    args.len()
                ),
            )
            .with_repair(format!(
                "Pass exactly {} argument(s) matching `{}` signature",
                params.len(),
                callee
            ))
            .with_blind_spot(FLOW_BLIND_SPOT)]);
        }

        // First check whether any argument touches a variable that is ALREADY `Locked`,
        // and check pairwise simultaneous borrow conflicts (`NEG-01`: `merge_into(~b, ~b)`
        // or `foo(b, ~b)` / `foo(~b, b)`).
        let arg_var_sets: Vec<(bool, BTreeSet<String>)> = args
            .iter()
            .map(|arg| match arg {
                CallArg::Lens(u) => {
                    let mut s = BTreeSet::new();
                    collect_all_lens_vars(u, &BTreeSet::new(), &mut s);
                    // Separate locked targets of the lens vs pure unrestricted sub-args:
                    let targets = locked_vars_of_lens(u, &self.vars);
                    let _ = s;
                    (true, targets)
                }
                CallArg::Val(e) => {
                    let mut map = BTreeMap::new();
                    collect_fv_expr(e, &BTreeSet::new(), &mut map);
                    (false, map.into_keys().collect())
                }
            })
            .collect();

        // Check `Locked` first so an enclosing `let (b, n) = ~p` reports `E-FLOW-LOCKED-BY-LENS`.
        for (idx, (_, vars_used)) in arg_var_sets.iter().enumerate() {
            for v in vars_used {
                if let Some(VarEntry {
                    state:
                        VarState::Locked {
                            locked_at,
                            locked_by,
                            ty,
                        },
                    ..
                }) = self.vars.get(v)
                {
                    return Err(vec![locked_var_diagnostic(
                        v,
                        args[idx].span(),
                        locked_at,
                        locked_by,
                        ty,
                    )]);
                }
            }
        }

        // Check pairwise disjointness whenever at least one of `(i, j)` is a `Lens` argument!
        for i in 0..args.len() {
            for j in (i + 1)..args.len() {
                let (is_lens_i, ref set_i) = arg_var_sets[i];
                let (is_lens_j, ref set_j) = arg_var_sets[j];
                if !is_lens_i && !is_lens_j {
                    continue;
                }
                if let Some(conflict_var) = set_i.intersection(set_j).next() {
                    let var_ty_str = match self.vars.get(conflict_var).map(|e| &e.state) {
                        Some(VarState::Live(ty)) => format!(" (`{}`)", ty),
                        Some(VarState::Dead { .. }) => format!(" (`{}†`)", conflict_var),
                        _ => String::new(),
                    };
                    let violation = if is_lens_i && is_lens_j {
                        format!(
                            "Variable `{}`{} is borrowed simultaneously in argument {} (`{}`) and argument {} (`{}`) of `{}`. Disjoint context splitting forbids overlapping flow lenses.",
                            conflict_var,
                            var_ty_str,
                            i + 1,
                            args[i].span(),
                            j + 1,
                            args[j].span(),
                            callee
                        )
                    } else {
                        format!(
                            "Variable `{}`{} is accessed in argument {} (`{}`) while simultaneously borrowed via lens in argument {} (`{}`) of `{}`. Disjoint context splitting forbids aliasing an active borrow.",
                            conflict_var,
                            var_ty_str,
                            if is_lens_i { j + 1 } else { i + 1 },
                            if is_lens_i { args[j].span() } else { args[i].span() },
                            if is_lens_i { i + 1 } else { j + 1 },
                            if is_lens_i { args[i].span() } else { args[j].span() },
                            callee
                        )
                    };
                    return Err(vec![Diagnostic::new(
                        E_FLOW_BORROW_CONFLICT,
                        args[j].span().clone(),
                        violation,
                    )
                    .with_repairs([
                        format!("Pass two distinct values to `{}`", callee),
                        format!(
                            "sequence the read/clone into a `let` binding before calling `{}` (e.g., `let copy = ... in {}(~{}, ...)`)",
                            callee, callee, conflict_var
                        ),
                    ])
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
            }
        }

        let callee_desc = format!(
            "{} : {}",
            callee,
            PlainType::func(params.to_vec(), ret.clone())
        );

        let mut prepared = Vec::with_capacity(params.len());
        for (idx, (param, arg)) in params.iter().zip(args.iter()).enumerate() {
            match (param, arg) {
                (ParamType::Value(expected_ty), CallArg::Val(val_expr)) => {
                    let prev_consumer = self.current_consumer.replace(callee_desc.clone());
                    let res = self.check_expr(val_expr, expected_ty);
                    self.current_consumer = prev_consumer;
                    prepared.push(PendingCallArg::Val(Box::new(res?)));
                }
                (ParamType::Flow(flow_ty), CallArg::Lens(lens_expr)) => {
                    let pending = self.synth_lens_get(lens_expr)?;
                    if pending.before_ty() != flow_ty.before {
                        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
                        let buf_ty = PlainType::resource("Buf");
                        if pending.before_ty() == shared_bytes
                            && flow_ty.before == buf_ty
                            && flow_ty.after == buf_ty
                        {
                            let lens_desc = describe_lens_short(lens_expr);
                            let target_label = match &lens_expr.kind {
                                LensExprKind::Var(v) => v.clone(),
                                _ => lens_desc.clone(),
                            };
                            return Err(vec![Diagnostic::new(
                                E_FLOW_TYPE_MISMATCH,
                                lens_expr.span.clone(),
                                format!(
                                    "Argument {} (`{}`) of `{}` expects flow lens `{}`, but `{}` has immutable unrestricted type `!Bytes` (`!Bytes / !Bytes`).",
                                    idx + 1,
                                    lens_desc,
                                    callee,
                                    flow_ty,
                                    target_label
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Copy `{}` into a fresh linear `Buf` before mutating (`let b = alloc_buf(); append_bytes(~b, {}); ...; freeze_buf(b)`)",
                                    target_label, target_label
                                ),
                                format!("pass a mutable `Buf` variable to `{}`", callee),
                            ])
                            .with_blind_spot(FLOW_BLIND_SPOT)]);
                        }
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            lens_expr.span.clone(),
                            format!(
                                "Argument {} of `{}` expects flow lens `{}`, but lens focuses on `{}`.",
                                idx + 1,
                                callee,
                                flow_ty,
                                pending.before_ty()
                            ),
                        )
                        .with_repair(format!(
                            "Pass a lens focusing on `{}` (for parameter `{}`)",
                            flow_ty.before, flow_ty
                        ))
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                    prepared.push(PendingCallArg::Lens {
                        pending: Box::new(pending),
                        after_ty: flow_ty.after.clone(),
                    });
                }
                (ParamType::Flow(flow_ty), CallArg::Val(val_expr)) => {
                    let hint = if let ExprKind::Var(v) = &val_expr.kind {
                        format!("Pass `~{}` instead of `{}`", v, v)
                    } else {
                        format!(
                            "Bind the value to a variable `x` and pass `~x` of type `{}`",
                            flow_ty
                        )
                    };
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        val_expr.span.clone(),
                        format!(
                            "Argument {} of `{}` expects flow lens `{}`, but a value expression was passed.",
                            idx + 1,
                            callee,
                            flow_ty
                        ),
                    )
                    .with_repair(hint)
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                (ParamType::Value(expected_ty), CallArg::Lens(lens_expr)) => {
                    let hint = if let LensExprKind::Var(v) = &lens_expr.kind {
                        format!(
                            "Pass owned `{}` instead of `~{}`, or change `{}` parameter {} to `{} / {}`",
                            v, v, callee, idx + 1, expected_ty, expected_ty
                        )
                    } else {
                        format!(
                            "Pass a plain value expression of type `{}` to `{}`",
                            expected_ty, callee
                        )
                    };
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens_expr.span.clone(),
                        format!(
                            "Argument {} of `{}` expects owned value `{}`, but a flow lens was passed.",
                            idx + 1,
                            callee,
                            expected_ty
                        ),
                    )
                    .with_repair(hint)
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
            }
        }

        Ok(prepared)
    }

    fn synth_lens_get(&mut self, lens: &LensExpr) -> Result<PendingLens, Vec<Diagnostic>> {
        match &lens.kind {
            LensExprKind::Var(name) => {
                let entry = self.vars.get(name).ok_or_else(|| {
                    vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!("Unbound variable `{}` in lens `~{}`.", name, name),
                    )
                    .with_repair(format!(
                        "Declare `{}` before borrowing `~{}`",
                        name, name
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]
                })?;

                match &entry.state {
                    VarState::Locked {
                        locked_at,
                        locked_by,
                        ty,
                    } => Err(vec![locked_var_diagnostic(
                        name, &lens.span, locked_at, locked_by, ty,
                    )]),
                    VarState::Live(ty) => Ok(PendingLens::Var {
                        name: name.clone(),
                        span: lens.span.clone(),
                        before_ty: ty.clone(),
                        resurrected: false,
                    }),
                    VarState::Dead { .. } => {
                        // `FVar-Dead`: `x† ⊢ ~x : 1 / B ⊣ x : B`
                        Ok(PendingLens::Var {
                            name: name.clone(),
                            span: lens.span.clone(),
                            before_ty: PlainType::unit(),
                            resurrected: true,
                        })
                    }
                }
            }

            LensExprKind::Fst(inner) => {
                let inner_pending = self.synth_lens_get(inner)?;
                match inner_pending.before_ty() {
                    PlainType::Tensor(l, r) => Ok(PendingLens::Fst {
                        span: lens.span.clone(),
                        left_before: *l,
                        right_ty: *r,
                        inner: Box::new(inner_pending),
                    }),
                    other => Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!("`fst` lens expects focus `A ⊗ B`, found `{}`.", other),
                    )
                    .with_repair("Apply `fst` only to a pair-focused lens")
                    .with_blind_spot(FLOW_BLIND_SPOT)]),
                }
            }

            LensExprKind::Snd(inner) => {
                let inner_pending = self.synth_lens_get(inner)?;
                match inner_pending.before_ty() {
                    PlainType::Tensor(l, r) => Ok(PendingLens::Snd {
                        span: lens.span.clone(),
                        left_ty: *l,
                        right_before: *r,
                        inner: Box::new(inner_pending),
                    }),
                    other => Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!("`snd` lens expects focus `A ⊗ B`, found `{}`.", other),
                    )
                    .with_repair("Apply `snd` only to a pair-focused lens")
                    .with_blind_spot(FLOW_BLIND_SPOT)]),
                }
            }

            LensExprKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
            } => {
                let typed_get = self.synth_expr(get_expr)?;
                let before_ty = typed_get.ty.clone();
                let mid_live = self.live_plain_types();
                Ok(PendingLens::LensLit {
                    span: lens.span.clone(),
                    before_ty,
                    typed_get,
                    mid_live,
                    put_var: put_var.clone(),
                    put_ty: put_ty.clone(),
                    put_body: (**put_body).clone(),
                })
            }

            LensExprKind::CallLens { callee, args } => {
                let sig = self.sigs.get(callee).cloned().ok_or_else(|| {
                    vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!("Call to undeclared lens procedure `{}`.", callee),
                    )
                    .with_repair(format!("Declare `proc {}(...) -> A / A'` in the module", callee))
                    .with_blind_spot(FLOW_BLIND_SPOT)]
                })?;

                let ret_flow = match &sig.ret {
                    RetType::Flow(ft) => ft.clone(),
                    RetType::Plain(pty) => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            lens.span.clone(),
                            format!(
                                "Procedure `{}` returns plain type `{}`, not a flow lens `A / A'`.",
                                callee, pty
                            ),
                        )
                        .with_repair(format!(
                            "Call `{}(...)` as a value expression or change `{}` to return a flow lens",
                            callee, callee
                        ))
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let pending_args =
                    self.prepare_call_args(callee, &lens.span, &sig.params, &sig.ret, args)?;
                Ok(PendingLens::CallLens {
                    span: lens.span.clone(),
                    callee: callee.clone(),
                    sig_params: sig.params,
                    ret_flow,
                    pending_args,
                })
            }

            LensExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                if left == right || left == "_" || right == "_" {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!(
                            "Flow pair lens `let ({}, {}) = ~...` requires two distinct named bindings.",
                            left, right
                        ),
                    )
                    .with_repair("Bind distinct identifier names for both unpacked focus elements")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let pre_vars = self.vars.clone();
                let to_lock = locked_vars_of_lens(scrutinee, &pre_vars);
                let pending_scrut = self.synth_lens_get(scrutinee)?;
                let (left_before, right_before) = match pending_scrut.before_ty() {
                    PlainType::Tensor(l, r) => (*l, *r),
                    other => {
                        return Err(vec![Diagnostic::new(
                            E_FLOW_TYPE_MISMATCH,
                            scrutinee.span.clone(),
                            format!(
                                "`let ({}, {}) = ~...` expects pair focus `A ⊗ B`, found `{}`.",
                                left, right, other
                            ),
                        )
                        .with_repair("Destructure a pair-focused lens `(A ⊗ B) / (A' ⊗ B')`")
                        .with_blind_spot(FLOW_BLIND_SPOT)]);
                    }
                };

                let lock_desc = format!(
                    "let ({}, {}) = {}",
                    left,
                    right,
                    describe_lens_short(scrutinee)
                );
                let saved_locked_mid =
                    self.lock_scrutinee_vars(&to_lock, &pre_vars, &scrutinee.span, &lock_desc);

                let saved_outer_left = self.vars.insert(
                    left.clone(),
                    VarEntry {
                        origin: VarOrigin::LensFocus {
                            bind_span: lens.span.clone(),
                        },
                        state: VarState::Live(left_before.clone()),
                    },
                );
                let saved_outer_right = self.vars.insert(
                    right.clone(),
                    VarEntry {
                        origin: VarOrigin::LensFocus {
                            bind_span: lens.span.clone(),
                        },
                        state: VarState::Live(right_before.clone()),
                    },
                );

                let pending_body = self.synth_lens_get(body)?;
                Ok(PendingLens::LetPairLens {
                    span: lens.span.clone(),
                    left: left.clone(),
                    left_before,
                    right: right.clone(),
                    right_before,
                    saved_outer_left,
                    saved_outer_right,
                    saved_locked_mid,
                    scrutinee: Box::new(pending_scrut),
                    body: Box::new(pending_body),
                })
            }

            LensExprKind::IfLens {
                cond,
                then_lens,
                else_lens,
            } => {
                let typed_cond = self.check_expr(cond, &PlainType::bool_ty())?;
                let mut then_vars = self.vars.clone();
                let mut else_vars = self.vars.clone();

                let then_pending = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut then_vars),
                        current_consumer: None,
                    };
                    let p = sub.synth_lens_get(then_lens)?;
                    then_vars = sub.vars;
                    p
                };

                let else_pending = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut else_vars),
                        current_consumer: None,
                    };
                    let p = sub.synth_lens_get(else_lens)?;
                    else_vars = sub.vars;
                    p
                };

                if then_pending.before_ty() != else_pending.before_ty() {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        lens.span.clone(),
                        format!(
                            "`if` lens branches focus on mismatched types: `{}` vs `{}`.",
                            then_pending.before_ty(),
                            else_pending.before_ty()
                        ),
                    )
                    .with_repair("Ensure both `then` and `else` lenses focus on the same type")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                Ok(PendingLens::IfLens {
                    span: lens.span.clone(),
                    before_ty: then_pending.before_ty(),
                    typed_cond,
                    then_vars,
                    then_pending: Box::new(then_pending),
                    else_vars,
                    else_pending: Box::new(else_pending),
                })
            }
        }
    }

    fn finish_lens_put(
        &mut self,
        pending: PendingLens,
        after_ty: &PlainType,
    ) -> Result<TypedLens, Vec<Diagnostic>> {
        match pending {
            PendingLens::Var {
                name,
                span,
                before_ty,
                resurrected,
            } => {
                if let Some(entry) = self.vars.get_mut(&name) {
                    entry.state = VarState::Live(after_ty.clone());
                }
                Ok(TypedLens {
                    flow: FlowType::new(before_ty, after_ty.clone()),
                    span,
                    kind: TypedLensKind::Var { name, resurrected },
                })
            }

            PendingLens::Fst {
                span,
                left_before,
                right_ty,
                inner,
            } => {
                if after_ty.is_unit_erased() {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        span,
                        "Cannot replace `fst` pair element with unit `1`.".to_string(),
                    )
                    .with_repair("Keep a non-unit element type or destructure the pair by value")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                let pair_after = PlainType::tensor(after_ty.clone(), right_ty.clone());
                let typed_inner = self.finish_lens_put(*inner, &pair_after)?;
                Ok(TypedLens {
                    flow: FlowType::new(left_before, after_ty.clone()),
                    span,
                    kind: TypedLensKind::Fst {
                        inner: Box::new(typed_inner),
                        right_ty,
                    },
                })
            }

            PendingLens::Snd {
                span,
                left_ty,
                right_before,
                inner,
            } => {
                if after_ty.is_unit_erased() {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        span,
                        "Cannot replace `snd` pair element with unit `1`.".to_string(),
                    )
                    .with_repair("Keep a non-unit element type or destructure the pair by value")
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                let pair_after = PlainType::tensor(left_ty.clone(), after_ty.clone());
                let typed_inner = self.finish_lens_put(*inner, &pair_after)?;
                Ok(TypedLens {
                    flow: FlowType::new(right_before, after_ty.clone()),
                    span,
                    kind: TypedLensKind::Snd {
                        inner: Box::new(typed_inner),
                        left_ty,
                    },
                })
            }

            PendingLens::LensLit {
                span,
                before_ty,
                typed_get,
                mid_live,
                put_var,
                put_ty,
                put_body,
            } => {
                if after_ty != &put_ty {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        span,
                        format!(
                            "`lens ({}: {}) <- ...` expects replacement type `{}`, but consumer provides `{}`.",
                            put_var, put_ty, put_ty, after_ty
                        ),
                    )
                    .with_repair(format!(
                        "Change `put` binding `{}` type annotation to `{}` or supply a `{}` value",
                        put_var, after_ty, put_ty
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                if put_var == "_" && put_ty.is_linear() {
                    return Err(vec![wildcard_drop_diagnostic(&put_body.span, &put_ty)]);
                }
                let saved = if put_var != "_" {
                    self.vars.insert(
                        put_var.clone(),
                        VarEntry {
                            origin: VarOrigin::Local {
                                decl_span: span.clone(),
                            },
                            state: VarState::Live(put_ty.clone()),
                        },
                    )
                } else {
                    None
                };

                let typed_put = self.check_expr(&put_body, &PlainType::unit())?;
                if put_var != "_" {
                    self.verify_local_consumed(&put_var, &put_body.span)?;
                    restore_var(&mut self.vars, &put_var, saved);
                }

                Ok(TypedLens {
                    flow: FlowType::new(before_ty, put_ty.clone()),
                    span,
                    kind: TypedLensKind::LensLit {
                        get_expr: Box::new(typed_get),
                        mid_live,
                        put_var,
                        put_ty,
                        put_body: Box::new(typed_put),
                    },
                })
            }

            PendingLens::CallLens {
                span,
                callee,
                sig_params,
                ret_flow,
                mut pending_args,
            } => {
                if after_ty != &ret_flow.after {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_TYPE_MISMATCH,
                        span,
                        format!(
                            "Lens call `{}(...)` expects replacement type `{}` (`{}`), but consumer supplies `{}`.",
                            callee, ret_flow.after, ret_flow, after_ty
                        ),
                    )
                    .with_repair(format!(
                        "Supply replacement type `{}` or update `{}` return lens signature",
                        ret_flow.after, callee
                    ))
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }

                let mut typed_args = Vec::with_capacity(pending_args.len());
                for item in pending_args.drain(..) {
                    match item {
                        PendingCallArg::Val(te) => typed_args.push(TypedCallArg::Val(*te)),
                        PendingCallArg::Lens {
                            pending: sub_p,
                            after_ty: sub_after,
                        } => {
                            let tl = self.finish_lens_put(*sub_p, &sub_after)?;
                            typed_args.push(TypedCallArg::Lens(tl));
                        }
                    }
                }

                Ok(TypedLens {
                    flow: ret_flow,
                    span,
                    kind: TypedLensKind::CallLens {
                        callee,
                        args: typed_args,
                        sig_params,
                    },
                })
            }

            PendingLens::LetPairLens {
                span,
                left,
                left_before,
                right,
                right_before,
                saved_outer_left,
                saved_outer_right,
                saved_locked_mid,
                scrutinee,
                body,
            } => {
                let typed_body = self.finish_lens_put(*body, after_ty)?;
                let left_after = self.extract_focus_after_ty(&left, &span)?;
                let right_after = self.extract_focus_after_ty(&right, &span)?;

                restore_var(&mut self.vars, &left, saved_outer_left);
                restore_var(&mut self.vars, &right, saved_outer_right);
                self.unlock_scrutinee_vars(saved_locked_mid);

                let pair_after = PlainType::tensor(left_after.clone(), right_after.clone());
                let typed_scrut = self.finish_lens_put(*scrutinee, &pair_after)?;

                Ok(TypedLens {
                    flow: typed_body.flow.clone(),
                    span,
                    kind: TypedLensKind::LetPairLens {
                        left,
                        left_before,
                        left_after,
                        right,
                        right_before,
                        right_after,
                        scrutinee: Box::new(typed_scrut),
                        body: Box::new(typed_body),
                    },
                })
            }

            PendingLens::IfLens {
                span,
                before_ty,
                typed_cond,
                mut then_vars,
                then_pending,
                mut else_vars,
                else_pending,
            } => {
                let typed_then = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut then_vars),
                        current_consumer: None,
                    };
                    let tl = sub.finish_lens_put(*then_pending, after_ty)?;
                    then_vars = sub.vars;
                    tl
                };

                let typed_else = {
                    let mut sub = Checker {
                        sigs: self.sigs,
                        next_closure_id: self.next_closure_id,
                        vars: std::mem::take(&mut else_vars),
                        current_consumer: None,
                    };
                    let tl = sub.finish_lens_put(*else_pending, after_ty)?;
                    else_vars = sub.vars;
                    tl
                };

                self.vars = join_branch_contexts(&span, "then", &then_vars, "else", &else_vars)?;

                Ok(TypedLens {
                    flow: FlowType::new(before_ty, after_ty.clone()),
                    span,
                    kind: TypedLensKind::IfLens {
                        cond: Box::new(typed_cond),
                        then_lens: Box::new(typed_then),
                        else_lens: Box::new(typed_else),
                    },
                })
            }
        }
    }

    fn verify_local_consumed(&self, name: &str, scope_span: &Span) -> Result<(), Vec<Diagnostic>> {
        if let Some(entry) = self.vars.get(name) {
            if let VarState::Live(ty) = &entry.state {
                if ty.is_linear() {
                    let loc = match &entry.origin {
                        VarOrigin::Local { decl_span } => decl_span.clone(),
                        _ => scope_span.clone(),
                    };
                    return Err(vec![Diagnostic::new(
                        E_FLOW_UNCONSUMED_LINEAR,
                        loc,
                        format!(
                            "Linear variable `{}` (`{}`) exits its lexical scope without being consumed.",
                            name, ty
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Pass `{}` to a consuming procedure (e.g., `close({})` or `freeze_buf({})`) before scope exit",
                            name, name, name
                        ),
                        format!("return `{}` as part of the block's result", name),
                    ])
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
            }
        }
        Ok(())
    }

    fn extract_focus_after_ty(
        &self,
        focus_name: &str,
        block_span: &Span,
    ) -> Result<PlainType, Vec<Diagnostic>> {
        match self.vars.get(focus_name).map(|e| &e.state) {
            Some(VarState::Live(ty)) => Ok(ty.clone()),
            Some(VarState::Dead {
                consumed_at,
                former_ty,
                ..
            }) => Err(vec![Diagnostic::new(
                E_FLOW_RESIDUAL_MISMATCH,
                block_span.clone(),
                format!(
                    "Unpacked lens focus `{}` (`{}`) was consumed at `{}` (`{}†`) without resurrecting `~{} := ...`, so the enclosing borrow cannot reconstruct its value.",
                    focus_name, former_ty, consumed_at, focus_name, focus_name
                ),
            )
            .with_repairs([
                format!(
                    "Borrow `~{}` instead of consuming `{}` at `{}`",
                    focus_name, focus_name, consumed_at
                ),
                format!(
                    "resurrect `~{} := replacement` before the borrow block closes",
                    focus_name
                ),
            ])
            .with_blind_spot(FLOW_BLIND_SPOT)]),
            Some(VarState::Locked { locked_at, .. }) => Err(vec![Diagnostic::new(
                E_FLOW_LOCKED_BY_LENS,
                block_span.clone(),
                format!(
                    "Focus `{}` remained locked (`{}🔒` from `{}`) at borrow block exit.",
                    focus_name, focus_name, locked_at
                ),
            )
            .with_repair(format!(
                "Close inner borrow over `{}` before exiting the block",
                focus_name
            ))
            .with_blind_spot(FLOW_BLIND_SPOT)]),
            None => unreachable!("focus binding must exist in scope"),
        }
    }

    fn lock_scrutinee_vars(
        &mut self,
        to_lock: &BTreeSet<String>,
        pre_vars: &BTreeMap<String, VarEntry>,
        lock_span: &Span,
        lock_desc: &str,
    ) -> BTreeMap<String, VarEntry> {
        let mut saved_mid = BTreeMap::new();
        for v in to_lock {
            if let Some(mid_entry) = self.vars.get_mut(v) {
                saved_mid.insert(v.clone(), mid_entry.clone());
                let disp_ty = match pre_vars.get(v).map(|e| &e.state) {
                    Some(VarState::Live(ty))
                    | Some(VarState::Locked { ty, .. })
                    | Some(VarState::Dead { former_ty: ty, .. }) => ty.clone(),
                    None => PlainType::unit(),
                };
                mid_entry.state = VarState::Locked {
                    locked_at: lock_span.clone(),
                    locked_by: lock_desc.to_string(),
                    ty: disp_ty,
                };
            }
        }
        saved_mid
    }

    fn unlock_scrutinee_vars(&mut self, saved_mid: BTreeMap<String, VarEntry>) {
        for (v, entry) in saved_mid {
            self.vars.insert(v, entry);
        }
    }
}

fn restore_var(
    vars: &mut BTreeMap<String, VarEntry>,
    name: &str,
    saved: Option<VarEntry>,
) {
    match saved {
        Some(prev) => {
            vars.insert(name.to_string(), prev);
        }
        None => {
            vars.remove(name);
        }
    }
}

fn join_branch_contexts(
    join_span: &Span,
    left_label: &str,
    left_vars: &BTreeMap<String, VarEntry>,
    right_label: &str,
    right_vars: &BTreeMap<String, VarEntry>,
) -> Result<BTreeMap<String, VarEntry>, Vec<Diagnostic>> {
    let mut joined = BTreeMap::new();

    for (name, l_entry) in left_vars {
        let r_entry = right_vars
            .get(name)
            .expect("branches share identical outer variable domain");
        let merged_state = match (&l_entry.state, &r_entry.state) {
            (VarState::Live(lt), VarState::Live(rt)) => {
                if lt != rt {
                    return Err(vec![Diagnostic::new(
                        E_FLOW_BRANCH_MISMATCH,
                        join_span.clone(),
                        format!(
                            "Variable `{}` has type `{}` in `{}` branch, but type `{}` in `{}` branch. All branches must converge to identical typestates.",
                            name, lt, left_label, rt, right_label
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Transition `~{}` to `{}` in `{}` branch as well",
                            name, lt, right_label
                        ),
                        format!(
                            "return a sum `{} ⊕ {}` encoding the branch-dependent state",
                            lt, rt
                        ),
                    ])
                    .with_blind_spot(FLOW_BLIND_SPOT)]);
                }
                VarState::Live(lt.clone())
            }
            (VarState::Dead { .. }, VarState::Dead { .. }) => l_entry.state.clone(),
            (
                VarState::Dead {
                    consumed_at,
                    former_ty,
                    consumed_by,
                },
                VarState::Live(rt),
            ) => {
                if rt.is_linear() {
                    return Err(vec![branch_consume_mismatch_diagnostic(
                        join_span,
                        name,
                        rt,
                        left_label,
                        consumed_at,
                        right_label,
                    )]);
                }
                // Unrestricted variable live in one branch and dead in the other auto-drops to dead.
                VarState::Dead {
                    consumed_at: consumed_at.clone(),
                    former_ty: former_ty.clone(),
                    consumed_by: consumed_by.clone(),
                }
            }
            (
                VarState::Live(lt),
                VarState::Dead {
                    consumed_at,
                    former_ty,
                    consumed_by,
                },
            ) => {
                if lt.is_linear() {
                    return Err(vec![branch_consume_mismatch_diagnostic(
                        join_span,
                        name,
                        lt,
                        right_label,
                        consumed_at,
                        left_label,
                    )]);
                }
                VarState::Dead {
                    consumed_at: consumed_at.clone(),
                    former_ty: former_ty.clone(),
                    consumed_by: consumed_by.clone(),
                }
            }
            (VarState::Locked { .. }, VarState::Locked { .. }) => l_entry.state.clone(),
            _ => {
                return Err(vec![Diagnostic::new(
                    E_FLOW_BRANCH_MISMATCH,
                    join_span.clone(),
                    format!(
                        "Variable `{}` has diverging lock/liveness states across `{}` and `{}` branches.",
                        name, left_label, right_label
                    ),
                )
                .with_repair(format!(
                    "Ensure `{}` ends in the same state in both `{}` and `{}` branches",
                    name, left_label, right_label
                ))
                .with_blind_spot(FLOW_BLIND_SPOT)]);
            }
        };

        joined.insert(
            name.clone(),
            VarEntry {
                origin: l_entry.origin.clone(),
                state: merged_state,
            },
        );
    }

    Ok(joined)
}

fn branch_consume_mismatch_diagnostic(
    join_span: &Span,
    name: &str,
    live_ty: &PlainType,
    dead_branch: &str,
    consumed_at: &Span,
    live_branch: &str,
) -> Diagnostic {
    Diagnostic::new(
        E_FLOW_BRANCH_MISMATCH,
        join_span.clone(),
        format!(
            "Linear variable `{}` has state `{}†` (consumed at `{}`) in `{}` branch, but remains live (`{}: {}`) in `{}` branch. All branches must converge to identical live/dead context states.",
            name, name, consumed_at, dead_branch, name, live_ty, live_branch
        ),
    )
    .with_repairs([
        format!(
            "Consume `{}` in the `{}` branch as well",
            name, live_branch
        ),
        format!(
            "use a non-destructive lens `~{}` in the `{}` branch and keep `{}` live",
            name, dead_branch, name
        ),
        format!(
            "return a sum `1 ⊕ {}` encoding conditional ownership",
            live_ty
        ),
    ])
    .with_blind_spot(FLOW_BLIND_SPOT)
}

fn locked_var_diagnostic(
    name: &str,
    access_span: &Span,
    locked_at: &Span,
    locked_by: &str,
    ty: &PlainType,
) -> Diagnostic {
    Diagnostic::new(
        E_FLOW_LOCKED_BY_LENS,
        access_span.clone(),
        format!(
            "Variable `{}` is locked (`{}🔒` by `{}` at `{}`) until the borrow block exits and reconstructs `{}`.",
            name, name, locked_by, locked_at, ty
        ),
    )
    .with_repairs([
        "Operate directly on the unpacked focus bindings inside the borrow block".to_string(),
        format!(
            "move the access to `{}` before `{}` (or after the borrow block closes)",
            name, locked_by
        ),
    ])
    .with_blind_spot(FLOW_BLIND_SPOT)
}

fn use_after_consume_diagnostic(
    name: &str,
    use_span: &Span,
    consumed_at: &Span,
    former_ty: &PlainType,
    consumed_by: Option<&str>,
    current_consumer: Option<&str>,
) -> Diagnostic {
    let at_ctx = match current_consumer {
        Some(c) => format!(" in call to `{}`", c),
        None => String::new(),
    };
    let by_ctx = match consumed_by {
        Some(by) => format!(" by `{}`", by),
        None => String::new(),
    };
    let callee_name = consumed_by
        .and_then(|s| s.split(" : ").next())
        .unwrap_or("the earlier call");
    Diagnostic::new(
        E_FLOW_USE_AFTER_CONSUME,
        use_span.clone(),
        format!(
            "Variable `{}` is dead (`{}†`) at `{}`{}; consumed earlier at `{}`{}.",
            name, name, use_span, at_ctx, consumed_at, by_ctx
        ),
    )
    .with_repairs([
        format!(
            "Change `{}` parameter signature to flow lens `{} / {}` and pass `~{}`",
            callee_name, former_ty, former_ty, name
        ),
        format!(
            "remove the subsequent use of `{}` at `{}` if `{}` already disposes `{}`",
            name, use_span, callee_name, name
        ),
    ])
    .with_blind_spot(FLOW_BLIND_SPOT)
}

fn wildcard_drop_diagnostic(span: &Span, ty: &PlainType) -> Diagnostic {
    Diagnostic::new(
        E_FLOW_UNCONSUMED_LINEAR,
        span.clone(),
        format!("Wildcard pattern `_` cannot drop linear value of type `{}`.", ty),
    )
    .with_repair(format!(
        "Bind the `{}` value to a variable and explicitly consume or return it",
        ty
    ))
    .with_blind_spot(FLOW_BLIND_SPOT)
}

fn describe_lens_short(lens: &LensExpr) -> String {
    match &lens.kind {
        LensExprKind::Var(v) => format!("~{}", v),
        LensExprKind::Fst(inner) => format!("fst({})", describe_lens_short(inner)),
        LensExprKind::Snd(inner) => format!("snd({})", describe_lens_short(inner)),
        LensExprKind::CallLens { callee, .. } => format!("~{}(...)", callee),
        LensExprKind::LensLit { .. } => "lens ...".to_string(),
        LensExprKind::LetPairLens { .. } => "let (...) = ~...".to_string(),
        LensExprKind::IfLens { .. } => "if ...".to_string(),
    }
}

#[derive(Clone, Debug)]
struct FvUse {
    first_span: Span,
    borrowed_as_lens: bool,
}

fn record_fv(map: &mut BTreeMap<String, FvUse>, name: &str, span: &Span, as_lens: bool) {
    map.entry(name.to_string())
        .and_modify(|u| {
            if as_lens {
                u.borrowed_as_lens = true;
            }
        })
        .or_insert_with(|| FvUse {
            first_span: span.clone(),
            borrowed_as_lens: as_lens,
        });
}

fn collect_fv_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    out: &mut BTreeMap<String, FvUse>,
) {
    match &expr.kind {
        ExprKind::Unit | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Bytes(_) => {}
        ExprKind::Var(name) => {
            if !bound.contains(name) {
                record_fv(out, name, &expr.span, false);
            }
        }
        ExprKind::BinOp { lhs, rhs, .. } | ExprKind::Pair(lhs, rhs) => {
            collect_fv_expr(lhs, bound, out);
            collect_fv_expr(rhs, bound, out);
        }
        ExprKind::Assign { target, value } => {
            collect_fv_expr(value, bound, out);
            collect_fv_lens(target, bound, out);
        }
        ExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    CallArg::Val(e) => collect_fv_expr(e, bound, out),
                    CallArg::Lens(u) => collect_fv_lens(u, bound, out),
                }
            }
        }
        ExprKind::Let { name, value, body } => {
            collect_fv_expr(value, bound, out);
            let mut next_bound = bound.clone();
            next_bound.insert(name.clone());
            collect_fv_expr(body, &next_bound, out);
        }
        ExprKind::LetPair {
            left,
            right,
            value,
            body,
        } => {
            collect_fv_expr(value, bound, out);
            let mut next_bound = bound.clone();
            next_bound.insert(left.clone());
            next_bound.insert(right.clone());
            collect_fv_expr(body, &next_bound, out);
        }
        ExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            collect_fv_lens(scrutinee, bound, out);
            let mut next_bound = bound.clone();
            next_bound.insert(left.clone());
            next_bound.insert(right.clone());
            collect_fv_expr(body, &next_bound, out);
        }
        ExprKind::Inl { val, .. } | ExprKind::Inr { val, .. } | ExprKind::PromoteShared(val) => {
            collect_fv_expr(val, bound, out);
        }
        ExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_fv_expr(cond, bound, out);
            collect_fv_expr(then_br, bound, out);
            collect_fv_expr(else_br, bound, out);
        }
        ExprKind::CaseSum {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            collect_fv_expr(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_fv_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_fv_expr(right_br, &rb, out);
        }
        ExprKind::CaseSumLens {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            collect_fv_lens(scrutinee, bound, out);
            let mut lb = bound.clone();
            lb.insert(left_var.clone());
            collect_fv_expr(left_br, &lb, out);
            let mut rb = bound.clone();
            rb.insert(right_var.clone());
            collect_fv_expr(right_br, &rb, out);
        }
        ExprKind::Closure {
            param_name, body, ..
        } => {
            let mut next_bound = bound.clone();
            next_bound.insert(param_name.clone());
            collect_fv_expr(body, &next_bound, out);
        }
        ExprKind::ApplyClosure { func, arg } => {
            collect_fv_expr(func, bound, out);
            match arg.as_ref() {
                CallArg::Val(e) => collect_fv_expr(e, bound, out),
                CallArg::Lens(u) => collect_fv_lens(u, bound, out),
            }
        }
    }
}

fn collect_fv_lens(
    lens: &LensExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeMap<String, FvUse>,
) {
    match &lens.kind {
        LensExprKind::Var(name) => {
            if !bound.contains(name) {
                record_fv(out, name, &lens.span, true);
            }
        }
        LensExprKind::Fst(inner) | LensExprKind::Snd(inner) => {
            collect_fv_lens(inner, bound, out);
        }
        LensExprKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            collect_fv_expr(get_expr, bound, out);
            let mut next_bound = bound.clone();
            next_bound.insert(put_var.clone());
            collect_fv_expr(put_body, &next_bound, out);
        }
        LensExprKind::CallLens { args, .. } => {
            for arg in args {
                match arg {
                    CallArg::Val(e) => collect_fv_expr(e, bound, out),
                    CallArg::Lens(u) => collect_fv_lens(u, bound, out),
                }
            }
        }
        LensExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            collect_fv_lens(scrutinee, bound, out);
            let mut next_bound = bound.clone();
            next_bound.insert(left.clone());
            next_bound.insert(right.clone());
            collect_fv_lens(body, &next_bound, out);
        }
        LensExprKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            collect_fv_expr(cond, bound, out);
            collect_fv_lens(then_lens, bound, out);
            collect_fv_lens(else_lens, bound, out);
        }
    }
}

fn collect_all_lens_vars(
    lens: &LensExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut map = BTreeMap::new();
    collect_fv_lens(lens, bound, &mut map);
    out.extend(map.into_keys());
}

/// Computes the set of outer variables exclusively owned/locked while `lens` is open:
/// - Every `~x` target variable `x`
/// - Every linear variable consumed by `get` / `Val` arguments of `lens`
/// - Every outer variable mutated via a lens inside `LensLit.put_body`
///
/// Pure `Unrestricted` value arguments like `i : Int` in `nth_buf(~xs, i)` are copied
/// during `get` and remain freely readable in the body.
fn locked_vars_of_lens(
    lens: &LensExpr,
    vars: &BTreeMap<String, VarEntry>,
) -> BTreeSet<String> {
    let mut locked = BTreeSet::new();
    collect_locked_lens_inner(lens, &BTreeSet::new(), vars, &mut locked);
    locked
}

fn is_var_linear_in(name: &str, vars: &BTreeMap<String, VarEntry>) -> bool {
    match vars.get(name).map(|e| &e.state) {
        Some(VarState::Live(ty)) | Some(VarState::Locked { ty, .. }) => ty.is_linear(),
        Some(VarState::Dead { former_ty, .. }) => former_ty.is_linear(),
        None => false,
    }
}

fn collect_locked_lens_inner(
    lens: &LensExpr,
    bound: &BTreeSet<String>,
    vars: &BTreeMap<String, VarEntry>,
    out: &mut BTreeSet<String>,
) {
    match &lens.kind {
        LensExprKind::Var(name) => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        LensExprKind::Fst(inner) | LensExprKind::Snd(inner) => {
            collect_locked_lens_inner(inner, bound, vars, out);
        }
        LensExprKind::CallLens { args, .. } => {
            for arg in args {
                match arg {
                    CallArg::Lens(sub) => collect_locked_lens_inner(sub, bound, vars, out),
                    CallArg::Val(e) => {
                        let mut fvs = BTreeMap::new();
                        collect_fv_expr(e, bound, &mut fvs);
                        for (v, u) in fvs {
                            if u.borrowed_as_lens || is_var_linear_in(&v, vars) {
                                out.insert(v);
                            }
                        }
                    }
                }
            }
        }
        LensExprKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            let mut get_fvs = BTreeMap::new();
            collect_fv_expr(get_expr, bound, &mut get_fvs);
            for (v, u) in get_fvs {
                if u.borrowed_as_lens || is_var_linear_in(&v, vars) {
                    out.insert(v);
                }
            }
            let mut next_bound = bound.clone();
            next_bound.insert(put_var.clone());
            let mut put_fvs = BTreeMap::new();
            collect_fv_expr(put_body, &next_bound, &mut put_fvs);
            for (v, u) in put_fvs {
                if u.borrowed_as_lens || is_var_linear_in(&v, vars) {
                    out.insert(v);
                }
            }
        }
        LensExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            collect_locked_lens_inner(scrutinee, bound, vars, out);
            let mut next_bound = bound.clone();
            next_bound.insert(left.clone());
            next_bound.insert(right.clone());
            collect_locked_lens_inner(body, &next_bound, vars, out);
        }
        LensExprKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            let mut cond_fvs = BTreeMap::new();
            collect_fv_expr(cond, bound, &mut cond_fvs);
            for (v, u) in cond_fvs {
                if u.borrowed_as_lens || is_var_linear_in(&v, vars) {
                    out.insert(v);
                }
            }
            collect_locked_lens_inner(then_lens, bound, vars, out);
            collect_locked_lens_inner(else_lens, bound, vars, out);
        }
    }
}
