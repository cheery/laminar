//! Core typed `λ_F⁰` abstract syntax tree (`specs/001-flow-to-lpvm.md` §1).
//!
//! Represents uncurried multi-parameter procedures (`T01`), plain and flow-lens
//! signatures, expressions, and static/dynamic lens expressions with source spans.

use std::fmt;

use laminar_core::{CmpOp, FlowType, ParamType, PlainType, RetType, Span};

/// Top-level `λ_F⁰` compilation unit containing external declarations and user procedures.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FlowModule {
    pub externs: Vec<ExternProcDecl>,
    pub procs: Vec<FlowProcDecl>,
}

/// Typed formal parameter `(name : ParamType)` on a procedure declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcParam {
    pub name: String,
    pub ty: ParamType,
    pub span: Span,
}

/// External first-order procedure signature (`extern proc name(params...) -> RetType`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternProcDecl {
    pub name: String,
    pub params: Vec<ProcParam>,
    pub ret: RetType,
    pub span: Span,
}

/// Body of a `λ_F⁰` procedure: either a plain value expression (`RetType::Plain`)
/// or a returned lens expression (`RetType::Flow`, e.g., `POS-04` `nth_buf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlowBody {
    Plain(Expr),
    Lens(LensExpr),
}

/// User-defined `λ_F⁰` procedure (`proc name(params...) -> RetType { body }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowProcDecl {
    pub name: String,
    pub params: Vec<ProcParam>,
    pub ret: RetType,
    pub body: FlowBody,
    pub span: Span,
}

/// Binary scalar arithmetic, comparison, and boolean operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

/// Call-site argument: either a value expression (`t`) or a flow borrow lens (`~u`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallArg {
    Val(Expr),
    Lens(LensExpr),
}

/// Spanned `λ_F⁰` value expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Variants of `λ_F⁰` value expressions (`specs/001-flow-to-lpvm.md` §1.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    /// Unit literal `()` of type `1`.
    Unit,
    /// 64-bit integer literal of type `Int`.
    Int(i64),
    /// Boolean literal of type `Bool`.
    Bool(bool),
    /// Immutable byte-slice literal `b"..."` of unrestricted type `!Bytes` (`specs/006` §2).
    Bytes(Vec<u8>),
    /// Variable reference `x` (`Flow-Var`: consumes linear `x ↦ x†`, preserves unrestricted `x`).
    Var(String),
    /// Binary scalar operation `lhs op rhs`.
    BinOp {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Lens assignment `target := value`, returning the displaced focus (`1` on `FVar-Dead`).
    Assign {
        target: Box<LensExpr>,
        value: Box<Expr>,
    },
    /// First-order uncurried procedure call `callee(args...)` (`T01`).
    Call {
        callee: String,
        args: Vec<CallArg>,
    },
    /// Sequential let-binding `let name = value in body` (`T01` sequential threading).
    Let {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// Owned multiplicative pair elimination `let (left, right) = value in body` (`⊗-E`).
    LetPair {
        left: String,
        right: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// Flow lens multiplicative pair elimination `let (left, right) = ~scrutinee in body` (`~⊗-E`).
    LetPairLens {
        left: String,
        right: String,
        scrutinee: Box<LensExpr>,
        body: Box<Expr>,
    },
    /// Multiplicative pair introduction `(lhs, rhs)` (`⊗-I`).
    Pair(Box<Expr>, Box<Expr>),
    /// Left sum injection `inl(val) : typeof(val) ⊕ right_ty` (`⊕-I₁`).
    Inl {
        val: Box<Expr>,
        right_ty: PlainType,
    },
    /// Right sum injection `inr(val) : left_ty ⊕ typeof(val)` (`⊕-I₂`).
    Inr {
        left_ty: PlainType,
        val: Box<Expr>,
    },
    /// Boolean conditional `if cond then then_br else else_br`.
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    /// Owned additive sum elimination `case scrutinee of inl(left_var) -> left_br | inr(right_var) -> right_br` (`⊕-E`).
    CaseSum {
        scrutinee: Box<Expr>,
        left_var: String,
        left_br: Box<Expr>,
        right_var: String,
        right_br: Box<Expr>,
    },
    /// Flow lens sum elimination `case ~scrutinee of inl(left_var) -> left_br | inr(right_var) -> right_br` (`~⊕-E`).
    CaseSumLens {
        scrutinee: Box<LensExpr>,
        left_var: String,
        left_br: Box<Expr>,
        right_var: String,
        right_br: Box<Expr>,
    },
    /// Owned-capture linear closure `fn(param_name: param_ty) -> ret_ty { body }` (`⊸-I`, `T01`).
    Closure {
        param_name: String,
        param_ty: ParamType,
        ret_ty: PlainType,
        body: Box<Expr>,
    },
    /// Closure application `func(arg)` (`⊸-E`).
    ApplyClosure {
        func: Box<Expr>,
        arg: Box<CallArg>,
    },
    /// Exponential promotion `!expr` producing `!A` when all consumed/captured inputs are `Unrestricted`.
    PromoteShared(Box<Expr>),
}

/// Spanned `λ_F⁰` flow lens expression (`~u : A / B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LensExpr {
    pub kind: LensExprKind,
    pub span: Span,
}

/// Variants of `λ_F⁰` flow lens expressions (`specs/001-flow-to-lpvm.md` §1.3 & §3.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LensExprKind {
    /// Variable lens `~x` (`FVar-Live`: `x : A ⊢ ~x : A / B ⊣ x : B`,
    /// or `FVar-Dead`: `x† ⊢ ~x : 1 / B ⊣ x : B`).
    Var(String),
    /// First-projection lens `fst(~inner)` focusing on `A / A'` inside `(A ⊗ B) / (A' ⊗ B)`.
    Fst(Box<LensExpr>),
    /// Second-projection lens `snd(~inner)` focusing on `B / B'` inside `(A ⊗ B) / (A ⊗ B')`.
    Snd(Box<LensExpr>),
    /// Explicit split lens literal `lens (put_var : put_ty) <- get_expr in put_body`.
    LensLit {
        get_expr: Box<Expr>,
        put_var: String,
        put_ty: PlainType,
        put_body: Box<Expr>,
    },
    /// Call to a lens-returning procedure `callee(args...)` (`RetType::Flow`, e.g., `nth_buf(~xs, i)`).
    CallLens {
        callee: String,
        args: Vec<CallArg>,
    },
    /// Pair lens destructuring `let (left, right) = ~scrutinee in body` yielding a sub-lens (`POS-04`).
    LetPairLens {
        left: String,
        right: String,
        scrutinee: Box<LensExpr>,
        body: Box<LensExpr>,
    },
    /// Conditional lens `if cond then then_lens else else_lens` (`POS-04`).
    IfLens {
        cond: Box<Expr>,
        then_lens: Box<LensExpr>,
        else_lens: Box<LensExpr>,
    },
}

impl FlowModule {
    /// Creates an empty `FlowModule`.
    pub fn new(externs: Vec<ExternProcDecl>, procs: Vec<FlowProcDecl>) -> Self {
        Self { externs, procs }
    }
}

impl ProcParam {
    /// Constructs a typed procedure parameter with an explicit span.
    pub fn new(name: impl Into<String>, ty: ParamType, span: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            span,
        }
    }

    /// Constructs a consuming value parameter `name : ty` (`ty / 1`).
    pub fn value(name: impl Into<String>, ty: PlainType, span: Span) -> Self {
        Self::new(name, ParamType::Value(ty), span)
    }

    /// Constructs a flow lens parameter `name : before / after`.
    pub fn flow(
        name: impl Into<String>,
        before: PlainType,
        after: PlainType,
        span: Span,
    ) -> Self {
        Self::new(name, ParamType::Flow(FlowType::new(before, after)), span)
    }

    /// Constructs an invariant borrow parameter `name : ty / ty`.
    pub fn borrow(name: impl Into<String>, ty: PlainType, span: Span) -> Self {
        Self::new(name, ParamType::Flow(FlowType::invariant(ty)), span)
    }
}

impl ExternProcDecl {
    /// Constructs an external procedure declaration returning a plain value `PlainType`.
    pub fn plain(
        name: impl Into<String>,
        params: Vec<ProcParam>,
        ret: PlainType,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            params,
            ret: RetType::Plain(ret),
            span,
        }
    }

    /// Constructs an external procedure declaration returning a lens `FlowType`.
    pub fn lens(
        name: impl Into<String>,
        params: Vec<ProcParam>,
        ret: FlowType,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            params,
            ret: RetType::Flow(ret),
            span,
        }
    }
}

impl FlowProcDecl {
    /// Constructs a user procedure returning a plain value `PlainType`.
    pub fn plain(
        name: impl Into<String>,
        params: Vec<ProcParam>,
        ret: PlainType,
        body: Expr,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            params,
            ret: RetType::Plain(ret),
            body: FlowBody::Plain(body),
            span,
        }
    }

    /// Constructs a user procedure returning a flow lens `FlowType` (e.g., `nth_buf`).
    pub fn lens(
        name: impl Into<String>,
        params: Vec<ProcParam>,
        ret: FlowType,
        body: LensExpr,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            params,
            ret: RetType::Flow(ret),
            body: FlowBody::Lens(body),
            span,
        }
    }
}

impl BinOp {
    /// Maps comparison operators to [`CmpOp`] when lowering guards directly to `switch_cmp`.
    pub const fn as_cmp_op(self) -> Option<CmpOp> {
        match self {
            Self::Eq => Some(CmpOp::Eq),
            Self::Ne => Some(CmpOp::Ne),
            Self::Lt => Some(CmpOp::Lt),
            Self::Le => Some(CmpOp::Le),
            Self::Gt => Some(CmpOp::Gt),
            Self::Ge => Some(CmpOp::Ge),
            Self::Add | Self::Sub | Self::Mul | Self::And | Self::Or => None,
        }
    }
}

impl CallArg {
    /// Returns the source span of this call argument.
    pub fn span(&self) -> &Span {
        match self {
            Self::Val(e) => &e.span,
            Self::Lens(u) => &u.span,
        }
    }
}

impl Expr {
    /// Constructs a spanned `Expr`.
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn unit(span: Span) -> Self {
        Self::new(ExprKind::Unit, span)
    }

    pub fn int(val: i64, span: Span) -> Self {
        Self::new(ExprKind::Int(val), span)
    }

    pub fn bool_lit(val: bool, span: Span) -> Self {
        Self::new(ExprKind::Bool(val), span)
    }

    pub fn bytes(bytes: impl Into<Vec<u8>>, span: Span) -> Self {
        Self::new(ExprKind::Bytes(bytes.into()), span)
    }

    pub fn var(name: impl Into<String>, span: Span) -> Self {
        Self::new(ExprKind::Var(name.into()), span)
    }

    pub fn bin_op(op: BinOp, lhs: Expr, rhs: Expr, span: Span) -> Self {
        Self::new(
            ExprKind::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span,
        )
    }

    pub fn assign(target: LensExpr, value: Expr, span: Span) -> Self {
        Self::new(
            ExprKind::Assign {
                target: Box::new(target),
                value: Box::new(value),
            },
            span,
        )
    }

    pub fn call(callee: impl Into<String>, args: Vec<CallArg>, span: Span) -> Self {
        Self::new(
            ExprKind::Call {
                callee: callee.into(),
                args,
            },
            span,
        )
    }

    pub fn let_in(name: impl Into<String>, value: Expr, body: Expr, span: Span) -> Self {
        Self::new(
            ExprKind::Let {
                name: name.into(),
                value: Box::new(value),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn let_pair(
        left: impl Into<String>,
        right: impl Into<String>,
        value: Expr,
        body: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            ExprKind::LetPair {
                left: left.into(),
                right: right.into(),
                value: Box::new(value),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn let_pair_lens(
        left: impl Into<String>,
        right: impl Into<String>,
        scrutinee: LensExpr,
        body: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            ExprKind::LetPairLens {
                left: left.into(),
                right: right.into(),
                scrutinee: Box::new(scrutinee),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn pair(lhs: Expr, rhs: Expr, span: Span) -> Self {
        Self::new(ExprKind::Pair(Box::new(lhs), Box::new(rhs)), span)
    }

    pub fn inl(val: Expr, right_ty: PlainType, span: Span) -> Self {
        Self::new(
            ExprKind::Inl {
                val: Box::new(val),
                right_ty,
            },
            span,
        )
    }

    pub fn inr(left_ty: PlainType, val: Expr, span: Span) -> Self {
        Self::new(
            ExprKind::Inr {
                left_ty,
                val: Box::new(val),
            },
            span,
        )
    }

    pub fn if_expr(cond: Expr, then_br: Expr, else_br: Expr, span: Span) -> Self {
        Self::new(
            ExprKind::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            },
            span,
        )
    }

    pub fn case_sum(
        scrutinee: Expr,
        left_var: impl Into<String>,
        left_br: Expr,
        right_var: impl Into<String>,
        right_br: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            ExprKind::CaseSum {
                scrutinee: Box::new(scrutinee),
                left_var: left_var.into(),
                left_br: Box::new(left_br),
                right_var: right_var.into(),
                right_br: Box::new(right_br),
            },
            span,
        )
    }

    pub fn case_sum_lens(
        scrutinee: LensExpr,
        left_var: impl Into<String>,
        left_br: Expr,
        right_var: impl Into<String>,
        right_br: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            ExprKind::CaseSumLens {
                scrutinee: Box::new(scrutinee),
                left_var: left_var.into(),
                left_br: Box::new(left_br),
                right_var: right_var.into(),
                right_br: Box::new(right_br),
            },
            span,
        )
    }

    pub fn closure(
        param_name: impl Into<String>,
        param_ty: ParamType,
        ret_ty: PlainType,
        body: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            ExprKind::Closure {
                param_name: param_name.into(),
                param_ty,
                ret_ty,
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn apply_closure(func: Expr, arg: CallArg, span: Span) -> Self {
        Self::new(
            ExprKind::ApplyClosure {
                func: Box::new(func),
                arg: Box::new(arg),
            },
            span,
        )
    }

    pub fn promote_shared(inner: Expr, span: Span) -> Self {
        Self::new(ExprKind::PromoteShared(Box::new(inner)), span)
    }
}

impl LensExpr {
    /// Constructs a spanned `LensExpr`.
    pub fn new(kind: LensExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn var(name: impl Into<String>, span: Span) -> Self {
        Self::new(LensExprKind::Var(name.into()), span)
    }

    pub fn fst(inner: LensExpr, span: Span) -> Self {
        Self::new(LensExprKind::Fst(Box::new(inner)), span)
    }

    pub fn snd(inner: LensExpr, span: Span) -> Self {
        Self::new(LensExprKind::Snd(Box::new(inner)), span)
    }

    pub fn lens_lit(
        get_expr: Expr,
        put_var: impl Into<String>,
        put_ty: PlainType,
        put_body: Expr,
        span: Span,
    ) -> Self {
        Self::new(
            LensExprKind::LensLit {
                get_expr: Box::new(get_expr),
                put_var: put_var.into(),
                put_ty,
                put_body: Box::new(put_body),
            },
            span,
        )
    }

    pub fn call_lens(callee: impl Into<String>, args: Vec<CallArg>, span: Span) -> Self {
        Self::new(
            LensExprKind::CallLens {
                callee: callee.into(),
                args,
            },
            span,
        )
    }

    pub fn let_pair_lens(
        left: impl Into<String>,
        right: impl Into<String>,
        scrutinee: LensExpr,
        body: LensExpr,
        span: Span,
    ) -> Self {
        Self::new(
            LensExprKind::LetPairLens {
                left: left.into(),
                right: right.into(),
                scrutinee: Box::new(scrutinee),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn if_lens(cond: Expr, then_lens: LensExpr, else_lens: LensExpr, span: Span) -> Self {
        Self::new(
            LensExprKind::IfLens {
                cond: Box::new(cond),
                then_lens: Box::new(then_lens),
                else_lens: Box::new(else_lens),
            },
            span,
        )
    }
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Add => f.write_str("+"),
            Self::Sub => f.write_str("-"),
            Self::Mul => f.write_str("*"),
            Self::Eq => f.write_str("=="),
            Self::Ne => f.write_str("!="),
            Self::Lt => f.write_str("<"),
            Self::Le => f.write_str("<="),
            Self::Gt => f.write_str(">"),
            Self::Ge => f.write_str(">="),
            Self::And => f.write_str("&&"),
            Self::Or => f.write_str("||"),
        }
    }
}
