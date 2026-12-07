//! Intermediate `.lam` surface AST nodes bridging `LL(1)` parsing (`parser`),
//! multi-file `G_mod` linking (`loader`), Stage-1c nominal ADT elaboration
//! (`adt`), and unified `ProgramUnit` / `ReactionBody` elaboration (`elaborate`).

use std::collections::BTreeMap;
use std::fmt;

use laminar_core::{FlowType, PlainType, ProcContracts, RelAtom, Span, VarExpr};
use laminar_flow::{BinOp, Expr, ExternProcDecl, FlowProcDecl};
use laminar_reactor::{
    ActionDecl, ChildDecl, Connection, PortDecl, PortRef, Priority, SourceBinding, SpacingPolicy,
};

// ============================================================================
// Surface Types (preserving nominal `struct`/`enum` identities & spans)
// ============================================================================

/// Spanned surface plain type (`specs/004` §3.2 & `specs/015` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceType {
    pub kind: SurfaceTypeKind,
    pub span: Span,
}

/// Structure of a surface plain type prior to Stage-1c ADT erasure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceTypeKind {
    Unit,
    Empty,
    Int,
    Bool,
    Maybe(Box<SurfaceType>),
    /// Bare type identifier: built-in resource (`Buf`, `Bytes`, `Handle`, ...) or
    /// nominal `struct`/`enum` (canonicalized by `loader.rs` in multi-file packages).
    Named(String),
    /// Parameterized resource or generic ADT type application (`List(T)`, `Zip(T)`, `Pair(A, B)`).
    NamedApp {
        name: String,
        args: Vec<SurfaceType>,
    },
    Tensor(Box<SurfaceType>, Box<SurfaceType>),
    Sum(Box<SurfaceType>, Box<SurfaceType>),
    Shared(Box<SurfaceType>),
    Fn {
        params: Vec<SurfaceParamType>,
        ret: Box<SurfaceRetType>,
    },
}

impl SurfaceType {
    pub fn new(kind: SurfaceTypeKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn unit(span: Span) -> Self {
        Self::new(SurfaceTypeKind::Unit, span)
    }

    pub fn empty(span: Span) -> Self {
        Self::new(SurfaceTypeKind::Empty, span)
    }

    pub fn int(span: Span) -> Self {
        Self::new(SurfaceTypeKind::Int, span)
    }

    pub fn bool_ty(span: Span) -> Self {
        Self::new(SurfaceTypeKind::Bool, span)
    }

    pub fn maybe(inner: SurfaceType, span: Span) -> Self {
        Self::new(SurfaceTypeKind::Maybe(Box::new(inner)), span)
    }

    pub fn named(name: impl Into<String>, span: Span) -> Self {
        Self::new(SurfaceTypeKind::Named(name.into()), span)
    }

    pub fn named_app(name: impl Into<String>, args: Vec<SurfaceType>, span: Span) -> Self {
        Self::new(
            SurfaceTypeKind::NamedApp {
                name: name.into(),
                args,
            },
            span,
        )
    }

    pub fn tensor(lhs: SurfaceType, rhs: SurfaceType, span: Span) -> Self {
        Self::new(SurfaceTypeKind::Tensor(Box::new(lhs), Box::new(rhs)), span)
    }

    pub fn sum(lhs: SurfaceType, rhs: SurfaceType, span: Span) -> Self {
        Self::new(SurfaceTypeKind::Sum(Box::new(lhs), Box::new(rhs)), span)
    }

    pub fn shared(inner: SurfaceType, span: Span) -> Self {
        Self::new(SurfaceTypeKind::Shared(Box::new(inner)), span)
    }

    pub fn func(params: Vec<SurfaceParamType>, ret: SurfaceRetType, span: Span) -> Self {
        Self::new(
            SurfaceTypeKind::Fn {
                params,
                ret: Box::new(ret),
            },
            span,
        )
    }

    pub fn is_unit(&self) -> bool {
        matches!(self.kind, SurfaceTypeKind::Unit)
    }

    /// Span-insensitive structural & nominal equality (used for cross-module `extern proc`
    /// α-equivalence and Stage-1c nominal type checking).
    pub fn eq_ignore_span(&self, other: &Self) -> bool {
        match (&self.kind, &other.kind) {
            (SurfaceTypeKind::Unit, SurfaceTypeKind::Unit)
            | (SurfaceTypeKind::Empty, SurfaceTypeKind::Empty)
            | (SurfaceTypeKind::Int, SurfaceTypeKind::Int)
            | (SurfaceTypeKind::Bool, SurfaceTypeKind::Bool) => true,
            (SurfaceTypeKind::Maybe(a), SurfaceTypeKind::Maybe(b))
            | (SurfaceTypeKind::Shared(a), SurfaceTypeKind::Shared(b)) => a.eq_ignore_span(b),
            (SurfaceTypeKind::Named(a), SurfaceTypeKind::Named(b)) => a == b,
            (
                SurfaceTypeKind::NamedApp { name: n1, args: a1 },
                SurfaceTypeKind::NamedApp { name: n2, args: a2 },
            ) => {
                n1 == n2
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2.iter()).all(|(x, y)| x.eq_ignore_span(y))
            }
            (SurfaceTypeKind::Tensor(l1, r1), SurfaceTypeKind::Tensor(l2, r2))
            | (SurfaceTypeKind::Sum(l1, r1), SurfaceTypeKind::Sum(l2, r2)) => {
                l1.eq_ignore_span(l2) && r1.eq_ignore_span(r2)
            }
            (
                SurfaceTypeKind::Fn {
                    params: p1,
                    ret: r1,
                },
                SurfaceTypeKind::Fn {
                    params: p2,
                    ret: r2,
                },
            ) => {
                p1.len() == p2.len()
                    && p1.iter().zip(p2.iter()).all(|(a, b)| a.eq_ignore_span(b))
                    && r1.eq_ignore_span(r2)
            }
            // `Maybe(T)` is sugar for `1 + T`
            (SurfaceTypeKind::Maybe(a), SurfaceTypeKind::Sum(l, r))
            | (SurfaceTypeKind::Sum(l, r), SurfaceTypeKind::Maybe(a)) => {
                l.is_unit() && a.eq_ignore_span(r)
            }
            _ => false,
        }
    }

    fn is_compound_infix(&self) -> bool {
        matches!(
            self.kind,
            SurfaceTypeKind::Tensor(_, _) | SurfaceTypeKind::Sum(_, _)
        )
    }

    fn fmt_atom(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_compound_infix() {
            write!(f, "({self})")
        } else {
            write!(f, "{self}")
        }
    }
}

impl fmt::Display for SurfaceType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            SurfaceTypeKind::Unit => f.write_str("1"),
            SurfaceTypeKind::Empty => f.write_str("0"),
            SurfaceTypeKind::Int => f.write_str("Int"),
            SurfaceTypeKind::Bool => f.write_str("Bool"),
            SurfaceTypeKind::Maybe(inner) => write!(f, "Maybe({inner})"),
            SurfaceTypeKind::Named(name) => f.write_str(name),
            SurfaceTypeKind::NamedApp { name, args } => {
                write!(f, "{name}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{a}")?;
                }
                f.write_str(")")
            }
            SurfaceTypeKind::Tensor(l, r) => {
                l.fmt_atom(f)?;
                f.write_str(" ⊗ ")?;
                r.fmt_atom(f)
            }
            SurfaceTypeKind::Sum(l, r) => {
                l.fmt_atom(f)?;
                f.write_str(" ⊕ ")?;
                r.fmt_atom(f)
            }
            SurfaceTypeKind::Shared(inner) => {
                f.write_str("!")?;
                inner.fmt_atom(f)
            }
            SurfaceTypeKind::Fn { params, ret } => {
                f.write_str("Fn(")?;
                if params.len() == 1 {
                    write!(f, "{}", params[0])?;
                } else {
                    f.write_str("(")?;
                    for (i, p) in params.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{p}")?;
                    }
                    f.write_str(")")?;
                }
                write!(f, ", {ret})")
            }
        }
    }
}

/// Surface flow lens type `before / after`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceFlowType {
    pub before: SurfaceType,
    pub after: SurfaceType,
    pub span: Span,
}

impl SurfaceFlowType {
    pub fn new(before: SurfaceType, after: SurfaceType, span: Span) -> Self {
        Self {
            before,
            after,
            span,
        }
    }

    pub fn eq_ignore_span(&self, other: &Self) -> bool {
        self.before.eq_ignore_span(&other.before) && self.after.eq_ignore_span(&other.after)
    }
}

impl fmt::Display for SurfaceFlowType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} / {}", self.before, self.after)
    }
}

/// Surface procedure parameter type (`T` or `T / T'`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceParamType {
    Value(SurfaceType),
    Flow(SurfaceFlowType),
}

impl SurfaceParamType {
    pub fn eq_ignore_span(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Value(a), Self::Value(b)) => a.eq_ignore_span(b),
            (Self::Flow(a), Self::Flow(b)) => a.eq_ignore_span(b),
            _ => false,
        }
    }
}

impl fmt::Display for SurfaceParamType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value(t) => write!(f, "{t}"),
            Self::Flow(ft) => write!(f, "{ft}"),
        }
    }
}

/// Surface procedure return type (`T` or `T / T'`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceRetType {
    Plain(SurfaceType),
    Flow(SurfaceFlowType),
}

impl SurfaceRetType {
    pub fn eq_ignore_span(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Plain(a), Self::Plain(b)) => a.eq_ignore_span(b),
            (Self::Flow(a), Self::Flow(b)) => a.eq_ignore_span(b),
            _ => false,
        }
    }
}

impl fmt::Display for SurfaceRetType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plain(t) => write!(f, "{t}"),
            Self::Flow(ft) => write!(f, "{ft}"),
        }
    }
}

// ============================================================================
// Top-Level ADT Declarations (`struct` / `enum`)
// ============================================================================

/// Declared field `name: Type` inside a `struct` or named-field `enum` variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceFieldDecl {
    pub name: String,
    pub name_span: Span,
    pub ty: SurfaceType,
    pub span: Span,
}

/// Top-level `struct Name(P_1, ..., P_k)? { FieldDeclList? }` declaration (`specs/015` §2.2 & `specs/019` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceStructDecl {
    /// Canonical ADT name (equals `display_name` in single-file or entry module `v_0`;
    /// mangled to `slug(stem)__name` for non-root modules in `loader.rs`).
    pub name: String,
    /// Original surface source identifier for human-readable diagnostics.
    pub display_name: String,
    pub name_span: Span,
    /// Declared type parameters (`Vec::new()` for monomorphic structs).
    pub type_params: Vec<(String, Span)>,
    pub fields: Vec<SurfaceFieldDecl>,
    pub span: Span,
}

/// Declared payload shape of an `enum` variant (`specs/015` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceVariantPayload {
    Unit,
    Tuple(Vec<SurfaceType>),
    Struct(Vec<SurfaceFieldDecl>),
}

/// Single variant declaration inside `enum Name { ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceVariantDecl {
    pub name: String,
    pub name_span: Span,
    pub payload: SurfaceVariantPayload,
    pub span: Span,
}

/// Top-level `enum Name(P_1, ..., P_k)? { VariantList? }` declaration (`specs/015` §2.2 & `specs/019` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceEnumDecl {
    /// Canonical ADT name (`slug(stem)__name` for non-root modules).
    pub name: String,
    /// Original surface source identifier for human-readable diagnostics.
    pub display_name: String,
    pub name_span: Span,
    /// Declared type parameters (`Vec::new()` for monomorphic enums).
    pub type_params: Vec<(String, Span)>,
    pub variants: Vec<SurfaceVariantDecl>,
    pub span: Span,
}

// ============================================================================
// Surface Expressions, Patterns & Lenses (with ADT constructs)
// ============================================================================

/// Field initializer `name: expr` (or shorthand `name`) in a struct/variant literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceFieldInit {
    pub name: String,
    pub name_span: Span,
    pub value: SurfaceExpr,
    pub span: Span,
}

/// Payload initializer of an enum constructor `Enum::Variant...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceVariantInit {
    Unit,
    Tuple(Vec<SurfaceExpr>),
    Struct(Vec<SurfaceFieldInit>),
}

/// Field pattern `field` or `field: binding` inside `let S { ... }` or `E::V { ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceFieldPat {
    pub field_name: String,
    pub field_span: Span,
    pub binding: String,
    pub binding_span: Span,
    pub span: Span,
}

/// Owned value or borrowed lens scrutinee for `let S { ... } = ...` or `match ... { ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceScrutinee {
    Val(Box<SurfaceExpr>),
    Lens(Box<SurfaceLensExpr>),
}

/// Variant payload pattern inside a `match` arm (`specs/015` §2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceMatchPatPayload {
    Unit,
    Tuple(Vec<(String, Span)>),
    Struct {
        fields: Vec<SurfaceFieldPat>,
        has_rest: bool,
        rest_span: Option<Span>,
    },
}

/// Match arm pattern (`_` or `Enum::Variant...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceMatchPat {
    pub kind: SurfaceMatchPatKind,
    pub span: Span,
}

/// Structure of a [`SurfaceMatchPat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceMatchPatKind {
    Wildcard,
    Variant {
        enum_name: String,
        enum_span: Span,
        /// Optional explicit type arguments on a generic enum pattern (`Result(Buf, Int)::Ok(b)`).
        type_args: Vec<SurfaceType>,
        variant_name: String,
        variant_span: Span,
        payload: Box<SurfaceMatchPatPayload>,
    },
}

/// Single `pat => body` arm of a `match` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceMatchArm {
    pub pat: SurfaceMatchPat,
    pub body: SurfaceExpr,
    pub span: Span,
}

/// Value or lens call argument in surface AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceCallArg {
    Val(SurfaceExpr),
    Lens(SurfaceLensExpr),
}

/// Spanned surface value expression (`specs/004` §3.4 & `specs/015` §2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceExpr {
    pub kind: SurfaceExprKind,
    pub span: Span,
}

/// Structure of a [`SurfaceExpr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceExprKind {
    Unit,
    Int(i64),
    Bool(bool),
    Bytes(Vec<u8>),
    Var(String),
    BinOp {
        op: BinOp,
        lhs: Box<SurfaceExpr>,
        rhs: Box<SurfaceExpr>,
    },
    Assign {
        target: Box<SurfaceLensExpr>,
        value: Box<SurfaceExpr>,
    },
    Call {
        callee: String,
        args: Vec<SurfaceCallArg>,
    },
    Let {
        name: String,
        value: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
    LetPair {
        left: String,
        right: String,
        value: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
    LetPairLens {
        left: String,
        right: String,
        scrutinee: Box<SurfaceLensExpr>,
        body: Box<SurfaceExpr>,
    },
    LetStruct {
        struct_name: String,
        struct_span: Span,
        /// Optional explicit type arguments on a generic struct destructuring pattern (`let Pair(Int, Buf) { ... } = p;`).
        type_args: Vec<SurfaceType>,
        fields: Vec<SurfaceFieldPat>,
        has_rest: bool,
        rest_span: Option<Span>,
        scrutinee: SurfaceScrutinee,
        body: Box<SurfaceExpr>,
    },
    Pair(Box<SurfaceExpr>, Box<SurfaceExpr>),
    Inl {
        val: Box<SurfaceExpr>,
        right_ty: SurfaceType,
    },
    Inr {
        left_ty: SurfaceType,
        val: Box<SurfaceExpr>,
    },
    If {
        cond: Box<SurfaceExpr>,
        then_br: Box<SurfaceExpr>,
        else_br: Box<SurfaceExpr>,
    },
    CaseSum {
        scrutinee: Box<SurfaceExpr>,
        left_var: String,
        left_br: Box<SurfaceExpr>,
        right_var: String,
        right_br: Box<SurfaceExpr>,
    },
    CaseSumLens {
        scrutinee: Box<SurfaceLensExpr>,
        left_var: String,
        left_br: Box<SurfaceExpr>,
        right_var: String,
        right_br: Box<SurfaceExpr>,
    },
    Match {
        scrutinee: SurfaceScrutinee,
        arms: Vec<SurfaceMatchArm>,
    },
    StructLit {
        name: String,
        name_span: Span,
        /// Explicit type arguments for generic structs (`Pair(Int, Buf) { ... }`).
        type_args: Vec<SurfaceType>,
        fields: Vec<SurfaceFieldInit>,
    },
    EnumLit {
        enum_name: String,
        enum_span: Span,
        /// Explicit type arguments for generic enums (`Result(Buf, Int)::Ok(b)`).
        type_args: Vec<SurfaceType>,
        variant_name: String,
        variant_span: Span,
        payload: SurfaceVariantInit,
    },
    FieldAccess {
        target: Box<SurfaceExpr>,
        field: String,
        field_span: Span,
    },
    Closure {
        param_name: String,
        param_ty: Box<SurfaceParamType>,
        ret_ty: Box<SurfaceType>,
        body: Box<SurfaceExpr>,
    },
    ApplyClosure {
        func: Box<SurfaceExpr>,
        arg: Box<SurfaceCallArg>,
    },
    PromoteShared(Box<SurfaceExpr>),
}

impl SurfaceExpr {
    pub fn new(kind: SurfaceExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn unit(span: Span) -> Self {
        Self::new(SurfaceExprKind::Unit, span)
    }

    pub fn int(n: i64, span: Span) -> Self {
        Self::new(SurfaceExprKind::Int(n), span)
    }

    pub fn bool_lit(b: bool, span: Span) -> Self {
        Self::new(SurfaceExprKind::Bool(b), span)
    }

    pub fn bytes(bytes: Vec<u8>, span: Span) -> Self {
        Self::new(SurfaceExprKind::Bytes(bytes), span)
    }

    pub fn var(name: impl Into<String>, span: Span) -> Self {
        Self::new(SurfaceExprKind::Var(name.into()), span)
    }

    pub fn bin_op(op: BinOp, lhs: SurfaceExpr, rhs: SurfaceExpr, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span,
        )
    }

    pub fn assign(target: SurfaceLensExpr, value: SurfaceExpr, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::Assign {
                target: Box::new(target),
                value: Box::new(value),
            },
            span,
        )
    }

    pub fn call(callee: impl Into<String>, args: Vec<SurfaceCallArg>, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::Call {
                callee: callee.into(),
                args,
            },
            span,
        )
    }

    pub fn let_in(
        name: impl Into<String>,
        value: SurfaceExpr,
        body: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::Let {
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
        value: SurfaceExpr,
        body: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::LetPair {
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
        scrutinee: SurfaceLensExpr,
        body: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::LetPairLens {
                left: left.into(),
                right: right.into(),
                scrutinee: Box::new(scrutinee),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn pair(lhs: SurfaceExpr, rhs: SurfaceExpr, span: Span) -> Self {
        Self::new(SurfaceExprKind::Pair(Box::new(lhs), Box::new(rhs)), span)
    }

    pub fn inl(val: SurfaceExpr, right_ty: SurfaceType, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::Inl {
                val: Box::new(val),
                right_ty,
            },
            span,
        )
    }

    pub fn inr(left_ty: SurfaceType, val: SurfaceExpr, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::Inr {
                left_ty,
                val: Box::new(val),
            },
            span,
        )
    }

    pub fn if_expr(
        cond: SurfaceExpr,
        then_br: SurfaceExpr,
        else_br: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            },
            span,
        )
    }

    pub fn case_sum(
        scrutinee: SurfaceExpr,
        left_var: impl Into<String>,
        left_br: SurfaceExpr,
        right_var: impl Into<String>,
        right_br: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::CaseSum {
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
        scrutinee: SurfaceLensExpr,
        left_var: impl Into<String>,
        left_br: SurfaceExpr,
        right_var: impl Into<String>,
        right_br: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::CaseSumLens {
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
        param_ty: SurfaceParamType,
        ret_ty: SurfaceType,
        body: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceExprKind::Closure {
                param_name: param_name.into(),
                param_ty: Box::new(param_ty),
                ret_ty: Box::new(ret_ty),
                body: Box::new(body),
            },
            span,
        )
    }

    pub fn apply_closure(func: SurfaceExpr, arg: SurfaceCallArg, span: Span) -> Self {
        Self::new(
            SurfaceExprKind::ApplyClosure {
                func: Box::new(func),
                arg: Box::new(arg),
            },
            span,
        )
    }

    pub fn promote_shared(inner: SurfaceExpr, span: Span) -> Self {
        Self::new(SurfaceExprKind::PromoteShared(Box::new(inner)), span)
    }
}

/// Spanned surface flow-lens expression (`specs/004` §3.4 & `specs/015` §2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceLensExpr {
    pub kind: SurfaceLensExprKind,
    pub span: Span,
}

/// Structure of a [`SurfaceLensExpr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceLensExprKind {
    Var(String),
    Fst(Box<SurfaceLensExpr>),
    Snd(Box<SurfaceLensExpr>),
    FieldProj {
        base: Box<SurfaceLensExpr>,
        field: String,
        field_span: Span,
    },
    LensLit {
        get_expr: Box<SurfaceExpr>,
        put_var: String,
        put_ty: SurfaceType,
        put_body: Box<SurfaceExpr>,
    },
    CallLens {
        callee: String,
        args: Vec<SurfaceCallArg>,
    },
    LetPairLens {
        left: String,
        right: String,
        scrutinee: Box<SurfaceLensExpr>,
        body: Box<SurfaceLensExpr>,
    },
    IfLens {
        cond: Box<SurfaceExpr>,
        then_lens: Box<SurfaceLensExpr>,
        else_lens: Box<SurfaceLensExpr>,
    },
}

impl SurfaceLensExpr {
    pub fn new(kind: SurfaceLensExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn var(name: impl Into<String>, span: Span) -> Self {
        Self::new(SurfaceLensExprKind::Var(name.into()), span)
    }

    pub fn fst(inner: SurfaceLensExpr, span: Span) -> Self {
        Self::new(SurfaceLensExprKind::Fst(Box::new(inner)), span)
    }

    pub fn snd(inner: SurfaceLensExpr, span: Span) -> Self {
        Self::new(SurfaceLensExprKind::Snd(Box::new(inner)), span)
    }

    pub fn field_proj(
        base: SurfaceLensExpr,
        field: impl Into<String>,
        field_span: Span,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceLensExprKind::FieldProj {
                base: Box::new(base),
                field: field.into(),
                field_span,
            },
            span,
        )
    }

    pub fn lens_lit(
        get_expr: SurfaceExpr,
        put_var: impl Into<String>,
        put_ty: SurfaceType,
        put_body: SurfaceExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceLensExprKind::LensLit {
                get_expr: Box::new(get_expr),
                put_var: put_var.into(),
                put_ty,
                put_body: Box::new(put_body),
            },
            span,
        )
    }

    pub fn call_lens(callee: impl Into<String>, args: Vec<SurfaceCallArg>, span: Span) -> Self {
        Self::new(
            SurfaceLensExprKind::CallLens {
                callee: callee.into(),
                args,
            },
            span,
        )
    }

    pub fn if_lens(
        cond: SurfaceExpr,
        then_lens: SurfaceLensExpr,
        else_lens: SurfaceLensExpr,
        span: Span,
    ) -> Self {
        Self::new(
            SurfaceLensExprKind::IfLens {
                cond: Box::new(cond),
                then_lens: Box::new(then_lens),
                else_lens: Box::new(else_lens),
            },
            span,
        )
    }
}

// ============================================================================
// Surface Procedure, Import & Reactor Declarations
// ============================================================================

/// Surface procedure parameter (`name: SurfaceParamType`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceProcParam {
    pub name: String,
    pub ty: SurfaceParamType,
    pub span: Span,
}

impl SurfaceProcParam {
    pub fn new(name: impl Into<String>, ty: SurfaceParamType, span: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            span,
        }
    }

    pub fn value(name: impl Into<String>, ty: SurfaceType, span: Span) -> Self {
        Self::new(name, SurfaceParamType::Value(ty), span)
    }
}

/// Surface `extern proc name(...) -> Ret;` declaration preserving nominal ADT types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceExternProcDecl {
    pub name: String,
    pub params: Vec<SurfaceProcParam>,
    pub ret: SurfaceRetType,
    pub span: Span,
}

impl SurfaceExternProcDecl {
    pub fn plain(
        name: impl Into<String>,
        params: Vec<SurfaceProcParam>,
        ret: SurfaceType,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            params,
            ret: SurfaceRetType::Plain(ret),
            span,
        }
    }
}

/// Body of a surface `proc` declaration (plain expression or flow lens expression).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceFlowBody {
    Plain(SurfaceExpr),
    Lens(SurfaceLensExpr),
}

/// Surface `proc name(...) -> Ret { ... }` declaration preserving nominal ADT types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceFlowProcDecl {
    pub name: String,
    pub params: Vec<SurfaceProcParam>,
    pub ret: SurfaceRetType,
    pub body: SurfaceFlowBody,
    pub span: Span,
}

/// Single identifier listed in `exposing (sym_1, sym_2)` (`specs/005-module-imports.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceExposeItem {
    pub name: String,
    pub span: Span,
}

/// Header-only `import "path.lam" exposing (sym_1, ...);` declaration (`specs/005-module-imports.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceImportDecl {
    pub path: String,
    pub path_span: Span,
    pub exposing: Vec<SurfaceExposeItem>,
    pub span: Span,
}

/// Category of a top-level `.lam` declaration in `TopDecl*` (`specs/005` §4.1 & `specs/015` §5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TopDeclKind {
    Struct,
    Enum,
    ExternProc,
    Proc,
    Reactor,
}

/// Source-order metadata for a top-level declaration in a `.lam` file, recording
/// both its identifier `name_span` (for `E-IMPORT-COLLISION`) and `decl_span`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceTopDeclMeta {
    pub kind: TopDeclKind,
    pub name: String,
    pub name_span: Span,
    pub decl_span: Span,
}

/// Complete parsed `.lam` surface program prior to Stage-1c ADT erasure and
/// reaction-body lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceProgram {
    pub imports: Vec<SurfaceImportDecl>,
    pub structs: Vec<SurfaceStructDecl>,
    pub enums: Vec<SurfaceEnumDecl>,
    pub externs: Vec<SurfaceExternProcDecl>,
    pub procs: Vec<SurfaceFlowProcDecl>,
    pub proc_contracts: BTreeMap<String, ProcContracts>,
    pub reactors: Vec<SurfaceReactorDecl>,
    /// Source-order top-level declaration metadata (`struct`, `enum`, `extern proc`, `proc`, `reactor`).
    pub top_decls: Vec<SurfaceTopDeclMeta>,
    /// Auto-synthesized `assert_*` / `div_int` intrinsic extern declarations referenced in `procs` / reactions.
    pub synthesized_asserts: Vec<SurfaceExternProcDecl>,
}

/// Surface `input`/`output` port declaration preserving nominal ADT types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfacePortDecl {
    pub name: String,
    pub ty: SurfaceType,
    pub span: Span,
}

/// Surface `logical`/`physical action` declaration preserving nominal ADT types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceActionDecl {
    pub name: String,
    pub is_logical: bool,
    pub payload_ty: SurfaceType,
    pub min_delay: u64,
    pub min_spacing: u64,
    pub policy: SpacingPolicy,
    pub capacity: Option<usize>,
    pub span: Span,
}

/// Parsed `reactor Name { ... }` declaration with surface-level types, reaction
/// bodies, and optional relational state invariants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceReactorDecl {
    pub name: String,
    pub state: Option<SurfaceStateDecl>,
    pub inputs: Vec<SurfacePortDecl>,
    pub outputs: Vec<SurfacePortDecl>,
    pub actions: Vec<SurfaceActionDecl>,
    pub children: Vec<ChildDecl>,
    pub connections: Vec<Connection>,
    pub invariants: Vec<SurfaceInvariant>,
    pub decreases: Option<(VarExpr, Span)>,
    pub reactions: Vec<SurfaceReactionDecl>,
    pub span: Span,
}

/// Parsed `state name : SurfaceType [= SurfaceExpr];` member on a reactor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceStateDecl {
    pub name: String,
    pub ty: SurfaceType,
    pub init_expr: Option<SurfaceExpr>,
    pub span: Span,
}

/// Parsed `invariant φ;` relational formula on a reactor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceInvariant {
    pub atoms: Vec<RelAtom>,
    pub span: Span,
}

/// Declared writable port effect mode (`OutLin` vs `OutShare`) in a reaction header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectMode {
    OutLin,
    OutShare,
}

/// Surface trigger binding (`startup`, `shutdown`, `x : target`, or unit `target`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceTrigger {
    Startup(Span),
    Shutdown(Span),
    Bound {
        var: Option<String>,
        target: PortRef,
        span: Span,
    },
}

/// Surface writable port effect (`port : OutLin(T)` or `port : OutShare(T)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceEffect {
    pub port: PortRef,
    pub mode: EffectMode,
    pub payload_ty: SurfaceType,
    pub span: Span,
}

/// Surface schedulable action capability (`act : ActCap(T)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceActionCap {
    pub action: String,
    pub payload_ty: SurfaceType,
    pub span: Span,
}

/// Surface `reaction name ... { body }` before ADT erasure and `ReactionBody` elaboration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceReactionDecl {
    pub name: String,
    pub priority: Priority,
    pub state_clause: Option<(String, SurfaceFlowType, Span)>,
    pub triggers: Vec<SurfaceTrigger>,
    pub sources: Vec<(SourceBinding, Option<SurfaceType>)>,
    pub effects: Vec<SurfaceEffect>,
    pub actions: Vec<SurfaceActionCap>,
    pub body: SurfaceExpr,
    pub span: Span,
}

// ============================================================================
// Post-ADT-Erasure Lowered Surface Program (input to `elaborate.rs`)
// ============================================================================

/// Surface program after Stage-1c has validated and erased all nominal `struct`
/// and `enum` declarations onto unboxed `PlainType::Tensor` / `PlainType::Sum`
/// and lowered `match` / struct constructs onto `laminar_flow::Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredSurfaceProgram {
    pub externs: Vec<ExternProcDecl>,
    pub procs: Vec<FlowProcDecl>,
    pub proc_contracts: BTreeMap<String, ProcContracts>,
    pub reactors: Vec<LoweredReactorDecl>,
    pub synthesized_asserts: Vec<ExternProcDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredReactorDecl {
    pub name: String,
    pub state: Option<LoweredStateDecl>,
    pub inputs: Vec<PortDecl>,
    pub outputs: Vec<PortDecl>,
    pub actions: Vec<ActionDecl>,
    pub children: Vec<ChildDecl>,
    pub connections: Vec<Connection>,
    pub invariants: Vec<SurfaceInvariant>,
    pub decreases: Option<(VarExpr, Span)>,
    pub reactions: Vec<LoweredReactionDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredStateDecl {
    pub name: String,
    pub ty: PlainType,
    pub init_expr: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredEffect {
    pub port: PortRef,
    pub mode: EffectMode,
    pub payload_ty: PlainType,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredActionCap {
    pub action: String,
    pub payload_ty: PlainType,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoweredReactionDecl {
    pub name: String,
    pub priority: Priority,
    pub state_clause: Option<(String, FlowType, Span)>,
    pub triggers: Vec<SurfaceTrigger>,
    pub sources: Vec<(SourceBinding, Option<PlainType>)>,
    pub effects: Vec<LoweredEffect>,
    pub actions: Vec<LoweredActionCap>,
    pub body: Expr,
    pub span: Span,
}
