//! Stage-1c nominal & generic `struct`/`enum` ADT validation, acyclic template
//! dependency checking (`G_adt`), demand-driven memoized monomorphization,
//! compositional `Unrestricted(ADT)` / `!`-sharing checks, and deterministic
//! structural erasure onto unboxed `Tensor`/`Sum` IR and complementary
//! `CaseSum`/`CaseSumLens` guard trees (`specs/015-surface-adts.md`,
//! `specs/019-generic-adts.md`).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use laminar_core::{Diagnostic, FlowType, ParamType, PlainType, RetType, Span};
use laminar_flow::{
    BinOp, CallArg, Expr, ExprKind, ExternProcDecl, FlowBody, FlowProcDecl, LensExpr,
    LensExprKind, ProcParam,
};
use laminar_reactor::{ActionDecl, PortDecl, PortRef};

use crate::loader::sort_diagnostics;
use crate::surface::{
    LoweredActionCap, LoweredEffect, LoweredReactionDecl, LoweredReactorDecl, LoweredStateDecl,
    LoweredSurfaceProgram, SurfaceCallArg, SurfaceEnumDecl, SurfaceExpr, SurfaceExprKind,
    SurfaceExternProcDecl, SurfaceFieldDecl, SurfaceFieldInit, SurfaceFieldPat, SurfaceFlowBody,
    SurfaceFlowType, SurfaceLensExpr, SurfaceLensExprKind, SurfaceMatchArm, SurfaceMatchPatKind,
    SurfaceMatchPatPayload, SurfaceParamType, SurfaceProgram, SurfaceReactorDecl, SurfaceRetType,
    SurfaceScrutinee, SurfaceStructDecl, SurfaceTrigger, SurfaceType, SurfaceTypeKind,
    SurfaceVariantInit, SurfaceVariantPayload, TopDeclKind,
};
use crate::{
    E_ADT_ARITY_MISMATCH, E_ADT_DUPLICATE_FIELD, E_ADT_DUPLICATE_TYPE_PARAM,
    E_ADT_DUPLICATE_VARIANT, E_ADT_EMPTY_ENUM, E_ADT_FIELD_MISMATCH, E_ADT_LINEAR_FIELD_DROP,
    E_ADT_LINEAR_SHARED, E_ADT_MONO_DEPTH, E_ADT_NONEXHAUSTIVE_MATCH, E_ADT_RECURSIVE_TYPE,
    E_ADT_REDUNDANT_ARM, E_ADT_RESERVED_TYPE_NAME, E_ADT_TYPE_ARITY_MISMATCH, E_ADT_TYPE_MISMATCH,
    E_ADT_UNBOUND_TYPE_PARAM, E_ADT_UNKNOWN_FIELD, E_ADT_UNKNOWN_TYPE, E_ADT_UNKNOWN_VARIANT,
    E_IMPORT_COLLISION,
};

/// Maximum nested concrete type-application / monomorphization expansion depth (`specs/019` §3.3).
pub const MAX_MONO_DEPTH: usize = 32;
/// Maximum distinct concrete `MonoKey` instantiations materialized per compilation unit (`specs/019` §3.3).
pub const MAX_MONO_INSTANCES: usize = 1024;
/// Maximum `PlainType` AST nodes in a single monomorphized ADT's erased layout (`specs/019` §3.3).
pub const MAX_MONO_LAYOUT_NODES: usize = 4096;

pub(crate) const UNKNOWN_TYPE_BLIND_SPOT: &str =
    "Validates declared and imported nominal `struct`/`enum` type names at Stage 1, not downstream flow linearity (`Stage 2`).";
const RESERVED_TYPE_BLIND_SPOT: &str =
    "Prevents shadowing built-in LPVM/C99 resource type names at Stage 1.";
const EMPTY_ENUM_BLIND_SPOT: &str =
    "Rejects zero-variant uninhabited `enum` definitions at Stage 1 because `λ_F⁰` and ISO C99 codegen require inhabited sum layouts.";
const DUPLICATE_FIELD_BLIND_SPOT: &str =
    "Checks syntactic uniqueness of field names within a `struct`, struct variant, literal, or pattern.";
const DUPLICATE_VARIANT_BLIND_SPOT: &str =
    "Checks syntactic uniqueness of variant names within an `enum` declaration.";
const DUPLICATE_TYPE_PARAM_BLIND_SPOT: &str =
    "Checks syntactic uniqueness of declared type parameters at Stage 1.";
pub(crate) const TYPE_ARITY_MISMATCH_BLIND_SPOT: &str =
    "Validates syntactic type-argument counts at Stage 1, not downstream flow linearity (`Stage 2`).";
pub(crate) const UNBOUND_TYPE_PARAM_BLIND_SPOT: &str =
    "Checks lexical type-parameter scope within a generic `struct`/`enum` declaration at Stage 1.";
const MONO_DEPTH_BLIND_SPOT: &str =
    "Bounds Stage-1 compile-time monomorphization growth statically, not runtime C99 stack frame size on the target ABI.";
const RECURSIVE_TYPE_BLIND_SPOT: &str =
    "Enforces finite acyclic unboxed ADT template graphs (`G_adt`) at Stage 1; recursive procedure termination over `List(A)` is checked separately via `decreases` (`Stage 4`).";
const UNKNOWN_FIELD_BLIND_SPOT: &str =
    "Checks field existence against the declared `struct` schema, not semantic field meaning.";
const UNKNOWN_VARIANT_BLIND_SPOT: &str =
    "Checks variant existence against the declared `enum` schema, not dynamic reachability.";
const FIELD_MISMATCH_BLIND_SPOT: &str =
    "Validates struct/variant payload form and required field completeness at Stage 1.";
const ARITY_MISMATCH_BLIND_SPOT: &str =
    "Validates tuple-variant arity at Stage 1; downstream linear consumption of each bound payload is checked in Stage 2 and Stage 5.";
const NONEXHAUSTIVE_BLIND_SPOT: &str =
    "Verifies syntactic variant coverage of `enum` patterns at Stage 1, not dynamic branch reachability (`Oct_≠`).";
const REDUNDANT_ARM_BLIND_SPOT: &str =
    "Detects syntactic pattern overlap and unreachable arms after `_`, not semantic dead branches guarded by `if` conditions.";
const LINEAR_FIELD_DROP_BLIND_SPOT: &str =
    "Enforces structural linear field preservation at Stage 1; downstream consumption of bound linear fields is verified by `λ_F⁰` (`Stage 2`) and `LPVM_L` (`Stage 5`).";
const LINEAR_SHARED_BLIND_SPOT: &str =
    "Checks static `Unrestricted` modality of ADT definitions; runtime freezing invariants depend on explicit `freeze_buf` contracts.";
const TYPE_MISMATCH_BLIND_SPOT: &str =
    "Checks nominal surface ADT compatibility prior to `Tensor`/`Sum` erasure; flow linearity and `Oct_≠` bounds run in Stages 2–5.";

/// Returns `true` iff `name` is a non-parameterized built-in resource type in `B_res`.
pub(crate) fn is_builtin_base_type(name: &str) -> bool {
    matches!(
        name,
        "Buf" | "Bytes" | "Handle" | "OpenHandle" | "ClosedReceipt"
    )
}

/// Returns `true` iff `name` is a parameterized built-in resource type in `B_res`.
pub(crate) fn is_builtin_param_type(name: &str) -> bool {
    matches!(name, "List" | "Zip" | "ZipNth")
}

/// Returns `true` iff `name` belongs to the reserved built-in type set `B_res` (`specs/015` §3.1).
pub(crate) fn is_reserved_builtin_type(name: &str) -> bool {
    is_builtin_base_type(name) || is_builtin_param_type(name) || name == "Fn"
}

pub(crate) fn make_reserved_type_name_diag(name: &str, decl_kind: &str, span: &Span) -> Diagnostic {
    Diagnostic::new(
        E_ADT_RESERVED_TYPE_NAME,
        span.clone(),
        format!(
            "Cannot declare `{decl_kind} {name}`: `{name}` is a reserved built-in Laminar type name."
        ),
    )
    .with_repair(format!(
        "Rename `{decl_kind} {name}` to a non-reserved identifier (e.g., `My{name}`)"
    ))
    .with_blind_spot(RESERVED_TYPE_BLIND_SPOT)
}

// ============================================================================
// ADT Templates, Canonical Instantiation Keys (`MonoKey`) & Erased Layouts
// ============================================================================

/// Injective canonical key identifying a concrete monomorphized ADT instantiation
/// (`specs/019-generic-adts.md` §4.1).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct MonoKey {
    canon_name: String,
    args: Vec<CanonTypeKey>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CanonParamKey {
    Value(CanonTypeKey),
    Flow(CanonTypeKey, CanonTypeKey),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CanonRetKey {
    Plain(CanonTypeKey),
    Flow(CanonTypeKey, CanonTypeKey),
}

/// Injective canonical structural/nominal type key used inside [`MonoKey`]
/// (`specs/019-generic-adts.md` §4.1).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CanonTypeKey {
    Unit,
    Empty,
    Int,
    Bool,
    BuiltinBase(String),
    BuiltinApp(String, Box<CanonTypeKey>),
    Adt(MonoKey),
    Tensor(Box<CanonTypeKey>, Box<CanonTypeKey>),
    Sum(Box<CanonTypeKey>, Box<CanonTypeKey>),
    Shared(Box<CanonTypeKey>),
    Fn {
        params: Vec<CanonParamKey>,
        ret: Box<CanonRetKey>,
    },
}

#[derive(Clone, Debug)]
enum AdtTemplate {
    Struct(SurfaceStructDecl),
    Enum(SurfaceEnumDecl),
}

impl AdtTemplate {
    fn kind_label(&self) -> &'static str {
        match self {
            Self::Struct(_) => "struct",
            Self::Enum(_) => "enum",
        }
    }

    fn kind_title(&self) -> &'static str {
        match self {
            Self::Struct(_) => "Struct",
            Self::Enum(_) => "Enum",
        }
    }

    fn display_name(&self) -> &str {
        match self {
            Self::Struct(s) => &s.display_name,
            Self::Enum(e) => &e.display_name,
        }
    }

    fn type_params(&self) -> &[(String, Span)] {
        match self {
            Self::Struct(s) => &s.type_params,
            Self::Enum(e) => &e.type_params,
        }
    }

    fn span(&self) -> &Span {
        match self {
            Self::Struct(s) => &s.span,
            Self::Enum(e) => &e.span,
        }
    }

    fn is_struct(&self) -> bool {
        matches!(self, Self::Struct(_))
    }

    fn is_enum(&self) -> bool {
        matches!(self, Self::Enum(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VariantKind {
    Unit,
    Tuple,
    Struct,
}

#[derive(Clone, Debug)]
struct FieldLayout {
    name: String,
    surface_ty: SurfaceType,
    erased_ty: PlainType,
    is_unrestricted: bool,
    live_idx: Option<usize>,
}

#[derive(Clone, Debug)]
struct StructLayout {
    canon_name: String,
    mono_key: MonoKey,
    template_display_name: String,
    display_name: String,
    fields: Vec<FieldLayout>,
    live_fields: Vec<usize>,
    erased_ty: PlainType,
    is_unrestricted: bool,
    linear_witness: Option<String>,
}

#[derive(Clone, Debug)]
struct VariantLayout {
    name: String,
    kind: VariantKind,
    fields: Vec<FieldLayout>,
    live_fields: Vec<usize>,
    payload_erased_ty: PlainType,
    is_unrestricted: bool,
}

#[derive(Clone, Debug)]
struct EnumLayout {
    canon_name: String,
    mono_key: MonoKey,
    template_display_name: String,
    display_name: String,
    variants: Vec<VariantLayout>,
    suffix_tys: Vec<PlainType>,
    erased_ty: PlainType,
    is_unrestricted: bool,
    linear_witness: Option<String>,
}

#[derive(Clone, Debug)]
enum AdtLayout {
    Struct(Rc<StructLayout>),
    Enum(Rc<EnumLayout>),
}

impl AdtLayout {
    fn display_name(&self) -> &str {
        match self {
            Self::Struct(s) => &s.display_name,
            Self::Enum(e) => &e.display_name,
        }
    }

    fn erased_ty(&self) -> &PlainType {
        match self {
            Self::Struct(s) => &s.erased_ty,
            Self::Enum(e) => &e.erased_ty,
        }
    }

    fn is_unrestricted(&self) -> bool {
        match self {
            Self::Struct(s) => s.is_unrestricted,
            Self::Enum(e) => e.is_unrestricted,
        }
    }

    fn linear_witness(&self) -> Option<&str> {
        match self {
            Self::Struct(s) => s.linear_witness.as_deref(),
            Self::Enum(e) => e.linear_witness.as_deref(),
        }
    }
}

#[derive(Default)]
struct AdtRegistry {
    templates: BTreeMap<String, AdtTemplate>,
    display_names: BTreeMap<String, String>,
    layouts: BTreeMap<MonoKey, AdtLayout>,
    failed_monos: BTreeSet<MonoKey>,
}

impl AdtRegistry {
    fn get_struct(&self, key: &MonoKey) -> Option<&Rc<StructLayout>> {
        match self.layouts.get(key) {
            Some(AdtLayout::Struct(s)) => Some(s),
            _ => None,
        }
    }

    fn get_enum(&self, key: &MonoKey) -> Option<&Rc<EnumLayout>> {
        match self.layouts.get(key) {
            Some(AdtLayout::Enum(e)) => Some(e),
            _ => None,
        }
    }

    fn template_display_name<'a>(&'a self, canon_name: &'a str) -> &'a str {
        self.display_names
            .get(canon_name)
            .map(String::as_str)
            .unwrap_or(canon_name)
    }

    fn display_mono_key(&self, key: &MonoKey) -> String {
        let base = self.template_display_name(&key.canon_name);
        if key.args.is_empty() {
            base.to_string()
        } else {
            let args_str = key
                .args
                .iter()
                .map(|a| self.display_canon_key(a))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{base}({args_str})")
        }
    }

    fn display_canon_key(&self, key: &CanonTypeKey) -> String {
        match key {
            CanonTypeKey::Unit => "1".to_string(),
            CanonTypeKey::Empty => "0".to_string(),
            CanonTypeKey::Int => "Int".to_string(),
            CanonTypeKey::Bool => "Bool".to_string(),
            CanonTypeKey::BuiltinBase(name) => name.clone(),
            CanonTypeKey::BuiltinApp(name, arg) => {
                format!("{name}({})", self.display_canon_key(arg))
            }
            CanonTypeKey::Adt(mk) => self.display_mono_key(mk),
            CanonTypeKey::Tensor(l, r) => {
                format!(
                    "{} ⊗ {}",
                    self.display_canon_atom(l),
                    self.display_canon_atom(r)
                )
            }
            CanonTypeKey::Sum(l, r) => {
                format!(
                    "{} ⊕ {}",
                    self.display_canon_atom(l),
                    self.display_canon_atom(r)
                )
            }
            CanonTypeKey::Shared(inner) => format!("!{}", self.display_canon_atom(inner)),
            CanonTypeKey::Fn { params, ret } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|p| match p {
                        CanonParamKey::Value(t) => self.display_canon_key(t),
                        CanonParamKey::Flow(a, b) => format!(
                            "{} / {}",
                            self.display_canon_key(a),
                            self.display_canon_key(b)
                        ),
                    })
                    .collect();
                let p_str = if ps.len() == 1 {
                    ps[0].clone()
                } else {
                    format!("({})", ps.join(", "))
                };
                let r_str = match ret.as_ref() {
                    CanonRetKey::Plain(t) => self.display_canon_key(t),
                    CanonRetKey::Flow(a, b) => format!(
                        "{} / {}",
                        self.display_canon_key(a),
                        self.display_canon_key(b)
                    ),
                };
                format!("Fn({p_str}, {r_str})")
            }
        }
    }

    fn display_canon_atom(&self, key: &CanonTypeKey) -> String {
        let s = self.display_canon_key(key);
        if matches!(key, CanonTypeKey::Tensor(_, _) | CanonTypeKey::Sum(_, _)) {
            format!("({s})")
        } else {
            s
        }
    }

    fn display_type(&self, ty: &SurfaceType) -> String {
        match &ty.kind {
            SurfaceTypeKind::Unit => "1".to_string(),
            SurfaceTypeKind::Empty => "0".to_string(),
            SurfaceTypeKind::Int => "Int".to_string(),
            SurfaceTypeKind::Bool => "Bool".to_string(),
            SurfaceTypeKind::Maybe(inner) => format!("Maybe({})", self.display_type(inner)),
            SurfaceTypeKind::Named(name) => self.template_display_name(name).to_string(),
            SurfaceTypeKind::NamedApp { name, args } => {
                let base = self.template_display_name(name);
                let args_str = args
                    .iter()
                    .map(|a| self.display_type(a))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{base}({args_str})")
            }
            SurfaceTypeKind::Tensor(l, r) => {
                format!("{} ⊗ {}", self.display_atom(l), self.display_atom(r))
            }
            SurfaceTypeKind::Sum(l, r) => {
                format!("{} ⊕ {}", self.display_atom(l), self.display_atom(r))
            }
            SurfaceTypeKind::Shared(inner) => format!("!{}", self.display_atom(inner)),
            SurfaceTypeKind::Fn { params, ret } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|p| match p {
                        SurfaceParamType::Value(t) => self.display_type(t),
                        SurfaceParamType::Flow(ft) => format!(
                            "{} / {}",
                            self.display_type(&ft.before),
                            self.display_type(&ft.after)
                        ),
                    })
                    .collect();
                let p_str = if ps.len() == 1 {
                    ps[0].clone()
                } else {
                    format!("({})", ps.join(", "))
                };
                let r_str = match ret.as_ref() {
                    SurfaceRetType::Plain(t) => self.display_type(t),
                    SurfaceRetType::Flow(ft) => format!(
                        "{} / {}",
                        self.display_type(&ft.before),
                        self.display_type(&ft.after)
                    ),
                };
                format!("Fn({p_str}, {r_str})")
            }
        }
    }

    fn display_atom(&self, ty: &SurfaceType) -> String {
        let s = self.display_type(ty);
        if matches!(
            ty.kind,
            SurfaceTypeKind::Tensor(_, _) | SurfaceTypeKind::Sum(_, _)
        ) {
            format!("({s})")
        } else {
            s
        }
    }

    fn canon_key_of_type(&self, ty: &SurfaceType) -> Option<CanonTypeKey> {
        match &ty.kind {
            SurfaceTypeKind::Unit => Some(CanonTypeKey::Unit),
            SurfaceTypeKind::Empty => Some(CanonTypeKey::Empty),
            SurfaceTypeKind::Int => Some(CanonTypeKey::Int),
            SurfaceTypeKind::Bool => Some(CanonTypeKey::Bool),
            SurfaceTypeKind::Maybe(inner) => Some(CanonTypeKey::Sum(
                Box::new(CanonTypeKey::Unit),
                Box::new(self.canon_key_of_type(inner)?),
            )),
            SurfaceTypeKind::Named(name) => {
                if self.templates.contains_key(name) {
                    Some(CanonTypeKey::Adt(MonoKey {
                        canon_name: name.clone(),
                        args: Vec::new(),
                    }))
                } else if is_builtin_base_type(name) {
                    Some(CanonTypeKey::BuiltinBase(name.clone()))
                } else {
                    None
                }
            }
            SurfaceTypeKind::NamedApp { name, args } => {
                if is_builtin_param_type(name) {
                    let arg0 = args.first()?;
                    Some(CanonTypeKey::BuiltinApp(
                        name.clone(),
                        Box::new(self.canon_key_of_type(arg0)?),
                    ))
                } else if self.templates.contains_key(name) {
                    let mut key_args = Vec::with_capacity(args.len());
                    for a in args {
                        key_args.push(self.canon_key_of_type(a)?);
                    }
                    Some(CanonTypeKey::Adt(MonoKey {
                        canon_name: name.clone(),
                        args: key_args,
                    }))
                } else {
                    None
                }
            }
            SurfaceTypeKind::Tensor(l, r) => Some(CanonTypeKey::Tensor(
                Box::new(self.canon_key_of_type(l)?),
                Box::new(self.canon_key_of_type(r)?),
            )),
            SurfaceTypeKind::Sum(l, r) => Some(CanonTypeKey::Sum(
                Box::new(self.canon_key_of_type(l)?),
                Box::new(self.canon_key_of_type(r)?),
            )),
            SurfaceTypeKind::Shared(inner) => {
                let inner_key = self.canon_key_of_type(inner)?;
                if let CanonTypeKey::Adt(ref mk) = inner_key {
                    if self
                        .layouts
                        .get(mk)
                        .is_some_and(AdtLayout::is_unrestricted)
                    {
                        return Some(inner_key);
                    }
                }
                Some(CanonTypeKey::Shared(Box::new(inner_key)))
            }
            SurfaceTypeKind::Fn { params, ret } => {
                let mut kp = Vec::with_capacity(params.len());
                for p in params {
                    match p {
                        SurfaceParamType::Value(t) => {
                            kp.push(CanonParamKey::Value(self.canon_key_of_type(t)?));
                        }
                        SurfaceParamType::Flow(ft) => {
                            kp.push(CanonParamKey::Flow(
                                self.canon_key_of_type(&ft.before)?,
                                self.canon_key_of_type(&ft.after)?,
                            ));
                        }
                    }
                }
                let kr = match ret.as_ref() {
                    SurfaceRetType::Plain(t) => CanonRetKey::Plain(self.canon_key_of_type(t)?),
                    SurfaceRetType::Flow(ft) => CanonRetKey::Flow(
                        self.canon_key_of_type(&ft.before)?,
                        self.canon_key_of_type(&ft.after)?,
                    ),
                };
                Some(CanonTypeKey::Fn {
                    params: kp,
                    ret: Box::new(kr),
                })
            }
        }
    }

    fn mono_key_of_type(&self, ty: &SurfaceType) -> Option<MonoKey> {
        let base = peel_shared(ty);
        match &base.kind {
            SurfaceTypeKind::Named(name) if self.templates.contains_key(name) => Some(MonoKey {
                canon_name: name.clone(),
                args: Vec::new(),
            }),
            SurfaceTypeKind::NamedApp { name, args } if self.templates.contains_key(name) => {
                let mut key_args = Vec::with_capacity(args.len());
                for a in args {
                    key_args.push(self.canon_key_of_type(a)?);
                }
                Some(MonoKey {
                    canon_name: name.clone(),
                    args: key_args,
                })
            }
            _ => None,
        }
    }

    /// Peels redundant `!` around unrestricted monomorphic and generic ADTs
    /// (`specs/015` §3.3 & §4.1, `specs/019` §4.1–§4.2).
    fn normalize_type(&self, ty: &SurfaceType) -> SurfaceType {
        let sp = ty.span.clone();
        match &ty.kind {
            SurfaceTypeKind::Unit
            | SurfaceTypeKind::Empty
            | SurfaceTypeKind::Int
            | SurfaceTypeKind::Bool
            | SurfaceTypeKind::Named(_) => ty.clone(),
            SurfaceTypeKind::Maybe(inner) => SurfaceType::maybe(self.normalize_type(inner), sp),
            SurfaceTypeKind::NamedApp { name, args } => SurfaceType::named_app(
                name.clone(),
                args.iter().map(|a| self.normalize_type(a)).collect(),
                sp,
            ),
            SurfaceTypeKind::Tensor(l, r) => {
                SurfaceType::tensor(self.normalize_type(l), self.normalize_type(r), sp)
            }
            SurfaceTypeKind::Sum(l, r) => {
                SurfaceType::sum(self.normalize_type(l), self.normalize_type(r), sp)
            }
            SurfaceTypeKind::Shared(inner) => {
                let norm_inner = self.normalize_type(inner);
                if let Some(mk) = self.mono_key_of_type(&norm_inner) {
                    if self
                        .layouts
                        .get(&mk)
                        .is_some_and(AdtLayout::is_unrestricted)
                    {
                        return SurfaceType::new(norm_inner.kind, sp);
                    }
                }
                SurfaceType::shared(norm_inner, sp)
            }
            SurfaceTypeKind::Fn { params, ret } => SurfaceType::func(
                params.iter().map(|p| self.normalize_param_type(p)).collect(),
                self.normalize_ret_type(ret),
                sp,
            ),
        }
    }

    fn normalize_flow_type(&self, ft: &SurfaceFlowType) -> SurfaceFlowType {
        SurfaceFlowType::new(
            self.normalize_type(&ft.before),
            self.normalize_type(&ft.after),
            ft.span.clone(),
        )
    }

    fn normalize_param_type(&self, pty: &SurfaceParamType) -> SurfaceParamType {
        match pty {
            SurfaceParamType::Value(t) => SurfaceParamType::Value(self.normalize_type(t)),
            SurfaceParamType::Flow(ft) => SurfaceParamType::Flow(self.normalize_flow_type(ft)),
        }
    }

    fn normalize_ret_type(&self, rty: &SurfaceRetType) -> SurfaceRetType {
        match rty {
            SurfaceRetType::Plain(t) => SurfaceRetType::Plain(self.normalize_type(t)),
            SurfaceRetType::Flow(ft) => SurfaceRetType::Flow(self.normalize_flow_type(ft)),
        }
    }

    /// Structural erasure `⟦τ⟧ : SurfaceType -> PlainType` (`specs/015` §4.1 & `specs/019` §4.2).
    fn erase_type(&self, ty: &SurfaceType) -> PlainType {
        match &ty.kind {
            SurfaceTypeKind::Unit => PlainType::unit(),
            SurfaceTypeKind::Empty => PlainType::Empty,
            SurfaceTypeKind::Int => PlainType::int(),
            SurfaceTypeKind::Bool => PlainType::bool_ty(),
            SurfaceTypeKind::Maybe(inner) => {
                PlainType::sum(PlainType::unit(), self.erase_type(inner))
            }
            SurfaceTypeKind::Named(name) => {
                if let Some(mk) = self.mono_key_of_type(ty) {
                    self.layouts
                        .get(&mk)
                        .map(|l| l.erased_ty().clone())
                        .unwrap_or_else(PlainType::unit)
                } else {
                    PlainType::resource(name.clone())
                }
            }
            SurfaceTypeKind::NamedApp { name, args } => {
                if is_builtin_param_type(name) {
                    let inner_erased = args
                        .first()
                        .map(|a| self.erase_type(a))
                        .unwrap_or_else(PlainType::unit);
                    PlainType::resource(format!("{name}({inner_erased})"))
                } else if let Some(mk) = self.mono_key_of_type(ty) {
                    self.layouts
                        .get(&mk)
                        .map(|l| l.erased_ty().clone())
                        .unwrap_or_else(PlainType::unit)
                } else {
                    PlainType::unit()
                }
            }
            SurfaceTypeKind::Tensor(l, r) => {
                PlainType::tensor(self.erase_type(l), self.erase_type(r))
            }
            SurfaceTypeKind::Sum(l, r) => PlainType::sum(self.erase_type(l), self.erase_type(r)),
            SurfaceTypeKind::Shared(inner) => {
                let peeled = peel_shared(inner);
                if let Some(mk) = self.mono_key_of_type(peeled) {
                    if let Some(layout) = self.layouts.get(&mk) {
                        if layout.is_unrestricted() {
                            return layout.erased_ty().clone();
                        }
                    }
                }
                PlainType::shared(self.erase_type(inner))
            }
            SurfaceTypeKind::Fn { params, ret } => PlainType::func(
                params.iter().map(|p| self.erase_param_type(p)).collect(),
                self.erase_ret_type(ret),
            ),
        }
    }

    fn erase_flow_type(&self, ft: &SurfaceFlowType) -> FlowType {
        FlowType::new(self.erase_type(&ft.before), self.erase_type(&ft.after))
    }

    fn erase_param_type(&self, pty: &SurfaceParamType) -> ParamType {
        match pty {
            SurfaceParamType::Value(t) => ParamType::Value(self.erase_type(t)),
            SurfaceParamType::Flow(ft) => ParamType::Flow(self.erase_flow_type(ft)),
        }
    }

    fn erase_ret_type(&self, rty: &SurfaceRetType) -> RetType {
        match rty {
            SurfaceRetType::Plain(t) => RetType::Plain(self.erase_type(t)),
            SurfaceRetType::Flow(ft) => RetType::Flow(self.erase_flow_type(ft)),
        }
    }

    fn involves_adt(&self, ty: &SurfaceType) -> bool {
        match &ty.kind {
            SurfaceTypeKind::Unit
            | SurfaceTypeKind::Empty
            | SurfaceTypeKind::Int
            | SurfaceTypeKind::Bool => false,
            SurfaceTypeKind::Named(name) => self.templates.contains_key(name),
            SurfaceTypeKind::NamedApp { name, args } => {
                self.templates.contains_key(name) || args.iter().any(|a| self.involves_adt(a))
            }
            SurfaceTypeKind::Maybe(inner) | SurfaceTypeKind::Shared(inner) => {
                self.involves_adt(inner)
            }
            SurfaceTypeKind::Tensor(l, r) | SurfaceTypeKind::Sum(l, r) => {
                self.involves_adt(l) || self.involves_adt(r)
            }
            SurfaceTypeKind::Fn { params, ret } => {
                params.iter().any(|p| match p {
                    SurfaceParamType::Value(t) => self.involves_adt(t),
                    SurfaceParamType::Flow(ft) => {
                        self.involves_adt(&ft.before) || self.involves_adt(&ft.after)
                    }
                }) || match ret.as_ref() {
                    SurfaceRetType::Plain(t) => self.involves_adt(t),
                    SurfaceRetType::Flow(ft) => {
                        self.involves_adt(&ft.before) || self.involves_adt(&ft.after)
                    }
                }
            }
        }
    }

    /// Finds the first linear ADT contained outside `Fn(...)` within `ty` (for `E-ADT-LINEAR-SHARED`).
    fn find_linear_adt(&self, ty: &SurfaceType) -> Option<AdtLayout> {
        match &ty.kind {
            SurfaceTypeKind::Unit
            | SurfaceTypeKind::Empty
            | SurfaceTypeKind::Int
            | SurfaceTypeKind::Bool
            | SurfaceTypeKind::Fn { .. } => None,
            SurfaceTypeKind::Named(_) => {
                let mk = self.mono_key_of_type(ty)?;
                let layout = self.layouts.get(&mk)?;
                (!layout.is_unrestricted()).then(|| layout.clone())
            }
            SurfaceTypeKind::NamedApp { name, args } => {
                if self.templates.contains_key(name) {
                    let mk = self.mono_key_of_type(ty)?;
                    let layout = self.layouts.get(&mk)?;
                    (!layout.is_unrestricted()).then(|| layout.clone())
                } else {
                    args.iter().find_map(|a| self.find_linear_adt(a))
                }
            }
            SurfaceTypeKind::Maybe(inner) | SurfaceTypeKind::Shared(inner) => {
                self.find_linear_adt(inner)
            }
            SurfaceTypeKind::Tensor(l, r) | SurfaceTypeKind::Sum(l, r) => {
                self.find_linear_adt(l).or_else(|| self.find_linear_adt(r))
            }
        }
    }

    /// Finds the first linear ADT contained outside `Fn(...)` within a canonical key.
    fn find_linear_adt_in_key(&self, key: &CanonTypeKey) -> Option<AdtLayout> {
        match key {
            CanonTypeKey::Unit
            | CanonTypeKey::Empty
            | CanonTypeKey::Int
            | CanonTypeKey::Bool
            | CanonTypeKey::BuiltinBase(_)
            | CanonTypeKey::Fn { .. } => None,
            CanonTypeKey::BuiltinApp(_, inner) | CanonTypeKey::Shared(inner) => {
                self.find_linear_adt_in_key(inner)
            }
            CanonTypeKey::Adt(mk) => {
                let layout = self.layouts.get(mk)?;
                (!layout.is_unrestricted()).then(|| layout.clone())
            }
            CanonTypeKey::Tensor(l, r) | CanonTypeKey::Sum(l, r) => self
                .find_linear_adt_in_key(l)
                .or_else(|| self.find_linear_adt_in_key(r)),
        }
    }

    /// Demand-driven memoized monomorphization and `!`-sharing validation over a concrete
    /// `SurfaceType` (`specs/019-generic-adts.md` §4.2).
    fn monomorphize_type(
        &mut self,
        ty: &SurfaceType,
        depth: usize,
        trigger_span: &Span,
        root_disp: Option<&str>,
        inst_context: Option<&str>,
        diags: &mut Vec<Diagnostic>,
    ) -> Option<CanonTypeKey> {
        match &ty.kind {
            SurfaceTypeKind::Unit => Some(CanonTypeKey::Unit),
            SurfaceTypeKind::Empty => Some(CanonTypeKey::Empty),
            SurfaceTypeKind::Int => Some(CanonTypeKey::Int),
            SurfaceTypeKind::Bool => Some(CanonTypeKey::Bool),
            SurfaceTypeKind::Maybe(inner) => {
                let k = self.monomorphize_type(
                    inner,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                )?;
                Some(CanonTypeKey::Sum(
                    Box::new(CanonTypeKey::Unit),
                    Box::new(k),
                ))
            }
            SurfaceTypeKind::Tensor(l, r) => {
                let lk = self.monomorphize_type(
                    l,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                );
                let rk = self.monomorphize_type(
                    r,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                );
                Some(CanonTypeKey::Tensor(Box::new(lk?), Box::new(rk?)))
            }
            SurfaceTypeKind::Sum(l, r) => {
                let lk = self.monomorphize_type(
                    l,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                );
                let rk = self.monomorphize_type(
                    r,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                );
                Some(CanonTypeKey::Sum(Box::new(lk?), Box::new(rk?)))
            }
            SurfaceTypeKind::Fn { params, ret } => {
                let mut kp = Vec::with_capacity(params.len());
                let mut all_ok = true;
                for p in params {
                    match p {
                        SurfaceParamType::Value(t) => {
                            if let Some(k) = self.monomorphize_type(
                                t,
                                depth,
                                trigger_span,
                                root_disp,
                                inst_context,
                                diags,
                            ) {
                                kp.push(CanonParamKey::Value(k));
                            } else {
                                all_ok = false;
                            }
                        }
                        SurfaceParamType::Flow(ft) => {
                            let bk = self.monomorphize_type(
                                &ft.before,
                                depth,
                                trigger_span,
                                root_disp,
                                inst_context,
                                diags,
                            );
                            let ak = self.monomorphize_type(
                                &ft.after,
                                depth,
                                trigger_span,
                                root_disp,
                                inst_context,
                                diags,
                            );
                            if let (Some(b), Some(a)) = (bk, ak) {
                                kp.push(CanonParamKey::Flow(b, a));
                            } else {
                                all_ok = false;
                            }
                        }
                    }
                }
                let kr = match ret.as_ref() {
                    SurfaceRetType::Plain(t) => self
                        .monomorphize_type(t, depth, trigger_span, root_disp, inst_context, diags)
                        .map(CanonRetKey::Plain),
                    SurfaceRetType::Flow(ft) => {
                        let bk = self.monomorphize_type(
                            &ft.before,
                            depth,
                            trigger_span,
                            root_disp,
                            inst_context,
                            diags,
                        );
                        let ak = self.monomorphize_type(
                            &ft.after,
                            depth,
                            trigger_span,
                            root_disp,
                            inst_context,
                            diags,
                        );
                        match (bk, ak) {
                            (Some(b), Some(a)) => Some(CanonRetKey::Flow(b, a)),
                            _ => None,
                        }
                    }
                };
                if all_ok {
                    Some(CanonTypeKey::Fn {
                        params: kp,
                        ret: Box::new(kr?),
                    })
                } else {
                    None
                }
            }
            SurfaceTypeKind::Shared(inner) => {
                let inner_key = self.monomorphize_type(
                    inner,
                    depth,
                    trigger_span,
                    root_disp,
                    inst_context,
                    diags,
                )?;
                if let Some(lin_adt) = self.find_linear_adt_in_key(&inner_key) {
                    let adt_name = lin_adt.display_name().to_string();
                    let detail = lin_adt
                        .linear_witness()
                        .map(|w| format!(": `{adt_name}` contains {w} (`¬Unrestricted`)"))
                        .unwrap_or_default();
                    let ty_disp = format!("!{}", self.display_canon_atom(&inner_key));
                    let err_span = if inst_context.is_some() {
                        trigger_span.clone()
                    } else {
                        ty.span.clone()
                    };
                    let violation = if let Some(ctx) = inst_context {
                        format!(
                            "Cannot apply `!` sharing modality to linear ADT `{adt_name}` (`{ty_disp}`) while instantiating `{ctx}`{detail}, and Laminar forbids reference-counted sharing of linear capabilities."
                        )
                    } else {
                        format!(
                            "Cannot apply `!` sharing modality to linear ADT `{adt_name}` (`{ty_disp}`){detail}, and Laminar forbids reference-counted sharing of linear capabilities."
                        )
                    };
                    let repairs = if inst_context.is_some() {
                        vec![
                            "Instantiate the generic ADT with an `Unrestricted` type argument (e.g., freezing linear fields via `freeze_buf`)".to_string(),
                            "remove `!` from the generic field and borrow via a flow lens `x: T / T`".to_string(),
                        ]
                    } else {
                        vec![
                            format!("Borrow `{adt_name}` linearly via a flow lens `x: {adt_name} / {adt_name}`"),
                            "freeze linear fields (e.g., via `freeze_buf`) into an unrestricted `struct` before sharing".to_string(),
                        ]
                    };
                    diags.push(
                        Diagnostic::new(E_ADT_LINEAR_SHARED, err_span, violation)
                            .with_repairs(repairs)
                            .with_blind_spot(LINEAR_SHARED_BLIND_SPOT),
                    );
                    return Some(CanonTypeKey::Shared(Box::new(inner_key)));
                }
                if let CanonTypeKey::Adt(ref mk) = inner_key {
                    if self
                        .layouts
                        .get(mk)
                        .is_some_and(AdtLayout::is_unrestricted)
                    {
                        return Some(inner_key);
                    }
                }
                Some(CanonTypeKey::Shared(Box::new(inner_key)))
            }
            SurfaceTypeKind::Named(name) => {
                if is_builtin_base_type(name) {
                    return Some(CanonTypeKey::BuiltinBase(name.clone()));
                }
                let expected_k = self.templates.get(name)?.type_params().len();
                if expected_k != 0 {
                    return None;
                }
                let next_root = root_disp
                    .map(str::to_string)
                    .unwrap_or_else(|| self.display_type(ty));
                let span_use = if root_disp.is_some() {
                    trigger_span
                } else {
                    &ty.span
                };
                let mk =
                    self.ensure_mono(name, &[], depth, span_use, Some(&next_root), diags)?;
                Some(CanonTypeKey::Adt(mk))
            }
            SurfaceTypeKind::NamedApp { name, args } => {
                if is_builtin_param_type(name) {
                    if args.len() != 1 {
                        return None;
                    }
                    let ak = self.monomorphize_type(
                        &args[0],
                        depth,
                        trigger_span,
                        root_disp,
                        inst_context,
                        diags,
                    )?;
                    return Some(CanonTypeKey::BuiltinApp(name.clone(), Box::new(ak)));
                }
                let expected_k = self.templates.get(name)?.type_params().len();
                if args.len() != expected_k {
                    return None;
                }
                let next_root = root_disp
                    .map(str::to_string)
                    .unwrap_or_else(|| self.display_type(ty));
                let span_use = if root_disp.is_some() {
                    trigger_span
                } else {
                    &ty.span
                };
                let mut arg_pairs = Vec::with_capacity(args.len());
                for a in args {
                    let ak = self.monomorphize_type(
                        a,
                        depth + 1,
                        span_use,
                        Some(&next_root),
                        inst_context,
                        diags,
                    )?;
                    arg_pairs.push((a.clone(), ak));
                }
                let mk =
                    self.ensure_mono(name, &arg_pairs, depth, span_use, Some(&next_root), diags)?;
                Some(CanonTypeKey::Adt(mk))
            }
        }
    }

    fn monomorphize_param_type(&mut self, pty: &SurfaceParamType, diags: &mut Vec<Diagnostic>) {
        match pty {
            SurfaceParamType::Value(t) => {
                let _ = self.monomorphize_type(t, 0, &t.span, None, None, diags);
            }
            SurfaceParamType::Flow(ft) => {
                let _ = self.monomorphize_type(&ft.before, 0, &ft.before.span, None, None, diags);
                let _ = self.monomorphize_type(&ft.after, 0, &ft.after.span, None, None, diags);
            }
        }
    }

    fn monomorphize_ret_type(&mut self, rty: &SurfaceRetType, diags: &mut Vec<Diagnostic>) {
        match rty {
            SurfaceRetType::Plain(t) => {
                let _ = self.monomorphize_type(t, 0, &t.span, None, None, diags);
            }
            SurfaceRetType::Flow(ft) => {
                let _ = self.monomorphize_type(&ft.before, 0, &ft.before.span, None, None, diags);
                let _ = self.monomorphize_type(&ft.after, 0, &ft.after.span, None, None, diags);
            }
        }
    }

    fn ensure_mono_for_site(
        &mut self,
        canon_name: &str,
        type_args: &[SurfaceType],
        site_span: &Span,
        diags: &mut Vec<Diagnostic>,
    ) -> Option<MonoKey> {
        let site_ty = make_adt_surface_type(
            canon_name.to_string(),
            type_args.to_vec(),
            site_span.clone(),
        );
        let root_disp = self.display_type(&site_ty);
        let mut arg_pairs = Vec::with_capacity(type_args.len());
        for a in type_args {
            let ak = self.monomorphize_type(a, 1, site_span, Some(&root_disp), None, diags)?;
            arg_pairs.push((a.clone(), ak));
        }
        self.ensure_mono(canon_name, &arg_pairs, 0, site_span, Some(&root_disp), diags)
    }

    fn ensure_mono(
        &mut self,
        canon_name: &str,
        arg_pairs: &[(SurfaceType, CanonTypeKey)],
        depth: usize,
        trigger_span: &Span,
        root_disp: Option<&str>,
        diags: &mut Vec<Diagnostic>,
    ) -> Option<MonoKey> {
        let key = MonoKey {
            canon_name: canon_name.to_string(),
            args: arg_pairs.iter().map(|(_, k)| k.clone()).collect(),
        };

        if depth > MAX_MONO_DEPTH {
            if self.failed_monos.insert(key.clone()) {
                let disp = root_disp
                    .map(str::to_string)
                    .unwrap_or_else(|| self.display_mono_key(&key));
                diags.push(make_mono_depth_diag(
                    trigger_span,
                    &disp,
                    &format!("MAX_MONO_DEPTH = {MAX_MONO_DEPTH}"),
                ));
            }
            return None;
        }

        if self.layouts.contains_key(&key) {
            return Some(key);
        }
        if self.failed_monos.contains(&key) {
            return None;
        }

        if self.layouts.len() >= MAX_MONO_INSTANCES {
            self.failed_monos.insert(key.clone());
            let disp = root_disp
                .map(str::to_string)
                .unwrap_or_else(|| self.display_mono_key(&key));
            diags.push(make_mono_depth_diag(
                trigger_span,
                &disp,
                &format!("MAX_MONO_INSTANCES = {MAX_MONO_INSTANCES}"),
            ));
            return None;
        }

        let tmpl = self.templates.get(canon_name)?.clone();
        let inst_display = self.display_mono_key(&key);
        let template_display_name = tmpl.display_name().to_string();
        let inst_context_opt = if key.args.is_empty() {
            None
        } else {
            Some(inst_display.as_str())
        };
        let report_root = root_disp
            .map(str::to_string)
            .unwrap_or_else(|| inst_display.clone());

        let mut subst: BTreeMap<String, SurfaceType> = BTreeMap::new();
        for ((p_name, _), (arg_ty, _)) in tmpl.type_params().iter().zip(arg_pairs.iter()) {
            subst.insert(p_name.clone(), self.normalize_type(arg_ty));
        }

        match tmpl {
            AdtTemplate::Struct(s) => {
                let mut fields = Vec::with_capacity(s.fields.len());
                let mut live_fields = Vec::new();
                let mut live_tys = Vec::new();
                let mut linear_witness = None;
                let mut running_nodes: usize = 0;

                for f in &s.fields {
                    let sub_ty = if subst.is_empty() {
                        f.ty.clone()
                    } else {
                        substitute_type(&f.ty, &subst, trigger_span)
                    };
                    if self
                        .monomorphize_type(
                            &sub_ty,
                            depth + 1,
                            trigger_span,
                            Some(&report_root),
                            inst_context_opt,
                            diags,
                        )
                        .is_none()
                    {
                        self.failed_monos.insert(key);
                        return None;
                    }
                    let norm_ty = self.normalize_type(&sub_ty);
                    let erased_ty = self.erase_type(&norm_ty);
                    let is_unr = erased_ty.is_unrestricted();
                    if !is_unr && linear_witness.is_none() {
                        linear_witness = Some(format!(
                            "linear field `{}: {}`",
                            f.name,
                            self.display_type(&norm_ty)
                        ));
                    }
                    let live_idx = if erased_ty.is_unit_erased() {
                        None
                    } else {
                        let f_nodes = plain_type_node_count(&erased_ty);
                        running_nodes = running_nodes
                            .saturating_add(f_nodes)
                            .saturating_add(usize::from(!live_tys.is_empty()));
                        if running_nodes > MAX_MONO_LAYOUT_NODES {
                            self.failed_monos.insert(key);
                            diags.push(make_mono_depth_diag(
                                trigger_span,
                                &report_root,
                                &format!("MAX_MONO_LAYOUT_NODES = {MAX_MONO_LAYOUT_NODES}"),
                            ));
                            return None;
                        }
                        let idx = live_fields.len();
                        live_fields.push(fields.len());
                        live_tys.push(erased_ty.clone());
                        Some(idx)
                    };
                    fields.push(FieldLayout {
                        name: f.name.clone(),
                        surface_ty: norm_ty,
                        erased_ty,
                        is_unrestricted: is_unr,
                        live_idx,
                    });
                }

                let erased_ty = pack_fields_ty(&live_tys);
                if plain_type_node_count(&erased_ty) > MAX_MONO_LAYOUT_NODES {
                    self.failed_monos.insert(key);
                    diags.push(make_mono_depth_diag(
                        trigger_span,
                        &report_root,
                        &format!("MAX_MONO_LAYOUT_NODES = {MAX_MONO_LAYOUT_NODES}"),
                    ));
                    return None;
                }
                let is_unrestricted = erased_ty.is_unrestricted();
                let layout = StructLayout {
                    canon_name: s.name,
                    mono_key: key.clone(),
                    template_display_name,
                    display_name: inst_display,
                    fields,
                    live_fields,
                    erased_ty,
                    is_unrestricted,
                    linear_witness,
                };
                self.layouts
                    .insert(key.clone(), AdtLayout::Struct(Rc::new(layout)));
                Some(key)
            }
            AdtTemplate::Enum(e) => {
                let mut variants = Vec::with_capacity(e.variants.len());
                let mut linear_witness = None;
                let mut total_sum_nodes: usize = 0;

                for v in &e.variants {
                    let (kind, raw_fields): (VariantKind, Vec<(String, SurfaceType)>) =
                        match &v.payload {
                            SurfaceVariantPayload::Unit => (VariantKind::Unit, Vec::new()),
                            SurfaceVariantPayload::Tuple(tys) => (
                                VariantKind::Tuple,
                                tys.iter()
                                    .enumerate()
                                    .map(|(i, t)| (i.to_string(), t.clone()))
                                    .collect(),
                            ),
                            SurfaceVariantPayload::Struct(fs) => (
                                VariantKind::Struct,
                                fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
                            ),
                        };

                    let mut fields = Vec::with_capacity(raw_fields.len());
                    let mut live_fields = Vec::new();
                    let mut live_tys = Vec::new();
                    let mut v_lin_witness = None;
                    let mut payload_nodes: usize = 0;

                    for (fname, fty) in raw_fields {
                        let sub_ty = if subst.is_empty() {
                            fty
                        } else {
                            substitute_type(&fty, &subst, trigger_span)
                        };
                        if self
                            .monomorphize_type(
                                &sub_ty,
                                depth + 1,
                                trigger_span,
                                Some(&report_root),
                                inst_context_opt,
                                diags,
                            )
                            .is_none()
                        {
                            self.failed_monos.insert(key);
                            return None;
                        }
                        let norm_ty = self.normalize_type(&sub_ty);
                        let erased_ty = self.erase_type(&norm_ty);
                        let is_unr = erased_ty.is_unrestricted();
                        if !is_unr && v_lin_witness.is_none() {
                            v_lin_witness = Some(match kind {
                                VariantKind::Struct => format!(
                                    "linear field `{}: {}` in variant `{}::{}`",
                                    fname,
                                    self.display_type(&norm_ty),
                                    inst_display,
                                    v.name
                                ),
                                _ => format!(
                                    "linear payload `{}` in variant `{}::{}`",
                                    self.display_type(&norm_ty),
                                    inst_display,
                                    v.name
                                ),
                            });
                        }
                        let live_idx = if erased_ty.is_unit_erased() {
                            None
                        } else {
                            let f_nodes = plain_type_node_count(&erased_ty);
                            payload_nodes = payload_nodes
                                .saturating_add(f_nodes)
                                .saturating_add(usize::from(!live_tys.is_empty()));
                            if payload_nodes > MAX_MONO_LAYOUT_NODES {
                                self.failed_monos.insert(key);
                                diags.push(make_mono_depth_diag(
                                    trigger_span,
                                    &report_root,
                                    &format!("MAX_MONO_LAYOUT_NODES = {MAX_MONO_LAYOUT_NODES}"),
                                ));
                                return None;
                            }
                            let idx = live_fields.len();
                            live_fields.push(fields.len());
                            live_tys.push(erased_ty.clone());
                            Some(idx)
                        };
                        fields.push(FieldLayout {
                            name: fname,
                            surface_ty: norm_ty,
                            erased_ty,
                            is_unrestricted: is_unr,
                            live_idx,
                        });
                    }

                    let payload_erased_ty = pack_fields_ty(&live_tys);
                    let v_nodes = plain_type_node_count(&payload_erased_ty);
                    total_sum_nodes = total_sum_nodes
                        .saturating_add(v_nodes)
                        .saturating_add(usize::from(!variants.is_empty()));
                    if total_sum_nodes > MAX_MONO_LAYOUT_NODES {
                        self.failed_monos.insert(key);
                        diags.push(make_mono_depth_diag(
                            trigger_span,
                            &report_root,
                            &format!("MAX_MONO_LAYOUT_NODES = {MAX_MONO_LAYOUT_NODES}"),
                        ));
                        return None;
                    }
                    let is_unrestricted = payload_erased_ty.is_unrestricted();
                    if !is_unrestricted && linear_witness.is_none() {
                        linear_witness = v_lin_witness;
                    }
                    variants.push(VariantLayout {
                        name: v.name.clone(),
                        kind,
                        fields,
                        live_fields,
                        payload_erased_ty,
                        is_unrestricted,
                    });
                }

                let n = variants.len();
                let mut suffix_tys = vec![PlainType::unit(); n];
                if n > 0 {
                    suffix_tys[n - 1] = variants[n - 1].payload_erased_ty.clone();
                    for i in (0..n - 1).rev() {
                        suffix_tys[i] = PlainType::sum(
                            variants[i].payload_erased_ty.clone(),
                            suffix_tys[i + 1].clone(),
                        );
                    }
                }

                let erased_ty = suffix_tys.first().cloned().unwrap_or_else(PlainType::unit);
                if plain_type_node_count(&erased_ty) > MAX_MONO_LAYOUT_NODES {
                    self.failed_monos.insert(key);
                    diags.push(make_mono_depth_diag(
                        trigger_span,
                        &report_root,
                        &format!("MAX_MONO_LAYOUT_NODES = {MAX_MONO_LAYOUT_NODES}"),
                    ));
                    return None;
                }
                let is_unrestricted = erased_ty.is_unrestricted();
                let layout = EnumLayout {
                    canon_name: e.name,
                    mono_key: key.clone(),
                    template_display_name,
                    display_name: inst_display,
                    variants,
                    suffix_tys,
                    erased_ty,
                    is_unrestricted,
                    linear_witness,
                };
                self.layouts
                    .insert(key.clone(), AdtLayout::Enum(Rc::new(layout)));
                Some(key)
            }
        }
    }
}

fn make_adt_surface_type(
    canon_name: String,
    arg_tys: Vec<SurfaceType>,
    span: Span,
) -> SurfaceType {
    if arg_tys.is_empty() {
        SurfaceType::named(canon_name, span)
    } else {
        SurfaceType::named_app(canon_name, arg_tys, span)
    }
}

fn make_mono_depth_diag(span: &Span, disp: &str, cap_detail: &str) -> Diagnostic {
    Diagnostic::new(
        E_ADT_MONO_DEPTH,
        span.clone(),
        format!(
            "Monomorphization of `{disp}` exceeded static Stage-1 expansion cap (`{cap_detail}`; caps: depth <= {MAX_MONO_DEPTH}, instances <= {MAX_MONO_INSTANCES}, layout nodes <= {MAX_MONO_LAYOUT_NODES})."
        ),
    )
    .with_repairs([
        format!("Reduce generic type nesting depth or fan-out in `{disp}`"),
        "store repeated elements in `List(T)` / `Buf` instead of unboxed exponentially nested structs".to_string(),
    ])
    .with_blind_spot(MONO_DEPTH_BLIND_SPOT)
}

fn plain_type_node_count(ty: &PlainType) -> usize {
    match ty {
        PlainType::Scalar(_) | PlainType::Empty | PlainType::Resource(_) => 1,
        PlainType::Tensor(l, r) | PlainType::Sum(l, r) => {
            1usize
                .saturating_add(plain_type_node_count(l))
                .saturating_add(plain_type_node_count(r))
        }
        PlainType::Shared(inner) => 1usize.saturating_add(plain_type_node_count(inner)),
        PlainType::Fn { params, ret } => {
            let p_cnt: usize = params.iter().fold(0usize, |acc, p| match p {
                ParamType::Value(t) => acc.saturating_add(plain_type_node_count(t)),
                ParamType::Flow(ft) => acc
                    .saturating_add(1)
                    .saturating_add(plain_type_node_count(&ft.before))
                    .saturating_add(plain_type_node_count(&ft.after)),
            });
            let r_cnt = match ret.as_ref() {
                RetType::Plain(t) => plain_type_node_count(t),
                RetType::Flow(ft) => 1usize
                    .saturating_add(plain_type_node_count(&ft.before))
                    .saturating_add(plain_type_node_count(&ft.after)),
            };
            1usize.saturating_add(p_cnt).saturating_add(r_cnt)
        }
    }
}

fn substitute_type(
    ty: &SurfaceType,
    subst: &BTreeMap<String, SurfaceType>,
    inst_span: &Span,
) -> SurfaceType {
    match &ty.kind {
        SurfaceTypeKind::Unit => SurfaceType::unit(inst_span.clone()),
        SurfaceTypeKind::Empty => SurfaceType::empty(inst_span.clone()),
        SurfaceTypeKind::Int => SurfaceType::int(inst_span.clone()),
        SurfaceTypeKind::Bool => SurfaceType::bool_ty(inst_span.clone()),
        SurfaceTypeKind::Maybe(inner) => {
            SurfaceType::maybe(substitute_type(inner, subst, inst_span), inst_span.clone())
        }
        SurfaceTypeKind::Named(name) => {
            if let Some(rep) = subst.get(name) {
                SurfaceType::new(rep.kind.clone(), inst_span.clone())
            } else {
                SurfaceType::named(name.clone(), inst_span.clone())
            }
        }
        SurfaceTypeKind::NamedApp { name, args } => SurfaceType::named_app(
            name.clone(),
            args.iter()
                .map(|a| substitute_type(a, subst, inst_span))
                .collect(),
            inst_span.clone(),
        ),
        SurfaceTypeKind::Tensor(l, r) => SurfaceType::tensor(
            substitute_type(l, subst, inst_span),
            substitute_type(r, subst, inst_span),
            inst_span.clone(),
        ),
        SurfaceTypeKind::Sum(l, r) => SurfaceType::sum(
            substitute_type(l, subst, inst_span),
            substitute_type(r, subst, inst_span),
            inst_span.clone(),
        ),
        SurfaceTypeKind::Shared(inner) => {
            SurfaceType::shared(substitute_type(inner, subst, inst_span), inst_span.clone())
        }
        SurfaceTypeKind::Fn { params, ret } => {
            let sp_params = params
                .iter()
                .map(|p| match p {
                    SurfaceParamType::Value(t) => {
                        SurfaceParamType::Value(substitute_type(t, subst, inst_span))
                    }
                    SurfaceParamType::Flow(ft) => SurfaceParamType::Flow(SurfaceFlowType::new(
                        substitute_type(&ft.before, subst, inst_span),
                        substitute_type(&ft.after, subst, inst_span),
                        inst_span.clone(),
                    )),
                })
                .collect();
            let sp_ret = match ret.as_ref() {
                SurfaceRetType::Plain(t) => {
                    SurfaceRetType::Plain(substitute_type(t, subst, inst_span))
                }
                SurfaceRetType::Flow(ft) => SurfaceRetType::Flow(SurfaceFlowType::new(
                    substitute_type(&ft.before, subst, inst_span),
                    substitute_type(&ft.after, subst, inst_span),
                    inst_span.clone(),
                )),
            };
            SurfaceType::func(sp_params, sp_ret, inst_span.clone())
        }
    }
}

fn peel_shared(mut ty: &SurfaceType) -> &SurfaceType {
    while let SurfaceTypeKind::Shared(inner) = &ty.kind {
        ty = inner;
    }
    ty
}

/// Unit-safe right-associated `Tensor` packing (`specs/015` §4.1).
fn pack_fields_ty(live_tys: &[PlainType]) -> PlainType {
    match live_tys {
        [] => PlainType::unit(),
        [only] => only.clone(),
        many => {
            let mut it = many.iter().rev();
            let mut acc = it.next().expect("non-empty").clone();
            for t in it {
                acc = PlainType::tensor(t.clone(), acc);
            }
            acc
        }
    }
}

// ============================================================================
// Entry Point: `elaborate_adts`
// ============================================================================

/// Runs Stage-1c validation and structural erasure of all `struct` and `enum`
/// declarations onto unboxed `PlainType::Tensor` / `PlainType::Sum` and
/// `laminar_flow::Expr` / `LensExpr` (`specs/015-surface-adts.md`).
pub(crate) fn elaborate_adts(
    surface: SurfaceProgram,
    already_resolved: bool,
) -> Result<LoweredSurfaceProgram, Vec<Diagnostic>> {
    let mut def_diags = Vec::new();

    // 1. Single-file top-level collision & reserved-name validation:
    let mut non_adt_top: BTreeMap<String, TopDeclKind> = BTreeMap::new();
    if !already_resolved {
        let mut seen_top: BTreeMap<String, (TopDeclKind, Span)> = BTreeMap::new();
        for td in &surface.top_decls {
            if let Some((prev_kind, prev_span)) = seen_top.get(&td.name) {
                let involves_adt = matches!(prev_kind, TopDeclKind::Struct | TopDeclKind::Enum)
                    || matches!(td.kind, TopDeclKind::Struct | TopDeclKind::Enum);
                let prev_is_reactor = *prev_kind == TopDeclKind::Reactor;
                let new_is_reactor = td.kind == TopDeclKind::Reactor;
                if involves_adt || prev_is_reactor != new_is_reactor {
                    def_diags.push(
                        Diagnostic::new(
                            E_IMPORT_COLLISION,
                            td.name_span.clone(),
                            format!(
                                "Local declaration `{}` collides with top-level `{}` declared earlier at `{}`.",
                                td.name, td.name, prev_span
                            ),
                        )
                        .with_repair(format!(
                            "Rename one of the `{}` declarations so top-level names are unique",
                            td.name
                        )),
                    );
                }
            } else {
                seen_top.insert(td.name.clone(), (td.kind, td.name_span.clone()));
                if !matches!(td.kind, TopDeclKind::Struct | TopDeclKind::Enum) {
                    non_adt_top.insert(td.name.clone(), td.kind);
                }
            }
        }

        for s in &surface.structs {
            if is_reserved_builtin_type(&s.display_name) {
                def_diags.push(make_reserved_type_name_diag(
                    &s.display_name,
                    "struct",
                    &s.name_span,
                ));
            }
        }
        for e in &surface.enums {
            if is_reserved_builtin_type(&e.display_name) {
                def_diags.push(make_reserved_type_name_diag(
                    &e.display_name,
                    "enum",
                    &e.name_span,
                ));
            }
        }
    }

    // 2. Phase A: Validate type parameters, duplicate fields/variants & empty-enum checks
    //    on ALL templates (used or unused):
    let mut templates: BTreeMap<String, AdtTemplate> = BTreeMap::new();
    let mut decl_order: Vec<String> = Vec::new();
    let mut display_names: BTreeMap<String, String> = BTreeMap::new();

    // Preserve interleaved source order across structs & enums via (file, start_line, start_col):
    let mut ordered_entries: Vec<((String, u32, u32), String)> = Vec::new();
    for s in &surface.structs {
        check_type_params_decl("struct", &s.display_name, &s.type_params, &mut def_diags);
        check_duplicate_field_decls(&s.display_name, &s.fields, &mut def_diags);
        if !is_reserved_builtin_type(&s.display_name) && !templates.contains_key(&s.name) {
            templates.insert(s.name.clone(), AdtTemplate::Struct(s.clone()));
            display_names.insert(s.name.clone(), s.display_name.clone());
            ordered_entries.push((
                (
                    s.span.file.clone(),
                    s.span.start_line,
                    s.span.start_col,
                ),
                s.name.clone(),
            ));
        }
    }
    for e in &surface.enums {
        check_type_params_decl("enum", &e.display_name, &e.type_params, &mut def_diags);
        if e.variants.is_empty() {
            def_diags.push(
                Diagnostic::new(
                    E_ADT_EMPTY_ENUM,
                    e.span.clone(),
                    format!(
                        "Enum `{}` declares 0 variants; uninhabited empty enums are not supported in `λ_F⁰` / C99.",
                        e.display_name
                    ),
                )
                .with_repair(format!(
                    "Add at least one variant to `enum {}` (e.g., `enum {} {{ Unit }}`)",
                    e.display_name, e.display_name
                ))
                .with_blind_spot(EMPTY_ENUM_BLIND_SPOT),
            );
        }
        let mut seen_variants: BTreeMap<&str, Span> = BTreeMap::new();
        for v in &e.variants {
            if let Some(first_sp) = seen_variants.get(v.name.as_str()) {
                def_diags.push(
                    Diagnostic::new(
                        E_ADT_DUPLICATE_VARIANT,
                        v.name_span.clone(),
                        format!(
                            "Duplicate variant `{}` in enum `{}` (first declared at `{first_sp}`).",
                            v.name, e.display_name
                        ),
                    )
                    .with_repair(format!(
                        "Remove or rename the duplicate variant `{}` in `enum {}`",
                        v.name, e.display_name
                    ))
                    .with_blind_spot(DUPLICATE_VARIANT_BLIND_SPOT),
                );
            } else {
                seen_variants.insert(v.name.as_str(), v.name_span.clone());
            }
            if let SurfaceVariantPayload::Struct(fields) = &v.payload {
                let owner = format!("{}::{}", e.display_name, v.name);
                check_duplicate_field_decls(&owner, fields, &mut def_diags);
            }
        }
        if !is_reserved_builtin_type(&e.display_name) && !templates.contains_key(&e.name) {
            templates.insert(e.name.clone(), AdtTemplate::Enum(e.clone()));
            display_names.insert(e.name.clone(), e.display_name.clone());
            ordered_entries.push((
                (
                    e.span.file.clone(),
                    e.span.start_line,
                    e.span.start_col,
                ),
                e.name.clone(),
            ));
        }
    }
    ordered_entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (_, canon) in &ordered_entries {
        decl_order.push(canon.clone());
    }

    // 3. Validate types, unbound type params & type-argument arities inside ALL ADT templates
    //    (both single-file and multi-file; template errors belong to Phase A `def_diags`):
    for s in &surface.structs {
        let active_tp: BTreeSet<String> = s.type_params.iter().map(|(n, _)| n.clone()).collect();
        let unique_tp = unique_ordered_type_params(&s.type_params);
        let owner = (!unique_tp.is_empty()).then_some(("struct", s.display_name.as_str(), unique_tp.as_slice()));
        let vctx = TypeValidateCtx {
            templates: &templates,
            non_adt_top: &non_adt_top,
            active_type_params: &active_tp,
            owner_ctx: owner,
            already_resolved,
        };
        for f in &s.fields {
            let _ = validate_type_decl_and_arity(&f.ty, &vctx, &mut def_diags);
        }
    }
    for e in &surface.enums {
        let active_tp: BTreeSet<String> = e.type_params.iter().map(|(n, _)| n.clone()).collect();
        let unique_tp = unique_ordered_type_params(&e.type_params);
        let owner = (!unique_tp.is_empty()).then_some(("enum", e.display_name.as_str(), unique_tp.as_slice()));
        let vctx = TypeValidateCtx {
            templates: &templates,
            non_adt_top: &non_adt_top,
            active_type_params: &active_tp,
            owner_ctx: owner,
            already_resolved,
        };
        for v in &e.variants {
            match &v.payload {
                SurfaceVariantPayload::Unit => {}
                SurfaceVariantPayload::Tuple(tys) => {
                    for t in tys {
                        let _ = validate_type_decl_and_arity(t, &vctx, &mut def_diags);
                    }
                }
                SurfaceVariantPayload::Struct(fields) => {
                    for f in fields {
                        let _ = validate_type_decl_and_arity(&f.ty, &vctx, &mut def_diags);
                    }
                }
            }
        }
    }

    // 4. Build template graph `G_adt` and run deterministic 3-color DFS for `E-ADT-RECURSIVE-TYPE`
    //    (rejecting direct, mutual, container, and polymorphic recursion):
    let mut adj: BTreeMap<String, Vec<(String, Span)>> = BTreeMap::new();
    for canon in &decl_order {
        let mut refs = Vec::new();
        match &templates[canon] {
            AdtTemplate::Struct(s) => {
                let active_tp: BTreeSet<String> =
                    s.type_params.iter().map(|(n, _)| n.clone()).collect();
                for f in &s.fields {
                    collect_adt_refs(&f.ty, &active_tp, &templates, &mut refs);
                }
            }
            AdtTemplate::Enum(e) => {
                let active_tp: BTreeSet<String> =
                    e.type_params.iter().map(|(n, _)| n.clone()).collect();
                for v in &e.variants {
                    match &v.payload {
                        SurfaceVariantPayload::Unit => {}
                        SurfaceVariantPayload::Tuple(tys) => {
                            for t in tys {
                                collect_adt_refs(t, &active_tp, &templates, &mut refs);
                            }
                        }
                        SurfaceVariantPayload::Struct(fields) => {
                            for f in fields {
                                collect_adt_refs(&f.ty, &active_tp, &templates, &mut refs);
                            }
                        }
                    }
                }
            }
        }
        adj.insert(canon.clone(), refs);
    }

    let mut color: BTreeMap<String, u8> = BTreeMap::new(); // 0=White, 1=Gray, 2=Black
    let mut dfs_stack: Vec<String> = Vec::new();
    let mut topo_adts: Vec<String> = Vec::new();

    for canon in &decl_order {
        if color.get(canon).copied().unwrap_or(0) == 0 {
            dfs_adt_cycles(
                canon,
                &adj,
                &display_names,
                &mut color,
                &mut dfs_stack,
                &mut topo_adts,
                &mut def_diags,
            );
        }
    }

    if !def_diags.is_empty() {
        sort_diagnostics(&mut def_diags);
        return Err(def_diags);
    }

    // 5. Phase B: Initialize `AdtRegistry`, materialize all monomorphic ADTs eagerly in
    //    topological order (preserving Horizon-6 unused-struct `!`-check behavior), and
    //    validate & demand-monomorphize all signature types across externs, procs, and reactors:
    let mut registry = AdtRegistry {
        templates,
        display_names,
        layouts: BTreeMap::new(),
        failed_monos: BTreeSet::new(),
    };
    let mut diags = Vec::new();

    for canon in &topo_adts {
        if let Some(tmpl) = registry.templates.get(canon) {
            if tmpl.type_params().is_empty() {
                let sp = tmpl.span().clone();
                let _ = registry.ensure_mono(canon, &[], 0, &sp, None, &mut diags);
            }
        }
    }

    // Validate arity/unknown types and demand-monomorphize all extern, proc, and reactor signatures:
    let empty_tp = BTreeSet::new();
    for ext in &surface.externs {
        for p in &ext.params {
            let vctx = TypeValidateCtx {
                templates: &registry.templates,
                non_adt_top: &non_adt_top,
                active_type_params: &empty_tp,
                owner_ctx: None,
                already_resolved,
            };
            if validate_param_type_decl_and_arity(&p.ty, &vctx, &mut diags) {
                registry.monomorphize_param_type(&p.ty, &mut diags);
            }
        }
        let vctx = TypeValidateCtx {
            templates: &registry.templates,
            non_adt_top: &non_adt_top,
            active_type_params: &empty_tp,
            owner_ctx: None,
            already_resolved,
        };
        if validate_ret_type_decl_and_arity(&ext.ret, &vctx, &mut diags) {
            registry.monomorphize_ret_type(&ext.ret, &mut diags);
        }
    }
    for proc_decl in &surface.procs {
        for p in &proc_decl.params {
            let vctx = TypeValidateCtx {
                templates: &registry.templates,
                non_adt_top: &non_adt_top,
                active_type_params: &empty_tp,
                owner_ctx: None,
                already_resolved,
            };
            if validate_param_type_decl_and_arity(&p.ty, &vctx, &mut diags) {
                registry.monomorphize_param_type(&p.ty, &mut diags);
            }
        }
        let vctx = TypeValidateCtx {
            templates: &registry.templates,
            non_adt_top: &non_adt_top,
            active_type_params: &empty_tp,
            owner_ctx: None,
            already_resolved,
        };
        if validate_ret_type_decl_and_arity(&proc_decl.ret, &vctx, &mut diags) {
            registry.monomorphize_ret_type(&proc_decl.ret, &mut diags);
        }
    }
    for r in &surface.reactors {
        let mut check_mono_sig_ty = |t: &SurfaceType| {
            let vctx = TypeValidateCtx {
                templates: &registry.templates,
                non_adt_top: &non_adt_top,
                active_type_params: &empty_tp,
                owner_ctx: None,
                already_resolved,
            };
            if validate_type_decl_and_arity(t, &vctx, &mut diags) {
                let _ = registry.monomorphize_type(t, 0, &t.span, None, None, &mut diags);
            }
        };
        if let Some(st) = &r.state {
            check_mono_sig_ty(&st.ty);
        }
        for p in &r.inputs {
            check_mono_sig_ty(&p.ty);
        }
        for p in &r.outputs {
            check_mono_sig_ty(&p.ty);
        }
        for a in &r.actions {
            check_mono_sig_ty(&a.payload_ty);
        }
        for rxn in &r.reactions {
            if let Some((_, ft, _)) = &rxn.state_clause {
                check_mono_sig_ty(&ft.before);
                check_mono_sig_ty(&ft.after);
            }
            for (_, opt_ty) in &rxn.sources {
                if let Some(t) = opt_ty {
                    check_mono_sig_ty(t);
                }
            }
            for eff in &rxn.effects {
                check_mono_sig_ty(&eff.payload_ty);
            }
            for act in &rxn.actions {
                check_mono_sig_ty(&act.payload_ty);
            }
        }
    }

    // 6. Build normalized procedure signature table & reactor port table:
    let mut sigs: BTreeMap<String, ProcSig> = BTreeMap::new();
    for ext in surface.externs.iter().chain(surface.synthesized_asserts.iter()) {
        sigs.entry(ext.name.clone()).or_insert_with(|| ProcSig {
            params: ext
                .params
                .iter()
                .map(|p| registry.normalize_param_type(&p.ty))
                .collect(),
            ret: registry.normalize_ret_type(&ext.ret),
        });
    }
    for proc_decl in &surface.procs {
        sigs.entry(proc_decl.name.clone())
            .or_insert_with(|| ProcSig {
                params: proc_decl
                    .params
                    .iter()
                    .map(|p| registry.normalize_param_type(&p.ty))
                    .collect(),
                ret: registry.normalize_ret_type(&proc_decl.ret),
            });
    }

    let reactor_by_name: BTreeMap<&str, &SurfaceReactorDecl> = surface
        .reactors
        .iter()
        .map(|r| (r.name.as_str(), r))
        .collect();

    // 7. Lower externs, procs, and reactors:
    let lowered_externs: Vec<ExternProcDecl> = surface
        .externs
        .iter()
        .map(|e| lower_extern_decl(e, &registry))
        .collect();
    let lowered_synth: Vec<ExternProcDecl> = surface
        .synthesized_asserts
        .iter()
        .map(|e| lower_extern_decl(e, &registry))
        .collect();

    let mut lowered_procs: Vec<FlowProcDecl> = Vec::with_capacity(surface.procs.len());
    let mut extra_procs: Vec<FlowProcDecl> = Vec::new();
    let mut fresh_counter: usize = 0;

    for proc_decl in &surface.procs {
        let mut vars: BTreeMap<String, Option<SurfaceType>> = BTreeMap::new();
        for p in &proc_decl.params {
            let ty = match &p.ty {
                SurfaceParamType::Value(t) => registry.normalize_type(t),
                SurfaceParamType::Flow(ft) => registry.normalize_type(&ft.before),
            };
            vars.insert(p.name.clone(), Some(ty));
        }

        let norm_ret = registry.normalize_ret_type(&proc_decl.ret);
        let lowered_body = {
            let mut ctx = LowerCtx {
                registry: &mut registry,
                sigs: &sigs,
                non_adt_top: &non_adt_top,
                already_resolved,
                vars,
                in_reaction: false,
                reactor_children: BTreeSet::new(),
                effect_payloads: BTreeMap::new(),
                action_payloads: BTreeMap::new(),
                fresh_counter: &mut fresh_counter,
                extra_procs: &mut extra_procs,
                diags: &mut diags,
            };

            match &proc_decl.body {
                SurfaceFlowBody::Plain(expr) => {
                    let (body_ty, lowered_expr) = ctx.lower_expr(expr);
                    if let (Some(found), SurfaceRetType::Plain(expected)) = (&body_ty, &norm_ret) {
                        if (ctx.registry.involves_adt(expected) || ctx.registry.involves_adt(found))
                            && !found.eq_ignore_span(expected)
                        {
                            ctx.diags.push(make_type_mismatch_diag(
                                &expr.span,
                                format!(
                                    "Procedure `{}` returns nominal type `{}`, but body evaluates to `{}`.",
                                    proc_decl.name,
                                    ctx.registry.display_type(expected),
                                    ctx.registry.display_type(found)
                                ),
                                vec![
                                    format!(
                                        "Return a `{}` value from `{}`",
                                        ctx.registry.display_type(expected),
                                        proc_decl.name
                                    ),
                                    format!(
                                        "update return type of `{}` to `{}`",
                                        proc_decl.name,
                                        ctx.registry.display_type(found)
                                    ),
                                ],
                            ));
                        }
                    }
                    FlowBody::Plain(lowered_expr)
                }
                SurfaceFlowBody::Lens(lens) => {
                    let (lens_ty, lowered_lens) = ctx.lower_lens(lens);
                    if let (Some(found), SurfaceRetType::Flow(ft)) = (&lens_ty, &norm_ret) {
                        if (ctx.registry.involves_adt(&ft.before)
                            || ctx.registry.involves_adt(found))
                            && !found.eq_ignore_span(&ft.before)
                        {
                            ctx.diags.push(make_type_mismatch_diag(
                                &lens.span,
                                format!(
                                    "Lens procedure `{}` returns focus type `{}`, found `{}`.",
                                    proc_decl.name,
                                    ctx.registry.display_type(&ft.before),
                                    ctx.registry.display_type(found)
                                ),
                                vec![format!(
                                    "Return a lens focusing on `{}`",
                                    ctx.registry.display_type(&ft.before)
                                )],
                            ));
                        }
                    }
                    FlowBody::Lens(lowered_lens)
                }
            }
        };

        let lowered_params: Vec<ProcParam> = proc_decl
            .params
            .iter()
            .map(|p| {
                ProcParam::new(
                    p.name.clone(),
                    registry.erase_param_type(&p.ty),
                    p.span.clone(),
                )
            })
            .collect();

        lowered_procs.push(FlowProcDecl {
            name: proc_decl.name.clone(),
            params: lowered_params,
            ret: registry.erase_ret_type(&proc_decl.ret),
            body: lowered_body,
            span: proc_decl.span.clone(),
        });
    }

    let mut lowered_reactors: Vec<LoweredReactorDecl> = Vec::with_capacity(surface.reactors.len());
    for r in &surface.reactors {
        let lowered_state = r.state.as_ref().map(|st| {
            let norm_st_ty = registry.normalize_type(&st.ty);
            let lowered_init = st.init_expr.as_ref().map(|init_e| {
                let mut ctx = LowerCtx {
                    registry: &mut registry,
                    sigs: &sigs,
                    non_adt_top: &non_adt_top,
                    already_resolved,
                    vars: BTreeMap::new(),
                    in_reaction: false,
                    reactor_children: BTreeSet::new(),
                    effect_payloads: BTreeMap::new(),
                    action_payloads: BTreeMap::new(),
                    fresh_counter: &mut fresh_counter,
                    extra_procs: &mut extra_procs,
                    diags: &mut diags,
                };
                let (init_ty, lowered_e) = ctx.lower_expr(init_e);
                if let Some(found) = &init_ty {
                    if (ctx.registry.involves_adt(&norm_st_ty) || ctx.registry.involves_adt(found))
                        && !found.eq_ignore_span(&norm_st_ty)
                    {
                        ctx.diags.push(make_type_mismatch_diag(
                            &init_e.span,
                            format!(
                                "Reactor `{}` state `{}` expects nominal type `{}`, found `{}`.",
                                r.name,
                                st.name,
                                ctx.registry.display_type(&norm_st_ty),
                                ctx.registry.display_type(found)
                            ),
                            vec![format!(
                                "Initialize state `{}` with a `{}` constant value",
                                st.name,
                                ctx.registry.display_type(&norm_st_ty)
                            )],
                        ));
                    }
                }
                lowered_e
            });
            LoweredStateDecl {
                name: st.name.clone(),
                ty: registry.erase_type(&st.ty),
                init_expr: lowered_init,
                span: st.span.clone(),
            }
        });

        let lowered_inputs: Vec<PortDecl> = r
            .inputs
            .iter()
            .map(|p| PortDecl::new(p.name.clone(), registry.erase_type(&p.ty), p.span.clone()))
            .collect();
        let lowered_outputs: Vec<PortDecl> = r
            .outputs
            .iter()
            .map(|p| PortDecl::new(p.name.clone(), registry.erase_type(&p.ty), p.span.clone()))
            .collect();
        let lowered_actions: Vec<ActionDecl> = r
            .actions
            .iter()
            .map(|a| {
                let mut decl = if a.is_logical {
                    ActionDecl::logical(
                        a.name.clone(),
                        registry.erase_type(&a.payload_ty),
                        a.span.clone(),
                    )
                } else {
                    ActionDecl::physical(
                        a.name.clone(),
                        registry.erase_type(&a.payload_ty),
                        a.span.clone(),
                    )
                }
                .with_min_delay(a.min_delay)
                .with_min_spacing(a.min_spacing)
                .with_policy(a.policy);
                if let Some(cap) = a.capacity {
                    decl = decl.with_capacity(cap);
                }
                decl
            })
            .collect();

        let children_set: BTreeSet<String> = r
            .children
            .iter()
            .map(|c| c.instance_name.clone())
            .collect();

        let resolve_port_surf_ty = |reg: &AdtRegistry, pref: &PortRef| -> Option<SurfaceType> {
            match pref {
                PortRef::Local(p) => r
                    .inputs
                    .iter()
                    .chain(r.outputs.iter())
                    .find(|pd| &pd.name == p)
                    .map(|pd| reg.normalize_type(&pd.ty)),
                PortRef::Child { child, port } => {
                    let c_decl_name = r
                        .children
                        .iter()
                        .find(|c| &c.instance_name == child)?
                        .reactor_name
                        .as_str();
                    let c_surf = reactor_by_name.get(c_decl_name)?;
                    c_surf
                        .inputs
                        .iter()
                        .chain(c_surf.outputs.iter())
                        .find(|pd| &pd.name == port)
                        .map(|pd| reg.normalize_type(&pd.ty))
                }
            }
        };

        let mut lowered_reactions = Vec::with_capacity(r.reactions.len());
        for rxn in &r.reactions {
            let mut vars: BTreeMap<String, Option<SurfaceType>> = BTreeMap::new();
            if let Some((st_var, ft, _)) = &rxn.state_clause {
                vars.insert(st_var.clone(), Some(registry.normalize_type(&ft.before)));
            }
            let multi_trig = rxn.triggers.len() > 1;
            for tb in &rxn.triggers {
                if let SurfaceTrigger::Bound {
                    var: Some(v),
                    target,
                    span,
                } = tb
                {
                    let base_ty = match target {
                        PortRef::Local(name) => r
                            .actions
                            .iter()
                            .find(|a| &a.name == name)
                            .map(|a| registry.normalize_type(&a.payload_ty))
                            .or_else(|| resolve_port_surf_ty(&registry, target)),
                        PortRef::Child { .. } => resolve_port_surf_ty(&registry, target),
                    };
                    let bound_ty = base_ty.map(|t| {
                        if multi_trig {
                            SurfaceType::maybe(t, span.clone())
                        } else {
                            t
                        }
                    });
                    vars.insert(v.clone(), bound_ty);
                }
            }
            for (sb, opt_annot) in &rxn.sources {
                let p_ty = opt_annot
                    .as_ref()
                    .map(|t| registry.normalize_type(t))
                    .or_else(|| resolve_port_surf_ty(&registry, &sb.port));
                vars.insert(
                    sb.param_reg.clone(),
                    p_ty.map(|t| SurfaceType::maybe(t, sb.span.clone())),
                );
            }

            let mut effect_payloads = BTreeMap::new();
            for eff in &rxn.effects {
                effect_payloads.insert(
                    eff.port.clone(),
                    registry.normalize_type(&eff.payload_ty),
                );
            }
            let mut action_payloads = BTreeMap::new();
            for act in &rxn.actions {
                action_payloads.insert(
                    act.action.clone(),
                    registry.normalize_type(&act.payload_ty),
                );
            }

            let (_, lowered_body) = {
                let mut ctx = LowerCtx {
                    registry: &mut registry,
                    sigs: &sigs,
                    non_adt_top: &non_adt_top,
                    already_resolved,
                    vars,
                    in_reaction: true,
                    reactor_children: children_set.clone(),
                    effect_payloads,
                    action_payloads,
                    fresh_counter: &mut fresh_counter,
                    extra_procs: &mut extra_procs,
                    diags: &mut diags,
                };
                ctx.lower_expr(&rxn.body)
            };

            lowered_reactions.push(LoweredReactionDecl {
                name: rxn.name.clone(),
                priority: rxn.priority,
                state_clause: rxn
                    .state_clause
                    .as_ref()
                    .map(|(v, ft, sp)| (v.clone(), registry.erase_flow_type(ft), sp.clone())),
                triggers: rxn.triggers.clone(),
                sources: rxn
                    .sources
                    .iter()
                    .map(|(sb, opt_t)| (sb.clone(), opt_t.as_ref().map(|t| registry.erase_type(t))))
                    .collect(),
                effects: rxn
                    .effects
                    .iter()
                    .map(|e| LoweredEffect {
                        port: e.port.clone(),
                        mode: e.mode,
                        payload_ty: registry.erase_type(&e.payload_ty),
                        span: e.span.clone(),
                    })
                    .collect(),
                actions: rxn
                    .actions
                    .iter()
                    .map(|a| LoweredActionCap {
                        action: a.action.clone(),
                        payload_ty: registry.erase_type(&a.payload_ty),
                        span: a.span.clone(),
                    })
                    .collect(),
                body: lowered_body,
                span: rxn.span.clone(),
            });
        }

        lowered_reactors.push(LoweredReactorDecl {
            name: r.name.clone(),
            state: lowered_state,
            inputs: lowered_inputs,
            outputs: lowered_outputs,
            actions: lowered_actions,
            children: r.children.clone(),
            connections: r.connections.clone(),
            invariants: r.invariants.clone(),
            decreases: r.decreases.clone(),
            reactions: lowered_reactions,
            span: r.span.clone(),
        });
    }

    if !diags.is_empty() {
        sort_diagnostics(&mut diags);
        return Err(diags);
    }

    lowered_procs.extend(extra_procs);

    Ok(LoweredSurfaceProgram {
        externs: lowered_externs,
        procs: lowered_procs,
        proc_contracts: surface.proc_contracts,
        reactors: lowered_reactors,
        synthesized_asserts: lowered_synth,
    })
}

fn lower_extern_decl(ext: &SurfaceExternProcDecl, registry: &AdtRegistry) -> ExternProcDecl {
    ExternProcDecl {
        name: ext.name.clone(),
        params: ext
            .params
            .iter()
            .map(|p| {
                ProcParam::new(
                    p.name.clone(),
                    registry.erase_param_type(&p.ty),
                    p.span.clone(),
                )
            })
            .collect(),
        ret: registry.erase_ret_type(&ext.ret),
        span: ext.span.clone(),
    }
}

fn check_duplicate_field_decls(
    owner: &str,
    fields: &[SurfaceFieldDecl],
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
    for f in fields {
        if let Some(first_sp) = seen.get(f.name.as_str()) {
            diags.push(
                Diagnostic::new(
                    E_ADT_DUPLICATE_FIELD,
                    f.name_span.clone(),
                    format!(
                        "Duplicate field `{}` in `{owner}` (first declared at `{first_sp}`).",
                        f.name
                    ),
                )
                .with_repair(format!(
                    "Remove or rename the duplicate field `{}` in `{owner}`",
                    f.name
                ))
                .with_blind_spot(DUPLICATE_FIELD_BLIND_SPOT),
            );
        } else {
            seen.insert(f.name.as_str(), f.name_span.clone());
        }
    }
}

fn unique_ordered_type_params(type_params: &[(String, Span)]) -> Vec<String> {
    let mut out = Vec::with_capacity(type_params.len());
    let mut seen = BTreeSet::new();
    for (n, _) in type_params {
        if seen.insert(n.as_str()) {
            out.push(n.clone());
        }
    }
    out
}

fn check_type_params_decl(
    decl_kind: &str,
    owner: &str,
    type_params: &[(String, Span)],
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
    for (p_name, p_span) in type_params {
        if is_reserved_builtin_type(p_name) {
            diags.push(
                Diagnostic::new(
                    E_ADT_RESERVED_TYPE_NAME,
                    p_span.clone(),
                    format!(
                        "Cannot declare type parameter `{p_name}` on `{decl_kind} {owner}`: `{p_name}` is a reserved built-in Laminar type name."
                    ),
                )
                .with_repair(format!(
                    "Rename type parameter `{p_name}` in `{decl_kind} {owner}(...)` to a non-reserved identifier (e.g., `T`)"
                ))
                .with_blind_spot(RESERVED_TYPE_BLIND_SPOT),
            );
            continue;
        }
        if let Some(first_sp) = seen.get(p_name.as_str()) {
            diags.push(
                Diagnostic::new(
                    E_ADT_DUPLICATE_TYPE_PARAM,
                    p_span.clone(),
                    format!(
                        "Duplicate type parameter `{p_name}` in `{decl_kind} {owner}` (first declared at `{first_sp}`)."
                    ),
                )
                .with_repair(format!(
                    "Rename or remove the duplicate type parameter `{p_name}` in `{decl_kind} {owner}(...)`"
                ))
                .with_blind_spot(DUPLICATE_TYPE_PARAM_BLIND_SPOT),
            );
        } else {
            seen.insert(p_name.as_str(), p_span.clone());
        }
    }
}

struct TypeValidateCtx<'a> {
    templates: &'a BTreeMap<String, AdtTemplate>,
    non_adt_top: &'a BTreeMap<String, TopDeclKind>,
    active_type_params: &'a BTreeSet<String>,
    owner_ctx: Option<(&'a str, &'a str, &'a [String])>,
    already_resolved: bool,
}

fn validate_param_type_decl_and_arity(
    pty: &SurfaceParamType,
    ctx: &TypeValidateCtx<'_>,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    match pty {
        SurfaceParamType::Value(t) => validate_type_decl_and_arity(t, ctx, diags),
        SurfaceParamType::Flow(ft) => {
            let a = validate_type_decl_and_arity(&ft.before, ctx, diags);
            let b = validate_type_decl_and_arity(&ft.after, ctx, diags);
            a && b
        }
    }
}

fn validate_ret_type_decl_and_arity(
    rty: &SurfaceRetType,
    ctx: &TypeValidateCtx<'_>,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    match rty {
        SurfaceRetType::Plain(t) => validate_type_decl_and_arity(t, ctx, diags),
        SurfaceRetType::Flow(ft) => {
            let a = validate_type_decl_and_arity(&ft.before, ctx, diags);
            let b = validate_type_decl_and_arity(&ft.after, ctx, diags);
            a && b
        }
    }
}

fn format_template_params(tmpl: &AdtTemplate) -> String {
    tmpl.type_params()
        .iter()
        .map(|(n, _)| n.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

fn make_adt_arity_diag(
    tmpl: &AdtTemplate,
    found_args: usize,
    written: &str,
    span: &Span,
) -> Diagnostic {
    let expected = tmpl.type_params().len();
    let disp = tmpl.display_name();
    let title = tmpl.kind_title();
    let lower = tmpl.kind_label();
    if expected == 0 {
        let placeholder_params = (0..found_args)
            .map(|i| format!("T{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        Diagnostic::new(
            E_ADT_TYPE_ARITY_MISMATCH,
            span.clone(),
            format!(
                "{title} `{disp}` declares 0 type parameter(s), but {found_args} type argument(s) were supplied in `{written}`."
            ),
        )
        .with_repairs([
            format!("Remove the type argument list and write monomorphic `{disp}`"),
            format!("add {found_args} type parameter(s) to `{lower} {disp}({placeholder_params}) {{ ... }}`"),
        ])
        .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT)
    } else {
        let tparams = format_template_params(tmpl);
        Diagnostic::new(
            E_ADT_TYPE_ARITY_MISMATCH,
            span.clone(),
            format!(
                "{title} `{disp}` declares {expected} type parameter(s) `({tparams})`, but {found_args} type argument(s) were supplied in `{written}`."
            ),
        )
        .with_repair(format!(
            "Supply exactly {expected} type argument(s) to `{disp}` (e.g., `{disp}({tparams})`)"
        ))
        .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT)
    }
}

fn validate_type_decl_and_arity(
    ty: &SurfaceType,
    ctx: &TypeValidateCtx<'_>,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    match &ty.kind {
        SurfaceTypeKind::Unit
        | SurfaceTypeKind::Empty
        | SurfaceTypeKind::Int
        | SurfaceTypeKind::Bool => true,
        SurfaceTypeKind::Maybe(inner) | SurfaceTypeKind::Shared(inner) => {
            validate_type_decl_and_arity(inner, ctx, diags)
        }
        SurfaceTypeKind::Tensor(l, r) | SurfaceTypeKind::Sum(l, r) => {
            let a = validate_type_decl_and_arity(l, ctx, diags);
            let b = validate_type_decl_and_arity(r, ctx, diags);
            a && b
        }
        SurfaceTypeKind::Fn { params, ret } => {
            let mut ok = true;
            for p in params {
                if !validate_param_type_decl_and_arity(p, ctx, diags) {
                    ok = false;
                }
            }
            if !validate_ret_type_decl_and_arity(ret, ctx, diags) {
                ok = false;
            }
            ok
        }
        SurfaceTypeKind::Named(name) => {
            if ctx.active_type_params.contains(name.as_str()) {
                return true;
            }
            if is_builtin_base_type(name) {
                return true;
            }
            if is_builtin_param_type(name) || name == "Fn" {
                if !ctx.already_resolved {
                    let repair = if name == "Fn" {
                        "Write explicit closure type `Fn(ArgType, RetType)`".to_string()
                    } else {
                        format!(
                            "Supply a type argument to `{name}` (e.g., `{name}(Int)` or `{name}(Buf)`)"
                        )
                    };
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            ty.span.clone(),
                            format!(
                                "Built-in type `{name}` requires explicit type argument(s) and cannot be used bare."
                            ),
                        )
                        .with_repair(repair)
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                }
                return false;
            }
            if let Some(tmpl) = ctx.templates.get(name) {
                if tmpl.type_params().is_empty() {
                    return true;
                }
                diags.push(make_adt_arity_diag(
                    tmpl,
                    0,
                    tmpl.display_name(),
                    &ty.span,
                ));
                return false;
            }
            if !ctx.already_resolved {
                if let Some(kind) = ctx.non_adt_top.get(name) {
                    let kind_str = match kind {
                        TopDeclKind::Proc => "proc",
                        TopDeclKind::ExternProc => "extern proc",
                        TopDeclKind::Reactor => "reactor",
                        TopDeclKind::Struct => "struct",
                        TopDeclKind::Enum => "enum",
                    };
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            ty.span.clone(),
                            format!(
                                "`{name}` is a `{kind_str}` declaration rather than a `struct` or `enum` type."
                            ),
                        )
                        .with_repair(format!(
                            "Replace `{name}` with a built-in type or a declared `struct`/`enum` type"
                        ))
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                } else if let Some((owner_kind, owner_name, owner_params)) = ctx.owner_ctx {
                    let in_scope = owner_params
                        .iter()
                        .map(|p| format!("`{p}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let existing = owner_params.join(", ");
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNBOUND_TYPE_PARAM,
                            ty.span.clone(),
                            format!(
                                "Unbound type parameter `{name}` in `{owner_kind} {owner_name}({existing})` (in-scope type parameters: {in_scope})."
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Add `{name}` to the type parameter list `{owner_kind} {owner_name}({existing}, {name}) {{ ... }}`"
                            ),
                            format!("declare or import concrete type `{name}`"),
                        ])
                        .with_blind_spot(UNBOUND_TYPE_PARAM_BLIND_SPOT),
                    );
                } else {
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            ty.span.clone(),
                            format!(
                                "Unknown type `{name}` (not a built-in resource or declared `struct`/`enum`)."
                            ),
                        )
                        .with_repairs([
                            format!("Declare `struct {name} {{ ... }}` or `enum {name} {{ ... }}`"),
                            format!("import `{name}` via `import \"...\" exposing ({name});`"),
                        ])
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                }
            }
            false
        }
        SurfaceTypeKind::NamedApp { name, args } => {
            let mut args_ok = true;
            for arg in args {
                if !validate_type_decl_and_arity(arg, ctx, diags) {
                    args_ok = false;
                }
            }
            if ctx.active_type_params.contains(name.as_str()) {
                diags.push(
                    Diagnostic::new(
                        E_ADT_TYPE_ARITY_MISMATCH,
                        ty.span.clone(),
                        format!(
                            "Type parameter `{name}` has kind `*` (0 type parameters) and cannot be applied to {} type argument(s) in `{ty}`.",
                            args.len()
                        ),
                    )
                    .with_repair(format!("Use bare type parameter `{name}` without type arguments"))
                    .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                );
                return false;
            }
            if is_builtin_param_type(name) {
                if args.len() != 1 {
                    diags.push(
                        Diagnostic::new(
                            E_ADT_TYPE_ARITY_MISMATCH,
                            ty.span.clone(),
                            format!(
                                "Built-in type `{name}` expects 1 type argument, but {} were supplied in `{ty}`.",
                                args.len()
                            ),
                        )
                        .with_repair(format!(
                            "Supply exactly 1 type argument to `{name}` (e.g., `{name}(Int)`)"
                        ))
                        .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                    );
                    return false;
                }
                return args_ok;
            }
            if is_builtin_base_type(name) {
                diags.push(
                    Diagnostic::new(
                        E_ADT_TYPE_ARITY_MISMATCH,
                        ty.span.clone(),
                        format!(
                            "Built-in resource type `{name}` declares 0 type parameter(s), but {} type argument(s) were supplied in `{ty}`.",
                            args.len()
                        ),
                    )
                    .with_repair(format!("Remove the type argument list and write `{name}`"))
                    .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                );
                return false;
            }
            if let Some(tmpl) = ctx.templates.get(name) {
                if args.len() != tmpl.type_params().len() {
                    let args_str = args
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let written = format!("{}({args_str})", tmpl.display_name());
                    diags.push(make_adt_arity_diag(tmpl, args.len(), &written, &ty.span));
                    return false;
                }
                return args_ok;
            }
            if !ctx.already_resolved {
                if let Some(kind) = ctx.non_adt_top.get(name) {
                    let kind_str = match kind {
                        TopDeclKind::Proc => "proc",
                        TopDeclKind::ExternProc => "extern proc",
                        TopDeclKind::Reactor => "reactor",
                        TopDeclKind::Struct => "struct",
                        TopDeclKind::Enum => "enum",
                    };
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            ty.span.clone(),
                            format!(
                                "`{name}` is a `{kind_str}` declaration rather than a `struct` or `enum` type."
                            ),
                        )
                        .with_repair(format!(
                            "Replace `{name}` with a built-in type or a declared `struct`/`enum` type"
                        ))
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                } else {
                    diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            ty.span.clone(),
                            format!(
                                "Unknown type `{name}` (not a built-in resource or declared `struct`/`enum`)."
                            ),
                        )
                        .with_repairs([
                            format!("Declare `struct {name} {{ ... }}` or `enum {name} {{ ... }}`"),
                            format!("import `{name}` via `import \"...\" exposing ({name});`"),
                        ])
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                }
            }
            false
        }
    }
}

fn collect_adt_refs<T>(
    ty: &SurfaceType,
    active_type_params: &BTreeSet<String>,
    known_adts: &BTreeMap<String, T>,
    out: &mut Vec<(String, Span)>,
) {
    match &ty.kind {
        SurfaceTypeKind::Unit
        | SurfaceTypeKind::Empty
        | SurfaceTypeKind::Int
        | SurfaceTypeKind::Bool => {}
        SurfaceTypeKind::Named(name) => {
            if !active_type_params.contains(name.as_str()) && known_adts.contains_key(name) {
                out.push((name.clone(), ty.span.clone()));
            }
        }
        SurfaceTypeKind::NamedApp { name, args } => {
            if !active_type_params.contains(name.as_str()) && known_adts.contains_key(name) {
                out.push((name.clone(), ty.span.clone()));
            }
            for arg in args {
                collect_adt_refs(arg, active_type_params, known_adts, out);
            }
        }
        SurfaceTypeKind::Maybe(inner) | SurfaceTypeKind::Shared(inner) => {
            collect_adt_refs(inner, active_type_params, known_adts, out);
        }
        SurfaceTypeKind::Tensor(l, r) | SurfaceTypeKind::Sum(l, r) => {
            collect_adt_refs(l, active_type_params, known_adts, out);
            collect_adt_refs(r, active_type_params, known_adts, out);
        }
        SurfaceTypeKind::Fn { params, ret } => {
            for p in params {
                match p {
                    SurfaceParamType::Value(t) => {
                        collect_adt_refs(t, active_type_params, known_adts, out);
                    }
                    SurfaceParamType::Flow(ft) => {
                        collect_adt_refs(&ft.before, active_type_params, known_adts, out);
                        collect_adt_refs(&ft.after, active_type_params, known_adts, out);
                    }
                }
            }
            match ret.as_ref() {
                SurfaceRetType::Plain(t) => {
                    collect_adt_refs(t, active_type_params, known_adts, out);
                }
                SurfaceRetType::Flow(ft) => {
                    collect_adt_refs(&ft.before, active_type_params, known_adts, out);
                    collect_adt_refs(&ft.after, active_type_params, known_adts, out);
                }
            }
        }
    }
}

fn dfs_adt_cycles(
    node: &str,
    adj: &BTreeMap<String, Vec<(String, Span)>>,
    display_names: &BTreeMap<String, String>,
    color: &mut BTreeMap<String, u8>,
    dfs_stack: &mut Vec<String>,
    topo_out: &mut Vec<String>,
    diags: &mut Vec<Diagnostic>,
) {
    color.insert(node.to_string(), 1); // Gray
    dfs_stack.push(node.to_string());

    if let Some(edges) = adj.get(node) {
        for (target, ref_span) in edges {
            match color.get(target).copied().unwrap_or(0) {
                0 => {
                    dfs_adt_cycles(
                        target,
                        adj,
                        display_names,
                        color,
                        dfs_stack,
                        topo_out,
                        diags,
                    );
                }
                1 => {
                    let pos = dfs_stack.iter().position(|n| n == target).unwrap_or(0);
                    let mut chain: Vec<&str> = dfs_stack[pos..]
                        .iter()
                        .map(|c| display_names.get(c).map(String::as_str).unwrap_or(c.as_str()))
                        .collect();
                    let target_disp = display_names
                        .get(target)
                        .map(String::as_str)
                        .unwrap_or(target.as_str());
                    chain.push(target_disp);
                    let chain_str = chain.join(" -> ");
                    diags.push(
                        Diagnostic::new(
                            E_ADT_RECURSIVE_TYPE,
                            ref_span.clone(),
                            format!(
                                "Recursive ADT cycle detected: `{chain_str}`. Surface `struct` and `enum` templates elaborate to finite unboxed `Tensor`/`Sum` layouts and cannot form direct, mutual, container, or polymorphic-recursive cycles."
                            ),
                        )
                        .with_repairs([
                            "Break the cycle using Laminar's built-in uniquely-owned recursive container `List(Elem)` over a non-recursive `Elem`".to_string(),
                            "flatten bounded-depth states into non-recursive `struct`/`enum` layers".to_string(),
                        ])
                        .with_blind_spot(RECURSIVE_TYPE_BLIND_SPOT),
                    );
                }
                _ => {}
            }
        }
    }

    let _ = dfs_stack.pop();
    color.insert(node.to_string(), 2); // Black
    topo_out.push(node.to_string());
}

// ============================================================================
// Expression & Lens Lowering Context
// ============================================================================

#[derive(Clone, Debug)]
struct ProcSig {
    params: Vec<SurfaceParamType>,
    ret: SurfaceRetType,
}

struct LowerCtx<'a> {
    registry: &'a mut AdtRegistry,
    sigs: &'a BTreeMap<String, ProcSig>,
    non_adt_top: &'a BTreeMap<String, TopDeclKind>,
    already_resolved: bool,
    vars: BTreeMap<String, Option<SurfaceType>>,
    in_reaction: bool,
    reactor_children: BTreeSet<String>,
    effect_payloads: BTreeMap<PortRef, SurfaceType>,
    action_payloads: BTreeMap<String, SurfaceType>,
    fresh_counter: &'a mut usize,
    extra_procs: &'a mut Vec<FlowProcDecl>,
    diags: &'a mut Vec<Diagnostic>,
}

impl<'a> LowerCtx<'a> {
    fn fresh(&mut self, prefix: &str) -> String {
        let id = *self.fresh_counter;
        *self.fresh_counter += 1;
        format!("{prefix}_{id}")
    }

    fn prepare_surface_type(&mut self, ty: &SurfaceType) -> bool {
        let empty_tp = BTreeSet::new();
        let vctx = TypeValidateCtx {
            templates: &self.registry.templates,
            non_adt_top: self.non_adt_top,
            active_type_params: &empty_tp,
            owner_ctx: None,
            already_resolved: self.already_resolved,
        };
        if !validate_type_decl_and_arity(ty, &vctx, self.diags) {
            return false;
        }
        self.registry
            .monomorphize_type(ty, 0, &ty.span, None, None, self.diags)
            .is_some()
    }

    fn prepare_param_type(&mut self, pty: &SurfaceParamType) {
        match pty {
            SurfaceParamType::Value(t) => {
                let _ = self.prepare_surface_type(t);
            }
            SurfaceParamType::Flow(ft) => {
                let _ = self.prepare_surface_type(&ft.before);
                let _ = self.prepare_surface_type(&ft.after);
            }
        }
    }

    fn lower_expr(&mut self, expr: &SurfaceExpr) -> (Option<SurfaceType>, Expr) {
        let sp = expr.span.clone();
        match &expr.kind {
            SurfaceExprKind::Unit => (Some(SurfaceType::unit(sp.clone())), Expr::unit(sp)),
            SurfaceExprKind::Int(n) => (Some(SurfaceType::int(sp.clone())), Expr::int(*n, sp)),
            SurfaceExprKind::Bool(b) => {
                (Some(SurfaceType::bool_ty(sp.clone())), Expr::bool_lit(*b, sp))
            }
            SurfaceExprKind::Bytes(bs) => (
                Some(SurfaceType::shared(
                    SurfaceType::named("Bytes", sp.clone()),
                    sp.clone(),
                )),
                Expr::bytes(bs.clone(), sp),
            ),
            SurfaceExprKind::Var(name) => {
                let ty = self.vars.get(name).cloned().flatten();
                (ty, Expr::var(name.clone(), sp))
            }
            SurfaceExprKind::BinOp { op, lhs, rhs } => {
                let (_, l_e) = self.lower_expr(lhs);
                let (_, r_e) = self.lower_expr(rhs);
                let res_ty = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => SurfaceType::int(sp.clone()),
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or => SurfaceType::bool_ty(sp.clone()),
                };
                (Some(res_ty), Expr::bin_op(*op, l_e, r_e, sp))
            }
            SurfaceExprKind::Assign { target, value } => {
                let (val_ty, val_e) = self.lower_expr(value);
                let is_field_proj = matches!(target.kind, SurfaceLensExprKind::FieldProj { .. });
                let (tgt_ty, tgt_l) = self.lower_lens(target);

                if is_field_proj {
                    if let (Some(expected), Some(found)) = (&tgt_ty, &val_ty) {
                        if !found.eq_ignore_span(expected) {
                            self.diags.push(make_type_mismatch_diag(
                                &value.span,
                                format!(
                                    "Field assignment expects nominal type `{}`, found `{}` (struct field types cannot change in place).",
                                    self.registry.display_type(expected),
                                    self.registry.display_type(found)
                                ),
                                vec![format!(
                                    "Assign a `{}` value to this struct field",
                                    self.registry.display_type(expected)
                                )],
                            ));
                        }
                    }
                } else if let SurfaceLensExprKind::Var(vname) = &target.kind {
                    if let Some(vt) = val_ty {
                        self.vars.insert(vname.clone(), Some(vt));
                    }
                }

                (tgt_ty, Expr::assign(tgt_l, val_e, sp))
            }
            SurfaceExprKind::Call { callee, args } => self.lower_call(callee, args, &sp),
            SurfaceExprKind::Let { name, value, body } => {
                let (val_ty, val_e) = self.lower_expr(value);
                let saved = if name != "_" {
                    self.vars.insert(name.clone(), val_ty)
                } else {
                    None
                };
                let (body_ty, body_e) = self.lower_expr(body);
                if name != "_" {
                    restore_map(&mut self.vars, name, saved);
                }
                (body_ty, Expr::let_in(name.clone(), val_e, body_e, sp))
            }
            SurfaceExprKind::LetPair {
                left,
                right,
                value,
                body,
            } => {
                let (val_ty, val_e) = self.lower_expr(value);
                let (l_ty, r_ty) = match val_ty.map(|t| t.kind) {
                    Some(SurfaceTypeKind::Tensor(l, r)) => (Some(*l), Some(*r)),
                    _ => (None, None),
                };
                let saved_l = if left != "_" {
                    self.vars.insert(left.clone(), l_ty)
                } else {
                    None
                };
                let saved_r = if right != "_" {
                    self.vars.insert(right.clone(), r_ty)
                } else {
                    None
                };
                let (body_ty, body_e) = self.lower_expr(body);
                if left != "_" {
                    restore_map(&mut self.vars, left, saved_l);
                }
                if right != "_" {
                    restore_map(&mut self.vars, right, saved_r);
                }
                (
                    body_ty,
                    Expr::let_pair(left.clone(), right.clone(), val_e, body_e, sp),
                )
            }
            SurfaceExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                let (s_ty, s_lens) = self.lower_lens(scrutinee);
                let (l_ty, r_ty) = match s_ty.map(|t| t.kind) {
                    Some(SurfaceTypeKind::Tensor(l, r)) => (Some(*l), Some(*r)),
                    _ => (None, None),
                };
                let saved_l = if left != "_" {
                    self.vars.insert(left.clone(), l_ty)
                } else {
                    None
                };
                let saved_r = if right != "_" {
                    self.vars.insert(right.clone(), r_ty)
                } else {
                    None
                };
                let (body_ty, body_e) = self.lower_expr(body);
                if left != "_" {
                    restore_map(&mut self.vars, left, saved_l);
                }
                if right != "_" {
                    restore_map(&mut self.vars, right, saved_r);
                }
                (
                    body_ty,
                    Expr::let_pair_lens(left.clone(), right.clone(), s_lens, body_e, sp),
                )
            }
            SurfaceExprKind::LetStruct {
                struct_name,
                struct_span,
                type_args,
                fields,
                has_rest,
                rest_span,
                scrutinee,
                body,
            } => self.lower_let_struct(
                &LetStructInput {
                    struct_name,
                    struct_span,
                    type_args,
                    pats: fields,
                    has_rest: *has_rest,
                    rest_span: rest_span.as_ref(),
                    scrutinee,
                    body,
                    sp: &sp,
                },
            ),
            SurfaceExprKind::Pair(a, b) => {
                let (ta, ea) = self.lower_expr(a);
                let (tb, eb) = self.lower_expr(b);
                let ty = match (ta, tb) {
                    (Some(la), Some(rb)) => Some(SurfaceType::tensor(la, rb, sp.clone())),
                    _ => None,
                };
                (ty, Expr::pair(ea, eb, sp))
            }
            SurfaceExprKind::Inl { val, right_ty } => {
                let _ = self.prepare_surface_type(right_ty);
                let (vt, ve) = self.lower_expr(val);
                let norm_r = self.registry.normalize_type(right_ty);
                let erased_r = self.registry.erase_type(&norm_r);
                let ty = vt.map(|l| SurfaceType::sum(l, norm_r, sp.clone()));
                (ty, Expr::inl(ve, erased_r, sp))
            }
            SurfaceExprKind::Inr { left_ty, val } => {
                let _ = self.prepare_surface_type(left_ty);
                let (vt, ve) = self.lower_expr(val);
                let norm_l = self.registry.normalize_type(left_ty);
                let erased_l = self.registry.erase_type(&norm_l);
                let ty = vt.map(|r| SurfaceType::sum(norm_l, r, sp.clone()));
                (ty, Expr::inr(erased_l, ve, sp))
            }
            SurfaceExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                let (_, c_e) = self.lower_expr(cond);
                let saved_vars = self.vars.clone();
                let (t_ty, t_e) = self.lower_expr(then_br);
                let then_vars = std::mem::replace(&mut self.vars, saved_vars);
                let (e_ty, e_e) = self.lower_expr(else_br);
                // Keep variables consistent if both branches leave same state:
                let _ = then_vars;
                if let (Some(lt), Some(rt)) = (&t_ty, &e_ty) {
                    if (self.registry.involves_adt(lt) || self.registry.involves_adt(rt))
                        && !lt.eq_ignore_span(rt)
                    {
                        self.diags.push(make_type_mismatch_diag(
                            &else_br.span,
                            format!(
                                "`if` branches return incompatible nominal types: `then` returns `{}`, `else` returns `{}`.",
                                self.registry.display_type(lt),
                                self.registry.display_type(rt)
                            ),
                            vec![format!(
                                "Make both branches of `if` return `{}`",
                                self.registry.display_type(lt)
                            )],
                        ));
                    }
                }
                (t_ty.or(e_ty), Expr::if_expr(c_e, t_e, e_e, sp))
            }
            SurfaceExprKind::CaseSum {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                let (s_ty, s_e) = self.lower_expr(scrutinee);
                let (l_arm_ty, r_arm_ty) = unpack_surface_sum(s_ty.as_ref());
                let saved_vars = self.vars.clone();
                if left_var != "_" {
                    self.vars.insert(left_var.clone(), l_arm_ty);
                }
                let (lt, le) = self.lower_expr(left_br);
                self.vars = saved_vars.clone();
                if right_var != "_" {
                    self.vars.insert(right_var.clone(), r_arm_ty);
                }
                let (rt, re) = self.lower_expr(right_br);
                self.vars = saved_vars;
                if let (Some(a), Some(b)) = (&lt, &rt) {
                    if (self.registry.involves_adt(a) || self.registry.involves_adt(b))
                        && !a.eq_ignore_span(b)
                    {
                        self.diags.push(make_type_mismatch_diag(
                            &right_br.span,
                            format!(
                                "`case` branches return incompatible nominal types: `inl` returns `{}`, `inr` returns `{}`.",
                                self.registry.display_type(a),
                                self.registry.display_type(b)
                            ),
                            vec![format!(
                                "Make both `case` arms return `{}`",
                                self.registry.display_type(a)
                            )],
                        ));
                    }
                }
                (
                    lt.or(rt),
                    Expr::case_sum(s_e, left_var.clone(), le, right_var.clone(), re, sp),
                )
            }
            SurfaceExprKind::CaseSumLens {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                let (s_ty, s_l) = self.lower_lens(scrutinee);
                let (l_arm_ty, r_arm_ty) = unpack_surface_sum(s_ty.as_ref());
                let saved_vars = self.vars.clone();
                if left_var != "_" {
                    self.vars.insert(left_var.clone(), l_arm_ty);
                }
                let (lt, le) = self.lower_expr(left_br);
                self.vars = saved_vars.clone();
                if right_var != "_" {
                    self.vars.insert(right_var.clone(), r_arm_ty);
                }
                let (rt, re) = self.lower_expr(right_br);
                self.vars = saved_vars;
                if let (Some(a), Some(b)) = (&lt, &rt) {
                    if (self.registry.involves_adt(a) || self.registry.involves_adt(b))
                        && !a.eq_ignore_span(b)
                    {
                        self.diags.push(make_type_mismatch_diag(
                            &right_br.span,
                            format!(
                                "`case ~...` branches return incompatible nominal types: `inl` returns `{}`, `inr` returns `{}`.",
                                self.registry.display_type(a),
                                self.registry.display_type(b)
                            ),
                            vec![format!(
                                "Make both `case` arms return `{}`",
                                self.registry.display_type(a)
                            )],
                        ));
                    }
                }
                (
                    lt.or(rt),
                    Expr::case_sum_lens(s_l, left_var.clone(), le, right_var.clone(), re, sp),
                )
            }
            SurfaceExprKind::Match { scrutinee, arms } => self.lower_match(scrutinee, arms, &sp),
            SurfaceExprKind::StructLit {
                name,
                name_span,
                type_args,
                fields,
            } => self.lower_struct_lit(name, name_span, type_args, fields, &sp),
            SurfaceExprKind::EnumLit {
                enum_name,
                enum_span,
                type_args,
                variant_name,
                variant_span,
                payload,
            } => self.lower_enum_lit(&EnumLitInput {
                enum_name,
                enum_span,
                type_args,
                variant_name,
                variant_span,
                payload,
                sp: &sp,
            }),
            SurfaceExprKind::FieldAccess {
                target,
                field,
                field_span,
            } => self.lower_field_access(target, field, field_span, &sp),
            SurfaceExprKind::Closure {
                param_name,
                param_ty,
                ret_ty,
                body,
            } => {
                self.prepare_param_type(param_ty);
                let _ = self.prepare_surface_type(ret_ty);
                let norm_pty = self.registry.normalize_param_type(param_ty);
                let norm_rty = self.registry.normalize_type(ret_ty);
                let bind_ty = match &norm_pty {
                    SurfaceParamType::Value(t) => t.clone(),
                    SurfaceParamType::Flow(ft) => ft.before.clone(),
                };
                let saved = self.vars.insert(param_name.clone(), Some(bind_ty));
                let (body_ty, body_e) = self.lower_expr(body);
                restore_map(&mut self.vars, param_name, saved);
                if let Some(found) = &body_ty {
                    if (self.registry.involves_adt(&norm_rty) || self.registry.involves_adt(found))
                        && !found.eq_ignore_span(&norm_rty)
                    {
                        self.diags.push(make_type_mismatch_diag(
                            &body.span,
                            format!(
                                "Closure expects return type `{}`, found `{}`.",
                                self.registry.display_type(&norm_rty),
                                self.registry.display_type(found)
                            ),
                            vec![format!(
                                "Return a `{}` value from the closure body",
                                self.registry.display_type(&norm_rty)
                            )],
                        ));
                    }
                }
                let erased_pty = self.registry.erase_param_type(&norm_pty);
                let erased_rty = self.registry.erase_type(&norm_rty);
                let fn_ty = SurfaceType::func(
                    vec![norm_pty],
                    SurfaceRetType::Plain(norm_rty),
                    sp.clone(),
                );
                (
                    Some(fn_ty),
                    Expr::closure(param_name.clone(), erased_pty, erased_rty, body_e, sp),
                )
            }
            SurfaceExprKind::ApplyClosure { func, arg } => {
                let (fn_ty, f_e) = self.lower_expr(func);
                let (arg_ty, a_arg) = self.lower_call_arg(arg);
                let ret_ty = fn_ty.and_then(|ft| {
                    let base = peel_shared(&ft);
                    if let SurfaceTypeKind::Fn { params, ret } = &base.kind {
                        if let (Some(p0), Some(found)) = (params.first(), arg_ty.as_ref()) {
                            let expected = match p0 {
                                SurfaceParamType::Value(t) => t,
                                SurfaceParamType::Flow(fl) => &fl.before,
                            };
                            if (self.registry.involves_adt(expected)
                                || self.registry.involves_adt(found))
                                && !found.eq_ignore_span(expected)
                            {
                                let arg_sp = match arg.as_ref() {
                                    SurfaceCallArg::Val(e) => &e.span,
                                    SurfaceCallArg::Lens(l) => &l.span,
                                };
                                self.diags.push(make_type_mismatch_diag(
                                    arg_sp,
                                    format!(
                                        "Closure argument expects nominal type `{}`, found `{}`.",
                                        self.registry.display_type(expected),
                                        self.registry.display_type(found)
                                    ),
                                    vec![format!(
                                        "Pass a `{}` argument to the closure",
                                        self.registry.display_type(expected)
                                    )],
                                ));
                            }
                        }
                        match ret.as_ref() {
                            SurfaceRetType::Plain(t) => Some(t.clone()),
                            SurfaceRetType::Flow(fl) => Some(fl.before.clone()),
                        }
                    } else {
                        None
                    }
                });
                (ret_ty, Expr::apply_closure(f_e, a_arg, sp))
            }
            SurfaceExprKind::PromoteShared(inner) => {
                let (in_ty, in_e) = self.lower_expr(inner);
                if let Some(ty) = &in_ty {
                    if let Some(lin_adt) = self.registry.find_linear_adt(ty) {
                        let adt_name = lin_adt.display_name();
                        let detail = lin_adt
                            .linear_witness()
                            .map(|w| format!(": `{adt_name}` contains {w} (`¬Unrestricted`)"))
                            .unwrap_or_default();
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_LINEAR_SHARED,
                                sp.clone(),
                                format!(
                                    "Cannot apply `!` sharing promotion to linear ADT `{adt_name}`{detail}, and Laminar forbids reference-counted sharing of linear capabilities."
                                ),
                            )
                            .with_repairs([
                                format!("Borrow `{adt_name}` linearly via a flow lens `~x`"),
                                "freeze linear fields (e.g., via `freeze_buf`) into an unrestricted `struct` before sharing".to_string(),
                            ])
                            .with_blind_spot(LINEAR_SHARED_BLIND_SPOT),
                        );
                        return (in_ty, in_e);
                    }
                    // Peel redundant `!` on unrestricted monomorphic and generic ADTs
                    // (`specs/015` §3.3 & §4.1, `specs/019` §4.2):
                    let peeled = peel_shared(ty);
                    if let Some(mk) = self.registry.mono_key_of_type(peeled) {
                        if self
                            .registry
                            .layouts
                            .get(&mk)
                            .is_some_and(AdtLayout::is_unrestricted)
                        {
                            return (Some(peeled.clone()), in_e);
                        }
                    }
                }
                let out_ty = in_ty.map(|t| SurfaceType::shared(t, sp.clone()));
                (out_ty, Expr::promote_shared(in_e, sp))
            }
        }
    }

    fn lower_call(
        &mut self,
        callee: &str,
        args: &[SurfaceCallArg],
        sp: &Span,
    ) -> (Option<SurfaceType>, Expr) {
        if self.in_reaction && matches!(callee, "send" | "omit" | "set" | "schedule") {
            let mut lowered_args = Vec::with_capacity(args.len());
            let mut target_port_ref: Option<PortRef> = None;
            let mut target_action: Option<String> = None;

            for (idx, a) in args.iter().enumerate() {
                if idx == 0 {
                    match a {
                        SurfaceCallArg::Lens(l) => match &l.kind {
                            SurfaceLensExprKind::Var(name) => {
                                target_port_ref = Some(PortRef::local(name.clone()));
                                target_action = Some(name.clone());
                                lowered_args
                                    .push(CallArg::Lens(LensExpr::var(name.clone(), l.span.clone())));
                            }
                            SurfaceLensExprKind::FieldProj { base, field, .. } => {
                                if let SurfaceLensExprKind::Var(child) = &base.kind {
                                    target_port_ref =
                                        Some(PortRef::child(child.clone(), field.clone()));
                                    lowered_args.push(CallArg::Lens(LensExpr::var(
                                        format!("{child}.{field}"),
                                        l.span.clone(),
                                    )));
                                } else {
                                    let (_, ll) = self.lower_lens(l);
                                    lowered_args.push(CallArg::Lens(ll));
                                }
                            }
                            _ => {
                                let (_, ll) = self.lower_lens(l);
                                lowered_args.push(CallArg::Lens(ll));
                            }
                        },
                        SurfaceCallArg::Val(e) => {
                            let (_, le) = self.lower_expr(e);
                            lowered_args.push(CallArg::Val(le));
                        }
                    }
                } else {
                    let (arg_ty, lowered_a) = self.lower_call_arg(a);
                    // Check nominal ADT compatibility on `send`/`set` payload (arg 1) and `schedule` payload (arg 2):
                    if matches!(callee, "send" | "set") && idx == 1 {
                        if let (Some(pref), Some(found)) = (&target_port_ref, &arg_ty) {
                            if let Some(expected) = self.effect_payloads.get(pref) {
                                if (self.registry.involves_adt(expected)
                                    || self.registry.involves_adt(found))
                                    && !found.eq_ignore_span(expected)
                                {
                                    let arg_sp = call_arg_span(a);
                                    self.diags.push(make_type_mismatch_diag(
                                        arg_sp,
                                        format!(
                                            "`{callee}` on port `{pref}` expects nominal type `{}`, found `{}`.",
                                            self.registry.display_type(expected),
                                            self.registry.display_type(found)
                                        ),
                                        vec![format!(
                                            "Send a `{}` value on `{pref}`",
                                            self.registry.display_type(expected)
                                        )],
                                    ));
                                }
                            }
                        }
                    } else if callee == "schedule" && idx == 2 {
                        if let (Some(act), Some(found)) = (&target_action, &arg_ty) {
                            if let Some(expected) = self.action_payloads.get(act) {
                                if (self.registry.involves_adt(expected)
                                    || self.registry.involves_adt(found))
                                    && !found.eq_ignore_span(expected)
                                {
                                    let arg_sp = call_arg_span(a);
                                    self.diags.push(make_type_mismatch_diag(
                                        arg_sp,
                                        format!(
                                            "`schedule` on action `{act}` expects nominal type `{}`, found `{}`.",
                                            self.registry.display_type(expected),
                                            self.registry.display_type(found)
                                        ),
                                        vec![format!(
                                            "Schedule a `{}` payload on `{act}`",
                                            self.registry.display_type(expected)
                                        )],
                                    ));
                                }
                            }
                        }
                    }
                    lowered_args.push(lowered_a);
                }
            }
            return (
                Some(SurfaceType::unit(sp.clone())),
                Expr::call(callee.to_string(), lowered_args, sp.clone()),
            );
        }

        let sig = self.sigs.get(callee).cloned();
        let mut lowered_args = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let (arg_ty, lowered_a) = self.lower_call_arg(a);
            if let Some(ref s) = sig {
                if let Some(param_ty) = s.params.get(idx) {
                    let expected = match param_ty {
                        SurfaceParamType::Value(t) => t,
                        SurfaceParamType::Flow(ft) => &ft.before,
                    };
                    if let Some(found) = &arg_ty {
                        if (self.registry.involves_adt(expected)
                            || self.registry.involves_adt(found))
                            && !found.eq_ignore_span(expected)
                        {
                            let arg_sp = call_arg_span(a);
                            let exp_disp = self.registry.display_type(expected);
                            let found_disp = self.registry.display_type(found);
                            let mut repairs = vec![format!(
                                "Construct a `{exp_disp}` value explicitly"
                            )];
                            repairs.push(format!(
                                "update parameter #{} of `{callee}` to accept `{found_disp}`",
                                idx + 1
                            ));
                            self.diags.push(make_type_mismatch_diag(
                                arg_sp,
                                format!(
                                    "Argument #{} of `{callee}` expects nominal type `{exp_disp}`, found `{found_disp}` (struct/enum types are nominal and do not alias structurally).",
                                    idx + 1
                                ),
                                repairs,
                            ));
                        }
                    }
                    if let (SurfaceCallArg::Lens(l), SurfaceParamType::Flow(ft)) = (a, param_ty) {
                        if let SurfaceLensExprKind::Var(vname) = &l.kind {
                            if !ft.before.eq_ignore_span(&ft.after) {
                                self.vars.insert(vname.clone(), Some(ft.after.clone()));
                            }
                        }
                    }
                }
            }
            lowered_args.push(lowered_a);
        }

        let ret_ty = sig.map(|s| match s.ret {
            SurfaceRetType::Plain(t) => t,
            SurfaceRetType::Flow(ft) => ft.before,
        });
        (
            ret_ty,
            Expr::call(callee.to_string(), lowered_args, sp.clone()),
        )
    }

    fn lower_call_arg(&mut self, arg: &SurfaceCallArg) -> (Option<SurfaceType>, CallArg) {
        match arg {
            SurfaceCallArg::Val(e) => {
                let (t, le) = self.lower_expr(e);
                (t, CallArg::Val(le))
            }
            SurfaceCallArg::Lens(l) => {
                let (t, ll) = self.lower_lens(l);
                (t, CallArg::Lens(ll))
            }
        }
    }

    fn lower_lens(&mut self, lens: &SurfaceLensExpr) -> (Option<SurfaceType>, LensExpr) {
        let sp = lens.span.clone();
        match &lens.kind {
            SurfaceLensExprKind::Var(name) => {
                let ty = self.vars.get(name).cloned().flatten();
                (ty, LensExpr::var(name.clone(), sp))
            }
            SurfaceLensExprKind::Fst(inner) => {
                let (ty, l) = self.lower_lens(inner);
                let out_ty = match ty.map(|t| t.kind) {
                    Some(SurfaceTypeKind::Tensor(a, _)) => Some(*a),
                    _ => None,
                };
                (out_ty, LensExpr::fst(l, sp))
            }
            SurfaceLensExprKind::Snd(inner) => {
                let (ty, l) = self.lower_lens(inner);
                let out_ty = match ty.map(|t| t.kind) {
                    Some(SurfaceTypeKind::Tensor(_, b)) => Some(*b),
                    _ => None,
                };
                (out_ty, LensExpr::snd(l, sp))
            }
            SurfaceLensExprKind::FieldProj {
                base,
                field,
                field_span,
            } => {
                // Inside a reaction, `~child.port` when `child` is a declared reactor child
                // (not a local/state variable) lowers to `LensExpr::var("child.port")` so
                // `ReactionBodyRewriter` emits canonical `E-REACTOR-*` diagnostics.
                if self.in_reaction {
                    if let SurfaceLensExprKind::Var(c) = &base.kind {
                        if !self.vars.contains_key(c) && self.reactor_children.contains(c) {
                            return (None, LensExpr::var(format!("{c}.{field}"), sp));
                        }
                    }
                }

                let (base_ty, base_lens) = self.lower_lens(base);
                let Some(ref bt) = base_ty else {
                    return (None, base_lens);
                };
                let Some(s_layout) = self.resolve_struct_from_type(bt) else {
                    self.diags.push(make_type_mismatch_diag(
                        &base.span,
                        format!(
                            "Cannot borrow field `.{field}` on non-struct lens type `{}`.",
                            self.registry.display_type(bt)
                        ),
                        vec!["Borrow `.field` only on a `struct`-typed flow lens `~s.field`".to_string()],
                    ));
                    return (None, base_lens);
                };
                let Some(f_layout) = s_layout.fields.iter().find(|f| f.name == *field) else {
                    let avail = format_field_list(&s_layout.fields);
                    self.diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_FIELD,
                            field_span.clone(),
                            format!(
                                "Struct `{}` has no field named `{field}` (available fields: {avail}).",
                                s_layout.display_name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Replace `.{field}` with an existing field of `{}` ({avail})",
                                s_layout.display_name
                            ),
                            format!(
                                "add `{field}: <Type>` to `struct {}`",
                                s_layout.display_name
                            ),
                        ])
                        .with_blind_spot(UNKNOWN_FIELD_BLIND_SPOT),
                    );
                    return (None, base_lens);
                };

                // Unit-typed field lens boundary (`specs/015` §3.4):
                let Some(live_r) = f_layout.live_idx else {
                    self.diags.push(make_type_mismatch_diag(
                        &sp,
                        format!(
                            "Cannot borrow unit-typed (`1`) field `{}.{field}` via `~u.{field}`: unit fields erase to zero runtime state.",
                            s_layout.display_name
                        ),
                        vec![
                            format!(
                                "Destructure unit field via `let {} {{ {field}, .. }} = ~u;` instead",
                                s_layout.display_name
                            ),
                            format!("read `e.{field}` by value if `{}` is unrestricted", s_layout.display_name),
                        ],
                    ));
                    return (Some(f_layout.surface_ty.clone()), base_lens);
                };

                let m = s_layout.live_fields.len();
                let projected = build_field_lens_proj(base_lens, live_r, m, &sp);
                (Some(f_layout.surface_ty.clone()), projected)
            }
            SurfaceLensExprKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
            } => {
                let _ = self.prepare_surface_type(put_ty);
                let norm_put = self.registry.normalize_type(put_ty);
                let erased_put = self.registry.erase_type(&norm_put);
                let (get_ty, g_e) = self.lower_expr(get_expr);
                let saved = self.vars.insert(put_var.clone(), Some(norm_put));
                let (_, p_e) = self.lower_expr(put_body);
                restore_map(&mut self.vars, put_var, saved);
                (
                    get_ty,
                    LensExpr::lens_lit(g_e, put_var.clone(), erased_put, p_e, sp),
                )
            }
            SurfaceLensExprKind::CallLens { callee, args } => {
                let sig = self.sigs.get(callee).cloned();
                let mut lowered_args = Vec::with_capacity(args.len());
                for (idx, a) in args.iter().enumerate() {
                    let (arg_ty, lowered_a) = self.lower_call_arg(a);
                    if let Some(ref s) = sig {
                        if let Some(param_ty) = s.params.get(idx) {
                            let expected = match param_ty {
                                SurfaceParamType::Value(t) => t,
                                SurfaceParamType::Flow(ft) => &ft.before,
                            };
                            if let Some(found) = &arg_ty {
                                if (self.registry.involves_adt(expected)
                                    || self.registry.involves_adt(found))
                                    && !found.eq_ignore_span(expected)
                                {
                                    let arg_sp = call_arg_span(a);
                                    self.diags.push(make_type_mismatch_diag(
                                        arg_sp,
                                        format!(
                                            "Argument #{} of lens procedure `{callee}` expects nominal type `{}`, found `{}`.",
                                            idx + 1,
                                            self.registry.display_type(expected),
                                            self.registry.display_type(found)
                                        ),
                                        vec![format!(
                                            "Pass a `{}` argument to `{callee}`",
                                            self.registry.display_type(expected)
                                        )],
                                    ));
                                }
                            }
                        }
                    }
                    lowered_args.push(lowered_a);
                }
                let focus_ty = sig.map(|s| match s.ret {
                    SurfaceRetType::Plain(t) => t,
                    SurfaceRetType::Flow(ft) => ft.before,
                });
                (focus_ty, LensExpr::call_lens(callee.clone(), lowered_args, sp))
            }
            SurfaceLensExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                let (s_ty, s_l) = self.lower_lens(scrutinee);
                let (l_ty, r_ty) = match s_ty.map(|t| t.kind) {
                    Some(SurfaceTypeKind::Tensor(a, b)) => (Some(*a), Some(*b)),
                    _ => (None, None),
                };
                let saved_l = self.vars.insert(left.clone(), l_ty);
                let saved_r = self.vars.insert(right.clone(), r_ty);
                let (b_ty, b_l) = self.lower_lens(body);
                restore_map(&mut self.vars, left, saved_l);
                restore_map(&mut self.vars, right, saved_r);
                (
                    b_ty,
                    LensExpr::let_pair_lens(left.clone(), right.clone(), s_l, b_l, sp),
                )
            }
            SurfaceLensExprKind::IfLens {
                cond,
                then_lens,
                else_lens,
            } => {
                let (_, c_e) = self.lower_expr(cond);
                let saved = self.vars.clone();
                let (lt, ll) = self.lower_lens(then_lens);
                self.vars = saved.clone();
                let (rt, rl) = self.lower_lens(else_lens);
                self.vars = saved;
                (lt.or(rt), LensExpr::if_lens(c_e, ll, rl, sp))
            }
        }
    }

    fn resolve_struct_from_type(&self, ty: &SurfaceType) -> Option<Rc<StructLayout>> {
        let mk = self.registry.mono_key_of_type(ty)?;
        self.registry.get_struct(&mk).cloned()
    }

    fn resolve_enum_from_type(&self, ty: &SurfaceType) -> Option<Rc<EnumLayout>> {
        let mk = self.registry.mono_key_of_type(ty)?;
        self.registry.get_enum(&mk).cloned()
    }

    fn emit_unknown_adt(&mut self, name: &str, span: &Span, expected_kind: &str) {
        let msg = if let Some(tmpl) = self.registry.templates.get(name) {
            let actual = tmpl.kind_label();
            let disp = tmpl.display_name();
            format!("Expected `{expected_kind}` type `{disp}`, but `{disp}` is declared as `{actual}`.")
        } else if let Some(kind) = self.non_adt_top.get(name) {
            let kstr = match kind {
                TopDeclKind::Proc => "proc",
                TopDeclKind::ExternProc => "extern proc",
                TopDeclKind::Reactor => "reactor",
                TopDeclKind::Struct => "struct",
                TopDeclKind::Enum => "enum",
            };
            format!("Expected `{expected_kind}` type `{name}`, but `{name}` is a `{kstr}`.")
        } else {
            format!("Unknown `{expected_kind}` type `{name}` (not declared or imported).")
        };
        self.diags.push(
            Diagnostic::new(E_ADT_UNKNOWN_TYPE, span.clone(), msg)
                .with_repairs([
                    format!("Declare `{expected_kind} {name} {{ ... }}`"),
                    format!("import `{name}` via `import \"...\" exposing ({name});`"),
                ])
                .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
        );
    }

    // ------------------------------------------------------------------------
    // Struct Literal Lowering (`S(T1..Tk)? { f: e, ... }`)
    // ------------------------------------------------------------------------

    fn lower_struct_lit(
        &mut self,
        name: &str,
        name_span: &Span,
        type_args: &[SurfaceType],
        inits: &[SurfaceFieldInit],
        sp: &Span,
    ) -> (Option<SurfaceType>, Expr) {
        let mut args_ok = true;
        for ta in type_args {
            if !self.prepare_surface_type(ta) {
                args_ok = false;
            }
        }

        let Some(tmpl) = self.registry.templates.get(name).cloned() else {
            for f in inits {
                let _ = self.lower_expr(&f.value);
            }
            self.emit_unknown_adt(name, name_span, "struct");
            return (None, Expr::unit(sp.clone()));
        };
        if !tmpl.is_struct() {
            for f in inits {
                let _ = self.lower_expr(&f.value);
            }
            self.emit_unknown_adt(name, name_span, "struct");
            return (None, Expr::unit(sp.clone()));
        }

        let expected_k = tmpl.type_params().len();
        if type_args.len() != expected_k {
            for f in inits {
                let _ = self.lower_expr(&f.value);
            }
            let disp = tmpl.display_name();
            if expected_k > 0 && type_args.is_empty() {
                let tparams = format_template_params(&tmpl);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_TYPE_ARITY_MISMATCH,
                        name_span.clone(),
                        format!(
                            "Generic struct literal `{disp}` requires {expected_k} explicit type argument(s) `({tparams})` at construction sites, found 0."
                        ),
                    )
                    .with_repair(format!(
                        "Supply explicit type arguments on the struct literal: `{disp}({tparams}) {{ ... }}`"
                    ))
                    .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                );
            } else {
                let args_str = type_args
                    .iter()
                    .map(|a| self.registry.display_type(a))
                    .collect::<Vec<_>>()
                    .join(", ");
                let written = if type_args.is_empty() {
                    disp.to_string()
                } else {
                    format!("{disp}({args_str})")
                };
                self.diags
                    .push(make_adt_arity_diag(&tmpl, type_args.len(), &written, name_span));
            }
            return (None, Expr::unit(sp.clone()));
        }

        if !args_ok {
            for f in inits {
                let _ = self.lower_expr(&f.value);
            }
            return (None, Expr::unit(sp.clone()));
        }

        let Some(mk) = self
            .registry
            .ensure_mono_for_site(name, type_args, sp, self.diags)
        else {
            for f in inits {
                let _ = self.lower_expr(&f.value);
            }
            return (None, Expr::unit(sp.clone()));
        };
        let Some(s_layout) = self.registry.get_struct(&mk).cloned() else {
            return (None, Expr::unit(sp.clone()));
        };

        let packed = self.lower_named_field_inits(
            &s_layout.display_name,
            &s_layout.fields,
            &s_layout.live_fields,
            inits,
            sp,
        );
        let norm_args: Vec<SurfaceType> = type_args
            .iter()
            .map(|t| self.registry.normalize_type(t))
            .collect();
        (
            Some(make_adt_surface_type(
                s_layout.canon_name.clone(),
                norm_args,
                sp.clone(),
            )),
            packed,
        )
    }

    fn lower_named_field_inits(
        &mut self,
        owner_display: &str,
        declared: &[FieldLayout],
        live_fields: &[usize],
        inits: &[SurfaceFieldInit],
        sp: &Span,
    ) -> Expr {
        let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
        let mut bindings_in_source_order: Vec<(String, Expr)> = Vec::with_capacity(inits.len());
        let mut live_temp_by_field_idx: BTreeMap<usize, String> = BTreeMap::new();

        for init in inits {
            let (val_ty, val_e) = self.lower_expr(&init.value);
            if let Some(first_sp) = seen.get(init.name.as_str()) {
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_DUPLICATE_FIELD,
                        init.name_span.clone(),
                        format!(
                            "Duplicate field `{}` in `{owner_display}` literal (first initialized at `{first_sp}`).",
                            init.name
                        ),
                    )
                    .with_repair(format!(
                        "Remove the duplicate `{}` initializer from `{owner_display} {{ ... }}`",
                        init.name
                    ))
                    .with_blind_spot(DUPLICATE_FIELD_BLIND_SPOT),
                );
                continue;
            }
            seen.insert(init.name.as_str(), init.name_span.clone());

            let Some((f_idx, f_layout)) = declared
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == init.name)
            else {
                let avail = format_field_list(declared);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_UNKNOWN_FIELD,
                        init.name_span.clone(),
                        format!(
                            "`{owner_display}` has no field named `{}` (available fields: {avail}).",
                            init.name
                        ),
                    )
                    .with_repairs([
                        format!("Remove unknown field `{}` or replace it with an existing field ({avail})", init.name),
                        format!("add `{}: <Type>` to `{owner_display}`", init.name),
                    ])
                    .with_blind_spot(UNKNOWN_FIELD_BLIND_SPOT),
                );
                continue;
            };

            if let Some(found) = &val_ty {
                if !found.eq_ignore_span(&f_layout.surface_ty) {
                    self.diags.push(make_type_mismatch_diag(
                        &init.value.span,
                        format!(
                            "Field `{}` of `{owner_display}` expects nominal type `{}`, found `{}`.",
                            f_layout.name,
                            self.registry.display_type(&f_layout.surface_ty),
                            self.registry.display_type(found)
                        ),
                        vec![format!(
                            "Supply a `{}` expression for field `{}`",
                            self.registry.display_type(&f_layout.surface_ty),
                            f_layout.name
                        )],
                    ));
                }
            }

            if f_layout.live_idx.is_some() {
                let tmp = self.fresh("__adt_f");
                live_temp_by_field_idx.insert(f_idx, tmp.clone());
                bindings_in_source_order.push((tmp, val_e));
            } else {
                // Unit-erased field: preserve left-to-right side effects via `let _ = e;`.
                bindings_in_source_order.push(("_".to_string(), val_e));
            }
        }

        let missing: Vec<&str> = declared
            .iter()
            .filter(|f| !seen.contains_key(f.name.as_str()))
            .map(|f| f.name.as_str())
            .collect();
        if !missing.is_empty() {
            let missing_str = missing
                .iter()
                .map(|m| format!("`{m}`"))
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(
                Diagnostic::new(
                    E_ADT_FIELD_MISMATCH,
                    sp.clone(),
                    format!(
                        "`{owner_display}` literal is missing required field(s): {missing_str}."
                    ),
                )
                .with_repair(format!(
                    "Initialize all fields of `{owner_display}` ({})",
                    declared
                        .iter()
                        .map(|f| format!("{}: ...", f.name))
                        .collect::<Vec<_>>()
                        .join(", ")
                ))
                .with_blind_spot(FIELD_MISMATCH_BLIND_SPOT),
            );
            return Expr::unit(sp.clone());
        }

        let live_exprs: Vec<Expr> = live_fields
            .iter()
            .filter_map(|f_idx| {
                live_temp_by_field_idx
                    .get(f_idx)
                    .map(|tmp| Expr::var(tmp.clone(), sp.clone()))
            })
            .collect();
        let mut acc = pack_value_exprs(live_exprs, sp);
        for (bind_name, val_e) in bindings_in_source_order.into_iter().rev() {
            acc = Expr::let_in(bind_name, val_e, acc, sp.clone());
        }
        acc
    }

    // ------------------------------------------------------------------------
    // Enum Variant Constructor Lowering (`E::V(...)`)
    // ------------------------------------------------------------------------

    fn lower_enum_lit(&mut self, input: &EnumLitInput<'_>) -> (Option<SurfaceType>, Expr) {
        let enum_name = input.enum_name;
        let enum_span = input.enum_span;
        let type_args = input.type_args;
        let variant_name = input.variant_name;
        let variant_span = input.variant_span;
        let payload = input.payload;
        let sp = input.sp;

        let mut args_ok = true;
        for ta in type_args {
            if !self.prepare_surface_type(ta) {
                args_ok = false;
            }
        }

        let Some(tmpl) = self.registry.templates.get(enum_name).cloned() else {
            self.lower_variant_init_fallback(payload);
            self.emit_unknown_adt(enum_name, enum_span, "enum");
            return (None, Expr::unit(sp.clone()));
        };
        if !tmpl.is_enum() {
            self.lower_variant_init_fallback(payload);
            self.emit_unknown_adt(enum_name, enum_span, "enum");
            return (None, Expr::unit(sp.clone()));
        }

        let expected_k = tmpl.type_params().len();
        if type_args.len() != expected_k {
            self.lower_variant_init_fallback(payload);
            let disp = tmpl.display_name();
            if expected_k > 0 && type_args.is_empty() {
                let tparams = format_template_params(&tmpl);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_TYPE_ARITY_MISMATCH,
                        enum_span.clone(),
                        format!(
                            "Generic enum constructor `{disp}::{variant_name}` requires {expected_k} explicit type argument(s) `({tparams})` at construction sites, found 0."
                        ),
                    )
                    .with_repair(format!(
                        "Supply explicit type arguments on the constructor: `{disp}({tparams})::{variant_name}(...)`"
                    ))
                    .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                );
            } else {
                let args_str = type_args
                    .iter()
                    .map(|a| self.registry.display_type(a))
                    .collect::<Vec<_>>()
                    .join(", ");
                let written = if type_args.is_empty() {
                    disp.to_string()
                } else {
                    format!("{disp}({args_str})")
                };
                self.diags
                    .push(make_adt_arity_diag(&tmpl, type_args.len(), &written, enum_span));
            }
            return (None, Expr::unit(sp.clone()));
        }

        if !args_ok {
            self.lower_variant_init_fallback(payload);
            return (None, Expr::unit(sp.clone()));
        }

        let Some(mk) = self
            .registry
            .ensure_mono_for_site(enum_name, type_args, sp, self.diags)
        else {
            self.lower_variant_init_fallback(payload);
            return (None, Expr::unit(sp.clone()));
        };
        let Some(e_layout) = self.registry.get_enum(&mk).cloned() else {
            self.lower_variant_init_fallback(payload);
            return (None, Expr::unit(sp.clone()));
        };

        let Some((v_idx, v_layout)) = e_layout
            .variants
            .iter()
            .enumerate()
            .find(|(_, v)| v.name == variant_name)
        else {
            self.lower_variant_init_fallback(payload);
            let avail = e_layout
                .variants
                .iter()
                .map(|v| format!("`{}`", v.name))
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(
                Diagnostic::new(
                    E_ADT_UNKNOWN_VARIANT,
                    variant_span.clone(),
                    format!(
                        "Enum `{}` has no variant named `{variant_name}` (available variants: {avail}).",
                        e_layout.display_name
                    ),
                )
                .with_repairs([
                    format!(
                        "Replace `{}::{variant_name}` with an existing variant ({avail})",
                        e_layout.display_name
                    ),
                    format!(
                        "add variant `{variant_name}` to `enum {}`",
                        e_layout.display_name
                    ),
                ])
                .with_blind_spot(UNKNOWN_VARIANT_BLIND_SPOT),
            );
            return (None, Expr::unit(sp.clone()));
        };

        let qual_name = format!("{}::{}", e_layout.display_name, v_layout.name);
        let payload_expr = match (v_layout.kind, payload) {
            (VariantKind::Unit, SurfaceVariantInit::Unit) => Expr::unit(sp.clone()),
            (VariantKind::Tuple, SurfaceVariantInit::Tuple(args)) => {
                if args.len() != v_layout.fields.len() {
                    for a in args {
                        let _ = self.lower_expr(a);
                    }
                    self.diags.push(
                        Diagnostic::new(
                            E_ADT_ARITY_MISMATCH,
                            sp.clone(),
                            format!(
                                "Variant `{qual_name}` declares {} payload field(s), but constructor supplies {}.",
                                v_layout.fields.len(),
                                args.len()
                            ),
                        )
                        .with_repair(format!(
                            "Pass exactly {} argument(s) to `{qual_name}(...)`",
                            v_layout.fields.len()
                        ))
                        .with_blind_spot(ARITY_MISMATCH_BLIND_SPOT),
                    );
                    Expr::unit(sp.clone())
                } else {
                    let mut bindings = Vec::with_capacity(args.len());
                    let mut live_tmps = Vec::with_capacity(v_layout.live_fields.len());
                    for (arg_e, f_layout) in args.iter().zip(v_layout.fields.iter()) {
                        let (arg_ty, lowered_e) = self.lower_expr(arg_e);
                        if let Some(found) = &arg_ty {
                            if !found.eq_ignore_span(&f_layout.surface_ty) {
                                self.diags.push(make_type_mismatch_diag(
                                    &arg_e.span,
                                    format!(
                                        "Payload argument of `{qual_name}` expects nominal type `{}`, found `{}`.",
                                        self.registry.display_type(&f_layout.surface_ty),
                                        self.registry.display_type(found)
                                    ),
                                    vec![format!(
                                        "Pass a `{}` value to `{qual_name}`",
                                        self.registry.display_type(&f_layout.surface_ty)
                                    )],
                                ));
                            }
                        }
                        if f_layout.live_idx.is_some() {
                            let tmp = self.fresh("__adt_v");
                            live_tmps.push(Expr::var(tmp.clone(), sp.clone()));
                            bindings.push((tmp, lowered_e));
                        } else {
                            bindings.push(("_".to_string(), lowered_e));
                        }
                    }
                    let mut acc = pack_value_exprs(live_tmps, sp);
                    for (b, e) in bindings.into_iter().rev() {
                        acc = Expr::let_in(b, e, acc, sp.clone());
                    }
                    acc
                }
            }
            (VariantKind::Struct, SurfaceVariantInit::Struct(inits)) => self
                .lower_named_field_inits(
                    &qual_name,
                    &v_layout.fields,
                    &v_layout.live_fields,
                    inits,
                    sp,
                ),
            _ => {
                self.lower_variant_init_fallback(payload);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_FIELD_MISMATCH,
                        sp.clone(),
                        format!(
                            "Variant `{qual_name}` payload form mismatch: declared as {}, constructed with {}.",
                            variant_kind_desc(v_layout.kind),
                            variant_init_desc(payload)
                        ),
                    )
                    .with_repair(format!(
                        "Construct `{qual_name}` using {}",
                        variant_stub(&e_layout.display_name, v_layout)
                    ))
                    .with_blind_spot(FIELD_MISMATCH_BLIND_SPOT),
                );
                Expr::unit(sp.clone())
            }
        };

        let n = e_layout.variants.len();
        let injected = if n <= 1 {
            payload_expr
        } else {
            let mut acc = if v_idx < n - 1 {
                Expr::inl(
                    payload_expr,
                    e_layout.suffix_tys[v_idx + 1].clone(),
                    sp.clone(),
                )
            } else {
                payload_expr
            };
            for j in (0..v_idx).rev() {
                acc = Expr::inr(
                    e_layout.variants[j].payload_erased_ty.clone(),
                    acc,
                    sp.clone(),
                );
            }
            acc
        };

        let norm_args: Vec<SurfaceType> = type_args
            .iter()
            .map(|t| self.registry.normalize_type(t))
            .collect();
        (
            Some(make_adt_surface_type(
                e_layout.canon_name.clone(),
                norm_args,
                sp.clone(),
            )),
            injected,
        )
    }

    fn lower_variant_init_fallback(&mut self, payload: &SurfaceVariantInit) {
        match payload {
            SurfaceVariantInit::Unit => {}
            SurfaceVariantInit::Tuple(args) => {
                for a in args {
                    let _ = self.lower_expr(a);
                }
            }
            SurfaceVariantInit::Struct(inits) => {
                for f in inits {
                    let _ = self.lower_expr(&f.value);
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Owned Value Field Access (`e.field`)
    // ------------------------------------------------------------------------

    fn lower_field_access(
        &mut self,
        target: &SurfaceExpr,
        field: &str,
        field_span: &Span,
        sp: &Span,
    ) -> (Option<SurfaceType>, Expr) {
        let (tgt_ty, tgt_e) = self.lower_expr(target);
        let Some(ref tt) = tgt_ty else {
            return (None, tgt_e);
        };
        let Some(s_layout) = self.resolve_struct_from_type(tt) else {
            self.diags.push(make_type_mismatch_diag(
                &target.span,
                format!(
                    "Cannot access field `.{field}` on non-struct type `{}`.",
                    self.registry.display_type(tt)
                ),
                vec!["Access `.field` only on a declared `struct` value".to_string()],
            ));
            return (None, tgt_e);
        };

        let Some((f_idx, f_layout)) = s_layout
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == field)
        else {
            let avail = format_field_list(&s_layout.fields);
            self.diags.push(
                Diagnostic::new(
                    E_ADT_UNKNOWN_FIELD,
                    field_span.clone(),
                    format!(
                        "Struct `{}` has no field named `{field}` (available fields: {avail}).",
                        s_layout.display_name
                    ),
                )
                .with_repairs([
                    format!(
                        "Replace `.{field}` with an existing field of `{}` ({avail})",
                        s_layout.display_name
                    ),
                    format!("add `{field}: <Type>` to `struct {}`", s_layout.display_name),
                ])
                .with_blind_spot(UNKNOWN_FIELD_BLIND_SPOT),
            );
            return (None, tgt_e);
        };

        // Check linear siblings (`E-ADT-LINEAR-FIELD-DROP`):
        let linear_siblings: Vec<String> = s_layout
            .fields
            .iter()
            .enumerate()
            .filter(|(idx, f)| *idx != f_idx && !f.is_unrestricted)
            .map(|(_, f)| format!("`{}: {}`", f.name, self.registry.display_type(&f.surface_ty)))
            .collect();
        if !linear_siblings.is_empty() {
            let all_fields = s_layout
                .fields
                .iter()
                .map(|f| f.name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            let tgt_var_hint = match &target.kind {
                SurfaceExprKind::Var(v) => v.as_str(),
                _ => "s",
            };
            self.diags.push(
                Diagnostic::new(
                    E_ADT_LINEAR_FIELD_DROP,
                    sp.clone(),
                    format!(
                        "Owned field projection `{tgt_var_hint}.{field}` on linear struct `{}` would silently drop linear sibling field(s): {}.",
                        s_layout.display_name,
                        linear_siblings.join(", ")
                    ),
                )
                .with_repairs([
                    format!(
                        "Destructure all linear fields explicitly via `let {} {{ {all_fields} }} = {tgt_var_hint};` and consume or return them",
                        s_layout.template_display_name
                    ),
                    format!(
                        "change `{tgt_var_hint}` to a flow borrow `{tgt_var_hint}: {0} / {0}` and use `let {1} {{ {field}, .. }} = ~{tgt_var_hint};` to read `{field}` without dropping linear siblings",
                        s_layout.display_name,
                        s_layout.template_display_name,
                    ),
                ])
                .with_blind_spot(LINEAR_FIELD_DROP_BLIND_SPOT),
            );
            return (Some(f_layout.surface_ty.clone()), Expr::unit(sp.clone()));
        }

        let m = s_layout.live_fields.len();
        let proj_expr = match f_layout.live_idx {
            None => Expr::let_in("_", tgt_e, Expr::unit(sp.clone()), sp.clone()),
            Some(_) if m == 1 => tgt_e,
            Some(live_r) => {
                let target_var = self.fresh("__adt_fld");
                let mut bind_by_live = vec!["_".to_string(); m];
                bind_by_live[live_r] = target_var.clone();
                let body = Expr::var(target_var, sp.clone());
                self.unpack_live_owned_spine(tgt_e, &bind_by_live, body, sp)
            }
        };

        (Some(f_layout.surface_ty.clone()), proj_expr)
    }

    // ------------------------------------------------------------------------
    // Struct Destructuring (`let S { ... } = e | ~u; body`)
    // ------------------------------------------------------------------------

    fn lower_let_struct(&mut self, input: &LetStructInput<'_>) -> (Option<SurfaceType>, Expr) {
        let struct_name = input.struct_name;
        let struct_span = input.struct_span;
        let type_args = input.type_args;
        let pats = input.pats;
        let has_rest = input.has_rest;
        let rest_span = input.rest_span;
        let scrutinee = input.scrutinee;
        let body = input.body;
        let sp = input.sp;

        let mut args_ok = true;
        for ta in type_args {
            if !self.prepare_surface_type(ta) {
                args_ok = false;
            }
        }

        let Some(tmpl) = self.registry.templates.get(struct_name).cloned() else {
            match scrutinee {
                SurfaceScrutinee::Val(e) => {
                    let _ = self.lower_expr(e);
                }
                SurfaceScrutinee::Lens(l) => {
                    let _ = self.lower_lens(l);
                }
            }
            self.emit_unknown_adt(struct_name, struct_span, "struct");
            let _ = self.lower_expr(body);
            return (None, Expr::unit(sp.clone()));
        };
        if !tmpl.is_struct() {
            match scrutinee {
                SurfaceScrutinee::Val(e) => {
                    let _ = self.lower_expr(e);
                }
                SurfaceScrutinee::Lens(l) => {
                    let _ = self.lower_lens(l);
                }
            }
            self.emit_unknown_adt(struct_name, struct_span, "struct");
            let _ = self.lower_expr(body);
            return (None, Expr::unit(sp.clone()));
        }

        let is_borrowed = matches!(scrutinee, SurfaceScrutinee::Lens(_));
        let scrut_lowered = match scrutinee {
            SurfaceScrutinee::Val(e) => {
                let (ty, le) = self.lower_expr(e);
                (ty, e.span.clone(), LoweredScrutinee::Val(le))
            }
            SurfaceScrutinee::Lens(l) => {
                let (ty, ll) = self.lower_lens(l);
                (ty, l.span.clone(), LoweredScrutinee::Lens(ll))
            }
        };

        let expected_k = tmpl.type_params().len();
        let s_layout: Rc<StructLayout> = if type_args.is_empty() {
            if expected_k == 0 {
                let mk = MonoKey {
                    canon_name: struct_name.to_string(),
                    args: Vec::new(),
                };
                let Some(layout) = self.registry.get_struct(&mk).cloned() else {
                    let _ = self.lower_expr(body);
                    return (None, Expr::unit(sp.clone()));
                };
                if let Some(found) = &scrut_lowered.0 {
                    let expected =
                        SurfaceType::named(layout.canon_name.clone(), struct_span.clone());
                    if !found.eq_ignore_span(&expected) {
                        self.diags.push(make_type_mismatch_diag(
                            &scrut_lowered.1,
                            format!(
                                "Struct destructuring `let {} {{ ... }}` expects nominal type `{}`, found `{}`.",
                                layout.display_name,
                                layout.display_name,
                                self.registry.display_type(found)
                            ),
                            vec![format!(
                                "Match a `{}` value or change the pattern struct name to `{}`",
                                layout.display_name,
                                self.registry.display_type(found)
                            )],
                        ));
                    }
                }
                layout
            } else {
                // Omitted type arguments on generic struct pattern: inherit from scrutinee!
                match &scrut_lowered.0 {
                    Some(found) => {
                        if let Some(scrut_s) = self.resolve_struct_from_type(found) {
                            if scrut_s.canon_name == struct_name {
                                scrut_s
                            } else {
                                self.diags.push(make_type_mismatch_diag(
                                    &scrut_lowered.1,
                                    format!(
                                        "Struct destructuring `let {} {{ ... }}` expects a `{}` instantiation, found `{}`.",
                                        tmpl.display_name(),
                                        tmpl.display_name(),
                                        scrut_s.display_name
                                    ),
                                    vec![format!(
                                        "Match a `{}` value or change the pattern struct name to `{}`",
                                        tmpl.display_name(),
                                        scrut_s.template_display_name
                                    )],
                                ));
                                let _ = self.lower_expr(body);
                                return (None, Expr::unit(sp.clone()));
                            }
                        } else {
                            self.diags.push(make_type_mismatch_diag(
                                &scrut_lowered.1,
                                format!(
                                    "Struct destructuring `let {} {{ ... }}` expects a `{}` struct, found `{}`.",
                                    tmpl.display_name(),
                                    tmpl.display_name(),
                                    self.registry.display_type(found)
                                ),
                                vec![format!(
                                    "Destructure a `{}` value here",
                                    tmpl.display_name()
                                )],
                            ));
                            let _ = self.lower_expr(body);
                            return (None, Expr::unit(sp.clone()));
                        }
                    }
                    None => {
                        let _ = self.lower_expr(body);
                        return (None, Expr::unit(sp.clone()));
                    }
                }
            }
        } else {
            if type_args.len() != expected_k {
                let args_str = type_args
                    .iter()
                    .map(|a| self.registry.display_type(a))
                    .collect::<Vec<_>>()
                    .join(", ");
                let written = format!("{}({args_str})", tmpl.display_name());
                self.diags.push(make_adt_arity_diag(
                    &tmpl,
                    type_args.len(),
                    &written,
                    struct_span,
                ));
                let _ = self.lower_expr(body);
                return (None, Expr::unit(sp.clone()));
            }
            if !args_ok {
                let _ = self.lower_expr(body);
                return (None, Expr::unit(sp.clone()));
            }
            let Some(mk) = self
                .registry
                .ensure_mono_for_site(struct_name, type_args, struct_span, self.diags)
            else {
                let _ = self.lower_expr(body);
                return (None, Expr::unit(sp.clone()));
            };
            let Some(layout) = self.registry.get_struct(&mk).cloned() else {
                let _ = self.lower_expr(body);
                return (None, Expr::unit(sp.clone()));
            };
            if let Some(found) = &scrut_lowered.0 {
                let matches_nominal = self
                    .registry
                    .mono_key_of_type(found)
                    .is_some_and(|fmk| fmk == layout.mono_key);
                if !matches_nominal {
                    self.diags.push(make_type_mismatch_diag(
                        &scrut_lowered.1,
                        format!(
                            "Struct destructuring `let {} {{ ... }}` expects nominal type `{}`, found `{}`.",
                            layout.display_name,
                            layout.display_name,
                            self.registry.display_type(found)
                        ),
                        vec![format!(
                            "Match a `{}` value or update the pattern type annotation to `{}`",
                            layout.display_name,
                            self.registry.display_type(found)
                        )],
                    ));
                }
            }
            layout
        };

        let binding_map = self.validate_struct_field_pats(
            &FieldPatCheckCtx {
                owner_display: &s_layout.display_name,
                declared: &s_layout.fields,
                has_rest,
                rest_span,
                is_borrowed,
                pat_span: sp,
            },
            pats,
        );

        let mut saved_vars = Vec::new();
        for (f_idx, bind_name) in &binding_map {
            if bind_name != "_" {
                let prev = self
                    .vars
                    .insert(bind_name.clone(), Some(s_layout.fields[*f_idx].surface_ty.clone()));
                saved_vars.push((bind_name.clone(), prev));
            }
        }
        let (body_ty, body_e) = self.lower_expr(body);
        for (name, prev) in saved_vars.into_iter().rev() {
            restore_map(&mut self.vars, &name, prev);
        }

        let lowered = match scrut_lowered.2 {
            LoweredScrutinee::Val(val_e) => self.emit_unpack_fields_owned(
                val_e,
                &s_layout.fields,
                &s_layout.live_fields,
                &binding_map,
                body_e,
                sp,
            ),
            LoweredScrutinee::Lens(lens_e) => self.emit_unpack_fields_lens(
                lens_e,
                &UnpackLensSpec {
                    fields: &s_layout.fields,
                    live_fields: &s_layout.live_fields,
                    bind_map: &binding_map,
                    body_ty: body_ty.as_ref(),
                    sp,
                },
                body_e,
            ),
        };

        (body_ty, lowered)
    }

    fn validate_struct_field_pats(
        &mut self,
        check: &FieldPatCheckCtx<'_>,
        pats: &[SurfaceFieldPat],
    ) -> BTreeMap<usize, String> {
        let owner_display = check.owner_display;
        let declared = check.declared;
        let has_rest = check.has_rest;
        let rest_span = check.rest_span;
        let is_borrowed = check.is_borrowed;
        let pat_span = check.pat_span;
        let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
        let mut binding_by_field: BTreeMap<usize, String> = BTreeMap::new();

        for fp in pats {
            if let Some(first_sp) = seen.get(fp.field_name.as_str()) {
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_DUPLICATE_FIELD,
                        fp.field_span.clone(),
                        format!(
                            "Duplicate field `{}` in `{owner_display}` pattern (first matched at `{first_sp}`).",
                            fp.field_name
                        ),
                    )
                    .with_repair(format!(
                        "Remove the duplicate `{}` entry from the `{owner_display}` pattern",
                        fp.field_name
                    ))
                    .with_blind_spot(DUPLICATE_FIELD_BLIND_SPOT),
                );
                continue;
            }
            seen.insert(fp.field_name.as_str(), fp.field_span.clone());

            let Some((f_idx, f_layout)) = declared
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == fp.field_name)
            else {
                let avail = format_field_list(declared);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_UNKNOWN_FIELD,
                        fp.field_span.clone(),
                        format!(
                            "`{owner_display}` has no field named `{}` (available fields: {avail}).",
                            fp.field_name
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{}` with an existing field of `{owner_display}` ({avail})",
                        fp.field_name
                    ))
                    .with_blind_spot(UNKNOWN_FIELD_BLIND_SPOT),
                );
                continue;
            };

            if !is_borrowed && fp.binding == "_" && !f_layout.is_unrestricted {
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_LINEAR_FIELD_DROP,
                        fp.binding_span.clone(),
                        format!(
                            "Owned pattern `{}: _` on `{owner_display}` would silently drop linear field `{}: {}`.",
                            f_layout.name,
                            f_layout.name,
                            self.registry.display_type(&f_layout.surface_ty)
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Bind linear field `{}` to a named variable and consume or return it",
                            f_layout.name
                        ),
                        "destructure via a borrowed flow lens `~u` so `_` leaves linear fields untouched in place".to_string(),
                    ])
                    .with_blind_spot(LINEAR_FIELD_DROP_BLIND_SPOT),
                );
            }

            binding_by_field.insert(f_idx, fp.binding.clone());
        }

        let missing: Vec<&FieldLayout> = declared
            .iter()
            .filter(|f| !seen.contains_key(f.name.as_str()))
            .collect();

        if !has_rest && !missing.is_empty() {
            let missing_str = missing
                .iter()
                .map(|f| format!("`{}`", f.name))
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(
                Diagnostic::new(
                    E_ADT_FIELD_MISMATCH,
                    pat_span.clone(),
                    format!(
                        "`{owner_display}` pattern does not cover field(s): {missing_str} (and has no `..`)."
                    ),
                )
                .with_repairs([
                    format!("Bind all missing field(s): {missing_str}"),
                    "add trailing `..` to ignore remaining unrestricted fields (or preserve fields in borrowed `~u` mode)".to_string(),
                ])
                .with_blind_spot(FIELD_MISMATCH_BLIND_SPOT),
            );
        } else if has_rest && !is_borrowed {
            let dropped_linear: Vec<String> = missing
                .iter()
                .filter(|f| !f.is_unrestricted)
                .map(|f| format!("`{}: {}`", f.name, self.registry.display_type(&f.surface_ty)))
                .collect();
            if !dropped_linear.is_empty() {
                let err_sp = rest_span.unwrap_or(pat_span);
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_LINEAR_FIELD_DROP,
                        err_sp.clone(),
                        format!(
                            "Owned pattern `..` on `{owner_display}` would silently drop linear field(s): {}.",
                            dropped_linear.join(", ")
                        ),
                    )
                    .with_repairs([
                        "Bind every linear field explicitly instead of omitting them with `..`".to_string(),
                        "use borrowed destructuring `= ~u` so `..` leaves omitted linear fields untouched in place".to_string(),
                    ])
                    .with_blind_spot(LINEAR_FIELD_DROP_BLIND_SPOT),
                );
            }
        }

        binding_by_field
    }

    // ------------------------------------------------------------------------
    // Exhaustive `match` Validation & Lowering (`CaseSum` / `CaseSumLens`)
    // ------------------------------------------------------------------------

    fn lower_match(
        &mut self,
        scrutinee: &SurfaceScrutinee,
        arms: &[SurfaceMatchArm],
        sp: &Span,
    ) -> (Option<SurfaceType>, Expr) {
        let is_borrowed = matches!(scrutinee, SurfaceScrutinee::Lens(_));
        let (scrut_ty, scrut_span, scrut_lowered) = match scrutinee {
            SurfaceScrutinee::Val(e) => {
                let (ty, le) = self.lower_expr(e);
                (ty, e.span.clone(), LoweredScrutinee::Val(le))
            }
            SurfaceScrutinee::Lens(l) => {
                let (ty, ll) = self.lower_lens(l);
                (ty, l.span.clone(), LoweredScrutinee::Lens(ll))
            }
        };

        let Some(ref st) = scrut_ty else {
            for arm in arms {
                let _ = self.lower_expr(&arm.body);
            }
            return (None, Expr::unit(sp.clone()));
        };

        let Some(e_layout) = self.resolve_enum_from_type(st) else {
            for arm in arms {
                let _ = self.lower_expr(&arm.body);
            }
            self.diags.push(make_type_mismatch_diag(
                &scrut_span,
                format!(
                    "`match` scrutinee must be a declared `enum` type, found `{}`.",
                    self.registry.display_type(st)
                ),
                vec!["Match on an `enum` value/lens, or use `case` for binary `A + B` sums / `Maybe(T)`".to_string()],
            ));
            return (None, Expr::unit(sp.clone()));
        };

        let n = e_layout.variants.len();
        let mut covered: Vec<Option<(usize, BTreeMap<usize, String>)>> = vec![None; n];
        let mut first_arm_span: Vec<Option<Span>> = vec![None; n];
        let mut wildcard_seen: Option<(usize, Span)> = None;

        for (arm_idx, arm) in arms.iter().enumerate() {
            if let Some((_, ref wc_span)) = wildcard_seen {
                let pat_desc = match &arm.pat.kind {
                    SurfaceMatchPatKind::Wildcard => "_".to_string(),
                    SurfaceMatchPatKind::Variant {
                        enum_name,
                        variant_name,
                        ..
                    } => {
                        let disp = self.registry.template_display_name(enum_name);
                        format!("{disp}::{variant_name}")
                    }
                };
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_REDUNDANT_ARM,
                        arm.pat.span.clone(),
                        format!(
                            "Redundant `match` arm `{pat_desc}`: wildcard `_` at `{wc_span}` already covers all remaining variants of `{}`.",
                            e_layout.display_name
                        ),
                    )
                    .with_repairs([
                        format!("Remove the unreachable `{pat_desc}` arm"),
                        format!("move `{pat_desc} => ...` above the trailing wildcard `_ => ...`"),
                    ])
                    .with_blind_spot(REDUNDANT_ARM_BLIND_SPOT),
                );
                continue;
            }

            match &arm.pat.kind {
                SurfaceMatchPatKind::Wildcard => {
                    let any_uncovered = covered.iter().any(Option::is_none);
                    if !any_uncovered {
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_REDUNDANT_ARM,
                                arm.pat.span.clone(),
                                format!(
                                    "Redundant wildcard arm `_`: all variants of `{}` are already covered by earlier arms.",
                                    e_layout.display_name
                                ),
                            )
                            .with_repair("Remove the unreachable `_ => ...` arm")
                            .with_blind_spot(REDUNDANT_ARM_BLIND_SPOT),
                        );
                        continue;
                    }
                    wildcard_seen = Some((arm_idx, arm.pat.span.clone()));
                    let mut dropped_linear_variants = Vec::new();
                    for (v_idx, v_layout) in e_layout.variants.iter().enumerate() {
                        if covered[v_idx].is_none() {
                            if !is_borrowed && !v_layout.is_unrestricted {
                                dropped_linear_variants.push(format!(
                                    "`{}::{}`",
                                    e_layout.display_name, v_layout.name
                                ));
                            }
                            covered[v_idx] = Some((arm_idx, BTreeMap::new()));
                            first_arm_span[v_idx] = Some(arm.pat.span.clone());
                        }
                    }
                    if !dropped_linear_variants.is_empty() {
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_LINEAR_FIELD_DROP,
                                arm.pat.span.clone(),
                                format!(
                                    "Owned wildcard `_` on linear enum `{}` would silently drop linear variant payload(s): {}.",
                                    e_layout.display_name,
                                    dropped_linear_variants.join(", ")
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Match each linear variant explicitly and consume its linear payload(s): {}",
                                    dropped_linear_variants.join(", ")
                                ),
                                "match over a borrowed flow lens `match ~m { ... }` so `_` leaves untouched variants in place".to_string(),
                            ])
                            .with_blind_spot(LINEAR_FIELD_DROP_BLIND_SPOT),
                        );
                    }
                }
                SurfaceMatchPatKind::Variant {
                    enum_name,
                    enum_span,
                    type_args,
                    variant_name,
                    variant_span,
                    payload,
                } => {
                    let Some(pat_tmpl) = self.registry.templates.get(enum_name).cloned() else {
                        self.emit_unknown_adt(enum_name, enum_span, "enum");
                        continue;
                    };
                    if !pat_tmpl.is_enum() {
                        self.emit_unknown_adt(enum_name, enum_span, "enum");
                        continue;
                    }
                    if !type_args.is_empty() {
                        let mut args_ok = true;
                        for ta in type_args {
                            if !self.prepare_surface_type(ta) {
                                args_ok = false;
                            }
                        }
                        if type_args.len() != pat_tmpl.type_params().len() {
                            let args_str = type_args
                                .iter()
                                .map(|a| self.registry.display_type(a))
                                .collect::<Vec<_>>()
                                .join(", ");
                            let written = format!("{}({args_str})", pat_tmpl.display_name());
                            self.diags.push(make_adt_arity_diag(
                                &pat_tmpl,
                                type_args.len(),
                                &written,
                                enum_span,
                            ));
                            continue;
                        }
                        if !args_ok {
                            continue;
                        }
                        let Some(pat_mk) = self.registry.ensure_mono_for_site(
                            enum_name,
                            type_args,
                            enum_span,
                            self.diags,
                        ) else {
                            continue;
                        };
                        if pat_mk != e_layout.mono_key {
                            let pat_disp = self.registry.display_mono_key(&pat_mk);
                            self.diags.push(make_type_mismatch_diag(
                                &arm.pat.span,
                                format!(
                                    "`match` arm pattern uses enum `{pat_disp}`, but scrutinee has nominal enum type `{}`.",
                                    e_layout.display_name
                                ),
                                vec![format!(
                                    "Match variants of `{}` instead of `{pat_disp}`",
                                    e_layout.display_name
                                )],
                            ));
                            continue;
                        }
                    } else if enum_name != &e_layout.canon_name {
                        let pat_disp = pat_tmpl.display_name();
                        self.diags.push(make_type_mismatch_diag(
                            &arm.pat.span,
                            format!(
                                "`match` arm pattern uses enum `{pat_disp}`, but scrutinee has nominal enum type `{}`.",
                                e_layout.display_name
                            ),
                            vec![format!(
                                "Match variants of `{}` instead of `{pat_disp}`",
                                e_layout.display_name
                            )],
                        ));
                        continue;
                    }
                    let Some((v_idx, v_layout)) = e_layout
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, v)| v.name == *variant_name)
                    else {
                        let avail = e_layout
                            .variants
                            .iter()
                            .map(|v| format!("`{}`", v.name))
                            .collect::<Vec<_>>()
                            .join(", ");
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_UNKNOWN_VARIANT,
                                variant_span.clone(),
                                format!(
                                    "Enum `{}` has no variant named `{variant_name}` (available variants: {avail}).",
                                    e_layout.display_name
                                ),
                            )
                            .with_repair(format!(
                                "Replace `{variant_name}` with a declared variant of `{}` ({avail})",
                                e_layout.display_name
                            ))
                            .with_blind_spot(UNKNOWN_VARIANT_BLIND_SPOT),
                        );
                        continue;
                    };

                    if let Some(prev_sp) = &first_arm_span[v_idx] {
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_REDUNDANT_ARM,
                                arm.pat.span.clone(),
                                format!(
                                    "Redundant `match` arm `{}::{variant_name}`: already matched at `{prev_sp}`.",
                                    e_layout.display_name
                                ),
                            )
                            .with_repair(format!(
                                "Remove the duplicate `{}::{variant_name}` arm",
                                e_layout.display_name
                            ))
                            .with_blind_spot(REDUNDANT_ARM_BLIND_SPOT),
                        );
                        continue;
                    }

                    let qual_name = format!("{}::{}", e_layout.display_name, v_layout.name);
                    let binding_map = match (v_layout.kind, payload.as_ref()) {
                        (VariantKind::Unit, SurfaceMatchPatPayload::Unit) => BTreeMap::new(),
                        (VariantKind::Tuple, SurfaceMatchPatPayload::Tuple(binds)) => {
                            if binds.len() != v_layout.fields.len() {
                                let stub_binds = (0..v_layout.fields.len())
                                    .map(|i| format!("v{i}"))
                                    .collect::<Vec<_>>()
                                    .join(", ");
                                self.diags.push(
                                    Diagnostic::new(
                                        E_ADT_ARITY_MISMATCH,
                                        arm.pat.span.clone(),
                                        format!(
                                            "Variant `{qual_name}` declares {} payload field(s), but pattern binds {}.",
                                            v_layout.fields.len(),
                                            binds.len()
                                        ),
                                    )
                                    .with_repair(format!(
                                        "Bind exactly {} payload field(s) in `{qual_name}({stub_binds})` (use `_` to ignore an `Unrestricted` field)",
                                        v_layout.fields.len()
                                    ))
                                    .with_blind_spot(ARITY_MISMATCH_BLIND_SPOT),
                                );
                                BTreeMap::new()
                            } else {
                                let mut map = BTreeMap::new();
                                for (i, ((b_name, b_span), f_layout)) in
                                    binds.iter().zip(v_layout.fields.iter()).enumerate()
                                {
                                    if !is_borrowed && b_name == "_" && !f_layout.is_unrestricted {
                                        self.diags.push(
                                            Diagnostic::new(
                                                E_ADT_LINEAR_FIELD_DROP,
                                                b_span.clone(),
                                                format!(
                                                    "Owned pattern `_` in `{qual_name}` would silently drop linear payload field #{} (`{}`).",
                                                    i + 1,
                                                    self.registry.display_type(&f_layout.surface_ty)
                                                ),
                                            )
                                            .with_repairs([
                                                "Bind the linear payload to a named variable and consume or return it".to_string(),
                                                "match on a borrowed lens `~u` so `_` leaves the payload untouched in place".to_string(),
                                            ])
                                            .with_blind_spot(LINEAR_FIELD_DROP_BLIND_SPOT),
                                        );
                                    }
                                    map.insert(i, b_name.clone());
                                }
                                map
                            }
                        }
                        (
                            VariantKind::Struct,
                            SurfaceMatchPatPayload::Struct {
                                fields,
                                has_rest,
                                rest_span,
                            },
                        ) => self.validate_struct_field_pats(
                            &FieldPatCheckCtx {
                                owner_display: &qual_name,
                                declared: &v_layout.fields,
                                has_rest: *has_rest,
                                rest_span: rest_span.as_ref(),
                                is_borrowed,
                                pat_span: &arm.pat.span,
                            },
                            fields,
                        ),
                        _ => {
                            self.diags.push(
                                Diagnostic::new(
                                    E_ADT_FIELD_MISMATCH,
                                    arm.pat.span.clone(),
                                    format!(
                                        "Variant `{qual_name}` pattern form mismatch: declared as {}, matched as {}.",
                                        variant_kind_desc(v_layout.kind),
                                        match_pat_payload_desc(payload)
                                    ),
                                )
                                .with_repair(format!(
                                    "Match `{qual_name}` using `{}`",
                                    variant_stub(&e_layout.template_display_name, v_layout)
                                ))
                                .with_blind_spot(FIELD_MISMATCH_BLIND_SPOT),
                            );
                            BTreeMap::new()
                        }
                    };

                    covered[v_idx] = Some((arm_idx, binding_map));
                    first_arm_span[v_idx] = Some(arm.pat.span.clone());
                }
            }
        }

        let missing: Vec<&VariantLayout> = e_layout
            .variants
            .iter()
            .enumerate()
            .filter(|(i, _)| covered[*i].is_none())
            .map(|(_, v)| v)
            .collect();
        if !missing.is_empty() {
            let missing_names = missing
                .iter()
                .map(|v| format!("`{}::{}`", e_layout.display_name, v.name))
                .collect::<Vec<_>>()
                .join(", ");
            let stubs = missing
                .iter()
                .map(|v| format!("`{} => ...`", variant_stub(&e_layout.template_display_name, v)))
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(
                Diagnostic::new(
                    E_ADT_NONEXHAUSTIVE_MATCH,
                    sp.clone(),
                    format!(
                        "Non-exhaustive `match` on enum `{}`: missing variant(s): {missing_names}.",
                        e_layout.display_name
                    ),
                )
                .with_repairs([
                    format!("Add explicit arm(s) for missing variant(s): {stubs}"),
                    "add a trailing wildcard arm `_ => ...` (valid only when all remaining variants are `Unrestricted` or in borrowed `match ~u` mode)".to_string(),
                ])
                .with_blind_spot(NONEXHAUSTIVE_BLIND_SPOT),
            );
            return (None, Expr::unit(sp.clone()));
        }

        // Elaborate each variant's covered arm body & check nominal result type agreement:
        let saved_vars = self.vars.clone();
        let mut arm_result_ty: Option<SurfaceType> = None;
        let mut lowered_variant_arms: Vec<LoweredVariantArm> = Vec::with_capacity(n);

        for (v_idx, v_layout) in e_layout.variants.iter().enumerate() {
            let (arm_idx, bind_map) = covered[v_idx].clone().expect("exhaustive");
            let arm = &arms[arm_idx];
            let is_wildcard = matches!(arm.pat.kind, SurfaceMatchPatKind::Wildcard);
            self.vars = saved_vars.clone();
            for (f_idx, bind_name) in &bind_map {
                if bind_name != "_" {
                    self.vars.insert(
                        bind_name.clone(),
                        Some(v_layout.fields[*f_idx].surface_ty.clone()),
                    );
                }
            }
            let (b_ty, b_expr) = self.lower_expr(&arm.body);
            if let (Some(expected), Some(found)) = (&arm_result_ty, &b_ty) {
                if !found.eq_ignore_span(expected) {
                    self.diags.push(make_type_mismatch_diag(
                        &arm.body.span,
                        format!(
                            "`match` arm for `{}::{}` returns `{}`, but earlier arm(s) return `{}`.",
                            e_layout.display_name,
                            v_layout.name,
                            self.registry.display_type(found),
                            self.registry.display_type(expected)
                        ),
                        vec![format!(
                            "Make all `match` arms return `{}`",
                            self.registry.display_type(expected)
                        )],
                    ));
                }
            } else if arm_result_ty.is_none() {
                arm_result_ty = b_ty.clone();
            }
            lowered_variant_arms.push(LoweredVariantArm {
                is_wildcard,
                bind_map,
                body_ty: b_ty,
                body: b_expr,
            });
        }
        self.vars = saved_vars;

        // Emit single-variant direct unpack or multi-variant right-nested `CaseSum`/`CaseSumLens`:
        let lowered = match scrut_lowered {
            LoweredScrutinee::Val(val_e) => {
                if n == 1 {
                    let arm0 = lowered_variant_arms.remove(0);
                    let v0 = &e_layout.variants[0];
                    self.emit_unpack_fields_owned(
                        val_e,
                        &v0.fields,
                        &v0.live_fields,
                        &arm0.bind_map,
                        arm0.body,
                        sp,
                    )
                } else {
                    self.build_case_sum_owned_cascade(
                        0,
                        val_e,
                        &e_layout.variants,
                        &mut lowered_variant_arms,
                        sp,
                    )
                }
            }
            LoweredScrutinee::Lens(lens_e) => {
                if n == 1 {
                    let arm0 = lowered_variant_arms.remove(0);
                    let v0 = &e_layout.variants[0];
                    self.emit_unpack_fields_lens(
                        lens_e,
                        &UnpackLensSpec {
                            fields: &v0.fields,
                            live_fields: &v0.live_fields,
                            bind_map: &arm0.bind_map,
                            body_ty: arm0.body_ty.as_ref(),
                            sp,
                        },
                        arm0.body,
                    )
                } else {
                    self.build_case_sum_lens_cascade(
                        0,
                        lens_e,
                        &e_layout.variants,
                        &mut lowered_variant_arms,
                        sp,
                    )
                }
            }
        };

        (arm_result_ty, lowered)
    }

    fn build_case_sum_owned_cascade(
        &mut self,
        k: usize,
        scrut_expr: Expr,
        variants: &[VariantLayout],
        arms: &mut [LoweredVariantArm],
        sp: &Span,
    ) -> Expr {
        let n = variants.len();
        let (l_var, l_br) = self.build_owned_variant_arm(k, &variants[k], &mut arms[k], sp);

        if k == n - 2 {
            let (r_var, r_br) =
                self.build_owned_variant_arm(n - 1, &variants[n - 1], &mut arms[n - 1], sp);
            Expr::case_sum(scrut_expr, l_var, l_br, r_var, r_br, sp.clone())
        } else {
            let tail_var = self.fresh("__match_tail");
            let r_br = self.build_case_sum_owned_cascade(
                k + 1,
                Expr::var(tail_var.clone(), sp.clone()),
                variants,
                arms,
                sp,
            );
            Expr::case_sum(scrut_expr, l_var, l_br, tail_var, r_br, sp.clone())
        }
    }

    fn build_owned_variant_arm(
        &mut self,
        _idx: usize,
        v_layout: &VariantLayout,
        arm: &mut LoweredVariantArm,
        sp: &Span,
    ) -> (String, Expr) {
        let body_e = std::mem::replace(&mut arm.body, Expr::unit(sp.clone()));
        if arm.is_wildcard || v_layout.live_fields.is_empty() {
            let mut acc = body_e;
            // Bind any named unit-typed pattern variables to `()`:
            for (f_idx, f) in v_layout.fields.iter().enumerate().rev() {
                if f.live_idx.is_none() {
                    if let Some(b_name) = arm.bind_map.get(&f_idx) {
                        if b_name != "_" {
                            acc = Expr::let_in(b_name.clone(), Expr::unit(sp.clone()), acc, sp.clone());
                        }
                    }
                }
            }
            ("_".to_string(), acc)
        } else {
            let payload_var = self.fresh("__match_v");
            let unpacked = self.emit_unpack_fields_owned(
                Expr::var(payload_var.clone(), sp.clone()),
                &v_layout.fields,
                &v_layout.live_fields,
                &arm.bind_map,
                body_e,
                sp,
            );
            (payload_var, unpacked)
        }
    }

    fn build_case_sum_lens_cascade(
        &mut self,
        k: usize,
        scrut_lens: LensExpr,
        variants: &[VariantLayout],
        arms: &mut [LoweredVariantArm],
        sp: &Span,
    ) -> Expr {
        let n = variants.len();
        let (l_var, l_br) = self.build_lens_variant_arm(&variants[k], &mut arms[k], sp);

        if k == n - 2 {
            let (r_var, r_br) =
                self.build_lens_variant_arm(&variants[n - 1], &mut arms[n - 1], sp);
            Expr::case_sum_lens(scrut_lens, l_var, l_br, r_var, r_br, sp.clone())
        } else {
            let tail_var = self.fresh("__match_tail");
            let r_br = self.build_case_sum_lens_cascade(
                k + 1,
                LensExpr::var(tail_var.clone(), sp.clone()),
                variants,
                arms,
                sp,
            );
            Expr::case_sum_lens(scrut_lens, l_var, l_br, tail_var, r_br, sp.clone())
        }
    }

    fn build_lens_variant_arm(
        &mut self,
        v_layout: &VariantLayout,
        arm: &mut LoweredVariantArm,
        sp: &Span,
    ) -> (String, Expr) {
        let body_e = std::mem::replace(&mut arm.body, Expr::unit(sp.clone()));

        if arm.is_wildcard || v_layout.live_fields.is_empty() {
            // Always use a fresh named focus variable (never `_`) so `laminar-flow` repacks untouched variants intact!
            let focus_var = self.fresh("__match_v");
            let mut acc = body_e;
            for (f_idx, f) in v_layout.fields.iter().enumerate().rev() {
                if f.live_idx.is_none() {
                    if let Some(b_name) = arm.bind_map.get(&f_idx) {
                        if b_name != "_" {
                            acc = Expr::let_in(b_name.clone(), Expr::unit(sp.clone()), acc, sp.clone());
                        }
                    }
                }
            }
            (focus_var, acc)
        } else if v_layout.live_fields.len() == 1 {
            // Single live field: bind directly as the `CaseSumLens` named focus variable!
            let live_f_idx = v_layout.live_fields[0];
            let focus_var = arm
                .bind_map
                .get(&live_f_idx)
                .filter(|b| b.as_str() != "_")
                .cloned()
                .unwrap_or_else(|| self.fresh("__match_v"));
            let mut acc = body_e;
            for (f_idx, f) in v_layout.fields.iter().enumerate().rev() {
                if f.live_idx.is_none() {
                    if let Some(b_name) = arm.bind_map.get(&f_idx) {
                        if b_name != "_" {
                            acc = Expr::let_in(b_name.clone(), Expr::unit(sp.clone()), acc, sp.clone());
                        }
                    }
                }
            }
            (focus_var, acc)
        } else {
            let payload_var = self.fresh("__match_v");
            let unpacked = self.emit_unpack_fields_lens(
                LensExpr::var(payload_var.clone(), sp.clone()),
                &UnpackLensSpec {
                    fields: &v_layout.fields,
                    live_fields: &v_layout.live_fields,
                    bind_map: &arm.bind_map,
                    body_ty: arm.body_ty.as_ref(),
                    sp,
                },
                body_e,
            );
            (payload_var, unpacked)
        }
    }

    // ------------------------------------------------------------------------
    // Field Unpacking Helpers (Owned & Borrowed Lens)
    // ------------------------------------------------------------------------

    fn emit_unpack_fields_owned(
        &mut self,
        scrut_expr: Expr,
        fields: &[FieldLayout],
        live_fields: &[usize],
        bind_map: &BTreeMap<usize, String>,
        mut body: Expr,
        sp: &Span,
    ) -> Expr {
        // Bind any named unit-erased fields to `()` inside `body`:
        for (f_idx, f) in fields.iter().enumerate().rev() {
            if f.live_idx.is_none() {
                if let Some(b_name) = bind_map.get(&f_idx) {
                    if b_name != "_" {
                        body = Expr::let_in(b_name.clone(), Expr::unit(sp.clone()), body, sp.clone());
                    }
                }
            }
        }

        let m = live_fields.len();
        if m == 0 {
            return Expr::let_in("_", scrut_expr, body, sp.clone());
        }
        if m == 1 {
            let bind_name = bind_map
                .get(&live_fields[0])
                .cloned()
                .unwrap_or_else(|| "_".to_string());
            return Expr::let_in(bind_name, scrut_expr, body, sp.clone());
        }

        let bind_names: Vec<String> = live_fields
            .iter()
            .map(|f_idx| {
                bind_map
                    .get(f_idx)
                    .cloned()
                    .unwrap_or_else(|| "_".to_string())
            })
            .collect();
        self.unpack_live_owned_spine(scrut_expr, &bind_names, body, sp)
    }

    fn unpack_live_owned_spine(
        &mut self,
        scrut: Expr,
        bind_names: &[String],
        body: Expr,
        sp: &Span,
    ) -> Expr {
        debug_assert!(bind_names.len() >= 2);
        if bind_names.len() == 2 {
            return Expr::let_pair(
                bind_names[0].clone(),
                bind_names[1].clone(),
                scrut,
                body,
                sp.clone(),
            );
        }
        let tail_var = self.fresh("__adt_t");
        let rest = self.unpack_live_owned_spine(
            Expr::var(tail_var.clone(), sp.clone()),
            &bind_names[1..],
            body,
            sp,
        );
        Expr::let_pair(bind_names[0].clone(), tail_var, scrut, rest, sp.clone())
    }

    fn emit_unpack_fields_lens(
        &mut self,
        scrut_lens: LensExpr,
        spec: &UnpackLensSpec<'_>,
        mut body: Expr,
    ) -> Expr {
        let fields = spec.fields;
        let live_fields = spec.live_fields;
        let bind_map = spec.bind_map;
        let body_ty = spec.body_ty;
        let sp = spec.sp;
        // Bind any named unit-erased fields to `()` inside `body`:
        for (f_idx, f) in fields.iter().enumerate().rev() {
            if f.live_idx.is_none() {
                if let Some(b_name) = bind_map.get(&f_idx) {
                    if b_name != "_" {
                        body = Expr::let_in(b_name.clone(), Expr::unit(sp.clone()), body, sp.clone());
                    }
                }
            }
        }

        let m = live_fields.len();
        if m == 0 {
            return body;
        }

        if m == 1 {
            let live_f = &fields[live_fields[0]];
            let Some(bind_name) = bind_map.get(&live_fields[0]).filter(|b| b.as_str() != "_")
            else {
                return body;
            };

            match &scrut_lens.kind {
                LensExprKind::Var(x) => {
                    if x != bind_name {
                        let mut free = BTreeSet::new();
                        collect_free_vars_expr(&body, &BTreeSet::new(), &mut free);
                        if free.contains(x) {
                            self.diags.push(
                                Diagnostic::new(
                                    "E-FLOW-LOCKED-BY-LENS",
                                    sp.clone(),
                                    format!(
                                        "Variable `{x}` is locked by borrowed struct destructuring `~{x}` and cannot be accessed directly inside its body."
                                    ),
                                )
                                .with_repair(format!(
                                    "Access the borrowed field through `{bind_name}` / `~{bind_name}` instead of `{x}`"
                                )),
                            );
                            return body;
                        }
                        rename_free_var_expr(&mut body, bind_name, x, &BTreeSet::new());
                    }
                    return body;
                }
                _ => {
                    // Compound lens single-field borrow (`specs/015` §4.2 step 4):
                    // lift `body` into private helper `proc __adt_borrow_<k>(v: U_0 / U_0, <captured>) -> Ret`.
                    return self.lift_single_field_compound_borrow(
                        scrut_lens,
                        bind_name,
                        &live_f.erased_ty,
                        body,
                        body_ty,
                        sp,
                    );
                }
            }
        }

        let bind_names: Vec<String> = live_fields
            .iter()
            .map(|f_idx| match bind_map.get(f_idx) {
                Some(b) if b != "_" => b.clone(),
                _ => self.fresh("__adt_ign"),
            })
            .collect();
        self.unpack_live_lens_spine(scrut_lens, &bind_names, body, sp)
    }

    fn unpack_live_lens_spine(
        &mut self,
        scrut_lens: LensExpr,
        bind_names: &[String],
        body: Expr,
        sp: &Span,
    ) -> Expr {
        debug_assert!(bind_names.len() >= 2);
        if bind_names.len() == 2 {
            return Expr::let_pair_lens(
                bind_names[0].clone(),
                bind_names[1].clone(),
                scrut_lens,
                body,
                sp.clone(),
            );
        }
        let tail_var = self.fresh("__adt_t");
        let rest = self.unpack_live_lens_spine(
            LensExpr::var(tail_var.clone(), sp.clone()),
            &bind_names[1..],
            body,
            sp,
        );
        Expr::let_pair_lens(bind_names[0].clone(), tail_var, scrut_lens, rest, sp.clone())
    }

    fn lift_single_field_compound_borrow(
        &mut self,
        scrut_lens: LensExpr,
        bind_name: &str,
        field_erased_ty: &PlainType,
        body: Expr,
        body_ty: Option<&SurfaceType>,
        sp: &Span,
    ) -> Expr {
        let mut free_val = BTreeSet::new();
        let mut free_lens = BTreeSet::new();
        let mut bound = BTreeSet::new();
        bound.insert(bind_name.to_string());
        collect_free_val_and_lens_vars(&body, &bound, &mut free_val, &mut free_lens);

        let helper_name = self.fresh("__adt_borrow");
        let mut helper_params = vec![ProcParam::borrow(
            bind_name.to_string(),
            field_erased_ty.clone(),
            sp.clone(),
        )];
        let mut call_args = vec![CallArg::Lens(scrut_lens)];

        let mut all_free: BTreeSet<String> = free_val.union(&free_lens).cloned().collect();
        all_free.remove(bind_name);
        for fv in all_free {
            let Some(Some(surf_ty)) = self.vars.get(&fv) else {
                continue;
            };
            let erased_ty = self.registry.erase_type(surf_ty);
            if free_lens.contains(&fv) {
                helper_params.push(ProcParam::borrow(fv.clone(), erased_ty, sp.clone()));
                call_args.push(CallArg::Lens(LensExpr::var(fv, sp.clone())));
            } else {
                helper_params.push(ProcParam::value(fv.clone(), erased_ty, sp.clone()));
                call_args.push(CallArg::Val(Expr::var(fv, sp.clone())));
            }
        }

        let ret_erased = body_ty
            .map(|t| self.registry.erase_type(t))
            .unwrap_or_else(PlainType::unit);

        self.extra_procs.push(FlowProcDecl::plain(
            helper_name.clone(),
            helper_params,
            ret_erased,
            body,
            sp.clone(),
        ));

        Expr::call(helper_name, call_args, sp.clone())
    }
}

struct LoweredVariantArm {
    is_wildcard: bool,
    bind_map: BTreeMap<usize, String>,
    body_ty: Option<SurfaceType>,
    body: Expr,
}

struct LetStructInput<'a> {
    struct_name: &'a str,
    struct_span: &'a Span,
    type_args: &'a [SurfaceType],
    pats: &'a [SurfaceFieldPat],
    has_rest: bool,
    rest_span: Option<&'a Span>,
    scrutinee: &'a SurfaceScrutinee,
    body: &'a SurfaceExpr,
    sp: &'a Span,
}

struct EnumLitInput<'a> {
    enum_name: &'a str,
    enum_span: &'a Span,
    type_args: &'a [SurfaceType],
    variant_name: &'a str,
    variant_span: &'a Span,
    payload: &'a SurfaceVariantInit,
    sp: &'a Span,
}

struct FieldPatCheckCtx<'a> {
    owner_display: &'a str,
    declared: &'a [FieldLayout],
    has_rest: bool,
    rest_span: Option<&'a Span>,
    is_borrowed: bool,
    pat_span: &'a Span,
}

struct UnpackLensSpec<'a> {
    fields: &'a [FieldLayout],
    live_fields: &'a [usize],
    bind_map: &'a BTreeMap<usize, String>,
    body_ty: Option<&'a SurfaceType>,
    sp: &'a Span,
}

enum LoweredScrutinee {
    Val(Expr),
    Lens(LensExpr),
}

// ============================================================================
// Pure Utility Helpers
// ============================================================================

fn pack_value_exprs(exprs: Vec<Expr>, sp: &Span) -> Expr {
    if exprs.is_empty() {
        return Expr::unit(sp.clone());
    }
    let mut it = exprs.into_iter().rev();
    let mut acc = it.next().expect("non-empty");
    for e in it {
        acc = Expr::pair(e, acc, sp.clone());
    }
    acc
}

fn build_field_lens_proj(base: LensExpr, live_r: usize, m: usize, sp: &Span) -> LensExpr {
    if m <= 1 {
        return base;
    }
    let mut cur = base;
    for _ in 0..live_r {
        cur = LensExpr::snd(cur, sp.clone());
    }
    if live_r < m - 1 {
        LensExpr::fst(cur, sp.clone())
    } else {
        cur
    }
}

fn unpack_surface_sum(ty: Option<&SurfaceType>) -> (Option<SurfaceType>, Option<SurfaceType>) {
    let Some(t) = ty else {
        return (None, None);
    };
    let base = peel_shared(t);
    match &base.kind {
        SurfaceTypeKind::Sum(l, r) => (Some((**l).clone()), Some((**r).clone())),
        SurfaceTypeKind::Maybe(inner) => {
            (Some(SurfaceType::unit(base.span.clone())), Some((**inner).clone()))
        }
        _ => (None, None),
    }
}

fn call_arg_span(arg: &SurfaceCallArg) -> &Span {
    match arg {
        SurfaceCallArg::Val(e) => &e.span,
        SurfaceCallArg::Lens(l) => &l.span,
    }
}

fn restore_map<V>(map: &mut BTreeMap<String, V>, key: &str, saved: Option<V>) {
    match saved {
        Some(v) => {
            map.insert(key.to_string(), v);
        }
        None => {
            map.remove(key);
        }
    }
}

fn format_field_list(fields: &[FieldLayout]) -> String {
    if fields.is_empty() {
        "none".to_string()
    } else {
        fields
            .iter()
            .map(|f| format!("`{}`", f.name))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

fn variant_kind_desc(kind: VariantKind) -> &'static str {
    match kind {
        VariantKind::Unit => "unit variant",
        VariantKind::Tuple => "tuple variant `(...)`",
        VariantKind::Struct => "named-field variant `{ ... }`",
    }
}

fn variant_init_desc(init: &SurfaceVariantInit) -> &'static str {
    match init {
        SurfaceVariantInit::Unit => "unit syntax",
        SurfaceVariantInit::Tuple(_) => "tuple syntax `(...)`",
        SurfaceVariantInit::Struct(_) => "struct syntax `{ ... }`",
    }
}

fn match_pat_payload_desc(p: &SurfaceMatchPatPayload) -> &'static str {
    match p {
        SurfaceMatchPatPayload::Unit => "unit pattern",
        SurfaceMatchPatPayload::Tuple(_) => "tuple pattern `(...)`",
        SurfaceMatchPatPayload::Struct { .. } => "struct pattern `{ ... }`",
    }
}

fn variant_stub(enum_display: &str, v: &VariantLayout) -> String {
    match v.kind {
        VariantKind::Unit => format!("{enum_display}::{}", v.name),
        VariantKind::Tuple => {
            let vars = (0..v.fields.len())
                .map(|i| format!("v{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{enum_display}::{}({vars})", v.name)
        }
        VariantKind::Struct => {
            let fs = v
                .fields
                .iter()
                .map(|f| f.name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            format!("{enum_display}::{} {{ {fs} }}", v.name)
        }
    }
}

fn make_type_mismatch_diag(span: &Span, violation: String, repairs: Vec<String>) -> Diagnostic {
    Diagnostic::new(E_ADT_TYPE_MISMATCH, span.clone(), violation)
        .with_repairs(repairs)
        .with_blind_spot(TYPE_MISMATCH_BLIND_SPOT)
}

// ============================================================================
// Free-Variable Analysis & Alpha-Renaming for Single-Field Borrow Unpacking
// ============================================================================

fn collect_free_vars_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    let mut lens_out = BTreeSet::new();
    collect_free_val_and_lens_vars(expr, bound, out, &mut lens_out);
    out.extend(lens_out);
}

fn collect_free_val_and_lens_vars(
    expr: &Expr,
    bound: &BTreeSet<String>,
    val_out: &mut BTreeSet<String>,
    lens_out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Unit | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Bytes(_) => {}
        ExprKind::Var(name) => {
            if !bound.contains(name) {
                val_out.insert(name.clone());
            }
        }
        ExprKind::BinOp { lhs, rhs, .. } | ExprKind::Pair(lhs, rhs) => {
            collect_free_val_and_lens_vars(lhs, bound, val_out, lens_out);
            collect_free_val_and_lens_vars(rhs, bound, val_out, lens_out);
        }
        ExprKind::Assign { target, value } => {
            collect_free_val_and_lens_vars(value, bound, val_out, lens_out);
            collect_free_in_lens(target, bound, val_out, lens_out);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => collect_free_val_and_lens_vars(e, bound, val_out, lens_out),
                    CallArg::Lens(l) => collect_free_in_lens(l, bound, val_out, lens_out),
                }
            }
        }
        ExprKind::Let { name, value, body } => {
            collect_free_val_and_lens_vars(value, bound, val_out, lens_out);
            let mut next = bound.clone();
            if name != "_" {
                next.insert(name.clone());
            }
            collect_free_val_and_lens_vars(body, &next, val_out, lens_out);
        }
        ExprKind::LetPair {
            left,
            right,
            value,
            body,
        } => {
            collect_free_val_and_lens_vars(value, bound, val_out, lens_out);
            let mut next = bound.clone();
            if left != "_" {
                next.insert(left.clone());
            }
            if right != "_" {
                next.insert(right.clone());
            }
            collect_free_val_and_lens_vars(body, &next, val_out, lens_out);
        }
        ExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            collect_free_in_lens(scrutinee, bound, val_out, lens_out);
            let mut next = bound.clone();
            if left != "_" {
                next.insert(left.clone());
            }
            if right != "_" {
                next.insert(right.clone());
            }
            collect_free_val_and_lens_vars(body, &next, val_out, lens_out);
        }
        ExprKind::Inl { val, .. } | ExprKind::Inr { val, .. } | ExprKind::PromoteShared(val) => {
            collect_free_val_and_lens_vars(val, bound, val_out, lens_out);
        }
        ExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            collect_free_val_and_lens_vars(cond, bound, val_out, lens_out);
            collect_free_val_and_lens_vars(then_br, bound, val_out, lens_out);
            collect_free_val_and_lens_vars(else_br, bound, val_out, lens_out);
        }
        ExprKind::CaseSum {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            collect_free_val_and_lens_vars(scrutinee, bound, val_out, lens_out);
            let mut lb = bound.clone();
            if left_var != "_" {
                lb.insert(left_var.clone());
            }
            collect_free_val_and_lens_vars(left_br, &lb, val_out, lens_out);
            let mut rb = bound.clone();
            if right_var != "_" {
                rb.insert(right_var.clone());
            }
            collect_free_val_and_lens_vars(right_br, &rb, val_out, lens_out);
        }
        ExprKind::CaseSumLens {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            collect_free_in_lens(scrutinee, bound, val_out, lens_out);
            let mut lb = bound.clone();
            if left_var != "_" {
                lb.insert(left_var.clone());
            }
            collect_free_val_and_lens_vars(left_br, &lb, val_out, lens_out);
            let mut rb = bound.clone();
            if right_var != "_" {
                rb.insert(right_var.clone());
            }
            collect_free_val_and_lens_vars(right_br, &rb, val_out, lens_out);
        }
        ExprKind::Closure {
            param_name, body, ..
        } => {
            let mut next = bound.clone();
            next.insert(param_name.clone());
            collect_free_val_and_lens_vars(body, &next, val_out, lens_out);
        }
        ExprKind::ApplyClosure { func, arg } => {
            collect_free_val_and_lens_vars(func, bound, val_out, lens_out);
            match arg.as_ref() {
                CallArg::Val(e) => collect_free_val_and_lens_vars(e, bound, val_out, lens_out),
                CallArg::Lens(l) => collect_free_in_lens(l, bound, val_out, lens_out),
            }
        }
    }
}

fn collect_free_in_lens(
    lens: &LensExpr,
    bound: &BTreeSet<String>,
    val_out: &mut BTreeSet<String>,
    lens_out: &mut BTreeSet<String>,
) {
    match &lens.kind {
        LensExprKind::Var(name) => {
            if !bound.contains(name) {
                lens_out.insert(name.clone());
            }
        }
        LensExprKind::Fst(inner) | LensExprKind::Snd(inner) => {
            collect_free_in_lens(inner, bound, val_out, lens_out);
        }
        LensExprKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            collect_free_val_and_lens_vars(get_expr, bound, val_out, lens_out);
            let mut pb = bound.clone();
            pb.insert(put_var.clone());
            collect_free_val_and_lens_vars(put_body, &pb, val_out, lens_out);
        }
        LensExprKind::CallLens { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => collect_free_val_and_lens_vars(e, bound, val_out, lens_out),
                    CallArg::Lens(l) => collect_free_in_lens(l, bound, val_out, lens_out),
                }
            }
        }
        LensExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            collect_free_in_lens(scrutinee, bound, val_out, lens_out);
            let mut next = bound.clone();
            next.insert(left.clone());
            next.insert(right.clone());
            collect_free_in_lens(body, &next, val_out, lens_out);
        }
        LensExprKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            collect_free_val_and_lens_vars(cond, bound, val_out, lens_out);
            collect_free_in_lens(then_lens, bound, val_out, lens_out);
            collect_free_in_lens(else_lens, bound, val_out, lens_out);
        }
    }
}

fn rename_free_var_expr(expr: &mut Expr, from: &str, to: &str, bound: &BTreeSet<String>) {
    if bound.contains(from) {
        return;
    }
    match &mut expr.kind {
        ExprKind::Unit | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Bytes(_) => {}
        ExprKind::Var(name) => {
            if name == from {
                *name = to.to_string();
            }
        }
        ExprKind::BinOp { lhs, rhs, .. } | ExprKind::Pair(lhs, rhs) => {
            rename_free_var_expr(lhs, from, to, bound);
            rename_free_var_expr(rhs, from, to, bound);
        }
        ExprKind::Assign { target, value } => {
            rename_free_var_expr(value, from, to, bound);
            rename_free_var_lens(target, from, to, bound);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => rename_free_var_expr(e, from, to, bound),
                    CallArg::Lens(l) => rename_free_var_lens(l, from, to, bound),
                }
            }
        }
        ExprKind::Let { name, value, body } => {
            rename_free_var_expr(value, from, to, bound);
            let mut next = bound.clone();
            if name != "_" {
                next.insert(name.clone());
            }
            rename_free_var_expr(body, from, to, &next);
        }
        ExprKind::LetPair {
            left,
            right,
            value,
            body,
        } => {
            rename_free_var_expr(value, from, to, bound);
            let mut next = bound.clone();
            if left != "_" {
                next.insert(left.clone());
            }
            if right != "_" {
                next.insert(right.clone());
            }
            rename_free_var_expr(body, from, to, &next);
        }
        ExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            rename_free_var_lens(scrutinee, from, to, bound);
            let mut next = bound.clone();
            if left != "_" {
                next.insert(left.clone());
            }
            if right != "_" {
                next.insert(right.clone());
            }
            rename_free_var_expr(body, from, to, &next);
        }
        ExprKind::Inl { val, .. } | ExprKind::Inr { val, .. } | ExprKind::PromoteShared(val) => {
            rename_free_var_expr(val, from, to, bound);
        }
        ExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            rename_free_var_expr(cond, from, to, bound);
            rename_free_var_expr(then_br, from, to, bound);
            rename_free_var_expr(else_br, from, to, bound);
        }
        ExprKind::CaseSum {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            rename_free_var_expr(scrutinee, from, to, bound);
            let mut lb = bound.clone();
            if left_var != "_" {
                lb.insert(left_var.clone());
            }
            rename_free_var_expr(left_br, from, to, &lb);
            let mut rb = bound.clone();
            if right_var != "_" {
                rb.insert(right_var.clone());
            }
            rename_free_var_expr(right_br, from, to, &rb);
        }
        ExprKind::CaseSumLens {
            scrutinee,
            left_var,
            left_br,
            right_var,
            right_br,
        } => {
            rename_free_var_lens(scrutinee, from, to, bound);
            let mut lb = bound.clone();
            if left_var != "_" {
                lb.insert(left_var.clone());
            }
            rename_free_var_expr(left_br, from, to, &lb);
            let mut rb = bound.clone();
            if right_var != "_" {
                rb.insert(right_var.clone());
            }
            rename_free_var_expr(right_br, from, to, &rb);
        }
        ExprKind::Closure {
            param_name, body, ..
        } => {
            let mut next = bound.clone();
            next.insert(param_name.clone());
            rename_free_var_expr(body, from, to, &next);
        }
        ExprKind::ApplyClosure { func, arg } => {
            rename_free_var_expr(func, from, to, bound);
            match arg.as_mut() {
                CallArg::Val(e) => rename_free_var_expr(e, from, to, bound),
                CallArg::Lens(l) => rename_free_var_lens(l, from, to, bound),
            }
        }
    }
}

fn rename_free_var_lens(lens: &mut LensExpr, from: &str, to: &str, bound: &BTreeSet<String>) {
    if bound.contains(from) {
        return;
    }
    match &mut lens.kind {
        LensExprKind::Var(name) => {
            if name == from {
                *name = to.to_string();
            }
        }
        LensExprKind::Fst(inner) | LensExprKind::Snd(inner) => {
            rename_free_var_lens(inner, from, to, bound);
        }
        LensExprKind::LensLit {
            get_expr,
            put_var,
            put_body,
            ..
        } => {
            rename_free_var_expr(get_expr, from, to, bound);
            let mut pb = bound.clone();
            pb.insert(put_var.clone());
            rename_free_var_expr(put_body, from, to, &pb);
        }
        LensExprKind::CallLens { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => rename_free_var_expr(e, from, to, bound),
                    CallArg::Lens(l) => rename_free_var_lens(l, from, to, bound),
                }
            }
        }
        LensExprKind::LetPairLens {
            left,
            right,
            scrutinee,
            body,
        } => {
            rename_free_var_lens(scrutinee, from, to, bound);
            let mut next = bound.clone();
            next.insert(left.clone());
            next.insert(right.clone());
            rename_free_var_lens(body, from, to, &next);
        }
        LensExprKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            rename_free_var_expr(cond, from, to, bound);
            rename_free_var_lens(then_lens, from, to, bound);
            rename_free_var_lens(else_lens, from, to, bound);
        }
    }
}
