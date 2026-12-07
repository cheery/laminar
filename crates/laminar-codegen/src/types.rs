//! Ground `PlainType` validation, canonical ISO C99 type naming, and topological
//! post-order composite `typedef` emission (`specs/012-c99-codegen.md` §2).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use laminar_core::{Diagnostic, PlainType, ScalarType, Span};

use crate::E_CODEGEN_UNSUPPORTED;

/// Blind-spot description shared across `E-CODEGEN-UNSUPPORTED` diagnostics
/// (`specs/012-c99-codegen.md` §5.4).
pub const UNSUPPORTED_BLIND_SPOT: &str = "Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.";

/// Classification of the four unit-erased sum layouts (`specs/012-c99-codegen.md` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SumLayout {
    /// `1 + 1`: `{ int64_t tag; }`.
    BothUnit,
    /// `1 + B` (`B != 1`): `{ int64_t tag; <B> inr; }`.
    LeftUnit(PlainType),
    /// `A + 1` (`A != 1`): `{ int64_t tag; <A> inl; }`.
    RightUnit(PlainType),
    /// `A + B` (`A != 1 && B != 1`): `{ int64_t tag; union { <A> inl; <B> inr; } u; }`.
    General(PlainType, PlainType),
}

/// Canonical C99 representation classification of a validated non-unit `PlainType`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CTypeKind {
    Int,
    Bool,
    Buf,
    Bytes,
    Handle,
    Receipt,
    Tensor(PlainType, PlainType),
    Sum(SumLayout),
    List(PlainType),
    Zip(PlainType),
}

/// Extracts the element type `A` from a first-order list resource `List(A)`.
pub fn list_elem_type(ty: &PlainType) -> Option<PlainType> {
    match ty {
        PlainType::Resource(name) => {
            let inner = name.strip_prefix("List(")?.strip_suffix(')')?.trim();
            if inner.is_empty() {
                None
            } else {
                Some(parse_plain_type_expr(inner))
            }
        }
        _ => None,
    }
}

/// Constructs the canonical list resource type `List(elem)`.
pub fn list_type_of(elem: &PlainType) -> PlainType {
    PlainType::resource(format!("List({elem})"))
}

/// Extracts the focused element type `A` from a zipper resource (`ZipNth`, `ZipNth(A)`, `Zip(A)`).
pub fn zipper_elem_type(ty: &PlainType) -> Option<PlainType> {
    match ty {
        PlainType::Resource(name) if name == "ZipNth" => Some(PlainType::resource("Buf")),
        PlainType::Resource(name) => {
            let inner = name
                .strip_prefix("ZipNth(")
                .or_else(|| name.strip_prefix("Zip("))?
                .strip_suffix(')')?
                .trim();
            if inner.is_empty() {
                None
            } else {
                Some(parse_plain_type_expr(inner))
            }
        }
        _ => None,
    }
}

/// Returns `true` iff `ty` is `!Bytes` (`Shared(Resource("Bytes"))`).
pub fn is_frozen_bytes(ty: &PlainType) -> bool {
    matches!(ty, PlainType::Shared(inner) if matches!(inner.as_ref(), PlainType::Resource(r) if r == "Bytes"))
}

/// Peels transparent `Shared(T)` wrappers (where `T` is unrestricted and not `Bytes`).
pub fn peel_transparent_shared(mut ty: &PlainType) -> &PlainType {
    while let PlainType::Shared(inner) = ty {
        if matches!(inner.as_ref(), PlainType::Resource(r) if r == "Bytes") {
            return ty;
        }
        if inner.is_unrestricted() {
            ty = inner.as_ref();
        } else {
            return ty;
        }
    }
    ty
}

/// Classifies a validated non-unit `PlainType` into its canonical C99 representation.
pub fn classify_type(ty: &PlainType) -> Option<CTypeKind> {
    let ty = peel_transparent_shared(ty);
    match ty {
        PlainType::Scalar(ScalarType::Int) => Some(CTypeKind::Int),
        PlainType::Scalar(ScalarType::Bool) => Some(CTypeKind::Bool),
        PlainType::Scalar(ScalarType::Unit) | PlainType::Empty | PlainType::Fn { .. } => None,
        PlainType::Shared(inner) => {
            if matches!(inner.as_ref(), PlainType::Resource(r) if r == "Bytes") {
                Some(CTypeKind::Bytes)
            } else {
                None
            }
        }
        PlainType::Tensor(a, b) => Some(CTypeKind::Tensor((**a).clone(), (**b).clone())),
        PlainType::Sum(a, b) => {
            let layout = match (a.is_unit_erased(), b.is_unit_erased()) {
                (true, true) => SumLayout::BothUnit,
                (true, false) => SumLayout::LeftUnit((**b).clone()),
                (false, true) => SumLayout::RightUnit((**a).clone()),
                (false, false) => SumLayout::General((**a).clone(), (**b).clone()),
            };
            Some(CTypeKind::Sum(layout))
        }
        PlainType::Resource(name) => match name.as_str() {
            "Buf" => Some(CTypeKind::Buf),
            "Handle" | "OpenHandle" => Some(CTypeKind::Handle),
            "ClosedReceipt" => Some(CTypeKind::Receipt),
            _ => {
                if let Some(elem) = list_elem_type(ty) {
                    Some(CTypeKind::List(elem))
                } else {
                    zipper_elem_type(ty).map(CTypeKind::Zip)
                }
            }
        },
    }
}

/// Validates that `ty` has a valid non-empty ISO C99 representation (`specs/012` §2.5).
pub fn validate_type(ty: &PlainType, context: &str, span: &Span) -> Result<(), Box<Diagnostic>> {
    match ty {
        PlainType::Scalar(ScalarType::Int) | PlainType::Scalar(ScalarType::Bool) => Ok(()),
        PlainType::Scalar(ScalarType::Unit) => Err(Box::new(
            Diagnostic::new(
                E_CODEGEN_UNSUPPORTED,
                span.clone(),
                format!(
                    "{context} uses unit-erased type `1` in a non-erased value slot, which has no valid non-empty ISO C99 representation."
                ),
            )
            .with_repairs([
                "Erase unit (`1`) parameters and returns via `lower_proc_signature` before C99 code generation",
                "use `1 + A` (`Maybe(A)`) or `Bool` instead of storing `1` inside pairs or lists",
            ])
            .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
        )),
        PlainType::Empty => Err(Box::new(
            Diagnostic::new(
                E_CODEGEN_UNSUPPORTED,
                span.clone(),
                format!(
                    "{context} uses uninhabited empty type `0`, which has no valid non-empty ISO C99 value representation."
                ),
            )
            .with_repairs([
                "Remove unreachable procedures or parameters typed at `0` before C99 code generation",
                "represent fallible states explicitly via `1 + A` (`Maybe(A)`) or `Bool`",
            ])
            .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
        )),
        PlainType::Fn { .. } => Err(Box::new(
            Diagnostic::new(
                E_CODEGEN_UNSUPPORTED,
                span.clone(),
                format!(
                    "{context} uses un-defunctionalized function type `{ty}`, which cannot cross the ISO C99 boundary."
                ),
            )
            .with_repairs([
                "Run `canonicalize_flow_lpvm` to defunctionalize internal `.lam` closures into ground capture sums",
                "replace higher-order `Fn(...)` parameters on `extern proc` boundaries with ground data types",
            ])
            .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
        )),
        PlainType::Shared(inner) => {
            if matches!(inner.as_ref(), PlainType::Resource(r) if r == "Bytes") {
                Ok(())
            } else if !inner.is_unrestricted() {
                Err(Box::new(
                    Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        span.clone(),
                        format!(
                            "{context} uses shared linear type `{ty}` (`!{inner}`), which would require shared reference counting on a linear capability."
                        ),
                    )
                    .with_repairs([
                        format!("Keep linear `{inner}` unshared via a borrow lens `{inner} / {inner}`"),
                        "freeze mutable `Buf` values into unrestricted `!Bytes` via `freeze_buf`".to_string(),
                    ])
                    .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                ))
            } else {
                validate_type(inner, context, span)
            }
        }
        PlainType::Tensor(a, b) => {
            validate_type(a, context, span)?;
            validate_type(b, context, span)
        }
        PlainType::Sum(a, b) => {
            if !a.is_unit_erased() {
                validate_type(a, context, span)?;
            }
            if !b.is_unit_erased() {
                validate_type(b, context, span)?;
            }
            Ok(())
        }
        PlainType::Resource(name) => match name.as_str() {
            "Buf" | "Handle" | "OpenHandle" | "ClosedReceipt" => Ok(()),
            _ => {
                if let Some(elem) = list_elem_type(ty) {
                    validate_type(&elem, context, span)
                } else if let Some(elem) = zipper_elem_type(ty) {
                    validate_type(&elem, context, span)
                } else {
                    Err(Box::new(
                        Diagnostic::new(
                            E_CODEGEN_UNSUPPORTED,
                            span.clone(),
                            format!(
                                "{context} uses unrecognized resource type `{ty}`, which has no ISO C99 runtime representation."
                            ),
                        )
                        .with_repairs([
                            "Use a supported Laminar resource (`Buf`, `!Bytes`, `Handle`, `ClosedReceipt`, `List(A)`, `Zip(A)`)",
                            "encode custom domain state using unboxed pairs/sums over supported scalar and resource types",
                        ])
                        .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                    ))
                }
            }
        },
    }
}

/// Validates a type that may be unit-erased (`1`) — used for reactor ports and action payloads.
pub fn validate_maybe_unit_type(
    ty: &PlainType,
    context: &str,
    span: &Span,
) -> Result<(), Box<Diagnostic>> {
    if ty.is_unit_erased() {
        Ok(())
    } else {
        validate_type(ty, context, span)
    }
}

/// Canonical Polish-prefix injective type slug used in `lam_ty_<slug>_t`,
/// `lam_list_<elem_slug>_t`, and `lam_zip_<elem_slug>_t` (`specs/012` §2.1 & §3.1).
pub fn type_slug(ty: &PlainType) -> String {
    if ty.is_unit_erased() {
        return "1".to_string();
    }
    match classify_type(ty) {
        Some(CTypeKind::Int) => "Int".to_string(),
        Some(CTypeKind::Bool) => "Bool".to_string(),
        Some(CTypeKind::Buf) => "Buf".to_string(),
        Some(CTypeKind::Bytes) => "Bytes".to_string(),
        Some(CTypeKind::Handle) => "Handle".to_string(),
        Some(CTypeKind::Receipt) => "ClosedReceipt".to_string(),
        Some(CTypeKind::Tensor(a, b)) => format!("Tensor_{}_{}", type_slug(&a), type_slug(&b)),
        Some(CTypeKind::Sum(SumLayout::BothUnit)) => "Sum_1_1".to_string(),
        Some(CTypeKind::Sum(SumLayout::LeftUnit(b))) => format!("Sum_1_{}", type_slug(&b)),
        Some(CTypeKind::Sum(SumLayout::RightUnit(a))) => format!("Sum_{}_1", type_slug(&a)),
        Some(CTypeKind::Sum(SumLayout::General(a, b))) => {
            format!("Sum_{}_{}", type_slug(&a), type_slug(&b))
        }
        Some(CTypeKind::List(elem)) => format!("List_{}", type_slug(&elem)),
        Some(CTypeKind::Zip(elem)) => format!("Zip_{}", type_slug(&elem)),
        None => "Unknown".to_string(),
    }
}

/// Returns the ISO C99 type spelling `⟦ty⟧_C` for a validated non-unit `PlainType`.
pub fn c_type_name(ty: &PlainType) -> String {
    match classify_type(ty) {
        Some(CTypeKind::Int) => "int64_t".to_string(),
        Some(CTypeKind::Bool) => "bool".to_string(),
        Some(CTypeKind::Buf) => "lam_buf_t".to_string(),
        Some(CTypeKind::Bytes) => "lam_bytes_t".to_string(),
        Some(CTypeKind::Handle) => "lam_handle_t".to_string(),
        Some(CTypeKind::Receipt) => "lam_receipt_t".to_string(),
        Some(CTypeKind::Tensor(_, _) | CTypeKind::Sum(_)) => {
            format!("lam_ty_{}_t", type_slug(ty))
        }
        Some(CTypeKind::List(elem)) => format!("lam_list_{}_t", type_slug(&elem)),
        Some(CTypeKind::Zip(elem)) => format!("lam_zip_{}_t", type_slug(&elem)),
        None => "int64_t".to_string(),
    }
}

/// Returns the C99 list helper suffix `<elem_slug>` for a `List(A)` type.
pub fn list_elem_slug(elem: &PlainType) -> String {
    type_slug(elem)
}

/// Returns the C99 `lam_pack_cons_<elem_slug>` helper name.
pub fn pack_cons_fn(elem: &PlainType) -> String {
    format!("lam_pack_cons_{}", list_elem_slug(elem))
}

/// Returns the C99 `lam_pack_zhere_<elem_slug>` helper name.
pub fn pack_zhere_fn(elem: &PlainType) -> String {
    format!("lam_pack_zhere_{}", list_elem_slug(elem))
}

/// Returns the C99 `lam_pack_znext_<elem_slug>` helper name.
pub fn pack_znext_fn(elem: &PlainType) -> String {
    format!("lam_pack_znext_{}", list_elem_slug(elem))
}

/// Returns `true` iff values of `ty` may reach a `!Bytes` leaf at runtime
/// (`specs/014-c99-epoch-reclamation.md` §3.2).
pub fn type_contains_bytes(ty: &PlainType) -> bool {
    match classify_type(ty) {
        Some(CTypeKind::Bytes) => true,
        Some(CTypeKind::Tensor(a, b)) => type_contains_bytes(&a) || type_contains_bytes(&b),
        Some(CTypeKind::Sum(SumLayout::BothUnit)) => false,
        Some(CTypeKind::Sum(SumLayout::LeftUnit(b))) => type_contains_bytes(&b),
        Some(CTypeKind::Sum(SumLayout::RightUnit(a))) => type_contains_bytes(&a),
        Some(CTypeKind::Sum(SumLayout::General(a, b))) => {
            type_contains_bytes(&a) || type_contains_bytes(&b)
        }
        Some(CTypeKind::List(elem)) | Some(CTypeKind::Zip(elem)) => type_contains_bytes(&elem),
        Some(
            CTypeKind::Int
            | CTypeKind::Bool
            | CTypeKind::Buf
            | CTypeKind::Handle
            | CTypeKind::Receipt,
        )
        | None => false,
    }
}

/// Returns `true` iff values of `ty` may carry a linear capability ID (`Buf`, `Handle`,
/// `ClosedReceipt`) requiring lane-ID remapping at quiescent parallel barriers
/// (`specs/017-c99-parallel-and-slab-pools.md` §2.5).
pub fn type_contains_linear_id(ty: &PlainType) -> bool {
    match classify_type(ty) {
        Some(CTypeKind::Buf | CTypeKind::Handle | CTypeKind::Receipt) => true,
        Some(CTypeKind::Tensor(a, b)) => {
            type_contains_linear_id(&a) || type_contains_linear_id(&b)
        }
        Some(CTypeKind::Sum(SumLayout::BothUnit)) => false,
        Some(CTypeKind::Sum(SumLayout::LeftUnit(b))) => type_contains_linear_id(&b),
        Some(CTypeKind::Sum(SumLayout::RightUnit(a))) => type_contains_linear_id(&a),
        Some(CTypeKind::Sum(SumLayout::General(a, b))) => {
            type_contains_linear_id(&a) || type_contains_linear_id(&b)
        }
        Some(CTypeKind::List(elem)) | Some(CTypeKind::Zip(elem)) => {
            type_contains_linear_id(&elem)
        }
        Some(CTypeKind::Int | CTypeKind::Bool | CTypeKind::Bytes) | None => false,
    }
}

/// Returns the C99 `lam_mark_<slug>` helper name for tag-epoch `!Bytes` root marking.
pub fn mark_fn_name(ty: &PlainType) -> String {
    format!("lam_mark_{}", type_slug(ty))
}

/// Returns the C99 `lam_remap_ids_<slug>` helper name for parallel lane-ID canonicalization.
pub fn remap_ids_fn_name(ty: &PlainType) -> String {
    format!("lam_remap_ids_{}", type_slug(ty))
}

/// Returns the C99 `lam_fmt_<slug>` helper name for harness formatting.
pub fn fmt_fn_name(ty: &PlainType) -> String {
    format!("lam_fmt_{}", type_slug(ty))
}

/// Returns the C99 `lam_drop_<slug>` helper name for leak-free harness teardown.
pub fn drop_fn_name(ty: &PlainType) -> String {
    format!("lam_drop_{}", type_slug(ty))
}

/// Returns the C99 `lam_count_linear_<slug>` helper name for reactor leak accounting.
pub fn count_linear_fn_name(ty: &PlainType) -> String {
    format!("lam_count_linear_{}", type_slug(ty))
}

/// Returns the C99 `lam_count_bufs_<slug>` helper name for reactor `live_bufs` accounting.
pub fn count_bufs_fn_name(ty: &PlainType) -> String {
    format!("lam_count_bufs_{}", type_slug(ty))
}

/// Composite definition entry stored in topological post-order.
#[derive(Clone, Debug, PartialEq, Eq)]
enum CompositeDef {
    Tensor {
        slug: String,
        lhs: PlainType,
        rhs: PlainType,
    },
    Sum {
        slug: String,
        layout: SumLayout,
    },
    List {
        elem_slug: String,
        elem: PlainType,
    },
    Zip {
        elem_slug: String,
        elem: PlainType,
    },
}

/// Deduplicated, topologically sorted registry of composite C99 `typedef`s and helpers.
#[derive(Clone, Debug, Default)]
pub struct TypeRegistry {
    seen_defs: BTreeSet<String>,
    ordered_defs: Vec<CompositeDef>,
    seen_all_types: BTreeSet<String>,
    ordered_all_types: Vec<PlainType>,
    /// Tracks which list/zipper element slugs exist so helpers emit once per element type.
    list_elems: BTreeMap<String, PlainType>,
    zip_elems: BTreeMap<String, PlainType>,
}

impl TypeRegistry {
    /// Creates an empty type registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns all registered non-unit types in topological post-order.
    pub fn ordered_types(&self) -> &[PlainType] {
        &self.ordered_all_types
    }

    /// Registers `ty` and all nested component types in strict topological post-order.
    pub fn register(&mut self, ty: &PlainType) {
        if ty.is_unit_erased() {
            return;
        }
        let slug = type_slug(ty);
        if self.seen_all_types.contains(&slug) {
            return;
        }
        match classify_type(ty) {
            Some(CTypeKind::Int | CTypeKind::Bool | CTypeKind::Buf | CTypeKind::Bytes | CTypeKind::Handle | CTypeKind::Receipt) => {
                self.seen_all_types.insert(slug);
                self.ordered_all_types.push(peel_transparent_shared(ty).clone());
            }
            Some(CTypeKind::Tensor(a, b)) => {
                self.register(&a);
                self.register(&b);
                if self.seen_defs.insert(slug.clone()) {
                    self.ordered_defs.push(CompositeDef::Tensor {
                        slug: slug.clone(),
                        lhs: a,
                        rhs: b,
                    });
                }
                self.seen_all_types.insert(slug);
                self.ordered_all_types.push(peel_transparent_shared(ty).clone());
            }
            Some(CTypeKind::Sum(layout)) => {
                match &layout {
                    SumLayout::BothUnit => {}
                    SumLayout::LeftUnit(b) => self.register(b),
                    SumLayout::RightUnit(a) => self.register(a),
                    SumLayout::General(a, b) => {
                        self.register(a);
                        self.register(b);
                    }
                }
                if self.seen_defs.insert(slug.clone()) {
                    self.ordered_defs.push(CompositeDef::Sum {
                        slug: slug.clone(),
                        layout,
                    });
                }
                self.seen_all_types.insert(slug);
                self.ordered_all_types.push(peel_transparent_shared(ty).clone());
            }
            Some(CTypeKind::List(elem)) => {
                self.register(&elem);
                let elem_slug = list_elem_slug(&elem);
                if self.seen_defs.insert(slug.clone()) {
                    self.list_elems.insert(elem_slug.clone(), elem.clone());
                    self.ordered_defs.push(CompositeDef::List { elem_slug, elem });
                }
                self.seen_all_types.insert(slug);
                self.ordered_all_types.push(peel_transparent_shared(ty).clone());
            }
            Some(CTypeKind::Zip(elem)) => {
                // `Zip(A)` embeds `lam_list_<A>_t tail`, so register `List(A)` first!
                let list_ty = list_type_of(&elem);
                self.register(&list_ty);
                let elem_slug = list_elem_slug(&elem);
                if self.seen_defs.insert(slug.clone()) {
                    self.zip_elems.insert(elem_slug.clone(), elem.clone());
                    self.ordered_defs.push(CompositeDef::Zip { elem_slug, elem });
                }
                self.seen_all_types.insert(slug);
                self.ordered_all_types.push(peel_transparent_shared(ty).clone());
            }
            None => {}
        }
    }

    /// Emits all composite `typedef`s and `List`/`Zip` allocation helpers in post-order.
    pub fn emit_typedefs(&self, out: &mut String) {
        if self.ordered_defs.is_empty() {
            return;
        }
        out.push_str("/* Composite Laminar types (topological post-order) */\n");
        for def in &self.ordered_defs {
            match def {
                CompositeDef::Tensor { slug, lhs, rhs } => {
                    let _ = writeln!(out, "typedef struct {{");
                    let _ = writeln!(out, "    {} fst;", c_type_name(lhs));
                    let _ = writeln!(out, "    {} snd;", c_type_name(rhs));
                    let _ = writeln!(out, "}} lam_ty_{slug}_t;\n");
                }
                CompositeDef::Sum { slug, layout } => match layout {
                    SumLayout::BothUnit => {
                        let _ = writeln!(out, "typedef struct {{");
                        let _ = writeln!(out, "    int64_t tag; /* 0 = inl (unit), 1 = inr (unit) */");
                        let _ = writeln!(out, "}} lam_ty_{slug}_t;\n");
                    }
                    SumLayout::LeftUnit(b) => {
                        let _ = writeln!(out, "typedef struct {{");
                        let _ = writeln!(out, "    int64_t tag; /* 0 = inl (unit), 1 = inr */");
                        let _ = writeln!(out, "    {} inr;", c_type_name(b));
                        let _ = writeln!(out, "}} lam_ty_{slug}_t;\n");
                    }
                    SumLayout::RightUnit(a) => {
                        let _ = writeln!(out, "typedef struct {{");
                        let _ = writeln!(out, "    int64_t tag; /* 0 = inl, 1 = inr (unit) */");
                        let _ = writeln!(out, "    {} inl;", c_type_name(a));
                        let _ = writeln!(out, "}} lam_ty_{slug}_t;\n");
                    }
                    SumLayout::General(a, b) => {
                        let _ = writeln!(out, "typedef struct {{");
                        let _ = writeln!(out, "    int64_t tag; /* 0 = inl, 1 = inr */");
                        let _ = writeln!(out, "    union {{");
                        let _ = writeln!(out, "        {} inl;", c_type_name(a));
                        let _ = writeln!(out, "        {} inr;", c_type_name(b));
                        let _ = writeln!(out, "    }} u;");
                        let _ = writeln!(out, "}} lam_ty_{slug}_t;\n");
                    }
                },
                CompositeDef::List { elem_slug, elem } => {
                    let elem_c = c_type_name(elem);
                    let _ = writeln!(out, "typedef struct lam_list_{elem_slug}_node {{");
                    let _ = writeln!(out, "    int64_t len;");
                    let _ = writeln!(out, "    {elem_c} head;");
                    let _ = writeln!(out, "    struct lam_list_{elem_slug}_node *tail;");
                    let _ = writeln!(out, "}} lam_list_{elem_slug}_node_t;");
                    let _ = writeln!(
                        out,
                        "typedef lam_list_{elem_slug}_node_t *lam_list_{elem_slug}_t;\n"
                    );
                    let _ = writeln!(
                        out,
                        "static inline lam_list_{elem_slug}_t lam_pack_cons_{elem_slug}({elem_c} head, lam_list_{elem_slug}_t tail) {{"
                    );
                    let _ = writeln!(
                        out,
                        "    lam_list_{elem_slug}_node_t *node = (lam_list_{elem_slug}_node_t *)malloc(sizeof(lam_list_{elem_slug}_node_t));"
                    );
                    let _ = writeln!(out, "    if (node == NULL) {{");
                    let _ = writeln!(out, "        lam_trap_oom(\"pack_cons\");");
                    let _ = writeln!(out, "    }}");
                    let _ = writeln!(
                        out,
                        "    node->len = (tail != NULL) ? (int64_t)((uint64_t)tail->len + (uint64_t)INT64_C(1)) : INT64_C(1);"
                    );
                    let _ = writeln!(out, "    node->head = head;");
                    let _ = writeln!(out, "    node->tail = tail;");
                    let _ = writeln!(out, "    return node;");
                    let _ = writeln!(out, "}}\n");
                }
                CompositeDef::Zip { elem_slug, elem } => {
                    let elem_c = c_type_name(elem);
                    let _ = writeln!(out, "typedef struct lam_zip_{elem_slug}_node {{");
                    let _ = writeln!(out, "    int64_t tag; /* 0 = ZHere(tail), 1 = ZNext(head, rest) */");
                    let _ = writeln!(out, "    union {{");
                    let _ = writeln!(out, "        lam_list_{elem_slug}_t tail;");
                    let _ = writeln!(out, "        struct {{");
                    let _ = writeln!(out, "            {elem_c} head;");
                    let _ = writeln!(out, "            struct lam_zip_{elem_slug}_node *rest;");
                    let _ = writeln!(out, "        }} next;");
                    let _ = writeln!(out, "    }} u;");
                    let _ = writeln!(out, "}} lam_zip_{elem_slug}_node_t;");
                    let _ = writeln!(
                        out,
                        "typedef lam_zip_{elem_slug}_node_t *lam_zip_{elem_slug}_t;\n"
                    );
                    let _ = writeln!(
                        out,
                        "static inline lam_zip_{elem_slug}_t lam_pack_zhere_{elem_slug}(lam_list_{elem_slug}_t tail) {{"
                    );
                    let _ = writeln!(
                        out,
                        "    lam_zip_{elem_slug}_node_t *node = (lam_zip_{elem_slug}_node_t *)malloc(sizeof(lam_zip_{elem_slug}_node_t));"
                    );
                    let _ = writeln!(out, "    if (node == NULL) {{");
                    let _ = writeln!(out, "        lam_trap_oom(\"pack_zhere\");");
                    let _ = writeln!(out, "    }}");
                    let _ = writeln!(out, "    node->tag = INT64_C(0);");
                    let _ = writeln!(out, "    node->u.tail = tail;");
                    let _ = writeln!(out, "    return node;");
                    let _ = writeln!(out, "}}\n");
                    let _ = writeln!(
                        out,
                        "static inline lam_zip_{elem_slug}_t lam_pack_znext_{elem_slug}({elem_c} head, lam_zip_{elem_slug}_t rest) {{"
                    );
                    let _ = writeln!(
                        out,
                        "    lam_zip_{elem_slug}_node_t *node = (lam_zip_{elem_slug}_node_t *)malloc(sizeof(lam_zip_{elem_slug}_node_t));"
                    );
                    let _ = writeln!(out, "    if (node == NULL) {{");
                    let _ = writeln!(out, "        lam_trap_oom(\"pack_znext\");");
                    let _ = writeln!(out, "    }}");
                    let _ = writeln!(out, "    node->tag = INT64_C(1);");
                    let _ = writeln!(out, "    node->u.next.head = head;");
                    let _ = writeln!(out, "    node->u.next.rest = rest;");
                    let _ = writeln!(out, "    return node;");
                    let _ = writeln!(out, "}}\n");
                }
            }
        }
    }

    /// Emits `static inline void lam_mark_<slug>(<cty> v)` root-marking helpers in
    /// topological post-order across all `EntryMode`s (`specs/014-c99-epoch-reclamation.md` §3.2).
    pub fn emit_mark_helpers(&self, out: &mut String) {
        if self.ordered_all_types.is_empty() {
            return;
        }
        out.push_str("/* Tag-epoch `!Bytes` root-marking helpers (topological post-order) */\n");
        for ty in &self.ordered_all_types {
            emit_mark_helper(ty, out);
        }
    }

    /// Emits `static inline void lam_remap_ids_<slug>(<cty> *v, const lam_id_remap_t *m)`
    /// lane-ID canonicalization helpers in topological post-order when `effective_workers >= 2`
    /// (`specs/017-c99-parallel-and-slab-pools.md` §2.5).
    pub fn emit_remap_id_helpers(&self, out: &mut String) {
        if self.ordered_all_types.is_empty() {
            return;
        }
        out.push_str(
            "/* Parallel tag-barrier lane-ID canonicalization helpers (topological post-order) */\n",
        );
        for ty in &self.ordered_all_types {
            emit_remap_id_helper(ty, out);
        }
    }

    /// Emits `static inline` value formatters, leak-free destructors, and capability counters
    /// in post-order for standalone `EntryMode::{ProcEntry, ReactorSteps}` drivers.
    pub fn emit_harness_type_helpers(&self, out: &mut String, include_counters: bool) {
        self.emit_harness_type_helpers_with_options(out, include_counters, false);
    }

    /// Emits `static inline` value formatters, leak-free destructors (pool-aware when
    /// `slab_pool` is `true`), and capability counters in post-order.
    pub fn emit_harness_type_helpers_with_options(
        &self,
        out: &mut String,
        include_counters: bool,
        slab_pool: bool,
    ) {
        if self.ordered_all_types.is_empty() {
            return;
        }
        out.push_str("/* Harness formatting & zero-leak teardown helpers */\n");
        for ty in &self.ordered_all_types {
            emit_fmt_helper(ty, out);
            emit_drop_helper(ty, slab_pool, out);
            if include_counters {
                emit_count_linear_helper(ty, out);
                emit_count_bufs_helper(ty, out);
            }
        }
    }
}

fn emit_remap_id_helper(ty: &PlainType, out: &mut String) {
    let fname = remap_ids_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(
        out,
        "static inline void {fname}({cty} *v, const lam_id_remap_t *m) {{"
    );
    if !type_contains_linear_id(ty) {
        let _ = writeln!(out, "    (void)v;");
        let _ = writeln!(out, "    (void)m;");
        let _ = writeln!(out, "}}\n");
        return;
    }
    match classify_type(ty) {
        Some(CTypeKind::Buf | CTypeKind::Handle) => {
            let _ = writeln!(out, "    v->id = lam_id_remap_lookup(m, v->id);");
        }
        Some(CTypeKind::Receipt) => {
            let _ = writeln!(out, "    v->id = lam_id_remap_lookup(m, v->id);");
            let _ = writeln!(
                out,
                "    v->handle_id = lam_id_remap_lookup(m, v->handle_id);"
            );
        }
        Some(CTypeKind::Tensor(a, b)) => {
            if type_contains_linear_id(&a) {
                let _ = writeln!(out, "    {}(&v->fst, m);", remap_ids_fn_name(&a));
            }
            if type_contains_linear_id(&b) {
                let _ = writeln!(out, "    {}(&v->snd, m);", remap_ids_fn_name(&b));
            }
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v;");
                let _ = writeln!(out, "    (void)m;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(out, "    if (v->tag != INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(&v->inr, m);", remap_ids_fn_name(&b));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(out, "    if (v->tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(&v->inl, m);", remap_ids_fn_name(&a));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::General(a, b) => {
                let has_a = type_contains_linear_id(&a);
                let has_b = type_contains_linear_id(&b);
                match (has_a, has_b) {
                    (true, true) => {
                        let _ = writeln!(out, "    if (v->tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(&v->u.inl, m);", remap_ids_fn_name(&a));
                        let _ = writeln!(out, "    }} else {{");
                        let _ = writeln!(out, "        {}(&v->u.inr, m);", remap_ids_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                    (true, false) => {
                        let _ = writeln!(out, "    if (v->tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(&v->u.inl, m);", remap_ids_fn_name(&a));
                        let _ = writeln!(out, "    }}");
                    }
                    (false, true) => {
                        let _ = writeln!(out, "    if (v->tag != INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(&v->u.inr, m);", remap_ids_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                    (false, false) => {
                        let _ = writeln!(out, "    (void)v;");
                        let _ = writeln!(out, "    (void)m;");
                    }
                }
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(
                out,
                "    for (lam_list_{elem_slug}_t cur = *v; cur != NULL; cur = cur->tail) {{"
            );
            let _ = writeln!(out, "        {}(&cur->head, m);", remap_ids_fn_name(&elem));
            let _ = writeln!(out, "    }}");
        }
        Some(CTypeKind::Zip(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    lam_zip_{elem_slug}_t cur = *v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        if (cur->tag == INT64_C(0)) {{");
            let _ = writeln!(
                out,
                "            {}(&cur->u.tail, m);",
                remap_ids_fn_name(&list_ty)
            );
            let _ = writeln!(out, "            break;");
            let _ = writeln!(out, "        }}");
            let _ = writeln!(
                out,
                "        {}(&cur->u.next.head, m);",
                remap_ids_fn_name(&elem)
            );
            let _ = writeln!(out, "        cur = cur->u.next.rest;");
            let _ = writeln!(out, "    }}");
        }
        _ => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    (void)m;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_mark_helper(ty: &PlainType, out: &mut String) {
    let fname = mark_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline void {fname}({cty} v) {{");
    if !type_contains_bytes(ty) {
        let _ = writeln!(out, "    (void)v;");
        let _ = writeln!(out, "}}\n");
        return;
    }
    match classify_type(ty) {
        Some(CTypeKind::Bytes) => {
            let _ = writeln!(out, "    lam_rt_mark_bytes(v);");
        }
        Some(CTypeKind::Tensor(a, b)) => {
            if type_contains_bytes(&a) {
                let _ = writeln!(out, "    {}(v.fst);", mark_fn_name(&a));
            }
            if type_contains_bytes(&b) {
                let _ = writeln!(out, "    {}(v.snd);", mark_fn_name(&b));
            }
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(out, "    if (v.tag != INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(v.inr);", mark_fn_name(&b));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(v.inl);", mark_fn_name(&a));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::General(a, b) => {
                let has_a = type_contains_bytes(&a);
                let has_b = type_contains_bytes(&b);
                match (has_a, has_b) {
                    (true, true) => {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(v.u.inl);", mark_fn_name(&a));
                        let _ = writeln!(out, "    }} else {{");
                        let _ = writeln!(out, "        {}(v.u.inr);", mark_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                    (true, false) => {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(v.u.inl);", mark_fn_name(&a));
                        let _ = writeln!(out, "    }}");
                    }
                    (false, true) => {
                        let _ = writeln!(out, "    if (v.tag != INT64_C(0)) {{");
                        let _ = writeln!(out, "        {}(v.u.inr);", mark_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                    (false, false) => {
                        let _ = writeln!(out, "    (void)v;");
                    }
                }
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(
                out,
                "    for (lam_list_{elem_slug}_t cur = v; cur != NULL; cur = cur->tail) {{"
            );
            let _ = writeln!(out, "        {}(cur->head);", mark_fn_name(&elem));
            let _ = writeln!(out, "    }}");
        }
        Some(CTypeKind::Zip(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    lam_zip_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        if (cur->tag == INT64_C(0)) {{");
            let _ = writeln!(out, "            {}(cur->u.tail);", mark_fn_name(&list_ty));
            let _ = writeln!(out, "            break;");
            let _ = writeln!(out, "        }}");
            let _ = writeln!(out, "        {}(cur->u.next.head);", mark_fn_name(&elem));
            let _ = writeln!(out, "        cur = cur->u.next.rest;");
            let _ = writeln!(out, "    }}");
        }
        _ => {
            let _ = writeln!(out, "    (void)v;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_fmt_helper(ty: &PlainType, out: &mut String) {
    let fname = fmt_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline void {fname}({cty} v) {{");
    match classify_type(ty) {
        Some(CTypeKind::Int) => {
            let _ = writeln!(out, "    printf(\"%\" PRId64, v);");
        }
        Some(CTypeKind::Bool) => {
            let _ = writeln!(out, "    printf(\"%s\", v ? \"true\" : \"false\");");
        }
        Some(CTypeKind::Buf) => {
            let _ = writeln!(out, "    lam_fmt_buf_raw(v);");
        }
        Some(CTypeKind::Bytes) => {
            let _ = writeln!(out, "    lam_fmt_bytes_raw(v);");
        }
        Some(CTypeKind::Handle) => {
            let _ = writeln!(
                out,
                "    printf(\"handle#%\" PRIu64 \"(%s)\", v.id, v.label != NULL ? v.label : \"\");"
            );
        }
        Some(CTypeKind::Receipt) => {
            let _ = writeln!(
                out,
                "    printf(\"receipt#%\" PRIu64 \"(handle#%\" PRIu64 \")\", v.id, v.handle_id);"
            );
        }
        Some(CTypeKind::Tensor(a, b)) => {
            let _ = writeln!(out, "    printf(\"(\");");
            let _ = writeln!(out, "    {}(v.fst);", fmt_fn_name(&a));
            let _ = writeln!(out, "    printf(\", \");");
            let _ = writeln!(out, "    {}(v.snd);", fmt_fn_name(&b));
            let _ = writeln!(out, "    printf(\")\");");
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(
                    out,
                    "    printf(\"%s\", v.tag == INT64_C(0) ? \"inl(())\" : \"inr(())\");"
                );
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        printf(\"inl(())\");");
                let _ = writeln!(out, "    }} else {{");
                let _ = writeln!(out, "        printf(\"inr(\");");
                let _ = writeln!(out, "        {}(v.inr);", fmt_fn_name(&b));
                let _ = writeln!(out, "        printf(\")\");");
                let _ = writeln!(out, "    }}");
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        printf(\"inl(\");");
                let _ = writeln!(out, "        {}(v.inl);", fmt_fn_name(&a));
                let _ = writeln!(out, "        printf(\")\");");
                let _ = writeln!(out, "    }} else {{");
                let _ = writeln!(out, "        printf(\"inr(())\");");
                let _ = writeln!(out, "    }}");
            }
            SumLayout::General(a, b) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        printf(\"inl(\");");
                let _ = writeln!(out, "        {}(v.u.inl);", fmt_fn_name(&a));
                let _ = writeln!(out, "        printf(\")\");");
                let _ = writeln!(out, "    }} else {{");
                let _ = writeln!(out, "        printf(\"inr(\");");
                let _ = writeln!(out, "        {}(v.u.inr);", fmt_fn_name(&b));
                let _ = writeln!(out, "        printf(\")\");");
                let _ = writeln!(out, "    }}");
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(out, "    printf(\"list[\");");
            let _ = writeln!(out, "    lam_list_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    int first = 1;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        if (!first) {{ printf(\", \"); }}");
            let _ = writeln!(out, "        first = 0;");
            let _ = writeln!(out, "        {}(cur->head);", fmt_fn_name(&elem));
            let _ = writeln!(out, "        cur = cur->tail;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    printf(\"]\");");
        }
        Some(CTypeKind::Zip(elem)) => {
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    if (v == NULL) {{");
            let _ = writeln!(out, "        printf(\"Zip(null)\");");
            let _ = writeln!(out, "    }} else if (v->tag == INT64_C(0)) {{");
            let _ = writeln!(out, "        printf(\"Here(\");");
            let _ = writeln!(out, "        {}(v->u.tail);", fmt_fn_name(&list_ty));
            let _ = writeln!(out, "        printf(\")\");");
            let _ = writeln!(out, "    }} else {{");
            let _ = writeln!(out, "        printf(\"Next(\");");
            let _ = writeln!(out, "        {}(v->u.next.head);", fmt_fn_name(&elem));
            let _ = writeln!(out, "        printf(\", \");");
            let _ = writeln!(out, "        {fname}(v->u.next.rest);");
            let _ = writeln!(out, "        printf(\")\");");
            let _ = writeln!(out, "    }}");
        }
        None => {
            let _ = writeln!(out, "    (void)v;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_drop_helper(ty: &PlainType, slab_pool: bool, out: &mut String) {
    let fname = drop_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline void {fname}({cty} v) {{");
    match classify_type(ty) {
        Some(CTypeKind::Int | CTypeKind::Bool | CTypeKind::Bytes | CTypeKind::Handle | CTypeKind::Receipt) => {
            let _ = writeln!(out, "    (void)v;");
        }
        Some(CTypeKind::Buf) => {
            if slab_pool {
                let _ = writeln!(
                    out,
                    "    lam_pool_free_words(lam_rt_active_pool(), v.data, (v.cap > 0) ? (size_t)v.cap : 0);"
                );
            } else {
                let _ = writeln!(out, "    free(v.data);");
            }
        }
        Some(CTypeKind::Tensor(a, b)) => {
            let _ = writeln!(out, "    {}(v.fst);", drop_fn_name(&a));
            let _ = writeln!(out, "    {}(v.snd);", drop_fn_name(&b));
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(out, "    if (v.tag != INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(v.inr);", drop_fn_name(&b));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(v.inl);", drop_fn_name(&a));
                let _ = writeln!(out, "    }}");
            }
            SumLayout::General(a, b) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(out, "        {}(v.u.inl);", drop_fn_name(&a));
                let _ = writeln!(out, "    }} else {{");
                let _ = writeln!(out, "        {}(v.u.inr);", drop_fn_name(&b));
                let _ = writeln!(out, "    }}");
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(out, "    lam_list_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        lam_list_{elem_slug}_t next = cur->tail;");
            let _ = writeln!(out, "        {}(cur->head);", drop_fn_name(&elem));
            let _ = writeln!(out, "        free(cur);");
            let _ = writeln!(out, "        cur = next;");
            let _ = writeln!(out, "    }}");
        }
        Some(CTypeKind::Zip(elem)) => {
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    if (v == NULL) {{ return; }}");
            let _ = writeln!(out, "    if (v->tag == INT64_C(0)) {{");
            let _ = writeln!(out, "        {}(v->u.tail);", drop_fn_name(&list_ty));
            let _ = writeln!(out, "    }} else {{");
            let _ = writeln!(out, "        {}(v->u.next.head);", drop_fn_name(&elem));
            let _ = writeln!(out, "        {fname}(v->u.next.rest);");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    free(v);");
        }
        None => {
            let _ = writeln!(out, "    (void)v;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_count_linear_helper(ty: &PlainType, out: &mut String) {
    let fname = count_linear_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline size_t {fname}({cty} v) {{");
    match classify_type(ty) {
        Some(CTypeKind::Int | CTypeKind::Bool | CTypeKind::Bytes) => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 0;");
        }
        Some(CTypeKind::Buf | CTypeKind::Handle | CTypeKind::Receipt | CTypeKind::Zip(_)) => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 1;");
        }
        Some(CTypeKind::Tensor(a, b)) => {
            let _ = writeln!(
                out,
                "    return {}(v.fst) + {}(v.snd);",
                count_linear_fn_name(&a),
                count_linear_fn_name(&b)
            );
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v;");
                let _ = writeln!(out, "    return 0;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? 0 : {}(v.inr);",
                    count_linear_fn_name(&b)
                );
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? {}(v.inl) : 0;",
                    count_linear_fn_name(&a)
                );
            }
            SumLayout::General(a, b) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? {}(v.u.inl) : {}(v.u.inr);",
                    count_linear_fn_name(&a),
                    count_linear_fn_name(&b)
                );
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(out, "    size_t acc = 0;");
            let _ = writeln!(out, "    lam_list_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        acc += {}(cur->head);", count_linear_fn_name(&elem));
            let _ = writeln!(out, "        cur = cur->tail;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return acc;");
        }
        None => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 0;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_count_bufs_helper(ty: &PlainType, out: &mut String) {
    let fname = count_bufs_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline size_t {fname}({cty} v) {{");
    match classify_type(ty) {
        Some(CTypeKind::Buf) => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 1;");
        }
        Some(
            CTypeKind::Int
            | CTypeKind::Bool
            | CTypeKind::Bytes
            | CTypeKind::Handle
            | CTypeKind::Receipt,
        ) => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 0;");
        }
        Some(CTypeKind::Tensor(a, b)) => {
            let _ = writeln!(
                out,
                "    return {}(v.fst) + {}(v.snd);",
                count_bufs_fn_name(&a),
                count_bufs_fn_name(&b)
            );
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v;");
                let _ = writeln!(out, "    return 0;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? 0 : {}(v.inr);",
                    count_bufs_fn_name(&b)
                );
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? {}(v.inl) : 0;",
                    count_bufs_fn_name(&a)
                );
            }
            SumLayout::General(a, b) => {
                let _ = writeln!(
                    out,
                    "    return (v.tag == INT64_C(0)) ? {}(v.u.inl) : {}(v.u.inr);",
                    count_bufs_fn_name(&a),
                    count_bufs_fn_name(&b)
                );
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(out, "    size_t acc = 0;");
            let _ = writeln!(out, "    lam_list_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        acc += {}(cur->head);", count_bufs_fn_name(&elem));
            let _ = writeln!(out, "        cur = cur->tail;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return acc;");
        }
        Some(CTypeKind::Zip(elem)) => {
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    if (v == NULL) {{ return 0; }}");
            let _ = writeln!(out, "    if (v->tag == INT64_C(0)) {{");
            let _ = writeln!(out, "        return {}(v->u.tail);", count_bufs_fn_name(&list_ty));
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    return {}(v->u.next.head) + {fname}(v->u.next.rest);",
                count_bufs_fn_name(&elem)
            );
        }
        None => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return 0;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn parse_plain_type_expr(raw: &str) -> PlainType {
    let s = strip_enclosing_parens(raw.trim());

    if let Some((lhs, rhs)) = split_top_level_infix(s, " ⊕ ")
        .or_else(|| split_top_level_infix(s, " + "))
    {
        return PlainType::sum(parse_plain_type_expr(lhs), parse_plain_type_expr(rhs));
    }
    if let Some((lhs, rhs)) = split_top_level_infix(s, " ⊗ ")
        .or_else(|| split_top_level_infix(s, " * "))
    {
        return PlainType::tensor(parse_plain_type_expr(lhs), parse_plain_type_expr(rhs));
    }
    if let Some(rest) = s.strip_prefix('!') {
        return PlainType::shared(parse_plain_type_expr(rest));
    }

    match s {
        "1" => PlainType::unit(),
        "0" => PlainType::Empty,
        "Int" => PlainType::int(),
        "Bool" => PlainType::bool_ty(),
        other => PlainType::resource(other),
    }
}

fn strip_enclosing_parens(mut s: &str) -> &str {
    loop {
        if !(s.starts_with('(') && s.ends_with(')')) {
            return s;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (byte_idx, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && byte_idx + ch.len_utf8() < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = s[1..s.len() - 1].trim();
        } else {
            return s;
        }
    }
}

fn split_top_level_infix<'a>(s: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0usize;
    let mut split_at = None;
    for (byte_idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ if depth == 0 && s[byte_idx..].starts_with(sep) => {
                split_at = Some(byte_idx);
            }
            _ => {}
        }
    }
    let idx = split_at?;
    Some((&s[..idx], &s[idx + sep.len()..]))
}

#[cfg(test)]
mod tests {
    use laminar_core::{ParamType, PlainType, RetType, Span};

    use super::{
        c_type_name, list_type_of, type_contains_bytes, type_contains_linear_id, type_slug,
        validate_type, TypeRegistry,
    };
    use crate::E_CODEGEN_UNSUPPORTED;

    #[test]
    fn type_slug_matches_spec_and_distinguishes_nested_structures() {
        let buf = PlainType::resource("Buf");
        let sum_1_int = PlainType::sum(PlainType::unit(), PlainType::int());
        let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
        let sum_1_buf = PlainType::sum(PlainType::unit(), buf.clone());
        let list_pair = list_type_of(&PlainType::tensor(PlainType::int(), buf.clone()));

        assert_eq!(c_type_name(&sum_1_int), "lam_ty_Sum_1_Int_t");
        assert_eq!(c_type_name(&sum_1_1), "lam_ty_Sum_1_1_t");
        assert_eq!(c_type_name(&sum_1_buf), "lam_ty_Sum_1_Buf_t");
        assert_eq!(c_type_name(&list_pair), "lam_list_Tensor_Int_Buf_t");
        assert_eq!(c_type_name(&PlainType::resource("ZipNth")), "lam_zip_Buf_t");

        let t_left = PlainType::tensor(
            PlainType::tensor(PlainType::int(), PlainType::int()),
            PlainType::bool_ty(),
        );
        let t_right = PlainType::tensor(
            PlainType::int(),
            PlainType::tensor(PlainType::int(), PlainType::bool_ty()),
        );
        assert_ne!(type_slug(&t_left), type_slug(&t_right));
    }

    #[test]
    fn validate_type_rejects_empty_fn_shared_linear_and_unknown_resource() {
        let sp = Span::point("test.lam", 1, 1);

        let e_empty = validate_type(&PlainType::Empty, "param `p`", &sp).unwrap_err();
        assert_eq!(e_empty.code, E_CODEGEN_UNSUPPORTED);

        let fn_ty = PlainType::func(
            vec![ParamType::value(PlainType::int())],
            RetType::Plain(PlainType::int()),
        );
        let e_fn = validate_type(&fn_ty, "extern `f`", &sp).unwrap_err();
        assert_eq!(e_fn.code, E_CODEGEN_UNSUPPORTED);

        let shared_buf = PlainType::shared(PlainType::resource("Buf"));
        let e_sbuf = validate_type(&shared_buf, "param `b`", &sp).unwrap_err();
        assert_eq!(e_sbuf.code, E_CODEGEN_UNSUPPORTED);

        let shared_empty = PlainType::shared(PlainType::Empty);
        let e_sempty = validate_type(&shared_empty, "param `z`", &sp).unwrap_err();
        assert_eq!(e_sempty.code, E_CODEGEN_UNSUPPORTED);

        let unknown = PlainType::resource("MysteryCap");
        let e_unk = validate_type(&unknown, "param `m`", &sp).unwrap_err();
        assert_eq!(e_unk.code, E_CODEGEN_UNSUPPORTED);

        assert!(validate_type(&PlainType::shared(PlainType::int()), "ok", &sp).is_ok());
        assert!(validate_type(
            &PlainType::shared(PlainType::resource("Bytes")),
            "ok",
            &sp
        )
        .is_ok());
    }

    #[test]
    fn zip_registers_list_before_zip_in_post_order() {
        let mut reg = TypeRegistry::new();
        reg.register(&PlainType::resource("Zip(Buf)"));
        let mut c = String::new();
        reg.emit_typedefs(&mut c);
        let list_pos = c.find("typedef lam_list_Buf_node_t *lam_list_Buf_t;").unwrap();
        let zip_pos = c.find("typedef lam_zip_Buf_node_t *lam_zip_Buf_t;").unwrap();
        assert!(list_pos < zip_pos);
    }

    #[test]
    fn type_contains_bytes_covers_all_scalars_resources_and_composites() {
        let bytes = PlainType::shared(PlainType::resource("Bytes"));
        let buf = PlainType::resource("Buf");
        let fn_ty = PlainType::func(
            vec![ParamType::value(bytes.clone())],
            RetType::Plain(bytes.clone()),
        );

        assert!(!type_contains_bytes(&PlainType::int()));
        assert!(!type_contains_bytes(&PlainType::bool_ty()));
        assert!(!type_contains_bytes(&PlainType::unit()));
        assert!(!type_contains_bytes(&PlainType::Empty));
        assert!(!type_contains_bytes(&fn_ty));
        assert!(!type_contains_bytes(&buf));
        assert!(!type_contains_bytes(&PlainType::resource("Handle")));
        assert!(!type_contains_bytes(&PlainType::resource("ClosedReceipt")));
        assert!(!type_contains_bytes(&PlainType::shared(PlainType::int())));
        assert!(!type_contains_bytes(&PlainType::sum(
            PlainType::unit(),
            PlainType::unit()
        )));
        assert!(!type_contains_bytes(&PlainType::sum(
            PlainType::unit(),
            PlainType::int()
        )));
        assert!(!type_contains_bytes(&PlainType::sum(
            buf.clone(),
            PlainType::unit()
        )));
        assert!(!type_contains_bytes(&PlainType::sum(
            PlainType::int(),
            buf.clone()
        )));
        assert!(!type_contains_bytes(&PlainType::tensor(
            PlainType::int(),
            buf.clone()
        )));
        assert!(!type_contains_bytes(&list_type_of(&buf)));
        assert!(!type_contains_bytes(&PlainType::resource("Zip(Buf)")));

        assert!(type_contains_bytes(&bytes));
        assert!(type_contains_bytes(&PlainType::tensor(
            PlainType::int(),
            bytes.clone()
        )));
        assert!(type_contains_bytes(&PlainType::tensor(
            bytes.clone(),
            PlainType::int()
        )));
        assert!(type_contains_bytes(&PlainType::sum(
            PlainType::unit(),
            bytes.clone()
        )));
        assert!(type_contains_bytes(&PlainType::sum(
            bytes.clone(),
            PlainType::unit()
        )));
        assert!(type_contains_bytes(&PlainType::sum(
            bytes.clone(),
            PlainType::int()
        )));
        assert!(type_contains_bytes(&PlainType::sum(
            PlainType::int(),
            bytes.clone()
        )));
        assert!(type_contains_bytes(&PlainType::sum(
            bytes.clone(),
            bytes.clone()
        )));
        assert!(type_contains_bytes(&list_type_of(&bytes)));
        assert!(type_contains_bytes(&PlainType::resource("Zip(!Bytes)")));
        assert!(type_contains_bytes(&list_type_of(&PlainType::tensor(
            PlainType::int(),
            bytes.clone()
        ))));
        assert!(type_contains_bytes(&PlainType::shared(PlainType::tensor(
            PlainType::int(),
            bytes
        ))));
    }

    #[test]
    fn emit_mark_helpers_short_circuits_linear_and_uses_iterative_loops() {
        let bytes = PlainType::shared(PlainType::resource("Bytes"));
        let mut reg = TypeRegistry::new();
        reg.register(&PlainType::resource("Zip(Buf)"));
        reg.register(&PlainType::resource("Zip(!Bytes)"));
        reg.register(&PlainType::sum(PlainType::unit(), bytes.clone()));
        reg.register(&PlainType::sum(bytes.clone(), PlainType::unit()));
        reg.register(&PlainType::sum(bytes.clone(), PlainType::int()));
        reg.register(&PlainType::sum(PlainType::int(), bytes.clone()));
        reg.register(&PlainType::sum(bytes.clone(), bytes.clone()));
        reg.register(&PlainType::tensor(PlainType::int(), bytes));

        let mut c = String::new();
        reg.emit_mark_helpers(&mut c);

        // Linear-only containers must short-circuit in O(1) without loops.
        assert!(c.contains("static inline void lam_mark_List_Buf(lam_list_Buf_t v) {\n    (void)v;\n}"));
        assert!(c.contains("static inline void lam_mark_Zip_Buf(lam_zip_Buf_t v) {\n    (void)v;\n}"));

        // List(!Bytes) and Zip(!Bytes) use O(1)-stack iterative loops in post-order.
        assert!(c.contains("for (lam_list_Bytes_t cur = v; cur != NULL; cur = cur->tail)"));
        assert!(c.contains("lam_zip_Bytes_t cur = v;\n    while (cur != NULL)"));
        let zip_start = c.find("static inline void lam_mark_Zip_Bytes(").unwrap();
        let zip_end = c[zip_start..].find("\n}\n").unwrap() + zip_start;
        let zip_body = &c[zip_start..zip_end];
        assert!(zip_body.contains("lam_mark_List_Bytes(cur->u.tail);"));
        assert!(zip_body.contains("lam_mark_Bytes(cur->u.next.head);"));
        assert!(!zip_body["static inline void lam_mark_Zip_Bytes(".len()..].contains("lam_mark_Zip_Bytes("));

        let bytes_pos = c.find("static inline void lam_mark_Bytes(").unwrap();
        let list_pos = c.find("static inline void lam_mark_List_Bytes(").unwrap();
        assert!(bytes_pos < list_pos && list_pos < zip_start);

        // Sum layouts guard active union/payload fields on v.tag.
        assert!(c.contains("lam_mark_Sum_1_Bytes(lam_ty_Sum_1_Bytes_t v) {\n    if (v.tag != INT64_C(0)) {\n        lam_mark_Bytes(v.inr);\n    }\n}"));
        assert!(c.contains("lam_mark_Sum_Bytes_1(lam_ty_Sum_Bytes_1_t v) {\n    if (v.tag == INT64_C(0)) {\n        lam_mark_Bytes(v.inl);\n    }\n}"));
        assert!(c.contains("lam_mark_Sum_Bytes_Int(lam_ty_Sum_Bytes_Int_t v) {\n    if (v.tag == INT64_C(0)) {\n        lam_mark_Bytes(v.u.inl);\n    }\n}"));
        assert!(c.contains("lam_mark_Sum_Int_Bytes(lam_ty_Sum_Int_Bytes_t v) {\n    if (v.tag != INT64_C(0)) {\n        lam_mark_Bytes(v.u.inr);\n    }\n}"));
        assert!(c.contains("lam_mark_Sum_Bytes_Bytes(lam_ty_Sum_Bytes_Bytes_t v) {\n    if (v.tag == INT64_C(0)) {\n        lam_mark_Bytes(v.u.inl);\n    } else {\n        lam_mark_Bytes(v.u.inr);\n    }\n}"));
        assert!(c.contains("lam_mark_Tensor_Int_Bytes(lam_ty_Tensor_Int_Bytes_t v) {\n    lam_mark_Bytes(v.snd);\n}"));
    }

    #[test]
    fn type_contains_linear_id_and_emit_remap_id_helpers() {
        let bytes = PlainType::shared(PlainType::resource("Bytes"));
        let buf = PlainType::resource("Buf");
        let handle = PlainType::resource("Handle");
        let receipt = PlainType::resource("ClosedReceipt");

        assert!(!type_contains_linear_id(&PlainType::int()));
        assert!(!type_contains_linear_id(&PlainType::bool_ty()));
        assert!(!type_contains_linear_id(&bytes));
        assert!(!type_contains_linear_id(&list_type_of(&bytes)));
        assert!(!type_contains_linear_id(&PlainType::sum(
            PlainType::unit(),
            PlainType::unit()
        )));

        assert!(type_contains_linear_id(&buf));
        assert!(type_contains_linear_id(&handle));
        assert!(type_contains_linear_id(&receipt));
        assert!(type_contains_linear_id(&PlainType::tensor(
            PlainType::int(),
            buf.clone()
        )));
        assert!(type_contains_linear_id(&PlainType::sum(
            PlainType::unit(),
            buf.clone()
        )));
        assert!(type_contains_linear_id(&list_type_of(&buf)));
        assert!(type_contains_linear_id(&PlainType::resource("Zip(Buf)")));

        let mut reg = TypeRegistry::new();
        reg.register(&list_type_of(&bytes));
        reg.register(&PlainType::resource("Zip(Buf)"));
        reg.register(&receipt);
        reg.register(&PlainType::sum(PlainType::unit(), buf.clone()));
        reg.register(&PlainType::sum(handle, PlainType::int()));
        reg.register(&PlainType::tensor(PlainType::int(), buf));

        let mut c = String::new();
        reg.emit_remap_id_helpers(&mut c);

        // Non-ID types elide to `(void)v; (void)m;`.
        assert!(c.contains(
            "static inline void lam_remap_ids_List_Bytes(lam_list_Bytes_t *v, const lam_id_remap_t *m) {\n    (void)v;\n    (void)m;\n}"
        ));
        // Buf, Handle, ClosedReceipt remap IDs.
        assert!(c.contains("v->id = lam_id_remap_lookup(m, v->id);"));
        assert!(c.contains("v->handle_id = lam_id_remap_lookup(m, v->handle_id);"));
        // List and Zip use iterative loops (zero recursion).
        assert!(c.contains("for (lam_list_Buf_t cur = *v; cur != NULL; cur = cur->tail)"));
        assert!(c.contains("lam_zip_Buf_t cur = *v;\n    while (cur != NULL)"));
        // Sums guard active fields on v->tag.
        assert!(c.contains("if (v->tag != INT64_C(0)) {\n        lam_remap_ids_Buf(&v->inr, m);\n    }"));
        assert!(c.contains("if (v->tag == INT64_C(0)) {\n        lam_remap_ids_Handle(&v->u.inl, m);\n    }"));
    }
}
