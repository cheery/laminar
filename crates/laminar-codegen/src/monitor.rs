//! Monitored ISO C99 FFI contract wrappers (`--monitored-ffi`, `lam_monitored_ext_*`),
//! strictly portable 65-bit comparison arithmetic (`lam_i65_t`, zero `__int128`), and
//! Layer-2 linear-capability auditing (`specs/018-bitwise-and-monitored-c99-ffi.md` §2).

use std::collections::BTreeSet;
use std::fmt::Write;

use laminar_core::{CmpOp, Diagnostic, LinTerm, PlainType, PosTerm, RelAtom};

use crate::emit::is_codegen_builtin;
use crate::mangle::{
    extern_fn_name, extern_ret_type, format_c_str, format_i64_lit, monitored_extern_fn_name,
};
use crate::types::{
    c_type_name, classify_type, list_elem_slug, list_type_of, type_contains_linear_id, type_slug,
    CTypeKind, SumLayout, TypeRegistry, UNSUPPORTED_BLIND_SPOT,
};
use crate::{C99FfiMonitorMode, CodegenExtern, CodegenOptions, E_CODEGEN_UNSUPPORTED};

/// Returns `true` iff values of `ty` require Step-1 / Step-5 structural sanity checks
/// (`Sum` tag `∈ {0, 1}`, `!Bytes` non-negative/non-NULL invariants, `List` node len,
/// or non-NULL `Zip` tag invariants).
pub fn type_needs_structural_check(ty: &PlainType) -> bool {
    match classify_type(ty) {
        Some(CTypeKind::Bytes | CTypeKind::Sum(_) | CTypeKind::List(_) | CTypeKind::Zip(_)) => {
            true
        }
        Some(CTypeKind::Tensor(a, b)) => {
            type_needs_structural_check(&a) || type_needs_structural_check(&b)
        }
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

/// Validates all `CodegenOptions::extern_contracts` entries referenced by non-builtin
/// `externs` when `opts.monitored_ffi != C99FfiMonitorMode::Disabled`.
pub fn validate_extern_contracts(
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<(), Vec<Diagnostic>> {
    if opts.monitored_ffi == C99FfiMonitorMode::Disabled {
        return Ok(());
    }
    let mut diags = Vec::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for ext in externs {
        if is_codegen_builtin(&ext.name) || !seen.insert(ext.name.as_str()) {
            continue;
        }
        let Some(contracts) = opts.extern_contracts.get(&ext.name) else {
            continue;
        };
        if opts.monitored_ffi == C99FfiMonitorMode::RequiresAndEnsures {
            for req in &contracts.requires {
                validate_contract_atom(ext, req, false, &mut diags);
            }
        }
        for ens in &contracts.ensures {
            validate_contract_atom(ext, ens, true, &mut diags);
        }
    }
    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn validate_contract_atom(
    ext: &CodegenExtern,
    atom: &RelAtom,
    allow_out: bool,
    diags: &mut Vec<Diagnostic>,
) {
    validate_lin_term(ext, &atom.lhs, allow_out, diags);
    validate_lin_term(ext, &atom.rhs, allow_out, diags);
}

fn validate_lin_term(
    ext: &CodegenExtern,
    term: &LinTerm,
    allow_out: bool,
    diags: &mut Vec<Diagnostic>,
) {
    match term {
        LinTerm::Base(PosTerm::Const(_)) => {}
        LinTerm::Base(PosTerm::Var(reg)) | LinTerm::VarOffset { reg, .. } => {
            match lookup_contract_reg_ty(ext, reg, allow_out) {
                Ok(ty) => {
                    if !matches!(classify_type(ty), Some(CTypeKind::Int | CTypeKind::Bool)) {
                        diags.push(contract_unsupported_diag(
                            ext,
                            format!(
                                "External procedure `{}` contract variable `{reg}` has non-scalar type `{ty}`.",
                                ext.name
                            ),
                        ));
                    }
                }
                Err(msg) => diags.push(contract_unsupported_diag(ext, msg)),
            }
        }
        LinTerm::Base(PosTerm::Measure { measure, reg })
        | LinTerm::MeasureOffset { measure, reg, .. } => {
            match lookup_contract_reg_ty(ext, reg, allow_out) {
                Ok(ty) => match (measure.as_str(), classify_type(ty)) {
                    ("len", Some(CTypeKind::Buf | CTypeKind::Bytes | CTypeKind::List(_))) => {}
                    ("depth", Some(CTypeKind::Zip(_))) => {}
                    _ => diags.push(contract_unsupported_diag(
                        ext,
                        format!(
                            "External procedure `{}` contract measure `{measure}({reg})` is invalid for type `{ty}`.",
                            ext.name
                        ),
                    )),
                },
                Err(msg) => diags.push(contract_unsupported_diag(ext, msg)),
            }
        }
    }
}

fn contract_unsupported_diag(ext: &CodegenExtern, violation: String) -> Diagnostic {
    Diagnostic::new(E_CODEGEN_UNSUPPORTED, ext.span.clone(), violation)
        .with_repairs([
            "Use canonical `in_i` / `out_j` registers matching the erased `CodegenExtern` signature",
            "apply `len(...)` only to `Buf`/`!Bytes`/`List` and `depth(...)` only to `Zip`",
        ])
        .with_blind_spot(UNSUPPORTED_BLIND_SPOT)
}

fn parse_canonical_reg(reg: &str) -> Option<(bool, usize)> {
    if let Some(suffix) = reg.strip_prefix("in_") {
        if !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()) {
            return suffix.parse::<usize>().ok().map(|idx| (true, idx));
        }
    } else if let Some(suffix) = reg.strip_prefix("out_") {
        if !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()) {
            return suffix.parse::<usize>().ok().map(|idx| (false, idx));
        }
    }
    None
}

fn lookup_contract_reg_ty<'a>(
    ext: &'a CodegenExtern,
    reg: &str,
    allow_out: bool,
) -> Result<&'a PlainType, String> {
    let Some((is_in, idx)) = parse_canonical_reg(reg) else {
        return Err(format!(
            "External procedure `{}` contract references invalid canonical register `{reg}` (expected `in_i` or `out_j`).",
            ext.name
        ));
    };
    if is_in {
        ext.inputs.get(idx).ok_or_else(|| {
            format!(
                "External procedure `{}` contract register `{reg}` is out of bounds for {} input(s).",
                ext.name,
                ext.inputs.len()
            )
        })
    } else if !allow_out {
        Err(format!(
            "External procedure `{}` `requires` contract cannot reference output register `{reg}`.",
            ext.name
        ))
    } else {
        ext.outputs.get(idx).ok_or_else(|| {
            format!(
                "External procedure `{}` contract register `{reg}` is out of bounds for {} output(s).",
                ext.name,
                ext.outputs.len()
            )
        })
    }
}

/// Emits strictly portable ISO C99 monitored-FFI runtime helpers (`lam_i65_t`,
/// `lam_trap_ffi_*`, `lam_cap_list_t`, and parallel Layer-2 snapshots when `parallel`).
///
/// MUST ONLY be called when `opts.monitored_ffi != C99FfiMonitorMode::Disabled`.
pub fn emit_monitored_ffi_runtime(out: &mut String, parallel: bool, slab_pool: bool) {
    out.push_str(
        r#"/* Monitored C99 FFI runtime helpers (`specs/018-bitwise-and-monitored-c99-ffi.md` §2; strictly portable ISO C99 65-bit math) */
typedef struct {
    int64_t hi;   /* exact value = hi * 2^64 + lo; hi in {-1, 0} for any i64 + i64 */
    uint64_t lo;
} lam_i65_t;

static inline lam_i65_t lam_i65_add_i64(int64_t a, int64_t b) {
    int64_t ah = (a < 0) ? INT64_C(-1) : INT64_C(0);
    int64_t bh = (b < 0) ? INT64_C(-1) : INT64_C(0);
    uint64_t al = (uint64_t)a;
    uint64_t bl = (uint64_t)b;
    uint64_t lo = al + bl;
    int64_t carry = (lo < al) ? INT64_C(1) : INT64_C(0);
    return (lam_i65_t){ .hi = ah + bh + carry, .lo = lo };
}

static inline int lam_i65_cmp(lam_i65_t x, lam_i65_t y) {
    if (x.hi < y.hi) { return -1; }
    if (x.hi > y.hi) { return 1; }
    if (x.lo < y.lo) { return -1; }
    if (x.lo > y.lo) { return 1; }
    return 0;
}

static inline void lam_fmt_i65(FILE *stream, lam_i65_t v) {
    if (v.hi == 0) {
        fprintf(stream, "%" PRIu64, v.lo);
    } else if (v.hi == -1) {
        if (v.lo == 0) {
            fputs("-18446744073709551616", stream);
        } else {
            uint64_t mag = (uint64_t)0 - v.lo;
            fprintf(stream, "-%" PRIu64, mag);
        }
    }
}

"#,
    );

    if parallel {
        out.push_str(
            r#"static inline void lam_fmt_i65_buf(char *buf, size_t cap, lam_i65_t v) {
    if (v.hi == 0) {
        (void)snprintf(buf, cap, "%" PRIu64, v.lo);
    } else if (v.hi == -1) {
        if (v.lo == 0) {
            (void)snprintf(buf, cap, "-18446744073709551616");
        } else {
            uint64_t mag = (uint64_t)0 - v.lo;
            (void)snprintf(buf, cap, "-%" PRIu64, mag);
        }
    } else {
        (void)snprintf(buf, cap, "0");
    }
}

"#,
        );
    }

    out.push_str(
        r#"static inline void lam_wit_append(
    char *buf,
    size_t cap,
    size_t *pos,
    const char *label,
    int64_t val
) {
    if (cap == (size_t)0U || *pos >= cap - (size_t)1U) {
        return;
    }
    int n = snprintf(
        buf + *pos,
        cap - *pos,
        (*pos > (size_t)0U) ? ", %s = %" PRId64 : "%s = %" PRId64,
        label,
        val
    );
    if (n > 0) {
        size_t un = (size_t)n;
        *pos = (un >= cap - *pos) ? (cap - (size_t)1U) : (*pos + un);
    }
}

"#,
    );

    let drain_call = if slab_pool {
        "    lam_rt_pool_drain();\n"
    } else {
        ""
    };

    // lam_trap_ffi_type
    out.push_str(
        "static inline void lam_trap_ffi_type(const char *ext, const char *proc, const char *detail) {\n",
    );
    if parallel {
        out.push_str(
            r#"    lam_worker_ctx_t *ctx = lam_rt_current_worker();
    if (ctx != NULL && ctx->active) {
        (void)snprintf(
            ctx->trap_msg,
            sizeof(ctx->trap_msg),
            "LAMINAR RUNTIME TRAP [E-FFI-TYPE-MISMATCH]: host `%s` in `%s` failed structural check: %s\n",
            ext, proc, detail
        );
        ctx->trapped = true;
        longjmp(ctx->trap_jmp, 1);
    }
"#,
        );
    }
    out.push_str(
        r#"    fprintf(
        stderr,
        "LAMINAR RUNTIME TRAP [E-FFI-TYPE-MISMATCH]: host `%s` in `%s` failed structural check: %s\n",
        ext, proc, detail
    );
    lam_rt_release_frozen();
"#,
    );
    out.push_str(drain_call);
    out.push_str("    exit(1);\n}\n\n");

    // lam_trap_ffi_linear
    out.push_str(
        "static inline void lam_trap_ffi_linear(const char *ext, const char *proc, const char *detail) {\n",
    );
    if parallel {
        out.push_str(
            r#"    lam_worker_ctx_t *ctx = lam_rt_current_worker();
    if (ctx != NULL && ctx->active) {
        (void)snprintf(
            ctx->trap_msg,
            sizeof(ctx->trap_msg),
            "LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]: host `%s` in `%s` %s\n",
            ext, proc, detail
        );
        ctx->trapped = true;
        longjmp(ctx->trap_jmp, 1);
    }
"#,
        );
    }
    out.push_str(
        r#"    fprintf(
        stderr,
        "LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]: host `%s` in `%s` %s\n",
        ext, proc, detail
    );
    lam_rt_release_frozen();
"#,
    );
    out.push_str(drain_call);
    out.push_str("    exit(1);\n}\n\n");

    // lam_trap_ffi_contract
    out.push_str(
        r#"static inline void lam_trap_ffi_contract(
    const char *blame,
    const char *kind,
    const char *ext,
    const char *proc,
    const char *atom_str,
    const char *op_str,
    lam_i65_t lhs,
    lam_i65_t rhs,
    const char *witness
) {
"#,
    );
    if parallel {
        out.push_str(
            r#"    lam_worker_ctx_t *ctx = lam_rt_current_worker();
    if (ctx != NULL && ctx->active) {
        char lhs_s[32];
        char rhs_s[32];
        lam_fmt_i65_buf(lhs_s, sizeof(lhs_s), lhs);
        lam_fmt_i65_buf(rhs_s, sizeof(rhs_s), rhs);
        if (witness != NULL && witness[0] != '\0') {
            (void)snprintf(
                ctx->trap_msg,
                sizeof(ctx->trap_msg),
                "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (%s): `%s` in `%s` violated %s `%s` (`%s %s %s` is false; witness: `%s`)\n",
                blame, ext, proc, kind, atom_str, lhs_s, op_str, rhs_s, witness
            );
        } else {
            (void)snprintf(
                ctx->trap_msg,
                sizeof(ctx->trap_msg),
                "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (%s): `%s` in `%s` violated %s `%s` (`%s %s %s` is false)\n",
                blame, ext, proc, kind, atom_str, lhs_s, op_str, rhs_s
            );
        }
        ctx->trapped = true;
        longjmp(ctx->trap_jmp, 1);
    }
"#,
        );
    }
    out.push_str(
        r#"    fprintf(
        stderr,
        "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (%s): `%s` in `%s` violated %s `%s` (`",
        blame, ext, proc, kind, atom_str
    );
    lam_fmt_i65(stderr, lhs);
    fprintf(stderr, " %s ", op_str);
    lam_fmt_i65(stderr, rhs);
    if (witness != NULL && witness[0] != '\0') {
        fprintf(stderr, "` is false; witness: `%s`)\n", witness);
    } else {
        fputs("` is false)\n", stderr);
    }
    lam_rt_release_frozen();
"#,
    );
    out.push_str(drain_call);
    out.push_str("    exit(1);\n}\n\n");

    // Layer-2 flat call-local capability list (`inline_buf[16]` with heap spillover)
    out.push_str(
        r#"typedef enum {
    LAM_CAP_BUF = 0,
    LAM_CAP_HANDLE = 1,
    LAM_CAP_RECEIPT = 2
} lam_cap_tag_t;

typedef struct {
    lam_cap_tag_t tag;
    uint64_t id;
    const void *ptr;
} lam_cap_entry_t;

typedef struct {
    lam_cap_entry_t inline_buf[16];
    lam_cap_entry_t *items;
    size_t len;
    size_t cap;
} lam_cap_list_t;

static inline void lam_cap_list_init(lam_cap_list_t *list) {
    list->items = list->inline_buf;
    list->len = (size_t)0U;
    list->cap = (size_t)16U;
}

static inline void lam_cap_list_free(lam_cap_list_t *list) {
    if (list->items != list->inline_buf) {
        free(list->items);
    }
    list->items = list->inline_buf;
    list->len = (size_t)0U;
    list->cap = (size_t)16U;
}

static inline void lam_cap_list_push(
    lam_cap_list_t *list,
    lam_cap_tag_t tag,
    uint64_t id,
    const void *ptr
) {
    if (list->len == list->cap) {
        size_t next_cap = list->cap * (size_t)2U;
        if (next_cap > SIZE_MAX / sizeof(lam_cap_entry_t)) {
            lam_cap_list_free(list);
            lam_trap_oom("monitored_ffi_cap_list");
        }
        lam_cap_entry_t *next = NULL;
        if (list->items == list->inline_buf) {
            next = (lam_cap_entry_t *)malloc(next_cap * sizeof(lam_cap_entry_t));
            if (next == NULL) {
                lam_trap_oom("monitored_ffi_cap_list");
            }
            memcpy(next, list->inline_buf, list->len * sizeof(lam_cap_entry_t));
        } else {
            next = (lam_cap_entry_t *)realloc(list->items, next_cap * sizeof(lam_cap_entry_t));
            if (next == NULL) {
                lam_cap_list_free(list);
                lam_trap_oom("monitored_ffi_cap_list");
            }
        }
        list->items = next;
        list->cap = next_cap;
    }
    list->items[list->len].tag = tag;
    list->items[list->len].id = id;
    list->items[list->len].ptr = ptr;
    list->len += (size_t)1U;
}

static inline bool lam_cap_list_contains(
    const lam_cap_list_t *list,
    lam_cap_tag_t tag,
    uint64_t id
) {
    for (size_t i = (size_t)0U; i < list->len; i++) {
        if (list->items[i].tag == tag && list->items[i].id == id) {
            return true;
        }
    }
    return false;
}

"#,
    );

    if parallel {
        out.push_str(
            r#"typedef struct {
    bool in_worker;
    uint64_t pre_next_id;
    size_t pre_minted_len;
    size_t pre_live_bufs;
    size_t pre_live_handles;
    int64_t pre_live_bufs_delta;
    int64_t pre_live_handles_delta;
} lam_l2_snap_t;

static inline lam_l2_snap_t lam_l2_snap_capture(void) {
    lam_worker_ctx_t *ctx = lam_rt_current_worker();
    if (ctx != NULL && ctx->active) {
        return (lam_l2_snap_t){
            .in_worker = true,
            .pre_next_id = UINT64_C(0),
            .pre_minted_len = ctx->minted_len,
            .pre_live_bufs = (size_t)0U,
            .pre_live_handles = (size_t)0U,
            .pre_live_bufs_delta = ctx->live_bufs_delta,
            .pre_live_handles_delta = ctx->live_handles_delta
        };
    }
    return (lam_l2_snap_t){
        .in_worker = false,
        .pre_next_id = lam_rt_next_id,
        .pre_minted_len = (size_t)0U,
        .pre_live_bufs = lam_rt_live_bufs,
        .pre_live_handles = lam_rt_live_handles,
        .pre_live_bufs_delta = INT64_C(0),
        .pre_live_handles_delta = INT64_C(0)
    };
}

static inline bool lam_l2_was_minted(const lam_l2_snap_t *snap, uint64_t id) {
    if (snap->in_worker) {
        lam_worker_ctx_t *ctx = lam_rt_current_worker();
        if (ctx != NULL && ctx->active) {
            for (size_t i = snap->pre_minted_len; i < ctx->minted_len; i++) {
                if (ctx->minted_ids[i] == id) {
                    return true;
                }
            }
        }
        return false;
    }
    return snap->pre_next_id <= id && id < lam_rt_next_id;
}

static inline bool lam_l2_bufs_conserved(
    const lam_l2_snap_t *snap,
    size_t in_buf_count,
    size_t out_buf_count
) {
    if (snap->in_worker) {
        lam_worker_ctx_t *ctx = lam_rt_current_worker();
        if (ctx != NULL && ctx->active) {
            int64_t delta = ctx->live_bufs_delta - snap->pre_live_bufs_delta;
            lam_i65_t lhs = lam_i65_add_i64((int64_t)in_buf_count, delta);
            lam_i65_t rhs = lam_i65_add_i64((int64_t)out_buf_count, INT64_C(0));
            return lam_i65_cmp(lhs, rhs) == 0;
        }
        return false;
    }
    return in_buf_count + lam_rt_live_bufs == out_buf_count + snap->pre_live_bufs;
}

static inline bool lam_l2_handles_conserved(
    const lam_l2_snap_t *snap,
    size_t in_handle_count,
    size_t out_handle_count
) {
    if (snap->in_worker) {
        lam_worker_ctx_t *ctx = lam_rt_current_worker();
        if (ctx != NULL && ctx->active) {
            int64_t delta = ctx->live_handles_delta - snap->pre_live_handles_delta;
            lam_i65_t lhs = lam_i65_add_i64((int64_t)in_handle_count, delta);
            lam_i65_t rhs = lam_i65_add_i64((int64_t)out_handle_count, INT64_C(0));
            return lam_i65_cmp(lhs, rhs) == 0;
        }
        return false;
    }
    return in_handle_count + lam_rt_live_handles == out_handle_count + snap->pre_live_handles;
}

"#,
        );
    }
}

fn check_ty_fn_name(ty: &PlainType) -> String {
    format!("lam_ffi_check_ty_{}", type_slug(ty))
}

fn collect_caps_fn_name(ty: &PlainType) -> String {
    format!("lam_ffi_collect_caps_{}", type_slug(ty))
}

fn zip_depth_fn_name(elem: &PlainType) -> String {
    format!("lam_zip_depth_{}", list_elem_slug(elem))
}

/// Emits topological post-order structural-sanity, `Zip` depth, and Layer-2 linear
/// capability traversal helpers for all types registered in `type_reg`.
///
/// MUST ONLY be called when `opts.monitored_ffi != C99FfiMonitorMode::Disabled`.
pub fn emit_monitored_type_helpers(type_reg: &TypeRegistry, out: &mut String) {
    let types = type_reg.ordered_types();
    if types.is_empty() {
        return;
    }
    out.push_str(
        "/* Monitored FFI structural-sanity, zipper-depth, and Layer-2 capability helpers */\n",
    );
    let mut emitted_zip_depths: BTreeSet<String> = BTreeSet::new();
    for ty in types {
        emit_check_ty_helper(ty, out);
        if let Some(CTypeKind::Zip(elem)) = classify_type(ty) {
            let elem_slug = list_elem_slug(&elem);
            if emitted_zip_depths.insert(elem_slug.clone()) {
                let _ = writeln!(
                    out,
                    "static inline int64_t lam_zip_depth_{elem_slug}(lam_zip_{elem_slug}_t z) {{"
                );
                let _ = writeln!(out, "    int64_t depth = INT64_C(0);");
                let _ = writeln!(out, "    lam_zip_{elem_slug}_t cur = z;");
                let _ = writeln!(out, "    while (cur != NULL && cur->tag == INT64_C(1)) {{");
                let _ = writeln!(out, "        if (depth < INT64_MAX) {{");
                let _ = writeln!(out, "            depth += INT64_C(1);");
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "        cur = cur->u.next.rest;");
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    return depth;");
                let _ = writeln!(out, "}}\n");
            }
        }
        emit_collect_caps_helper(ty, out);
    }
}

fn emit_check_ty_helper(ty: &PlainType, out: &mut String) {
    let fname = check_ty_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(out, "static inline const char *{fname}({cty} v) {{");
    if !type_needs_structural_check(ty) {
        let _ = writeln!(out, "    (void)v;");
        let _ = writeln!(out, "    return NULL;");
        let _ = writeln!(out, "}}\n");
        return;
    }
    match classify_type(ty) {
        Some(CTypeKind::Bytes) => {
            let _ = writeln!(
                out,
                "    if (v.len < INT64_C(0) || v.offset < INT64_C(0) || (v.len > INT64_C(0) && v.data == NULL)) {{"
            );
            let _ = writeln!(
                out,
                "        return \"corrupted `!Bytes` header (len < 0, offset < 0, or len > 0 with NULL data)\";"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Tensor(a, b)) => {
            let mut used = false;
            if type_needs_structural_check(&a) {
                used = true;
                let _ = writeln!(out, "    const char *_err_fst = {}(v.fst);", check_ty_fn_name(&a));
                let _ = writeln!(out, "    if (_err_fst != NULL) {{ return _err_fst; }}");
            }
            if type_needs_structural_check(&b) {
                used = true;
                let _ = writeln!(out, "    const char *_err_snd = {}(v.snd);", check_ty_fn_name(&b));
                let _ = writeln!(out, "    if (_err_snd != NULL) {{ return _err_snd; }}");
            }
            if !used {
                let _ = writeln!(out, "    (void)v;");
            }
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Sum(layout)) => {
            let _ = writeln!(out, "    if (v.tag != INT64_C(0) && v.tag != INT64_C(1)) {{");
            let _ = writeln!(out, "        return \"invalid sum tag (expected 0 or 1)\";");
            let _ = writeln!(out, "    }}");
            match layout {
                SumLayout::BothUnit => {}
                SumLayout::LeftUnit(b) => {
                    if type_needs_structural_check(&b) {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(1)) {{");
                        let _ = writeln!(out, "        return {}(v.inr);", check_ty_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                }
                SumLayout::RightUnit(a) => {
                    if type_needs_structural_check(&a) {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        return {}(v.inl);", check_ty_fn_name(&a));
                        let _ = writeln!(out, "    }}");
                    }
                }
                SumLayout::General(a, b) => {
                    if type_needs_structural_check(&a) {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                        let _ = writeln!(out, "        return {}(v.u.inl);", check_ty_fn_name(&a));
                        let _ = writeln!(out, "    }}");
                    }
                    if type_needs_structural_check(&b) {
                        let _ = writeln!(out, "    if (v.tag == INT64_C(1)) {{");
                        let _ = writeln!(out, "        return {}(v.u.inr);", check_ty_fn_name(&b));
                        let _ = writeln!(out, "    }}");
                    }
                }
            }
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(
                out,
                "    for (lam_list_{elem_slug}_t cur = v; cur != NULL; cur = cur->tail) {{"
            );
            let _ = writeln!(out, "        if (cur->len <= INT64_C(0)) {{");
            let _ = writeln!(out, "            return \"corrupted `List` node (non-positive len)\";");
            let _ = writeln!(out, "        }}");
            if type_needs_structural_check(&elem) {
                let _ = writeln!(
                    out,
                    "        const char *_err = {}(cur->head);",
                    check_ty_fn_name(&elem)
                );
                let _ = writeln!(out, "        if (_err != NULL) {{ return _err; }}");
            }
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Zip(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    if (v == NULL) {{");
            let _ = writeln!(out, "        return \"NULL `Zip` pointer\";");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    lam_zip_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        if (cur->tag == INT64_C(0)) {{");
            let _ = writeln!(
                out,
                "            return {}(cur->u.tail);",
                check_ty_fn_name(&list_ty)
            );
            let _ = writeln!(out, "        }} else if (cur->tag == INT64_C(1)) {{");
            if type_needs_structural_check(&elem) {
                let _ = writeln!(
                    out,
                    "            const char *_err = {}(cur->u.next.head);",
                    check_ty_fn_name(&elem)
                );
                let _ = writeln!(out, "            if (_err != NULL) {{ return _err; }}");
            }
            let _ = writeln!(out, "            cur = cur->u.next.rest;");
            let _ = writeln!(out, "            if (cur == NULL) {{");
            let _ = writeln!(out, "                return \"NULL `Zip` continuation pointer\";");
            let _ = writeln!(out, "            }}");
            let _ = writeln!(out, "        }} else {{");
            let _ = writeln!(out, "            return \"invalid `Zip` tag (expected 0 or 1)\";");
            let _ = writeln!(out, "        }}");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return NULL;");
        }
        _ => {
            let _ = writeln!(out, "    (void)v;");
            let _ = writeln!(out, "    return NULL;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_collect_caps_helper(ty: &PlainType, out: &mut String) {
    let fname = collect_caps_fn_name(ty);
    let cty = c_type_name(ty);
    let _ = writeln!(
        out,
        "static inline const char *{fname}({cty} v, lam_cap_list_t *caps, size_t *buf_cnt, size_t *handle_cnt, bool validate_out) {{"
    );
    if !type_contains_linear_id(ty) {
        let _ = writeln!(out, "    (void)v;");
        let _ = writeln!(out, "    (void)caps;");
        let _ = writeln!(out, "    (void)buf_cnt;");
        let _ = writeln!(out, "    (void)handle_cnt;");
        let _ = writeln!(out, "    (void)validate_out;");
        let _ = writeln!(out, "    return NULL;");
        let _ = writeln!(out, "}}\n");
        return;
    }
    match classify_type(ty) {
        Some(CTypeKind::Buf) => {
            let _ = writeln!(out, "    (void)handle_cnt;");
            let _ = writeln!(out, "    if (validate_out) {{");
            let _ = writeln!(out, "        if (v.data == NULL || v.id == UINT64_C(0)) {{");
            let _ = writeln!(
                out,
                "            return \"returned corrupted or NULL linear `lam_buf_t` capability (data=NULL or id=0)\";"
            );
            let _ = writeln!(out, "        }}");
            let _ = writeln!(out, "        if (v.len < INT64_C(0) || v.cap < v.len) {{");
            let _ = writeln!(
                out,
                "            return \"returned corrupted linear `lam_buf_t` capability (invalid len/cap bounds)\";"
            );
            let _ = writeln!(out, "        }}");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    lam_cap_list_push(caps, LAM_CAP_BUF, v.id, (const void *)v.data);"
            );
            let _ = writeln!(out, "    *buf_cnt += (size_t)1U;");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Handle) => {
            let _ = writeln!(out, "    (void)buf_cnt;");
            let _ = writeln!(out, "    if (validate_out && v.id == UINT64_C(0)) {{");
            let _ = writeln!(
                out,
                "        return \"returned corrupted linear `lam_handle_t` capability (id=0)\";"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    lam_cap_list_push(caps, LAM_CAP_HANDLE, v.id, NULL);");
            let _ = writeln!(out, "    *handle_cnt += (size_t)1U;");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Receipt) => {
            let _ = writeln!(out, "    (void)buf_cnt;");
            let _ = writeln!(out, "    (void)handle_cnt;");
            let _ = writeln!(
                out,
                "    if (validate_out && (v.id == UINT64_C(0) || v.handle_id == UINT64_C(0))) {{"
            );
            let _ = writeln!(
                out,
                "        return \"returned corrupted linear `lam_receipt_t` capability (id=0 or handle_id=0)\";"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    lam_cap_list_push(caps, LAM_CAP_RECEIPT, v.id, NULL);");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Tensor(a, b)) => {
            if type_contains_linear_id(&a) {
                let _ = writeln!(
                    out,
                    "    const char *_err_fst = {}(v.fst, caps, buf_cnt, handle_cnt, validate_out);",
                    collect_caps_fn_name(&a)
                );
                let _ = writeln!(out, "    if (_err_fst != NULL) {{ return _err_fst; }}");
            }
            if type_contains_linear_id(&b) {
                let _ = writeln!(
                    out,
                    "    const char *_err_snd = {}(v.snd, caps, buf_cnt, handle_cnt, validate_out);",
                    collect_caps_fn_name(&b)
                );
                let _ = writeln!(out, "    if (_err_snd != NULL) {{ return _err_snd; }}");
            }
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Sum(layout)) => match layout {
            SumLayout::BothUnit => {
                let _ = writeln!(out, "    (void)v; (void)caps; (void)buf_cnt; (void)handle_cnt; (void)validate_out;");
                let _ = writeln!(out, "    return NULL;");
            }
            SumLayout::LeftUnit(b) => {
                let _ = writeln!(out, "    if (v.tag != INT64_C(0)) {{");
                let _ = writeln!(
                    out,
                    "        return {}(v.inr, caps, buf_cnt, handle_cnt, validate_out);",
                    collect_caps_fn_name(&b)
                );
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    return NULL;");
            }
            SumLayout::RightUnit(a) => {
                let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                let _ = writeln!(
                    out,
                    "        return {}(v.inl, caps, buf_cnt, handle_cnt, validate_out);",
                    collect_caps_fn_name(&a)
                );
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    return NULL;");
            }
            SumLayout::General(a, b) => {
                if type_contains_linear_id(&a) {
                    let _ = writeln!(out, "    if (v.tag == INT64_C(0)) {{");
                    let _ = writeln!(
                        out,
                        "        return {}(v.u.inl, caps, buf_cnt, handle_cnt, validate_out);",
                        collect_caps_fn_name(&a)
                    );
                    let _ = writeln!(out, "    }}");
                }
                if type_contains_linear_id(&b) {
                    let _ = writeln!(out, "    if (v.tag != INT64_C(0)) {{");
                    let _ = writeln!(
                        out,
                        "        return {}(v.u.inr, caps, buf_cnt, handle_cnt, validate_out);",
                        collect_caps_fn_name(&b)
                    );
                    let _ = writeln!(out, "    }}");
                }
                let _ = writeln!(out, "    return NULL;");
            }
        },
        Some(CTypeKind::List(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let _ = writeln!(
                out,
                "    for (lam_list_{elem_slug}_t cur = v; cur != NULL; cur = cur->tail) {{"
            );
            let _ = writeln!(
                out,
                "        const char *_err = {}(cur->head, caps, buf_cnt, handle_cnt, validate_out);",
                collect_caps_fn_name(&elem)
            );
            let _ = writeln!(out, "        if (_err != NULL) {{ return _err; }}");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return NULL;");
        }
        Some(CTypeKind::Zip(elem)) => {
            let elem_slug = list_elem_slug(&elem);
            let list_ty = list_type_of(&elem);
            let _ = writeln!(out, "    lam_zip_{elem_slug}_t cur = v;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(out, "        if (cur->tag == INT64_C(0)) {{");
            let _ = writeln!(
                out,
                "            return {}(cur->u.tail, caps, buf_cnt, handle_cnt, validate_out);",
                collect_caps_fn_name(&list_ty)
            );
            let _ = writeln!(out, "        }}");
            let _ = writeln!(
                out,
                "        const char *_err = {}(cur->u.next.head, caps, buf_cnt, handle_cnt, validate_out);",
                collect_caps_fn_name(&elem)
            );
            let _ = writeln!(out, "        if (_err != NULL) {{ return _err; }}");
            let _ = writeln!(out, "        cur = cur->u.next.rest;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return NULL;");
        }
        _ => {
            let _ = writeln!(out, "    (void)v; (void)caps; (void)buf_cnt; (void)handle_cnt; (void)validate_out;");
            let _ = writeln!(out, "    return NULL;");
        }
    }
    let _ = writeln!(out, "}}\n");
}

/// Emits `static inline <RetTy> lam_monitored_ext_<slug>(..., const char *lam_caller_proc)`
/// contract-monitoring shims for every non-builtin `CodegenExtern` (`specs/018` §2.4).
///
/// Emits nothing when `opts.monitored_ffi == C99FfiMonitorMode::Disabled`.
pub fn emit_monitored_extern_wrappers(
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
    parallel: bool,
    out: &mut String,
) {
    if opts.monitored_ffi == C99FfiMonitorMode::Disabled {
        return;
    }

    let mut emitted: BTreeSet<&str> = BTreeSet::new();
    let mut non_builtins: Vec<&CodegenExtern> = Vec::new();
    for ext in externs {
        if is_codegen_builtin(&ext.name) || !emitted.insert(ext.name.as_str()) {
            continue;
        }
        non_builtins.push(ext);
    }
    if non_builtins.is_empty() {
        return;
    }

    out.push_str(
        "/* Monitored C99 FFI contract wrappers (`lam_monitored_ext_*`, specs/018 §2.4) */\n",
    );
    for ext in non_builtins {
        emit_one_monitored_wrapper(ext, opts, parallel, out);
    }
}

#[derive(Clone, Debug)]
struct CapturedMeasure {
    label: String,
    var_name: String,
}

fn measure_kind_of(ty: &PlainType) -> Option<&'static str> {
    match classify_type(ty) {
        Some(CTypeKind::Int | CTypeKind::Bool) => Some("scalar"),
        Some(CTypeKind::Buf | CTypeKind::Bytes | CTypeKind::List(_)) => Some("len"),
        Some(CTypeKind::Zip(_)) => Some("depth"),
        _ => None,
    }
}

fn pre_var_name(ty: &PlainType, idx: usize) -> Option<String> {
    match measure_kind_of(ty)? {
        "scalar" => Some(format!("_pre_in_{idx}")),
        "len" => Some(format!("_pre_len_in_{idx}")),
        "depth" => Some(format!("_pre_depth_in_{idx}")),
        _ => None,
    }
}

fn post_var_name(ty: &PlainType, idx: usize) -> Option<String> {
    match measure_kind_of(ty)? {
        "scalar" => Some(format!("_post_out_{idx}")),
        "len" => Some(format!("_post_len_out_{idx}")),
        "depth" => Some(format!("_post_depth_out_{idx}")),
        _ => None,
    }
}

fn emit_one_monitored_wrapper(
    ext: &CodegenExtern,
    opts: &CodegenOptions,
    parallel: bool,
    out: &mut String,
) {
    let ret_str = match ext.outputs.len() {
        0 => "void".to_string(),
        1 => c_type_name(&ext.outputs[0]),
        _ => extern_ret_type(&ext.name),
    };
    let wrapper_fn = monitored_extern_fn_name(&ext.name);
    let raw_fn = extern_fn_name(&ext.name);
    let ext_cstr = format_c_str(&ext.name);

    let _ = write!(out, "static inline {ret_str} {wrapper_fn}(");
    for (idx, ty) in ext.inputs.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{} r_in_{idx}", c_type_name(ty));
    }
    if !ext.inputs.is_empty() {
        out.push_str(", ");
    }
    out.push_str("const char *lam_caller_proc) {\n");

    let contracts = opts.extern_contracts.get(&ext.name);
    let check_requires = opts.monitored_ffi == C99FfiMonitorMode::RequiresAndEnsures
        && contracts.is_some_and(|c| !c.requires.is_empty());
    let check_ensures = contracts.is_some_and(|c| !c.ensures.is_empty());
    let has_linear = ext.inputs.iter().any(type_contains_linear_id)
        || ext.outputs.iter().any(type_contains_linear_id);
    let any_in_sanity = ext.inputs.iter().any(type_needs_structural_check);
    let any_out_sanity = ext.outputs.iter().any(type_needs_structural_check);
    let uses_caller_proc =
        any_in_sanity || any_out_sanity || has_linear || check_requires || check_ensures;

    if !uses_caller_proc {
        out.push_str("    (void)lam_caller_proc;\n");
    }

    // Step 1: Input Structural Sanity (`E-FFI-TYPE-MISMATCH`)
    for (idx, ty) in ext.inputs.iter().enumerate() {
        if type_needs_structural_check(ty) {
            let _ = writeln!(
                out,
                "    {{ const char *_err = {}(r_in_{idx}); if (_err != NULL) {{ lam_trap_ffi_type({ext_cstr}, lam_caller_proc, _err); }} }}",
                check_ty_fn_name(ty)
            );
        }
    }

    // Step 2: Zero-Copy Stack `PreCallSnapshot` & Layer-2 Ledger Snapshot
    let mut pre_witness_items: Vec<CapturedMeasure> = Vec::new();
    if check_requires || check_ensures {
        for (idx, ty) in ext.inputs.iter().enumerate() {
            if let Some(var_name) = pre_var_name(ty, idx) {
                match classify_type(ty) {
                    Some(CTypeKind::Int) => {
                        let _ = writeln!(out, "    int64_t {var_name} = r_in_{idx};");
                        pre_witness_items.push(CapturedMeasure {
                            label: format!("in_{idx}"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Bool) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = r_in_{idx} ? INT64_C(1) : INT64_C(0);"
                        );
                        pre_witness_items.push(CapturedMeasure {
                            label: format!("in_{idx}"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Buf | CTypeKind::Bytes) => {
                        let _ = writeln!(out, "    int64_t {var_name} = r_in_{idx}.len;");
                        pre_witness_items.push(CapturedMeasure {
                            label: format!("len(in_{idx})"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::List(_)) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = (r_in_{idx} != NULL) ? r_in_{idx}->len : INT64_C(0);"
                        );
                        pre_witness_items.push(CapturedMeasure {
                            label: format!("len(in_{idx})"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Zip(elem)) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = {}(r_in_{idx});",
                            zip_depth_fn_name(&elem)
                        );
                        pre_witness_items.push(CapturedMeasure {
                            label: format!("depth(in_{idx})"),
                            var_name,
                        });
                    }
                    _ => {}
                }
            }
        }
    }

    if has_linear {
        if parallel {
            out.push_str("    lam_l2_snap_t _l2_snap = lam_l2_snap_capture();\n");
        } else {
            out.push_str("    uint64_t _pre_next_id = lam_rt_next_id;\n");
            out.push_str("    size_t _pre_live_bufs = lam_rt_live_bufs;\n");
            out.push_str("    size_t _pre_live_handles = lam_rt_live_handles;\n");
        }
        out.push_str("    lam_cap_list_t _in_caps;\n");
        out.push_str("    lam_cap_list_init(&_in_caps);\n");
        out.push_str("    size_t _in_buf_count = (size_t)0U;\n");
        out.push_str("    size_t _in_handle_count = (size_t)0U;\n");
        for (idx, ty) in ext.inputs.iter().enumerate() {
            if type_contains_linear_id(ty) {
                let _ = writeln!(
                    out,
                    "    (void){}(r_in_{idx}, &_in_caps, &_in_buf_count, &_in_handle_count, false);",
                    collect_caps_fn_name(ty)
                );
            }
        }
    }

    // Step 3: Entry `requires` Check (`RequiresAndEnsures` only, `ContractBlame::Caller`)
    if check_requires {
        if let Some(c) = contracts {
            for req in &c.requires {
                emit_contract_check(
                    ext,
                    req,
                    "caller",
                    "precondition",
                    &pre_witness_items,
                    has_linear,
                    out,
                );
            }
        }
    }

    // Step 4: Raw Foreign C Invocation
    let raw_args: Vec<String> = (0..ext.inputs.len()).map(|i| format!("r_in_{i}")).collect();
    let raw_call = format!("{raw_fn}({})", raw_args.join(", "));
    match ext.outputs.len() {
        0 => {
            let _ = writeln!(out, "    {raw_call};");
        }
        1 => {
            let _ = writeln!(out, "    {} _out_0 = {raw_call};", c_type_name(&ext.outputs[0]));
        }
        _ => {
            let _ = writeln!(out, "    {ret_str} _ret = {raw_call};");
        }
    }

    let out_expr = |j: usize| -> String {
        if ext.outputs.len() == 1 {
            "_out_0".to_string()
        } else {
            format!("_ret.out_{j}")
        }
    };

    // Step 5: Output Structural Sanity (`E-FFI-TYPE-MISMATCH`)
    for (idx, ty) in ext.outputs.iter().enumerate() {
        if type_needs_structural_check(ty) {
            let oe = out_expr(idx);
            let free_in = if has_linear {
                "lam_cap_list_free(&_in_caps); "
            } else {
                ""
            };
            let _ = writeln!(
                out,
                "    {{ const char *_err = {}({oe}); if (_err != NULL) {{ {free_in}lam_trap_ffi_type({ext_cstr}, lam_caller_proc, _err); }} }}",
                check_ty_fn_name(ty)
            );
        }
    }

    // Step 6: Layer-2 Linear Capability Audit (`E-FFI-LINEAR-VIOLATION`, strictly before Step 7)
    if has_linear {
        out.push_str("    lam_cap_list_t _out_caps;\n");
        out.push_str("    lam_cap_list_init(&_out_caps);\n");
        out.push_str("    size_t _out_buf_count = (size_t)0U;\n");
        out.push_str("    size_t _out_handle_count = (size_t)0U;\n");

        // 6.1 Structural validity & collection
        for (idx, ty) in ext.outputs.iter().enumerate() {
            if type_contains_linear_id(ty) {
                let oe = out_expr(idx);
                let _ = writeln!(
                    out,
                    "    {{ const char *_err = {}({oe}, &_out_caps, &_out_buf_count, &_out_handle_count, true); if (_err != NULL) {{ lam_cap_list_free(&_in_caps); lam_cap_list_free(&_out_caps); lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, _err); }} }}",
                    collect_caps_fn_name(ty)
                );
            }
        }

        // 6.2 Unit multiplicity & pointer aliasing
        let _ = writeln!(out, "    for (size_t _i = (size_t)0U; _i < _out_caps.len; _i++) {{");
        let _ = writeln!(
            out,
            "        for (size_t _j = _i + (size_t)1U; _j < _out_caps.len; _j++) {{"
        );
        let _ = writeln!(
            out,
            "            if (_out_caps.items[_i].tag == _out_caps.items[_j].tag && _out_caps.items[_i].id == _out_caps.items[_j].id) {{"
        );
        let _ = writeln!(out, "                lam_cap_list_free(&_in_caps);");
        let _ = writeln!(out, "                lam_cap_list_free(&_out_caps);");
        let _ = writeln!(
            out,
            "                lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"returned aliased duplicate linear capability ID\");"
        );
        let _ = writeln!(out, "            }}");
        let _ = writeln!(
            out,
            "            if (_out_caps.items[_i].tag == LAM_CAP_BUF && _out_caps.items[_j].tag == LAM_CAP_BUF && _out_caps.items[_i].ptr == _out_caps.items[_j].ptr) {{"
        );
        let _ = writeln!(out, "                lam_cap_list_free(&_in_caps);");
        let _ = writeln!(out, "                lam_cap_list_free(&_out_caps);");
        let _ = writeln!(
            out,
            "                lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"returned aliased `lam_buf_t` sharing identical backing `.data` pointer\");"
        );
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");

        // 6.3 Provenance check
        let _ = writeln!(out, "    for (size_t _i = (size_t)0U; _i < _out_caps.len; _i++) {{");
        let _ = writeln!(out, "        lam_cap_entry_t _c = _out_caps.items[_i];");
        let minted_cond = if parallel {
            "lam_l2_was_minted(&_l2_snap, _c.id)"
        } else {
            "(_pre_next_id <= _c.id && _c.id < lam_rt_next_id)"
        };
        let _ = writeln!(
            out,
            "        if (!lam_cap_list_contains(&_in_caps, _c.tag, _c.id) && !{minted_cond}) {{"
        );
        let _ = writeln!(out, "            lam_cap_list_free(&_in_caps);");
        let _ = writeln!(out, "            lam_cap_list_free(&_out_caps);");
        let _ = writeln!(
            out,
            "            lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"returned forged or stashed linear capability ID\");"
        );
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");

        // 6.4 Exact linear conservation counts
        if parallel {
            let _ = writeln!(
                out,
                "    if (!lam_l2_bufs_conserved(&_l2_snap, _in_buf_count, _out_buf_count)) {{"
            );
            let _ = writeln!(out, "        lam_cap_list_free(&_in_caps);");
            let _ = writeln!(out, "        lam_cap_list_free(&_out_caps);");
            let _ = writeln!(
                out,
                "        lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"violated linear `Buf` conservation (leaked input, forged allocation, or resurrected freed buffer)\");"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    if (!lam_l2_handles_conserved(&_l2_snap, _in_handle_count, _out_handle_count)) {{"
            );
            let _ = writeln!(out, "        lam_cap_list_free(&_in_caps);");
            let _ = writeln!(out, "        lam_cap_list_free(&_out_caps);");
            let _ = writeln!(
                out,
                "        lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"violated linear `Handle` conservation (leaked input, forged handle, or resurrected closed handle)\");"
            );
            let _ = writeln!(out, "    }}");
        } else {
            let _ = writeln!(out, "    (void)_pre_next_id;");
            let _ = writeln!(
                out,
                "    if (_in_buf_count + lam_rt_live_bufs != _out_buf_count + _pre_live_bufs) {{"
            );
            let _ = writeln!(out, "        lam_cap_list_free(&_in_caps);");
            let _ = writeln!(out, "        lam_cap_list_free(&_out_caps);");
            let _ = writeln!(
                out,
                "        lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"violated linear `Buf` conservation (leaked input, forged allocation, or resurrected freed buffer)\");"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    if (_in_handle_count + lam_rt_live_handles != _out_handle_count + _pre_live_handles) {{"
            );
            let _ = writeln!(out, "        lam_cap_list_free(&_in_caps);");
            let _ = writeln!(out, "        lam_cap_list_free(&_out_caps);");
            let _ = writeln!(
                out,
                "        lam_trap_ffi_linear({ext_cstr}, lam_caller_proc, \"violated linear `Handle` conservation (leaked input, forged handle, or resurrected closed handle)\");"
            );
            let _ = writeln!(out, "    }}");
        }
        out.push_str("    lam_cap_list_free(&_in_caps);\n");
        out.push_str("    lam_cap_list_free(&_out_caps);\n");
    }

    // Step 7: Layer-3 `ensures` Postcondition Monitor (`ContractBlame::Host`)
    if check_ensures {
        let mut full_witness_items = pre_witness_items;
        for (idx, ty) in ext.outputs.iter().enumerate() {
            if let Some(var_name) = post_var_name(ty, idx) {
                let oe = out_expr(idx);
                match classify_type(ty) {
                    Some(CTypeKind::Int) => {
                        let _ = writeln!(out, "    int64_t {var_name} = {oe};");
                        full_witness_items.push(CapturedMeasure {
                            label: format!("out_{idx}"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Bool) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = {oe} ? INT64_C(1) : INT64_C(0);"
                        );
                        full_witness_items.push(CapturedMeasure {
                            label: format!("out_{idx}"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Buf | CTypeKind::Bytes) => {
                        let _ = writeln!(out, "    int64_t {var_name} = {oe}.len;");
                        full_witness_items.push(CapturedMeasure {
                            label: format!("len(out_{idx})"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::List(_)) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = ({oe} != NULL) ? {oe}->len : INT64_C(0);"
                        );
                        full_witness_items.push(CapturedMeasure {
                            label: format!("len(out_{idx})"),
                            var_name,
                        });
                    }
                    Some(CTypeKind::Zip(elem)) => {
                        let _ = writeln!(
                            out,
                            "    int64_t {var_name} = {}({oe});",
                            zip_depth_fn_name(&elem)
                        );
                        full_witness_items.push(CapturedMeasure {
                            label: format!("depth(out_{idx})"),
                            var_name,
                        });
                    }
                    _ => {}
                }
            }
        }
        if let Some(c) = contracts {
            for ens in &c.ensures {
                emit_contract_check(
                    ext,
                    ens,
                    "host",
                    "postcondition",
                    &full_witness_items,
                    false,
                    out,
                );
            }
        }
    }

    // Step 8: Return
    match ext.outputs.len() {
        0 => {}
        1 => {
            out.push_str("    return _out_0;\n");
        }
        _ => {
            out.push_str("    return _ret;\n");
        }
    }
    out.push_str("}\n\n");
}

fn emit_contract_check(
    ext: &CodegenExtern,
    atom: &RelAtom,
    blame: &str,
    kind: &str,
    witness_items: &[CapturedMeasure],
    free_in_caps_on_trap: bool,
    out: &mut String,
) {
    let lhs_expr = emit_lin_term_i65(ext, &atom.lhs);
    let rhs_expr = emit_lin_term_i65(ext, &atom.rhs);
    let op_str = cmp_op_c_str(atom.op);
    let atom_infix = format_rel_atom_infix(atom);
    let ext_cstr = format_c_str(&ext.name);

    out.push_str("    {\n");
    let _ = writeln!(out, "        lam_i65_t _lhs = {lhs_expr};");
    let _ = writeln!(out, "        lam_i65_t _rhs = {rhs_expr};");
    let _ = writeln!(out, "        if (!(lam_i65_cmp(_lhs, _rhs) {op_str} 0)) {{");
    if free_in_caps_on_trap {
        out.push_str("            lam_cap_list_free(&_in_caps);\n");
    }
    if witness_items.is_empty() {
        let _ = writeln!(
            out,
            "            lam_trap_ffi_contract({}, {}, {ext_cstr}, lam_caller_proc, {}, {}, _lhs, _rhs, \"\");",
            format_c_str(blame),
            format_c_str(kind),
            format_c_str(&atom_infix),
            format_c_str(op_str),
        );
    } else {
        out.push_str("            char _wit[512];\n");
        out.push_str("            size_t _wpos = (size_t)0U;\n");
        out.push_str("            _wit[0] = '\\0';\n");
        for item in witness_items {
            let _ = writeln!(
                out,
                "            lam_wit_append(_wit, sizeof(_wit), &_wpos, {}, {});",
                format_c_str(&item.label),
                item.var_name
            );
        }
        let _ = writeln!(
            out,
            "            lam_trap_ffi_contract({}, {}, {ext_cstr}, lam_caller_proc, {}, {}, _lhs, _rhs, _wit);",
            format_c_str(blame),
            format_c_str(kind),
            format_c_str(&atom_infix),
            format_c_str(op_str),
        );
    }
    out.push_str("        }\n");
    out.push_str("    }\n");
}

fn emit_lin_term_i65(ext: &CodegenExtern, term: &LinTerm) -> String {
    match term {
        LinTerm::Base(PosTerm::Const(c)) => {
            format!("lam_i65_add_i64({}, INT64_C(0))", format_i64_lit(*c))
        }
        LinTerm::Base(PosTerm::Var(reg)) => {
            let v = resolve_captured_var(ext, reg);
            format!("lam_i65_add_i64({v}, INT64_C(0))")
        }
        LinTerm::Base(PosTerm::Measure { reg, .. }) => {
            let v = resolve_captured_var(ext, reg);
            format!("lam_i65_add_i64({v}, INT64_C(0))")
        }
        LinTerm::VarOffset { reg, offset } => {
            let v = resolve_captured_var(ext, reg);
            format!("lam_i65_add_i64({v}, {})", format_i64_lit(*offset))
        }
        LinTerm::MeasureOffset { reg, offset, .. } => {
            let v = resolve_captured_var(ext, reg);
            format!("lam_i65_add_i64({v}, {})", format_i64_lit(*offset))
        }
    }
}

fn resolve_captured_var(ext: &CodegenExtern, reg: &str) -> String {
    let (is_in, idx) = parse_canonical_reg(reg).expect("validated canonical contract register");
    if is_in {
        pre_var_name(&ext.inputs[idx], idx).expect("validated input measure/scalar")
    } else {
        post_var_name(&ext.outputs[idx], idx).expect("validated output measure/scalar")
    }
}

fn cmp_op_c_str(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

fn format_lin_term_safe(term: &LinTerm) -> String {
    match term {
        LinTerm::Base(p) => p.to_string(),
        LinTerm::VarOffset { reg, offset } => {
            if *offset >= 0 {
                format!("{reg} + {offset}")
            } else {
                format!("{reg} - {}", i128::from(*offset).unsigned_abs())
            }
        }
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => {
            if *offset >= 0 {
                format!("{measure}({reg}) + {offset}")
            } else {
                format!("{measure}({reg}) - {}", i128::from(*offset).unsigned_abs())
            }
        }
    }
}

/// Formats a [`RelAtom`] in canonical infix notation (`lhs <op> rhs`) matching
/// `laminar-lpvm`'s `HostContractViolation` diagnostics.
pub fn format_rel_atom_infix(atom: &RelAtom) -> String {
    format!(
        "{} {} {}",
        format_lin_term_safe(&atom.lhs),
        atom.op,
        format_lin_term_safe(&atom.rhs)
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use laminar_core::{CmpOp, LinTerm, PlainType, PosTerm, ProcContracts, RelAtom, Span};

    use super::{format_rel_atom_infix, validate_extern_contracts};
    use crate::{C99FfiMonitorMode, CodegenExtern, CodegenOptions, E_CODEGEN_UNSUPPORTED};

    #[test]
    fn format_rel_atom_infix_handles_offsets_and_i64_min() {
        let a = RelAtom {
            op: CmpOp::Le,
            lhs: LinTerm::VarOffset {
                reg: "in_0".into(),
                offset: 1,
            },
            rhs: LinTerm::Base(PosTerm::Const(i64::MAX)),
        };
        assert_eq!(format_rel_atom_infix(&a), "in_0 + 1 <= 9223372036854775807");

        let b = RelAtom {
            op: CmpOp::Ge,
            lhs: LinTerm::MeasureOffset {
                measure: "len".into(),
                reg: "out_1".into(),
                offset: i64::MIN,
            },
            rhs: LinTerm::Base(PosTerm::Const(0)),
        };
        assert_eq!(
            format_rel_atom_infix(&b),
            "len(out_1) - 9223372036854775808 >= 0"
        );
    }

    #[test]
    fn validate_extern_contracts_rejects_invalid_registers_and_measures() {
        let ext = CodegenExtern {
            name: "bad_ext".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![PlainType::resource("Buf")],
            span: Span::synthetic("bad_ext"),
        };
        let mut contracts = BTreeMap::new();
        contracts.insert(
            "bad_ext".into(),
            ProcContracts {
                requires: vec![RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Const(0)),
                    rhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                }],
                ensures: vec![
                    RelAtom {
                        op: CmpOp::Le,
                        lhs: LinTerm::Base(PosTerm::Measure {
                            measure: "len".into(),
                            reg: "in_0".into(),
                        }),
                        rhs: LinTerm::Base(PosTerm::Const(4)),
                    },
                    RelAtom {
                        op: CmpOp::Le,
                        lhs: LinTerm::Base(PosTerm::Measure {
                            measure: "depth".into(),
                            reg: "out_0".into(),
                        }),
                        rhs: LinTerm::Base(PosTerm::Const(1)),
                    },
                ],
                decreases: None,
            },
        );
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
            .with_extern_contracts(contracts);
        let diags = validate_extern_contracts(&[ext], &opts).expect_err("invalid contracts rejected");
        assert_eq!(diags.len(), 3);
        assert!(diags.iter().all(|d| d.code == E_CODEGEN_UNSUPPORTED));
    }
}
