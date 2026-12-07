//! `LPVM_L` to ISO C99 procedure lowering: validation, static `!Bytes` interning,
//! multi-output ABIs, factored `switch_cmp` guard trees (`T02`), direct self-tail-call
//! `while (1)` loops, and `OverflowSafeSet`-guided fast/checked `i64` arithmetic
//! (`specs/012-c99-codegen.md` §3–§5).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use laminar_core::{
    CmpOp, Diagnostic, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, Span,
    TypedReg,
};

use crate::mangle::{
    extern_fn_name, extern_ret_type, format_c_str, format_i64_lit, monitored_extern_fn_name,
    proc_fn_name, proc_ret_type, reg_var_name,
};
use crate::tco::{
    analyze_tail_call_sccs, tco_frame_field, tco_frame_type, tco_ret_type, tco_run_fn,
    tco_tag_type, tco_tag_variant, MutualTcoScc, TailCallPlan,
};
use crate::types::{
    c_type_name, classify_type, list_elem_type, pack_cons_fn, pack_zhere_fn, pack_znext_fn,
    validate_type, zipper_elem_type, CTypeKind, SumLayout, TypeRegistry, UNSUPPORTED_BLIND_SPOT,
};
use crate::{C99FfiMonitorMode, CodegenExtern, OverflowSafeSet, E_CODEGEN_UNSUPPORTED};

/// Returns `true` iff `name` is a built-in `LPVM_L` primitive lowered inline by
/// `laminar-codegen` (`specs/012-c99-codegen.md` §5.1).
pub fn is_codegen_builtin(name: &str) -> bool {
    matches!(
        name,
        "const_int"
            | "const_bool"
            | "const_bytes"
            | "copy_int"
            | "copy_bool"
            | "add_int"
            | "sub_int"
            | "mul_int"
            | "neg_int"
            | "div_int"
            | "mod_int"
            | "wrapping_add_i64"
            | "wrapping_sub_i64"
            | "wrapping_mul_i64"
            | "bitand_i64"
            | "bitor_i64"
            | "bitxor_i64"
            | "shl_i64"
            | "lshr_i64"
            | "rotr_i64"
            | "alloc_buf"
            | "len_buf"
            | "get_buf"
            | "set_buf"
            | "append_int"
            | "append_bytes"
            | "len_bytes"
            | "get_byte"
            | "eq_bytes"
            | "slice_bytes"
            | "compact_bytes"
            | "freeze_buf"
            | "free_buf"
            | "checksum_and_free"
            | "close_handle"
            | "pack_nil"
            | "len_list"
            | "pack_cons"
            | "unpack_cons"
            | "pack_zhere"
            | "pack_znext"
            | "unpack_zhere"
            | "unpack_znext"
            | "inspect_ztag"
    )
}

/// Returns `true` iff `op` belongs to the 6-op fixed-width `i64` arithmetic family
/// governed by `OverflowSafeSet` (`specs/011-fixed-width-overflow.md` §2.1 & `specs/012` §4.1).
pub fn is_arith_op(op: &str) -> bool {
    matches!(
        op,
        "add_int" | "sub_int" | "mul_int" | "neg_int" | "div_int" | "mod_int"
    )
}

/// Deterministic file-scope pool of non-empty static `!Bytes` constant arrays.
#[derive(Clone, Debug, Default)]
pub struct BytesLiteralPool {
    index_by_bytes: BTreeMap<Vec<u8>, usize>,
    ordered: Vec<Vec<u8>>,
}

impl BytesLiteralPool {
    /// Creates an empty pool.
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns `bytes`; returns `None` for empty `b""` (which lowers to `lam_bytes_empty()`).
    pub fn intern(&mut self, bytes: &[u8]) -> Option<usize> {
        if bytes.is_empty() {
            return None;
        }
        if let Some(&id) = self.index_by_bytes.get(bytes) {
            return Some(id);
        }
        let id = self.ordered.len();
        let owned = bytes.to_vec();
        self.index_by_bytes.insert(owned.clone(), id);
        self.ordered.push(owned);
        Some(id)
    }

    /// Looks up an already-interned non-empty byte literal expression.
    pub fn expr_for(&self, bytes: &[u8]) -> String {
        if bytes.is_empty() {
            return "lam_bytes_empty()".to_string();
        }
        let id = self
            .index_by_bytes
            .get(bytes)
            .copied()
            .expect("all byte literals interned before emission");
        format!(
            "(lam_bytes_t){{ .data = lam_k_bytes_{id}, .offset = 0, .len = {}, .slab = NULL }}",
            format_i64_lit(bytes.len() as i64)
        )
    }

    /// Emits all `static const int64_t lam_k_bytes_<id>[<k>]` arrays at file scope.
    pub fn emit_decls(&self, out: &mut String) {
        if self.ordered.is_empty() {
            return;
        }
        out.push_str("/* Static immutable `!Bytes` literal tables */\n");
        for (id, bytes) in self.ordered.iter().enumerate() {
            let _ = write!(
                out,
                "static const int64_t lam_k_bytes_{id}[{}] = {{ ",
                bytes.len()
            );
            for (idx, &b) in bytes.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "INT64_C({b})");
            }
            out.push_str(" };\n");
        }
        out.push('\n');
    }
}

/// Validates all types, calls, and primitives across `module` and `externs`, collecting
/// deterministic `E-CODEGEN-UNSUPPORTED` diagnostics before any C99 text is emitted.
pub fn validate_module_and_externs(
    module: &LpvmModule,
    externs: &[CodegenExtern],
) -> Result<(), Vec<Diagnostic>> {
    let mut diags = Vec::new();

    let mut proc_map: BTreeMap<&str, &LpvmProc> = BTreeMap::new();
    for proc_ir in &module.procs {
        proc_map.insert(proc_ir.name.as_str(), proc_ir);
    }

    let mut extern_map: BTreeMap<&str, &CodegenExtern> = BTreeMap::new();
    for ext in externs {
        if is_codegen_builtin(&ext.name) {
            continue;
        }
        extern_map.insert(ext.name.as_str(), ext);
        for (idx, ty) in ext.inputs.iter().enumerate() {
            let ctx = format!("External procedure `{}` parameter #{idx}", ext.name);
            if let Err(d) = validate_type(ty, &ctx, &ext.span) {
                diags.push(*d);
            }
        }
        for (idx, ty) in ext.outputs.iter().enumerate() {
            let ctx = format!("External procedure `{}` output #{idx}", ext.name);
            if let Err(d) = validate_type(ty, &ctx, &ext.span) {
                diags.push(*d);
            }
        }
    }

    for proc_ir in &module.procs {
        let mut reg_types: BTreeMap<String, PlainType> = BTreeMap::new();
        for inp in &proc_ir.inputs {
            let ctx = format!(
                "Procedure `{}` parameter `{} : {}`",
                proc_ir.name, inp.name, inp.ty
            );
            if let Err(d) = validate_type(&inp.ty, &ctx, &proc_ir.span) {
                diags.push(*d);
            }
            reg_types.insert(inp.name.clone(), inp.ty.clone());
        }
        for out_reg in &proc_ir.outputs {
            let ctx = format!(
                "Procedure `{}` output `{} : {}`",
                proc_ir.name, out_reg.name, out_reg.ty
            );
            if let Err(d) = validate_type(&out_reg.ty, &ctx, &proc_ir.span) {
                diags.push(*d);
            }
        }
        validate_body(
            proc_ir,
            &proc_ir.body,
            &proc_map,
            &extern_map,
            &mut reg_types,
            &mut diags,
        );
    }

    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn validate_body(
    proc_ir: &LpvmProc,
    body: &LpvmBody,
    proc_map: &BTreeMap<&str, &LpvmProc>,
    extern_map: &BTreeMap<&str, &CodegenExtern>,
    reg_types: &mut BTreeMap<String, PlainType>,
    diags: &mut Vec<Diagnostic>,
) {
    for goal in &body.goals {
        for def in goal.defined_regs() {
            let ctx = format!(
                "Procedure `{}` register `{} : {}`",
                proc_ir.name, def.name, def.ty
            );
            if let Err(d) = validate_type(&def.ty, &ctx, &proc_ir.span) {
                diags.push(*d);
            }
        }
        validate_goal(proc_ir, goal, proc_map, extern_map, reg_types, diags);
        for def in goal.defined_regs() {
            reg_types.insert(def.name.clone(), def.ty.clone());
        }
    }

    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        let mut true_types = reg_types.clone();
        validate_body(proc_ir, on_true, proc_map, extern_map, &mut true_types, diags);
        let mut false_types = reg_types.clone();
        validate_body(proc_ir, on_false, proc_map, extern_map, &mut false_types, diags);
    }
}

fn validate_goal(
    proc_ir: &LpvmProc,
    goal: &LpvmGoal,
    proc_map: &BTreeMap<&str, &LpvmProc>,
    extern_map: &BTreeMap<&str, &CodegenExtern>,
    reg_types: &BTreeMap<String, PlainType>,
    diags: &mut Vec<Diagnostic>,
) {
    match goal {
        LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } => {
            if is_codegen_builtin(op) {
                validate_builtin_arity(proc_ir, op, inputs.len(), outputs, reg_types, diags);
            } else if let Some(ext) = extern_map.get(op.as_str()) {
                if ext.inputs.len() != inputs.len() || ext.outputs.len() != outputs.len() {
                    diags.push(unsupported_diag(
                        &proc_ir.span,
                        format!(
                            "Procedure `{}` calls external `{op}` with arity ({} ; {}), expected ({} ; {}).",
                            proc_ir.name,
                            inputs.len(),
                            outputs.len(),
                            ext.inputs.len(),
                            ext.outputs.len()
                        ),
                    ));
                }
            } else {
                diags.push(unsupported_diag(
                    &proc_ir.span,
                    format!(
                        "Procedure `{}` invokes unrecognized primitive `{op}` not in built-ins or declared `externs`.",
                        proc_ir.name
                    ),
                ));
            }
        }
        LpvmGoal::Call {
            callee,
            inputs,
            outputs,
        } => {
            if let Some(target) = proc_map.get(callee.as_str()) {
                if target.inputs.len() != inputs.len() || target.outputs.len() != outputs.len() {
                    diags.push(unsupported_diag(
                        &proc_ir.span,
                        format!(
                            "Procedure `{}` calls `{callee}` with arity ({} ; {}), expected ({} ; {}).",
                            proc_ir.name,
                            inputs.len(),
                            outputs.len(),
                            target.inputs.len(),
                            target.outputs.len()
                        ),
                    ));
                }
            } else if is_codegen_builtin(callee) {
                validate_builtin_arity(proc_ir, callee, inputs.len(), outputs, reg_types, diags);
            } else if let Some(ext) = extern_map.get(callee.as_str()) {
                if ext.inputs.len() != inputs.len() || ext.outputs.len() != outputs.len() {
                    diags.push(unsupported_diag(
                        &proc_ir.span,
                        format!(
                            "Procedure `{}` calls external `{callee}` with arity ({} ; {}), expected ({} ; {}).",
                            proc_ir.name,
                            inputs.len(),
                            outputs.len(),
                            ext.inputs.len(),
                            ext.outputs.len()
                        ),
                    ));
                }
            } else {
                diags.push(unsupported_diag(
                    &proc_ir.span,
                    format!(
                        "Procedure `{}` calls unrecognized procedure `{callee}` not defined in module, built-ins, or `externs`.",
                        proc_ir.name
                    ),
                ));
            }
        }
        LpvmGoal::AssertCmp { .. } => {}
        LpvmGoal::InspectTag { sum_in, .. }
        | LpvmGoal::UnpackInl { sum_in, .. }
        | LpvmGoal::UnpackInr { sum_in, .. } => {
            if let Some(ty) = reg_types.get(sum_in) {
                if !matches!(classify_type(ty), Some(CTypeKind::Sum(_))) {
                    diags.push(unsupported_diag(
                        &proc_ir.span,
                        format!(
                            "Procedure `{}` applies sum operation to non-sum register `{sum_in} : {ty}`.",
                            proc_ir.name
                        ),
                    ));
                }
            }
        }
        LpvmGoal::PackInl { sum_out, .. } | LpvmGoal::PackInr { sum_out, .. } => {
            if !matches!(classify_type(&sum_out.ty), Some(CTypeKind::Sum(_))) {
                diags.push(unsupported_diag(
                    &proc_ir.span,
                    format!(
                        "Procedure `{}` packs non-sum output register `{} : {}`.",
                        proc_ir.name, sum_out.name, sum_out.ty
                    ),
                ));
            }
        }
        LpvmGoal::PackPair { pair_out, .. } => {
            if !matches!(classify_type(&pair_out.ty), Some(CTypeKind::Tensor(_, _))) {
                diags.push(unsupported_diag(
                    &proc_ir.span,
                    format!(
                        "Procedure `{}` packs non-pair output register `{} : {}`.",
                        proc_ir.name, pair_out.name, pair_out.ty
                    ),
                ));
            }
        }
        LpvmGoal::UnpackPair { pair_in, .. } => {
            if let Some(ty) = reg_types.get(pair_in) {
                if !matches!(classify_type(ty), Some(CTypeKind::Tensor(_, _))) {
                    diags.push(unsupported_diag(
                        &proc_ir.span,
                        format!(
                            "Procedure `{}` unpacks non-pair register `{pair_in} : {ty}`.",
                            proc_ir.name
                        ),
                    ));
                }
            }
        }
    }
}

fn validate_builtin_arity(
    proc_ir: &LpvmProc,
    op: &str,
    in_len: usize,
    outputs: &[TypedReg],
    _reg_types: &BTreeMap<String, PlainType>,
    diags: &mut Vec<Diagnostic>,
) {
    let ok = match op {
        "const_int" | "const_bool" | "const_bytes" | "copy_int" | "copy_bool" | "neg_int"
        | "len_bytes" | "compact_bytes" | "freeze_buf" | "checksum_and_free" | "pack_zhere"
        | "unpack_zhere" => in_len == 1 && outputs.len() == 1,
        "add_int" | "sub_int" | "mul_int" | "div_int" | "mod_int" | "wrapping_add_i64"
        | "wrapping_sub_i64" | "wrapping_mul_i64" | "bitand_i64" | "bitor_i64" | "bitxor_i64"
        | "shl_i64" | "lshr_i64" | "rotr_i64" | "append_int" | "append_bytes" | "get_byte"
        | "eq_bytes" | "pack_cons" | "pack_znext" => {
            in_len == 2 && outputs.len() == 1
        }
        "slice_bytes" | "set_buf" => in_len == 3 && outputs.len() == 1,
        "alloc_buf" => in_len <= 1 && outputs.len() == 1,
        "free_buf" => in_len == 1 && outputs.is_empty(),
        "len_buf" | "len_list" | "unpack_cons" | "unpack_znext" | "inspect_ztag" => {
            in_len == 1 && outputs.len() == 2
        }
        "get_buf" => in_len == 2 && outputs.len() == 2,
        "close_handle" => in_len == 1 && outputs.len() <= 1,
        "pack_nil" => in_len == 0 && outputs.len() == 1,
        _ => false,
    };
    if !ok {
        diags.push(unsupported_diag(
            &proc_ir.span,
            format!(
                "Procedure `{}` calls built-in primitive `{op}` with unsupported arity ({in_len} ; {}).",
                proc_ir.name,
                outputs.len()
            ),
        ));
    }
}

fn unsupported_diag(span: &Span, violation: String) -> Diagnostic {
    Diagnostic::new(E_CODEGEN_UNSUPPORTED, span.clone(), violation)
        .with_repairs([
            "Replace unsupported types, arities, or unregistered primitives before C99 code generation",
            "declare external host functions in `externs` with valid ground plain types",
        ])
        .with_blind_spot(UNSUPPORTED_BLIND_SPOT)
}

/// Registers every `PlainType` and interns every non-empty `LpvmVal::Bytes` literal
/// occurring across `module` and `externs`.
pub fn collect_module_types_and_literals(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    type_reg: &mut TypeRegistry,
    bytes_pool: &mut BytesLiteralPool,
) {
    for ext in externs {
        if is_codegen_builtin(&ext.name) {
            continue;
        }
        for ty in &ext.inputs {
            type_reg.register(ty);
        }
        for ty in &ext.outputs {
            type_reg.register(ty);
        }
    }
    for proc_ir in &module.procs {
        for inp in &proc_ir.inputs {
            type_reg.register(&inp.ty);
        }
        for out_reg in &proc_ir.outputs {
            type_reg.register(&out_reg.ty);
        }
        collect_body_types_and_literals(&proc_ir.body, type_reg, bytes_pool);
    }
}

fn collect_body_types_and_literals(
    body: &LpvmBody,
    type_reg: &mut TypeRegistry,
    bytes_pool: &mut BytesLiteralPool,
) {
    for goal in &body.goals {
        for def in goal.defined_regs() {
            type_reg.register(&def.ty);
        }
        match goal {
            LpvmGoal::PrimOp { inputs, .. } | LpvmGoal::Call { inputs, .. } => {
                for v in inputs {
                    if let LpvmVal::Bytes(b) = v {
                        bytes_pool.intern(b);
                    }
                }
            }
            LpvmGoal::PackInl {
                in_val: Some(LpvmVal::Bytes(b)),
                ..
            }
            | LpvmGoal::PackInr {
                in_val: Some(LpvmVal::Bytes(b)),
                ..
            } => {
                bytes_pool.intern(b);
            }
            LpvmGoal::PackPair { left, right, .. } => {
                if let LpvmVal::Bytes(b) = left {
                    bytes_pool.intern(b);
                }
                if let LpvmVal::Bytes(b) = right {
                    bytes_pool.intern(b);
                }
            }
            _ => {}
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_body_types_and_literals(on_true, type_reg, bytes_pool);
        collect_body_types_and_literals(on_false, type_reg, bytes_pool);
    }
}

/// Emits multi-output `lam_ret_ext_*_t` structs and `extern` C99 prototypes for
/// non-builtin foreign procedures (`specs/012-c99-codegen.md` §5.1).
pub fn emit_extern_prototypes(externs: &[CodegenExtern], out: &mut String) {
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

    out.push_str("/* Foreign `extern proc` C99 prototypes */\n");
    for ext in &non_builtins {
        if ext.outputs.len() >= 2 {
            let ret_ty = extern_ret_type(&ext.name);
            let _ = writeln!(out, "typedef struct {{");
            for (idx, ty) in ext.outputs.iter().enumerate() {
                let _ = writeln!(out, "    {} out_{idx};", c_type_name(ty));
            }
            let _ = writeln!(out, "}} {ret_ty};\n");
        }
    }
    for ext in &non_builtins {
        let ret_str = match ext.outputs.len() {
            0 => "void".to_string(),
            1 => c_type_name(&ext.outputs[0]),
            _ => extern_ret_type(&ext.name),
        };
        let fn_name = extern_fn_name(&ext.name);
        let _ = write!(out, "extern {ret_str} {fn_name}(");
        if ext.inputs.is_empty() {
            out.push_str("void");
        } else {
            for (idx, ty) in ext.inputs.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{} r_in_{idx}", c_type_name(ty));
            }
        }
        out.push_str(");\n");
    }
    out.push('\n');
}

/// Emits multi-output `lam_ret_<slug>_t` structs and forward declarations for all `LpvmProc`s.
pub fn emit_proc_decls(module: &LpvmModule, out: &mut String) {
    if module.procs.is_empty() {
        return;
    }
    out.push_str("/* Defined Laminar procedure return structs & forward prototypes */\n");
    for proc_ir in &module.procs {
        if proc_ir.outputs.len() >= 2 {
            let ret_ty = proc_ret_type(&proc_ir.name);
            let _ = writeln!(out, "typedef struct {{");
            for (idx, reg) in proc_ir.outputs.iter().enumerate() {
                let _ = writeln!(out, "    {} out_{idx};", c_type_name(&reg.ty));
            }
            let _ = writeln!(out, "}} {ret_ty};\n");
        }
    }
    for proc_ir in &module.procs {
        emit_proc_signature(proc_ir, out);
        out.push_str(";\n");
    }
    out.push('\n');
}

fn emit_proc_signature(proc_ir: &LpvmProc, out: &mut String) {
    let ret_str = match proc_ir.outputs.len() {
        0 => "void".to_string(),
        1 => c_type_name(&proc_ir.outputs[0].ty),
        _ => proc_ret_type(&proc_ir.name),
    };
    let fn_name = proc_fn_name(&proc_ir.name);
    let _ = write!(out, "{ret_str} {fn_name}(");
    if proc_ir.inputs.is_empty() {
        out.push_str("void");
    } else {
        for (idx, inp) in proc_ir.inputs.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{} {}", c_type_name(&inp.ty), reg_var_name(&inp.name));
        }
    }
    out.push(')');
}

/// Emits C99 function definitions for every `LpvmProc` in `module`, fusing multi-procedure
/// mutually tail-recursive SCCs into tagged `switch` trampolines (`specs/016-wrapping-compact-tco.md` §3).
pub fn emit_proc_defs(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    overflow_safe: &OverflowSafeSet,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    emit_proc_defs_with_monitor(
        module,
        externs,
        overflow_safe,
        bytes_pool,
        C99FfiMonitorMode::Disabled,
        out,
    );
}

/// Emits C99 function definitions for every `LpvmProc` in `module`, routing non-builtin
/// foreign calls through `lam_monitored_ext_<slug>` when `monitored_ffi != Disabled`
/// (`specs/018-bitwise-and-monitored-c99-ffi.md` §2.1).
pub fn emit_proc_defs_with_monitor(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    overflow_safe: &OverflowSafeSet,
    bytes_pool: &BytesLiteralPool,
    monitored_ffi: C99FfiMonitorMode,
    out: &mut String,
) {
    let mut defined_procs: BTreeMap<&str, &LpvmProc> = BTreeMap::new();
    for p in &module.procs {
        defined_procs.insert(p.name.as_str(), p);
    }
    let mut extern_map: BTreeMap<&str, &CodegenExtern> = BTreeMap::new();
    for ext in externs {
        if !is_codegen_builtin(&ext.name) {
            extern_map.insert(ext.name.as_str(), ext);
        }
    }

    let tco_plan = analyze_tail_call_sccs(module);
    let env = ModuleEmitEnv {
        module,
        plan: &tco_plan,
        defined_procs: &defined_procs,
        extern_map: &extern_map,
        overflow_safe,
        bytes_pool,
        monitored_ffi,
    };

    for scc in &tco_plan.mutual_sccs {
        emit_mutual_tco_trampoline(&env, scc, out);
    }

    for (proc_idx, proc_ir) in module.procs.iter().enumerate() {
        if let Some(scc_id) = tco_plan.proc_to_scc[proc_idx] {
            emit_mutual_tco_wrapper(proc_ir, &tco_plan.mutual_sccs[scc_id], out);
        } else {
            let mut ctx = ProcEmitCtx {
                proc_ir,
                defined_procs: env.defined_procs,
                extern_map: env.extern_map,
                overflow_safe: env.overflow_safe,
                bytes_pool: env.bytes_pool,
                monitored_ffi: env.monitored_ffi,
                tco_mode: EmitTcoMode::Standalone,
                call_tmp_counter: 0,
                out,
            };
            ctx.emit_proc();
        }
    }
}

struct ModuleEmitEnv<'a> {
    module: &'a LpvmModule,
    plan: &'a TailCallPlan,
    defined_procs: &'a BTreeMap<&'a str, &'a LpvmProc>,
    extern_map: &'a BTreeMap<&'a str, &'a CodegenExtern>,
    overflow_safe: &'a OverflowSafeSet,
    bytes_pool: &'a BytesLiteralPool,
    monitored_ffi: C99FfiMonitorMode,
}

fn emit_mutual_tco_trampoline(env: &ModuleEmitEnv<'_>, scc: &MutualTcoScc, out: &mut String) {
    let module = env.module;
    let plan = env.plan;
    let rep = &module.procs[scc.members[0]];
    let tag_ty = tco_tag_type(scc.scc_id);
    let run_fn = tco_run_fn(scc.scc_id);

    let _ = writeln!(
        out,
        "/* Mutual-TCO SCC #{} tagged switch trampoline (specs/016-wrapping-compact-tco.md §3) */",
        scc.scc_id
    );

    // 1. Dispatch tag enum.
    let _ = writeln!(out, "typedef enum {{");
    for (ord, &member_idx) in scc.members.iter().enumerate() {
        let member = &module.procs[member_idx];
        let comma = if ord + 1 < scc.members.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "    {} = {ord}{comma}",
            tco_tag_variant(scc.scc_id, &member.name)
        );
    }
    let _ = writeln!(out, "}} {tag_ty};\n");

    // 2. Shared trampoline return type.
    let ret_str = match scc.output_arity {
        0 => "void".to_string(),
        1 => c_type_name(&rep.outputs[0].ty),
        _ => {
            let ret_ty = tco_ret_type(scc.scc_id);
            let _ = writeln!(out, "typedef struct {{");
            for (idx, reg) in rep.outputs.iter().enumerate() {
                let _ = writeln!(out, "    {} out_{idx};", c_type_name(&reg.ty));
            }
            let _ = writeln!(out, "}} {ret_ty};\n");
            ret_ty
        }
    };

    // 3. Zero-empty-union parameter frame (omitted iff every SCC member takes 0 inputs).
    if scc.has_any_inputs {
        let frame_ty = tco_frame_type(scc.scc_id);
        let _ = writeln!(out, "typedef union {{");
        for &member_idx in &scc.members {
            let member = &module.procs[member_idx];
            if member.inputs.is_empty() {
                continue;
            }
            let _ = writeln!(out, "    struct {{");
            for (idx, inp) in member.inputs.iter().enumerate() {
                let _ = writeln!(out, "        {} a_{idx};", c_type_name(&inp.ty));
            }
            let _ = writeln!(out, "    }} {};", tco_frame_field(&member.name));
        }
        let _ = writeln!(out, "}} {frame_ty};\n");
        let _ = writeln!(
            out,
            "static {ret_str} {run_fn}({tag_ty} _tag, {frame_ty} *_frame) {{"
        );
    } else {
        let _ = writeln!(out, "static {ret_str} {run_fn}({tag_ty} _tag) {{");
    }

    // 4. Tagged switch loop body.
    out.push_str("    while (1) {\n");
    out.push_str("        switch (_tag) {\n");
    for &member_idx in &scc.members {
        let member = &module.procs[member_idx];
        let tag_variant = tco_tag_variant(scc.scc_id, &member.name);
        let _ = writeln!(out, "            case {tag_variant}: {{");

        if !member.inputs.is_empty() {
            let field = tco_frame_field(&member.name);
            for (idx, inp) in member.inputs.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "                {} {} = _frame->{field}.a_{idx};",
                    c_type_name(&inp.ty),
                    reg_var_name(&inp.name)
                );
            }
        }

        let tco_mode = EmitTcoMode::MutualScc {
            scc,
            proc_idx: member_idx,
            module,
            plan,
        };
        let mut body_reads = BTreeSet::new();
        collect_body_reads(&member.body, member, tco_mode, &mut body_reads);
        for inp in &member.inputs {
            if !body_reads.contains(inp.name.as_str()) {
                let _ = writeln!(out, "                (void){};", reg_var_name(&inp.name));
            }
        }

        let mut reg_types: BTreeMap<String, PlainType> = BTreeMap::new();
        for inp in &member.inputs {
            reg_types.insert(inp.name.clone(), inp.ty.clone());
        }
        let mut branch_path = Vec::new();
        let mut ctx = ProcEmitCtx {
            proc_ir: member,
            defined_procs: env.defined_procs,
            extern_map: env.extern_map,
            overflow_safe: env.overflow_safe,
            bytes_pool: env.bytes_pool,
            monitored_ffi: env.monitored_ffi,
            tco_mode,
            call_tmp_counter: 0,
            out,
        };
        ctx.emit_body(&member.body, 4, &mut branch_path, &mut reg_types);
        out.push_str("            }\n");
    }

    let _ = writeln!(out, "            default:");
    let _ = writeln!(
        out,
        "                lam_trap_variant(\"tco_dispatch\", {});",
        format_c_str(&rep.name)
    );
    let _ = writeln!(out, "                continue;");
    out.push_str("        }\n");
    out.push_str("    }\n");
    out.push_str("}\n\n");
}

fn emit_mutual_tco_wrapper(proc_ir: &LpvmProc, scc: &MutualTcoScc, out: &mut String) {
    emit_proc_signature(proc_ir, out);
    out.push_str(" {\n");

    let tag_variant = tco_tag_variant(scc.scc_id, &proc_ir.name);
    let run_fn = tco_run_fn(scc.scc_id);

    let call_expr = if scc.has_any_inputs {
        let frame_ty = tco_frame_type(scc.scc_id);
        let _ = writeln!(out, "    {frame_ty} _frame;");
        if !proc_ir.inputs.is_empty() {
            let field = tco_frame_field(&proc_ir.name);
            for (idx, inp) in proc_ir.inputs.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "    _frame.{field}.a_{idx} = {};",
                    reg_var_name(&inp.name)
                );
            }
        }
        format!("{run_fn}({tag_variant}, &_frame)")
    } else {
        format!("{run_fn}({tag_variant})")
    };

    match proc_ir.outputs.len() {
        0 => {
            let _ = writeln!(out, "    {call_expr};");
        }
        1 => {
            let _ = writeln!(out, "    return {call_expr};");
        }
        n => {
            let tco_ret = tco_ret_type(scc.scc_id);
            let proc_ret = proc_ret_type(&proc_ir.name);
            let _ = writeln!(out, "    {tco_ret} _res = {call_expr};");
            let _ = write!(out, "    return ({proc_ret}){{ ");
            for idx in 0..n {
                if idx > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, ".out_{idx} = _res.out_{idx}");
            }
            out.push_str(" };\n");
        }
    }

    out.push_str("}\n\n");
}

#[derive(Clone, Copy)]
enum EmitTcoMode<'a> {
    Standalone,
    MutualScc {
        scc: &'a MutualTcoScc,
        proc_idx: usize,
        module: &'a LpvmModule,
        plan: &'a TailCallPlan,
    },
}

enum ActiveTailJump {
    SelfLoop,
    MutualScc { target_idx: usize },
}

struct ProcEmitCtx<'a> {
    proc_ir: &'a LpvmProc,
    defined_procs: &'a BTreeMap<&'a str, &'a LpvmProc>,
    extern_map: &'a BTreeMap<&'a str, &'a CodegenExtern>,
    overflow_safe: &'a OverflowSafeSet,
    bytes_pool: &'a BytesLiteralPool,
    monitored_ffi: C99FfiMonitorMode,
    tco_mode: EmitTcoMode<'a>,
    call_tmp_counter: usize,
    out: &'a mut String,
}

impl<'a> ProcEmitCtx<'a> {
    fn emit_proc(&mut self) {
        emit_proc_signature(self.proc_ir, self.out);
        self.out.push_str(" {\n");

        let has_tco = body_has_self_tail_call(&self.proc_ir.body, self.proc_ir);
        let mut body_reads = BTreeSet::new();
        collect_body_reads(
            &self.proc_ir.body,
            self.proc_ir,
            self.tco_mode,
            &mut body_reads,
        );

        for inp in &self.proc_ir.inputs {
            if !body_reads.contains(inp.name.as_str()) {
                let _ = writeln!(self.out, "    (void){};", reg_var_name(&inp.name));
            }
        }

        let mut reg_types: BTreeMap<String, PlainType> = BTreeMap::new();
        for inp in &self.proc_ir.inputs {
            reg_types.insert(inp.name.clone(), inp.ty.clone());
        }

        let mut branch_path = Vec::new();
        if has_tco {
            self.out.push_str("    while (1) {\n");
            self.emit_body(&self.proc_ir.body, 2, &mut branch_path, &mut reg_types);
            self.out.push_str("    }\n");
        } else {
            self.emit_body(&self.proc_ir.body, 1, &mut branch_path, &mut reg_types);
        }

        self.out.push_str("}\n\n");
    }

    fn emit_body(
        &mut self,
        body: &LpvmBody,
        indent_level: usize,
        branch_path: &mut Vec<bool>,
        reg_types: &mut BTreeMap<String, PlainType>,
    ) {
        let pad = "    ".repeat(indent_level);
        let tail_jump = match self.tco_mode {
            EmitTcoMode::Standalone => {
                if is_direct_self_tail_call_leaf(body, self.proc_ir) {
                    Some(ActiveTailJump::SelfLoop)
                } else {
                    None
                }
            }
            EmitTcoMode::MutualScc {
                scc,
                proc_idx,
                module,
                plan,
            } => plan
                .intra_scc_tail_target(body, proc_idx, scc.scc_id, module)
                .map(|target_idx| ActiveTailJump::MutualScc { target_idx }),
        };
        let regular_goal_count = if tail_jump.is_some() {
            body.goals.len() - 1
        } else {
            body.goals.len()
        };

        for (goal_idx, goal) in body.goals[..regular_goal_count].iter().enumerate() {
            let mut downstream_reads = BTreeSet::new();
            collect_tail_reads(
                body,
                goal_idx + 1,
                self.proc_ir,
                self.tco_mode,
                &mut downstream_reads,
            );
            self.emit_goal(goal, goal_idx, branch_path, reg_types, &pad);
            for def in goal.defined_regs() {
                reg_types.insert(def.name.clone(), def.ty.clone());
                if !downstream_reads.contains(def.name.as_str()) {
                    let _ = writeln!(self.out, "{pad}(void){};", reg_var_name(&def.name));
                }
            }
        }

        match &body.end {
            LpvmEnd::Done => match tail_jump {
                Some(ActiveTailJump::SelfLoop) => {
                    let tail_call = body.goals.last().expect("tco leaf has final Call");
                    if let LpvmGoal::Call { inputs: args, .. } = tail_call {
                        for (idx, (param, arg)) in
                            self.proc_ir.inputs.iter().zip(args.iter()).enumerate()
                        {
                            let _ = writeln!(
                                self.out,
                                "{pad}{} _next_{idx} = {};",
                                c_type_name(&param.ty),
                                self.emit_val(arg)
                            );
                        }
                        for (idx, param) in self.proc_ir.inputs.iter().enumerate() {
                            let _ = writeln!(
                                self.out,
                                "{pad}{} = _next_{idx};",
                                reg_var_name(&param.name)
                            );
                        }
                        let _ = writeln!(self.out, "{pad}continue;");
                    }
                }
                Some(ActiveTailJump::MutualScc { target_idx }) => {
                    if let EmitTcoMode::MutualScc { scc, module, .. } = self.tco_mode {
                        let target = &module.procs[target_idx];
                        let tail_call = body.goals.last().expect("mutual tco leaf has final Call");
                        if let LpvmGoal::Call { inputs: args, .. } = tail_call {
                            if !target.inputs.is_empty() {
                                for (idx, (param, arg)) in
                                    target.inputs.iter().zip(args.iter()).enumerate()
                                {
                                    let _ = writeln!(
                                        self.out,
                                        "{pad}{} _next_{idx} = {};",
                                        c_type_name(&param.ty),
                                        self.emit_val(arg)
                                    );
                                }
                                let field = tco_frame_field(&target.name);
                                for idx in 0..target.inputs.len() {
                                    let _ = writeln!(
                                        self.out,
                                        "{pad}_frame->{field}.a_{idx} = _next_{idx};"
                                    );
                                }
                            }
                            let _ = writeln!(
                                self.out,
                                "{pad}_tag = {};",
                                tco_tag_variant(scc.scc_id, &target.name)
                            );
                            let _ = writeln!(self.out, "{pad}continue;");
                        }
                    }
                }
                None => {
                    self.emit_return(&pad);
                }
            },
            LpvmEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true,
                on_false,
            } => {
                let cond = self.emit_cmp(*op, lhs, rhs, reg_types);
                let _ = writeln!(self.out, "{pad}if ({cond}) {{");
                branch_path.push(true);
                let mut true_types = reg_types.clone();
                self.emit_body(on_true, indent_level + 1, branch_path, &mut true_types);
                branch_path.pop();
                let _ = writeln!(self.out, "{pad}}} else {{");
                branch_path.push(false);
                let mut false_types = reg_types.clone();
                self.emit_body(on_false, indent_level + 1, branch_path, &mut false_types);
                branch_path.pop();
                let _ = writeln!(self.out, "{pad}}}");
            }
        }
    }

    fn emit_return(&mut self, pad: &str) {
        match self.proc_ir.outputs.len() {
            0 => {
                let _ = writeln!(self.out, "{pad}return;");
            }
            1 => {
                let _ = writeln!(
                    self.out,
                    "{pad}return {};",
                    reg_var_name(&self.proc_ir.outputs[0].name)
                );
            }
            _ => {
                let ret_ty = match self.tco_mode {
                    EmitTcoMode::MutualScc { scc, .. } => tco_ret_type(scc.scc_id),
                    EmitTcoMode::Standalone => proc_ret_type(&self.proc_ir.name),
                };
                let _ = write!(self.out, "{pad}return ({ret_ty}){{ ");
                for (idx, out_reg) in self.proc_ir.outputs.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(
                        self.out,
                        ".out_{idx} = {}",
                        reg_var_name(&out_reg.name)
                    );
                }
                self.out.push_str(" };\n");
            }
        }
    }

    fn emit_goal(
        &mut self,
        goal: &LpvmGoal,
        goal_idx: usize,
        branch_path: &[bool],
        reg_types: &BTreeMap<String, PlainType>,
        pad: &str,
    ) {
        let proc_str = format_c_str(&self.proc_ir.name);
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                if is_codegen_builtin(op) {
                    let safe_arith = is_arith_op(op)
                        && self.overflow_safe.contains(&(
                            self.proc_ir.name.clone(),
                            branch_path.to_vec(),
                            goal_idx,
                        ));
                    self.emit_builtin(op, inputs, outputs, safe_arith, pad);
                } else {
                    self.emit_foreign_call(op, inputs, outputs, pad);
                }
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if self.defined_procs.contains_key(callee.as_str()) {
                    self.emit_call_expr(
                        &proc_fn_name(callee),
                        &proc_ret_type(callee),
                        inputs,
                        outputs,
                        pad,
                    );
                } else if is_codegen_builtin(callee) {
                    let safe_arith = is_arith_op(callee)
                        && self.overflow_safe.contains(&(
                            self.proc_ir.name.clone(),
                            branch_path.to_vec(),
                            goal_idx,
                        ));
                    self.emit_builtin(callee, inputs, outputs, safe_arith, pad);
                } else {
                    let _ = self.extern_map.get(callee.as_str());
                    self.emit_foreign_call(callee, inputs, outputs, pad);
                }
            }
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                let cond = self.emit_cmp(*op, lhs, rhs, reg_types);
                let _ = writeln!(self.out, "{pad}if (!({cond})) {{");
                let _ = writeln!(self.out, "{pad}    lam_trap_assert({proc_str});");
                let _ = writeln!(self.out, "{pad}}}");
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                let in_var = reg_var_name(sum_in);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = {in_var}.tag;",
                    reg_var_name(&tag_out.name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {in_var};",
                    c_type_name(&sum_out.ty),
                    reg_var_name(&sum_out.name)
                );
            }
            LpvmGoal::UnpackInl { sum_in, out } => {
                let in_var = reg_var_name(sum_in);
                let _ = writeln!(self.out, "{pad}if ({in_var}.tag != INT64_C(0)) {{");
                let _ = writeln!(
                    self.out,
                    "{pad}    lam_trap_variant(\"unpack_inl\", {proc_str});"
                );
                let _ = writeln!(self.out, "{pad}}}");
                if let Some(out_reg) = out {
                    let field = match reg_types.get(sum_in).and_then(classify_type) {
                        Some(CTypeKind::Sum(SumLayout::RightUnit(_))) => "inl",
                        _ => "u.inl",
                    };
                    let _ = writeln!(
                        self.out,
                        "{pad}{} {} = {in_var}.{field};",
                        c_type_name(&out_reg.ty),
                        reg_var_name(&out_reg.name)
                    );
                }
            }
            LpvmGoal::UnpackInr { sum_in, out } => {
                let in_var = reg_var_name(sum_in);
                let _ = writeln!(self.out, "{pad}if ({in_var}.tag != INT64_C(1)) {{");
                let _ = writeln!(
                    self.out,
                    "{pad}    lam_trap_variant(\"unpack_inr\", {proc_str});"
                );
                let _ = writeln!(self.out, "{pad}}}");
                if let Some(out_reg) = out {
                    let field = match reg_types.get(sum_in).and_then(classify_type) {
                        Some(CTypeKind::Sum(SumLayout::LeftUnit(_))) => "inr",
                        _ => "u.inr",
                    };
                    let _ = writeln!(
                        self.out,
                        "{pad}{} {} = {in_var}.{field};",
                        c_type_name(&out_reg.ty),
                        reg_var_name(&out_reg.name)
                    );
                }
            }
            LpvmGoal::PackInl { in_val, sum_out } => {
                let cty = c_type_name(&sum_out.ty);
                let out_var = reg_var_name(&sum_out.name);
                match (classify_type(&sum_out.ty), in_val) {
                    (Some(CTypeKind::Sum(SumLayout::BothUnit | SumLayout::LeftUnit(_))), _) => {
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(0) }};"
                        );
                    }
                    (Some(CTypeKind::Sum(SumLayout::RightUnit(_))), Some(v)) => {
                        let ve = self.emit_val(v);
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(0), .inl = {ve} }};"
                        );
                    }
                    (Some(CTypeKind::Sum(SumLayout::General(_, _))), Some(v)) => {
                        let ve = self.emit_val(v);
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(0), .u = {{ .inl = {ve} }} }};"
                        );
                    }
                    _ => {
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(0) }};"
                        );
                    }
                }
            }
            LpvmGoal::PackInr { in_val, sum_out } => {
                let cty = c_type_name(&sum_out.ty);
                let out_var = reg_var_name(&sum_out.name);
                match (classify_type(&sum_out.ty), in_val) {
                    (Some(CTypeKind::Sum(SumLayout::BothUnit | SumLayout::RightUnit(_))), _) => {
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(1) }};"
                        );
                    }
                    (Some(CTypeKind::Sum(SumLayout::LeftUnit(_))), Some(v)) => {
                        let ve = self.emit_val(v);
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(1), .inr = {ve} }};"
                        );
                    }
                    (Some(CTypeKind::Sum(SumLayout::General(_, _))), Some(v)) => {
                        let ve = self.emit_val(v);
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(1), .u = {{ .inr = {ve} }} }};"
                        );
                    }
                    _ => {
                        let _ = writeln!(
                            self.out,
                            "{pad}{cty} {out_var} = ({cty}){{ .tag = INT64_C(1) }};"
                        );
                    }
                }
            }
            LpvmGoal::PackPair {
                left,
                right,
                pair_out,
            } => {
                let cty = c_type_name(&pair_out.ty);
                let out_var = reg_var_name(&pair_out.name);
                let le = self.emit_val(left);
                let re = self.emit_val(right);
                let _ = writeln!(
                    self.out,
                    "{pad}{cty} {out_var} = ({cty}){{ .fst = {le}, .snd = {re} }};"
                );
            }
            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } => {
                let in_var = reg_var_name(pair_in);
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {in_var}.fst;",
                    c_type_name(&left_out.ty),
                    reg_var_name(&left_out.name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {in_var}.snd;",
                    c_type_name(&right_out.ty),
                    reg_var_name(&right_out.name)
                );
            }
        }
    }

    fn emit_foreign_call(
        &mut self,
        ext_name: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        pad: &str,
    ) {
        if self.monitored_ffi == C99FfiMonitorMode::Disabled {
            self.emit_call_expr(
                &extern_fn_name(ext_name),
                &extern_ret_type(ext_name),
                inputs,
                outputs,
                pad,
            );
        } else {
            let mut args_str: Vec<String> = inputs.iter().map(|v| self.emit_val(v)).collect();
            args_str.push(format_c_str(&self.proc_ir.name));
            self.emit_call_raw_args(
                &monitored_extern_fn_name(ext_name),
                &extern_ret_type(ext_name),
                &args_str,
                outputs,
                pad,
            );
        }
    }

    fn emit_call_expr(
        &mut self,
        fn_name: &str,
        ret_struct_ty: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        pad: &str,
    ) {
        let args_str: Vec<String> = inputs.iter().map(|v| self.emit_val(v)).collect();
        self.emit_call_raw_args(fn_name, ret_struct_ty, &args_str, outputs, pad);
    }

    fn emit_call_raw_args(
        &mut self,
        fn_name: &str,
        ret_struct_ty: &str,
        args_str: &[String],
        outputs: &[TypedReg],
        pad: &str,
    ) {
        let call_expr = format!("{fn_name}({})", args_str.join(", "));
        match outputs.len() {
            0 => {
                let _ = writeln!(self.out, "{pad}{call_expr};");
            }
            1 => {
                let out_reg = &outputs[0];
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {call_expr};",
                    c_type_name(&out_reg.ty),
                    reg_var_name(&out_reg.name)
                );
            }
            _ => {
                let tmp_id = self.call_tmp_counter;
                self.call_tmp_counter += 1;
                let _ = writeln!(
                    self.out,
                    "{pad}{ret_struct_ty} _call_{tmp_id} = {call_expr};"
                );
                for (idx, out_reg) in outputs.iter().enumerate() {
                    let _ = writeln!(
                        self.out,
                        "{pad}{} {} = _call_{tmp_id}.out_{idx};",
                        c_type_name(&out_reg.ty),
                        reg_var_name(&out_reg.name)
                    );
                }
            }
        }
    }

    fn emit_builtin(
        &mut self,
        op: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        safe_arith: bool,
        pad: &str,
    ) {
        let proc_str = format_c_str(&self.proc_ir.name);

        match op {
            "const_int" | "copy_int" => {
                let v = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = {v};",
                    reg_var_name(&outputs[0].name)
                );
            }
            "const_bool" | "copy_bool" => {
                let v = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}bool {} = {v};",
                    reg_var_name(&outputs[0].name)
                );
            }
            "const_bytes" => {
                let v = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_bytes_t {} = {v};",
                    reg_var_name(&outputs[0].name)
                );
            }
            "add_int" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                if safe_arith {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) + (uint64_t)({b}));"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_add_i64_checked({a}, {b}, {proc_str});"
                    );
                }
            }
            "sub_int" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                if safe_arith {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) - (uint64_t)({b}));"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_sub_i64_checked({a}, {b}, {proc_str});"
                    );
                }
            }
            "mul_int" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                if safe_arith {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) * (uint64_t)({b}));"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_mul_i64_checked({a}, {b}, {proc_str});"
                    );
                }
            }
            "neg_int" => {
                let a = self.emit_val(&inputs[0]);
                let out_var = reg_var_name(&outputs[0].name);
                if safe_arith {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = (int64_t)((uint64_t)0 - (uint64_t)({a}));"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_neg_i64_checked({a}, {proc_str});"
                    );
                }
            }
            "div_int" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let unsafe_literal = matches!(inputs[1], LpvmVal::IntLit(0))
                    || matches!(
                        (&inputs[0], &inputs[1]),
                        (LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(-1))
                    );
                if safe_arith && !unsafe_literal {
                    let _ = writeln!(self.out, "{pad}int64_t {out_var} = ({a}) / ({b});");
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_div_i64_checked({a}, {b}, {proc_str});"
                    );
                }
            }
            "mod_int" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let unsafe_literal = matches!(inputs[1], LpvmVal::IntLit(0))
                    || matches!(
                        (&inputs[0], &inputs[1]),
                        (LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(-1))
                    );
                if safe_arith && !unsafe_literal {
                    let _ = writeln!(self.out, "{pad}int64_t {out_var} = ({a}) % ({b});");
                } else {
                    let _ = writeln!(
                        self.out,
                        "{pad}int64_t {out_var} = lam_mod_i64_checked({a}, {b}, {proc_str});"
                    );
                }
            }
            "wrapping_add_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) + (uint64_t)({b}));"
                );
            }
            "wrapping_sub_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) - (uint64_t)({b}));"
                );
            }
            "wrapping_mul_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) * (uint64_t)({b}));"
                );
            }
            "bitand_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) & (uint64_t)({b}));"
                );
            }
            "bitor_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) | (uint64_t)({b}));"
                );
            }
            "bitxor_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) ^ (uint64_t)({b}));"
                );
            }
            "shl_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) << (unsigned int)((uint64_t)({b}) & UINT64_C(63)));"
                );
            }
            "lshr_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = (int64_t)((uint64_t)({a}) >> (unsigned int)((uint64_t)({b}) & UINT64_C(63)));"
                );
            }
            "rotr_i64" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let out_var = reg_var_name(&outputs[0].name);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {out_var} = lam_rotr_i64({a}, {b});"
                );
            }
            "alloc_buf" => {
                let out_var = reg_var_name(&outputs[0].name);
                if let Some(seed) = inputs.first() {
                    let s = self.emit_val(seed);
                    let _ = writeln!(self.out, "{pad}lam_buf_t {out_var} = lam_alloc_buf_seed({s});");
                } else {
                    let _ = writeln!(self.out, "{pad}lam_buf_t {out_var} = lam_alloc_buf_empty();");
                }
            }
            "len_buf" => {
                let b = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = ({b}).len;",
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}lam_buf_t {} = {b};",
                    reg_var_name(&outputs[1].name)
                );
            }
            "get_buf" => {
                let b = self.emit_val(&inputs[0]);
                let idx = self.emit_val(&inputs[1]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = lam_get_buf({b}, {idx}, {proc_str});",
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}lam_buf_t {} = {b};",
                    reg_var_name(&outputs[1].name)
                );
            }
            "set_buf" => {
                let b = self.emit_val(&inputs[0]);
                let idx = self.emit_val(&inputs[1]);
                let val = self.emit_val(&inputs[2]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_buf_t {} = lam_set_buf({b}, {idx}, {val}, {proc_str});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "append_int" => {
                let b = self.emit_val(&inputs[0]);
                let x = self.emit_val(&inputs[1]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_buf_t {} = lam_append_int({b}, {x});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "append_bytes" => {
                let b = self.emit_val(&inputs[0]);
                let s = self.emit_val(&inputs[1]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_buf_t {} = lam_append_bytes({b}, {s});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "len_bytes" => {
                let s = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = ({s}).len;",
                    reg_var_name(&outputs[0].name)
                );
            }
            "get_byte" => {
                let s = self.emit_val(&inputs[0]);
                let idx = self.emit_val(&inputs[1]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = lam_get_byte({s}, {idx}, {proc_str});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "eq_bytes" => {
                let a = self.emit_val(&inputs[0]);
                let b = self.emit_val(&inputs[1]);
                let _ = writeln!(
                    self.out,
                    "{pad}bool {} = lam_eq_bytes({a}, {b});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "slice_bytes" => {
                let s = self.emit_val(&inputs[0]);
                let off = self.emit_val(&inputs[1]);
                let n = self.emit_val(&inputs[2]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_bytes_t {} = lam_slice_bytes({s}, {off}, {n}, {proc_str});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "compact_bytes" => {
                let s = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_bytes_t {} = lam_bytes_compact({s});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "freeze_buf" => {
                let b = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}lam_bytes_t {} = lam_freeze_buf({b});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "free_buf" => {
                let b = self.emit_val(&inputs[0]);
                let _ = writeln!(self.out, "{pad}lam_free_buf({b});");
            }
            "checksum_and_free" => {
                let b = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = lam_checksum_and_free({b}, {proc_str});",
                    reg_var_name(&outputs[0].name)
                );
            }
            "close_handle" => {
                let h = self.emit_val(&inputs[0]);
                if let Some(rcpt) = outputs.first() {
                    let _ = writeln!(
                        self.out,
                        "{pad}lam_receipt_t {} = lam_close_handle_receipt({h});",
                        reg_var_name(&rcpt.name)
                    );
                } else {
                    let _ = writeln!(self.out, "{pad}lam_close_handle_void({h});");
                }
            }
            "pack_nil" => {
                let out_reg = &outputs[0];
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = NULL;",
                    c_type_name(&out_reg.ty),
                    reg_var_name(&out_reg.name)
                );
            }
            "len_list" => {
                let xs = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = ({xs} != NULL) ? ({xs})->len : INT64_C(0);",
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {xs};",
                    c_type_name(&outputs[1].ty),
                    reg_var_name(&outputs[1].name)
                );
            }
            "pack_cons" => {
                let head = self.emit_val(&inputs[0]);
                let tail = self.emit_val(&inputs[1]);
                let out_reg = &outputs[0];
                let elem_ty = list_elem_type(&out_reg.ty).expect("validated List(A)");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {}({head}, {tail});",
                    c_type_name(&out_reg.ty),
                    reg_var_name(&out_reg.name),
                    pack_cons_fn(&elem_ty)
                );
            }
            "unpack_cons" => {
                let xs = self.emit_val(&inputs[0]);
                let _ = writeln!(self.out, "{pad}if ({xs} == NULL) {{");
                let _ = writeln!(self.out, "{pad}    lam_trap_empty_list({proc_str});");
                let _ = writeln!(self.out, "{pad}}}");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = ({xs})->head;",
                    c_type_name(&outputs[0].ty),
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = ({xs})->tail;",
                    c_type_name(&outputs[1].ty),
                    reg_var_name(&outputs[1].name)
                );
                let _ = writeln!(self.out, "{pad}free({xs});");
            }
            "pack_zhere" => {
                let tail = self.emit_val(&inputs[0]);
                let out_reg = &outputs[0];
                let elem_ty = zipper_elem_type(&out_reg.ty).expect("validated Zip(A)");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {}({tail});",
                    c_type_name(&out_reg.ty),
                    reg_var_name(&out_reg.name),
                    pack_zhere_fn(&elem_ty)
                );
            }
            "pack_znext" => {
                let head = self.emit_val(&inputs[0]);
                let rest = self.emit_val(&inputs[1]);
                let out_reg = &outputs[0];
                let elem_ty = zipper_elem_type(&out_reg.ty).expect("validated Zip(A)");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {}({head}, {rest});",
                    c_type_name(&out_reg.ty),
                    reg_var_name(&out_reg.name),
                    pack_znext_fn(&elem_ty)
                );
            }
            "inspect_ztag" => {
                let z = self.emit_val(&inputs[0]);
                let _ = writeln!(self.out, "{pad}if ({z} == NULL) {{");
                let _ = writeln!(
                    self.out,
                    "{pad}    lam_trap_variant(\"inspect_ztag\", {proc_str});"
                );
                let _ = writeln!(self.out, "{pad}}}");
                let _ = writeln!(
                    self.out,
                    "{pad}int64_t {} = ({z})->tag;",
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = {z};",
                    c_type_name(&outputs[1].ty),
                    reg_var_name(&outputs[1].name)
                );
            }
            "unpack_zhere" => {
                let z = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}if ({z} == NULL || ({z})->tag != INT64_C(0)) {{"
                );
                let _ = writeln!(
                    self.out,
                    "{pad}    lam_trap_variant(\"unpack_zhere\", {proc_str});"
                );
                let _ = writeln!(self.out, "{pad}}}");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = ({z})->u.tail;",
                    c_type_name(&outputs[0].ty),
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(self.out, "{pad}free({z});");
            }
            "unpack_znext" => {
                let z = self.emit_val(&inputs[0]);
                let _ = writeln!(
                    self.out,
                    "{pad}if ({z} == NULL || ({z})->tag != INT64_C(1)) {{"
                );
                let _ = writeln!(
                    self.out,
                    "{pad}    lam_trap_variant(\"unpack_znext\", {proc_str});"
                );
                let _ = writeln!(self.out, "{pad}}}");
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = ({z})->u.next.head;",
                    c_type_name(&outputs[0].ty),
                    reg_var_name(&outputs[0].name)
                );
                let _ = writeln!(
                    self.out,
                    "{pad}{} {} = ({z})->u.next.rest;",
                    c_type_name(&outputs[1].ty),
                    reg_var_name(&outputs[1].name)
                );
                let _ = writeln!(self.out, "{pad}free({z});");
            }
            _ => {}
        }
    }

    fn emit_val(&self, val: &LpvmVal) -> String {
        match val {
            LpvmVal::Reg(name) => reg_var_name(name),
            LpvmVal::IntLit(n) => format_i64_lit(*n),
            LpvmVal::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
            LpvmVal::Bytes(b) => self.bytes_pool.expr_for(b),
        }
    }

    fn emit_cmp(
        &self,
        op: CmpOp,
        lhs: &LpvmVal,
        rhs: &LpvmVal,
        reg_types: &BTreeMap<String, PlainType>,
    ) -> String {
        let op_str = match op {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        };
        let is_rel = matches!(op, CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge);
        let is_bool_val = |v: &LpvmVal| -> bool {
            match v {
                LpvmVal::BoolLit(_) => true,
                LpvmVal::Reg(name) => reg_types
                    .get(name)
                    .and_then(classify_type)
                    .is_some_and(|k| k == CTypeKind::Bool),
                LpvmVal::IntLit(_) | LpvmVal::Bytes(_) => false,
            }
        };
        let l_expr = self.emit_val(lhs);
        let r_expr = self.emit_val(rhs);
        if is_rel && (is_bool_val(lhs) || is_bool_val(rhs)) {
            format!("((int64_t)({l_expr}) {op_str} (int64_t)({r_expr}))")
        } else {
            format!("{l_expr} {op_str} {r_expr}")
        }
    }
}

fn is_direct_self_tail_call_leaf(body: &LpvmBody, proc_ir: &LpvmProc) -> bool {
    if !matches!(body.end, LpvmEnd::Done) {
        return false;
    }
    let Some(LpvmGoal::Call {
        callee,
        inputs,
        outputs,
    }) = body.goals.last()
    else {
        return false;
    };
    callee == &proc_ir.name
        && inputs.len() == proc_ir.inputs.len()
        && outputs.len() == proc_ir.outputs.len()
        && outputs
            .iter()
            .zip(proc_ir.outputs.iter())
            .all(|(call_o, head_o)| call_o.name == head_o.name)
}

fn body_has_self_tail_call(body: &LpvmBody, proc_ir: &LpvmProc) -> bool {
    if is_direct_self_tail_call_leaf(body, proc_ir) {
        return true;
    }
    match &body.end {
        LpvmEnd::Done => false,
        LpvmEnd::SwitchCmp {
            on_true, on_false, ..
        } => body_has_self_tail_call(on_true, proc_ir) || body_has_self_tail_call(on_false, proc_ir),
    }
}

fn collect_body_reads<'a>(
    body: &'a LpvmBody,
    proc_ir: &'a LpvmProc,
    tco_mode: EmitTcoMode<'_>,
    out: &mut BTreeSet<&'a str>,
) {
    collect_tail_reads(body, 0, proc_ir, tco_mode, out);
}

fn collect_tail_reads<'a>(
    body: &'a LpvmBody,
    start_goal: usize,
    proc_ir: &'a LpvmProc,
    tco_mode: EmitTcoMode<'_>,
    out: &mut BTreeSet<&'a str>,
) {
    let is_tco = match tco_mode {
        EmitTcoMode::Standalone => is_direct_self_tail_call_leaf(body, proc_ir),
        EmitTcoMode::MutualScc {
            scc,
            proc_idx,
            module,
            plan,
        } => plan
            .intra_scc_tail_target(body, proc_idx, scc.scc_id, module)
            .is_some(),
    };
    for goal in &body.goals[start_goal..] {
        for r in goal.input_regs() {
            out.insert(r);
        }
    }
    match &body.end {
        LpvmEnd::Done => {
            if !is_tco {
                for o in &proc_ir.outputs {
                    out.insert(o.name.as_str());
                }
            }
        }
        LpvmEnd::SwitchCmp {
            lhs,
            rhs,
            on_true,
            on_false,
            ..
        } => {
            if let Some(r) = lhs.as_reg() {
                out.insert(r);
            }
            if let Some(r) = rhs.as_reg() {
                out.insert(r);
            }
            collect_body_reads(on_true, proc_ir, tco_mode, out);
            collect_body_reads(on_false, proc_ir, tco_mode, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use laminar_core::{LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, TypedReg};

    use super::{is_arith_op, is_codegen_builtin, validate_module_and_externs};
    use crate::E_CODEGEN_UNSUPPORTED;

    #[test]
    fn bitwise_shift_rotate_are_codegen_builtins_and_not_arith_ops() {
        for op in [
            "bitand_i64",
            "bitor_i64",
            "bitxor_i64",
            "shl_i64",
            "lshr_i64",
            "rotr_i64",
        ] {
            assert!(is_codegen_builtin(op), "{op} must be a codegen builtin");
            assert!(!is_arith_op(op), "{op} must NOT be a checked ArithOp");
        }
    }

    #[test]
    fn bitwise_builtin_wrong_arity_rejected_with_unsupported() {
        let bad_proc = LpvmProc::new(
            "bad_rotr",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "rotr_i64".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("z_0", PlainType::int())],
            }]),
        );
        let module = LpvmModule {
            procs: vec![bad_proc],
        };
        let diags = validate_module_and_externs(&module, &[]).expect_err("wrong arity rejected");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, E_CODEGEN_UNSUPPORTED);
    }
}
