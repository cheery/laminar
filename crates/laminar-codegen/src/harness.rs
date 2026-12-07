//! Standalone `int main(void)` driver generation for `EntryMode::ProcEntry` and
//! `EntryMode::ReactorSteps` (`specs/012-c99-codegen.md` §5.2).

use std::fmt::Write;

use laminar_core::{Diagnostic, LpvmModule, LpvmProc, PlainType, Span};

use crate::emit::BytesLiteralPool;
use crate::mangle::{format_c_str, format_i64_lit, proc_fn_name, proc_ret_type};
use crate::types::{
    c_type_name, classify_type, count_bufs_fn_name, count_linear_fn_name, drop_fn_name,
    fmt_fn_name, list_type_of, mark_fn_name, pack_cons_fn, type_contains_bytes,
    validate_maybe_unit_type, validate_type, CTypeKind, SumLayout, TypeRegistry,
    UNSUPPORTED_BLIND_SPOT,
};
use crate::parallel::{
    emit_parallel_reactor_steps_main, validate_parallel_reactor_harness, ParallelReactorEmitCtx,
};
use crate::{
    CInitVal, CSpacingPolicy, CodegenExtern, CodegenOptions, EntryMode, LifecycleCallSpec,
    ReactorHarnessSpec, E_CODEGEN_ENTRY_NOT_FOUND, E_CODEGEN_UNSUPPORTED,
    E_SCHED_INVALID_THREADS, MAX_CODEGEN_THREADS,
};

pub(crate) const ENTRY_NOT_FOUND_BLIND_SPOT: &str = "Checks procedure/reactor symbol presence in the Stage-5 module, not host linker symbol availability for `extern proc`s.";
const INVALID_THREADS_BLIND_SPOT: &str = "Validates worker count bounds only; does not benchmark whether `n` exceeds physical CPU core count.";

/// Validates `opts` (`threads`, `entry_mode`, and Stage-5.5 parallel host checks when
/// `opts.threads >= 2`) against `module` and `externs`.
pub fn validate_entry_mode_with_opts(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<(), Vec<Diagnostic>> {
    let default_span = module
        .procs
        .first()
        .map(|p| Span::point(p.span.file.clone(), 1, 1))
        .unwrap_or_else(|| Span::point("<module>", 1, 1));

    if opts.threads == 0 || opts.threads > MAX_CODEGEN_THREADS {
        return Err(vec![Diagnostic::new(
            E_SCHED_INVALID_THREADS,
            default_span,
            format!(
                "Requested parallel worker count `{}` is outside the valid range `1..={MAX_CODEGEN_THREADS}`.",
                opts.threads
            ),
        )
        .with_repair(
            "Pass a worker thread count in `1..=256` to `CodegenOptions::with_threads(n)` (use `1` for single-threaded ISO C99 with zero `pthread` symbols).",
        )
        .with_blind_spot(INVALID_THREADS_BLIND_SPOT)]);
    }

    if opts.threads >= 2 {
        match &opts.entry_mode {
            EntryMode::Library | EntryMode::ProcEntry { .. } => {
                return Err(vec![Diagnostic::new(
                    E_CODEGEN_UNSUPPORTED,
                    default_span,
                    format!(
                        "Multi-threaded C99 `pthread` emission (`threads = {}`) requires `EntryMode::ReactorSteps` with a populated `CParallelReactorPlan`.",
                        opts.threads
                    ),
                )
                .with_repairs([
                    "Pass `--reactor <Name>` (populating `ReactorHarnessSpec::parallel_plan` from `CompiledArtifact::parallel_plan`)",
                    "emit single-threaded ISO C99 with `--threads 1`",
                ])
                .with_blind_spot(UNSUPPORTED_BLIND_SPOT)]);
            }
            EntryMode::ReactorSteps {
                reactor, harness, ..
            } => {
                return validate_parallel_reactor_harness(
                    module,
                    externs,
                    reactor,
                    harness,
                    opts,
                    &default_span,
                );
            }
        }
    }

    validate_entry_mode(module, &opts.entry_mode)
}

/// Validates `entry_mode` against `module`, returning `E-CODEGEN-ENTRY-NOT-FOUND` or
/// `E-CODEGEN-UNSUPPORTED` diagnostics on failure.
pub fn validate_entry_mode(
    module: &LpvmModule,
    entry_mode: &EntryMode,
) -> Result<(), Vec<Diagnostic>> {
    let default_span = module
        .procs
        .first()
        .map(|p| Span::point(p.span.file.clone(), 1, 1))
        .unwrap_or_else(|| Span::point("<module>", 1, 1));

    match entry_mode {
        EntryMode::Library => Ok(()),
        EntryMode::ProcEntry { entry, args } => {
            let Some(proc_ir) = module.procs.iter().find(|p| p.name == *entry) else {
                let get_name = format!("{entry}_get");
                let put_name = format!("{entry}_put");
                if let Some(get_proc) = module.procs.iter().find(|p| p.name == get_name) {
                    if module.procs.iter().any(|p| p.name == put_name) {
                        let mut repairs = Vec::new();
                        if let Some(wrapper) = module.procs.iter().find(|p| {
                            !p.name.ends_with("_get")
                                && !p.name.ends_with("_put")
                                && !p.name.starts_with('_')
                        }) {
                            repairs.push(format!(
                                "Target a plain-returning wrapper procedure (e.g., `--entry {}`)",
                                wrapper.name
                            ));
                        } else {
                            repairs.push("Target a plain-returning wrapper procedure".to_string());
                        }
                        repairs.push(format!(
                            "omit `--entry` to emit `EntryMode::Library` C99 exposing `{}` and `{}`",
                            proc_fn_name(&get_name),
                            proc_fn_name(&put_name)
                        ));
                        return Err(vec![Diagnostic::new(
                            E_CODEGEN_UNSUPPORTED,
                            get_proc.span.clone(),
                            format!(
                                "Cannot emit standalone `main()` (`EntryMode::ProcEntry`) for `{entry}`: `{entry}` returns a flow lens defunctionalized into `{get_name}` / `{put_name}`."
                            ),
                        )
                        .with_repairs(repairs)
                        .with_blind_spot(UNSUPPORTED_BLIND_SPOT)]);
                    }
                }

                let avail: Vec<String> = module
                    .procs
                    .iter()
                    .map(|p| format!("`{}`", p.name))
                    .collect();
                let avail_desc = if avail.is_empty() {
                    "none".to_string()
                } else {
                    avail.join(", ")
                };
                let first_repair = if let Some(first) = module.procs.first() {
                    format!(
                        "Pass a declared plain procedure name via `--entry {}`",
                        first.name
                    )
                } else {
                    "Declare a plain procedure before invoking `--entry`".to_string()
                };
                return Err(vec![Diagnostic::new(
                    E_CODEGEN_ENTRY_NOT_FOUND,
                    default_span.clone(),
                    format!(
                        "Requested entry procedure `{entry}` was not found in compiled module `{}` (available procedures: {avail_desc}).",
                        default_span.file
                    ),
                )
                .with_repairs([
                    first_repair,
                    "omit `--entry` to emit library C99 (`EntryMode::Library`)".to_string(),
                ])
                .with_blind_spot(ENTRY_NOT_FOUND_BLIND_SPOT)]);
            };

            let mut diags = Vec::new();
            if args.len() != proc_ir.inputs.len() {
                diags.push(
                    Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        proc_ir.span.clone(),
                        format!(
                            "Entry procedure `{entry}` expects {} argument(s), but `EntryMode::ProcEntry` provided {}.",
                            proc_ir.inputs.len(),
                            args.len()
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Pass exactly {} `--arg` literal(s) matching `{entry}`'s erased parameters",
                            proc_ir.inputs.len()
                        ),
                        "omit `--entry` to emit library C99 (`EntryMode::Library`)".to_string(),
                    ])
                    .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                );
            } else {
                for (idx, (arg, inp)) in args.iter().zip(proc_ir.inputs.iter()).enumerate() {
                    let ctx = format!(
                        "Entry `{entry}` argument #{idx} (`{} : {}`)",
                        inp.name, inp.ty
                    );
                    if let Err(d) = validate_init_val(arg, &inp.ty, &ctx, &proc_ir.span) {
                        diags.push(*d);
                    }
                }
            }

            if diags.is_empty() {
                Ok(())
            } else {
                Err(diags)
            }
        }
        EntryMode::ReactorSteps {
            reactor, harness, ..
        } => validate_reactor_harness(module, reactor, harness, &default_span),
    }
}

fn validate_reactor_harness(
    module: &LpvmModule,
    reactor: &str,
    harness: &ReactorHarnessSpec,
    default_span: &Span,
) -> Result<(), Vec<Diagnostic>> {
    let mut diags = Vec::new();
    let Some(step_proc) = module
        .procs
        .iter()
        .find(|p| p.name == harness.step_proc_name)
    else {
        return Err(vec![Diagnostic::new(
            E_CODEGEN_ENTRY_NOT_FOUND,
            default_span.clone(),
            format!(
                "Requested reactor `{reactor}` step procedure `{}` was not found in compiled module `{}`.",
                harness.step_proc_name, default_span.file
            ),
        )
        .with_repairs([
            "Pass a declared reactor name compiled into the module via `--reactor <Name>`",
            "omit `--reactor` to emit library C99 (`EntryMode::Library`)",
        ])
        .with_blind_spot(ENTRY_NOT_FOUND_BLIND_SPOT)]);
    };

    validate_reactor_common_specs(module, reactor, harness, &step_proc.span, default_span, &mut diags);

    let expected_in = harness.state_slots.len()
        + usize::from(harness.uses_startup_trig)
        + usize::from(harness.uses_shutdown_trig)
        + harness.triggered_actions.len()
        + harness.scheduled_actions.len()
        + harness.root_inputs.len();
    let expected_out =
        harness.state_slots.len() + harness.scheduled_actions.len() + harness.root_outputs.len();
    if step_proc.inputs.len() != expected_in || step_proc.outputs.len() != expected_out {
        diags.push(
            Diagnostic::new(
                E_CODEGEN_UNSUPPORTED,
                step_proc.span.clone(),
                format!(
                    "Reactor `{reactor}` step procedure `{}` has ABI ({} ; {}), but `ReactorHarnessSpec` describes ({expected_in} ; {expected_out}).",
                    step_proc.name,
                    step_proc.inputs.len(),
                    step_proc.outputs.len()
                ),
            )
            .with_repairs([
                "Build `ReactorHarnessSpec` directly from the compiled `VerifiedReactorModule` ABI",
                "preserve `step_tag_<root>` in `public_roots` so DCE does not alter its parameter list",
            ])
            .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
        );
    }

    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

pub(crate) fn validate_reactor_common_specs(
    module: &LpvmModule,
    reactor: &str,
    harness: &ReactorHarnessSpec,
    span: &Span,
    default_span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    for lc in harness
        .constructive_startups
        .iter()
        .chain(harness.destructive_shutdowns.iter())
    {
        if !module.procs.iter().any(|p| p.name == lc.proc_name) {
            diags.push(
                Diagnostic::new(
                    E_CODEGEN_ENTRY_NOT_FOUND,
                    span.clone(),
                    format!(
                        "Reactor `{reactor}` lifecycle procedure `{}` was not found in compiled module `{}`.",
                        lc.proc_name, default_span.file
                    ),
                )
                .with_repairs([
                    "Ensure all synthesized `_lifecycle_{startup,shutdown}_*` procedures are present in the Stage-5 module",
                    "omit `--reactor` to emit library C99 (`EntryMode::Library`)",
                ])
                .with_blind_spot(ENTRY_NOT_FOUND_BLIND_SPOT),
            );
        }
        if let Some(slot_idx) = lc.state_slot {
            if slot_idx >= harness.state_slots.len() {
                diags.push(
                    Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        span.clone(),
                        format!(
                            "Reactor `{reactor}` lifecycle procedure `{}` references out-of-bounds state slot `{slot_idx}` (`state_slots.len() == {}`).",
                            lc.proc_name,
                            harness.state_slots.len()
                        ),
                    )
                    .with_repairs([
                        "Build `ReactorHarnessSpec` from a verified `StepTagAbi`",
                        "ensure every `LifecycleCallSpec::state_slot` is `< state_slots.len()`",
                    ])
                    .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                );
            }
        } else if lc.takes_state_in || lc.produces_state_out {
            diags.push(
                Diagnostic::new(
                    E_CODEGEN_UNSUPPORTED,
                    span.clone(),
                    format!(
                        "Reactor `{reactor}` lifecycle procedure `{}` requires a `state_slot` when `takes_state_in` or `produces_state_out` is true.",
                        lc.proc_name
                    ),
                )
                .with_repairs([
                    "Build `ReactorHarnessSpec` from a verified `StepTagAbi`",
                    "set `LifecycleCallSpec::state_slot` to a valid index in `0..state_slots.len()`",
                ])
                .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
            );
        }
        for &sched_idx in &lc.scheduled_action_indices {
            if sched_idx >= harness.scheduled_actions.len() {
                diags.push(
                    Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        span.clone(),
                        format!(
                            "Reactor `{reactor}` lifecycle procedure `{}` references out-of-bounds scheduled action index `{sched_idx}` (`scheduled_actions.len() == {}`).",
                            lc.proc_name,
                            harness.scheduled_actions.len()
                        ),
                    )
                    .with_repairs([
                        "Build `ReactorHarnessSpec` from a verified `StepTagAbi`",
                        "ensure every `scheduled_action_indices` entry is `< scheduled_actions.len()`",
                    ])
                    .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                );
            }
        }
        for &(_, opt_root) in &lc.effect_out_types {
            if let Some(root_idx) = opt_root {
                if root_idx >= harness.root_outputs.len() {
                    diags.push(
                        Diagnostic::new(
                            E_CODEGEN_UNSUPPORTED,
                            span.clone(),
                            format!(
                                "Reactor `{reactor}` lifecycle procedure `{}` references out-of-bounds root output index `{root_idx}` (`root_outputs.len() == {}`).",
                                lc.proc_name,
                                harness.root_outputs.len()
                            ),
                        )
                        .with_repairs([
                            "Build `ReactorHarnessSpec` from a verified `StepTagAbi`",
                            "ensure every `effect_out_types` root output index is `< root_outputs.len()`",
                        ])
                        .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                    );
                }
            }
        }
    }

    for slot in &harness.state_slots {
        let ctx = format!("Reactor `{reactor}` state `{}`", slot.qualified_name);
        if let Err(d) = validate_type(&slot.ty, &ctx, span) {
            diags.push(*d);
            continue;
        }
        if !slot.constructed_at_startup {
            if let Some(init) = &slot.initial {
                if let Err(d) = validate_init_val(init, &slot.ty, &ctx, span) {
                    diags.push(*d);
                }
            } else if default_init_for_type(&slot.ty).is_none() {
                diags.push(
                    Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        span.clone(),
                        format!(
                            "{ctx} of type `{}` has no initial value and is not constructed at `startup`.",
                            slot.ty
                        ),
                    )
                    .with_repairs([
                        "Provide an initial literal value in `ReactorStateSlotSpec::initial`",
                        "initialize linear state inside a constructive `1 / S` `startup` reaction",
                    ])
                    .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
                );
            }
        }
    }

    for act in harness
        .triggered_actions
        .iter()
        .chain(harness.scheduled_actions.iter())
    {
        let ctx = format!("Reactor `{reactor}` action `{}`", act.qualified_name);
        if let Err(d) = validate_maybe_unit_type(&act.payload_ty, &ctx, span) {
            diags.push(*d);
        }
    }
    for port in harness
        .root_inputs
        .iter()
        .chain(harness.root_outputs.iter())
    {
        let ctx = format!("Reactor `{reactor}` port `{}`", port.name);
        if let Err(d) = validate_maybe_unit_type(&port.ty, &ctx, span) {
            diags.push(*d);
        }
    }
}

pub(crate) fn default_init_for_type(ty: &PlainType) -> Option<CInitVal> {
    match classify_type(ty) {
        Some(CTypeKind::Int) => Some(CInitVal::Int(0)),
        Some(CTypeKind::Bool) => Some(CInitVal::Bool(false)),
        Some(CTypeKind::Bytes) => Some(CInitVal::Bytes(Vec::new())),
        _ => None,
    }
}

fn validate_init_val(
    val: &CInitVal,
    ty: &PlainType,
    ctx: &str,
    span: &Span,
) -> Result<(), Box<Diagnostic>> {
    let mismatch = |detail: String| {
        Box::new(
            Diagnostic::new(E_CODEGEN_UNSUPPORTED, span.clone(), format!("{ctx}: {detail}"))
                .with_repairs([
                    "Supply a `CInitVal` literal matching the parameter's ground `PlainType`",
                    "use `EntryMode::Library` when passing host-constructed linear capabilities (`Handle`, `ClosedReceipt`, `Zip`) from C",
                ])
                .with_blind_spot(UNSUPPORTED_BLIND_SPOT),
        )
    };

    match classify_type(ty) {
        Some(CTypeKind::Int) => match val {
            CInitVal::Int(_) => Ok(()),
            _ => Err(mismatch(format!("expected `Int` literal, got `{val:?}`."))),
        },
        Some(CTypeKind::Bool) => match val {
            CInitVal::Bool(_) => Ok(()),
            _ => Err(mismatch(format!("expected `Bool` literal, got `{val:?}`."))),
        },
        Some(CTypeKind::Bytes) => match val {
            CInitVal::Bytes(_) => Ok(()),
            _ => Err(mismatch(format!("expected `!Bytes` literal, got `{val:?}`."))),
        },
        Some(CTypeKind::Buf) => match val {
            CInitVal::Buf(_) => Ok(()),
            _ => Err(mismatch(format!("expected `Buf` literal, got `{val:?}`."))),
        },
        Some(CTypeKind::Tensor(a, b)) => match val {
            CInitVal::Pair(la, rb) => {
                validate_init_val(la, &a, ctx, span)?;
                validate_init_val(rb, &b, ctx, span)
            }
            _ => Err(mismatch(format!("expected pair literal for `{ty}`, got `{val:?}`."))),
        },
        Some(CTypeKind::Sum(layout)) => match (layout, val) {
            (SumLayout::BothUnit, CInitVal::Inl(None) | CInitVal::Inr(None)) => Ok(()),
            (SumLayout::LeftUnit(_), CInitVal::Inl(None)) => Ok(()),
            (SumLayout::LeftUnit(b), CInitVal::Inr(Some(v))) => validate_init_val(v, &b, ctx, span),
            (SumLayout::RightUnit(a), CInitVal::Inl(Some(v))) => {
                validate_init_val(v, &a, ctx, span)
            }
            (SumLayout::RightUnit(_), CInitVal::Inr(None)) => Ok(()),
            (SumLayout::General(a, _), CInitVal::Inl(Some(v))) => {
                validate_init_val(v, &a, ctx, span)
            }
            (SumLayout::General(_, b), CInitVal::Inr(Some(v))) => {
                validate_init_val(v, &b, ctx, span)
            }
            _ => Err(mismatch(format!(
                "sum literal `{val:?}` does not match sum type `{ty}`."
            ))),
        },
        Some(CTypeKind::List(elem)) => match val {
            CInitVal::List(items) => {
                for item in items {
                    validate_init_val(item, &elem, ctx, span)?;
                }
                Ok(())
            }
            _ => Err(mismatch(format!(
                "expected list literal for `{ty}`, got `{val:?}`."
            ))),
        },
        Some(CTypeKind::Handle | CTypeKind::Receipt | CTypeKind::Zip(_)) => Err(mismatch(format!(
            "capability type `{ty}` has no standalone literal constructor for `EntryMode::ProcEntry`."
        ))),
        None => Err(mismatch(format!("unsupported type `{ty}`."))),
    }
}

/// Registers types and interns static byte literals required by `entry_mode`.
pub fn collect_entry_types_and_literals(
    entry_mode: &EntryMode,
    type_reg: &mut TypeRegistry,
    bytes_pool: &mut BytesLiteralPool,
) {
    collect_entry_types_and_literals_with_opts(entry_mode, 1, type_reg, bytes_pool);
}

/// Registers types and interns static byte literals required by `entry_mode`, including
/// internal canonical port types from `CParallelReactorPlan` when `threads >= 2`.
pub fn collect_entry_types_and_literals_with_opts(
    entry_mode: &EntryMode,
    threads: usize,
    type_reg: &mut TypeRegistry,
    bytes_pool: &mut BytesLiteralPool,
) {
    match entry_mode {
        EntryMode::Library => {}
        EntryMode::ProcEntry { args, .. } => {
            for arg in args {
                intern_init_val_bytes(arg, bytes_pool);
            }
        }
        EntryMode::ReactorSteps { harness, .. } => {
            type_reg.register(&PlainType::int());
            type_reg.register(&PlainType::sum(PlainType::unit(), PlainType::unit()));
            for slot in &harness.state_slots {
                type_reg.register(&slot.ty);
                if let Some(init) = &slot.initial {
                    intern_init_val_bytes(init, bytes_pool);
                }
            }
            for act in &harness.triggered_actions {
                type_reg.register(&PlainType::sum(PlainType::unit(), act.payload_ty.clone()));
            }
            for act in &harness.scheduled_actions {
                type_reg.register(&PlainType::sum(PlainType::unit(), act.payload_ty.clone()));
                let elem_ty = act_queue_elem_type(&act.payload_ty);
                type_reg.register(&list_type_of(&elem_ty));
            }
            for p in harness
                .root_inputs
                .iter()
                .chain(harness.root_outputs.iter())
            {
                type_reg.register(&PlainType::sum(PlainType::unit(), p.ty.clone()));
            }
            for lc in harness
                .constructive_startups
                .iter()
                .chain(harness.destructive_shutdowns.iter())
            {
                for ty in lc
                    .source_port_types
                    .iter()
                    .chain(lc.multi_writer_effect_types.iter())
                {
                    type_reg.register(&PlainType::sum(PlainType::unit(), ty.clone()));
                }
                for (ty, _) in &lc.effect_out_types {
                    type_reg.register(&PlainType::sum(PlainType::unit(), ty.clone()));
                }
            }
            if threads >= 2 {
                if let Some(plan) = &harness.parallel_plan {
                    for port in &plan.ports {
                        type_reg.register(&PlainType::sum(PlainType::unit(), port.ty.clone()));
                    }
                }
            }
        }
    }
}

pub(crate) fn act_queue_elem_type(payload_ty: &PlainType) -> PlainType {
    if payload_ty.is_unit_erased() {
        PlainType::int()
    } else {
        PlainType::tensor(PlainType::int(), payload_ty.clone())
    }
}

fn intern_init_val_bytes(val: &CInitVal, bytes_pool: &mut BytesLiteralPool) {
    match val {
        CInitVal::Bytes(b) => {
            bytes_pool.intern(b);
        }
        CInitVal::Pair(a, b) => {
            intern_init_val_bytes(a, bytes_pool);
            intern_init_val_bytes(b, bytes_pool);
        }
        CInitVal::Inl(Some(v)) | CInitVal::Inr(Some(v)) => intern_init_val_bytes(v, bytes_pool),
        CInitVal::List(items) => {
            for item in items {
                intern_init_val_bytes(item, bytes_pool);
            }
        }
        CInitVal::Int(_)
        | CInitVal::Bool(_)
        | CInitVal::Buf(_)
        | CInitVal::Inl(None)
        | CInitVal::Inr(None) => {}
    }
}

/// Emits standalone `main()` (and reactor superdense queue helpers if needed) for `entry_mode`.
pub fn emit_entry_harness(
    module: &LpvmModule,
    entry_mode: &EntryMode,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    let opts = CodegenOptions::default().with_entry_mode(entry_mode.clone());
    emit_entry_harness_with_options(module, &opts, bytes_pool, out);
}

/// Emits standalone `main()` honoring `opts.threads` and `opts.slab_pool`.
pub fn emit_entry_harness_with_options(
    module: &LpvmModule,
    opts: &CodegenOptions,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    match &opts.entry_mode {
        EntryMode::Library => {}
        EntryMode::ProcEntry { entry, args } => {
            let proc_ir = module
                .procs
                .iter()
                .find(|p| p.name == *entry)
                .expect("validated entry exists");
            emit_proc_entry_main(proc_ir, args, opts.slab_pool, bytes_pool, out);
        }
        EntryMode::ReactorSteps {
            reactor,
            steps,
            harness,
        } => {
            if opts.threads >= 2 {
                let plan = harness
                    .parallel_plan
                    .as_ref()
                    .expect("validated parallel_plan exists");
                emit_parallel_reactor_steps_main(
                    module,
                    ParallelReactorEmitCtx {
                        reactor,
                        steps: *steps,
                        harness,
                        plan,
                        opts,
                    },
                    bytes_pool,
                    out,
                );
            } else {
                let step_proc = module
                    .procs
                    .iter()
                    .find(|p| p.name == harness.step_proc_name)
                    .expect("validated step_proc exists");
                emit_reactor_steps_main(
                    module,
                    step_proc,
                    ReactorStepsEmitCtx {
                        reactor,
                        steps: *steps,
                        harness,
                        slab_pool: opts.slab_pool,
                    },
                    bytes_pool,
                    out,
                );
            }
        }
    }
}

fn emit_proc_entry_main(
    proc_ir: &LpvmProc,
    args: &[CInitVal],
    slab_pool: bool,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    out.push_str("int main(void) {\n");
    let mut tmp_counter = 0usize;
    let mut arg_vars = Vec::with_capacity(args.len());
    for (idx, (arg, inp)) in args.iter().zip(proc_ir.inputs.iter()).enumerate() {
        let var_name = format!("lam_arg_{idx}");
        emit_c_init_val(arg, &inp.ty, &var_name, bytes_pool, &mut tmp_counter, "    ", out);
        arg_vars.push(var_name);
    }

    let fn_name = proc_fn_name(&proc_ir.name);
    let call_expr = format!("{fn_name}({})", arg_vars.join(", "));
    let mut out_vars = Vec::with_capacity(proc_ir.outputs.len());
    out.push_str("    lam_rt_epoch_pin_begin();\n");
    match proc_ir.outputs.len() {
        0 => {
            let _ = writeln!(out, "    {call_expr};");
        }
        1 => {
            let ty_c = c_type_name(&proc_ir.outputs[0].ty);
            let _ = writeln!(out, "    {ty_c} lam_res_0 = {call_expr};");
            out_vars.push("lam_res_0".to_string());
        }
        _ => {
            let ret_ty = proc_ret_type(&proc_ir.name);
            let _ = writeln!(out, "    {ret_ty} lam_res = {call_expr};");
            for (idx, oreg) in proc_ir.outputs.iter().enumerate() {
                let ty_c = c_type_name(&oreg.ty);
                let _ = writeln!(out, "    {ty_c} lam_res_{idx} = lam_res.out_{idx};");
                out_vars.push(format!("lam_res_{idx}"));
            }
        }
    }
    out.push_str("    lam_rt_epoch_pin_end();\n");

    let _ = writeln!(
        out,
        "    printf(\"OK: %s\\n\", {});",
        format_c_str(&proc_ir.name)
    );
    out.push_str("    printf(\"  outputs = [\");\n");
    for (idx, (var, oreg)) in out_vars.iter().zip(proc_ir.outputs.iter()).enumerate() {
        if idx > 0 {
            out.push_str("    printf(\", \");\n");
        }
        let _ = writeln!(out, "    {}({var});", fmt_fn_name(&oreg.ty));
    }
    out.push_str("    printf(\"]\\n\");\n");
    out.push_str(
        "    printf(\"  live_bufs = %zu, frozen_bufs = %zu, freed_bufs = %zu\\n\", lam_rt_live_bufs, lam_rt_frozen_bufs, lam_rt_freed_bufs);\n",
    );

    for (var, oreg) in out_vars.iter().zip(proc_ir.outputs.iter()) {
        let _ = writeln!(out, "    {}({var});", drop_fn_name(&oreg.ty));
    }
    out.push_str("    lam_rt_maybe_trace_epochs();\n");
    out.push_str("    lam_rt_release_frozen();\n");
    if slab_pool {
        out.push_str("    lam_rt_pool_drain();\n");
    }
    out.push_str("    return 0;\n");
    out.push_str("}\n");
}

pub(crate) fn emit_c_init_val(
    val: &CInitVal,
    ty: &PlainType,
    var_name: &str,
    bytes_pool: &BytesLiteralPool,
    tmp_counter: &mut usize,
    pad: &str,
    out: &mut String,
) {
    let cty = c_type_name(ty);
    match (classify_type(ty), val) {
        (Some(CTypeKind::Int), CInitVal::Int(n)) => {
            let _ = writeln!(out, "{pad}int64_t {var_name} = {};", format_i64_lit(*n));
        }
        (Some(CTypeKind::Bool), CInitVal::Bool(b)) => {
            let _ = writeln!(
                out,
                "{pad}bool {var_name} = {};",
                if *b { "true" } else { "false" }
            );
        }
        (Some(CTypeKind::Bytes), CInitVal::Bytes(bytes)) => {
            let _ = writeln!(
                out,
                "{pad}lam_bytes_t {var_name} = {};",
                bytes_pool.expr_for(bytes)
            );
        }
        (Some(CTypeKind::Buf), CInitVal::Buf(words)) => {
            if words.is_empty() {
                let _ = writeln!(out, "{pad}lam_buf_t {var_name} = lam_alloc_buf_empty();");
            } else {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let _ = write!(
                    out,
                    "{pad}static const int64_t lam_init_buf_{id}[{}] = {{ ",
                    words.len()
                );
                for (i, &w) in words.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format_i64_lit(w));
                }
                out.push_str(" };\n");
                let _ = writeln!(
                    out,
                    "{pad}lam_buf_t {var_name} = lam_alloc_buf_from_words(lam_init_buf_{id}, {});",
                    format_i64_lit(words.len() as i64)
                );
            }
        }
        (Some(CTypeKind::Tensor(a, b)), CInitVal::Pair(la, rb)) => {
            let lid = *tmp_counter;
            *tmp_counter += 1;
            let rid = *tmp_counter;
            *tmp_counter += 1;
            let lvar = format!("lam_init_t_{lid}");
            let rvar = format!("lam_init_t_{rid}");
            emit_c_init_val(la, &a, &lvar, bytes_pool, tmp_counter, pad, out);
            emit_c_init_val(rb, &b, &rvar, bytes_pool, tmp_counter, pad, out);
            let _ = writeln!(
                out,
                "{pad}{cty} {var_name} = ({cty}){{ .fst = {lvar}, .snd = {rvar} }};"
            );
        }
        (Some(CTypeKind::Sum(layout)), CInitVal::Inl(opt)) => match (layout, opt) {
            (SumLayout::BothUnit | SumLayout::LeftUnit(_), _) => {
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(0) }};"
                );
            }
            (SumLayout::RightUnit(a), Some(v)) => {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let inner = format!("lam_init_t_{id}");
                emit_c_init_val(v, &a, &inner, bytes_pool, tmp_counter, pad, out);
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(0), .inl = {inner} }};"
                );
            }
            (SumLayout::General(a, _), Some(v)) => {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let inner = format!("lam_init_t_{id}");
                emit_c_init_val(v, &a, &inner, bytes_pool, tmp_counter, pad, out);
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(0), .u = {{ .inl = {inner} }} }};"
                );
            }
            _ => {}
        },
        (Some(CTypeKind::Sum(layout)), CInitVal::Inr(opt)) => match (layout, opt) {
            (SumLayout::BothUnit | SumLayout::RightUnit(_), _) => {
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(1) }};"
                );
            }
            (SumLayout::LeftUnit(b), Some(v)) => {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let inner = format!("lam_init_t_{id}");
                emit_c_init_val(v, &b, &inner, bytes_pool, tmp_counter, pad, out);
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(1), .inr = {inner} }};"
                );
            }
            (SumLayout::General(_, b), Some(v)) => {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let inner = format!("lam_init_t_{id}");
                emit_c_init_val(v, &b, &inner, bytes_pool, tmp_counter, pad, out);
                let _ = writeln!(
                    out,
                    "{pad}{cty} {var_name} = ({cty}){{ .tag = INT64_C(1), .u = {{ .inr = {inner} }} }};"
                );
            }
            _ => {}
        },
        (Some(CTypeKind::List(elem)), CInitVal::List(items)) => {
            // Materialize items left-to-right first so sequential Buf IDs match `parse_rtval_lit`.
            let mut item_vars = Vec::with_capacity(items.len());
            for item in items {
                let id = *tmp_counter;
                *tmp_counter += 1;
                let ivar = format!("lam_init_t_{id}");
                emit_c_init_val(item, &elem, &ivar, bytes_pool, tmp_counter, pad, out);
                item_vars.push(ivar);
            }
            let _ = writeln!(out, "{pad}{cty} {var_name} = NULL;");
            let cons_fn = pack_cons_fn(&elem);
            for ivar in item_vars.into_iter().rev() {
                let _ = writeln!(out, "{pad}{var_name} = {cons_fn}({ivar}, {var_name});");
            }
        }
        _ => {}
    }
}

struct ReactorStepsEmitCtx<'a> {
    reactor: &'a str,
    steps: usize,
    harness: &'a ReactorHarnessSpec,
    slab_pool: bool,
}

fn emit_reactor_steps_main(
    module: &LpvmModule,
    step_proc: &LpvmProc,
    ctx: ReactorStepsEmitCtx<'_>,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    let ReactorStepsEmitCtx {
        reactor,
        steps,
        harness,
        slab_pool,
    } = ctx;
    emit_superdense_tag_helpers(out);
    emit_reactor_action_queues(harness, out);

    out.push_str("int main(void) {\n");
    let mut tmp_counter = 0usize;

    // 1. Persistent state slots.
    for (idx, slot) in harness.state_slots.iter().enumerate() {
        let ty_c = c_type_name(&slot.ty);
        if slot.constructed_at_startup {
            let _ = writeln!(out, "    {ty_c} lam_st_{idx};");
            let _ = writeln!(out, "    bool lam_st_init_{idx} = false;");
        } else {
            let init_val = slot
                .initial
                .clone()
                .or_else(|| default_init_for_type(&slot.ty))
                .expect("validated initial value");
            let var = format!("lam_st_{idx}");
            emit_c_init_val(&init_val, &slot.ty, &var, bytes_pool, &mut tmp_counter, "    ", out);
            let _ = writeln!(out, "    bool lam_st_init_{idx} = true;");
        }
    }

    // 2. Per-scheduled-action superdense queues.
    for idx in 0..harness.scheduled_actions.len() {
        let _ = writeln!(
            out,
            "    lam_actq_{idx}_t lam_actq_{idx} = {{ NULL, false, {{ 0, 0 }} }};"
        );
    }

    // 3. Last root outputs (initialized Absent).
    for (idx, port) in harness.root_outputs.iter().enumerate() {
        let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
        let sum_c = c_type_name(&sum_ty);
        let _ = writeln!(
            out,
            "    {sum_c} lam_last_out_{idx} = ({sum_c}){{ .tag = INT64_C(0) }};"
        );
    }

    out.push_str("    size_t lam_steps_done = 0;\n");
    out.push_str("    bool lam_has_last_tag = false;\n");
    out.push_str("    lam_tag_t lam_last_tag = { 0, 0 };\n");
    out.push_str("    size_t lam_live_bufs_last = 0;\n");

    if steps > 0 {
        let _ = writeln!(out, "    while (lam_steps_done < (size_t){steps}U) {{");
        out.push_str("        lam_tag_t lam_cur_tag = { 0, 0 };\n");
        out.push_str("        bool lam_is_origin = (lam_steps_done == 0);\n");
        out.push_str("        if (!lam_is_origin) {\n");
        out.push_str("            bool lam_found_next = false;\n");
        for idx in 0..harness.scheduled_actions.len() {
            let _ = writeln!(out, "            if (lam_actq_{idx}.head != NULL) {{");
            let _ = writeln!(
                out,
                "                if (!lam_found_next || lam_tag_cmp(lam_actq_{idx}.head->tag, lam_cur_tag) < 0) {{"
            );
            let _ = writeln!(out, "                    lam_cur_tag = lam_actq_{idx}.head->tag;");
            out.push_str("                    lam_found_next = true;\n");
            out.push_str("                }\n");
            out.push_str("            }\n");
        }
        out.push_str("            if (!lam_found_next) {\n");
        out.push_str("                break;\n");
        out.push_str("            }\n");
        out.push_str("        }\n");

        // Startup root output overrides for constructive `startup` lifecycle reactions.
        for (idx, port) in harness.root_outputs.iter().enumerate() {
            let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
            let sum_c = c_type_name(&sum_ty);
            let _ = writeln!(
                out,
                "        {sum_c} lam_startup_ov_{idx} = ({sum_c}){{ .tag = INT64_C(0) }};"
            );
            let _ = writeln!(out, "        bool lam_has_startup_ov_{idx} = false;");
        }

        if !harness.constructive_startups.is_empty() {
            out.push_str("        if (lam_is_origin) {\n");
            out.push_str("            lam_rt_epoch_pin_begin();\n");
            for (lc_idx, lc) in harness.constructive_startups.iter().enumerate() {
                let lc_proc = module
                    .procs
                    .iter()
                    .find(|p| p.name == lc.proc_name)
                    .expect("validated lifecycle proc");
                emit_lifecycle_call(lc, lc_proc, lc_idx, harness, out);
            }
            out.push_str("            lam_rt_epoch_pin_end();\n");
            out.push_str("        }\n");
        }

        // Prepare triggered action arguments by popping matching heads at `lam_cur_tag`.
        let mut sched_used_by_trig = vec![false; harness.scheduled_actions.len()];
        for (t_idx, t_act) in harness.triggered_actions.iter().enumerate() {
            let sum_ty = PlainType::sum(PlainType::unit(), t_act.payload_ty.clone());
            let sum_c = c_type_name(&sum_ty);
            let _ = writeln!(
                out,
                "        {sum_c} lam_trig_{t_idx} = ({sum_c}){{ .tag = INT64_C(0) }};"
            );
            if let Some(s_idx) = harness
                .scheduled_actions
                .iter()
                .position(|sa| sa.qualified_name == t_act.qualified_name)
            {
                sched_used_by_trig[s_idx] = true;
                let _ = writeln!(
                    out,
                    "        if (lam_actq_{s_idx}.head != NULL && lam_tag_cmp(lam_actq_{s_idx}.head->tag, lam_cur_tag) == 0) {{"
                );
                let _ = writeln!(
                    out,
                    "            lam_actq_node_{s_idx}_t *lam_pop = lam_actq_{s_idx}.head;"
                );
                let _ = writeln!(out, "            lam_actq_{s_idx}.head = lam_pop->next;");
                if t_act.payload_ty.is_unit_erased() {
                    let _ = writeln!(
                        out,
                        "            lam_trig_{t_idx} = ({sum_c}){{ .tag = INT64_C(1) }};"
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "            lam_trig_{t_idx} = ({sum_c}){{ .tag = INT64_C(1), .inr = lam_pop->payload }};"
                    );
                }
                out.push_str("            free(lam_pop);\n");
                out.push_str("        }\n");
            }
        }
        // Pop and drop any non-triggered scheduled action firing at `lam_cur_tag`.
        for (s_idx, s_act) in harness.scheduled_actions.iter().enumerate() {
            if sched_used_by_trig[s_idx] {
                continue;
            }
            let _ = writeln!(
                out,
                "        if (lam_actq_{s_idx}.head != NULL && lam_tag_cmp(lam_actq_{s_idx}.head->tag, lam_cur_tag) == 0) {{"
            );
            let _ = writeln!(
                out,
                "            lam_actq_node_{s_idx}_t *lam_pop = lam_actq_{s_idx}.head;"
            );
            let _ = writeln!(out, "            lam_actq_{s_idx}.head = lam_pop->next;");
            if !s_act.payload_ty.is_unit_erased() {
                let _ = writeln!(
                    out,
                    "            {}(lam_pop->payload);",
                    drop_fn_name(&s_act.payload_ty)
                );
            }
            out.push_str("            free(lam_pop);\n");
            out.push_str("        }\n");
        }

        // Build `step_tag` call arguments.
        let mut step_args = Vec::new();
        for idx in 0..harness.state_slots.len() {
            step_args.push(format!("lam_st_{idx}"));
        }
        let unit_sum_c = c_type_name(&PlainType::sum(PlainType::unit(), PlainType::unit()));
        if harness.uses_startup_trig {
            step_args.push(format!(
                "({unit_sum_c}){{ .tag = lam_is_origin ? INT64_C(1) : INT64_C(0) }}"
            ));
        }
        if harness.uses_shutdown_trig {
            step_args.push(format!("({unit_sum_c}){{ .tag = INT64_C(0) }}"));
        }
        for t_idx in 0..harness.triggered_actions.len() {
            step_args.push(format!("lam_trig_{t_idx}"));
        }
        for _ in 0..harness.scheduled_actions.len() {
            step_args.push("NULL".to_string());
        }
        for port in &harness.root_inputs {
            let psum_c = c_type_name(&PlainType::sum(PlainType::unit(), port.ty.clone()));
            step_args.push(format!("({psum_c}){{ .tag = INT64_C(0) }}"));
        }

        let step_fn = proc_fn_name(&step_proc.name);
        let step_call = format!("{step_fn}({})", step_args.join(", "));
        let n_state = harness.state_slots.len();
        let n_sched = harness.scheduled_actions.len();
        let n_out = harness.root_outputs.len();
        let total_out = n_state + n_sched + n_out;

        out.push_str("        lam_rt_epoch_pin_begin();\n");
        match total_out {
            0 => {
                let _ = writeln!(out, "        {step_call};");
            }
            1 => {
                let ty_c = c_type_name(&step_proc.outputs[0].ty);
                let _ = writeln!(out, "        {ty_c} lam_step_out_0 = {step_call};");
            }
            _ => {
                let ret_ty = proc_ret_type(&step_proc.name);
                let _ = writeln!(out, "        {ret_ty} lam_step_ret = {step_call};");
                for (o_idx, oreg) in step_proc.outputs.iter().enumerate() {
                    let ty_c = c_type_name(&oreg.ty);
                    let _ = writeln!(
                        out,
                        "        {ty_c} lam_step_out_{o_idx} = lam_step_ret.out_{o_idx};"
                    );
                }
            }
        }
        out.push_str("        lam_rt_epoch_pin_end();\n");

        // Update states from `lam_step_out_0 .. n_state`.
        for idx in 0..n_state {
            let _ = writeln!(out, "        lam_st_{idx} = lam_step_out_{idx};");
            let _ = writeln!(out, "        lam_st_init_{idx} = true;");
        }

        // Merge startup overrides onto root outputs and compute `live_bufs_last`.
        for j in 0..n_out {
            let out_idx = n_state + n_sched + j;
            let sum_ty = PlainType::sum(PlainType::unit(), harness.root_outputs[j].ty.clone());
            let _ = writeln!(out, "        if (lam_has_startup_ov_{j}) {{");
            let _ = writeln!(
                out,
                "            if (lam_step_out_{out_idx}.tag == INT64_C(0)) {{"
            );
            let _ = writeln!(
                out,
                "                lam_step_out_{out_idx} = lam_startup_ov_{j};"
            );
            out.push_str("            } else {\n");
            let _ = writeln!(
                out,
                "                {}(lam_startup_ov_{j});",
                drop_fn_name(&sum_ty)
            );
            out.push_str("            }\n");
            out.push_str("        }\n");
        }

        out.push_str("        lam_live_bufs_last = 0;\n");
        for (idx, slot) in harness.state_slots.iter().enumerate() {
            let _ = writeln!(
                out,
                "        lam_live_bufs_last += {}(lam_st_{idx});",
                count_bufs_fn_name(&slot.ty)
            );
        }
        for (idx, act) in harness.scheduled_actions.iter().enumerate() {
            let out_idx = n_state + idx;
            let list_ty = list_type_of(&act_queue_elem_type(&act.payload_ty));
            let _ = writeln!(
                out,
                "        lam_live_bufs_last += {}(lam_step_out_{out_idx});",
                count_bufs_fn_name(&list_ty)
            );
        }
        for (j, port) in harness.root_outputs.iter().enumerate() {
            let out_idx = n_state + n_sched + j;
            let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
            let _ = writeln!(
                out,
                "        lam_live_bufs_last += {}(lam_step_out_{out_idx});",
                count_bufs_fn_name(&sum_ty)
            );
        }

        // Replace `lam_last_out_<j>`, dropping previous step's output to prevent leaks.
        for (j, port) in harness.root_outputs.iter().enumerate() {
            let out_idx = n_state + n_sched + j;
            let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
            out.push_str("        if (lam_steps_done > 0) {\n");
            let _ = writeln!(
                out,
                "            {}(lam_last_out_{j});",
                drop_fn_name(&sum_ty)
            );
            out.push_str("        }\n");
            let _ = writeln!(out, "        lam_last_out_{j} = lam_step_out_{out_idx};");
        }

        // Enqueue returned `ActQ` lists (reversing to chronological order and freeing cons cells).
        for idx in 0..n_sched {
            let out_idx = n_state + idx;
            let _ = writeln!(
                out,
                "        lam_actq_enqueue_list_{idx}(&lam_actq_{idx}, lam_cur_tag, lam_step_out_{out_idx});"
            );
        }

        // Tag-end epoch `!Bytes` reclamation barrier (`specs/014-c99-epoch-reclamation.md` §3.3).
        out.push_str("        (void)lam_rt_epoch_begin();\n");
        for (idx, slot) in harness.state_slots.iter().enumerate() {
            let _ = writeln!(
                out,
                "        if (lam_st_init_{idx}) {{ {}(lam_st_{idx}); }}",
                mark_fn_name(&slot.ty)
            );
        }
        for idx in 0..n_sched {
            let _ = writeln!(out, "        lam_actq_mark_{idx}(&lam_actq_{idx});");
        }
        for (j, port) in harness.root_outputs.iter().enumerate() {
            let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
            let _ = writeln!(
                out,
                "        {}(lam_last_out_{j});",
                mark_fn_name(&sum_ty)
            );
        }
        out.push_str("        (void)lam_rt_epoch_reclaim();\n");

        out.push_str("        lam_last_tag = lam_cur_tag;\n");
        out.push_str("        lam_has_last_tag = true;\n");
        out.push_str("        lam_steps_done += 1;\n");
        out.push_str("    }\n");
    }

    // 4. Print byte-for-byte identical output to `laminar run --reactor <Name> --steps <N>`.
    out.push_str("    if (lam_has_last_tag) {\n");
    let _ = writeln!(
        out,
        "        printf(\"OK: %s completed %zu tag step(s) through (%\" PRIu64 \", %\" PRIu64 \")\\n\", {}, lam_steps_done, lam_last_tag.t, lam_last_tag.m);",
        format_c_str(reactor)
    );
    out.push_str("    } else {\n");
    let _ = writeln!(
        out,
        "        printf(\"OK: %s completed 0 tag step(s) through none\\n\", {});",
        format_c_str(reactor)
    );
    out.push_str("    }\n");

    for (idx, slot) in harness.state_slots.iter().enumerate() {
        let _ = writeln!(out, "    if (lam_st_init_{idx}) {{");
        let _ = writeln!(
            out,
            "        printf(\"  state %s = \", {});",
            format_c_str(&slot.qualified_name)
        );
        let _ = writeln!(out, "        {}(lam_st_{idx});", fmt_fn_name(&slot.ty));
        out.push_str("        printf(\"\\n\");\n");
        out.push_str("    }\n");
    }

    if !harness.root_outputs.is_empty() {
        out.push_str("    if (lam_steps_done > 0) {\n");
        for (j, port) in harness.root_outputs.iter().enumerate() {
            let _ = writeln!(
                out,
                "        printf(\"  last output %s = \", {});",
                format_c_str(&port.name)
            );
            let _ = writeln!(out, "        if (lam_last_out_{j}.tag == INT64_C(0)) {{");
            out.push_str("            printf(\"Absent\\n\");\n");
            if port.ty.is_unit_erased() {
                out.push_str("        } else {\n");
                out.push_str("            printf(\"Present(())\\n\");\n");
                out.push_str("        }\n");
            } else {
                out.push_str("        } else {\n");
                out.push_str("            printf(\"Present(\");\n");
                let _ = writeln!(
                    out,
                    "            {}(lam_last_out_{j}.inr);",
                    fmt_fn_name(&port.ty)
                );
                out.push_str("            printf(\")\\n\");\n");
                out.push_str("        }\n");
            }
        }
        out.push_str("    }\n");
    }

    out.push_str("    size_t lam_leaked_queued = 0;\n");
    for idx in 0..harness.scheduled_actions.len() {
        let _ = writeln!(
            out,
            "    lam_leaked_queued += lam_actq_count_linear_{idx}(&lam_actq_{idx});"
        );
    }
    out.push_str(
        "    printf(\"  live_bufs = %zu, leaked = %zu\\n\", lam_live_bufs_last, lam_leaked_queued);\n",
    );

    // 5. Leak-free teardown of all queues, states, last outputs, and frozen slabs.
    for idx in 0..harness.scheduled_actions.len() {
        let _ = writeln!(out, "    lam_actq_free_{idx}(&lam_actq_{idx});");
    }
    for (idx, slot) in harness.state_slots.iter().enumerate() {
        let _ = writeln!(out, "    if (lam_st_init_{idx}) {{");
        let _ = writeln!(out, "        {}(lam_st_{idx});", drop_fn_name(&slot.ty));
        out.push_str("    }\n");
    }
    for (j, port) in harness.root_outputs.iter().enumerate() {
        let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
        let _ = writeln!(out, "    if (lam_steps_done > 0) {{");
        let _ = writeln!(
            out,
            "        {}(lam_last_out_{j});",
            drop_fn_name(&sum_ty)
        );
        out.push_str("    }\n");
    }
    out.push_str("    lam_rt_maybe_trace_epochs();\n");
    out.push_str("    lam_rt_release_frozen();\n");
    if slab_pool {
        out.push_str("    lam_rt_pool_drain();\n");
    }
    out.push_str("    return 0;\n");
    out.push_str("}\n");
}

pub(crate) fn emit_lifecycle_call(
    lc: &LifecycleCallSpec,
    lc_proc: &LpvmProc,
    lc_idx: usize,
    _harness: &ReactorHarnessSpec,
    out: &mut String,
) {
    let mut args = Vec::new();
    if lc.takes_state_in {
        let slot = lc.state_slot.expect("takes_state_in requires state_slot");
        args.push(format!("lam_st_{slot}"));
    }
    for ty in &lc.source_port_types {
        let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), ty.clone()));
        args.push(format!("({sum_c}){{ .tag = INT64_C(0) }}"));
    }
    for ty in &lc.multi_writer_effect_types {
        let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), ty.clone()));
        args.push(format!("({sum_c}){{ .tag = INT64_C(0) }}"));
    }
    for _ in &lc.scheduled_action_indices {
        args.push("NULL".to_string());
    }

    let fn_name = proc_fn_name(&lc.proc_name);
    let call_expr = format!("{fn_name}({})", args.join(", "));
    let n_out = lc_proc.outputs.len();
    match n_out {
        0 => {
            let _ = writeln!(out, "            {call_expr};");
        }
        1 => {
            let ty_c = c_type_name(&lc_proc.outputs[0].ty);
            let _ = writeln!(out, "            {ty_c} lam_lc_{lc_idx}_out_0 = {call_expr};");
        }
        _ => {
            let ret_ty = proc_ret_type(&lc.proc_name);
            let _ = writeln!(out, "            {ret_ty} lam_lc_{lc_idx}_ret = {call_expr};");
            for (o_idx, oreg) in lc_proc.outputs.iter().enumerate() {
                let ty_c = c_type_name(&oreg.ty);
                let _ = writeln!(
                    out,
                    "            {ty_c} lam_lc_{lc_idx}_out_{o_idx} = lam_lc_{lc_idx}_ret.out_{o_idx};"
                );
            }
        }
    }

    let mut cursor = 0usize;
    if lc.produces_state_out {
        let slot = lc.state_slot.expect("produces_state_out requires state_slot");
        let _ = writeln!(out, "            lam_st_{slot} = lam_lc_{lc_idx}_out_{cursor};");
        let _ = writeln!(out, "            lam_st_init_{slot} = true;");
        cursor += 1;
    }
    for (eff_ty, opt_root) in &lc.effect_out_types {
        let sum_ty = PlainType::sum(PlainType::unit(), eff_ty.clone());
        if let Some(r_idx) = opt_root {
            let _ = writeln!(
                out,
                "            if (lam_lc_{lc_idx}_out_{cursor}.tag != INT64_C(0)) {{"
            );
            let _ = writeln!(out, "                if (lam_has_startup_ov_{r_idx}) {{");
            let _ = writeln!(
                out,
                "                    {}(lam_startup_ov_{r_idx});",
                drop_fn_name(&sum_ty)
            );
            out.push_str("                }\n");
            let _ = writeln!(
                out,
                "                lam_startup_ov_{r_idx} = lam_lc_{lc_idx}_out_{cursor};"
            );
            let _ = writeln!(out, "                lam_has_startup_ov_{r_idx} = true;");
            out.push_str("            }\n");
        } else {
            let _ = writeln!(
                out,
                "            {}(lam_lc_{lc_idx}_out_{cursor});",
                drop_fn_name(&sum_ty)
            );
        }
        cursor += 1;
    }
    for &sched_idx in &lc.scheduled_action_indices {
        let _ = writeln!(
            out,
            "            lam_actq_enqueue_list_{sched_idx}(&lam_actq_{sched_idx}, lam_cur_tag, lam_lc_{lc_idx}_out_{cursor});"
        );
        cursor += 1;
    }
}

pub(crate) fn emit_superdense_tag_helpers(out: &mut String) {
    out.push_str(
        r#"/* Superdense (t, m) tag arithmetic for standalone reactor harness */
typedef struct {
    uint64_t t;
    uint64_t m;
} lam_tag_t;

static inline uint64_t lam_u64_sat_add(uint64_t a, uint64_t b) {
    return (a > UINT64_MAX - b) ? UINT64_MAX : (a + b);
}

static inline int lam_tag_cmp(lam_tag_t a, lam_tag_t b) {
    if (a.t != b.t) {
        return (a.t < b.t) ? -1 : 1;
    }
    if (a.m != b.m) {
        return (a.m < b.m) ? -1 : 1;
    }
    return 0;
}

static inline lam_tag_t lam_tag_advance(lam_tag_t cur, uint64_t d) {
    if (d == 0) {
        return (lam_tag_t){ .t = cur.t, .m = lam_u64_sat_add(cur.m, 1) };
    }
    return (lam_tag_t){ .t = lam_u64_sat_add(cur.t, d), .m = 0 };
}

"#,
    );
}

pub(crate) fn emit_reactor_action_queues(harness: &ReactorHarnessSpec, out: &mut String) {
    for (idx, act) in harness.scheduled_actions.iter().enumerate() {
        let is_unit = act.payload_ty.is_unit_erased();
        let payload_c = if is_unit {
            String::new()
        } else {
            c_type_name(&act.payload_ty)
        };
        let list_ty = list_type_of(&act_queue_elem_type(&act.payload_ty));
        let list_c = c_type_name(&list_ty);

        let _ = writeln!(out, "typedef struct lam_actq_node_{idx} {{");
        let _ = writeln!(out, "    lam_tag_t tag;");
        if !is_unit {
            let _ = writeln!(out, "    {payload_c} payload;");
        }
        let _ = writeln!(out, "    struct lam_actq_node_{idx} *next;");
        let _ = writeln!(out, "}} lam_actq_node_{idx}_t;");
        let _ = writeln!(out, "typedef struct {{");
        let _ = writeln!(out, "    lam_actq_node_{idx}_t *head;");
        let _ = writeln!(out, "    bool has_last;");
        let _ = writeln!(out, "    lam_tag_t last_tag;");
        let _ = writeln!(out, "}} lam_actq_{idx}_t;\n");

        // Sorted insert helper:
        if is_unit {
            let _ = writeln!(
                out,
                "static inline void lam_actq_insert_{idx}(lam_actq_{idx}_t *q, lam_tag_t tag) {{"
            );
        } else {
            let _ = writeln!(
                out,
                "static inline void lam_actq_insert_{idx}(lam_actq_{idx}_t *q, lam_tag_t tag, {payload_c} payload) {{"
            );
        }
        let _ = writeln!(out, "    lam_actq_node_{idx}_t **link = &q->head;");
        let _ = writeln!(
            out,
            "    while (*link != NULL && lam_tag_cmp((*link)->tag, tag) < 0) {{"
        );
        let _ = writeln!(out, "        link = &(*link)->next;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(
            out,
            "    if (*link != NULL && lam_tag_cmp((*link)->tag, tag) == 0) {{"
        );
        if !is_unit {
            let _ = writeln!(
                out,
                "        {}((*link)->payload);",
                drop_fn_name(&act.payload_ty)
            );
            let _ = writeln!(out, "        (*link)->payload = payload;");
        }
        let _ = writeln!(out, "        return;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(
            out,
            "    lam_actq_node_{idx}_t *node = (lam_actq_node_{idx}_t *)malloc(sizeof(lam_actq_node_{idx}_t));"
        );
        let _ = writeln!(out, "    if (node == NULL) {{ lam_trap_oom(\"schedule\"); }}");
        let _ = writeln!(out, "    node->tag = tag;");
        if !is_unit {
            let _ = writeln!(out, "    node->payload = payload;");
        }
        let _ = writeln!(out, "    node->next = *link;");
        let _ = writeln!(out, "    *link = node;");
        let _ = writeln!(out, "}}\n");

        // Schedule helper mirroring `EventQueue::schedule_logical`:
        if is_unit {
            let _ = writeln!(
                out,
                "static inline void lam_actq_schedule_{idx}(lam_actq_{idx}_t *q, lam_tag_t cur_tag, int64_t delay_i64) {{"
            );
        } else {
            let _ = writeln!(
                out,
                "static inline void lam_actq_schedule_{idx}(lam_actq_{idx}_t *q, lam_tag_t cur_tag, int64_t delay_i64, {payload_c} payload) {{"
            );
        }
        let _ = writeln!(
            out,
            "    uint64_t add_d = (delay_i64 > 0) ? (uint64_t)delay_i64 : 0;"
        );
        let _ = writeln!(
            out,
            "    uint64_t d_eff = lam_u64_sat_add(UINT64_C({}), add_d);",
            act.min_delay
        );
        let _ = writeln!(out, "    lam_tag_t g_nom = lam_tag_advance(cur_tag, d_eff);");
        let _ = writeln!(out, "    if (q->has_last) {{");
        let _ = writeln!(out, "        lam_tag_t g_last = q->last_tag;");
        let _ = writeln!(
            out,
            "        uint64_t min_t = lam_u64_sat_add(g_last.t, UINT64_C({}));",
            act.min_spacing
        );
        let _ = writeln!(
            out,
            "        bool spacing_viol = (UINT64_C({}) > 0) && (g_nom.t < min_t);",
            act.min_spacing
        );
        let _ = writeln!(
            out,
            "        bool tag_coll = lam_tag_cmp(g_nom, g_last) <= 0;"
        );
        let _ = writeln!(out, "        if (spacing_viol || tag_coll) {{");
        match act.policy {
            CSpacingPolicy::Defer => {
                let _ = writeln!(
                    out,
                    "            lam_tag_t g_act = spacing_viol ? (lam_tag_t){{ .t = min_t, .m = 0 }} : (lam_tag_t){{ .t = g_last.t, .m = lam_u64_sat_add(g_last.m, 1) }};"
                );
                let _ = writeln!(out, "            q->last_tag = g_act;");
                if is_unit {
                    let _ = writeln!(out, "            lam_actq_insert_{idx}(q, g_act);");
                } else {
                    let _ = writeln!(
                        out,
                        "            lam_actq_insert_{idx}(q, g_act, payload);"
                    );
                }
                let _ = writeln!(out, "            return;");
            }
            CSpacingPolicy::Drop => {
                if !is_unit {
                    let _ = writeln!(
                        out,
                        "            {}(payload);",
                        drop_fn_name(&act.payload_ty)
                    );
                }
                let _ = writeln!(out, "            return;");
            }
            CSpacingPolicy::Replace => {
                let _ = writeln!(out, "            if (lam_tag_cmp(g_last, cur_tag) > 0) {{");
                let _ = writeln!(out, "                lam_actq_node_{idx}_t *it = q->head;");
                let _ = writeln!(out, "                while (it != NULL) {{");
                let _ = writeln!(
                    out,
                    "                    if (lam_tag_cmp(it->tag, g_last) == 0) {{"
                );
                if !is_unit {
                    let _ = writeln!(
                        out,
                        "                        {}(it->payload);",
                        drop_fn_name(&act.payload_ty)
                    );
                    let _ = writeln!(out, "                        it->payload = payload;");
                }
                let _ = writeln!(out, "                        return;");
                let _ = writeln!(out, "                    }}");
                let _ = writeln!(out, "                    it = it->next;");
                let _ = writeln!(out, "                }}");
                let _ = writeln!(out, "            }}");
                let _ = writeln!(
                    out,
                    "            lam_tag_t g_act = spacing_viol ? (lam_tag_t){{ .t = min_t, .m = 0 }} : (lam_tag_t){{ .t = cur_tag.t, .m = lam_u64_sat_add(cur_tag.m, 1) }};"
                );
                let _ = writeln!(out, "            q->last_tag = g_act;");
                if is_unit {
                    let _ = writeln!(out, "            lam_actq_insert_{idx}(q, g_act);");
                } else {
                    let _ = writeln!(
                        out,
                        "            lam_actq_insert_{idx}(q, g_act, payload);"
                    );
                }
                let _ = writeln!(out, "            return;");
            }
        }
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    q->has_last = true;");
        let _ = writeln!(out, "    q->last_tag = g_nom;");
        if is_unit {
            let _ = writeln!(out, "    lam_actq_insert_{idx}(q, g_nom);");
        } else {
            let _ = writeln!(out, "    lam_actq_insert_{idx}(q, g_nom, payload);");
        }
        let _ = writeln!(out, "}}\n");

        // Enqueue reversed ActQ list & free cons cells immediately:
        let _ = writeln!(
            out,
            "static inline void lam_actq_enqueue_list_{idx}(lam_actq_{idx}_t *q, lam_tag_t cur_tag, {list_c} raw) {{"
        );
        let _ = writeln!(out, "    {list_c} rev = NULL;");
        let _ = writeln!(out, "    while (raw != NULL) {{");
        let _ = writeln!(out, "        {list_c} next = raw->tail;");
        let _ = writeln!(out, "        raw->tail = rev;");
        let _ = writeln!(out, "        rev = raw;");
        let _ = writeln!(out, "        raw = next;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    while (rev != NULL) {{");
        let _ = writeln!(out, "        {list_c} next = rev->tail;");
        if is_unit {
            let _ = writeln!(
                out,
                "        lam_actq_schedule_{idx}(q, cur_tag, rev->head);"
            );
        } else {
            let _ = writeln!(
                out,
                "        lam_actq_schedule_{idx}(q, cur_tag, rev->head.fst, rev->head.snd);"
            );
        }
        let _ = writeln!(out, "        free(rev);");
        let _ = writeln!(out, "        rev = next;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}\n");

        // Count linear resources queued & free helper:
        let _ = writeln!(
            out,
            "static inline size_t lam_actq_count_linear_{idx}(const lam_actq_{idx}_t *q) {{"
        );
        if is_unit {
            let _ = writeln!(out, "    (void)q;");
            let _ = writeln!(out, "    return 0;");
        } else {
            let _ = writeln!(out, "    size_t acc = 0;");
            let _ = writeln!(out, "    const lam_actq_node_{idx}_t *cur = q->head;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(
                out,
                "        acc += {}(cur->payload);",
                count_linear_fn_name(&act.payload_ty)
            );
            let _ = writeln!(out, "        cur = cur->next;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return acc;");
        }
        let _ = writeln!(out, "}}\n");

        // Tag-epoch `!Bytes` root marker over pending `Q_E` payloads (`specs/014` §3.3):
        let _ = writeln!(
            out,
            "static inline void lam_actq_mark_{idx}(const lam_actq_{idx}_t *q) {{"
        );
        if is_unit || !type_contains_bytes(&act.payload_ty) {
            let _ = writeln!(out, "    (void)q;");
        } else {
            let _ = writeln!(out, "    const lam_actq_node_{idx}_t *cur = q->head;");
            let _ = writeln!(out, "    while (cur != NULL) {{");
            let _ = writeln!(
                out,
                "        {}(cur->payload);",
                mark_fn_name(&act.payload_ty)
            );
            let _ = writeln!(out, "        cur = cur->next;");
            let _ = writeln!(out, "    }}");
        }
        let _ = writeln!(out, "}}\n");

        let _ = writeln!(
            out,
            "static inline void lam_actq_free_{idx}(lam_actq_{idx}_t *q) {{"
        );
        let _ = writeln!(out, "    lam_actq_node_{idx}_t *cur = q->head;");
        let _ = writeln!(out, "    while (cur != NULL) {{");
        let _ = writeln!(out, "        lam_actq_node_{idx}_t *next = cur->next;");
        if !is_unit {
            let _ = writeln!(
                out,
                "        {}(cur->payload);",
                drop_fn_name(&act.payload_ty)
            );
        }
        let _ = writeln!(out, "        free(cur);");
        let _ = writeln!(out, "        cur = next;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    q->head = NULL;");
        let _ = writeln!(out, "}}\n");
    }
}
