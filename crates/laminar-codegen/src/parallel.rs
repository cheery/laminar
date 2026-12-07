//! POSIX/C99 `pthread` parallel reactor validation, sequential `effective_workers <= 1`
//! fallback, and persistent stratified 64-bit `i_anc` worker pool lowering
//! (`specs/017-c99-parallel-and-slab-pools.md` §§1–3).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use laminar_core::{Diagnostic, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, PlainType, Span};

use crate::emit::{is_codegen_builtin, BytesLiteralPool};
use crate::harness::{
    act_queue_elem_type, default_init_for_type, emit_c_init_val, emit_lifecycle_call,
    emit_reactor_action_queues, emit_superdense_tag_helpers, validate_reactor_common_specs,
    ENTRY_NOT_FOUND_BLIND_SPOT,
};
use crate::mangle::{extern_fn_name, format_c_str, proc_fn_name, proc_ret_type};
use crate::types::{
    c_type_name, count_bufs_fn_name, drop_fn_name, fmt_fn_name, list_type_of, mark_fn_name,
    remap_ids_fn_name, type_contains_linear_id, validate_maybe_unit_type, UNSUPPORTED_BLIND_SPOT,
};
use crate::{
    CExternPurity, CParallelReactionSpec, CParallelReactorPlan, CParallelTriggerSource,
    CodegenExtern, CodegenOptions, ReactorHarnessSpec, E_CODEGEN_ENTRY_NOT_FOUND,
    E_CODEGEN_UNSUPPORTED, E_FFI_NOT_THREAD_SAFE, E_FFI_PARALLEL_EFFECT_RACE,
};

const NOT_THREAD_SAFE_BLIND_SPOT: &str = "Enforces declared thread-safety metadata statically before emitting C99; cannot audit external C implementations of `lam_ext_*` for hidden global state or data races.";
const EFFECT_RACE_BLIND_SPOT: &str = "Prevents concurrent races among `EffectRoot` externs statically; relies on embedder honesty when classifying a linked C function `lam_ext_*` as `Pure` or `PureObserver`.";

/// Validates `ReactorHarnessSpec` and its `CParallelReactorPlan` when `opts.threads >= 2`,
/// including Stage-5.5 `C99-Parallel-Host-Sync` (`E-FFI-NOT-THREAD-SAFE`) and
/// `C99-Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`) checks (`specs/017` §2.6).
pub fn validate_parallel_reactor_harness(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    reactor: &str,
    harness: &ReactorHarnessSpec,
    opts: &CodegenOptions,
    default_span: &Span,
) -> Result<(), Vec<Diagnostic>> {
    let Some(plan) = &harness.parallel_plan else {
        return Err(vec![Diagnostic::new(
            E_CODEGEN_UNSUPPORTED,
            default_span.clone(),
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
    };

    let proc_map: BTreeMap<&str, &LpvmProc> = module
        .procs
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let harness_span = plan
        .reactions
        .iter()
        .find_map(|rx| proc_map.get(rx.proc_name.as_str()).map(|p| p.span.clone()))
        .or_else(|| {
            harness
                .constructive_startups
                .iter()
                .chain(harness.destructive_shutdowns.iter())
                .find_map(|lc| proc_map.get(lc.proc_name.as_str()).map(|p| p.span.clone()))
        })
        .unwrap_or_else(|| default_span.clone());

    let mut diags = Vec::new();
    validate_reactor_common_specs(module, reactor, harness, &harness_span, default_span, &mut diags);

    // Validate canonical ports & root port slot mappings.
    for (p_idx, port) in plan.ports.iter().enumerate() {
        let ctx = format!("Reactor `{reactor}` parallel canonical port #{p_idx}");
        if let Err(d) = validate_maybe_unit_type(&port.ty, &ctx, &harness_span) {
            diags.push(*d);
        }
    }
    if plan.root_input_port_slots.len() != harness.root_inputs.len() {
        diags.push(plan_unsupported_diag(
            &harness_span,
            format!(
                "Reactor `{reactor}` `CParallelReactorPlan::root_input_port_slots` length ({}) does not match `root_inputs` length ({}).",
                plan.root_input_port_slots.len(),
                harness.root_inputs.len()
            ),
        ));
    }
    for &slot in &plan.root_input_port_slots {
        if slot >= plan.ports.len() {
            diags.push(plan_unsupported_diag(
                &harness_span,
                format!(
                    "Reactor `{reactor}` `root_input_port_slots` references out-of-bounds canonical port slot `{slot}` (`ports.len() == {}`).",
                    plan.ports.len()
                ),
            ));
        }
    }
    if plan.root_output_port_slots.len() != harness.root_outputs.len() {
        diags.push(plan_unsupported_diag(
            &harness_span,
            format!(
                "Reactor `{reactor}` `CParallelReactorPlan::root_output_port_slots` length ({}) does not match `root_outputs` length ({}).",
                plan.root_output_port_slots.len(),
                harness.root_outputs.len()
            ),
        ));
    }
    for &slot in &plan.root_output_port_slots {
        if slot >= plan.ports.len() {
            diags.push(plan_unsupported_diag(
                &harness_span,
                format!(
                    "Reactor `{reactor}` `root_output_port_slots` references out-of-bounds canonical port slot `{slot}` (`ports.len() == {}`).",
                    plan.ports.len()
                ),
            ));
        }
    }
    if plan.transitive_ancestors.len() != plan.reactions.len() {
        diags.push(plan_unsupported_diag(
            &harness_span,
            format!(
                "Reactor `{reactor}` `CParallelReactorPlan::transitive_ancestors` length ({}) does not match `reactions` length ({}).",
                plan.transitive_ancestors.len(),
                plan.reactions.len()
            ),
        ));
    }
    if !plan.reactions.is_empty() && plan.reactions_by_level.len() <= plan.max_level as usize {
        diags.push(plan_unsupported_diag(
            &harness_span,
            format!(
                "Reactor `{reactor}` `CParallelReactorPlan::reactions_by_level` length ({}) cannot index `max_level` ({}).",
                plan.reactions_by_level.len(),
                plan.max_level
            ),
        ));
    }

    // Validate every reaction spec and its corresponding `LpvmProc` ABI.
    for (idx, rx) in plan.reactions.iter().enumerate() {
        if rx.topo_rank != idx {
            diags.push(plan_unsupported_diag(
                &harness_span,
                format!(
                    "Reactor `{reactor}` reaction `{}` has `topo_rank = {}`, expected `{idx}`.",
                    rx.qualified_name, rx.topo_rank
                ),
            ));
        }
        if rx.level > plan.max_level {
            diags.push(plan_unsupported_diag(
                &harness_span,
                format!(
                    "Reactor `{reactor}` reaction `{}` has `level = {}` exceeding `max_level = {}`.",
                    rx.qualified_name, rx.level, plan.max_level
                ),
            ));
        }
        if let Some(s_slot) = rx.state_slot {
            if s_slot >= harness.state_slots.len() {
                diags.push(plan_unsupported_diag(
                    &harness_span,
                    format!(
                        "Reactor `{reactor}` reaction `{}` references out-of-bounds state slot `{s_slot}` (`state_slots.len() == {}`).",
                        rx.qualified_name,
                        harness.state_slots.len()
                    ),
                ));
            }
        }
        for trig in &rx.triggers {
            match trig {
                CParallelTriggerSource::Startup | CParallelTriggerSource::Shutdown => {}
                CParallelTriggerSource::Port { port_slot, .. } => {
                    if *port_slot >= plan.ports.len() {
                        diags.push(plan_unsupported_diag(
                            &harness_span,
                            format!(
                                "Reactor `{reactor}` reaction `{}` trigger references out-of-bounds port slot `{port_slot}` (`ports.len() == {}`).",
                                rx.qualified_name,
                                plan.ports.len()
                            ),
                        ));
                    }
                }
                CParallelTriggerSource::Action { action_slot, .. } => {
                    if *action_slot >= harness.triggered_actions.len() {
                        diags.push(plan_unsupported_diag(
                            &harness_span,
                            format!(
                                "Reactor `{reactor}` reaction `{}` trigger references out-of-bounds action slot `{action_slot}` (`triggered_actions.len() == {}`).",
                                rx.qualified_name,
                                harness.triggered_actions.len()
                            ),
                        ));
                    }
                }
            }
        }
        for &src_slot in &rx.sources {
            if src_slot >= plan.ports.len() {
                diags.push(plan_unsupported_diag(
                    &harness_span,
                    format!(
                        "Reactor `{reactor}` reaction `{}` source references out-of-bounds port slot `{src_slot}` (`ports.len() == {}`).",
                        rx.qualified_name,
                        plan.ports.len()
                    ),
                ));
            }
        }
        for eff in &rx.effects {
            if eff.port_slot >= plan.ports.len() {
                diags.push(plan_unsupported_diag(
                    &harness_span,
                    format!(
                        "Reactor `{reactor}` reaction `{}` effect references out-of-bounds port slot `{}` (`ports.len() == {}`).",
                        rx.qualified_name,
                        eff.port_slot,
                        plan.ports.len()
                    ),
                ));
            }
        }
        for &a_slot in &rx.scheduled_action_slots {
            if a_slot >= harness.scheduled_actions.len() {
                diags.push(plan_unsupported_diag(
                    &harness_span,
                    format!(
                        "Reactor `{reactor}` reaction `{}` references out-of-bounds scheduled action slot `{a_slot}` (`scheduled_actions.len() == {}`).",
                        rx.qualified_name,
                        harness.scheduled_actions.len()
                    ),
                ));
            }
        }

        let Some(&rx_proc) = proc_map.get(rx.proc_name.as_str()) else {
            diags.push(
                Diagnostic::new(
                    E_CODEGEN_ENTRY_NOT_FOUND,
                    default_span.clone(),
                    format!(
                        "Reactor `{reactor}` parallel reaction procedure `{}` (for `{}`) was not found in compiled module `{}`.",
                        rx.proc_name, rx.qualified_name, default_span.file
                    ),
                )
                .with_repairs([
                    "Pass `CompiledArtifact::parallel_plan.lpvm` (preserving individual `react_*` procedures) when emitting with `--threads >= 2`",
                    "emit single-threaded ISO C99 with `--threads 1` against `step_tag_<root>`",
                ])
                .with_blind_spot(ENTRY_NOT_FOUND_BLIND_SPOT),
            );
            continue;
        };

        let (expected_in, expected_out) = expected_reaction_arity(rx);
        if rx_proc.inputs.len() != expected_in || rx_proc.outputs.len() != expected_out {
            diags.push(plan_unsupported_diag(
                &rx_proc.span,
                format!(
                    "Reactor `{reactor}` reaction procedure `{}` has ABI ({} ; {}), but `CParallelReactionSpec` for `{}` describes ({expected_in} ; {expected_out}).",
                    rx.proc_name,
                    rx_proc.inputs.len(),
                    rx_proc.outputs.len(),
                    rx.qualified_name
                ),
            ));
        }
    }

    // Validate `reactions_by_level` partition consistency.
    if !plan.reactions.is_empty() {
        let mut seen_ranks = BTreeSet::new();
        for (lvl_idx, ranks) in plan.reactions_by_level.iter().enumerate() {
            for &rank in ranks {
                if rank >= plan.reactions.len() {
                    diags.push(plan_unsupported_diag(
                        &harness_span,
                        format!(
                            "Reactor `{reactor}` `reactions_by_level[{lvl_idx}]` references out-of-bounds rank `{rank}` (`reactions.len() == {}`).",
                            plan.reactions.len()
                        ),
                    ));
                } else if plan.reactions[rank].level as usize != lvl_idx {
                    diags.push(plan_unsupported_diag(
                        &harness_span,
                        format!(
                            "Reactor `{reactor}` `reactions_by_level[{lvl_idx}]` contains rank `{rank}` whose level is `{}`.",
                            plan.reactions[rank].level
                        ),
                    ));
                } else if !seen_ranks.insert(rank) {
                    diags.push(plan_unsupported_diag(
                        &harness_span,
                        format!(
                            "Reactor `{reactor}` `reactions_by_level` lists duplicate reaction rank `{rank}`."
                        ),
                    ));
                }
            }
        }
        if seen_ranks.len() != plan.reactions.len() {
            diags.push(plan_unsupported_diag(
                &harness_span,
                format!(
                    "Reactor `{reactor}` `reactions_by_level` covers {} reaction(s), expected {}.",
                    seen_ranks.len(),
                    plan.reactions.len()
                ),
            ));
        }
    }

    // Stage-5.5 static parallel host checks (`specs/017` §2.6):
    // Rule `C99-Parallel-Host-Sync` (`E-FFI-NOT-THREAD-SAFE`) and
    // Rule `C99-Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`).
    validate_parallel_host_rules(
        reactor,
        plan,
        &proc_map,
        externs,
        opts,
        default_span,
        &mut diags,
    );

    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn validate_parallel_host_rules(
    reactor: &str,
    plan: &CParallelReactorPlan,
    proc_map: &BTreeMap<&str, &LpvmProc>,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
    default_span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    let extern_spans: BTreeMap<&str, &Span> = externs
        .iter()
        .map(|ext| (ext.name.as_str(), &ext.span))
        .collect();
    let span_of = |name: &str| -> Span {
        extern_spans
            .get(name)
            .copied()
            .cloned()
            .unwrap_or_else(|| default_span.clone())
    };

    let mut per_rx_externs: Vec<BTreeSet<String>> = Vec::with_capacity(plan.reactions.len());
    let mut e_reg_first_rx: BTreeMap<String, String> = BTreeMap::new();

    for rx in &plan.reactions {
        let mut reachable = BTreeSet::new();
        for ext in &rx.reachable_externs {
            if !is_codegen_builtin(ext) {
                reachable.insert(ext.clone());
            }
        }
        collect_module_reachable_externs(&rx.proc_name, proc_map, &mut reachable);
        for ext in &reachable {
            e_reg_first_rx
                .entry(ext.clone())
                .or_insert_with(|| rx.qualified_name.clone());
        }
        per_rx_externs.push(reachable);
    }

    // 1. `C99-Parallel-Host-Sync` (`E-FFI-NOT-THREAD-SAFE`).
    for (ext, rx_name) in &e_reg_first_rx {
        let attr = opts
            .extern_parallel_attrs
            .get(ext)
            .copied()
            .unwrap_or_default();
        if !attr.thread_safe {
            let c_sym = extern_fn_name(ext);
            diags.push(
                Diagnostic::new(
                    E_FFI_NOT_THREAD_SAFE,
                    span_of(ext),
                    format!(
                        "External procedure `{ext}` reachable from regular reaction `{rx_name}` is not marked POSIX-thread-safe for `--threads {}` C99 emission, so concurrent worker threads cannot invoke `{c_sym}` safely.",
                        opts.threads
                    ),
                )
                .with_repairs([
                    format!(
                        "Audit `{c_sym}` for POSIX thread safety and register `CExternParallelAttr {{ thread_safe: true, .. }}` (or a `Send + Sync` handler in `HostRegistry`)"
                    ),
                    "emit single-threaded ISO C99 with `--threads 1`".to_string(),
                ])
                .with_blind_spot(NOT_THREAD_SAFE_BLIND_SPOT),
            );
        }
    }

    // 2. `C99-Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`).
    let eff_exts: Vec<Vec<&str>> = per_rx_externs
        .iter()
        .map(|exts| {
            exts.iter()
                .filter(|ext| {
                    let attr = opts
                        .extern_parallel_attrs
                        .get(ext.as_str())
                        .copied()
                        .unwrap_or_default();
                    attr.purity == CExternPurity::EffectRoot
                })
                .map(String::as_str)
                .collect()
        })
        .collect();

    for i in 0..plan.reactions.len() {
        if eff_exts[i].is_empty() {
            continue;
        }
        for j in (i + 1)..plan.reactions.len() {
            if eff_exts[j].is_empty() {
                continue;
            }
            let comparable = plan
                .transitive_ancestors
                .get(j)
                .is_some_and(|anc| anc.contains(&i))
                || plan
                    .transitive_ancestors
                    .get(i)
                    .is_some_and(|anc| anc.contains(&j));
            if !comparable {
                let r1 = &plan.reactions[i];
                let r2 = &plan.reactions[j];
                let ext1 = eff_exts[i][0];
                let ext2 = eff_exts[j][0];
                diags.push(
                    Diagnostic::new(
                        E_FFI_PARALLEL_EFFECT_RACE,
                        span_of(ext1),
                        format!(
                            "Causally incomparable regular reactions `{}` (calling `EffectRoot` extern `{ext1}`) and `{}` (calling `EffectRoot` extern `{ext2}`) can execute concurrently under `--threads {}`, risking nondeterministic host-effect ordering and `1`-vs-`N` trace divergence.",
                            r1.qualified_name, r2.qualified_name, opts.threads
                        ),
                    )
                    .with_repairs([
                        format!(
                            "If `{ext1}` is deterministic and side-effect-free, classify it explicitly as `CExternPurity::Pure` or `CExternPurity::PureObserver` (`HostPurity::Pure` / `PureObserver`)"
                        ),
                        format!(
                            "introduce a causal port or intra-reactor priority dependency ordering `{}` and `{}` in `γ_N({reactor})`",
                            r1.qualified_name, r2.qualified_name
                        ),
                        "emit single-threaded ISO C99 with `--threads 1`".to_string(),
                    ])
                    .with_blind_spot(EFFECT_RACE_BLIND_SPOT),
                );
            }
        }
    }
}

fn collect_module_reachable_externs(
    entry_proc: &str,
    proc_map: &BTreeMap<&str, &LpvmProc>,
    out_externs: &mut BTreeSet<String>,
) {
    let mut visited = BTreeSet::new();
    let mut stack = vec![entry_proc];
    while let Some(name) = stack.pop() {
        if !visited.insert(name) {
            continue;
        }
        let Some(&proc_ir) = proc_map.get(name) else {
            continue;
        };
        collect_body_externs(&proc_ir.body, proc_map, &mut stack, out_externs);
    }
}

fn collect_body_externs<'a>(
    body: &'a LpvmBody,
    proc_map: &BTreeMap<&'a str, &'a LpvmProc>,
    stack: &mut Vec<&'a str>,
    out_externs: &mut BTreeSet<String>,
) {
    for goal in &body.goals {
        match goal {
            LpvmGoal::PrimOp { op, .. } => {
                if !is_codegen_builtin(op) {
                    out_externs.insert(op.clone());
                }
            }
            LpvmGoal::Call { callee, .. } => {
                if proc_map.contains_key(callee.as_str()) {
                    stack.push(callee.as_str());
                } else if !is_codegen_builtin(callee) {
                    out_externs.insert(callee.clone());
                }
            }
            _ => {}
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_body_externs(on_true, proc_map, stack, out_externs);
        collect_body_externs(on_false, proc_map, stack, out_externs);
    }
}

fn expected_reaction_arity(rx: &CParallelReactionSpec) -> (usize, usize) {
    let state_in = usize::from(rx.state_slot.is_some());
    let trig_in = if rx.triggers.len() == 1 {
        match &rx.triggers[0] {
            CParallelTriggerSource::Startup | CParallelTriggerSource::Shutdown => 0,
            CParallelTriggerSource::Port { is_unit_erased, .. }
            | CParallelTriggerSource::Action { is_unit_erased, .. } => usize::from(!*is_unit_erased),
        }
    } else {
        rx.triggers.len()
    };
    let src_in = rx.sources.len();
    let mw_eff_in = rx
        .effects
        .iter()
        .filter(|e| e.is_multi_writer_shared)
        .count();
    let actq_in = rx.scheduled_action_slots.len();

    let expected_in = state_in + trig_in + src_in + mw_eff_in + actq_in;
    let expected_out = state_in + rx.effects.len() + actq_in;
    (expected_in, expected_out)
}

fn plan_unsupported_diag(span: &Span, violation: String) -> Diagnostic {
    Diagnostic::new(E_CODEGEN_UNSUPPORTED, span.clone(), violation)
        .with_repairs([
            "Build `CParallelReactorPlan` directly from `CompiledArtifact::parallel_plan`",
            "ensure every reaction, port, state, and action index matches `ReactorHarnessSpec`",
        ])
        .with_blind_spot(UNSUPPORTED_BLIND_SPOT)
}

/// Shared context for emitting parallel (`threads >= 2`) reactor step harnesses.
pub(crate) struct ParallelReactorEmitCtx<'a> {
    pub reactor: &'a str,
    pub steps: usize,
    pub harness: &'a ReactorHarnessSpec,
    pub plan: &'a CParallelReactorPlan,
    pub opts: &'a CodegenOptions,
}

/// Emits the standalone `main()` driver for `EntryMode::ReactorSteps` with `opts.threads >= 2`:
/// - When `effective_workers <= 1`: executes `plan.reactions[0..K]` sequentially in canonical
///   `topo_rank` order with **zero** `pthread` overhead (`specs/017` §2.1).
/// - When `effective_workers >= 2`: emits the persistent POSIX/C99 `pthread` worker pool
///   over stratified 64-bit `i_anc` / `anc_mask_strict` masks with modulo-64 `pending_counts`,
///   quiescent-barrier canonical `topo_rank` frozen-slab splicing, lane-ID remapping, and
///   isolated `jmp_buf` `earliest_fault_rank` trap precedence (`specs/017` §§2.2–2.5).
pub(crate) fn emit_parallel_reactor_steps_main(
    module: &LpvmModule,
    ctx: ParallelReactorEmitCtx<'_>,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    let effective_workers = ctx.plan.effective_workers(ctx.opts.threads);
    if effective_workers <= 1 {
        emit_sequential_plan_reactor_main(module, &ctx, bytes_pool, out);
    } else {
        emit_pthread_pool_reactor_main(module, &ctx, effective_workers, bytes_pool, out);
    }
}

/// Emits zero-`pthread` sequential `plan.reactions[0..K]` execution (`effective_workers <= 1`).
fn emit_sequential_plan_reactor_main(
    module: &LpvmModule,
    ctx: &ParallelReactorEmitCtx<'_>,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    let reactor = ctx.reactor;
    let steps = ctx.steps;
    let harness = ctx.harness;
    let plan = ctx.plan;
    let slab_pool = ctx.opts.slab_pool;
    let proc_map: BTreeMap<&str, &LpvmProc> = module
        .procs
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    emit_superdense_tag_helpers(out);
    emit_reactor_action_queues(harness, out);

    out.push_str("int main(void) {\n");
    let mut tmp_counter = 0usize;

    emit_main_state_and_queue_decls(harness, bytes_pool, &mut tmp_counter, out);

    let n_sched = harness.scheduled_actions.len();
    let n_out = harness.root_outputs.len();
    let unit_sum_c = c_type_name(&PlainType::sum(PlainType::unit(), PlainType::unit()));

    if steps > 0 {
        let _ = writeln!(out, "    while (lam_steps_done < (size_t){steps}U) {{");
        emit_tag_advance_and_startups(module, harness, out);
        emit_pop_triggered_actions(harness, out);

        // Tag-local canonical port slots & ActQ accumulators.
        for (p_idx, port) in plan.ports.iter().enumerate() {
            let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), port.ty.clone()));
            let _ = writeln!(
                out,
                "        {sum_c} lam_port_{p_idx} = ({sum_c}){{ .tag = INT64_C(0) }};"
            );
        }
        for a_idx in 0..n_sched {
            let list_ty = list_type_of(&act_queue_elem_type(
                &harness.scheduled_actions[a_idx].payload_ty,
            ));
            let list_c = c_type_name(&list_ty);
            let _ = writeln!(out, "        {list_c} lam_actq_out_{a_idx} = NULL;");
        }

        out.push_str("        lam_rt_epoch_pin_begin();\n");
        for (rank, rx) in plan.reactions.iter().enumerate() {
            let rx_proc = proc_map[rx.proc_name.as_str()];
            let _ = writeln!(out, "        {{ /* reaction rank {rank}: {} */", rx.qualified_name);
            let all_absent_expr = build_all_absent_expr(rx, "lam_is_origin", "lam_port_", "lam_trig_");
            if let Some(cond) = all_absent_expr {
                let _ = writeln!(out, "            if ({cond}) {{");
                for eff in &rx.effects {
                    if !eff.is_multi_writer_shared {
                        let sum_c = c_type_name(&PlainType::sum(
                            PlainType::unit(),
                            plan.ports[eff.port_slot].ty.clone(),
                        ));
                        let _ = writeln!(
                            out,
                            "                lam_port_{} = ({sum_c}){{ .tag = INT64_C(0) }};",
                            eff.port_slot
                        );
                    }
                }
                out.push_str("            } else {\n");
                emit_sequential_rx_call(rx, rx_proc, &unit_sum_c, "                ", out);
                out.push_str("            }\n");
            } else {
                emit_sequential_rx_call(rx, rx_proc, &unit_sum_c, "            ", out);
            }
            out.push_str("        }\n");
        }
        out.push_str("        lam_rt_epoch_pin_end();\n");

        // Extract root outputs from canonical port slots.
        for (j, &port_slot) in plan.root_output_port_slots.iter().enumerate() {
            let sum_ty = PlainType::sum(PlainType::unit(), harness.root_outputs[j].ty.clone());
            let sum_c = c_type_name(&sum_ty);
            let _ = writeln!(
                out,
                "        {sum_c} lam_step_out_root_{j} = lam_port_{port_slot};"
            );
            if harness.root_outputs[j].ty.is_linear() {
                let _ = writeln!(out, "        lam_port_{port_slot}.tag = INT64_C(0);");
            }
        }

        emit_post_tag_commit_and_epoch(harness, n_sched, n_out, out);
        out.push_str("    }\n");
    }

    emit_main_summary_and_teardown(reactor, harness, slab_pool, out);
    out.push_str("    return 0;\n");
    out.push_str("}\n");
}

fn emit_sequential_rx_call(
    rx: &CParallelReactionSpec,
    rx_proc: &LpvmProc,
    unit_sum_c: &str,
    pad: &str,
    out: &mut String,
) {
    let mut args = Vec::new();
    let mut reset_linear = Vec::new();

    if let Some(s_slot) = rx.state_slot {
        args.push(format!("lam_st_{s_slot}"));
    }
    if rx.triggers.len() == 1 {
        match &rx.triggers[0] {
            CParallelTriggerSource::Startup | CParallelTriggerSource::Shutdown => {}
            CParallelTriggerSource::Port {
                port_slot,
                is_linear,
                is_unit_erased,
            } => {
                if !*is_unit_erased {
                    args.push(format!("lam_port_{port_slot}.inr"));
                }
                if *is_linear {
                    reset_linear.push(format!("lam_port_{port_slot}.tag = INT64_C(0);"));
                }
            }
            CParallelTriggerSource::Action {
                action_slot,
                is_linear,
                is_unit_erased,
            } => {
                if !*is_unit_erased {
                    args.push(format!("lam_trig_{action_slot}.inr"));
                }
                if *is_linear {
                    reset_linear.push(format!("lam_trig_{action_slot}.tag = INT64_C(0);"));
                }
            }
        }
    } else {
        for trig in &rx.triggers {
            match trig {
                CParallelTriggerSource::Startup => {
                    args.push(format!(
                        "({unit_sum_c}){{ .tag = lam_is_origin ? INT64_C(1) : INT64_C(0) }}"
                    ));
                }
                CParallelTriggerSource::Shutdown => {
                    args.push(format!("({unit_sum_c}){{ .tag = INT64_C(0) }}"));
                }
                CParallelTriggerSource::Port {
                    port_slot,
                    is_linear,
                    ..
                } => {
                    args.push(format!("lam_port_{port_slot}"));
                    if *is_linear {
                        reset_linear.push(format!("lam_port_{port_slot}.tag = INT64_C(0);"));
                    }
                }
                CParallelTriggerSource::Action {
                    action_slot,
                    is_linear,
                    ..
                } => {
                    args.push(format!("lam_trig_{action_slot}"));
                    if *is_linear {
                        reset_linear.push(format!("lam_trig_{action_slot}.tag = INT64_C(0);"));
                    }
                }
            }
        }
    }
    for &src_port in &rx.sources {
        args.push(format!("lam_port_{src_port}"));
    }
    for eff in &rx.effects {
        if eff.is_multi_writer_shared {
            args.push(format!("lam_port_{}", eff.port_slot));
        }
    }
    for &a_slot in &rx.scheduled_action_slots {
        args.push(format!("lam_actq_out_{a_slot}"));
    }

    let fn_name = proc_fn_name(&rx.proc_name);
    let call_expr = format!("{fn_name}({})", args.join(", "));
    let n_out = rx_proc.outputs.len();
    match n_out {
        0 => {
            let _ = writeln!(out, "{pad}{call_expr};");
        }
        1 => {
            let ty_c = c_type_name(&rx_proc.outputs[0].ty);
            let _ = writeln!(out, "{pad}{ty_c} lam_rx_out_0 = {call_expr};");
        }
        _ => {
            let ret_ty = proc_ret_type(&rx.proc_name);
            let _ = writeln!(out, "{pad}{ret_ty} lam_rx_ret = {call_expr};");
        }
    }
    for stmt in reset_linear {
        let _ = writeln!(out, "{pad}{stmt}");
    }

    let out_expr = |cursor: usize| -> String {
        if n_out == 1 {
            "lam_rx_out_0".to_string()
        } else {
            format!("lam_rx_ret.out_{cursor}")
        }
    };
    let mut cursor = 0usize;
    if let Some(s_slot) = rx.state_slot {
        let _ = writeln!(out, "{pad}lam_st_{s_slot} = {};", out_expr(cursor));
        let _ = writeln!(out, "{pad}lam_st_init_{s_slot} = true;");
        cursor += 1;
    }
    for eff in &rx.effects {
        let _ = writeln!(out, "{pad}lam_port_{} = {};", eff.port_slot, out_expr(cursor));
        cursor += 1;
    }
    for &a_slot in &rx.scheduled_action_slots {
        let _ = writeln!(out, "{pad}lam_actq_out_{a_slot} = {};", out_expr(cursor));
        cursor += 1;
    }
}

/// Emits the full persistent POSIX/C99 `pthread` worker pool reactor driver
/// (`effective_workers >= 2`, `specs/017` §§2.2–2.5).
fn emit_pthread_pool_reactor_main(
    module: &LpvmModule,
    ctx: &ParallelReactorEmitCtx<'_>,
    effective_workers: usize,
    bytes_pool: &BytesLiteralPool,
    out: &mut String,
) {
    let reactor = ctx.reactor;
    let steps = ctx.steps;
    let harness = ctx.harness;
    let plan = ctx.plan;
    let slab_pool = ctx.opts.slab_pool;
    let proc_map: BTreeMap<&str, &LpvmProc> = module
        .procs
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    emit_superdense_tag_helpers(out);
    emit_reactor_action_queues(harness, out);
    emit_pthread_scheduler_tables_and_engine(harness, plan, &proc_map, effective_workers, out);

    out.push_str("int main(void) {\n");
    let mut tmp_counter = 0usize;

    emit_main_state_and_queue_decls(harness, bytes_pool, &mut tmp_counter, out);

    let n_sched = harness.scheduled_actions.len();
    let n_out = harness.root_outputs.len();

    let _ = writeln!(out, "    size_t lam_max_steps = (size_t){steps}U;");
    out.push_str(
        r#"    if (lam_max_steps > 0U) {
        if (pthread_key_create(&lam_rt_tls_key, NULL) != 0) {
            lam_trap_oom("pthread_key_create");
        }
        lam_rt_tls_ready = true;
        lam_tag_dispatch_t *disp = (lam_tag_dispatch_t *)calloc((size_t)1U, sizeof(lam_tag_dispatch_t));
        if (disp == NULL) {
            lam_trap_oom("parallel_dispatch");
        }
        lam_worker_ctx_t *workers = (lam_worker_ctx_t *)calloc((size_t)LAM_NUM_WORKERS, sizeof(lam_worker_ctx_t));
        if (workers == NULL) {
            free(disp);
            lam_trap_oom("parallel_workers");
        }
        lam_worker_arg_t wargs[LAM_NUM_WORKERS];
        pthread_t threads[LAM_NUM_WORKERS];
        if (pthread_mutex_init(&disp->mu, NULL) != 0 ||
            pthread_cond_init(&disp->cv_workers, NULL) != 0 ||
            pthread_cond_init(&disp->cv_done, NULL) != 0) {
            free(workers);
            free(disp);
            lam_trap_oom("pthread_sync_init");
        }
        lam_rt_workers = workers;
        lam_rt_num_workers = (size_t)LAM_NUM_WORKERS;
        for (size_t w = 0U; w < (size_t)LAM_NUM_WORKERS; w++) {
            workers[w].worker_id = (int32_t)w;
            wargs[w].disp = disp;
            wargs[w].ctx = &workers[w];
            if (pthread_create(&threads[w], NULL, lam_worker_main, &wargs[w]) != 0) {
                pthread_mutex_lock(&disp->mu);
                disp->shutdown = true;
                pthread_cond_broadcast(&disp->cv_workers);
                pthread_mutex_unlock(&disp->mu);
                for (size_t j = 0U; j < w; j++) {
                    (void)pthread_join(threads[j], NULL);
                }
                lam_rt_workers = NULL;
                lam_rt_num_workers = 0U;
                lam_rt_tls_ready = false;
                (void)pthread_key_delete(lam_rt_tls_key);
                pthread_cond_destroy(&disp->cv_done);
                pthread_cond_destroy(&disp->cv_workers);
                pthread_mutex_destroy(&disp->mu);
                free(workers);
                free(disp);
                lam_trap_oom("pthread_create");
            }
        }
        lam_id_remap_t lam_remap = { NULL, 0U, 0U };

        while (lam_steps_done < lam_max_steps) {
"#,
    );

    // Indentation inside `while (lam_steps_done < lam_max_steps)` is 12 spaces (or reuse helpers at 8 spaces inside block).
    emit_tag_advance_and_startups(module, harness, out);
    emit_pop_triggered_actions(harness, out);

    // Prepare dispatch struct & wake persistent worker pool under `disp->mu`.
    out.push_str("        pthread_mutex_lock(&disp->mu);\n");
    out.push_str("        disp->is_origin = lam_is_origin;\n");
    for idx in 0..harness.state_slots.len() {
        let _ = writeln!(out, "        disp->lam_st_{idx} = lam_st_{idx};");
    }
    for (p_idx, port) in plan.ports.iter().enumerate() {
        let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), port.ty.clone()));
        let _ = writeln!(
            out,
            "        disp->lam_port_{p_idx} = ({sum_c}){{ .tag = INT64_C(0) }};"
        );
    }
    for t_idx in 0..harness.triggered_actions.len() {
        let _ = writeln!(out, "        disp->lam_trig_{t_idx} = lam_trig_{t_idx};");
    }
    for a_idx in 0..n_sched {
        let _ = writeln!(out, "        disp->lam_actq_out_{a_idx} = NULL;");
    }
    out.push_str(
        r#"        memset(disp->outcomes, 0, sizeof(disp->outcomes));
        lam_sched_reset_tag(disp);
        lam_rt_step_depth = 1U;
        disp->tag_gen += UINT64_C(1);
        disp->tag_active = true;
        pthread_cond_broadcast(&disp->cv_workers);
        while (disp->tag_active) {
            pthread_cond_wait(&disp->cv_done, &disp->mu);
        }
        lam_rt_step_depth = 0U;
        pthread_mutex_unlock(&disp->mu);

        /* Deterministic quiescent-barrier frozen-slab splicing (`topo_rank = 0..K-1`, `OQ-014-2`) */
        for (size_t r = 0U; r < (size_t)LAM_NUM_REACTIONS; r++) {
            lam_rx_outcome_t *o = &disp->outcomes[r];
            if (o->frozen_head != NULL) {
                o->frozen_tail->next = lam_rt_frozen_head;
                lam_rt_frozen_head = o->frozen_head;
                o->frozen_head = NULL;
                o->frozen_tail = NULL;
                lam_rt_epoch_stats.live_slabs += o->frozen_count;
                if (lam_rt_epoch_stats.live_slabs > lam_rt_epoch_stats.peak_live_slabs) {
                    lam_rt_epoch_stats.peak_live_slabs = lam_rt_epoch_stats.live_slabs;
                }
                lam_rt_epoch_stats.live_words += o->frozen_words;
                if (lam_rt_epoch_stats.live_words > lam_rt_epoch_stats.peak_live_words) {
                    lam_rt_epoch_stats.peak_live_words = lam_rt_epoch_stats.live_words;
                }
                lam_rt_epoch_stats.live_bytes += o->frozen_bytes;
                if (lam_rt_epoch_stats.live_bytes > lam_rt_epoch_stats.peak_live_bytes) {
                    lam_rt_epoch_stats.peak_live_bytes = lam_rt_epoch_stats.live_bytes;
                }
                lam_rt_epoch_stats.total_slabs_alloc += (uint64_t)o->frozen_count;
            }
        }

        /* Canonical `earliest_fault_rank` deterministic trap exit (`specs/017` §2.4) */
        if (disp->earliest_fault_rank < (size_t)LAM_NUM_REACTIONS) {
            pthread_mutex_lock(&disp->mu);
            disp->shutdown = true;
            pthread_cond_broadcast(&disp->cv_workers);
            pthread_mutex_unlock(&disp->mu);
            for (size_t w = 0U; w < (size_t)LAM_NUM_WORKERS; w++) {
                (void)pthread_join(threads[w], NULL);
            }
            fputs(disp->outcomes[disp->earliest_fault_rank].trap_msg, stderr);
            for (size_t r = 0U; r < (size_t)LAM_NUM_REACTIONS; r++) {
                free(disp->outcomes[r].minted_ids);
                disp->outcomes[r].minted_ids = NULL;
            }
            lam_rt_release_frozen();
"#,
    );
    if slab_pool {
        out.push_str("            lam_rt_pool_drain();\n");
    }
    out.push_str(
        r#"            lam_rt_workers = NULL;
            lam_rt_num_workers = 0U;
            lam_rt_tls_ready = false;
            (void)pthread_key_delete(lam_rt_tls_key);
            pthread_cond_destroy(&disp->cv_done);
            pthread_cond_destroy(&disp->cv_workers);
            pthread_mutex_destroy(&disp->mu);
            free(lam_remap.entries);
            free(workers);
            free(disp);
            exit(1);
        }

        /* Merge per-reaction capability deltas & build canonical lane-ID remap table (`rank = 0..K-1`) */
        lam_remap.len = 0U;
        for (size_t r = 0U; r < (size_t)LAM_NUM_REACTIONS; r++) {
            lam_rx_outcome_t *o = &disp->outcomes[r];
            if (o->live_bufs_delta >= 0) {
                lam_rt_live_bufs += (size_t)o->live_bufs_delta;
            } else {
                size_t dec = (size_t)(UINT64_C(0) - (uint64_t)o->live_bufs_delta);
                lam_rt_live_bufs = (lam_rt_live_bufs >= dec) ? (lam_rt_live_bufs - dec) : 0U;
            }
            lam_rt_frozen_bufs += o->frozen_bufs_delta;
            lam_rt_freed_bufs += o->freed_bufs_delta;
            if (o->live_handles_delta >= 0) {
                lam_rt_live_handles += (size_t)o->live_handles_delta;
            } else {
                size_t dec = (size_t)(UINT64_C(0) - (uint64_t)o->live_handles_delta);
                lam_rt_live_handles = (lam_rt_live_handles >= dec) ? (lam_rt_live_handles - dec) : 0U;
            }
            lam_rt_closed_handles += o->closed_handles_delta;
            for (size_t m_idx = 0U; m_idx < o->minted_len; m_idx++) {
                lam_id_remap_push(&lam_remap, o->minted_ids[m_idx], lam_rt_next_id++);
            }
            free(o->minted_ids);
            o->minted_ids = NULL;
            o->minted_len = 0U;
            o->minted_cap = 0U;
        }

"#,
    );

    // Copy updated states, ActQ lists, and root outputs back from `disp`, applying lane-ID remapping.
    for (idx, slot) in harness.state_slots.iter().enumerate() {
        let _ = writeln!(out, "        lam_st_{idx} = disp->lam_st_{idx};");
        if type_contains_linear_id(&slot.ty) {
            let _ = writeln!(
                out,
                "        if (lam_remap.len > 0U && lam_st_init_{idx}) {{ {}(&lam_st_{idx}, &lam_remap); }}",
                remap_ids_fn_name(&slot.ty)
            );
        }
    }
    for (a_idx, act) in harness.scheduled_actions.iter().enumerate() {
        let list_ty = list_type_of(&act_queue_elem_type(&act.payload_ty));
        let list_c = c_type_name(&list_ty);
        let _ = writeln!(
            out,
            "        {list_c} lam_actq_out_{a_idx} = disp->lam_actq_out_{a_idx};"
        );
        if type_contains_linear_id(&list_ty) {
            let _ = writeln!(
                out,
                "        if (lam_remap.len > 0U) {{ {}(&lam_actq_out_{a_idx}, &lam_remap); }}",
                remap_ids_fn_name(&list_ty)
            );
        }
    }
    for (j, &port_slot) in plan.root_output_port_slots.iter().enumerate() {
        let sum_ty = PlainType::sum(PlainType::unit(), harness.root_outputs[j].ty.clone());
        let sum_c = c_type_name(&sum_ty);
        let _ = writeln!(
            out,
            "        {sum_c} lam_step_out_root_{j} = disp->lam_port_{port_slot};"
        );
        if harness.root_outputs[j].ty.is_linear() {
            let _ = writeln!(out, "        disp->lam_port_{port_slot}.tag = INT64_C(0);");
        }
        if type_contains_linear_id(&sum_ty) {
            let _ = writeln!(
                out,
                "        if (lam_remap.len > 0U) {{ {}(&lam_step_out_root_{j}, &lam_remap); }}",
                remap_ids_fn_name(&sum_ty)
            );
        }
    }

    emit_post_tag_commit_and_epoch(harness, n_sched, n_out, out);

    out.push_str(
        r#"        }

        /* Clean persistent worker-pool shutdown & join (before summary & pool drain) */
        pthread_mutex_lock(&disp->mu);
        disp->shutdown = true;
        pthread_cond_broadcast(&disp->cv_workers);
        pthread_mutex_unlock(&disp->mu);
        for (size_t w = 0U; w < (size_t)LAM_NUM_WORKERS; w++) {
            (void)pthread_join(threads[w], NULL);
        }
        free(lam_remap.entries);
        pthread_cond_destroy(&disp->cv_done);
        pthread_cond_destroy(&disp->cv_workers);
        pthread_mutex_destroy(&disp->mu);
        free(disp);
"#,
    );

    // Note: keep `workers` alive until AFTER `lam_rt_maybe_trace_epochs()` and `lam_rt_pool_drain()`,
    // so `lam_rt_get_pool_stats()` aggregates worker pools accurately and `lam_rt_pool_drain()` frees them!
    emit_main_summary_and_teardown_with_worker_cleanup(reactor, harness, slab_pool, true, out);
    out.push_str("        free(workers);\n");
    out.push_str("        return 0;\n");
    out.push_str("    }\n");

    // `steps == 0` fast exit path (zero threads spawned).
    emit_main_summary_and_teardown_with_worker_cleanup(reactor, harness, slab_pool, false, out);
    out.push_str("    return 0;\n");
    out.push_str("}\n");
}

fn emit_pthread_scheduler_tables_and_engine(
    harness: &ReactorHarnessSpec,
    plan: &CParallelReactorPlan,
    proc_map: &BTreeMap<&str, &LpvmProc>,
    effective_workers: usize,
    out: &mut String,
) {
    let k = plan.reactions.len();
    let num_levels = (plan.max_level as usize) + 1;

    out.push_str("/* Stratified 64-bit `i_anc` POSIX/C99 parallel reactor scheduler (`specs/017` §2.3) */\n");
    let _ = writeln!(out, "#define LAM_NUM_REACTIONS ((size_t){k}U)");
    let _ = writeln!(out, "#define LAM_NUM_LEVELS    ((size_t){num_levels}U)");
    let _ = writeln!(out, "#define LAM_NUM_WORKERS   ((size_t){effective_workers}U)\n");

    out.push_str(
        r#"typedef enum {
    LAM_SLOT_PENDING = 0,
    LAM_SLOT_QUEUED = 1,
    LAM_SLOT_DISPATCHED = 2,
    LAM_SLOT_COMPLETED = 3,
    LAM_SLOT_SKIPPED = 4,
    LAM_SLOT_FAULTED = 5
} lam_slot_status_t;

typedef struct {
    uint32_t level;
    uint32_t chain_id;
    uint64_t anc_mask_strict;
    uint64_t reaction_id;
} lam_rx_meta_t;

typedef struct {
    bool faulted;
    char trap_msg[512];
    lam_frozen_node_t *frozen_head;
    lam_frozen_node_t *frozen_tail;
    size_t frozen_count;
    size_t frozen_words;
    size_t frozen_bytes;
    size_t frozen_bufs_delta;
    int64_t live_bufs_delta;
    size_t freed_bufs_delta;
    int64_t live_handles_delta;
    size_t closed_handles_delta;
    uint64_t *minted_ids;
    size_t minted_len;
    size_t minted_cap;
} lam_rx_outcome_t;

"#,
    );

    // Emit `lam_rx_meta[LAM_NUM_REACTIONS]`.
    out.push_str("static const lam_rx_meta_t lam_rx_meta[LAM_NUM_REACTIONS] = {\n");
    for (idx, rx) in plan.reactions.iter().enumerate() {
        let comma = if idx + 1 < k { "," } else { "" };
        let _ = writeln!(
            out,
            "    {{ {}U, {}U, UINT64_C({}), UINT64_C({}) }}{comma}",
            rx.level, rx.chain_id, rx.anc_mask_strict, rx.reaction_id
        );
    }
    out.push_str("};\n\n");

    // Emit CSR level-to-ranks tables.
    let mut offsets = Vec::with_capacity(num_levels + 1);
    let mut flat_ranks = Vec::with_capacity(k);
    offsets.push(0usize);
    for lvl in 0..num_levels {
        if let Some(ranks) = plan.reactions_by_level.get(lvl) {
            flat_ranks.extend_from_slice(ranks);
        }
        offsets.push(flat_ranks.len());
    }
    out.push_str("static const size_t lam_level_offsets[LAM_NUM_LEVELS + 1] = { ");
    for (idx, off) in offsets.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "(size_t){off}U");
    }
    out.push_str(" };\n");

    out.push_str("static const size_t lam_level_ranks[LAM_NUM_REACTIONS] = { ");
    for (idx, rank) in flat_ranks.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "(size_t){rank}U");
    }
    out.push_str(" };\n\n");

    // Emit typed `lam_tag_dispatch_t` (zero `void *` boxing, zero empty structs).
    out.push_str("typedef struct {\n");
    out.push_str("    pthread_mutex_t mu;\n");
    out.push_str("    pthread_cond_t cv_workers;\n");
    out.push_str("    pthread_cond_t cv_done;\n");
    out.push_str("    uint64_t tag_gen;\n");
    out.push_str("    bool tag_active;\n");
    out.push_str("    bool shutdown;\n");
    out.push_str("    bool is_origin;\n");
    out.push_str("    size_t active_workers;\n");
    out.push_str("    size_t earliest_fault_rank;\n");
    out.push_str("    uint32_t pending_counts[LAM_NUM_LEVELS][64];\n");
    out.push_str("    uint64_t level_masks[LAM_NUM_LEVELS];\n");
    out.push_str("    uint64_t prefix_pending[LAM_NUM_LEVELS];\n");
    out.push_str("    lam_slot_status_t status[LAM_NUM_REACTIONS];\n");
    out.push_str("    size_t ready_heap[LAM_NUM_REACTIONS];\n");
    out.push_str("    size_t ready_len;\n");
    out.push_str("    lam_rx_outcome_t outcomes[LAM_NUM_REACTIONS];\n");

    for (idx, slot) in harness.state_slots.iter().enumerate() {
        let _ = writeln!(out, "    {} lam_st_{idx};", c_type_name(&slot.ty));
    }
    for (p_idx, port) in plan.ports.iter().enumerate() {
        let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), port.ty.clone()));
        let _ = writeln!(out, "    {sum_c} lam_port_{p_idx};");
    }
    for (t_idx, act) in harness.triggered_actions.iter().enumerate() {
        let sum_c = c_type_name(&PlainType::sum(PlainType::unit(), act.payload_ty.clone()));
        let _ = writeln!(out, "    {sum_c} lam_trig_{t_idx};");
    }
    for (a_idx, act) in harness.scheduled_actions.iter().enumerate() {
        let list_ty = list_type_of(&act_queue_elem_type(&act.payload_ty));
        let _ = writeln!(out, "    {} lam_actq_out_{a_idx};", c_type_name(&list_ty));
    }
    // Per-rank exclusive output scratch slots (omitted when reaction has 0 outputs).
    for (rank, rx) in plan.reactions.iter().enumerate() {
        let rx_proc = proc_map[rx.proc_name.as_str()];
        match rx_proc.outputs.len() {
            0 => {}
            1 => {
                let _ = writeln!(
                    out,
                    "    {} rx_out_{rank};",
                    c_type_name(&rx_proc.outputs[0].ty)
                );
            }
            _ => {
                let _ = writeln!(out, "    {} rx_out_{rank};", proc_ret_type(&rx.proc_name));
            }
        }
    }
    out.push_str("} lam_tag_dispatch_t;\n\n");

    // Min-rank binary heap, stratified mask reset/mark_completed, quiescence check.
    out.push_str(
        r#"static inline void lam_heap_push(lam_tag_dispatch_t *disp, size_t rank) {
    size_t i = disp->ready_len++;
    disp->ready_heap[i] = rank;
    while (i > 0U) {
        size_t parent = (i - 1U) / 2U;
        if (disp->ready_heap[parent] <= disp->ready_heap[i]) {
            break;
        }
        size_t tmp = disp->ready_heap[parent];
        disp->ready_heap[parent] = disp->ready_heap[i];
        disp->ready_heap[i] = tmp;
        i = parent;
    }
}

static inline size_t lam_heap_pop(lam_tag_dispatch_t *disp) {
    size_t top = disp->ready_heap[0];
    disp->ready_len -= 1U;
    if (disp->ready_len > 0U) {
        disp->ready_heap[0] = disp->ready_heap[disp->ready_len];
        size_t i = 0U;
        for (;;) {
            size_t left = 2U * i + 1U;
            size_t right = left + 1U;
            size_t smallest = i;
            if (left < disp->ready_len && disp->ready_heap[left] < disp->ready_heap[smallest]) {
                smallest = left;
            }
            if (right < disp->ready_len && disp->ready_heap[right] < disp->ready_heap[smallest]) {
                smallest = right;
            }
            if (smallest == i) {
                break;
            }
            size_t tmp = disp->ready_heap[i];
            disp->ready_heap[i] = disp->ready_heap[smallest];
            disp->ready_heap[smallest] = tmp;
            i = smallest;
        }
    }
    return top;
}

static inline void lam_sched_reset_tag(lam_tag_dispatch_t *disp) {
    memset(disp->pending_counts, 0, sizeof(disp->pending_counts));
    memset(disp->level_masks, 0, sizeof(disp->level_masks));
    memset(disp->prefix_pending, 0, sizeof(disp->prefix_pending));
    disp->ready_len = 0U;
    disp->active_workers = 0U;
    disp->earliest_fault_rank = LAM_NUM_REACTIONS;
    for (size_t r = 0U; r < LAM_NUM_REACTIONS; r++) {
        size_t lvl = (size_t)lam_rx_meta[r].level;
        size_t b = (size_t)(lam_rx_meta[r].chain_id % 64U);
        disp->pending_counts[lvl][b] += 1U;
        disp->level_masks[lvl] |= (UINT64_C(1) << b);
        disp->status[r] = LAM_SLOT_PENDING;
    }
    disp->prefix_pending[0] = UINT64_C(0);
    for (size_t lvl = 1U; lvl < LAM_NUM_LEVELS; lvl++) {
        disp->prefix_pending[lvl] = disp->prefix_pending[lvl - 1U] | disp->level_masks[lvl - 1U];
    }
    for (size_t r = 0U; r < LAM_NUM_REACTIONS; r++) {
        size_t lvl = (size_t)lam_rx_meta[r].level;
        if ((disp->prefix_pending[lvl] & lam_rx_meta[r].anc_mask_strict) == UINT64_C(0)) {
            disp->status[r] = LAM_SLOT_QUEUED;
            lam_heap_push(disp, r);
        }
    }
}

static inline bool lam_sched_mark_completed(
    lam_tag_dispatch_t *disp,
    uint32_t level,
    uint32_t chain_id
) {
    size_t l = (size_t)level;
    size_t b = (size_t)(chain_id % 64U);
    if (disp->pending_counts[l][b] > 0U) {
        disp->pending_counts[l][b] -= 1U;
    }
    if (disp->pending_counts[l][b] != 0U) {
        return false;
    }
    disp->level_masks[l] &= ~(UINT64_C(1) << b);
    for (size_t lvl = l + 1U; lvl < LAM_NUM_LEVELS; lvl++) {
        disp->prefix_pending[lvl] = disp->prefix_pending[lvl - 1U] | disp->level_masks[lvl - 1U];
    }
    bool enqueued = false;
    for (size_t lvl = l + 1U; lvl < LAM_NUM_LEVELS; lvl++) {
        uint64_t prefix = disp->prefix_pending[lvl];
        size_t start = lam_level_offsets[lvl];
        size_t end = lam_level_offsets[lvl + 1U];
        for (size_t idx = start; idx < end; idx++) {
            size_t cand = lam_level_ranks[idx];
            if (disp->status[cand] == LAM_SLOT_PENDING &&
                cand < disp->earliest_fault_rank &&
                (prefix & lam_rx_meta[cand].anc_mask_strict) == UINT64_C(0)) {
                disp->status[cand] = LAM_SLOT_QUEUED;
                lam_heap_push(disp, cand);
                enqueued = true;
            }
        }
    }
    return enqueued;
}

static inline bool lam_sched_is_quiescent(const lam_tag_dispatch_t *disp) {
    if (disp->active_workers > 0U) {
        return false;
    }
    for (size_t i = 0U; i < disp->earliest_fault_rank; i++) {
        if (disp->status[i] == LAM_SLOT_PENDING || disp->status[i] == LAM_SLOT_QUEUED) {
            return false;
        }
    }
    return true;
}

"#,
    );

    // `lam_rx_all_absent`
    out.push_str("static bool lam_rx_all_absent(const lam_tag_dispatch_t *disp, size_t rank) {\n");
    out.push_str("    (void)disp;\n");
    out.push_str("    switch (rank) {\n");
    for (rank, rx) in plan.reactions.iter().enumerate() {
        let cond = build_all_absent_expr(rx, "disp->is_origin", "disp->lam_port_", "disp->lam_trig_")
            .unwrap_or_else(|| "false".to_string());
        let _ = writeln!(out, "        case (size_t){rank}U: return ({cond});");
    }
    out.push_str("        default: return true;\n");
    out.push_str("    }\n}\n\n");

    // `lam_rx_apply_all_absent`
    out.push_str("static void lam_rx_apply_all_absent(lam_tag_dispatch_t *disp, size_t rank) {\n");
    out.push_str("    (void)disp;\n");
    out.push_str("    switch (rank) {\n");
    for (rank, rx) in plan.reactions.iter().enumerate() {
        let mut any = false;
        for eff in &rx.effects {
            if !eff.is_multi_writer_shared {
                if !any {
                    let _ = writeln!(out, "        case (size_t){rank}U:");
                    any = true;
                }
                let sum_c = c_type_name(&PlainType::sum(
                    PlainType::unit(),
                    plan.ports[eff.port_slot].ty.clone(),
                ));
                let _ = writeln!(
                    out,
                    "            disp->lam_port_{} = ({sum_c}){{ .tag = INT64_C(0) }};",
                    eff.port_slot
                );
            }
        }
        if any {
            out.push_str("            break;\n");
        }
    }
    out.push_str("        default: break;\n");
    out.push_str("    }\n}\n\n");

    // `lam_dispatch_reaction_body` (lock-free body invocation writing solely to `disp->rx_out_<rank>`)
    let unit_sum_c = c_type_name(&PlainType::sum(PlainType::unit(), PlainType::unit()));
    out.push_str("static void lam_dispatch_reaction_body(lam_tag_dispatch_t *disp, size_t rank) {\n");
    out.push_str("    (void)disp;\n");
    out.push_str("    switch (rank) {\n");
    for (rank, rx) in plan.reactions.iter().enumerate() {
        let rx_proc = proc_map[rx.proc_name.as_str()];
        let _ = writeln!(out, "        case (size_t){rank}U: {{");
        let mut args = Vec::new();
        if let Some(s_slot) = rx.state_slot {
            args.push(format!("disp->lam_st_{s_slot}"));
        }
        if rx.triggers.len() == 1 {
            match &rx.triggers[0] {
                CParallelTriggerSource::Startup | CParallelTriggerSource::Shutdown => {}
                CParallelTriggerSource::Port {
                    port_slot,
                    is_unit_erased,
                    ..
                } => {
                    if !*is_unit_erased {
                        args.push(format!("disp->lam_port_{port_slot}.inr"));
                    }
                }
                CParallelTriggerSource::Action {
                    action_slot,
                    is_unit_erased,
                    ..
                } => {
                    if !*is_unit_erased {
                        args.push(format!("disp->lam_trig_{action_slot}.inr"));
                    }
                }
            }
        } else {
            for trig in &rx.triggers {
                match trig {
                    CParallelTriggerSource::Startup => {
                        args.push(format!(
                            "({unit_sum_c}){{ .tag = disp->is_origin ? INT64_C(1) : INT64_C(0) }}"
                        ));
                    }
                    CParallelTriggerSource::Shutdown => {
                        args.push(format!("({unit_sum_c}){{ .tag = INT64_C(0) }}"));
                    }
                    CParallelTriggerSource::Port { port_slot, .. } => {
                        args.push(format!("disp->lam_port_{port_slot}"));
                    }
                    CParallelTriggerSource::Action { action_slot, .. } => {
                        args.push(format!("disp->lam_trig_{action_slot}"));
                    }
                }
            }
        }
        for &src_port in &rx.sources {
            args.push(format!("disp->lam_port_{src_port}"));
        }
        for eff in &rx.effects {
            if eff.is_multi_writer_shared {
                args.push(format!("disp->lam_port_{}", eff.port_slot));
            }
        }
        for &a_slot in &rx.scheduled_action_slots {
            args.push(format!("disp->lam_actq_out_{a_slot}"));
        }
        let fn_name = proc_fn_name(&rx.proc_name);
        let call_expr = format!("{fn_name}({})", args.join(", "));
        if rx_proc.outputs.is_empty() {
            let _ = writeln!(out, "            {call_expr};");
        } else {
            let _ = writeln!(out, "            disp->rx_out_{rank} = {call_expr};");
        }
        out.push_str("            break;\n        }\n");
    }
    out.push_str("        default: break;\n");
    out.push_str("    }\n}\n\n");

    // `lam_commit_reaction_outputs` (called under `disp->mu` strictly on `ok == true`)
    out.push_str("static void lam_commit_reaction_outputs(lam_tag_dispatch_t *disp, size_t rank) {\n");
    out.push_str("    (void)disp;\n");
    out.push_str("    switch (rank) {\n");
    for (rank, rx) in plan.reactions.iter().enumerate() {
        let rx_proc = proc_map[rx.proc_name.as_str()];
        let n_out = rx_proc.outputs.len();
        let _ = writeln!(out, "        case (size_t){rank}U: {{");
        // Mark consumed linear triggers as Absent so they can never be double-dropped.
        for trig in &rx.triggers {
            match trig {
                CParallelTriggerSource::Port {
                    port_slot,
                    is_linear: true,
                    ..
                } => {
                    let _ = writeln!(out, "            disp->lam_port_{port_slot}.tag = INT64_C(0);");
                }
                CParallelTriggerSource::Action {
                    action_slot,
                    is_linear: true,
                    ..
                } => {
                    let _ = writeln!(out, "            disp->lam_trig_{action_slot}.tag = INT64_C(0);");
                }
                _ => {}
            }
        }
        let out_expr = |cursor: usize| -> String {
            if n_out == 1 {
                format!("disp->rx_out_{rank}")
            } else {
                format!("disp->rx_out_{rank}.out_{cursor}")
            }
        };
        let mut cursor = 0usize;
        if let Some(s_slot) = rx.state_slot {
            let _ = writeln!(out, "            disp->lam_st_{s_slot} = {};", out_expr(cursor));
            cursor += 1;
        }
        for eff in &rx.effects {
            let _ = writeln!(
                out,
                "            disp->lam_port_{} = {};",
                eff.port_slot,
                out_expr(cursor)
            );
            cursor += 1;
        }
        for &a_slot in &rx.scheduled_action_slots {
            let _ = writeln!(
                out,
                "            disp->lam_actq_out_{a_slot} = {};",
                out_expr(cursor)
            );
            cursor += 1;
        }
        out.push_str("            break;\n        }\n");
    }
    out.push_str("        default: break;\n");
    out.push_str("    }\n}\n\n");

    // Isolated `setjmp` worker frame (zero `-Wclobbered` UB, ISO C99 §7.13) & `lam_worker_main`.
    out.push_str(
        r#"static bool lam_exec_reaction_in_worker(
    lam_worker_ctx_t *ctx,
    lam_tag_dispatch_t *disp,
    size_t rank
) {
    ctx->trapped = false;
    ctx->trap_msg[0] = '\0';
    ctx->lane_rid = lam_rx_meta[rank].reaction_id;
    ctx->lane_seq = 1U;
    ctx->minted_ids = NULL;
    ctx->minted_len = 0U;
    ctx->minted_cap = 0U;
    ctx->frozen_head = NULL;
    ctx->frozen_tail = NULL;
    ctx->frozen_count = 0U;
    ctx->frozen_words = 0U;
    ctx->frozen_bytes = 0U;
    ctx->frozen_bufs_delta = 0U;
    ctx->live_bufs_delta = 0;
    ctx->freed_bufs_delta = 0U;
    ctx->live_handles_delta = 0;
    ctx->closed_handles_delta = 0U;
    ctx->active = true;
    if (setjmp(ctx->trap_jmp) == 0) {
        lam_dispatch_reaction_body(disp, rank);
    }
    ctx->active = false;
    return !ctx->trapped;
}

typedef struct {
    lam_tag_dispatch_t *disp;
    lam_worker_ctx_t *ctx;
} lam_worker_arg_t;

static void *lam_worker_main(void *raw_arg) {
    lam_worker_arg_t *warg = (lam_worker_arg_t *)raw_arg;
    lam_tag_dispatch_t *disp = warg->disp;
    lam_worker_ctx_t *ctx = warg->ctx;
    (void)pthread_setspecific(lam_rt_tls_key, ctx);

    for (;;) {
        size_t rank = LAM_NUM_REACTIONS;
        pthread_mutex_lock(&disp->mu);
        for (;;) {
            if (disp->shutdown) {
                pthread_mutex_unlock(&disp->mu);
                return NULL;
            }
            if (!disp->tag_active) {
                pthread_cond_wait(&disp->cv_workers, &disp->mu);
                continue;
            }
            if (disp->ready_len > 0U) {
                size_t cand = lam_heap_pop(disp);
                if (cand >= disp->earliest_fault_rank) {
                    disp->status[cand] = LAM_SLOT_SKIPPED;
                    if (lam_sched_is_quiescent(disp)) {
                        disp->tag_active = false;
                        pthread_cond_broadcast(&disp->cv_workers);
                        pthread_cond_signal(&disp->cv_done);
                    }
                    continue;
                }
                if (lam_rx_all_absent(disp, cand)) {
                    lam_rx_apply_all_absent(disp, cand);
                    disp->status[cand] = LAM_SLOT_COMPLETED;
                    bool woke = lam_sched_mark_completed(
                        disp,
                        lam_rx_meta[cand].level,
                        lam_rx_meta[cand].chain_id
                    );
                    if (lam_sched_is_quiescent(disp)) {
                        disp->tag_active = false;
                        pthread_cond_broadcast(&disp->cv_workers);
                        pthread_cond_signal(&disp->cv_done);
                    } else if (woke) {
                        pthread_cond_broadcast(&disp->cv_workers);
                    }
                    continue;
                }
                disp->status[cand] = LAM_SLOT_DISPATCHED;
                disp->active_workers += 1U;
                rank = cand;
                break;
            }
            if (lam_sched_is_quiescent(disp)) {
                disp->tag_active = false;
                pthread_cond_broadcast(&disp->cv_workers);
                pthread_cond_signal(&disp->cv_done);
                continue;
            }
            pthread_cond_wait(&disp->cv_workers, &disp->mu);
        }
        pthread_mutex_unlock(&disp->mu);

        bool ok = lam_exec_reaction_in_worker(ctx, disp, rank);

        pthread_mutex_lock(&disp->mu);
        disp->active_workers -= 1U;
        lam_rx_outcome_t *out = &disp->outcomes[rank];
        out->frozen_head = ctx->frozen_head;
        out->frozen_tail = ctx->frozen_tail;
        out->frozen_count = ctx->frozen_count;
        out->frozen_words = ctx->frozen_words;
        out->frozen_bytes = ctx->frozen_bytes;
        out->frozen_bufs_delta = ctx->frozen_bufs_delta;
        out->live_bufs_delta = ctx->live_bufs_delta;
        out->freed_bufs_delta = ctx->freed_bufs_delta;
        out->live_handles_delta = ctx->live_handles_delta;
        out->closed_handles_delta = ctx->closed_handles_delta;
        out->minted_ids = ctx->minted_ids;
        out->minted_len = ctx->minted_len;
        out->minted_cap = ctx->minted_cap;
        ctx->frozen_head = NULL;
        ctx->frozen_tail = NULL;
        ctx->minted_ids = NULL;
        ctx->minted_len = 0U;
        ctx->minted_cap = 0U;

        if (ok) {
            lam_commit_reaction_outputs(disp, rank);
            disp->status[rank] = LAM_SLOT_COMPLETED;
        } else {
            memcpy(out->trap_msg, ctx->trap_msg, sizeof(out->trap_msg));
            out->faulted = true;
            disp->status[rank] = LAM_SLOT_FAULTED;
            if (rank < disp->earliest_fault_rank) {
                disp->earliest_fault_rank = rank;
            }
        }

        bool woke = lam_sched_mark_completed(
            disp,
            lam_rx_meta[rank].level,
            lam_rx_meta[rank].chain_id
        );
        if (lam_sched_is_quiescent(disp)) {
            disp->tag_active = false;
            pthread_cond_broadcast(&disp->cv_workers);
            pthread_cond_signal(&disp->cv_done);
        } else if (woke || disp->ready_len > 0U) {
            pthread_cond_broadcast(&disp->cv_workers);
        }
        pthread_mutex_unlock(&disp->mu);
    }
}

"#,
    );
}

fn build_all_absent_expr(
    rx: &CParallelReactionSpec,
    origin_expr: &str,
    port_prefix: &str,
    trig_prefix: &str,
) -> Option<String> {
    if rx.triggers.is_empty() {
        return None;
    }
    let parts: Vec<String> = rx
        .triggers
        .iter()
        .map(|t| match t {
            CParallelTriggerSource::Startup => format!("(!{origin_expr})"),
            CParallelTriggerSource::Shutdown => "true".to_string(),
            CParallelTriggerSource::Port { port_slot, .. } => {
                format!("({port_prefix}{port_slot}.tag == INT64_C(0))")
            }
            CParallelTriggerSource::Action { action_slot, .. } => {
                format!("({trig_prefix}{action_slot}.tag == INT64_C(0))")
            }
        })
        .collect();
    Some(parts.join(" && "))
}

fn emit_main_state_and_queue_decls(
    harness: &ReactorHarnessSpec,
    bytes_pool: &BytesLiteralPool,
    tmp_counter: &mut usize,
    out: &mut String,
) {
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
            emit_c_init_val(&init_val, &slot.ty, &var, bytes_pool, tmp_counter, "    ", out);
            let _ = writeln!(out, "    bool lam_st_init_{idx} = true;");
        }
    }
    for idx in 0..harness.scheduled_actions.len() {
        let _ = writeln!(
            out,
            "    lam_actq_{idx}_t lam_actq_{idx} = {{ NULL, false, {{ 0, 0 }} }};"
        );
    }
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
}

fn emit_tag_advance_and_startups(
    module: &LpvmModule,
    harness: &ReactorHarnessSpec,
    out: &mut String,
) {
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
}

fn emit_pop_triggered_actions(harness: &ReactorHarnessSpec, out: &mut String) {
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
}

fn emit_post_tag_commit_and_epoch(
    harness: &ReactorHarnessSpec,
    n_sched: usize,
    n_out: usize,
    out: &mut String,
) {
    for j in 0..n_out {
        let sum_ty = PlainType::sum(PlainType::unit(), harness.root_outputs[j].ty.clone());
        let _ = writeln!(out, "        if (lam_has_startup_ov_{j}) {{");
        let _ = writeln!(
            out,
            "            if (lam_step_out_root_{j}.tag == INT64_C(0)) {{"
        );
        let _ = writeln!(
            out,
            "                lam_step_out_root_{j} = lam_startup_ov_{j};"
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
            "        if (lam_st_init_{idx}) {{ lam_live_bufs_last += {}(lam_st_{idx}); }}",
            count_bufs_fn_name(&slot.ty)
        );
    }
    for (idx, act) in harness.scheduled_actions.iter().enumerate() {
        let list_ty = list_type_of(&act_queue_elem_type(&act.payload_ty));
        let _ = writeln!(
            out,
            "        lam_live_bufs_last += {}(lam_actq_out_{idx});",
            count_bufs_fn_name(&list_ty)
        );
    }
    for (j, port) in harness.root_outputs.iter().enumerate() {
        let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
        let _ = writeln!(
            out,
            "        lam_live_bufs_last += {}(lam_step_out_root_{j});",
            count_bufs_fn_name(&sum_ty)
        );
    }

    for (j, port) in harness.root_outputs.iter().enumerate() {
        let sum_ty = PlainType::sum(PlainType::unit(), port.ty.clone());
        out.push_str("        if (lam_steps_done > 0) {\n");
        let _ = writeln!(
            out,
            "            {}(lam_last_out_{j});",
            drop_fn_name(&sum_ty)
        );
        out.push_str("        }\n");
        let _ = writeln!(out, "        lam_last_out_{j} = lam_step_out_root_{j};");
    }

    for idx in 0..n_sched {
        let _ = writeln!(
            out,
            "        lam_actq_enqueue_list_{idx}(&lam_actq_{idx}, lam_cur_tag, lam_actq_out_{idx});"
        );
    }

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
}

fn emit_main_summary_and_teardown(
    reactor: &str,
    harness: &ReactorHarnessSpec,
    slab_pool: bool,
    out: &mut String,
) {
    emit_main_summary_and_teardown_with_worker_cleanup(reactor, harness, slab_pool, false, out);
}

fn emit_main_summary_and_teardown_with_worker_cleanup(
    reactor: &str,
    harness: &ReactorHarnessSpec,
    slab_pool: bool,
    cleanup_pthread_tls: bool,
    out: &mut String,
) {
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
    if cleanup_pthread_tls {
        out.push_str("    lam_rt_workers = NULL;\n");
        out.push_str("    lam_rt_num_workers = 0U;\n");
        out.push_str("    lam_rt_tls_ready = false;\n");
        out.push_str("    (void)pthread_key_delete(lam_rt_tls_key);\n");
    }
}
