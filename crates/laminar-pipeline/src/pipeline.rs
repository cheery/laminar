//! Unified 6-stage compilation, relational Horn verification (`Oct_≠`),
//! neededness optimization, and translation-validation pipeline.

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{
    lower_proc_signature, Diagnostic, LpvmModule, PlainType, ProcContracts, RetType, Span,
};
use laminar_flow::{ExternProcDecl, FlowModule, FlowProcDecl};
use laminar_lpvm::{
    is_builtin_prim, ContractCheckMode, ExternSig, HostPurity, HostRegistry, ParallelHostView,
    E_FFI_NOT_THREAD_SAFE, E_LPVM_REDEF,
};
use laminar_reactor::{ReactorModule, VerifiedReactorModule};
use laminar_verify::{GoalCoord, OverflowPolicy, OverflowSafeSet, VerifyConfig};

use crate::bridge::{
    build_parallel_tag_plan, build_pipeline_prim_registry_with_purities, canonicalize_flow_lpvm,
    canonicalize_scalar_binops_and_moves, erase_assert_cmp_in_module, is_intrinsic_flow_extern,
    prepare_verified_reactor_lpvm_with_parallel_snapshot, resolve_contracts_for_extern,
    resolve_contracts_for_proc, synthesize_zeno_step_procs, validate_canonical_extern_contract,
    ParallelTagPlan,
};

/// Diagnostic code emitted when `ProgramUnit::proc_contracts` names an
/// undeclared procedure.
pub const E_PIPELINE_UNKNOWN_CONTRACT_TARGET: &str = "E-PIPELINE-UNKNOWN-CONTRACT-TARGET";

/// Diagnostic code emitted when an external declaration uses a returned lens
/// signature (`RetType::Flow`) without a concrete `FlowProcDecl` body.
pub const E_PIPELINE_LENS_EXTERN_UNSUPPORTED: &str = "E-PIPELINE-LENS-EXTERN-UNSUPPORTED";

/// Diagnostic code emitted when an `extern proc` relational contract references
/// an undeclared register, post-state output inside `requires`, or invalid measure
/// (`specs/008-host-contract-monitors.md` §2.3).
pub const E_PIPELINE_INVALID_CONTRACT: &str = "E-PIPELINE-INVALID-CONTRACT";

/// Diagnostic code emitted when two causally incomparable regular reactions both reach
/// a `HostPurity::EffectRoot` non-builtin `extern proc` under `threads >= 2`
/// (`specs/013-parallel-reactor-scheduler.md` §3.2).
pub const E_FFI_PARALLEL_EFFECT_RACE: &str = "E-FFI-PARALLEL-EFFECT-RACE";

/// Diagnostic code emitted when a caller requests an invalid parallel worker count
/// outside `1..=256` (`specs/013-parallel-reactor-scheduler.md` §5.1).
pub const E_SCHED_INVALID_THREADS: &str = "E-SCHED-INVALID-THREADS";

/// Unified compilation unit combining `λ_F⁰` Flow procedures, optional
/// declarative relational contracts (`Oct_≠`), optional static-topology
/// `Reactor⁰` graphs, and exported root entry points.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProgramUnit {
    /// First-order `λ_F⁰` procedures and external host declarations.
    pub flow: FlowModule,
    /// Optional relational contracts (`requires`, `ensures`, `decreases`) keyed
    /// by procedure name (e.g. `"write_head_checked"`, `"nth_buf"`, or
    /// `"step_tag_Conservation"`).
    pub proc_contracts: BTreeMap<String, ProcContracts>,
    /// Optional `Reactor⁰` topology whose reactions may invoke Flow/LPVM procedures.
    pub reactors: Option<ReactorModule>,
    /// Exported procedure names (and/or `step_tag_<root>`) whose external
    /// signatures must be preserved by interprocedural neededness DCE.
    pub public_roots: Vec<String>,
}

impl ProgramUnit {
    /// Creates a Flow-only compilation unit with empty contracts and default roots.
    pub fn from_flow(flow: FlowModule) -> Self {
        Self {
            flow,
            proc_contracts: BTreeMap::new(),
            reactors: None,
            public_roots: Vec::new(),
        }
    }

    /// Creates a Reactor-centric compilation unit with empty Flow procedures.
    pub fn from_reactors(reactors: ReactorModule) -> Self {
        Self {
            flow: FlowModule::default(),
            proc_contracts: BTreeMap::new(),
            reactors: Some(reactors),
            public_roots: Vec::new(),
        }
    }

    /// Attaches a [`ProcContracts`] specification to `proc_name`.
    pub fn with_contract(
        mut self,
        proc_name: impl Into<String>,
        contracts: ProcContracts,
    ) -> Self {
        self.proc_contracts.insert(proc_name.into(), contracts);
        self
    }

    /// Attaches a [`ReactorModule`] to this compilation unit.
    pub fn with_reactors(mut self, reactors: ReactorModule) -> Self {
        self.reactors = Some(reactors);
        self
    }

    /// Sets the exported `public_roots` retained during interprocedural DCE.
    pub fn with_public_roots<I, S>(mut self, roots: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.public_roots = roots.into_iter().map(Into::into).collect();
        self
    }
}

/// Configuration flags controlling [`compile_and_verify`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompileOptions {
    /// Enables Stage 5 (`Oct_≠` relational safety & termination verification,
    /// verified `assert_cmp` erasure, and 2-phase neededness DCE). Defaults to `true`.
    pub verify_horn: bool,
    /// Policy governing Stage-4/5 fixed-width 64-bit signed integer overflow
    /// verification (`specs/011-fixed-width-overflow.md` §1.2). Defaults to
    /// [`OverflowPolicy::AllowMathematical`].
    pub overflow_policy: OverflowPolicy,
    /// Explicit opt-in Stage-4 DCE purity overrides for non-builtin `extern proc`
    /// declarations (`specs/007-host-ffi.md` §1.2 `Extern-Effect-Default`).
    /// Every non-builtin `extern proc` omitted here defaults to [`HostPurity::EffectRoot`].
    pub host_purities: BTreeMap<String, HostPurity>,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self::new()
    }
}

impl CompileOptions {
    /// Default options with full Horn safety verification and DCE enabled under
    /// [`OverflowPolicy::AllowMathematical`].
    pub const fn new() -> Self {
        Self {
            verify_horn: true,
            overflow_policy: OverflowPolicy::AllowMathematical,
            host_purities: BTreeMap::new(),
        }
    }

    /// Disables Stage 5 (`Oct_≠` + DCE), running Flow/Reactor elaboration and
    /// `laminar-lpvm` linear single-consumer verification only.
    pub const fn without_horn_verify() -> Self {
        Self {
            verify_horn: false,
            overflow_policy: OverflowPolicy::AllowMathematical,
            host_purities: BTreeMap::new(),
        }
    }

    /// Enables Stage-5 `Oct_≠` verification and DCE under strict 64-bit signed
    /// fixed-width integer totality (`OverflowPolicy::StrictI64`, `E-VERIFY-INT-OVERFLOW`).
    pub const fn with_strict_i64() -> Self {
        Self {
            verify_horn: true,
            overflow_policy: OverflowPolicy::StrictI64,
            host_purities: BTreeMap::new(),
        }
    }

    /// Builder setter overriding [`CompileOptions::overflow_policy`].
    pub const fn with_overflow_policy(mut self, policy: OverflowPolicy) -> Self {
        self.overflow_policy = policy;
        self
    }

    /// Declares an explicit Stage-4 DCE [`HostPurity`] override for custom `extern proc` `name`.
    pub fn with_host_purity(mut self, name: impl Into<String>, purity: HostPurity) -> Self {
        self.host_purities.insert(name.into(), purity);
        self
    }

    /// Imports all declared [`HostPurity`] classifications registered in `host`.
    pub fn with_host_registry_purities(mut self, host: &HostRegistry) -> Self {
        for (name, _sig, purity) in host.iter_specs() {
            self.host_purities.insert(name.to_string(), purity);
        }
        self
    }
}

/// Verified, translation-validated compilation output ready for deterministic
/// execution via [`crate::run_proc`], [`crate::run_proc_with_host`], or [`crate::ReactorSim`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledArtifact {
    /// Final verified (and DCE-optimized when `verify_horn` is enabled) `LPVM_L` module.
    pub lpvm: LpvmModule,
    /// Pre-optimization merged `LPVM_L` module validated in Stage 4.
    pub pre_opt_lpvm: LpvmModule,
    /// Erased plain-type external procedure signatures linked against `lpvm`.
    pub extern_sigs: Vec<ExternSig>,
    /// Source declaration spans for external procedures (used by [`validate_host_bindings`]).
    pub extern_spans: BTreeMap<String, Span>,
    /// Verified static reactor hierarchy, ownership summary, and `γ_N` causality
    /// schedule when `ProgramUnit::reactors` is `Some`.
    pub verified_reactors: Option<VerifiedReactorModule>,
    /// Canonical whole-tag entry procedure `step_tag_<root>` when `reactors` is `Some`.
    pub step_proc_name: Option<String>,
    /// Canonical `in_i` / `out_j` relational contracts for non-builtin `extern proc`s
    /// (`specs/008-host-contract-monitors.md` §2.3).
    pub extern_contracts: BTreeMap<String, ProcContracts>,
    /// Whether Stage 5 `Oct_≠` verification was enabled when compiling this artifact.
    pub verify_horn: bool,
    /// Active fixed-width overflow policy used during compilation.
    pub overflow_policy: OverflowPolicy,
    /// Post-DCE goal coordinates `(proc_name, switch_branch_path, goal_index)` in `self.lpvm`
    /// statically proven free of 64-bit signed overflow (`empty` when `verify_horn == false`).
    pub overflow_safe: BTreeSet<GoalCoord>,
    /// Stage-6 translation-validated per-reaction dispatch plan for multi-worker
    /// `std::thread::scope` reactor execution (`Some` iff `verified_reactors` is `Some`;
    /// `specs/013-parallel-reactor-scheduler.md` §1.1–§1.2).
    pub parallel_plan: Option<ParallelTagPlan>,
}

impl CompiledArtifact {
    /// Default Layer-3 [`ContractCheckMode`] for this artifact:
    /// [`ContractCheckMode::EnsuresOnly`] when `self.verify_horn` is `true`, otherwise
    /// [`ContractCheckMode::RequiresAndEnsures`] (`specs/008-host-contract-monitors.md` §1.1).
    pub const fn default_contract_mode(&self) -> ContractCheckMode {
        if self.verify_horn {
            ContractCheckMode::EnsuresOnly
        } else {
            ContractCheckMode::RequiresAndEnsures
        }
    }
}

/// Stage 5.5 pre-execution host link verifier (`specs/007-host-ffi.md` §1.2 & §2.1).
///
/// Verifies that every non-builtin `extern proc` in `artifact.extern_sigs` has a
/// bound callback in `host` (`E-FFI-UNBOUND-EXTERN`) with an identical unit-erased
/// `(inputs ; outputs)` signature (`E-FFI-SIG-MISMATCH`).
pub fn validate_host_bindings(
    artifact: &CompiledArtifact,
    host: &HostRegistry,
) -> Result<(), Vec<Diagnostic>> {
    host.validate_externs(&artifact.extern_sigs, |name| {
        artifact
            .extern_spans
            .get(name)
            .cloned()
            .unwrap_or_else(|| Span::synthetic(name.to_string()))
    })
}

/// Stage 5.5 pre-execution parallel host safety & effect-race verifier for `threads >= 2`
/// (`specs/013-parallel-reactor-scheduler.md` §3.2):
///
/// 1. Ensures every non-builtin `extern proc` in `E_reg` (reachable from any regular
///    reaction) is bound in `host` with a matching erased signature and a thread-safe
///    `Send + Sync` handler (`E-FFI-NOT-THREAD-SAFE`).
/// 2. Enforces `Parallel-Effect-Serial`: all regular reactions reaching any
///    `HostPurity::EffectRoot` extern must lie along a single strict causal chain in `γ_N`
///    (`E-FFI-PARALLEL-EFFECT-RACE`).
/// 3. Projects `host` into an immutable, `Send + Sync` [`ParallelHostView`].
pub fn validate_parallel_host_bindings(
    artifact: &CompiledArtifact,
    host: &HostRegistry,
) -> Result<ParallelHostView, Vec<Diagnostic>> {
    let Some(plan) = &artifact.parallel_plan else {
        return Ok(ParallelHostView::empty());
    };

    let span_of = |name: &str| -> Span {
        artifact
            .extern_spans
            .get(name)
            .cloned()
            .unwrap_or_else(|| Span::synthetic(name.to_string()))
    };

    // Collect `E_reg` (non-builtin externs reachable from regular reactions) along with
    // the first reaching regular reaction in canonical `regular_order`.
    let mut e_reg_first_rx: BTreeMap<String, String> = BTreeMap::new();
    for r in &plan.reactions {
        for ext in &r.reachable_externs {
            if !is_builtin_prim(ext) {
                e_reg_first_rx
                    .entry(ext.clone())
                    .or_insert_with(|| r.qualified_name.clone());
            }
        }
    }

    let sig_by_name: BTreeMap<&str, &ExternSig> = artifact
        .extern_sigs
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();

    let mut diags = Vec::new();

    // Check presence, erased signature agreement, and `Send + Sync` (`Parallel-Host-Sync`).
    for (ext, rx_name) in &e_reg_first_rx {
        if let Some(&expected_sig) = sig_by_name.get(ext.as_str()) {
            if let Err(mut bind_diags) =
                host.validate_externs(std::slice::from_ref(expected_sig), span_of)
            {
                diags.append(&mut bind_diags);
                continue;
            }
        } else if !host.contains(ext) {
            if let Err(mut view_diags) =
                host.build_parallel_view(&BTreeSet::from([ext.clone()]), span_of)
            {
                diags.append(&mut view_diags);
            }
            continue;
        }

        if !host.is_sync(ext) {
            diags.push(
                Diagnostic::new(
                    E_FFI_NOT_THREAD_SAFE,
                    span_of(ext),
                    format!(
                        "External procedure `{ext}` reachable from regular reaction `{rx_name}` is registered with a single-threaded (`!Sync` `FnMut`) handler in `HostRegistry`, which cannot be shared safely across parallel worker threads under `#![forbid(unsafe_code)]`."
                    ),
                )
                .with_repairs([
                    format!(
                        "Register `{ext}` with a `Send + Sync` `Fn` handler via `HostRegistry::register_sync_*` (or `register_sync_raw`)"
                    ),
                    "run the reactor single-threaded with `--threads 1` (`ReactorSim::with_threads(1)`)".to_string(),
                ])
                .with_blind_spot(
                    "Enforces Rust `Send + Sync` handler safety before step `0`; does not inspect whether a `Send + Sync` closure internally uses non-deterministic OS entropy or wall-clock time.",
                ),
            );
        }
    }

    // Rule `Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`):
    // All regular reactions reaching any `HostPurity::EffectRoot` extern must be pairwise
    // causally ordered in `γ_N`.
    let eff_exts: Vec<Vec<&str>> = plan
        .reactions
        .iter()
        .map(|r| {
            r.reachable_externs
                .iter()
                .filter(|ext| host.purity(ext) == Some(HostPurity::EffectRoot))
                .map(String::as_str)
                .collect()
        })
        .collect();

    let root_name = artifact
        .verified_reactors
        .as_ref()
        .map_or("root", |v| v.hierarchy.root_decl_name.as_str());

    for i in 0..plan.reactions.len() {
        if eff_exts[i].is_empty() {
            continue;
        }
        for j in (i + 1)..plan.reactions.len() {
            if eff_exts[j].is_empty() {
                continue;
            }
            if !plan.transitive_ancestors[j].contains(&i) {
                let r1 = &plan.reactions[i];
                let r2 = &plan.reactions[j];
                let ext1 = eff_exts[i][0];
                let ext2 = eff_exts[j][0];
                diags.push(
                    Diagnostic::new(
                        E_FFI_PARALLEL_EFFECT_RACE,
                        span_of(ext1),
                        format!(
                            "Causally incomparable regular reactions `{}` (calling `EffectRoot` extern `{ext1}`) and `{}` (calling `EffectRoot` extern `{ext2}`) can execute concurrently under multi-worker scheduling, risking nondeterministic host-effect ordering and `1`-vs-`N` trace divergence.",
                            r1.qualified_name, r2.qualified_name
                        ),
                    )
                    .with_repairs([
                        format!(
                            "If `{ext1}` is deterministic and side-effect-free, register it explicitly with `HostPurity::Pure` or `HostPurity::PureObserver`"
                        ),
                        format!(
                            "introduce a causal port or intra-reactor priority dependency ordering `{}` and `{}` in `γ_N({root_name})`",
                            r1.qualified_name, r2.qualified_name
                        ),
                        "execute sequentially with `--threads 1` (`ReactorSim::with_threads(1)`)".to_string(),
                    ])
                    .with_blind_spot(
                        "Prevents concurrent races among `HostPurity::EffectRoot` externs statically; relies on embedder honesty when opting a callback into `HostPurity::Pure` or `HostPurity::PureObserver`.",
                    ),
                );
            }
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let required: BTreeSet<String> = e_reg_first_rx.into_keys().collect();
    host.build_parallel_view(&required, span_of)
}

/// Output format for [`render_diagnostics`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DiagnosticFormat {
    /// Multi-line human/LLM repair blocks (`FAIL [code] file:line:col ...`).
    #[default]
    Text,
    /// Deterministic RFC 8259 JSON-Lines (`1` JSON object per line, `OQ-000-1`).
    JsonLines,
}

/// Renders a slice of structured [`Diagnostic`]s in either [`DiagnosticFormat::Text`]
/// or [`DiagnosticFormat::JsonLines`] layout.
pub fn render_diagnostics(diags: &[Diagnostic], fmt: DiagnosticFormat) -> String {
    match fmt {
        DiagnosticFormat::Text => diags
            .iter()
            .map(Diagnostic::format_block)
            .collect::<Vec<_>>()
            .join("\n\n"),
        DiagnosticFormat::JsonLines => diags
            .iter()
            .map(Diagnostic::to_json_line)
            .collect::<Vec<_>>()
            .join("\n"),
    }
}

/// Compiles, verifies, optimizes, and translation-validates a [`ProgramUnit`]
/// across all five Laminar compiler crates:
///
/// 1. **Stage 1 — Flow Elaboration & Lowering**: Typechecks `unit.flow` under
///    stateful bidirectional `λ_F⁰` rules (`laminar_flow::compile_module`) and
///    canonicalizes intrinsic assertions and defunctionalized lens zippers.
/// 2. **Stage 2 — Reactor Ownership, Causality & `step_tag` Lowering**:
///    Flattens `unit.reactors`, proves 1-to-1 linear port ownership and acyclic
///    `γ_N` causality (`laminar_reactor::compile_module`), and specializes
///    whole-tag reaction stages.
/// 3. **Stage 3 — Unified `LPVM_L` Assembly & Contract Attachment**: Merges
///    Flow and Reactor procedures (rejecting collisions via `E-LPVM-REDEF`) and
///    binds `unit.proc_contracts` onto lowered `LpvmProc`s (mapping lens-returning
///    `<name>` contracts onto `<name>_get`).
/// 4. **Stage 4 — Pre-Optimization Translation Validation**: Runs the small
///    `laminar_lpvm::verify_module` kernel to verify single-assignment, unit
///    erasure, type soundness, and exact linear single-consumption on the
///    freshly lowered `LPVM_L` module.
/// 5. **Stage 5 — Horn Safety Verification (`Oct_≠`), Assertion Erasure &
///    2-Phase Neededness DCE** (when `opts.verify_horn` is `true`): Proves
///    divisor non-zero, array/list bounds, `requires`/`ensures` contracts, and
///    recursive `decreases` variants via `laminar_verify`, erases proven
///    `assert_cmp` goals, and eliminates dead pure observers (`len_buf`,
///    `inspect_tag`) and unused parameters.
/// 6. **Stage 6 — Post-Optimization Translation Validation (Trusted Small Kernel)**:
///    Re-runs `laminar_lpvm::verify_module` on the DCE-optimized `LpvmModule`.
///    Following translation validation (Pnueli, Siegel & Singerman, *TACAS* 1998;
///    Necula, *PLDI* 2000), keeping `laminar-verify`'s interprocedural fixpoints,
///    `DCE-PureObserver` carrier coalescing, and `DCE-CarrierId` parameter
///    stripping **outside** the trusted computing base guarantees that an
///    optimizer bug can never silently introduce a linear resource leak
///    (`E-LPVM-LINEAR-DROP`), linear double-use (`E-LPVM-LINEAR-DOUBLE-USE`),
///    dangling register read, or type mismatch in executable code.
pub fn compile_and_verify(
    unit: &ProgramUnit,
    opts: &CompileOptions,
) -> Result<CompiledArtifact, Vec<Diagnostic>> {
    // Stages 1 & 2: Run Flow and Reactor frontends, collecting all frontend
    // diagnostics deterministically if either rejects the input.
    let flow_res = laminar_flow::compile_module(&unit.flow);
    let reactor_res = unit
        .reactors
        .as_ref()
        .map(laminar_reactor::compile_module);

    let mut frontend_diags = Vec::new();
    if let Err(diags) = &flow_res {
        frontend_diags.extend(diags.iter().cloned());
    }
    if let Some(Err(diags)) = &reactor_res {
        frontend_diags.extend(diags.iter().cloned());
    }
    if !frontend_diags.is_empty() {
        return Err(frontend_diags);
    }

    let mut flow_lpvm = flow_res.expect("checked Ok");
    canonicalize_flow_lpvm(&unit.flow, &mut flow_lpvm);
    let parallel_flow_procs = if reactor_res.is_some() {
        Some(flow_lpvm.procs.clone())
    } else {
        None
    };

    // Build lowered external signatures (`ExternSig`) and spans from `unit.flow.externs`.
    let (extern_sigs, extern_spans, raw_extern_tuples) = lower_flow_externs(&unit.flow.externs)?;

    // Preserve any explicitly contracted or rooted `react_*` / `join_*` procedures.
    let mut preserved_reactor_procs: BTreeSet<String> =
        unit.public_roots.iter().cloned().collect();
    preserved_reactor_procs.extend(unit.proc_contracts.keys().cloned());

    let (verified_reactors, step_proc_name, reactor_procs, parallel_reactor_procs) =
        match reactor_res {
            Some(Ok((verified, mut r_lpvm))) => {
                let step_name = r_lpvm
                    .procs
                    .iter()
                    .find(|p| p.name.starts_with("step_tag_"))
                    .map(|p| p.name.clone())
                    .unwrap_or_else(|| format!("step_tag_{}", verified.hierarchy.root_decl_name));
                let parallel_snap = prepare_verified_reactor_lpvm_with_parallel_snapshot(
                    &verified,
                    &mut r_lpvm,
                    &preserved_reactor_procs,
                );
                (Some(verified), Some(step_name), r_lpvm.procs, Some(parallel_snap))
            }
            Some(Err(_)) => unreachable!("checked above"),
            None => (None, None, Vec::new(), None),
        };

    // Stage 3: Unified `LPVM_L` Module Assembly & Contract Attachment.
    let mut merged = merge_lpvm_procs(flow_lpvm.procs, reactor_procs)?;
    attach_proc_contracts(
        &mut merged,
        &unit.flow.procs,
        &unit.flow.externs,
        &unit.proc_contracts,
    )?;
    let extern_contracts = resolve_and_validate_extern_contracts(
        &unit.flow.externs,
        &raw_extern_tuples,
        &unit.proc_contracts,
    )?;

    // Build and Stage-4 validate the un-inlined parallel `react_*` module alongside `merged`.
    let mut parallel_lpvm = match (parallel_flow_procs, parallel_reactor_procs) {
        (Some(f_procs), Some(r_procs)) => {
            let mut p_mod = merge_lpvm_procs(f_procs, r_procs)?;
            canonicalize_scalar_binops_and_moves(&mut p_mod);
            laminar_lpvm::verify_module(&p_mod, &extern_sigs)?;
            Some(p_mod)
        }
        _ => None,
    };

    // Stage 4: Pre-Optimization Translation Validation via `laminar-lpvm`.
    laminar_lpvm::verify_module(&merged, &extern_sigs)?;
    let pre_opt_lpvm = merged.clone();

    // Stage 5: Horn Safety Verification (`Oct_≠`), Zeno Microstep Verification,
    // Assertion Erasure & 2-Phase DCE.
    let (final_lpvm, overflow_safe) = if opts.verify_horn {
        let prim_registry = build_pipeline_prim_registry_with_purities(
            &raw_extern_tuples,
            &unit.flow.externs,
            &unit.proc_contracts,
            &opts.host_purities,
        );
        let effective_roots = compute_effective_roots(unit, step_proc_name.as_deref(), &merged);
        let root_refs: Vec<&str> = effective_roots.iter().map(String::as_str).collect();
        let verify_cfg = VerifyConfig::new().with_overflow_policy(opts.overflow_policy);
        let (optimized, verify_report) = laminar_verify::verify_and_optimize_with_config(
            &merged,
            &root_refs,
            &prim_registry,
            &verify_cfg,
        )?;

        if let Some(verified) = &verified_reactors {
            let (zeno_procs, zeno_specs) = synthesize_zeno_step_procs(verified, &merged)?;
            if !zeno_procs.is_empty() {
                let mut zeno_mod = merged.clone();
                zeno_mod.procs.extend(zeno_procs);
                canonicalize_scalar_binops_and_moves(&mut zeno_mod);
                laminar_lpvm::verify_module(&zeno_mod, &extern_sigs)?;
                laminar_verify::verify_zeno_specs(&zeno_mod, &zeno_specs, &prim_registry)?;
            }
        }

        // Stage 6: Post-Optimization Translation Validation (Trusted Small Kernel!).
        laminar_lpvm::verify_module(&optimized, &extern_sigs)?;

        // Erase proven `AssertCmp` in `parallel_lpvm` and re-run Stage 6 kernel check.
        if let Some(ref mut p_mod) = parallel_lpvm {
            erase_assert_cmp_in_module(p_mod);
            laminar_lpvm::verify_module(p_mod, &extern_sigs)?;
        }

        (optimized, verify_report.overflow_safe)
    } else {
        (merged, OverflowSafeSet::new())
    };

    let parallel_plan = match (&verified_reactors, parallel_lpvm) {
        (Some(verified), Some(p_mod)) => Some(build_parallel_tag_plan(verified, p_mod)),
        _ => None,
    };

    Ok(CompiledArtifact {
        lpvm: final_lpvm,
        pre_opt_lpvm,
        extern_sigs,
        extern_spans,
        verified_reactors,
        step_proc_name,
        extern_contracts,
        verify_horn: opts.verify_horn,
        overflow_policy: opts.overflow_policy,
        overflow_safe,
        parallel_plan,
    })
}

fn resolve_and_validate_extern_contracts(
    extern_decls: &[ExternProcDecl],
    raw_extern_tuples: &[(String, Vec<PlainType>, Vec<PlainType>)],
    contracts_map: &BTreeMap<String, ProcContracts>,
) -> Result<BTreeMap<String, ProcContracts>, Vec<Diagnostic>> {
    let mut out = BTreeMap::new();
    if contracts_map.is_empty() {
        return Ok(out);
    }

    let ext_by_name: BTreeMap<&str, &ExternProcDecl> = extern_decls
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();
    let mut diags = Vec::new();

    for (name, ins, outs) in raw_extern_tuples {
        if is_builtin_prim(name) {
            continue;
        }
        let (Some(raw_c), Some(&ext_decl)) = (
            contracts_map.get(name.as_str()),
            ext_by_name.get(name.as_str()),
        ) else {
            continue;
        };
        if raw_c.requires.is_empty() && raw_c.ensures.is_empty() {
            continue;
        }
        let resolved = resolve_contracts_for_extern(raw_c, ext_decl, ins, outs);
        if let Err(err_diags) = validate_canonical_extern_contract(
            ext_decl,
            ins,
            outs,
            &resolved,
            E_PIPELINE_INVALID_CONTRACT,
        ) {
            diags.extend(err_diags);
        } else {
            out.insert(name.clone(), resolved);
        }
    }

    if diags.is_empty() {
        Ok(out)
    } else {
        Err(diags)
    }
}

type LoweredExternList = (
    Vec<ExternSig>,
    BTreeMap<String, Span>,
    Vec<(String, Vec<PlainType>, Vec<PlainType>)>,
);

fn lower_flow_externs(externs: &[ExternProcDecl]) -> Result<LoweredExternList, Vec<Diagnostic>> {
    let mut sigs = Vec::new();
    let mut spans = BTreeMap::new();
    let mut tuples = Vec::new();
    let mut diags = Vec::new();

    for ext in externs {
        if is_intrinsic_flow_extern(ext) {
            continue;
        }
        match &ext.ret {
            RetType::Plain(ret_ty) => {
                let param_tys: Vec<_> = ext.params.iter().map(|p| p.ty.clone()).collect();
                let (ins, outs) = lower_proc_signature(&param_tys, ret_ty);
                sigs.push(ExternSig::new(ext.name.clone(), ins.clone(), outs.clone()));
                spans.insert(ext.name.clone(), ext.span.clone());
                tuples.push((ext.name.clone(), ins, outs));
            }
            RetType::Flow(_) => {
                diags.push(
                    Diagnostic::new(
                        E_PIPELINE_LENS_EXTERN_UNSUPPORTED,
                        ext.span.clone(),
                        format!(
                            "External procedure `{}` declares a returned lens signature `{}` without a `FlowProcDecl` body to defunctionalize into `{}_get`/`{}_put`.",
                            ext.name, ext.ret, ext.name, ext.name
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Provide a `FlowProcDecl::lens` implementation for `{0}` so `laminar-flow` can synthesize `{0}_get` and `{0}_put`",
                            ext.name
                        ),
                        format!(
                            "change `{}` to a plain-returning `ExternProcDecl::plain` taking a borrow parameter `~x : A / B`",
                            ext.name
                        ),
                    ]),
                );
            }
        }
    }

    if diags.is_empty() {
        Ok((sigs, spans, tuples))
    } else {
        Err(diags)
    }
}

fn merge_lpvm_procs(
    flow_procs: Vec<laminar_core::LpvmProc>,
    reactor_procs: Vec<laminar_core::LpvmProc>,
) -> Result<LpvmModule, Vec<Diagnostic>> {
    let mut seen: BTreeMap<String, Span> = BTreeMap::new();
    let mut procs = Vec::with_capacity(flow_procs.len() + reactor_procs.len());
    let mut diags = Vec::new();

    for p in flow_procs {
        seen.insert(p.name.clone(), p.span.clone());
        procs.push(p);
    }

    for p in reactor_procs {
        if p.name.starts_with("_id_") && seen.contains_key(&p.name) {
            // Identical compiler-synthesized `_id_<T>` helper already emitted by `laminar-flow`.
            continue;
        }
        if let Some(prev_span) = seen.get(&p.name) {
            diags.push(
                Diagnostic::new(
                    E_LPVM_REDEF,
                    p.span.clone(),
                    format!(
                        "Duplicate `LPVM_L` procedure `{}` during Flow + Reactor module assembly (previously defined at `{}`).",
                        p.name, prev_span
                    ),
                )
                .with_repairs([
                    format!(
                        "Rename the conflicting Flow procedure or reactor/reaction generating `{}`",
                        p.name
                    ),
                    "keep `react_*` and `step_tag_*` prefixes reserved for lowered `ReactorModule` procedures".to_string(),
                ]),
            );
        } else {
            seen.insert(p.name.clone(), p.span.clone());
            procs.push(p);
        }
    }

    if diags.is_empty() {
        Ok(LpvmModule { procs })
    } else {
        Err(diags)
    }
}

fn attach_proc_contracts(
    module: &mut LpvmModule,
    flow_procs: &[FlowProcDecl],
    flow_externs: &[ExternProcDecl],
    contracts_map: &BTreeMap<String, ProcContracts>,
) -> Result<(), Vec<Diagnostic>> {
    if contracts_map.is_empty() {
        return Ok(());
    }

    let flow_by_name: BTreeMap<&str, &FlowProcDecl> = flow_procs
        .iter()
        .map(|d| (d.name.as_str(), d))
        .collect();
    let extern_names: BTreeSet<&str> = flow_externs.iter().map(|e| e.name.as_str()).collect();
    let mut diags = Vec::new();

    for (target_name, raw_contracts) in contracts_map {
        if extern_names.contains(target_name.as_str()) {
            continue;
        }
        // Direct match (`foo`, `foo_get`, `foo_put`, `step_tag_<root>`, `react_<r>`),
        // or lens-returning `FlowProcDecl` `<name>` mapping onto `<name>_get`.
        let get_fallback = format!("{target_name}_get");
        let proc_idx = module
            .procs
            .iter()
            .position(|p| &p.name == target_name)
            .or_else(|| {
                let is_lens_decl = flow_by_name
                    .get(target_name.as_str())
                    .is_some_and(|d| matches!(d.ret, RetType::Flow(_)));
                if is_lens_decl {
                    module.procs.iter().position(|p| p.name == get_fallback)
                } else {
                    None
                }
            });

        match proc_idx {
            Some(idx) => {
                let flow_decl = flow_by_name.get(target_name.as_str()).copied().or_else(|| {
                    target_name
                        .strip_suffix("_get")
                        .and_then(|stem| flow_by_name.get(stem).copied())
                });
                let resolved =
                    resolve_contracts_for_proc(raw_contracts, &module.procs[idx], flow_decl);
                module.procs[idx].contracts = resolved;
            }
            None => {
                diags.push(
                    Diagnostic::new(
                        E_PIPELINE_UNKNOWN_CONTRACT_TARGET,
                        Span::synthetic(format!("contract:{target_name}")),
                        format!(
                            "`proc_contracts` specifies contracts for `{}`, which does not match any lowered Flow or Reactor procedure.",
                            target_name
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Attach the contract to a declared procedure name (or `step_tag_<root>` for reactor tag invariants) instead of `{}`",
                            target_name
                        ),
                        format!(
                            "declare procedure `{}` in `ProgramUnit::flow`",
                            target_name
                        ),
                    ]),
                );
            }
        }
    }

    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

fn compute_effective_roots(
    unit: &ProgramUnit,
    step_proc_name: Option<&str>,
    merged: &LpvmModule,
) -> Vec<String> {
    let lens_flow_names: BTreeSet<&str> = unit
        .flow
        .procs
        .iter()
        .filter(|d| matches!(d.ret, RetType::Flow(_)))
        .map(|d| d.name.as_str())
        .collect();

    let mut roots = Vec::new();
    let mut push_unique = |name: String| {
        if !roots.contains(&name) {
            roots.push(name);
        }
    };

    if !unit.public_roots.is_empty() {
        for r in &unit.public_roots {
            if lens_flow_names.contains(r.as_str()) {
                push_unique(format!("{r}_get"));
                push_unique(format!("{r}_put"));
            } else {
                push_unique(r.clone());
            }
        }
        for p in &merged.procs {
            if p.name.starts_with("_lifecycle_") {
                push_unique(p.name.clone());
            }
        }
        return roots;
    }

    for d in &unit.flow.procs {
        if matches!(d.ret, RetType::Flow(_)) {
            push_unique(format!("{}_get", d.name));
            push_unique(format!("{}_put", d.name));
        } else {
            push_unique(d.name.clone());
        }
    }
    if let Some(step_name) = step_proc_name {
        push_unique(step_name.to_string());
    }
    for p in &merged.procs {
        if p.name.starts_with("_lifecycle_") {
            push_unique(p.name.clone());
        }
    }
    roots
}
