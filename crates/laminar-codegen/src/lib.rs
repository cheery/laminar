//! Zero-GC, in-place ISO C99 backend lowering from verified `LPVM_L`
//! (`specs/012-c99-codegen.md`, `DEC-007`).
//!
//! Depends strictly on `laminar-core` so Stage-6B C99 code generation remains
//! decoupled from Stage-4 verification (`laminar-verify`) and Stage-6A
//! interpretation (`laminar-lpvm`), communicating `Oct_≠`-proven arithmetic
//! elision coordinates through the pure-`std` [`OverflowSafeSet`] seam.

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{Diagnostic, LpvmModule, PlainType, ProcContracts, Span};

pub mod drivers;
pub mod emit;
pub mod harness;
pub mod mangle;
pub mod monitor;
pub mod parallel;
pub mod prelude;
pub mod tco;
pub mod types;

pub use drivers::{emit_c99_driver_header, emit_c99_driver_impl, C99DriverMode};

/// Post-DCE goal coordinate `(proc_name, switch_branch_path, goal_index)`:
/// - `proc_name`: `LpvmProc::name` in the post-DCE Stage-5 `LpvmModule`.
/// - `switch_branch_path`: root-to-block branch choices (`true` = `on_true`, `false` = `on_false`).
/// - `goal_index`: 0-based index into `LpvmBody::goals` at `switch_branch_path`.
pub type GoalCoord = (String, Vec<bool>, usize);

/// Set of post-DCE arithmetic goal coordinates statically proven free of signed `i64`
/// overflow (and division/modulo by zero) by Stage-4 `Oct_≠` verification.
pub type OverflowSafeSet = BTreeSet<GoalCoord>;

/// Default C99 reactor worker count (single-threaded ISO C99, zero `pthread` symbols).
pub const DEFAULT_CODEGEN_THREADS: usize = 1;

/// Maximum supported C99 `pthread` reactor worker count (matches `MAX_SCHEDULER_THREADS`).
pub const MAX_CODEGEN_THREADS: usize = 256;

/// Diagnostic code emitted when an `LpvmModule`, `CodegenExtern`, or `EntryMode` uses
/// a type, primitive, or harness signature without a valid ISO C99 representation.
pub const E_CODEGEN_UNSUPPORTED: &str = "E-CODEGEN-UNSUPPORTED";

/// Diagnostic code emitted when `EntryMode::ProcEntry` or `EntryMode::ReactorSteps`
/// references an entry procedure or reactor absent from the module.
pub const E_CODEGEN_ENTRY_NOT_FOUND: &str = "E-CODEGEN-ENTRY-NOT-FOUND";

/// Canonical diagnostic code emitted when `CodegenOptions::threads` is outside `1..=256`.
pub const E_SCHED_INVALID_THREADS: &str = "E-SCHED-INVALID-THREADS";

/// Canonical diagnostic code emitted when `threads >= 2` reaches a foreign `extern proc`
/// not marked POSIX-thread-safe (`specs/017-c99-parallel-and-slab-pools.md` §2.6).
pub const E_FFI_NOT_THREAD_SAFE: &str = "E-FFI-NOT-THREAD-SAFE";

/// Canonical diagnostic code emitted when `threads >= 2` allows two causally incomparable
/// regular reactions to call `CExternPurity::EffectRoot` foreign `extern proc`s.
pub const E_FFI_PARALLEL_EFFECT_RACE: &str = "E-FFI-PARALLEL-EFFECT-RACE";

/// Foreign C99 `extern proc` purity classification for Stage-5.5 `Parallel-Effect-Serial`
/// checks (`specs/007-host-ffi.md` §1.2 `Extern-Effect-Default` & `specs/017` §1.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CExternPurity {
    /// Conservative default: opaque host I/O or mutable external C state.
    #[default]
    EffectRoot,
    /// Deterministic, side-effect-free foreign C function.
    Pure,
    /// Deterministic observer over a borrowed linear carrier (`Buf / Buf`).
    PureObserver,
}

/// Parallel thread-safety and purity declaration for a linked C99 `lam_ext_*` symbol.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CExternParallelAttr {
    /// `true` iff the external C99 implementation of `lam_ext_<slug>` is POSIX-thread-safe
    /// (reentrant, race-free under concurrent calls). Defaults to `false`.
    pub thread_safe: bool,
    /// Purity classification governing `Parallel-Effect-Serial`. Defaults to `EffectRoot`.
    pub purity: CExternPurity,
}

/// Trigger input source for a regular reaction in [`CParallelReactorPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CParallelTriggerSource {
    Startup,
    Shutdown,
    Port {
        port_slot: usize,
        is_linear: bool,
        is_unit_erased: bool,
    },
    Action {
        action_slot: usize,
        is_linear: bool,
        is_unit_erased: bool,
    },
}

/// Writable canonical port target for a regular reaction in [`CParallelReactorPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelEffectTarget {
    pub port_slot: usize,
    pub is_multi_writer_shared: bool,
    pub is_linear: bool,
}

/// Ground type of a canonical wire-aliased port slot (`0..ports.len()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelPortSpec {
    pub ty: PlainType,
}

/// Static per-reaction dispatch metadata aligned with `ReactionDispatchAbi`
/// and `ScheduledReaction` (`specs/017-c99-parallel-and-slab-pools.md` §1.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelReactionSpec {
    pub topo_rank: usize,
    pub reaction_id: usize,
    pub qualified_name: String,
    pub proc_name: String,
    pub level: u32,
    pub chain_id: u32,
    pub anc_mask_strict: u64,
    pub chain_mask: u64,
    pub state_slot: Option<usize>,
    pub triggers: Vec<CParallelTriggerSource>,
    pub sources: Vec<usize>,
    pub effects: Vec<CParallelEffectTarget>,
    pub scheduled_action_slots: Vec<usize>,
    pub reachable_externs: BTreeSet<String>,
}

/// Pure `laminar-core`-typed projection of `ParallelTagPlan` driving POSIX/C99
/// `pthread` multi-worker lowering in `EntryMode::ReactorSteps` (`threads >= 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelReactorPlan {
    pub ports: Vec<CParallelPortSpec>,
    pub root_input_port_slots: Vec<usize>,
    pub root_output_port_slots: Vec<usize>,
    pub reactions: Vec<CParallelReactionSpec>,
    pub reactions_by_level: Vec<Vec<usize>>,
    pub transitive_ancestors: Vec<BTreeSet<usize>>,
    pub num_chains: u32,
    pub max_level: u32,
}

impl CParallelReactorPlan {
    /// Computes the Dilworth-bounded effective worker count (`specs/017` §2.1):
    /// `min(requested_threads, max(1, num_chains), max(1, reactions.len()))`.
    pub fn effective_workers(&self, requested_threads: usize) -> usize {
        requested_threads
            .min(self.num_chains.max(1) as usize)
            .min(self.reactions.len().max(1))
    }
}

/// Erased plain-type foreign `extern proc` declaration lowered to a C99 `extern` prototype.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenExtern {
    pub name: String,
    pub inputs: Vec<PlainType>,
    pub outputs: Vec<PlainType>,
    pub span: Span,
}

/// Ground initial literal value for `EntryMode::ProcEntry` arguments and default reactor states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CInitVal {
    Int(i64),
    Bool(bool),
    Bytes(Vec<u8>),
    Buf(Vec<i64>),
    Pair(Box<CInitVal>, Box<CInitVal>),
    Inl(Option<Box<CInitVal>>),
    Inr(Option<Box<CInitVal>>),
    List(Vec<CInitVal>),
}

/// Action spacing collision policy mirrored from `Reactor⁰` for `EntryMode::ReactorSteps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CSpacingPolicy {
    Defer,
    Drop,
    Replace,
}

/// Persistent reactor state slot specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorStateSlotSpec {
    pub qualified_name: String,
    pub ty: PlainType,
    pub initial: Option<CInitVal>,
    pub constructed_at_startup: bool,
}

/// Logical or physical reactor action specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorActionSpec {
    pub qualified_name: String,
    pub payload_ty: PlainType,
    pub min_delay: u64,
    pub min_spacing: u64,
    pub policy: CSpacingPolicy,
}

/// Root input/output port specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorPortSpec {
    pub name: String,
    pub ty: PlainType,
}

/// Lifecycle (`startup` / `shutdown`) carrier-changing reaction descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LifecycleCallSpec {
    pub proc_name: String,
    pub state_slot: Option<usize>,
    pub takes_state_in: bool,
    pub produces_state_out: bool,
    pub source_port_types: Vec<PlainType>,
    pub multi_writer_effect_types: Vec<PlainType>,
    pub effect_out_types: Vec<(PlainType, Option<usize>)>,
    pub scheduled_action_indices: Vec<usize>,
}

/// Pure `laminar-core`-typed descriptor of `StepTagAbi` driving standalone
/// `EntryMode::ReactorSteps` C99 code generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorHarnessSpec {
    pub step_proc_name: String,
    pub state_slots: Vec<ReactorStateSlotSpec>,
    pub constructive_startups: Vec<LifecycleCallSpec>,
    pub destructive_shutdowns: Vec<LifecycleCallSpec>,
    pub uses_startup_trig: bool,
    pub uses_shutdown_trig: bool,
    pub triggered_actions: Vec<ReactorActionSpec>,
    pub scheduled_actions: Vec<ReactorActionSpec>,
    pub root_inputs: Vec<ReactorPortSpec>,
    pub root_outputs: Vec<ReactorPortSpec>,
    /// Populated when emitting a multi-worker `pthread` reactor (`threads >= 2`);
    /// ignored and may be `None` when `threads == 1`.
    pub parallel_plan: Option<CParallelReactorPlan>,
}

/// Output translation-unit mode for [`emit_c_module`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum EntryMode {
    /// Emit C99 runtime prelude, composite `typedef`s, `extern` prototypes, and all `LpvmProc`
    /// definitions without `main()`.
    #[default]
    Library,
    /// Emit library definitions plus standalone `int main(void)` invoking `entry(args...)`.
    ProcEntry {
        entry: String,
        args: Vec<CInitVal>,
    },
    /// Emit library definitions plus standalone superdense `int main(void)` stepping `reactor`
    /// for up to `steps` superdense tags `(t, m)` from `(0, 0)`.
    ReactorSteps {
        reactor: String,
        steps: usize,
        harness: Box<ReactorHarnessSpec>,
    },
}

/// Runtime Layer-2 / Layer-3 FFI contract-monitoring mode for generated ISO C99
/// foreign call wrappers (`specs/018-bitwise-and-monitored-c99-ffi.md` §2, `OQ-012-3`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum C99FfiMonitorMode {
    /// Default (`--monitored-ffi` omitted): direct calls to `lam_ext_<slug>` with
    /// zero wrapper functions, zero snapshot overhead, and zero extra prelude helpers.
    #[default]
    Disabled,
    /// Verified `--monitored-ffi` mode (`laminar emit-c --monitored-ffi`): Stage-4
    /// `Oct_≠` has statically discharged `.lam` caller `requires`; generated
    /// `lam_monitored_ext_<slug>` shims enforce Layer-2 linear-capability checks
    /// (`E-FFI-LINEAR-VIOLATION`) and Layer-3 `ensures` postconditions (`ContractBlame::Host`).
    EnsuresOnly,
    /// Full bidirectional boundary monitoring (`CodegenOptions` library / unverified
    /// embedding): enforces Layer-3 `requires` (`ContractBlame::Caller`) before invoking
    /// `lam_ext_<slug>`, then Layer-2 linear checks and Layer-3 `ensures`
    /// (`ContractBlame::Host`) upon return.
    RequiresAndEnsures,
}

/// Configuration controlling ISO C99 code generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenOptions {
    pub overflow_safe: OverflowSafeSet,
    pub entry_mode: EntryMode,
    /// Worker thread count for `EntryMode::ReactorSteps` (`1..=256`; default `1`).
    /// `threads == 1` emits pure ISO C99 with zero `pthread` headers or symbols.
    pub threads: usize,
    /// Opt-in deterministic fixed-size power-of-two slab free-list recycling (`OQ-014-3`).
    /// Defaults to `false`.
    pub slab_pool: bool,
    /// Optional thread-safety and purity declarations for non-builtin `extern proc`s
    /// audited when `threads >= 2` (omitted externs default to `thread_safe = false`,
    /// `purity = CExternPurity::EffectRoot`).
    pub extern_parallel_attrs: BTreeMap<String, CExternParallelAttr>,
    /// Runtime Layer-2 / Layer-3 C99 FFI contract-monitoring mode (`--monitored-ffi`).
    /// Defaults to `C99FfiMonitorMode::Disabled` (zero overhead).
    pub monitored_ffi: C99FfiMonitorMode,
    /// Optional canonical `in_i` / `out_j` relational contracts for non-builtin
    /// `extern proc`s monitored when `monitored_ffi != C99FfiMonitorMode::Disabled`.
    pub extern_contracts: BTreeMap<String, ProcContracts>,
}

impl Default for CodegenOptions {
    fn default() -> Self {
        Self {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            threads: DEFAULT_CODEGEN_THREADS,
            slab_pool: false,
            extern_parallel_attrs: BTreeMap::new(),
            monitored_ffi: C99FfiMonitorMode::Disabled,
            extern_contracts: BTreeMap::new(),
        }
    }
}

impl CodegenOptions {
    /// Creates default single-threaded ISO C99 options (`threads = 1`, `slab_pool = false`,
    /// `monitored_ffi = Disabled`).
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the Stage-4 `Oct_≠`-proven arithmetic elision coordinates.
    pub fn with_overflow_safe(mut self, overflow_safe: OverflowSafeSet) -> Self {
        self.overflow_safe = overflow_safe;
        self
    }

    /// Sets the translation-unit [`EntryMode`].
    pub fn with_entry_mode(mut self, entry_mode: EntryMode) -> Self {
        self.entry_mode = entry_mode;
        self
    }

    /// Sets the worker thread count (`1..=256`).
    pub const fn with_threads(mut self, threads: usize) -> Self {
        self.threads = threads;
        self
    }

    /// Enables or disables deterministic fixed-size slab free-list recycling (`--slab-pool`).
    pub const fn with_slab_pool(mut self, slab_pool: bool) -> Self {
        self.slab_pool = slab_pool;
        self
    }

    /// Registers parallel thread-safety and purity attributes for a foreign `extern proc`.
    pub fn with_extern_parallel_attr(
        mut self,
        name: impl Into<String>,
        attr: CExternParallelAttr,
    ) -> Self {
        self.extern_parallel_attrs.insert(name.into(), attr);
        self
    }

    /// Sets the Layer-2 / Layer-3 C99 FFI contract-monitoring mode (`--monitored-ffi`).
    pub const fn with_monitored_ffi(mut self, mode: C99FfiMonitorMode) -> Self {
        self.monitored_ffi = mode;
        self
    }

    /// Sets canonical `in_i` / `out_j` relational contracts for monitored C99 `extern proc`s.
    pub fn with_extern_contracts(mut self, contracts: BTreeMap<String, ProcContracts>) -> Self {
        self.extern_contracts = contracts;
        self
    }
}

/// Lowers a Stage-5 verified `LpvmModule` and its erased `extern` signatures into a
/// self-contained, strictly conforming ISO C99 translation unit (`specs/012-c99-codegen.md`
/// & `specs/017-c99-parallel-and-slab-pools.md`).
pub fn emit_c_module(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<String, Vec<Diagnostic>> {
    let mut all_diags = Vec::new();
    if let Err(mut d) = emit::validate_module_and_externs(module, externs) {
        all_diags.append(&mut d);
    }
    if let Err(mut d) = harness::validate_entry_mode_with_opts(module, externs, opts) {
        all_diags.append(&mut d);
    }
    if let Err(mut d) = monitor::validate_extern_contracts(externs, opts) {
        all_diags.append(&mut d);
    }
    if !all_diags.is_empty() {
        return Err(all_diags);
    }

    let effective_workers = if opts.threads >= 2 {
        match &opts.entry_mode {
            EntryMode::ReactorSteps { harness, .. } => harness
                .parallel_plan
                .as_ref()
                .map_or(1, |plan| plan.effective_workers(opts.threads)),
            _ => 1,
        }
    } else {
        1
    };
    let use_pthread = effective_workers >= 2;

    let mut type_reg = types::TypeRegistry::new();
    let mut bytes_pool = emit::BytesLiteralPool::new();
    emit::collect_module_types_and_literals(module, externs, &mut type_reg, &mut bytes_pool);
    harness::collect_entry_types_and_literals_with_opts(
        &opts.entry_mode,
        opts.threads,
        &mut type_reg,
        &mut bytes_pool,
    );

    let mut out = String::with_capacity(8192);
    prelude::emit_prelude_with_options(&mut out, use_pthread, opts.slab_pool);
    if opts.monitored_ffi != C99FfiMonitorMode::Disabled {
        monitor::emit_monitored_ffi_runtime(&mut out, use_pthread, opts.slab_pool);
    }
    type_reg.emit_typedefs(&mut out);
    type_reg.emit_mark_helpers(&mut out);
    if use_pthread {
        type_reg.emit_remap_id_helpers(&mut out);
    }
    if opts.monitored_ffi != C99FfiMonitorMode::Disabled {
        monitor::emit_monitored_type_helpers(&type_reg, &mut out);
    }

    match &opts.entry_mode {
        EntryMode::Library => {}
        EntryMode::ProcEntry { .. } => {
            type_reg.emit_harness_type_helpers_with_options(&mut out, false, opts.slab_pool);
        }
        EntryMode::ReactorSteps { .. } => {
            type_reg.emit_harness_type_helpers_with_options(&mut out, true, opts.slab_pool);
        }
    }

    bytes_pool.emit_decls(&mut out);
    emit::emit_extern_prototypes(externs, &mut out);
    if opts.monitored_ffi != C99FfiMonitorMode::Disabled {
        monitor::emit_monitored_extern_wrappers(externs, opts, use_pthread, &mut out);
    }
    emit::emit_proc_decls(module, &mut out);

    // `Parallel-OverflowSafe-Reset` soundness (`specs/017` §1.2):
    // Post-DCE `step_tag_<root>` GoalCoords must never be applied to pre-DCE `parallel_plan.lpvm`.
    let empty_overflow_safe = OverflowSafeSet::new();
    let effective_overflow_safe = if opts.threads >= 2 {
        &empty_overflow_safe
    } else {
        &opts.overflow_safe
    };
    emit::emit_proc_defs_with_monitor(
        module,
        externs,
        effective_overflow_safe,
        &bytes_pool,
        opts.monitored_ffi,
        &mut out,
    );
    harness::emit_entry_harness_with_options(module, opts, &bytes_pool, &mut out);

    Ok(out)
}

/// Alias for [`emit_c_module`].
pub fn emit_c99_module(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<String, Vec<Diagnostic>> {
    emit_c_module(module, externs, opts)
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use laminar_core::ProcContracts;

    use super::{
        C99FfiMonitorMode, CExternParallelAttr, CExternPurity, CParallelReactionSpec,
        CParallelReactorPlan, CodegenOptions, EntryMode, DEFAULT_CODEGEN_THREADS,
    };

    #[test]
    fn codegen_options_default_has_valid_threads_and_builders() {
        let def = CodegenOptions::default();
        assert_eq!(def.threads, DEFAULT_CODEGEN_THREADS);
        assert_eq!(def.threads, 1);
        assert!(!def.slab_pool);
        assert!(def.extern_parallel_attrs.is_empty());
        assert_eq!(def.monitored_ffi, C99FfiMonitorMode::Disabled);
        assert!(def.extern_contracts.is_empty());
        assert_eq!(def.entry_mode, EntryMode::Library);

        let mut contracts = BTreeMap::new();
        contracts.insert("read_u16_be".to_string(), ProcContracts::default());
        let custom = CodegenOptions::new()
            .with_threads(4)
            .with_slab_pool(true)
            .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
            .with_extern_contracts(contracts.clone())
            .with_extern_parallel_attr(
                "crc32",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::PureObserver,
                },
            );
        assert_eq!(custom.threads, 4);
        assert!(custom.slab_pool);
        assert_eq!(custom.monitored_ffi, C99FfiMonitorMode::RequiresAndEnsures);
        assert_eq!(custom.extern_contracts, contracts);
        assert_eq!(
            custom.extern_parallel_attrs.get("crc32"),
            Some(&CExternParallelAttr {
                thread_safe: true,
                purity: CExternPurity::PureObserver,
            })
        );
    }

    #[test]
    fn parallel_plan_effective_workers_obeys_dilworth_bound() {
        let empty = CParallelReactorPlan {
            ports: vec![],
            root_input_port_slots: vec![],
            root_output_port_slots: vec![],
            reactions: vec![],
            reactions_by_level: vec![],
            transitive_ancestors: vec![],
            num_chains: 0,
            max_level: 0,
        };
        assert_eq!(empty.effective_workers(4), 1);

        let dummy_rx = |rank: usize, chain_id: u32| CParallelReactionSpec {
            topo_rank: rank,
            reaction_id: rank,
            qualified_name: format!("r{rank}"),
            proc_name: format!("react_r{rank}"),
            level: 0,
            chain_id,
            anc_mask_strict: 0,
            chain_mask: 1u64 << (chain_id % 64),
            state_slot: None,
            triggers: vec![],
            sources: vec![],
            effects: vec![],
            scheduled_action_slots: vec![],
            reachable_externs: BTreeSet::new(),
        };
        let two_chain = CParallelReactorPlan {
            ports: vec![],
            root_input_port_slots: vec![],
            root_output_port_slots: vec![],
            reactions: vec![dummy_rx(0, 0), dummy_rx(1, 1), dummy_rx(2, 0)],
            reactions_by_level: vec![vec![0, 1, 2]],
            transitive_ancestors: vec![BTreeSet::new(); 3],
            num_chains: 2,
            max_level: 0,
        };
        assert_eq!(two_chain.effective_workers(1), 1);
        assert_eq!(two_chain.effective_workers(2), 2);
        assert_eq!(two_chain.effective_workers(8), 2);
    }
}
