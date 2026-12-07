//! Deterministic `LPVM_L` procedure runner, capability-safe host FFI execution,
//! bounded `physical action` ingress, and multi-tag superdense `ReactorSim`
//! engine (`specs/001-flow-to-lpvm.md` §2, `specs/002-reactor-ownership.md` §3–§4,
//! and `specs/007-host-ffi.md` §2 & §4).

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::fmt;
use std::sync::{Condvar, Mutex};

use laminar_core::{Diagnostic, PlainType, ScalarType, Span};
use laminar_lpvm::{
    eval_proc, eval_proc_in_state_with_contracts, eval_proc_in_state_with_parallel_host,
    eval_proc_with_host_contracts, extract_capabilities, remap_rtval_ids, val_matches_type,
    ContractCheckMode, EvalError, ExecState, ExecTrace, HostRegistry, LaneLedgerDelta,
    ParallelHostView, ResTag, RtVal, ZipVal, E_FFI_INVALID_INGRESS,
};
use laminar_reactor::{
    clamp_physical_floor, ActionNodeId, ActionOrigin, EventQueue, InstanceId, PortNodeId,
    ScheduleOutcome, StratifiedPendingMasks, Tag, TriggerRef, VerifiedReactorModule,
};

pub use laminar_reactor::PushOutcome;

use crate::bridge::{lifecycle_proc_name, DispatchTriggerSource, ParallelTagPlan};
use crate::pipeline::{
    validate_host_bindings, validate_parallel_host_bindings, CompiledArtifact,
    E_SCHED_INVALID_THREADS,
};

/// Default intra-procedure goal/guard step budget per invocation or tag.
pub const DEFAULT_STEP_BUDGET: usize = 10_000;

/// Default maximum superdense tag steps per simulation run (`T03` Zeno guard).
pub const DEFAULT_MAX_TAG_STEPS: usize = 1_024;

/// Default worker thread count for [`ReactorSim`] (single-threaded `step_tag_<root>` fast path).
pub const DEFAULT_SCHEDULER_THREADS: usize = 1;

/// Maximum supported worker thread count for [`ReactorSim::with_threads`].
pub const MAX_SCHEDULER_THREADS: usize = 256;

/// Evaluates `entry(args)` deterministically in `artifact.lpvm` with zero
/// backtracking and no external host callbacks, bounded by `step_budget`
/// goal/guard steps.
pub fn run_proc(
    artifact: &CompiledArtifact,
    entry: &str,
    args: Vec<RtVal>,
    step_budget: usize,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    eval_proc(&artifact.lpvm, entry, args, step_budget)
}

/// Evaluates `entry(args)` deterministically in `artifact.lpvm` with capability-safe
/// host `extern proc` bindings from `host` and automatic Layer-3 contract monitoring
/// (`EnsuresOnly` when `artifact.verify_horn`, `RequiresAndEnsures` when unverified,
/// or `Disabled` if explicitly set on `host`; `specs/008-host-contract-monitors.md` §2.3).
pub fn run_proc_with_host(
    artifact: &CompiledArtifact,
    entry: &str,
    args: Vec<RtVal>,
    step_budget: usize,
    host: &mut HostRegistry,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    let mode = effective_artifact_contract_mode(artifact, Some(host));
    run_proc_with_host_mode(artifact, entry, args, step_budget, host, mode)
}

/// Evaluates `entry(args)` in `artifact.lpvm` with `host` bindings and an explicit
/// Layer-3 [`ContractCheckMode`] override (`specs/008-host-contract-monitors.md` §2.3).
pub fn run_proc_with_host_mode(
    artifact: &CompiledArtifact,
    entry: &str,
    args: Vec<RtVal>,
    step_budget: usize,
    host: &mut HostRegistry,
    mode: ContractCheckMode,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    eval_proc_with_host_contracts(
        &artifact.lpvm,
        entry,
        args,
        step_budget,
        host,
        &artifact.extern_contracts,
        mode,
    )
}

fn effective_artifact_contract_mode(
    artifact: &CompiledArtifact,
    host: Option<&HostRegistry>,
) -> ContractCheckMode {
    if host.is_some_and(|h| h.contract_mode() == ContractCheckMode::Disabled) {
        ContractCheckMode::Disabled
    } else {
        artifact.default_contract_mode()
    }
}

/// Constructs an `Absent` port stimulus (`inl(()) : 1 ⊕ A`).
pub const fn port_absent() -> RtVal {
    RtVal::Inl(None)
}

/// Constructs a `Present` unit-typed port stimulus (`inr(()) : 1 ⊕ 1`).
pub const fn port_present_unit() -> RtVal {
    RtVal::Inr(None)
}

/// Constructs a `Present` payload-carrying port stimulus (`inr(val) : 1 ⊕ A`).
pub fn port_present(payload: RtVal) -> RtVal {
    RtVal::Inr(Some(Box::new(payload)))
}

/// Classification of an invalid external `physical action` ingress attempt
/// (`specs/007-host-ffi.md` §4.1, `E-FFI-INVALID-INGRESS`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IngressErrorKind {
    /// `action` does not match any instantiated action in `verified.hierarchy`.
    UnknownAction { action: String },
    /// `action` is declared as a `logical action` (`ActionOrigin::Logical`), which
    /// may only be scheduled inside reactions via `schedule(~a, ...)`.
    LogicalActionNotPushable { action: String },
    /// `payload` does not inhabit the declared ground `PlainType` of `action`.
    PayloadTypeMismatch { action: String, expected: PlainType },
    /// `payload` duplicates a linear capability ID internally or aliases a capability
    /// already held in reactor state, `EventQueue`, or finalized resource ledgers.
    AliasedCapability { id: u64 },
}

impl fmt::Display for IngressErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownAction { action } => {
                write!(
                    f,
                    "unknown action `{action}` in reactor hierarchy"
                )
            }
            Self::LogicalActionNotPushable { action } => {
                write!(
                    f,
                    "action `{action}` is a `logical action` (`ActionOrigin::Logical`) and cannot be pushed from the host via `try_push_physical`"
                )
            }
            Self::PayloadTypeMismatch { action, expected } => {
                write!(
                    f,
                    "payload for physical action `{action}` does not match declared ground type `{expected}`"
                )
            }
            Self::AliasedCapability { id } => {
                write!(
                    f,
                    "linear capability #{id} in ingress payload is duplicated, already owned by the reactor/queue, or already finalized"
                )
            }
        }
    }
}

/// Non-dropping error returned by [`ReactorSim::try_push_physical`] when target,
/// ground-type, or linear-aliasing preconditions fail (`specs/007-host-ffi.md` §4.1).
///
/// Ownership of `returned` is handed back intact to the caller so zero linear
/// capabilities are silently leaked on failed ingress.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IngressError<T> {
    /// Canonical diagnostic code (`"E-FFI-INVALID-INGRESS"`).
    pub code: &'static str,
    /// Specific validation failure reason.
    pub kind: IngressErrorKind,
    /// Unconsumed payload returned intact to the host caller.
    pub returned: T,
}

impl<T> IngressError<T> {
    /// Constructs a canonical `E-FFI-INVALID-INGRESS` error returning `returned`.
    pub const fn new(kind: IngressErrorKind, returned: T) -> Self {
        Self {
            code: E_FFI_INVALID_INGRESS,
            kind,
            returned,
        }
    }

    /// Converts this ingress rejection into a structured [`Diagnostic`] at `span`.
    pub fn to_diagnostic(&self, span: Span) -> Diagnostic {
        match &self.kind {
            IngressErrorKind::UnknownAction { action } => Diagnostic::new(
                self.code,
                span,
                format!(
                    "`try_push_physical` targeted unknown action `{action}`, which does not match any action in the instantiated reactor hierarchy."
                ),
            )
            .with_repairs([
                format!(
                    "Declare `physical action {action} : <Type>;` on the target reactor"
                ),
                "pass a valid qualified action name (e.g., `child.rx_pkt`) or root physical action name".to_string(),
            ])
            .with_blind_spot(
                "Validates action existence, `ActionOrigin::Physical`, ground type, and linear capability disjointness at host ingress.",
            ),
            IngressErrorKind::LogicalActionNotPushable { action } => Diagnostic::new(
                self.code,
                span,
                format!(
                    "`try_push_physical` targeted `{action}`, which is declared as a `logical action` (`ActionOrigin::Logical`). Logical actions belong to `A_L` and may only be scheduled synchronously inside reactions via `schedule(~{action}, ...)`."
                ),
            )
            .with_repairs([
                format!(
                    "Change `logical action {action}` to `physical action {action}` in `.lam` if `{action}` is driven externally from the host"
                ),
                format!(
                    "push external arrivals onto a declared `physical action` instead of `{action}`"
                ),
            ])
            .with_blind_spot(
                "Separates external bounded ingress (`A_P`) from internal logical scheduling (`A_L`); does not bound Zeno microstep loops on zero-delay logical actions (`T03`).",
            ),
            IngressErrorKind::PayloadTypeMismatch { action, expected } => Diagnostic::new(
                self.code,
                span,
                format!(
                    "`try_push_physical` supplied an ill-typed payload for physical action `{action}`: expected ground type `{expected}`."
                ),
            )
            .with_repair(format!(
                "Supply an `RtVal` inhabiting `{expected}` (e.g., via `sim.alloc_host_buf(...)` for `Buf` or `sim.alloc_host_handle(...)` for `Handle`)"
            )),
            IngressErrorKind::AliasedCapability { id } => Diagnostic::new(
                self.code,
                span,
                format!(
                    "`try_push_physical` rejected aliased or stale linear capability `#{id}` (`T02` single-consumer invariant)."
                ),
            )
            .with_repair(
                "Allocate a fresh host capability via `sim.alloc_host_buf` / `sim.alloc_host_handle` for each distinct physical ingress event.",
            ),
        }
    }
}

impl<T> fmt::Display for IngressError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.kind)
    }
}

impl<T: fmt::Debug> std::error::Error for IngressError<T> {}

/// Deterministic shutdown policy for [`ReactorSim::shutdown_and_finalize`]
/// (`specs/007-host-ffi.md` §4.3, `OQ-002-1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShutdownMode {
    /// Step all remaining queued events in `EventQueue` to quiescence (bounded
    /// by `max_tag_steps`), then execute the terminal `shutdown` tag `g_end`.
    DrainToQuiescence,
    /// Stop stepping regular future tags immediately: execute the terminal
    /// `shutdown` tag `g_end` (including destructive `S_r / 1` state cleanup),
    /// then drain all remaining `EventQueue` entries in strict `(Tag, action_name)`
    /// order and finalize every linear capability.
    ImmediateDrain,
}

/// Deterministic lifecycle and linear-resource summary returned by
/// [`ReactorSim::shutdown_and_finalize`] (`specs/007-host-ffi.md` §4.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShutdownReport {
    /// Superdense tag `g_end` at which `shutdown` reactions ran (`None` if no
    /// reactor in the hierarchy declares a `shutdown` trigger).
    pub shutdown_tag: Option<Tag>,
    /// Ordered sequence of tag steps executed during [`ReactorSim::shutdown_and_finalize`].
    pub steps_executed: Vec<TagStepRecord>,
    /// Count of unexecuted future events drained from `EventQueue` at shutdown.
    pub drained_events: usize,
    /// Cumulative sorted IDs of all linear `Buf` capabilities freed across the simulation.
    pub freed_bufs: Vec<u64>,
    /// Cumulative sorted IDs of all linear `Handle` capabilities closed across the simulation.
    pub closed_handles: Vec<u64>,
}

/// Unexecuted `(tag, qualified_action_name, payload)` entry drained from `EventQueue`
/// during manual shutdown reclamation.
pub type PendingQueueEntry = (Tag, String, RtVal);

type ParallelTagOutputs = (Vec<RtVal>, Vec<RtVal>, Vec<RtVal>, ExecTrace);

/// Runtime error returned by [`ReactorSim`] when a simulation configuration or
/// superdense execution invariant fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReactorSimError {
    /// `CompiledArtifact` was compiled without `ProgramUnit::reactors`.
    MissingReactorArtifact,
    /// Initial `state` vector length does not match stateful reactor instances.
    StateArityMismatch { expected: usize, actual: usize },
    /// External root-input vector length at `tag` does not match root input ports.
    RootInputArityMismatch {
        tag: Tag,
        expected: usize,
        actual: usize,
    },
    /// Attempted to step at `attempted <= previous`, violating strict superdense
    /// logical time monotonicity `(t_0, m_0) < (t_1, m_1) < ...`.
    NonMonotonicTag { previous: Tag, attempted: Tag },
    /// Exceeded `max_tag_steps` (guards against Zeno `delay = 0` microstep loops, `T03`).
    TagBudgetExceeded { max_tag_steps: usize },
    /// Underlying `LPVM_L` evaluation fault during `step_tag_<root>` or lifecycle reaction.
    Eval { tag: Tag, source: EvalError },
    /// Malformed scheduled action accumulator returned from `step_tag_<root>`.
    MalformedActionSchedule { tag: Tag, detail: String },
    /// Requested parallel worker thread count outside `1..=MAX_SCHEDULER_THREADS`
    /// (`specs/013-parallel-reactor-scheduler.md` §5.1).
    InvalidThreadCount {
        requested: usize,
        max_supported: usize,
    },
    /// Stage 5.5 parallel host safety / effect-race check rejected execution under `threads >= 2`
    /// (`E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`, `specs/013` §3.2).
    ParallelHostRejected { diagnostics: Vec<Diagnostic> },
}

impl fmt::Display for ReactorSimError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingReactorArtifact => {
                f.write_str("compiled artifact does not contain a `VerifiedReactorModule`")
            }
            Self::StateArityMismatch { expected, actual } => write!(
                f,
                "reactor initial state arity mismatch: expected {expected} stateful values, got {actual}"
            ),
            Self::RootInputArityMismatch {
                tag,
                expected,
                actual,
            } => write!(
                f,
                "root input port arity mismatch at tag {tag}: expected {expected} values, got {actual}"
            ),
            Self::NonMonotonicTag {
                previous,
                attempted,
            } => write!(
                f,
                "non-monotonic superdense tag progression: {attempted} is not strictly greater than previous tag {previous}"
            ),
            Self::TagBudgetExceeded { max_tag_steps } => write!(
                f,
                "simulation exceeded maximum tag budget of {max_tag_steps} superdense steps (`T03` Zeno microstep guard)"
            ),
            Self::Eval { tag, source } => {
                write!(f, "`LPVM_L` evaluation error at tag {tag}: {source}")
            }
            Self::MalformedActionSchedule { tag, detail } => {
                write!(f, "malformed action schedule at tag {tag}: {detail}")
            }
            Self::InvalidThreadCount {
                requested,
                max_supported,
            } => write!(
                f,
                "invalid parallel worker thread count {requested} (expected 1..={max_supported})"
            ),
            Self::ParallelHostRejected { diagnostics } => {
                let first = diagnostics
                    .first()
                    .map(|d| format!("[{}] {}", d.code, d.violation))
                    .unwrap_or_else(|| "parallel host validation failed".to_string());
                write!(f, "parallel host validation rejected execution: {first}")
            }
        }
    }
}

impl std::error::Error for ReactorSimError {}

impl ReactorSimError {
    /// Renders underlying host-boundary `EvalError` faults (`E-FFI-*`) or Stage-5.5
    /// parallel host rejections into structured [`Diagnostic`]s.
    pub fn to_ffi_diagnostic(&self, span: Span) -> Option<Diagnostic> {
        match self {
            Self::Eval { source, .. } => source.to_ffi_diagnostic(span),
            Self::ParallelHostRejected { diagnostics } => diagnostics.first().cloned(),
            _ => None,
        }
    }

    /// Renders structured diagnostics for scheduler configuration (`E-SCHED-INVALID-THREADS`),
    /// Stage-5.5 parallel host checks (`E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`),
    /// or underlying host-boundary `EvalError` faults (`specs/013` §5.1 & `NEG-03`).
    pub fn to_diagnostic(&self, span: Span) -> Option<Diagnostic> {
        match self {
            Self::InvalidThreadCount {
                requested,
                max_supported,
            } => Some(
                Diagnostic::new(
                    E_SCHED_INVALID_THREADS,
                    span,
                    format!(
                        "Requested parallel worker count `{requested}` is outside the valid range `1..={max_supported}`."
                    ),
                )
                .with_repair(format!(
                    "Pass a worker thread count in `1..={max_supported}` to `ReactorSim::with_threads(n)` (use `1` for the single-threaded fast path)"
                ))
                .with_blind_spot(
                    "Validates worker count bounds only; does not benchmark whether `n` exceeds physical CPU core count.",
                ),
            ),
            Self::ParallelHostRejected { diagnostics } => diagnostics.first().cloned(),
            Self::Eval { source, .. } => source.to_ffi_diagnostic(span),
            _ => None,
        }
    }
}

/// Post-tag snapshot recorded after executing a single superdense tag `g = (t, m)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TagStepRecord {
    /// Superdense tag `g = (t, m)` executed.
    pub tag: Tag,
    /// Persistent reactor states immediately after completing tag `g`.
    pub state_after: Vec<RtVal>,
    /// Root output port `1 ⊕ A` values emitted during tag `g`.
    pub root_outputs: Vec<RtVal>,
    /// Dynamic `LPVM_L` step count, branch trace, and linear resource ledger for tag `g`.
    pub exec_trace: ExecTrace,
}

/// Complete trace of a multi-tag [`ReactorSim`] execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorSimTrace {
    /// Ordered sequence of executed superdense tag snapshots (`g_0 < g_1 < ...`).
    pub steps: Vec<TagStepRecord>,
    /// Final persistent reactor state vector after the last executed tag.
    pub final_state: Vec<RtVal>,
}

impl ReactorSimTrace {
    /// Returns `(tag, state_after)` pairs in strict monotonic tag order.
    pub fn state_history(&self) -> Vec<(Tag, Vec<RtVal>)> {
        self.steps
            .iter()
            .map(|s| (s.tag, s.state_after.clone()))
            .collect()
    }
}

#[derive(Clone, Debug)]
struct LifecycleReactionAbi {
    proc_name: String,
    state_slot: Option<usize>,
    takes_state_in: bool,
    produces_state_out: bool,
    num_sources: usize,
    num_multi_writer_effect_ins: usize,
    effect_root_out_indices: Vec<Option<usize>>,
    scheduled_actions: Vec<ActionNodeId>,
}

#[derive(Clone, Debug)]
struct StepTagAbi {
    step_proc_name: String,
    stateful_instances: Vec<InstanceId>,
    constructed_at_startup: BTreeSet<InstanceId>,
    constructive_startups: Vec<LifecycleReactionAbi>,
    destructive_shutdowns: Vec<LifecycleReactionAbi>,
    uses_startup_trig: bool,
    uses_shutdown_trig: bool,
    has_any_startup: bool,
    has_any_shutdown: bool,
    triggered_actions: Vec<ActionNodeId>,
    scheduled_actions: Vec<ActionNodeId>,
    root_inputs: Vec<PortNodeId>,
    root_outputs: Vec<PortNodeId>,
}

impl StepTagAbi {
    fn from_verified(verified: &VerifiedReactorModule, step_proc_name: String) -> Self {
        let hierarchy = &verified.hierarchy;

        let mut canonical_port = Vec::with_capacity(hierarchy.ports.len());
        for pid_idx in 0..hierarchy.ports.len() {
            let mut cur = PortNodeId(pid_idx);
            let mut hops = 0;
            while let Some(&src) = verified.ownership.wire_driver.get(&cur) {
                cur = src;
                hops += 1;
                if hops > hierarchy.ports.len() {
                    break;
                }
            }
            canonical_port.push(cur);
        }

        let mut stateful_instances = Vec::new();
        let mut slot_by_instance = BTreeMap::new();
        for inst in &hierarchy.instances {
            if let Some(st) = &inst.state {
                if !st.ty.is_unit_erased() {
                    let slot = stateful_instances.len();
                    stateful_instances.push(inst.id);
                    slot_by_instance.insert(inst.id, slot);
                }
            }
        }

        let root_inst = &hierarchy.instances[hierarchy.root_id.0];
        let root_inputs: Vec<PortNodeId> = root_inst.inputs.values().copied().collect();
        let root_outputs: Vec<PortNodeId> = root_inst.outputs.values().copied().collect();

        let mut regular_order = Vec::new();
        let mut constructed_at_startup = BTreeSet::new();
        let mut constructive_startups = Vec::new();
        let mut destructive_shutdowns = Vec::new();
        let mut has_any_startup = false;
        let mut has_any_shutdown = false;

        for &rid in &verified.schedule.topological_order {
            let r = &hierarchy.reactions[rid.0];
            let inst = &hierarchy.instances[r.owner.0];
            for tb in &r.decl.triggers {
                match tb.trigger {
                    TriggerRef::Startup => has_any_startup = true,
                    TriggerRef::Shutdown => has_any_shutdown = true,
                    TriggerRef::Port(_) | TriggerRef::Action(_) => {}
                }
            }

            let pure_startup =
                r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup;
            let pure_shutdown =
                r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Shutdown;
            let carrier_changing = r
                .decl
                .state_flow
                .as_ref()
                .is_some_and(|f| f.before != f.after);

            if (pure_startup || pure_shutdown) && carrier_changing {
                let flow = r.decl.state_flow.as_ref().expect("carrier_changing");
                let takes_state_in = !flow.before.is_unit_erased();
                let produces_state_out = !flow.after.is_unit_erased();
                if pure_startup && !takes_state_in && produces_state_out {
                    constructed_at_startup.insert(r.owner);
                }

                let mut num_multi_writer_effect_ins = 0usize;
                let mut effect_root_out_indices = Vec::with_capacity(r.decl.effects.len());
                for eb in &r.decl.effects {
                    let pid = hierarchy
                        .resolve_port_ref(r.owner, &eb.port)
                        .expect("verified effect");
                    let canon = canonical_port[pid.0];
                    let p = &hierarchy.ports[canon.0];
                    let writers = verified
                        .ownership
                        .reaction_writers
                        .get(&canon)
                        .map_or(0, Vec::len);
                    if p.ty.is_unrestricted() && writers >= 2 {
                        num_multi_writer_effect_ins += 1;
                    }
                    let root_out_idx = root_outputs
                        .iter()
                        .position(|&out_pid| canonical_port[out_pid.0] == canon);
                    effect_root_out_indices.push(root_out_idx);
                }

                let mut lc_sched_acts = Vec::with_capacity(r.decl.actions.len());
                for ab in &r.decl.actions {
                    if let Some(&aid) = inst.actions.get(&ab.action) {
                        lc_sched_acts.push(aid);
                    }
                }

                let lc_abi = LifecycleReactionAbi {
                    proc_name: lifecycle_proc_name(pure_startup, rid),
                    state_slot: slot_by_instance.get(&r.owner).copied(),
                    takes_state_in,
                    produces_state_out,
                    num_sources: r.decl.sources.len(),
                    num_multi_writer_effect_ins,
                    effect_root_out_indices,
                    scheduled_actions: lc_sched_acts,
                };
                if pure_startup {
                    constructive_startups.push(lc_abi);
                } else {
                    destructive_shutdowns.push(lc_abi);
                }
            } else {
                regular_order.push(rid);
            }
        }

        let mut trig_acts = BTreeSet::new();
        let mut sched_acts = BTreeSet::new();
        let mut uses_startup_trig = false;
        let mut uses_shutdown_trig = false;

        for &rid in &regular_order {
            let r = &hierarchy.reactions[rid.0];
            let inst = &hierarchy.instances[r.owner.0];
            for tb in &r.decl.triggers {
                match &tb.trigger {
                    TriggerRef::Action(aname) => {
                        if let Some(&aid) = inst.actions.get(aname) {
                            trig_acts.insert(aid);
                        }
                    }
                    TriggerRef::Startup => uses_startup_trig = true,
                    TriggerRef::Shutdown => uses_shutdown_trig = true,
                    TriggerRef::Port(_) => {}
                }
            }
            for ab in &r.decl.actions {
                if let Some(&aid) = inst.actions.get(&ab.action) {
                    if hierarchy.actions[aid.0].decl.origin == ActionOrigin::Logical {
                        sched_acts.insert(aid);
                    }
                }
            }
        }

        Self {
            step_proc_name,
            stateful_instances,
            constructed_at_startup,
            constructive_startups,
            destructive_shutdowns,
            uses_startup_trig,
            uses_shutdown_trig,
            has_any_startup,
            has_any_shutdown,
            triggered_actions: trig_acts.into_iter().collect(),
            scheduled_actions: sched_acts.into_iter().collect(),
            root_inputs,
            root_outputs,
        }
    }
}

/// Deterministic superdense multi-tag reactor execution driver uniting
/// [`VerifiedReactorModule`], [`EventQueue<RtVal>`], persistent reactor states,
/// capability-safe host FFI, bounded `physical action` ingress, and
/// `laminar_lpvm` evaluation (`specs/002` & `specs/007`).
#[derive(Clone, Debug)]
pub struct ReactorSim<'a> {
    artifact: &'a CompiledArtifact,
    verified: &'a VerifiedReactorModule,
    abi: StepTagAbi,
    event_queue: EventQueue<RtVal>,
    state_slots: Vec<Option<RtVal>>,
    cached_state: Vec<RtVal>,
    exec_state: ExecState,
    last_tag: Option<Tag>,
    step_budget_per_tag: usize,
    max_tag_steps: usize,
    threads: usize,
    next_resource_id: u64,
}

impl<'a> ReactorSim<'a> {
    /// Creates a new deterministic [`ReactorSim`] initialized with `initial_state`.
    pub fn new(
        artifact: &'a CompiledArtifact,
        initial_state: Vec<RtVal>,
        step_budget_per_tag: usize,
    ) -> Result<Self, ReactorSimError> {
        let verified = artifact
            .verified_reactors
            .as_ref()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let step_name = artifact
            .step_proc_name
            .clone()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let abi = StepTagAbi::from_verified(verified, step_name);

        let n_total = abi.stateful_instances.len();
        let pre_init_indices: Vec<usize> = abi
            .stateful_instances
            .iter()
            .enumerate()
            .filter_map(|(idx, iid)| (!abi.constructed_at_startup.contains(iid)).then_some(idx))
            .collect();

        let mut state_slots: Vec<Option<RtVal>> = vec![None; n_total];
        if initial_state.len() == pre_init_indices.len() {
            for (slot_idx, val) in pre_init_indices.into_iter().zip(initial_state) {
                state_slots[slot_idx] = Some(val);
            }
        } else if !abi.constructed_at_startup.is_empty() && initial_state.len() == n_total {
            for (slot_idx, val) in initial_state.into_iter().enumerate() {
                let iid = abi.stateful_instances[slot_idx];
                if abi.constructed_at_startup.contains(&iid)
                    && extract_capabilities(&val).is_empty()
                {
                    state_slots[slot_idx] = None;
                } else {
                    state_slots[slot_idx] = Some(val);
                }
            }
        } else {
            return Err(ReactorSimError::StateArityMismatch {
                expected: pre_init_indices.len(),
                actual: initial_state.len(),
            });
        }

        let mut exec_state = ExecState::new(step_budget_per_tag);
        let mut next_resource_id = 1u64;
        for val in state_slots.iter().flatten() {
            observe_max_id(val, &mut next_resource_id);
            register_sequential_caps_if_needed(val, &mut exec_state);
        }

        let cached_state = state_slots.iter().flatten().cloned().collect();

        Ok(Self {
            artifact,
            verified,
            abi,
            event_queue: EventQueue::from_hierarchy(&verified.hierarchy),
            state_slots,
            cached_state,
            exec_state,
            last_tag: None,
            step_budget_per_tag,
            max_tag_steps: DEFAULT_MAX_TAG_STEPS,
            threads: DEFAULT_SCHEDULER_THREADS,
            next_resource_id,
        })
    }

    /// Creates a [`ReactorSim`] initializing all default-initialized unrestricted
    /// states (`Int` -> `0`, `Bool` -> `false`, `!Bytes` -> empty `!Bytes`) automatically,
    /// while leaving `1 / S_r` constructive `startup` states to be initialized at
    /// `Tag::ORIGIN = (0, 0)`.
    pub fn with_default_states(
        artifact: &'a CompiledArtifact,
        step_budget_per_tag: usize,
    ) -> Result<Self, ReactorSimError> {
        let verified = artifact
            .verified_reactors
            .as_ref()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let step_name = artifact
            .step_proc_name
            .clone()
            .ok_or(ReactorSimError::MissingReactorArtifact)?;
        let abi = StepTagAbi::from_verified(verified, step_name);

        let mut defaults = Vec::new();
        for inst in &verified.hierarchy.instances {
            if let Some(st) = &inst.state {
                if !st.ty.is_unit_erased()
                    && st.has_default_init
                    && !abi.constructed_at_startup.contains(&inst.id)
                {
                    match &st.ty {
                        PlainType::Scalar(ScalarType::Int) => defaults.push(RtVal::Int(0)),
                        PlainType::Scalar(ScalarType::Bool) => defaults.push(RtVal::Bool(false)),
                        PlainType::Shared(inner)
                            if matches!(inner.as_ref(), PlainType::Resource(r) if r == "Bytes") =>
                        {
                            defaults.push(RtVal::shared_bytes(Vec::new()));
                        }
                        _ => {}
                    }
                }
            }
        }
        Self::new(artifact, defaults, step_budget_per_tag)
    }

    /// Overrides the maximum number of superdense tag steps allowed per
    /// [`Self::run_timed`], [`Self::run_until_quiescent`], or
    /// [`Self::shutdown_and_finalize`] call (`T03` Zeno microstep bound).
    pub fn with_max_tag_steps(mut self, max_tag_steps: usize) -> Self {
        self.max_tag_steps = max_tag_steps;
        self
    }

    /// Configures the worker thread count (`1..=MAX_SCHEDULER_THREADS`) for tag execution
    /// (`specs/013-parallel-reactor-scheduler.md` §5.1).
    ///
    /// - `1` (default): single-threaded `step_tag_<root>` fast path (`0` OS threads spawned).
    /// - `2..=256`: `std::thread::scope` multi-worker tag scheduler over `γ_N` chain masks.
    pub fn with_threads(mut self, threads: usize) -> Result<Self, ReactorSimError> {
        if threads == 0 || threads > MAX_SCHEDULER_THREADS {
            return Err(ReactorSimError::InvalidThreadCount {
                requested: threads,
                max_supported: MAX_SCHEDULER_THREADS,
            });
        }
        self.threads = threads;
        Ok(self)
    }

    /// Returns the configured worker thread count (`1..=MAX_SCHEDULER_THREADS`).
    pub const fn threads(&self) -> usize {
        self.threads
    }

    /// Validates `host` against `artifact.extern_sigs` (`specs/007-host-ffi.md` §2.1).
    pub fn validate_host(&self, host: &HostRegistry) -> Result<(), Vec<Diagnostic>> {
        validate_host_bindings(self.artifact, host)
    }

    /// Runs Stage-5.5 parallel host safety and effect-race checks (`E-FFI-NOT-THREAD-SAFE`,
    /// `E-FFI-PARALLEL-EFFECT-RACE`) and builds an immutable `Send + Sync` [`ParallelHostView`]
    /// (`specs/013-parallel-reactor-scheduler.md` §3.2).
    pub fn validate_parallel_host(
        &self,
        host: &HostRegistry,
    ) -> Result<ParallelHostView, Vec<Diagnostic>> {
        validate_parallel_host_bindings(self.artifact, host)
    }

    /// Mints a fresh tracked linear `Buf` capability in this simulator's [`ExecState`]
    /// for external host / `physical action` ingress (`specs/007-host-ffi.md` §4).
    pub fn alloc_host_buf(&mut self, data: impl Into<Vec<i64>>) -> RtVal {
        let val = self.exec_state.alloc_host_buf(data);
        observe_max_id(&val, &mut self.next_resource_id);
        val
    }

    /// Mints a fresh tracked linear `Handle` capability in this simulator's [`ExecState`]
    /// for external host / `physical action` ingress (`specs/007-host-ffi.md` §4).
    pub fn alloc_host_handle(&mut self, label: impl Into<String>) -> RtVal {
        let val = self.exec_state.alloc_host_handle(label);
        observe_max_id(&val, &mut self.next_resource_id);
        val
    }

    /// Explicitly finalizes all linear capabilities nested in `val` (`Buf` -> `freed_bufs`,
    /// `Handle` -> `closed_handles`, `Receipt` -> consumed), e.g., when reclaiming a
    /// rejected [`PushOutcome::Full`] or [`PushOutcome::Closed`] payload on the host.
    pub fn finalize_host_value(&mut self, val: &RtVal) -> Result<(), EvalError> {
        self.exec_state.finalize_value_capabilities(val)
    }

    /// Returns `true` iff physical action ingress has been sealed for `shutdown`.
    pub const fn is_closed(&self) -> bool {
        self.event_queue.is_closed()
    }

    /// Returns `true` iff any reaction in the hierarchy triggers on `startup`.
    pub const fn has_any_startup(&self) -> bool {
        self.abi.has_any_startup
    }

    /// Returns `true` iff any reaction in the hierarchy triggers on `shutdown`.
    pub const fn has_any_shutdown(&self) -> bool {
        self.abi.has_any_shutdown
    }

    /// Returns a cumulative [`ExecTrace`] snapshot across all tags and host allocations
    /// executed so far on this simulator.
    pub fn trace_snapshot(&self) -> ExecTrace {
        self.exec_state.trace_snapshot()
    }

    /// Returns a slice of the currently live persistent reactor states.
    pub fn state(&self) -> &[RtVal] {
        &self.cached_state
    }

    /// Returns the most recently executed superdense [`Tag`], if any.
    pub const fn last_tag(&self) -> Option<Tag> {
        self.last_tag
    }

    /// Returns a shared reference to the superdense [`EventQueue`].
    pub const fn event_queue(&self) -> &EventQueue<RtVal> {
        &self.event_queue
    }

    /// Pushes an external host `payload` onto bounded `physical action` `action`
    /// with monotonic superdense clamping (`t_phys` -> `g_floor`) and lossless
    /// [`PushOutcome`] backpressure (`specs/007-host-ffi.md` §4.1–§4.2).
    pub fn try_push_physical(
        &mut self,
        action: &str,
        t_phys: u64,
        payload: RtVal,
    ) -> Result<PushOutcome<RtVal>, IngressError<RtVal>> {
        // 1. Resolve `action` in `verified.hierarchy` (exact `qualified_name` or root `decl.name`).
        let root_id = self.verified.hierarchy.root_id;
        let Some(act_inst) = self.verified.hierarchy.actions.iter().find(|a| {
            a.qualified_name == action || (a.owner == root_id && a.decl.name == action)
        }) else {
            return Err(IngressError::new(
                IngressErrorKind::UnknownAction {
                    action: action.to_string(),
                },
                payload,
            ));
        };

        // 2. Verify `ActionOrigin::Physical` (`NEG-03` B).
        if act_inst.decl.origin != ActionOrigin::Physical {
            return Err(IngressError::new(
                IngressErrorKind::LogicalActionNotPushable {
                    action: action.to_string(),
                },
                payload,
            ));
        }

        // 3. Verify ground payload type agreement.
        let type_ok = if act_inst.decl.payload_ty.is_unit_erased() {
            extract_capabilities(&payload).is_empty()
                && matches!(
                    payload,
                    RtVal::Inr(None) | RtVal::Inl(None) | RtVal::Int(0)
                )
        } else {
            val_matches_type(&payload, &act_inst.decl.payload_ty)
        };
        if !type_ok {
            return Err(IngressError::new(
                IngressErrorKind::PayloadTypeMismatch {
                    action: action.to_string(),
                    expected: act_inst.decl.payload_ty.clone(),
                },
                payload,
            ));
        }

        // 4. Verify unit capability multiplicity within `payload` and disjointness
        //    from capabilities currently held in `state_slots`, `event_queue`, or finalized sets.
        let payload_caps = extract_capabilities(&payload);
        if !payload_caps.is_empty() {
            let mut seen_in_payload = BTreeSet::new();
            for &(_res, id) in &payload_caps {
                if !seen_in_payload.insert(id) {
                    return Err(IngressError::new(
                        IngressErrorKind::AliasedCapability { id },
                        payload,
                    ));
                }
            }

            let mut forbidden_ids = BTreeSet::new();
            for st_val in self.state_slots.iter().flatten() {
                for (_res, id) in extract_capabilities(st_val) {
                    forbidden_ids.insert(id);
                }
            }
            self.collect_queued_cap_ids(&mut forbidden_ids);

            let snap = self.exec_state.trace_snapshot();
            forbidden_ids.extend(snap.frozen_bufs);
            forbidden_ids.extend(snap.freed_bufs);
            forbidden_ids.extend(snap.closed_handles);

            for &(_res, id) in &payload_caps {
                if forbidden_ids.contains(&id) {
                    return Err(IngressError::new(
                        IngressErrorKind::AliasedCapability { id },
                        payload,
                    ));
                }
            }
        }

        // 5 & 6. Monotonic floor clamping (`Tag::ORIGIN` reserved when `has_startup && last_tag.is_none()`)
        //        and bounded `EventQueue::push_physical` insertion.
        observe_max_id(&payload, &mut self.next_resource_id);
        let stamped = clamp_physical_floor(t_phys, self.last_tag, self.has_any_startup());
        let qualified_name = act_inst.qualified_name.clone();
        let outcome = self
            .event_queue
            .push_physical(&qualified_name, stamped, payload);
        if matches!(outcome, PushOutcome::Scheduled(_)) {
            // Ensure sequentially constructed external `RtVal::buf(1, ..)` values are tracked in `exec_state`.
            let mut q_clone = self.event_queue.clone();
            for (t, a, v) in q_clone.drain_for_shutdown() {
                if a == qualified_name && t >= stamped {
                    register_sequential_caps_if_needed(&v, &mut self.exec_state);
                }
            }
        }
        Ok(outcome)
    }

    /// Steps the next pending superdense tag with capability-safe `host` bindings
    /// (`specs/007-host-ffi.md` §4.2):
    /// - Executes `Tag::ORIGIN = (0, 0)` first whenever `has_startup && last_tag.is_none()`,
    /// - Otherwise pops and executes the earliest pending tag in `EventQueue`, returning
    ///   `Ok(None)` when the queue is quiescent.
    pub fn step_next(
        &mut self,
        host: &mut HostRegistry,
    ) -> Result<Option<TagStepRecord>, ReactorSimError> {
        if self.threads >= 2 {
            validate_parallel_host_bindings(self.artifact, host)
                .map_err(|diagnostics| ReactorSimError::ParallelHostRejected { diagnostics })?;
        }
        if self.has_any_startup() && self.last_tag.is_none() {
            let simultaneous = if self.event_queue.peek_next_tag() == Some(Tag::ORIGIN) {
                self.event_queue
                    .pop_next_tag()
                    .map(|(_, m)| m)
                    .unwrap_or_default()
            } else {
                BTreeMap::new()
            };
            let rec = self.execute_single_tag_inner(
                Tag::ORIGIN,
                None,
                simultaneous,
                Some(host),
                false,
            )?;
            return Ok(Some(rec));
        }

        let Some((q_tag, popped)) = self.event_queue.pop_next_tag() else {
            return Ok(None);
        };
        let rec = self.execute_single_tag_inner(q_tag, None, popped, Some(host), false)?;
        Ok(Some(rec))
    }

    /// Steps [`Self::step_next`] until `EventQueue` reaches quiescence, bounded
    /// by `max_tag_steps` (`T03`).
    pub fn run_until_quiescent(
        &mut self,
        host: &mut HostRegistry,
    ) -> Result<ReactorSimTrace, ReactorSimError> {
        if self.threads >= 2 {
            validate_parallel_host_bindings(self.artifact, host)
                .map_err(|diagnostics| ReactorSimError::ParallelHostRejected { diagnostics })?;
        }
        let mut steps = Vec::new();
        while (self.has_any_startup() && self.last_tag.is_none()) || !self.event_queue.is_empty() {
            if steps.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }
            let rec = self.step_next(host)?.expect("checked pending step");
            steps.push(rec);
        }
        Ok(ReactorSimTrace {
            steps,
            final_state: self.cached_state.clone(),
        })
    }

    /// Executes the 4-step deterministic `shutdown` protocol (`specs/007-host-ffi.md` §4.3, `OQ-002-1`):
    /// 1. Seals physical ingress (`is_closed = true`),
    /// 2. Completes `(0, 0)` `startup` if unstarted (and drains `EventQueue` if `DrainToQuiescence`),
    /// 3. Runs terminal `shutdown` reactions (including destructive `S_r / 1` state cleanup) at `g_end`,
    /// 4. Drains all remaining queued events via `EventQueue::drain_for_shutdown()` and finalizes
    ///    every linear capability deterministically.
    pub fn shutdown_and_finalize(
        &mut self,
        mode: ShutdownMode,
        host: &mut HostRegistry,
    ) -> Result<ShutdownReport, ReactorSimError> {
        if self.threads >= 2 {
            validate_parallel_host_bindings(self.artifact, host)
                .map_err(|diagnostics| ReactorSimError::ParallelHostRejected { diagnostics })?;
        }
        // Step 1: Seal ingress.
        self.event_queue.close();

        let mut steps_executed = Vec::new();

        // Step 2a: Ensure `(0, 0)` `startup` has constructed any `1 / S_r` state prior to `S_r / 1` teardown.
        if self.has_any_startup() && self.last_tag.is_none() {
            if steps_executed.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }
            if let Some(rec) = self.step_next(host)? {
                steps_executed.push(rec);
            }
        }

        // Step 2b: In `DrainToQuiescence`, step remaining queued events up to `max_tag_steps`.
        if mode == ShutdownMode::DrainToQuiescence {
            while !self.event_queue.is_empty() {
                if steps_executed.len() >= self.max_tag_steps {
                    return Err(ReactorSimError::TagBudgetExceeded {
                        max_tag_steps: self.max_tag_steps,
                    });
                }
                if let Some(rec) = self.step_next(host)? {
                    steps_executed.push(rec);
                }
            }
        }

        // Step 3: Terminal `shutdown` reaction step at `g_end`.
        let shutdown_tag = if self.has_any_shutdown() {
            let g_end = match self.last_tag {
                None => Tag::ORIGIN,
                Some(prev) => Tag::new(prev.t, prev.m.saturating_add(1)),
            };
            let rec = self.execute_shutdown_tag(g_end, host)?;
            steps_executed.push(rec);
            Some(g_end)
        } else {
            None
        };

        // Step 4: Deterministic `EventQueue::drain_for_shutdown()` capability finalization.
        let drained = self.event_queue.drain_for_shutdown();
        let drained_events = drained.len();
        let err_tag = shutdown_tag.or(self.last_tag).unwrap_or(Tag::ORIGIN);
        for (_tag, _act, payload) in &drained {
            self.exec_state
                .finalize_value_capabilities(payload)
                .map_err(|source| ReactorSimError::Eval {
                    tag: err_tag,
                    source,
                })?;
        }

        let final_snap = self.exec_state.trace_snapshot();
        Ok(ShutdownReport {
            shutdown_tag,
            steps_executed,
            drained_events,
            freed_bufs: final_snap.freed_bufs,
            closed_handles: final_snap.closed_handles,
        })
    }

    /// Seals ingress, executes `(0, 0)` `startup` if needed and terminal `shutdown`
    /// reactions at `g_end`, and returns unexecuted `(Tag, action, RtVal)` queue
    /// entries directly to the caller for manual reclamation (`specs/007-host-ffi.md` §4.3).
    pub fn shutdown_returning_pending(
        &mut self,
        host: &mut HostRegistry,
    ) -> Result<(Option<Tag>, Vec<PendingQueueEntry>), ReactorSimError> {
        if self.threads >= 2 {
            validate_parallel_host_bindings(self.artifact, host)
                .map_err(|diagnostics| ReactorSimError::ParallelHostRejected { diagnostics })?;
        }
        self.event_queue.close();
        if self.has_any_startup() && self.last_tag.is_none() {
            let _ = self.step_next(host)?;
        }
        let shutdown_tag = if self.has_any_shutdown() {
            let g_end = match self.last_tag {
                None => Tag::ORIGIN,
                Some(prev) => Tag::new(prev.t, prev.m.saturating_add(1)),
            };
            let _ = self.execute_shutdown_tag(g_end, host)?;
            Some(g_end)
        } else {
            None
        };
        Ok((shutdown_tag, self.event_queue.drain_for_shutdown()))
    }

    /// Executes a timed sequence of external input stimuli `(Tag, Vec<RtVal>)`,
    /// interleaving any earlier or simultaneous queued action tags in strict
    /// lexicographic `(t, m)` superdense order.
    pub fn run_timed(
        &mut self,
        stimuli: Vec<(Tag, Vec<RtVal>)>,
    ) -> Result<ReactorSimTrace, ReactorSimError> {
        self.run_timed_internal(stimuli, None)
    }

    /// Host-enabled counterpart to [`Self::run_timed`], supplying `host` callbacks
    /// to all `extern proc` calls across reactions.
    pub fn run_timed_with_host(
        &mut self,
        stimuli: Vec<(Tag, Vec<RtVal>)>,
        host: &mut HostRegistry,
    ) -> Result<ReactorSimTrace, ReactorSimError> {
        self.run_timed_internal(stimuli, Some(host))
    }

    fn run_timed_internal(
        &mut self,
        stimuli: Vec<(Tag, Vec<RtVal>)>,
        mut host: Option<&mut HostRegistry>,
    ) -> Result<ReactorSimTrace, ReactorSimError> {
        if self.threads >= 2 {
            if let Some(h) = host.as_deref() {
                validate_parallel_host_bindings(self.artifact, h).map_err(|diagnostics| {
                    ReactorSimError::ParallelHostRejected { diagnostics }
                })?;
            }
        }

        let mut check_prev = self.last_tag;
        for (tag, _) in &stimuli {
            if let Some(prev) = check_prev {
                if *tag <= prev {
                    return Err(ReactorSimError::NonMonotonicTag {
                        previous: prev,
                        attempted: *tag,
                    });
                }
            }
            check_prev = Some(*tag);
        }

        let mut steps = Vec::with_capacity(stimuli.len());

        for (ext_tag, ext_inputs) in stimuli {
            // If `startup` exists and `ext_tag > Tag::ORIGIN`, run `Tag::ORIGIN = (0, 0)` first.
            if self.has_any_startup() && self.last_tag.is_none() && ext_tag > Tag::ORIGIN {
                if steps.len() >= self.max_tag_steps {
                    return Err(ReactorSimError::TagBudgetExceeded {
                        max_tag_steps: self.max_tag_steps,
                    });
                }
                let origin_popped = if self.event_queue.peek_next_tag() == Some(Tag::ORIGIN) {
                    self.event_queue
                        .pop_next_tag()
                        .map(|(_, m)| m)
                        .unwrap_or_default()
                } else {
                    BTreeMap::new()
                };
                let rec = self.execute_single_tag_inner(
                    Tag::ORIGIN,
                    None,
                    origin_popped,
                    host.as_deref_mut(),
                    false,
                )?;
                steps.push(rec);
            }

            // Drain any pending queued actions strictly earlier than `ext_tag`.
            while let Some(q_tag) = self.event_queue.peek_next_tag() {
                if q_tag >= ext_tag {
                    break;
                }
                if steps.len() >= self.max_tag_steps {
                    return Err(ReactorSimError::TagBudgetExceeded {
                        max_tag_steps: self.max_tag_steps,
                    });
                }
                let (_, popped) = self.event_queue.pop_next_tag().expect("peeked Some");
                let rec =
                    self.execute_single_tag_inner(q_tag, None, popped, host.as_deref_mut(), false)?;
                steps.push(rec);
            }

            if steps.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }

            let simultaneous_actions = if self.event_queue.peek_next_tag() == Some(ext_tag) {
                self.event_queue
                    .pop_next_tag()
                    .map(|(_, m)| m)
                    .unwrap_or_default()
            } else {
                BTreeMap::new()
            };

            let rec = self.execute_single_tag_inner(
                ext_tag,
                Some(ext_inputs),
                simultaneous_actions,
                host.as_deref_mut(),
                false,
            )?;
            steps.push(rec);
        }

        // Drain any remaining future queued action events.
        while let Some((q_tag, popped)) = self.event_queue.pop_next_tag() {
            if steps.len() >= self.max_tag_steps {
                return Err(ReactorSimError::TagBudgetExceeded {
                    max_tag_steps: self.max_tag_steps,
                });
            }
            let rec =
                self.execute_single_tag_inner(q_tag, None, popped, host.as_deref_mut(), false)?;
            steps.push(rec);
        }

        Ok(ReactorSimTrace {
            steps,
            final_state: self.cached_state.clone(),
        })
    }

    /// Executes a single external stimulus step at `tag` directly when no earlier
    /// event is pending.
    pub fn step_tag(
        &mut self,
        tag: Tag,
        ext_inputs: Vec<RtVal>,
    ) -> Result<TagStepRecord, ReactorSimError> {
        let simultaneous = if self.event_queue.peek_next_tag() == Some(tag) {
            self.event_queue
                .pop_next_tag()
                .map(|(_, m)| m)
                .unwrap_or_default()
        } else {
            BTreeMap::new()
        };
        self.execute_single_tag_inner(tag, Some(ext_inputs), simultaneous, None, false)
    }

    fn execute_single_tag_inner(
        &mut self,
        tag: Tag,
        ext_inputs: Option<Vec<RtVal>>,
        mut popped_actions: BTreeMap<String, RtVal>,
        mut host: Option<&mut HostRegistry>,
        is_shutdown_step: bool,
    ) -> Result<TagStepRecord, ReactorSimError> {
        if let Some(prev) = self.last_tag {
            if tag <= prev {
                return Err(ReactorSimError::NonMonotonicTag {
                    previous: prev,
                    attempted: tag,
                });
            }
        }

        let normalized_ports = self.normalize_root_inputs(tag, ext_inputs)?;
        let parallel_host_view = if self.threads >= 2 {
            match host.as_deref() {
                Some(h) => Some(validate_parallel_host_bindings(self.artifact, h).map_err(
                    |diagnostics| ReactorSimError::ParallelHostRejected { diagnostics },
                )?),
                None => None,
            }
        } else {
            None
        };
        let pre_snap = self.exec_state.trace_snapshot();
        self.exec_state.reset_step_window(self.step_budget_per_tag);

        let is_origin = self.last_tag.is_none() && tag == Tag::ORIGIN;
        let mut startup_root_outs: Vec<Option<RtVal>> = vec![None; self.abi.root_outputs.len()];

        // If at `(0, 0)` before any tag has run, execute constructive `1 / S_r` `startup` reactions first.
        if is_origin && !self.abi.constructive_startups.is_empty() {
            let startups = self.abi.constructive_startups.clone();
            for lc in &startups {
                self.run_lifecycle_reaction(
                    tag,
                    lc,
                    host.as_deref_mut(),
                    &mut startup_root_outs,
                )?;
            }
        }

        // Verify all stateful slots are now populated before executing regular reactions.
        let mut current_states = Vec::with_capacity(self.state_slots.len());
        for slot in &self.state_slots {
            match slot {
                Some(v) => current_states.push(v.clone()),
                None => {
                    let actual = self.state_slots.iter().filter(|s| s.is_some()).count();
                    return Err(ReactorSimError::StateArityMismatch {
                        expected: self.state_slots.len(),
                        actual,
                    });
                }
            }
        }

        let startup_val = if is_origin && !is_shutdown_step {
            port_present_unit()
        } else {
            port_absent()
        };
        let shutdown_val = if is_shutdown_step {
            port_present_unit()
        } else {
            port_absent()
        };

        let mut action_trigger_vals = Vec::with_capacity(self.abi.triggered_actions.len());
        for &aid in &self.abi.triggered_actions {
            let act_inst = &self.verified.hierarchy.actions[aid.0];
            if let Some(payload) = popped_actions.remove(&act_inst.qualified_name) {
                if act_inst.decl.payload_ty.is_unit_erased() {
                    action_trigger_vals.push(port_present_unit());
                } else {
                    action_trigger_vals.push(port_present(payload));
                }
            } else {
                action_trigger_vals.push(port_absent());
            }
        }

        let (next_state, sched_lists, mut root_outputs, exec_trace) = if self.threads >= 2 {
            let plan = self
                .artifact
                .parallel_plan
                .as_ref()
                .ok_or(ReactorSimError::MissingReactorArtifact)?;
            let contract_mode = effective_artifact_contract_mode(self.artifact, host.as_deref());
            self.execute_regular_tag_parallel(
                tag,
                plan,
                current_states,
                startup_val,
                shutdown_val,
                action_trigger_vals,
                normalized_ports,
                parallel_host_view,
                contract_mode,
                &pre_snap,
            )?
        } else {
            let mut args = Vec::new();
            args.extend(current_states);

            if self.abi.uses_startup_trig {
                args.push(startup_val);
            }
            if self.abi.uses_shutdown_trig {
                args.push(shutdown_val);
            }

            args.extend(action_trigger_vals);

            for _ in &self.abi.scheduled_actions {
                args.push(RtVal::List(Vec::new()));
            }

            args.extend(normalized_ports);

            for a in &args {
                observe_max_id(a, &mut self.next_resource_id);
                register_sequential_caps_if_needed(a, &mut self.exec_state);
            }

            let use_legacy_eval = host.is_none() && has_untracked_caps(&args, &self.exec_state);

            let (mut outputs, exec_trace) = if use_legacy_eval {
                let mut entry_ids = BTreeSet::new();
                for a in &args {
                    collect_resource_ids(a, &mut entry_ids);
                }
                let (mut outs, trace) = eval_proc(
                    &self.artifact.lpvm,
                    &self.abi.step_proc_name,
                    args,
                    self.step_budget_per_tag,
                )
                .map_err(|source| ReactorSimError::Eval { tag, source })?;
                let mut queued_ids = BTreeSet::new();
                self.collect_queued_cap_ids(&mut queued_ids);
                if !queued_ids.is_empty() {
                    for out_val in &mut outs {
                        retag_colliding_fresh_ids(
                            out_val,
                            &entry_ids,
                            &queued_ids,
                            &mut self.next_resource_id,
                        );
                    }
                }
                (outs, trace)
            } else {
                let mode = effective_artifact_contract_mode(self.artifact, host.as_deref());
                let outs = eval_proc_in_state_with_contracts(
                    &self.artifact.lpvm,
                    &self.abi.step_proc_name,
                    args,
                    &mut self.exec_state,
                    host,
                    &self.artifact.extern_contracts,
                    mode,
                )
                .map_err(|source| ReactorSimError::Eval { tag, source })?;
                let post_snap = self.exec_state.trace_snapshot();
                let trace = build_per_tag_trace(&pre_snap, &post_snap, &outs);
                (outs, trace)
            };

            for out_val in &outputs {
                observe_max_id(out_val, &mut self.next_resource_id);
            }

            let n_state = self.abi.stateful_instances.len();
            let n_sched = self.abi.scheduled_actions.len();
            let n_out_ports = self.abi.root_outputs.len();
            debug_assert_eq!(outputs.len(), n_state + n_sched + n_out_ports);

            let mut out_iter = outputs.drain(..);
            let next_state: Vec<RtVal> = out_iter.by_ref().take(n_state).collect();
            let sched_lists: Vec<RtVal> = out_iter.by_ref().take(n_sched).collect();
            let root_outputs: Vec<RtVal> = out_iter.collect();
            (next_state, sched_lists, root_outputs, exec_trace)
        };

        for (idx, opt_st_out) in startup_root_outs.into_iter().enumerate() {
            if let Some(val) = opt_st_out {
                if matches!(root_outputs.get(idx), Some(RtVal::Inl(None))) {
                    root_outputs[idx] = val;
                }
            }
        }

        let sched_actions = self.abi.scheduled_actions.clone();
        self.enqueue_scheduled_lists(tag, &sched_actions, sched_lists)?;

        for (slot, val) in self.state_slots.iter_mut().zip(next_state.iter().cloned()) {
            *slot = Some(val);
        }
        self.cached_state = next_state.clone();
        self.last_tag = Some(tag);

        Ok(TagStepRecord {
            tag,
            state_after: next_state,
            root_outputs,
            exec_trace,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_regular_tag_parallel(
        &mut self,
        tag: Tag,
        plan: &ParallelTagPlan,
        current_states: Vec<RtVal>,
        startup_val: RtVal,
        shutdown_val: RtVal,
        action_trigger_vals: Vec<RtVal>,
        normalized_ports: Vec<RtVal>,
        parallel_host: Option<ParallelHostView>,
        contract_mode: ContractCheckMode,
        pre_snap: &ExecTrace,
    ) -> Result<ParallelTagOutputs, ReactorSimError> {
        let k = plan.reactions.len();

        // Ensure canonical IDs minted at commit stay strictly above all entry and queued IDs.
        for v in current_states
            .iter()
            .chain(action_trigger_vals.iter())
            .chain(normalized_ports.iter())
        {
            observe_max_id(v, &mut self.next_resource_id);
            register_sequential_caps_if_needed(v, &mut self.exec_state);
            self.exec_state.observe_rtval_ids(v);
        }
        let mut queued_ids = BTreeSet::new();
        self.collect_queued_cap_ids(&mut queued_ids);
        for &qid in &queued_ids {
            self.exec_state.observe_canonical_id(qid);
        }
        if self.next_resource_id > 1 {
            self.exec_state
                .observe_canonical_id(self.next_resource_id - 1);
        }

        let mut port_values: Vec<Option<RtVal>> =
            vec![Some(port_absent()); self.verified.hierarchy.ports.len()];
        for (&root_in_pid, val) in self.abi.root_inputs.iter().zip(normalized_ports) {
            let canon = plan.canonical_port[root_in_pid.0];
            port_values[canon.0] = Some(val);
        }

        let masks = StratifiedPendingMasks::new(
            plan.max_level,
            plan.reactions.iter().map(|r| (r.level, r.chain_id)),
        );
        let mut status = vec![SlotStatus::Pending; k];
        let mut ready_queue: BinaryHeap<Reverse<usize>> = BinaryHeap::new();
        for r in &plan.reactions {
            if masks.can_run(r.level, r.anc_mask_strict) {
                status[r.topo_rank] = SlotStatus::Queued;
                ready_queue.push(Reverse(r.topo_rank));
            }
        }

        let dispatch_state = TagDispatchState {
            masks,
            status,
            ready_queue,
            active_workers: 0,
            earliest_fault_rank: k,
            port_values,
            action_trigger_values: action_trigger_vals.into_iter().map(Some).collect(),
            state_slots: current_states.into_iter().map(Some).collect(),
            actq_slots: vec![Some(RtVal::List(Vec::new())); self.abi.scheduled_actions.len()],
            outcomes: (0..k).map(|_| None).collect(),
        };

        let effective_workers = self
            .threads
            .min(plan.num_chains.max(1) as usize)
            .min(k.max(1));

        let state_mu = Mutex::new(dispatch_state);
        let cv = Condvar::new();
        let step_budget = self.step_budget_per_tag;
        let extern_contracts = &self.artifact.extern_contracts;
        let parallel_host_ref = parallel_host.as_ref();
        let startup_ref = &startup_val;
        let shutdown_ref = &shutdown_val;

        if k > 0 {
            if effective_workers <= 1 {
                parallel_worker_loop(
                    &state_mu,
                    &cv,
                    plan,
                    startup_ref,
                    shutdown_ref,
                    step_budget,
                    parallel_host_ref,
                    extern_contracts,
                    contract_mode,
                );
            } else {
                std::thread::scope(|scope| {
                    for _ in 0..effective_workers {
                        scope.spawn(|| {
                            parallel_worker_loop(
                                &state_mu,
                                &cv,
                                plan,
                                startup_ref,
                                shutdown_ref,
                                step_budget,
                                parallel_host_ref,
                                extern_contracts,
                                contract_mode,
                            );
                        });
                    }
                });
            }
        }

        let mut st = state_mu.into_inner().expect("unpoisoned dispatch mutex");

        // Downward-closed canonical fault precedence & cumulative step-budget check (`specs/013` §4.3).
        let mut acc_steps = self.exec_state.steps();
        for rank in 0..k {
            match st.outcomes[rank].as_ref() {
                Some(ReactionExecOutcome::Err { error, steps }) => {
                    if acc_steps + steps > self.step_budget_per_tag
                        && !matches!(error, EvalError::StepBudgetExceeded { .. })
                    {
                        return Err(ReactorSimError::Eval {
                            tag,
                            source: EvalError::StepBudgetExceeded {
                                budget: self.step_budget_per_tag,
                            },
                        });
                    }
                    return Err(ReactorSimError::Eval {
                        tag,
                        source: error.clone(),
                    });
                }
                Some(ReactionExecOutcome::Ok { delta }) => {
                    acc_steps += delta.steps;
                    if acc_steps > self.step_budget_per_tag {
                        return Err(ReactorSimError::Eval {
                            tag,
                            source: EvalError::StepBudgetExceeded {
                                budget: self.step_budget_per_tag,
                            },
                        });
                    }
                }
                Some(ReactionExecOutcome::Skipped) | None => {}
            }
        }

        // Canonical tag-commit ID remapping in strict `regular_order` (`specs/013` §4.1).
        let mut remap: BTreeMap<u64, u64> = BTreeMap::new();
        for outcome in &st.outcomes {
            if let Some(ReactionExecOutcome::Ok { delta }) = outcome {
                self.exec_state
                    .allocate_canonical_ids_for_delta(delta, &mut remap);
            }
        }
        for outcome in std::mem::take(&mut st.outcomes) {
            if let Some(ReactionExecOutcome::Ok { delta }) = outcome {
                self.exec_state.apply_remapped_delta(delta, &remap);
            }
        }

        let mut next_state: Vec<RtVal> = st
            .state_slots
            .into_iter()
            .map(|s| s.expect("post-tag state slot"))
            .collect();
        let mut sched_lists: Vec<RtVal> = st
            .actq_slots
            .into_iter()
            .map(|s| s.expect("post-tag actq slot"))
            .collect();
        let mut root_outputs: Vec<RtVal> = Vec::with_capacity(self.abi.root_outputs.len());
        for &out_pid in &self.abi.root_outputs {
            let canon = plan.canonical_port[out_pid.0];
            let val = if self.verified.hierarchy.ports[canon.0].ty.is_linear() {
                st.port_values[canon.0]
                    .take()
                    .unwrap_or_else(port_absent)
            } else {
                st.port_values[canon.0]
                    .clone()
                    .unwrap_or_else(port_absent)
            };
            root_outputs.push(val);
        }

        for v in &mut next_state {
            remap_rtval_ids(v, &remap);
            observe_max_id(v, &mut self.next_resource_id);
        }
        for v in &mut sched_lists {
            remap_rtval_ids(v, &remap);
            observe_max_id(v, &mut self.next_resource_id);
        }
        for v in &mut root_outputs {
            remap_rtval_ids(v, &remap);
            observe_max_id(v, &mut self.next_resource_id);
        }

        let mut all_outs =
            Vec::with_capacity(next_state.len() + sched_lists.len() + root_outputs.len());
        all_outs.extend(next_state.iter().cloned());
        all_outs.extend(sched_lists.iter().cloned());
        all_outs.extend(root_outputs.iter().cloned());
        let post_snap = self.exec_state.trace_snapshot();
        let exec_trace = build_per_tag_trace(pre_snap, &post_snap, &all_outs);

        Ok((next_state, sched_lists, root_outputs, exec_trace))
    }

    fn execute_shutdown_tag(
        &mut self,
        tag: Tag,
        host: &mut HostRegistry,
    ) -> Result<TagStepRecord, ReactorSimError> {
        if let Some(prev) = self.last_tag {
            if tag <= prev {
                return Err(ReactorSimError::NonMonotonicTag {
                    previous: prev,
                    attempted: tag,
                });
            }
        }

        let pre_snap = self.exec_state.trace_snapshot();
        self.exec_state.reset_step_window(self.step_budget_per_tag);
        let mut root_outputs = vec![port_absent(); self.abi.root_outputs.len()];

        // 1. If any regular reaction uses `shutdown` (`S_r / S_r` or stateless), run regular
        //    reactions with `shutdown_in = Present(())` before destructive `S_r / 1` reactions consume state.
        if self.abi.uses_shutdown_trig {
            let mut current_states = Vec::with_capacity(self.state_slots.len());
            for slot in &self.state_slots {
                let Some(v) = slot else {
                    let actual = self.state_slots.iter().filter(|s| s.is_some()).count();
                    return Err(ReactorSimError::StateArityMismatch {
                        expected: self.state_slots.len(),
                        actual,
                    });
                };
                current_states.push(v.clone());
            }

            let (next_state, sched_lists, reg_root_outs) = if self.threads >= 2 {
                let parallel_host = validate_parallel_host_bindings(self.artifact, host)
                    .map_err(|diagnostics| ReactorSimError::ParallelHostRejected { diagnostics })?;
                let plan = self
                    .artifact
                    .parallel_plan
                    .as_ref()
                    .ok_or(ReactorSimError::MissingReactorArtifact)?;
                let mode = effective_artifact_contract_mode(self.artifact, Some(host));
                let (ns, sl, ro, _tr) = self.execute_regular_tag_parallel(
                    tag,
                    plan,
                    current_states,
                    port_absent(),
                    port_present_unit(),
                    vec![port_absent(); self.abi.triggered_actions.len()],
                    vec![port_absent(); self.abi.root_inputs.len()],
                    Some(parallel_host),
                    mode,
                    &pre_snap,
                )?;
                (ns, sl, ro)
            } else {
                let mut args = current_states;
                if self.abi.uses_startup_trig {
                    args.push(port_absent());
                }
                args.push(port_present_unit());
                for _ in &self.abi.triggered_actions {
                    args.push(port_absent());
                }
                for _ in &self.abi.scheduled_actions {
                    args.push(RtVal::List(Vec::new()));
                }
                args.extend(vec![port_absent(); self.abi.root_inputs.len()]);

                let mode = effective_artifact_contract_mode(self.artifact, Some(host));
                let outs = eval_proc_in_state_with_contracts(
                    &self.artifact.lpvm,
                    &self.abi.step_proc_name,
                    args,
                    &mut self.exec_state,
                    Some(host),
                    &self.artifact.extern_contracts,
                    mode,
                )
                .map_err(|source| ReactorSimError::Eval { tag, source })?;

                let n_state = self.abi.stateful_instances.len();
                let n_sched = self.abi.scheduled_actions.len();
                let mut out_iter = outs.into_iter();
                let next_state: Vec<RtVal> = out_iter.by_ref().take(n_state).collect();
                let sched_lists: Vec<RtVal> = out_iter.by_ref().take(n_sched).collect();
                let reg_root_outs: Vec<RtVal> = out_iter.collect();
                (next_state, sched_lists, reg_root_outs)
            };

            root_outputs = reg_root_outs;

            for (slot, val) in self.state_slots.iter_mut().zip(next_state) {
                *slot = Some(val);
            }
            let sched_actions = self.abi.scheduled_actions.clone();
            self.enqueue_scheduled_lists(tag, &sched_actions, sched_lists)?;
        }

        // 2. Run all destructive `S_r / 1` `shutdown` reactions in topological order.
        let shutdowns = self.abi.destructive_shutdowns.clone();
        let mut lc_root_outs: Vec<Option<RtVal>> = vec![None; self.abi.root_outputs.len()];
        for lc in &shutdowns {
            self.run_lifecycle_reaction(tag, lc, Some(host), &mut lc_root_outs)?;
        }
        for (idx, opt_out) in lc_root_outs.into_iter().enumerate() {
            if let Some(val) = opt_out {
                root_outputs[idx] = val;
            }
        }

        self.cached_state = self.state_slots.iter().flatten().cloned().collect();
        self.last_tag = Some(tag);

        let post_snap = self.exec_state.trace_snapshot();
        let mut remaining_live = Vec::with_capacity(self.cached_state.len() + root_outputs.len());
        remaining_live.extend(self.cached_state.iter().cloned());
        remaining_live.extend(root_outputs.iter().cloned());
        let exec_trace = build_per_tag_trace(&pre_snap, &post_snap, &remaining_live);

        Ok(TagStepRecord {
            tag,
            state_after: self.cached_state.clone(),
            root_outputs,
            exec_trace,
        })
    }

    fn run_lifecycle_reaction(
        &mut self,
        tag: Tag,
        lc: &LifecycleReactionAbi,
        host: Option<&mut HostRegistry>,
        root_out_overrides: &mut [Option<RtVal>],
    ) -> Result<(), ReactorSimError> {
        let mut args = Vec::new();
        if lc.takes_state_in {
            let slot_idx = lc.state_slot.expect("state_in implies stateful instance");
            let st_val = self.state_slots[slot_idx].take().ok_or_else(|| {
                let actual = self.state_slots.iter().filter(|s| s.is_some()).count();
                ReactorSimError::StateArityMismatch {
                    expected: self.state_slots.len(),
                    actual,
                }
            })?;
            args.push(st_val);
        }
        for _ in 0..lc.num_sources {
            args.push(port_absent());
        }
        for _ in 0..lc.num_multi_writer_effect_ins {
            args.push(port_absent());
        }
        for _ in &lc.scheduled_actions {
            args.push(RtVal::List(Vec::new()));
        }

        let mode = effective_artifact_contract_mode(self.artifact, host.as_deref());
        let outs = eval_proc_in_state_with_contracts(
            &self.artifact.lpvm,
            &lc.proc_name,
            args,
            &mut self.exec_state,
            host,
            &self.artifact.extern_contracts,
            mode,
        )
        .map_err(|source| ReactorSimError::Eval { tag, source })?;

        for out_val in &outs {
            observe_max_id(out_val, &mut self.next_resource_id);
        }

        let mut out_iter = outs.into_iter();
        if lc.produces_state_out {
            let slot_idx = lc.state_slot.expect("state_out implies stateful instance");
            let new_st = out_iter.next().expect("verified state_out");
            self.state_slots[slot_idx] = Some(new_st);
        }
        for &opt_root_idx in &lc.effect_root_out_indices {
            let eff_val = out_iter.next().expect("verified effect_out");
            if let Some(r_idx) = opt_root_idx {
                if !matches!(eff_val, RtVal::Inl(None)) {
                    root_out_overrides[r_idx] = Some(eff_val);
                }
            }
        }
        let sched_lists: Vec<RtVal> = out_iter.collect();
        self.enqueue_scheduled_lists(tag, &lc.scheduled_actions, sched_lists)
    }

    fn enqueue_scheduled_lists(
        &mut self,
        tag: Tag,
        action_ids: &[ActionNodeId],
        sched_lists: Vec<RtVal>,
    ) -> Result<(), ReactorSimError> {
        for (&aid, list_val) in action_ids.iter().zip(sched_lists) {
            let act_inst = &self.verified.hierarchy.actions[aid.0];
            let RtVal::List(items) = list_val else {
                return Err(ReactorSimError::MalformedActionSchedule {
                    tag,
                    detail: format!(
                        "expected `RtVal::List` for action `{}`, got `{list_val:?}`",
                        act_inst.qualified_name
                    ),
                });
            };

            for item in items.into_iter().rev() {
                let (delay_i64, payload_val) = if act_inst.decl.payload_ty.is_unit_erased() {
                    let RtVal::Int(d) = item else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `Int` delay for unit action `{}`, got `{item:?}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    (d, RtVal::Int(0))
                } else {
                    let RtVal::Pair(d_box, p_box) = item else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `(delay, payload)` pair for action `{}`, got `{item:?}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    let RtVal::Int(d) = *d_box else {
                        return Err(ReactorSimError::MalformedActionSchedule {
                            tag,
                            detail: format!(
                                "expected `Int` delay in pair for action `{}`",
                                act_inst.qualified_name
                            ),
                        });
                    };
                    (d, *p_box)
                };

                let delay_u64 = u64::try_from(delay_i64.max(0)).unwrap_or(0);
                let outcome = self.event_queue.schedule_logical(
                    &act_inst.qualified_name,
                    tag,
                    delay_u64,
                    payload_val,
                );
                // If an unrestricted logical `Drop`/`Replace` action discarded or displaced
                // a value, finalize any nested capabilities defensively.
                match outcome {
                    ScheduleOutcome::Scheduled(_) => {}
                    ScheduleOutcome::Dropped(v)
                    | ScheduleOutcome::Replaced { displaced: v, .. } => {
                        let _ = self.exec_state.finalize_value_capabilities(&v);
                    }
                }
            }
        }
        Ok(())
    }

    fn normalize_root_inputs(
        &self,
        tag: Tag,
        ext_inputs: Option<Vec<RtVal>>,
    ) -> Result<Vec<RtVal>, ReactorSimError> {
        let expected = self.abi.root_inputs.len();
        let Some(raw) = ext_inputs else {
            return Ok(vec![port_absent(); expected]);
        };
        if raw.len() != expected {
            return Err(ReactorSimError::RootInputArityMismatch {
                tag,
                expected,
                actual: raw.len(),
            });
        }

        let mut out = Vec::with_capacity(expected);
        for (&pid, val) in self.abi.root_inputs.iter().zip(raw) {
            let port_ty = &self.verified.hierarchy.ports[pid.0].ty;
            let already_maybe = match &val {
                RtVal::Inl(None) => true,
                RtVal::Inr(None) => port_ty.is_unit_erased(),
                RtVal::Inr(Some(_)) => {
                    !port_ty.is_unit_erased()
                        && !matches!(port_ty, PlainType::Sum(l, _) if l.is_unit_erased())
                }
                _ => false,
            };
            if already_maybe {
                out.push(val);
            } else if port_ty.is_unit_erased() {
                out.push(port_present_unit());
            } else {
                out.push(port_present(val));
            }
        }
        Ok(out)
    }

    fn collect_queued_cap_ids(&self, out: &mut BTreeSet<u64>) {
        let mut cloned = self.event_queue.clone();
        for (_, _, val) in cloned.drain_for_shutdown() {
            collect_resource_ids(&val, out);
        }
    }
}

fn build_per_tag_trace(
    pre: &ExecTrace,
    post: &ExecTrace,
    tag_outputs: &[RtVal],
) -> ExecTrace {
    let pre_frozen: BTreeSet<u64> = pre.frozen_bufs.iter().copied().collect();
    let pre_freed: BTreeSet<u64> = pre.freed_bufs.iter().copied().collect();
    let pre_closed: BTreeSet<u64> = pre.closed_handles.iter().copied().collect();

    let mut out_live_bufs = BTreeSet::new();
    let mut out_live_handles = BTreeSet::new();
    for v in tag_outputs {
        for (res, id) in extract_capabilities(v) {
            match res {
                ResTag::Buf => {
                    out_live_bufs.insert(id);
                }
                ResTag::Handle => {
                    out_live_handles.insert(id);
                }
                ResTag::Receipt => {}
            }
        }
    }

    ExecTrace {
        steps: post.steps,
        branches: post.branches.clone(),
        live_bufs: out_live_bufs.into_iter().collect(),
        frozen_bufs: post
            .frozen_bufs
            .iter()
            .copied()
            .filter(|id| !pre_frozen.contains(id))
            .collect(),
        freed_bufs: post
            .freed_bufs
            .iter()
            .copied()
            .filter(|id| !pre_freed.contains(id))
            .collect(),
        live_handles: out_live_handles.into_iter().collect(),
        closed_handles: post
            .closed_handles
            .iter()
            .copied()
            .filter(|id| !pre_closed.contains(id))
            .collect(),
    }
}

fn register_sequential_caps_if_needed(val: &RtVal, exec_state: &mut ExecState) {
    let caps = extract_capabilities(val);
    if caps.is_empty() {
        return;
    }
    for (res, id) in caps {
        let snap = exec_state.trace_snapshot();
        let mut known = BTreeSet::new();
        known.extend(snap.live_bufs);
        known.extend(snap.frozen_bufs);
        known.extend(snap.freed_bufs);
        known.extend(snap.live_handles);
        known.extend(snap.closed_handles);
        if known.contains(&id) {
            continue;
        }
        let next_mint = known.iter().next_back().map_or(1, |m| m + 1);
        if id == next_mint {
            match res {
                ResTag::Buf => {
                    let _ = exec_state.alloc_host_buf(Vec::new());
                }
                ResTag::Handle => {
                    let _ = exec_state.alloc_host_handle(String::new());
                }
                ResTag::Receipt => {}
            }
        }
    }
}

fn has_untracked_caps(args: &[RtVal], exec_state: &ExecState) -> bool {
    let snap = exec_state.trace_snapshot();
    let live_bufs: BTreeSet<u64> = snap.live_bufs.into_iter().collect();
    let live_handles: BTreeSet<u64> = snap.live_handles.into_iter().collect();
    for a in args {
        for (res, id) in extract_capabilities(a) {
            match res {
                ResTag::Buf if !live_bufs.contains(&id) => return true,
                ResTag::Handle if !live_handles.contains(&id) => return true,
                _ => {}
            }
        }
    }
    false
}

fn observe_max_id(val: &RtVal, next_id: &mut u64) {
    let mut ids = BTreeSet::new();
    collect_resource_ids(val, &mut ids);
    if let Some(&max_seen) = ids.iter().next_back() {
        if max_seen >= *next_id {
            *next_id = max_seen + 1;
        }
    }
}

fn collect_resource_ids(val: &RtVal, out: &mut BTreeSet<u64>) {
    match val {
        RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => {
            out.insert(*id);
        }
        RtVal::Receipt { id, handle_id, .. } => {
            out.insert(*id);
            out.insert(*handle_id);
        }
        RtVal::Pair(a, b) => {
            collect_resource_ids(a, out);
            collect_resource_ids(b, out);
        }
        RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) | RtVal::Shared(v) => {
            collect_resource_ids(v, out);
        }
        RtVal::List(items) => {
            for item in items {
                collect_resource_ids(item, out);
            }
        }
        RtVal::Zipper(z) => collect_zip_ids(z, out),
        RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => {}
    }
}

fn collect_zip_ids(zip: &ZipVal, out: &mut BTreeSet<u64>) {
    match zip {
        ZipVal::Here { tail } => {
            for item in tail {
                collect_resource_ids(item, out);
            }
        }
        ZipVal::Next { head, rest } => {
            collect_resource_ids(head, out);
            collect_zip_ids(rest, out);
        }
    }
}

fn retag_colliding_fresh_ids(
    val: &mut RtVal,
    entry_ids: &BTreeSet<u64>,
    queued_ids: &BTreeSet<u64>,
    next_id: &mut u64,
) {
    match val {
        RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => {
            if !entry_ids.contains(id) && queued_ids.contains(id) {
                *id = *next_id;
                *next_id += 1;
            } else if *id >= *next_id {
                *next_id = *id + 1;
            }
        }
        RtVal::Receipt { id, .. } => {
            if !entry_ids.contains(id) && queued_ids.contains(id) {
                *id = *next_id;
                *next_id += 1;
            } else if *id >= *next_id {
                *next_id = *id + 1;
            }
        }
        RtVal::Pair(a, b) => {
            retag_colliding_fresh_ids(a, entry_ids, queued_ids, next_id);
            retag_colliding_fresh_ids(b, entry_ids, queued_ids, next_id);
        }
        RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) | RtVal::Shared(v) => {
            retag_colliding_fresh_ids(v, entry_ids, queued_ids, next_id);
        }
        RtVal::List(items) => {
            for item in items {
                retag_colliding_fresh_ids(item, entry_ids, queued_ids, next_id);
            }
        }
        RtVal::Zipper(_)
        | RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => {}
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotStatus {
    Pending,
    Queued,
    Dispatched,
    Completed,
    Skipped,
    Faulted,
}

#[derive(Debug)]
enum ReactionExecOutcome {
    Skipped,
    Ok { delta: LaneLedgerDelta },
    Err { error: EvalError, steps: usize },
}

#[derive(Debug)]
struct TagDispatchState {
    masks: StratifiedPendingMasks,
    status: Vec<SlotStatus>,
    ready_queue: BinaryHeap<Reverse<usize>>,
    active_workers: usize,
    earliest_fault_rank: usize,
    port_values: Vec<Option<RtVal>>,
    action_trigger_values: Vec<Option<RtVal>>,
    state_slots: Vec<Option<RtVal>>,
    actq_slots: Vec<Option<RtVal>>,
    outcomes: Vec<Option<ReactionExecOutcome>>,
}

fn mark_completed_and_enqueue(
    st: &mut TagDispatchState,
    plan: &ParallelTagPlan,
    level: u32,
    chain_id: u32,
) {
    if st.masks.mark_completed(level, chain_id) {
        let next_start = (level as usize) + 1;
        for (lvl_idx, ranks) in plan.reactions_by_level.iter().enumerate().skip(next_start) {
            let prefix = st.masks.prefix_mask_for_level(lvl_idx as u32);
            for &cand_rank in ranks {
                if st.status[cand_rank] == SlotStatus::Pending
                    && cand_rank < st.earliest_fault_rank
                    && (prefix & plan.reactions[cand_rank].anc_mask_strict) == 0
                {
                    st.status[cand_rank] = SlotStatus::Queued;
                    st.ready_queue.push(Reverse(cand_rank));
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn parallel_worker_loop(
    state_mu: &Mutex<TagDispatchState>,
    cv: &Condvar,
    plan: &ParallelTagPlan,
    startup_val: &RtVal,
    shutdown_val: &RtVal,
    step_budget: usize,
    parallel_host: Option<&ParallelHostView>,
    extern_contracts: &BTreeMap<String, laminar_core::ProcContracts>,
    contract_mode: ContractCheckMode,
) {
    loop {
        let work_item: Option<(usize, Vec<RtVal>)> = {
            let mut st = state_mu.lock().expect("unpoisoned dispatch mutex");
            loop {
                if let Some(Reverse(rank)) = st.ready_queue.pop() {
                    if rank > st.earliest_fault_rank {
                        st.status[rank] = SlotStatus::Skipped;
                        continue;
                    }

                    let r = &plan.reactions[rank];
                    let all_absent = !r.triggers.is_empty()
                        && r.triggers.iter().all(|t| match t {
                            DispatchTriggerSource::Startup => matches!(startup_val, RtVal::Inl(None)),
                            DispatchTriggerSource::Shutdown => {
                                matches!(shutdown_val, RtVal::Inl(None))
                            }
                            DispatchTriggerSource::Port { canon_port, .. } => matches!(
                                st.port_values[canon_port.0].as_ref(),
                                Some(RtVal::Inl(None))
                            ),
                            DispatchTriggerSource::Action { action_slot, .. } => matches!(
                                st.action_trigger_values[*action_slot].as_ref(),
                                Some(RtVal::Inl(None))
                            ),
                        });

                    if all_absent {
                        for eff in &r.effects {
                            if !eff.is_multi_writer_shared {
                                st.port_values[eff.canon_port.0] = Some(port_absent());
                            }
                        }
                        st.outcomes[rank] = Some(ReactionExecOutcome::Skipped);
                        st.status[rank] = SlotStatus::Completed;
                        mark_completed_and_enqueue(&mut st, plan, r.level, r.chain_id);
                        cv.notify_all();
                        continue;
                    }

                    // Exclusive input extraction matching `lower_reaction_proc`.
                    let mut args = Vec::new();
                    if let Some(s_slot) = r.state_slot {
                        args.push(
                            st.state_slots[s_slot]
                                .take()
                                .expect("exclusive reaction state slot"),
                        );
                    }

                    if r.triggers.len() == 1 {
                        match &r.triggers[0] {
                            DispatchTriggerSource::Startup | DispatchTriggerSource::Shutdown => {}
                            DispatchTriggerSource::Port {
                                canon_port,
                                is_linear,
                                is_unit_erased,
                            } => {
                                let raw = if *is_linear {
                                    st.port_values[canon_port.0]
                                        .take()
                                        .expect("linear trigger port")
                                } else {
                                    st.port_values[canon_port.0]
                                        .clone()
                                        .expect("shared trigger port")
                                };
                                if !*is_unit_erased {
                                    if let RtVal::Inr(Some(payload)) = raw {
                                        args.push(*payload);
                                    } else {
                                        unreachable!("checked present non-unit trigger port");
                                    }
                                }
                            }
                            DispatchTriggerSource::Action {
                                action_slot,
                                is_linear,
                                is_unit_erased,
                            } => {
                                let raw = if *is_linear {
                                    st.action_trigger_values[*action_slot]
                                        .take()
                                        .expect("linear trigger action")
                                } else {
                                    st.action_trigger_values[*action_slot]
                                        .clone()
                                        .expect("shared trigger action")
                                };
                                if !*is_unit_erased {
                                    if let RtVal::Inr(Some(payload)) = raw {
                                        args.push(*payload);
                                    } else {
                                        unreachable!("checked present non-unit trigger action");
                                    }
                                }
                            }
                        }
                    } else {
                        for trig in &r.triggers {
                            match trig {
                                DispatchTriggerSource::Startup => args.push(startup_val.clone()),
                                DispatchTriggerSource::Shutdown => args.push(shutdown_val.clone()),
                                DispatchTriggerSource::Port {
                                    canon_port,
                                    is_linear,
                                    ..
                                } => {
                                    let raw = if *is_linear {
                                        st.port_values[canon_port.0]
                                            .take()
                                            .expect("linear trigger port")
                                    } else {
                                        st.port_values[canon_port.0]
                                            .clone()
                                            .expect("shared trigger port")
                                    };
                                    args.push(raw);
                                }
                                DispatchTriggerSource::Action {
                                    action_slot,
                                    is_linear,
                                    ..
                                } => {
                                    let raw = if *is_linear {
                                        st.action_trigger_values[*action_slot]
                                            .take()
                                            .expect("linear trigger action")
                                    } else {
                                        st.action_trigger_values[*action_slot]
                                            .clone()
                                            .expect("shared trigger action")
                                    };
                                    args.push(raw);
                                }
                            }
                        }
                    }

                    for &canon_port in &r.sources {
                        args.push(
                            st.port_values[canon_port.0]
                                .clone()
                                .expect("unrestricted source port"),
                        );
                    }

                    for eff in &r.effects {
                        if eff.is_multi_writer_shared {
                            args.push(
                                st.port_values[eff.canon_port.0]
                                    .take()
                                    .expect("multi-writer shared port"),
                            );
                        }
                    }

                    for &a_slot in &r.scheduled_action_slots {
                        args.push(
                            st.actq_slots[a_slot]
                                .take()
                                .expect("exclusive actq slot"),
                        );
                    }

                    st.status[rank] = SlotStatus::Dispatched;
                    st.active_workers += 1;
                    break Some((rank, args));
                }

                let any_pending_below_fault = (0..st.earliest_fault_rank)
                    .any(|i| matches!(st.status[i], SlotStatus::Pending | SlotStatus::Queued));
                if !any_pending_below_fault {
                    break None;
                }
                st = cv.wait(st).expect("unpoisoned dispatch mutex");
            }
        };

        let Some((rank, args)) = work_item else {
            return;
        };

        let r = &plan.reactions[rank];

        // Lock-free worker execution in disjoint reaction-local capability ID lane.
        let eval_result: Result<(Vec<RtVal>, LaneLedgerDelta), (EvalError, usize)> = (|| {
            let mut local_state = ExecState::new_for_lane(step_budget, r.reaction_id.0 as u64)
                .map_err(|e| (e, 0))?;
            for arg in &args {
                local_state
                    .seed_entry_val(arg)
                    .map_err(|e| (e, local_state.steps()))?;
            }
            let outs = eval_proc_in_state_with_parallel_host(
                &plan.lpvm,
                &r.proc_name,
                args,
                &mut local_state,
                parallel_host,
                extern_contracts,
                contract_mode,
            )
            .map_err(|e| (e, local_state.steps()))?;
            let delta = local_state.take_lane_delta();
            Ok((outs, delta))
        })();

        // Commit reaction outputs or fault, update stratified chain masks, and wake peers.
        let mut st = state_mu.lock().expect("unpoisoned dispatch mutex");
        st.active_workers -= 1;
        match eval_result {
            Ok((outs, delta)) => {
                let mut out_iter = outs.into_iter();
                if let Some(s_slot) = r.state_slot {
                    st.state_slots[s_slot] = Some(out_iter.next().expect("react state output"));
                }
                for eff in &r.effects {
                    st.port_values[eff.canon_port.0] =
                        Some(out_iter.next().expect("react effect output"));
                }
                for &a_slot in &r.scheduled_action_slots {
                    st.actq_slots[a_slot] = Some(out_iter.next().expect("react actq output"));
                }
                st.outcomes[rank] = Some(ReactionExecOutcome::Ok { delta });
                st.status[rank] = SlotStatus::Completed;
            }
            Err((error, steps)) => {
                st.outcomes[rank] = Some(ReactionExecOutcome::Err { error, steps });
                st.status[rank] = SlotStatus::Faulted;
                st.earliest_fault_rank = st.earliest_fault_rank.min(rank);
            }
        }
        mark_completed_and_enqueue(&mut st, plan, r.level, r.chain_id);
        cv.notify_all();
    }
}
