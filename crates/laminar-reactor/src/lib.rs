//! Static-topology `Reactor⁰` compiler frontend, causality DAG (`γ_N`) analyzer,
//! topology-aware port/action ownership checker, superdense `EventQueue`, and
//! whole-tag `step_tag` lowerer to `LPVM_L` (`specs/002-reactor-ownership.md`).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod causality;
pub mod lower;
pub mod model;
pub mod ownership;
pub mod zeno;

#[cfg(test)]
mod tests;

use laminar_core::{Diagnostic, LpvmModule};

pub use causality::{
    analyze_causality, can_run_now, compute_all_feedthrough, compute_reactor_feedthrough,
    CausalitySchedule, DepEdgeKind, DepNode, FeedthroughMap, ScheduledReaction,
    StratifiedPendingMasks, CAUSALITY_BLIND_SPOT, CAUSALITY_CYCLE_CODE,
};
pub use lower::{
    actq_type, clamp_physical_floor, compute_action_bases, compute_state_bases, lower_to_lpvm,
    maybe_type, EventQueue, PushOutcome, ScheduleOutcome,
};
pub use model::{
    flatten_hierarchy, AccessKind, ActionCapBinding, ActionDecl, ActionInstance, ActionNodeId,
    ActionOrigin, ChildDecl, Connection, EffectBinding, FlattenedHierarchy, InstanceId,
    PortDecl, PortDirection, PortInstance, PortNodeId, PortRef, Priority, ReactionBlock,
    ReactionBody, ReactionDecl, ReactionEnd, ReactionInstance, ReactionNodeId, ReactionOp,
    ReactionTarget, ReactorDecl, ReactorInstance, ReactorModule, SourceBinding, SpacingPolicy,
    StateDecl, Tag, TriggerBinding, TriggerRef, WireInstance, DEFAULT_PHYSICAL_CAPACITY,
};
pub use ownership::{check_ownership, codes, OwnershipSummary, ReaderKind, ResolvedReader};
pub use zeno::{
    analyze_zero_delay, is_zero_delay_logical_action, resolve_decreases_for_scc,
    validate_all_decreases_scopes, ResolvedZenoVariant, ZeroDelayAnalysis, ZeroDelayEdge,
    ZeroDelayScc, ZENO_BLIND_SPOT, ZENO_MICROSTEP_CODE,
};

/// Bundle of verified static `Reactor⁰` artifacts ready for `LPVM_L` lowering or scheduling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReactorModule {
    pub hierarchy: FlattenedHierarchy,
    pub ownership: OwnershipSummary,
    pub schedule: CausalitySchedule,
    pub zeno: ZeroDelayAnalysis,
}

/// Flattens `module` and verifies all static ownership, lifecycle, priority, lexical scope,
/// closure-escape, `decreases` state scope, and causality DAG (`γ_N`) invariants
/// (`specs/002-reactor-ownership.md`, `specs/010-reactor-zeno-bounds.md`).
///
/// Note (`specs/010` Blind Spot 1): missing `decreases` variants on recursive `G_0` SCCs are
/// recorded on `VerifiedReactorModule::zeno` without failing `verify_module`, so `laminar check`
/// (`verify_horn == false`) accepts unannotated cycles while Stage 4 (`verify_horn == true`)
/// rejects them with `E-VERIFY-ZENO-MICROSTEP`.
pub fn verify_module(module: &ReactorModule) -> Result<VerifiedReactorModule, Vec<Diagnostic>> {
    let hierarchy = flatten_hierarchy(module)?;

    let ownership_res = check_ownership(&hierarchy);
    let causality_res = analyze_causality(module, &hierarchy);
    let state_bases = compute_state_bases(&hierarchy);
    let decreases_scope_res = validate_all_decreases_scopes(&hierarchy, &state_bases);

    let mut diags = Vec::new();
    let ownership = match ownership_res {
        Ok(o) => Some(o),
        Err(d) => {
            diags.extend(d);
            None
        }
    };
    let schedule = match causality_res {
        Ok(s) => Some(s),
        Err(d) => {
            diags.extend(d);
            None
        }
    };
    if let Err(d) = decreases_scope_res {
        diags.extend(d);
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let zeno = analyze_zero_delay(&hierarchy);
    Ok(VerifiedReactorModule {
        hierarchy,
        ownership: ownership.expect("ownership checked"),
        schedule: schedule.expect("causality checked"),
        zeno,
    })
}

/// Verifies `module` and lowers its whole-tag reaction DAG into a deterministic `LPVM_L` module.
pub fn compile_module(
    module: &ReactorModule,
) -> Result<(VerifiedReactorModule, LpvmModule), Vec<Diagnostic>> {
    let verified = verify_module(module)?;
    let lpvm = lower_to_lpvm(&verified.hierarchy, &verified.ownership, &verified.schedule);
    Ok((verified, lpvm))
}
