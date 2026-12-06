//! Static-topology `Reactor⁰` compiler frontend, causality DAG (`γ_N`) analyzer,
//! topology-aware port/action ownership checker, superdense `EventQueue`, and
//! whole-tag `step_tag` lowerer to `LPVM_L` (`specs/002-reactor-ownership.md`).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod causality;
pub mod lower;
pub mod model;
pub mod ownership;

#[cfg(test)]
mod tests;

use laminar_core::{Diagnostic, LpvmModule};

pub use causality::{
    analyze_causality, can_run_now, compute_all_feedthrough, compute_reactor_feedthrough,
    CausalitySchedule, DepEdgeKind, DepNode, FeedthroughMap, ScheduledReaction,
    CAUSALITY_BLIND_SPOT, CAUSALITY_CYCLE_CODE,
};
pub use lower::{
    actq_type, clamp_physical_floor, lower_to_lpvm, maybe_type, EventQueue, PushOutcome,
    ScheduleOutcome,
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

/// Bundle of verified static `Reactor⁰` artifacts ready for `LPVM_L` lowering or scheduling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReactorModule {
    pub hierarchy: FlattenedHierarchy,
    pub ownership: OwnershipSummary,
    pub schedule: CausalitySchedule,
}

/// Flattens `module` and verifies all static ownership, lifecycle, priority, lexical scope,
/// closure-escape, and causality DAG (`γ_N`) invariants (`specs/002-reactor-ownership.md`).
pub fn verify_module(module: &ReactorModule) -> Result<VerifiedReactorModule, Vec<Diagnostic>> {
    let hierarchy = flatten_hierarchy(module)?;

    let ownership_res = check_ownership(&hierarchy);
    let causality_res = analyze_causality(module, &hierarchy);

    match (ownership_res, causality_res) {
        (Ok(ownership), Ok(schedule)) => Ok(VerifiedReactorModule {
            hierarchy,
            ownership,
            schedule,
        }),
        (Err(mut d1), Err(d2)) => {
            d1.extend(d2);
            Err(d1)
        }
        (Err(d), Ok(_)) | (Ok(_), Err(d)) => Err(d),
    }
}

/// Verifies `module` and lowers its whole-tag reaction DAG into a deterministic `LPVM_L` module.
pub fn compile_module(
    module: &ReactorModule,
) -> Result<(VerifiedReactorModule, LpvmModule), Vec<Diagnostic>> {
    let verified = verify_module(module)?;
    let lpvm = lower_to_lpvm(&verified.hierarchy, &verified.ownership, &verified.schedule);
    Ok((verified, lpvm))
}
