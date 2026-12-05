//! Intermediate `.lam` surface AST nodes bridging `LL(1)` parsing (`parser`)
//! and unified `ProgramUnit` / `ReactionBody` elaboration (`elaborate`).

use std::collections::BTreeMap;

use laminar_core::{FlowType, PlainType, ProcContracts, RelAtom, Span};
use laminar_flow::{Expr, ExternProcDecl, FlowProcDecl};
use laminar_reactor::{
    ActionDecl, ChildDecl, Connection, PortDecl, PortRef, Priority, SourceBinding,
};

/// Complete parsed `.lam` surface program prior to reaction-body lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceProgram {
    pub externs: Vec<ExternProcDecl>,
    pub procs: Vec<FlowProcDecl>,
    pub proc_contracts: BTreeMap<String, ProcContracts>,
    pub reactors: Vec<SurfaceReactorDecl>,
    /// Auto-synthesized `assert_*` intrinsic extern declarations referenced in `procs` / reactions.
    pub synthesized_asserts: Vec<ExternProcDecl>,
}

/// Parsed `reactor Name { ... }` declaration with surface-level reaction bodies
/// and optional relational state invariants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceReactorDecl {
    pub name: String,
    pub state: Option<SurfaceStateDecl>,
    pub inputs: Vec<PortDecl>,
    pub outputs: Vec<PortDecl>,
    pub actions: Vec<ActionDecl>,
    pub children: Vec<ChildDecl>,
    pub connections: Vec<Connection>,
    pub invariants: Vec<SurfaceInvariant>,
    pub reactions: Vec<SurfaceReactionDecl>,
    pub span: Span,
}

/// Parsed `state name : PlainType [= Expr];` member on a reactor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceStateDecl {
    pub name: String,
    pub ty: PlainType,
    pub init_expr: Option<Expr>,
    pub span: Span,
}

/// Parsed `invariant φ;` relational formula on a reactor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceInvariant {
    pub atoms: Vec<RelAtom>,
    pub span: Span,
}

/// Declared writable port effect mode (`OutLin` vs `OutShare`) in a reaction header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectMode {
    OutLin,
    OutShare,
}

/// Surface trigger binding (`startup`, `shutdown`, `x : target`, or unit `target`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceTrigger {
    Startup(Span),
    Shutdown(Span),
    Bound {
        var: Option<String>,
        target: PortRef,
        span: Span,
    },
}

/// Surface writable port effect (`port : OutLin(T)` or `port : OutShare(T)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceEffect {
    pub port: PortRef,
    pub mode: EffectMode,
    pub payload_ty: PlainType,
    pub span: Span,
}

/// Surface schedulable action capability (`act : ActCap(T)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceActionCap {
    pub action: String,
    pub payload_ty: PlainType,
    pub span: Span,
}

/// Surface `reaction name ... { body }` before `ReactionBody` elaboration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurfaceReactionDecl {
    pub name: String,
    pub priority: Priority,
    pub state_clause: Option<(String, FlowType, Span)>,
    pub triggers: Vec<SurfaceTrigger>,
    pub sources: Vec<(SourceBinding, Option<PlainType>)>,
    pub effects: Vec<SurfaceEffect>,
    pub actions: Vec<SurfaceActionCap>,
    pub body: Expr,
    pub span: Span,
}
