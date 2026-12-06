//! Static topology-aware port & action ownership, linear state lifecycle,
//! intra-reactor priority, and reaction lexical scope / closure-escape checker
//! (`specs/002-reactor-ownership.md` §1.3, §2, & §3).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{Diagnostic, FlowType, PlainType, Span};

use crate::model::{
    AccessKind, ActionDecl, ActionOrigin, FlattenedHierarchy, PortDirection, PortNodeId, PortRef,
    Priority, ReactionBlock, ReactionEnd, ReactionInstance, ReactionNodeId, ReactionOp,
    ReactionTarget, ReactorInstance, SpacingPolicy, TriggerRef, DEFAULT_PHYSICAL_CAPACITY,
};

/// Canonical error codes for `Reactor⁰` static ownership and scope verification.
pub mod codes {
    pub const LINEAR_STATE_LEAK: &str = "E-REACTOR-LINEAR-STATE-LEAK";
    pub const PRIORITY_CONFLICT: &str = "E-REACTOR-PRIORITY-CONFLICT";
    pub const PORT_DRIVER_CONFLICT: &str = "E-REACTOR-PORT-DRIVER-CONFLICT";
    pub const LINEAR_MULTIWRITER: &str = "E-REACTOR-LINEAR-MULTIWRITER";
    pub const LINEAR_FANOUT: &str = "E-REACTOR-LINEAR-FANOUT";
    pub const LINEAR_UNCONNECTED: &str = "E-REACTOR-LINEAR-UNCONNECTED";
    pub const LINEAR_UNTRIGGERED: &str = "E-REACTOR-LINEAR-UNTRIGGERED";
    pub const LINEAR_DROP_POLICY: &str = "E-REACTOR-LINEAR-DROP-POLICY";
    pub const LINEAR_OVERWRITE: &str = "E-REACTOR-LINEAR-OVERWRITE";
    pub const CLOSURE_ESCAPE: &str = "E-REACTOR-CLOSURE-ESCAPE";
    pub const UNDECLARED_ACCESS: &str = "E-REACTOR-UNDECLARED-ACCESS";
    pub const INVALID_CAPACITY: &str = "E-REACTOR-INVALID-CAPACITY";
    pub const PHYSICAL_SCHEDULE: &str = "E-REACTOR-PHYSICAL-SCHEDULE";
}

const PHYSICAL_SCHEDULE_BLIND_SPOT: &str = "Separates external bounded ingress (`A_P`) from internal logical scheduling (`A_L`); does not bound Zeno microstep loops on zero-delay logical actions (`T03`).";

/// How a downstream endpoint consumes a port value at tag `g`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReaderKind {
    Trigger,
    Source,
    RootOutput,
}

/// Resolved transitive consumer in `Readers(q)` (`specs/002-reactor-ownership.md` §3.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedReader {
    pub endpoint_port: PortNodeId,
    pub reaction: Option<ReactionNodeId>,
    pub kind: ReaderKind,
    /// Span of the consuming wire or reaction port binding.
    pub span: Span,
}

/// Verified topology ownership metadata consumed by `step_tag` lowering (`lower`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnershipSummary {
    /// For each port `p`, its unique incoming wire source `u` if `(u -> p) ∈ Conn`.
    pub wire_driver: BTreeMap<PortNodeId, PortNodeId>,
    /// For each port `q`, reactions listing `q` in `effects` (`Writers(q)`).
    pub reaction_writers: BTreeMap<PortNodeId, Vec<ReactionNodeId>>,
    /// For each source port `q` (no incoming wire), its transitive `Readers(q)`.
    pub transitive_readers: BTreeMap<PortNodeId, Vec<ResolvedReader>>,
}

/// Verifies all lifecycle, priority, lexical scope, closure-escape, `OutLin` single-write,
/// port driver exclusivity, linear 1-to-1 port ownership, and linear action `Defer` rules
/// over `hierarchy`.
pub fn check_ownership(hierarchy: &FlattenedHierarchy) -> Result<OwnershipSummary, Vec<Diagnostic>> {
    let mut diags = Vec::new();

    // 1. Per-instance checks: state lifecycle, reaction priorities, headers, and bodies.
    for inst in &hierarchy.instances {
        check_instance_lifecycle(hierarchy, inst, &mut diags);
        check_instance_priorities(hierarchy, inst, &mut diags);
        check_instance_actions(hierarchy, inst, &mut diags);
        for &rid in &inst.reactions {
            let r_inst = &hierarchy.reactions[rid.0];
            check_reaction_scope_and_body(hierarchy, inst, r_inst, &mut diags);
        }
    }

    // 2. Topology-wide port driver exclusivity and transitive `Readers(q)` ownership.
    let summary = check_port_topology_ownership(hierarchy, &mut diags);

    if diags.is_empty() {
        Ok(summary)
    } else {
        Err(diags)
    }
}

fn is_pure_startup(r: &ReactionInstance) -> bool {
    r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup
}

fn is_pure_shutdown(r: &ReactionInstance) -> bool {
    r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Shutdown
}

fn check_instance_lifecycle(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    diags: &mut Vec<Diagnostic>,
) {
    let state_ty = inst
        .state
        .as_ref()
        .map(|s| s.ty.clone())
        .unwrap_or_else(PlainType::unit);
    let state_name = inst
        .state
        .as_ref()
        .map(|s| s.name.as_str())
        .unwrap_or("state");
    let has_default_init = inst
        .state
        .as_ref()
        .map(|s| s.has_default_init)
        .unwrap_or(true);

    // 1.1 Uninitialized non-unit state requires a `startup` reaction with `1 / S_r`.
    if !state_ty.is_unit_erased() && !has_default_init {
        let expected_init = FlowType::new(PlainType::unit(), state_ty.clone());
        let has_valid_startup = inst.reactions.iter().any(|&rid| {
            let r = &hierarchy.reactions[rid.0];
            is_pure_startup(r) && r.decl.state_flow.as_ref() == Some(&expected_init)
        });
        if !has_valid_startup {
            let span = inst
                .state
                .as_ref()
                .map(|s| s.span.clone())
                .unwrap_or_else(|| inst.span.clone());
            let mut repairs = vec![format!(
                "Declare `reaction init priority 1 (state: {} : 1 / {}, triggers: (startup)) -> 1 {{ ... }}` on reactor `{}` to construct `{}` at initial tag `(0, 0)`",
                state_name, state_ty, inst.decl_name, state_ty
            )];
            if state_ty.is_unrestricted() {
                repairs.push(format!(
                    "provide a default initializer `state {} : {} = <init>;`",
                    state_name, state_ty
                ));
            }
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_STATE_LEAK,
                    span,
                    format!(
                        "Reactor `{}` declares uninitialized state `{} : {}` without a `startup` reaction providing constructive lens `1 / {}`.",
                        inst.decl_name, state_name, state_ty, state_ty
                    ),
                )
                .with_repairs(repairs),
            );
        }
    }

    // 1.2 Linear state (`¬Unrestricted(S_r)`) requires a `shutdown` reaction with maximal priority and `S_r / 1`.
    if state_ty.is_linear() {
        let expected_destruct = FlowType::new(state_ty.clone(), PlainType::unit());
        let max_other_prio = inst
            .reactions
            .iter()
            .filter_map(|&rid| {
                let r = &hierarchy.reactions[rid.0];
                if is_pure_shutdown(r) {
                    None
                } else {
                    match r.decl.priority {
                        Priority::Ordered(k) => Some(k),
                        Priority::Stateless => None,
                    }
                }
            })
            .max()
            .unwrap_or(0);

        let shutdown_reactions: Vec<&ReactionInstance> = inst
            .reactions
            .iter()
            .map(|&rid| &hierarchy.reactions[rid.0])
            .filter(|r| is_pure_shutdown(r))
            .collect();

        let valid_shutdown = shutdown_reactions.iter().any(|r| {
            let prio_ok = match r.decl.priority {
                Priority::Ordered(k) => k > max_other_prio,
                Priority::Stateless => false,
            };
            prio_ok && r.decl.state_flow.as_ref() == Some(&expected_destruct)
        });

        if !valid_shutdown {
            let span = shutdown_reactions
                .first()
                .map(|r| r.decl.span.clone())
                .or_else(|| inst.state.as_ref().map(|s| s.span.clone()))
                .unwrap_or_else(|| inst.span.clone());
            let suggested_prio = max_other_prio.saturating_add(1).max(1);
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_STATE_LEAK,
                    span,
                    format!(
                        "Reactor `{}` owns linear state `{} : {}` (`¬Unrestricted({})`) without a maximal-priority `shutdown` reaction consuming `{}` via destructive lens `{} / 1`.",
                        inst.decl_name, state_name, state_ty, state_ty, state_name, state_ty
                    ),
                )
                .with_repairs([
                    format!(
                        "Add `reaction cleanup priority {} (state: {} : {} / 1, triggers: (shutdown)) -> 1 {{ ... }}` to reactor `{}` so `{}` is closed/freed before termination",
                        suggested_prio, state_name, state_ty, inst.decl_name, state_ty
                    ),
                    format!(
                        "change state `{}` to an `Unrestricted` type (or `1 ⊕ {}` emptied before termination) if persistent linear ownership is unintended",
                        state_name, state_ty
                    ),
                ]),
            );
        }
    }

    // 1.3 Regular reactions declaring `state` must preserve carrier type `S_r / S_r`.
    for &rid in &inst.reactions {
        let r = &hierarchy.reactions[rid.0];
        let Some(flow) = &r.decl.state_flow else {
            continue;
        };
        if state_ty.is_unit_erased() && inst.state.is_none() {
            diags.push(
                Diagnostic::new(
                    codes::UNDECLARED_ACCESS,
                    r.decl.span.clone(),
                    format!(
                        "Reaction `{}` declares state lens `{}` on stateless reactor `{}`.",
                        r.qualified_name, flow, inst.decl_name
                    ),
                )
                .with_repairs([
                    format!(
                        "Declare `state s : {};` on reactor `{}`",
                        flow.before, inst.decl_name
                    ),
                    format!("remove `state` from reaction `{}`", r.decl.name),
                ]),
            );
            continue;
        }
        if is_pure_startup(r) {
            let expected_init = FlowType::new(PlainType::unit(), state_ty.clone());
            let expected_inv = FlowType::invariant(state_ty.clone());
            let allowed = if has_default_init {
                *flow == expected_inv || *flow == expected_init
            } else {
                *flow == expected_init
            };
            if !allowed {
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_STATE_LEAK,
                        r.decl.span.clone(),
                        format!(
                            "Startup reaction `{}` has state lens `{}`, incompatible with reactor state `{}`.",
                            r.qualified_name, flow, state_ty
                        ),
                    )
                    .with_repair(format!(
                        "Use state lens `1 / {}` (uninitialized state) or `{} / {}` (default-initialized state) on `{}`.",
                        state_ty, state_ty, state_ty, r.decl.name
                    )),
                );
            }
        } else if is_pure_shutdown(r) {
            let expected_destruct = FlowType::new(state_ty.clone(), PlainType::unit());
            let expected_inv = FlowType::invariant(state_ty.clone());
            let allowed = if state_ty.is_linear() {
                *flow == expected_destruct
            } else {
                *flow == expected_destruct || *flow == expected_inv
            };
            if !allowed {
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_STATE_LEAK,
                        r.decl.span.clone(),
                        format!(
                            "Shutdown reaction `{}` has state lens `{}`; expected `{}`.",
                            r.qualified_name, flow, expected_destruct
                        ),
                    )
                    .with_repair(format!(
                        "Change `state` on shutdown reaction `{}` to `{} / 1`.",
                        r.decl.name, state_ty
                    )),
                );
            }
        } else {
            let expected_inv = FlowType::invariant(state_ty.clone());
            if *flow != expected_inv {
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_STATE_LEAK,
                        r.decl.span.clone(),
                        format!(
                            "Regular reaction `{}` may fire zero or multiple times across tags and must preserve state carrier `{}`, but declared `{}`.",
                            r.qualified_name, expected_inv, flow
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Change `state` lens on `{}` to `{}` (encode modal typestates as a sum `Idle ⊕ Active(...)`)",
                            r.decl.name, expected_inv
                        ),
                        "move destructive `S / 1` cleanup into a `triggers: (shutdown)` reaction".to_string(),
                    ]),
                );
            }
        }
    }
}

fn check_instance_priorities(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen_priorities: BTreeMap<u32, &ReactionInstance> = BTreeMap::new();

    for &rid in &inst.reactions {
        let r = &hierarchy.reactions[rid.0];
        match r.decl.priority {
            Priority::Ordered(0) => {
                diags.push(
                    Diagnostic::new(
                        codes::PRIORITY_CONFLICT,
                        r.decl.span.clone(),
                        format!(
                            "Reaction `{}` declares `priority 0`, outside `Z⁺` (`k >= 1`).",
                            r.qualified_name
                        ),
                    )
                    .with_repairs([
                        format!("Assign a positive priority `priority 1` to `{}`", r.decl.name),
                        format!("mark `{}` as `stateless` if it touches no state or shared outputs", r.decl.name),
                    ]),
                );
            }
            Priority::Ordered(k) => {
                if let Some(prev) = seen_priorities.insert(k, r) {
                    diags.push(
                        Diagnostic::new(
                            codes::PRIORITY_CONFLICT,
                            r.decl.span.clone(),
                            format!(
                                "Reactions `{}` (at `{}`) and `{}` in reactor `{}` both declare duplicate `priority {}`.",
                                prev.decl.name, prev.decl.span, r.decl.name, inst.decl_name, k
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Assign distinct positive priorities (e.g., `priority {}` and `priority {}`) to serialize `{}` and `{}`",
                                k,
                                k + 1,
                                prev.decl.name,
                                r.decl.name
                            ),
                            "mark independent non-stateful reactions `stateless`".to_string(),
                        ]),
                    );
                }
            }
            Priority::Stateless => {
                if r.decl.state_flow.is_some() {
                    diags.push(
                        Diagnostic::new(
                            codes::PRIORITY_CONFLICT,
                            r.decl.span.clone(),
                            format!(
                                "Reaction `{}` is marked `stateless` (`P = *`) while declaring `state` access on reactor `{}`.",
                                r.qualified_name, inst.decl_name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Assign an explicit positive `priority k` to `{}` to serialize access to reactor state",
                                r.decl.name
                            ),
                            format!(
                                "remove `state` from `{}` if persistent state is unnecessary",
                                r.decl.name
                            ),
                        ]),
                    );
                }
            }
        }
    }

    // Check disjointness `(D^∨(n) ∪ H(n)) ∩ (D^∨(n') ∪ H(n')) == ∅` whenever either reaction is `stateless`.
    let n_count = inst.reactions.len();
    for i in 0..n_count {
        for j in (i + 1)..n_count {
            let r1 = &hierarchy.reactions[inst.reactions[i].0];
            let r2 = &hierarchy.reactions[inst.reactions[j].0];
            if r1.decl.priority != Priority::Stateless && r2.decl.priority != Priority::Stateless {
                continue;
            }

            let r1_ports: BTreeSet<&PortRef> = r1.decl.effects.iter().map(|e| &e.port).collect();
            let shared_port = r2
                .decl
                .effects
                .iter()
                .find(|e| r1_ports.contains(&e.port))
                .map(|e| e.port.to_string());

            let r1_acts: BTreeSet<&str> = r1.decl.actions.iter().map(|a| a.action.as_str()).collect();
            let shared_act = r2
                .decl
                .actions
                .iter()
                .find(|a| r1_acts.contains(a.action.as_str()))
                .map(|a| a.action.clone());

            if let Some(conflict_target) = shared_port.or(shared_act) {
                let stateless_r = if r2.decl.priority == Priority::Stateless {
                    r2
                } else {
                    r1
                };
                diags.push(
                    Diagnostic::new(
                        codes::PRIORITY_CONFLICT,
                        stateless_r.decl.span.clone(),
                        format!(
                            "Reaction `{}` is marked `stateless` (`P = *`), but contends with sibling reaction `{}` on writable effect/action `{}` in reactor `{}`.",
                            stateless_r.qualified_name,
                            if stateless_r.id == r1.id {
                                &r2.decl.name
                            } else {
                                &r1.decl.name
                            },
                            conflict_target,
                            inst.decl_name
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Assign distinct positive integer priorities (`priority 1`, `priority 2`) to `{}` and `{}`",
                            r1.decl.name, r2.decl.name
                        ),
                        format!(
                            "partition `{}` into two separate output ports or actions so `{}` writes disjointly",
                            conflict_target, stateless_r.decl.name
                        ),
                    ]),
                );
            }
        }
    }
}

fn check_instance_actions(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    diags: &mut Vec<Diagnostic>,
) {
    for &aid in inst.actions.values() {
        let act = &hierarchy.actions[aid.0];
        let action_label = if inst.path.is_empty() {
            format!("{}.{}", inst.decl_name, act.decl.name)
        } else {
            format!("{} (`{}.{}`)", act.qualified_name, inst.decl_name, act.decl.name)
        };

        // `specs/007-host-ffi.md` §3.2 (`E-REACTOR-INVALID-CAPACITY`):
        // - `Cap-Physical-Pos`: `physical action` with `capacity: Some(0)` is invalid (`k >= 1`).
        // - `Cap-Logical-Forbidden`: `logical action` with `capacity: Some(k)` is forbidden.
        match (act.decl.origin, act.decl.capacity) {
            (ActionOrigin::Physical, Some(0)) => {
                diags.push(
                    Diagnostic::new(
                        codes::INVALID_CAPACITY,
                        act.decl.span.clone(),
                        format!(
                            "Physical action `{}` declares `capacity: 0`; bounded physical ingress queues require `capacity >= 1` so external events can be accepted.",
                            action_label
                        ),
                    )
                    .with_repair(format!(
                        "Set a positive capacity such as `[capacity: {}]` on `{}`, or omit `capacity` to use the default (`{}`)",
                        DEFAULT_PHYSICAL_CAPACITY, act.decl.name, DEFAULT_PHYSICAL_CAPACITY
                    )),
                );
            }
            (ActionOrigin::Logical, Some(k)) => {
                diags.push(
                    Diagnostic::new(
                        codes::INVALID_CAPACITY,
                        act.decl.span.clone(),
                        format!(
                            "Logical action `{}` declares `capacity: {}`; `capacity` is valid only on `physical action` declarations (`logical action` queues are governed by deterministic tag progression rather than external ingress buffers).",
                            action_label, k
                        ),
                    )
                    .with_repairs([
                        format!("Remove `capacity: {}` from `logical action {}`", k, act.decl.name),
                        format!(
                            "change `logical action {}` to `physical action {}` if driven asynchronously from the host",
                            act.decl.name, act.decl.name
                        ),
                    ]),
                );
            }
            _ => {}
        }

        if !act.decl.payload_ty.is_linear() {
            continue;
        }

        if act.decl.policy != SpacingPolicy::Defer {
            let defer_repair = match act.decl.origin {
                ActionOrigin::Physical => {
                    let cap = act
                        .decl
                        .effective_capacity()
                        .unwrap_or(DEFAULT_PHYSICAL_CAPACITY);
                    format!(
                        "Change `policy: {}` to `policy: Defer` (backpressure at `capacity: {}` will still return excess `{}` payloads losslessly via `PushOutcome::Full`)",
                        act.decl.policy, cap, act.decl.payload_ty
                    )
                }
                ActionOrigin::Logical => format!(
                    "Change `policy: {}` to `policy: Defer` so colliding linear events are deferred to subsequent tags without loss",
                    act.decl.policy
                ),
            };
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_DROP_POLICY,
                    act.decl.span.clone(),
                    format!(
                        "Action `{}` carries linear payload `{}` (`¬Unrestricted({})`) with spacing policy `{}`. Policies `Drop` and `Replace` discard or overwrite queued events in `Q_E` on spacing collisions, leaking linear resources.",
                        act.qualified_name,
                        act.decl.payload_ty,
                        act.decl.payload_ty,
                        act.decl.policy
                    ),
                )
                .with_repairs([
                    defer_repair,
                    format!(
                        "change payload type `{}` to an `Unrestricted` type such as `!Bytes`",
                        act.decl.payload_ty
                    ),
                ]),
            );
            continue;
        }

        // `policy == Defer`: verify exact single triggered consumer in `N(r)`.
        let mut triggered_readers: Vec<(&ReactionInstance, &Span)> = Vec::new();
        for &rid in &inst.reactions {
            let r = &hierarchy.reactions[rid.0];
            for tb in &r.decl.triggers {
                if let TriggerRef::Action(ref aname) = tb.trigger {
                    if aname == &act.decl.name {
                        triggered_readers.push((r, &tb.span));
                    }
                }
            }
        }

        if triggered_readers.len() != 1 {
            let (span, violation, repairs) = if triggered_readers.is_empty() {
                (
                    act.decl.span.clone(),
                    format!(
                        "Linear action `{}` (`{}`) has 0 triggered reader reactions in reactor `{}`; queued events in `Q_E` would be dropped unconsumed when their tag fires.",
                        act.qualified_name, act.decl.payload_ty, inst.decl_name
                    ),
                    vec![
                        format!(
                            "Add a reaction in `{}` with `triggers: (x : {})` to consume every scheduled `{}` payload",
                            inst.decl_name, act.decl.name, act.decl.payload_ty
                        ),
                        format!(
                            "remove unused linear action `{}` or change its payload to an `Unrestricted` type",
                            act.decl.name
                        ),
                    ],
                )
            } else {
                let second_span = triggered_readers[1].1.clone();
                let names: Vec<String> = triggered_readers
                    .iter()
                    .map(|(r, sp)| format!("`{}` at {}", r.decl.name, sp))
                    .collect();
                (
                    second_span,
                    format!(
                        "Linear action `{}` (`{}`) triggers {} reactions ({}); linear action payloads require exact single-consumer ownership (`1` triggered reader).",
                        act.qualified_name,
                        act.decl.payload_ty,
                        triggered_readers.len(),
                        names.join(", ")
                    ),
                    vec![
                        format!(
                            "Consolidate `{}` handling into a single reaction in `{}`",
                            act.decl.name, inst.decl_name
                        ),
                        format!(
                            "change `{}` payload `{}` to an `Unrestricted` type (`!Bytes`)",
                            act.decl.name, act.decl.payload_ty
                        ),
                    ],
                )
            };
            diags.push(
                Diagnostic::new(codes::LINEAR_DROP_POLICY, span, violation).with_repairs(repairs),
            );
        }
    }
}

/// Compile-time intra-reaction state of an `OutLin(A) := 1 / (1 ⊕ A)` port capability.
#[derive(Clone, Debug, PartialEq, Eq)]
enum OutLinState {
    Unwritten,
    Written(Span),
}

struct ReactionCheckCtx<'a> {
    hierarchy: &'a FlattenedHierarchy,
    inst: &'a ReactorInstance,
    reaction: &'a ReactionInstance,
    declared_triggers: BTreeSet<TriggerRef>,
    declared_sources: BTreeSet<PortRef>,
    declared_effects: BTreeMap<PortRef, PortNodeId>,
    declared_actions: BTreeSet<String>,
    linear_effects: BTreeSet<PortRef>,
    reported_overwrite: BTreeSet<PortRef>,
    reported_physical_schedule: BTreeSet<String>,
}

fn check_reaction_scope_and_body(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    reaction: &ReactionInstance,
    diags: &mut Vec<Diagnostic>,
) {
    if reaction.decl.triggers.is_empty() {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                reaction.decl.span.clone(),
                format!(
                    "Reaction `{}` declares an empty `triggers` list (`|T(n)| >= 1` required).",
                    reaction.qualified_name
                ),
            )
            .with_repair(format!(
                "Add at least one input port, child output port, action, `startup`, or `shutdown` trigger to `{}`.",
                reaction.decl.name
            )),
        );
    }

    let mut declared_triggers = BTreeSet::new();
    let mut trigger_ports = BTreeSet::new();
    for tb in &reaction.decl.triggers {
        declared_triggers.insert(tb.trigger.clone());
        match &tb.trigger {
            TriggerRef::Startup | TriggerRef::Shutdown => {}
            TriggerRef::Port(pref) => {
                trigger_ports.insert(pref.clone());
                validate_readable_port(hierarchy, inst, reaction, pref, &tb.span, diags);
            }
            TriggerRef::Action(aname) => {
                if !inst.actions.contains_key(aname) {
                    diags.push(
                        Diagnostic::new(
                            codes::UNDECLARED_ACCESS,
                            tb.span.clone(),
                            format!(
                                "Reaction `{}` triggers on unknown action `{}` in reactor `{}`.",
                                reaction.qualified_name, aname, inst.decl_name
                            ),
                        )
                        .with_repair(format!(
                            "Declare `logical action {} : <Type>;` on reactor `{}`.",
                            aname, inst.decl_name
                        )),
                    );
                }
            }
        }
    }

    let mut declared_sources = BTreeSet::new();
    for sb in &reaction.decl.sources {
        declared_sources.insert(sb.port.clone());
        if trigger_ports.contains(&sb.port) {
            diags.push(
                Diagnostic::new(
                    codes::UNDECLARED_ACCESS,
                    sb.span.clone(),
                    format!(
                        "Port `{}` is bound in both `triggers` and `sources` of reaction `{}`.",
                        sb.port, reaction.qualified_name
                    ),
                )
                .with_repair(format!(
                    "Keep `{}` in `triggers` only and remove the duplicate `sources` binding.",
                    sb.port
                )),
            );
        }
        if let Some(pid) = validate_readable_port(hierarchy, inst, reaction, &sb.port, &sb.span, diags) {
            let p_inst = &hierarchy.ports[pid.0];
            if p_inst.ty.is_linear() {
                // `NEG-04A`: Linear port bound in non-triggering `sources`!
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_UNTRIGGERED,
                        sb.span.clone(),
                        format!(
                            "Linear port `{} : {}` (`¬Unrestricted({})`) is bound in non-triggering `sources` of reaction `{}`. If `{}` is `Present` at tag `g` while `triggers` are `Absent`, `{}` will not execute and the `{}` resource will leak at tag reset.",
                            sb.port,
                            p_inst.ty,
                            p_inst.ty,
                            reaction.qualified_name,
                            sb.port,
                            reaction.decl.name,
                            p_inst.ty
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Move `{}` into `triggers` of reaction `{}` so every arriving `{}` schedules `{}` and is consumed",
                            sb.port, reaction.decl.name, p_inst.ty, reaction.decl.name
                        ),
                        format!(
                            "change port `{}` to an `Unrestricted` type such as `!Bytes`",
                            sb.port
                        ),
                    ]),
                );
            }
        }
    }

    let mut declared_effects = BTreeMap::new();
    let mut linear_effects = BTreeSet::new();
    for eb in &reaction.decl.effects {
        if let Some(pid) = validate_writable_port(hierarchy, inst, reaction, &eb.port, &eb.span, diags) {
            declared_effects.insert(eb.port.clone(), pid);
            if hierarchy.ports[pid.0].ty.is_linear() {
                linear_effects.insert(eb.port.clone());
            }
        }
    }

    let mut declared_actions = BTreeSet::new();
    let mut reported_physical_schedule = BTreeSet::new();
    for ab in &reaction.decl.actions {
        let Some(&aid) = inst.actions.get(&ab.action) else {
            diags.push(
                Diagnostic::new(
                    codes::UNDECLARED_ACCESS,
                    ab.span.clone(),
                    format!(
                        "Reaction `{}` declares `actions` capability for unknown action `{}` in reactor `{}`.",
                        reaction.qualified_name, ab.action, inst.decl_name
                    ),
                )
                .with_repair(format!(
                    "Declare `logical action {} : <Type>;` on reactor `{}`.",
                    ab.action, inst.decl_name
                )),
            );
            continue;
        };
        declared_actions.insert(ab.action.clone());
        let act = &hierarchy.actions[aid.0];
        if act.decl.origin == ActionOrigin::Physical
            && reported_physical_schedule.insert(ab.action.clone())
        {
            emit_physical_schedule(inst, reaction, &act.decl, true, &ab.span, diags);
        }
    }

    let mut init_lin_map = BTreeMap::new();
    for p in &linear_effects {
        init_lin_map.insert(p.clone(), OutLinState::Unwritten);
    }

    let mut ctx = ReactionCheckCtx {
        hierarchy,
        inst,
        reaction,
        declared_triggers,
        declared_sources,
        declared_effects,
        declared_actions,
        linear_effects,
        reported_overwrite: BTreeSet::new(),
        reported_physical_schedule,
    };

    let final_lin_map = check_block(&mut ctx, &reaction.decl.body.block, init_lin_map, diags);

    // Every `OutLin(A) := 1 / (1 ⊕ A)` effect must end in `Written` (`1 ⊕ A`) at reaction exit.
    for (port, st) in final_lin_map {
        if st == OutLinState::Unwritten && !ctx.reported_overwrite.contains(&port) {
            let pid = ctx.declared_effects[&port];
            let p_ty = &hierarchy.ports[pid.0].ty;
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_OVERWRITE,
                    reaction.decl.span.clone(),
                    format!(
                        "Linear output capability `{}` (`OutLin({}) = 1 / (1 ⊕ {})`) in reaction `{}` exits with unwritten pre-type `1` instead of `1 ⊕ {}`.",
                        port, p_ty, p_ty, reaction.qualified_name, p_ty
                    ),
                )
                .with_repairs([
                    format!(
                        "Call `send(~{}, val)` inside `{}` to emit a `{}` value",
                        port, reaction.decl.name, p_ty
                    ),
                    format!(
                        "call `omit(~{})` to explicitly mark `{}` as `Absent` (`inl(*)`) on this path",
                        port, port
                    ),
                ]),
            );
        }
    }
}

fn validate_readable_port(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    reaction: &ReactionInstance,
    port_ref: &PortRef,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) -> Option<PortNodeId> {
    let Some(pid) = hierarchy.resolve_port_ref(inst.id, port_ref) else {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` references non-existent port `{}` in reactor `{}`.",
                    reaction.qualified_name, port_ref, inst.decl_name
                ),
            )
            .with_repair(format!(
                "Declare port `{}` on `{}` or its child reactor.",
                port_ref, inst.decl_name
            )),
        );
        return None;
    };
    let p_inst = &hierarchy.ports[pid.0];
    let readable = match port_ref {
        PortRef::Local(_) => p_inst.direction == PortDirection::Input,
        PortRef::Child { .. } => p_inst.direction == PortDirection::Output,
    };
    if !readable {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Port `{}` is writable (`DstPorts`), not readable (`SrcPorts`), in reaction `{}`.",
                    port_ref, reaction.qualified_name
                ),
            )
            .with_repair(format!(
                "Move `{}` into `effects` of reaction `{}` if `{}` intends to write to it.",
                port_ref, reaction.decl.name, reaction.decl.name
            )),
        );
        return None;
    }
    Some(pid)
}

fn validate_writable_port(
    hierarchy: &FlattenedHierarchy,
    inst: &ReactorInstance,
    reaction: &ReactionInstance,
    port_ref: &PortRef,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) -> Option<PortNodeId> {
    let Some(pid) = hierarchy.resolve_port_ref(inst.id, port_ref) else {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` declares `effects` on non-existent port `{}` in reactor `{}`.",
                    reaction.qualified_name, port_ref, inst.decl_name
                ),
            )
            .with_repair(format!(
                "Declare `output {} : <Type>;` on `{}` or an `input` port on the target child.",
                port_ref, inst.decl_name
            )),
        );
        return None;
    };
    let p_inst = &hierarchy.ports[pid.0];
    let writable = match port_ref {
        PortRef::Local(_) => p_inst.direction == PortDirection::Output,
        PortRef::Child { .. } => p_inst.direction == PortDirection::Input,
    };
    if !writable {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Port `{}` is a readable source port (`SrcPorts`), not a writable destination port (`DstPorts`), in reaction `{}`.",
                    port_ref, reaction.qualified_name
                ),
            )
            .with_repair(format!(
                "Move `{}` from `effects` to `triggers` or `sources` of reaction `{}`.",
                port_ref, reaction.decl.name
            )),
        );
        return None;
    }
    Some(pid)
}

fn check_block(
    ctx: &mut ReactionCheckCtx<'_>,
    block: &ReactionBlock,
    mut lin_map: BTreeMap<PortRef, OutLinState>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<PortRef, OutLinState> {
    for op in &block.ops {
        match op {
            ReactionOp::PrimOp { .. }
            | ReactionOp::CallStepProc { .. }
            | ReactionOp::InspectTag { .. }
            | ReactionOp::UnpackInl { .. }
            | ReactionOp::UnpackInr { .. } => {}
            ReactionOp::WriteState { span, .. } => {
                if ctx.reaction.decl.state_flow.is_none() {
                    emit_undeclared_state(ctx, span, diags);
                }
            }
            ReactionOp::SendPort { port, span, .. } => {
                check_linear_port_write(ctx, port, span, "send", &mut lin_map, diags);
            }
            ReactionOp::OmitPort { port, span } => {
                check_linear_port_write(ctx, port, span, "omit", &mut lin_map, diags);
            }
            ReactionOp::SetSharedPort { port, span, .. } => {
                let Some(&pid) = ctx.declared_effects.get(port) else {
                    emit_undeclared_port_access(ctx, port, AccessKind::Write, span, diags);
                    continue;
                };
                let p_ty = &ctx.hierarchy.ports[pid.0].ty;
                if p_ty.is_linear() {
                    ctx.reported_overwrite.insert(port.clone());
                    diags.push(
                        Diagnostic::new(
                            codes::LINEAR_OVERWRITE,
                            span.clone(),
                            format!(
                                "Cannot call `set(~{}, ...)` on linear port `{} : {}` (`OutLin({}) = 1 / (1 ⊕ {})`); `set` requires `OutShare` (`Unrestricted`).",
                                port, port, p_ty, p_ty, p_ty
                            ),
                        )
                        .with_repairs([
                            format!("Replace `set(~{}, val)` with single-write `send(~{}, val)`", port, port),
                            format!("change `{}` payload `{}` to an `Unrestricted` type (`!Bytes`)", port, p_ty),
                        ]),
                    );
                }
            }
            ReactionOp::ScheduleAction { action, span, .. } => {
                check_action_schedule_op(ctx, action, span, diags);
            }
            ReactionOp::AccessSymbol { target, kind, span } => {
                match target {
                    ReactionTarget::State(_) => {
                        if ctx.reaction.decl.state_flow.is_none() {
                            emit_undeclared_state(ctx, span, diags);
                        }
                    }
                    ReactionTarget::Port(port) => {
                        let ok = match kind {
                            AccessKind::Read => {
                                ctx.declared_triggers.contains(&TriggerRef::Port(port.clone()))
                                    || ctx.declared_sources.contains(port)
                            }
                            AccessKind::Write | AccessKind::Schedule => {
                                ctx.declared_effects.contains_key(port)
                            }
                        };
                        if !ok {
                            emit_undeclared_port_access(ctx, port, *kind, span, diags);
                        }
                    }
                    ReactionTarget::Action(action) => {
                        match kind {
                            AccessKind::Read => {
                                if !ctx
                                    .declared_triggers
                                    .contains(&TriggerRef::Action(action.clone()))
                                {
                                    emit_undeclared_action_access(ctx, action, *kind, span, diags);
                                }
                            }
                            AccessKind::Write | AccessKind::Schedule => {
                                check_action_schedule_op(ctx, action, span, diags);
                            }
                        }
                    }
                }
            }
            ReactionOp::CaptureInClosure {
                closure_label,
                captured,
                span,
            } => {
                emit_closure_escape(ctx, closure_label, captured, span, diags);
            }
        }
    }

    match &block.end {
        ReactionEnd::Done => lin_map,
        ReactionEnd::SwitchCmp {
            on_true,
            on_false,
            span,
            ..
        } => {
            let true_map = check_block(ctx, on_true, lin_map.clone(), diags);
            let false_map = check_block(ctx, on_false, lin_map, diags);
            let mut merged = BTreeMap::new();
            for port in &ctx.linear_effects {
                let st_t = true_map.get(port).cloned().unwrap_or(OutLinState::Unwritten);
                let st_f = false_map.get(port).cloned().unwrap_or(OutLinState::Unwritten);
                match (&st_t, &st_f) {
                    (OutLinState::Written(sp), OutLinState::Written(_)) => {
                        merged.insert(port.clone(), OutLinState::Written(sp.clone()));
                    }
                    (OutLinState::Unwritten, OutLinState::Unwritten) => {
                        merged.insert(port.clone(), OutLinState::Unwritten);
                    }
                    (OutLinState::Written(w_sp), OutLinState::Unwritten)
                    | (OutLinState::Unwritten, OutLinState::Written(w_sp)) => {
                        if !ctx.reported_overwrite.contains(port) {
                            ctx.reported_overwrite.insert(port.clone());
                            let pid = ctx.declared_effects[port];
                            let p_ty = &ctx.hierarchy.ports[pid.0].ty;
                            diags.push(
                                Diagnostic::new(
                                    codes::LINEAR_OVERWRITE,
                                    span.clone(),
                                    format!(
                                        "Linear output capability `{}` (`OutLin({}) = 1 / (1 ⊕ {})`) is written on one branch (at {}) but left unwritten (`1`) on the complementary branch in reaction `{}`.",
                                        port, p_ty, p_ty, w_sp, ctx.reaction.qualified_name
                                    ),
                                )
                                .with_repairs([
                                    format!(
                                        "Call `omit(~{})` on the branch that does not emit a `{}` so both branches produce `1 ⊕ {}`",
                                        port, p_ty, p_ty
                                    ),
                                    format!(
                                        "call `send(~{}, val)` on the complementary branch",
                                        port
                                    ),
                                ]),
                            );
                        }
                        merged.insert(port.clone(), OutLinState::Written(w_sp.clone()));
                    }
                }
            }
            merged
        }
    }
}

fn check_linear_port_write(
    ctx: &mut ReactionCheckCtx<'_>,
    port: &PortRef,
    span: &Span,
    op_name: &str,
    lin_map: &mut BTreeMap<PortRef, OutLinState>,
    diags: &mut Vec<Diagnostic>,
) {
    let Some(&pid) = ctx.declared_effects.get(port) else {
        emit_undeclared_port_access(ctx, port, AccessKind::Write, span, diags);
        return;
    };
    let p_ty = &ctx.hierarchy.ports[pid.0].ty;
    if !p_ty.is_linear() {
        diags.push(
            Diagnostic::new(
                codes::LINEAR_OVERWRITE,
                span.clone(),
                format!(
                    "`{}(~{}, ...)` requires a linear `OutLin` port, but `{}` has unrestricted type `{}` (`OutShare({})`).",
                    op_name, port, port, p_ty, p_ty
                ),
            )
            .with_repair(format!(
                "Use `set(~{}, val)` (or leave `{}` untouched for `Absent`) on unrestricted port `{}`.",
                port, port, port
            )),
        );
        return;
    }

    match lin_map.get(port) {
        Some(OutLinState::Written(prev_span)) => {
            ctx.reported_overwrite.insert(port.clone());
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_OVERWRITE,
                    span.clone(),
                    format!(
                        "Linear output capability `{}` (`OutLin({}) = 1 / (1 ⊕ {})`) was already written at {} (`{} : 1 ⊕ {}`) and cannot be written again at tag `g` without overwriting and leaking the first `{}`.",
                        port, p_ty, p_ty, prev_span, port, p_ty, p_ty
                    ),
                )
                .with_repairs([
                    format!(
                        "Emit at most one `send(~{}, ...)` per tag and buffer additional `{}` items via a `logical action next_pkt : {} [policy: Defer]` scheduled for `(t, m + 1)`",
                        port, p_ty, p_ty
                    ),
                    format!(
                        "declare two separate output ports `{}1 : {}, {}2 : {}` on reactor `{}`",
                        port, p_ty, port, p_ty, ctx.inst.decl_name
                    ),
                ]),
            );
        }
        _ => {
            lin_map.insert(port.clone(), OutLinState::Written(span.clone()));
        }
    }
}

fn emit_undeclared_state(
    ctx: &ReactionCheckCtx<'_>,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(st) = &ctx.inst.state {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` accesses state `{}` of enclosing reactor `{}` without declaring `state` in its header.",
                    ctx.reaction.qualified_name, st.name, ctx.inst.decl_name
                ),
            )
            .with_repairs([
                format!(
                    "Add `state: {} : {} / {}` and an ordered `priority k` to the signature of reaction `{}`",
                    st.name, st.ty, st.ty, ctx.reaction.decl.name
                ),
                format!(
                    "remove the state access inside `{}` if `{}` is meant to be stateless",
                    ctx.reaction.decl.name, ctx.reaction.decl.name
                ),
            ]),
        );
    } else {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` attempts to access `state`, but enclosing reactor `{}` declares no state.",
                    ctx.reaction.qualified_name, ctx.inst.decl_name
                ),
            )
            .with_repair(format!(
                "Declare `state s : <Type>;` on reactor `{}` and `state: s : <Type> / <Type>` on reaction `{}`.",
                ctx.inst.decl_name, ctx.reaction.decl.name
            )),
        );
    }
}

fn emit_undeclared_port_access(
    ctx: &ReactionCheckCtx<'_>,
    port: &PortRef,
    kind: AccessKind,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(pid) = ctx.hierarchy.resolve_port_ref(ctx.inst.id, port) {
        let p_inst = &ctx.hierarchy.ports[pid.0];
        match kind {
            AccessKind::Write | AccessKind::Schedule => {
                let cap_str = if p_inst.ty.is_linear() {
                    format!("OutLin({})", p_inst.ty)
                } else {
                    format!("OutShare({})", p_inst.ty)
                };
                diags.push(
                    Diagnostic::new(
                        codes::UNDECLARED_ACCESS,
                        span.clone(),
                        format!(
                            "Reaction `{}` accesses port `{}` of enclosing reactor `{}` without declaring `{}` in `effects`, hiding causal edge `{} -> {}` from `γ_N`.",
                            ctx.reaction.qualified_name,
                            port,
                            ctx.inst.decl_name,
                            port,
                            ctx.reaction.decl.name,
                            port
                        ),
                    )
                    .with_repair(format!(
                        "Add `effects: ({} : {})` to the signature of reaction `{}`.",
                        port, cap_str, ctx.reaction.decl.name
                    )),
                );
            }
            AccessKind::Read => {
                let repair = if p_inst.ty.is_linear() {
                    format!(
                        "Add `{}` to `triggers` of reaction `{}` (linear ports cannot appear in non-triggering `sources`).",
                        port, ctx.reaction.decl.name
                    )
                } else {
                    format!(
                        "Add `{}` to `triggers` (if `{}` should schedule `{}`) or `sources: (x : Maybe({}))` of reaction `{}`.",
                        port, port, ctx.reaction.decl.name, p_inst.ty, ctx.reaction.decl.name
                    )
                };
                diags.push(
                    Diagnostic::new(
                        codes::UNDECLARED_ACCESS,
                        span.clone(),
                        format!(
                            "Reaction `{}` reads port `{}` of enclosing reactor `{}` without declaring `{}` in `triggers` or `sources`, hiding causal edge `{} -> {}` from `γ_N`.",
                            ctx.reaction.qualified_name,
                            port,
                            ctx.inst.decl_name,
                            port,
                            port,
                            ctx.reaction.decl.name
                        ),
                    )
                    .with_repair(repair),
                );
            }
        }
    } else {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` accesses unknown port `{}` in reactor `{}`.",
                    ctx.reaction.qualified_name, port, ctx.inst.decl_name
                ),
            )
            .with_repair(format!(
                "Declare port `{}` on reactor `{}` and list it in reaction `{}`'s header.",
                port, ctx.inst.decl_name, ctx.reaction.decl.name
            )),
        );
    }
}

fn check_action_schedule_op(
    ctx: &mut ReactionCheckCtx<'_>,
    action: &str,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(&aid) = ctx.inst.actions.get(action) {
        let act = &ctx.hierarchy.actions[aid.0];
        if act.decl.origin == ActionOrigin::Physical {
            if ctx.reported_physical_schedule.insert(action.to_string()) {
                emit_physical_schedule(ctx.inst, ctx.reaction, &act.decl, false, span, diags);
            }
            return;
        }
    }
    if !ctx.declared_actions.contains(action) {
        emit_undeclared_action_access(ctx, action, AccessKind::Schedule, span, diags);
    }
}

fn emit_physical_schedule(
    inst: &ReactorInstance,
    reaction: &ReactionInstance,
    act_decl: &ActionDecl,
    from_header: bool,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    let rxn_display = if inst.path.is_empty() {
        format!("{}.{}", inst.decl_name, reaction.decl.name)
    } else {
        reaction.qualified_name.clone()
    };
    let mut attr_parts = Vec::new();
    if act_decl.min_delay > 0 {
        attr_parts.push(format!("min_delay: {}", act_decl.min_delay));
    }
    if act_decl.min_spacing > 0 {
        attr_parts.push(format!("min_spacing: {}", act_decl.min_spacing));
    }
    attr_parts.push(format!("policy: {}", act_decl.policy));
    let attrs_str = format!(" [{}]", attr_parts.join(", "));
    let alt_name = match act_decl.name.strip_prefix("rx_") {
        Some(rest) if !rest.is_empty() => format!("retry_{rest}"),
        _ => format!("retry_{}", act_decl.name),
    };

    let violation = if from_header {
        format!(
            "Reaction `{}` binds `{} : ActCap({})`, but `{}` is declared as a `physical action` (`ActionOrigin::Physical`). Physical actions belong to `A_P` and may only be pushed from the host boundary via `try_push_physical` and observed in `triggers`.",
            rxn_display, act_decl.name, act_decl.payload_ty, act_decl.name
        )
    } else {
        format!(
            "Reaction `{}` calls `schedule(~{}, ...)`, but `{}` is declared as a `physical action` (`ActionOrigin::Physical`). Physical actions belong to `A_P` and may only be pushed from the host boundary via `try_push_physical` and observed in `triggers`.",
            rxn_display, act_decl.name, act_decl.name
        )
    };

    diags.push(
        Diagnostic::new(codes::PHYSICAL_SCHEDULE, span.clone(), violation)
            .with_repairs([
                format!(
                    "Change `physical action {name}` to `logical action {name} : {ty}{attrs};` if `{name}` is scheduled internally",
                    name = act_decl.name,
                    ty = act_decl.payload_ty,
                    attrs = attrs_str
                ),
                format!(
                    "keep `physical action {name}` for host ingress and declare a separate `logical action {alt} : {ty}{attrs};` for intra-reactor `schedule(~{alt}, ...)`",
                    name = act_decl.name,
                    alt = alt_name,
                    ty = act_decl.payload_ty,
                    attrs = attrs_str
                ),
            ])
            .with_blind_spot(PHYSICAL_SCHEDULE_BLIND_SPOT),
    );
}

fn emit_undeclared_action_access(
    ctx: &ReactionCheckCtx<'_>,
    action: &str,
    kind: AccessKind,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(&aid) = ctx.inst.actions.get(action) {
        let a_inst = &ctx.hierarchy.actions[aid.0];
        let clause = match kind {
            AccessKind::Read => format!("triggers: (x : {})", action),
            AccessKind::Write | AccessKind::Schedule => {
                format!("actions: ({} : ActCap({}))", action, a_inst.decl.payload_ty)
            }
        };
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` accesses action `{}` of enclosing reactor `{}` without declaring `{}` in its header.",
                    ctx.reaction.qualified_name, action, ctx.inst.decl_name, action
                ),
            )
            .with_repair(format!(
                "Add `{}` to the signature of reaction `{}`.",
                clause, ctx.reaction.decl.name
            )),
        );
    } else {
        diags.push(
            Diagnostic::new(
                codes::UNDECLARED_ACCESS,
                span.clone(),
                format!(
                    "Reaction `{}` accesses unknown action `{}` in reactor `{}`.",
                    ctx.reaction.qualified_name, action, ctx.inst.decl_name
                ),
            )
            .with_repair(format!(
                "Declare `logical action {} : <Type>;` on reactor `{}` and list it on reaction `{}`.",
                action, ctx.inst.decl_name, ctx.reaction.decl.name
            )),
        );
    }
}

fn emit_closure_escape(
    ctx: &ReactionCheckCtx<'_>,
    closure_label: &str,
    captured: &ReactionTarget,
    span: &Span,
    diags: &mut Vec<Diagnostic>,
) {
    let cap_desc = match captured {
        ReactionTarget::State(s) => format!("state lens `{}`", s),
        ReactionTarget::Port(p) => {
            if let Some(pid) = ctx.hierarchy.resolve_port_ref(ctx.inst.id, p) {
                let ty = &ctx.hierarchy.ports[pid.0].ty;
                if ty.is_linear() {
                    format!("reaction effect capability `{}` (`OutLin({})`)", p, ty)
                } else {
                    format!("reaction effect capability `{}` (`OutShare({})`)", p, ty)
                }
            } else {
                format!("port capability `{}`", p)
            }
        }
        ReactionTarget::Action(a) => {
            if let Some(&aid) = ctx.inst.actions.get(a) {
                let ty = &ctx.hierarchy.actions[aid.0].decl.payload_ty;
                format!("action capability `{}` (`ActCap({})`)", a, ty)
            } else {
                format!("action capability `{}`", a)
            }
        }
    };

    diags.push(
        Diagnostic::new(
            codes::CLOSURE_ESCAPE,
            span.clone(),
            format!(
                "Closure `{}` captures {}. Reaction state lenses, port capabilities, and action handles are tag-scoped `Flow` parameters (`B / B'`) and cannot escape in closures or payloads (`T01`).",
                closure_label, cap_desc
            ),
        )
        .with_repairs([
            format!(
                "Send plain data over a port to `{}` and perform the `{}` operation inside a declared reaction triggered by that port",
                ctx.inst.decl_name, captured
            ),
            format!(
                "compute the plain value eagerly inside `{}` before invoking `send`, `set`, or `schedule`",
                ctx.reaction.decl.name
            ),
        ]),
    );
}

fn check_port_topology_ownership(
    hierarchy: &FlattenedHierarchy,
    diags: &mut Vec<Diagnostic>,
) -> OwnershipSummary {
    let mut incoming_wires: BTreeMap<PortNodeId, Vec<(PortNodeId, Span)>> = BTreeMap::new();
    let mut outgoing_wires: BTreeMap<PortNodeId, Vec<(PortNodeId, Span)>> = BTreeMap::new();
    for w in &hierarchy.wires {
        incoming_wires
            .entry(w.dst)
            .or_default()
            .push((w.src, w.span.clone()));
        outgoing_wires
            .entry(w.src)
            .or_default()
            .push((w.dst, w.span.clone()));
    }

    let mut reaction_writers: BTreeMap<PortNodeId, Vec<(ReactionNodeId, Span)>> = BTreeMap::new();
    let mut direct_readers: BTreeMap<PortNodeId, Vec<(ReactionNodeId, ReaderKind, Span)>> =
        BTreeMap::new();

    for r in &hierarchy.reactions {
        for tb in &r.decl.triggers {
            if let TriggerRef::Port(ref pref) = tb.trigger {
                if let Some(pid) = hierarchy.resolve_port_ref(r.owner, pref) {
                    direct_readers.entry(pid).or_default().push((
                        r.id,
                        ReaderKind::Trigger,
                        tb.span.clone(),
                    ));
                }
            }
        }
        for sb in &r.decl.sources {
            if let Some(pid) = hierarchy.resolve_port_ref(r.owner, &sb.port) {
                direct_readers.entry(pid).or_default().push((
                    r.id,
                    ReaderKind::Source,
                    sb.span.clone(),
                ));
            }
        }
        for eb in &r.decl.effects {
            if let Some(pid) = hierarchy.resolve_port_ref(r.owner, &eb.port) {
                reaction_writers
                    .entry(pid)
                    .or_default()
                    .push((r.id, eb.span.clone()));
            }
        }
    }

    let mut wire_driver = BTreeMap::new();
    let mut writers_summary: BTreeMap<PortNodeId, Vec<ReactionNodeId>> = BTreeMap::new();

    // Check Driver Exclusivity (`E-REACTOR-PORT-DRIVER-CONFLICT`) and Linear Single-Writer (`E-REACTOR-LINEAR-MULTIWRITER`).
    for p in &hierarchy.ports {
        let w_in = incoming_wires.get(&p.id).map(Vec::as_slice).unwrap_or(&[]);
        let r_wr = reaction_writers.get(&p.id).map(Vec::as_slice).unwrap_or(&[]);

        if let Some((src_pid, _)) = w_in.first() {
            wire_driver.insert(p.id, *src_pid);
        }
        if !r_wr.is_empty() {
            writers_summary.insert(p.id, r_wr.iter().map(|(rid, _)| *rid).collect());
        }

        if w_in.len() >= 2 {
            let (first_src, first_sp) = &w_in[0];
            let (second_src, second_sp) = &w_in[1];
            diags.push(
                Diagnostic::new(
                    codes::PORT_DRIVER_CONFLICT,
                    second_sp.clone(),
                    format!(
                        "Port `{}` has {} incoming connections (`{}` at {}, `{}` at {}); every port allows at most 1 incoming wire.",
                        p.qualified_name,
                        w_in.len(),
                        hierarchy.ports[first_src.0].qualified_name,
                        first_sp,
                        hierarchy.ports[second_src.0].qualified_name,
                        second_sp
                    ),
                )
                .with_repairs([
                    format!(
                        "Remove the duplicate connection to `{}`",
                        p.qualified_name
                    ),
                    "introduce a merger child reactor with separate input ports".to_string(),
                ]),
            );
        } else if !w_in.is_empty() && !r_wr.is_empty() {
            let (src_pid, w_sp) = &w_in[0];
            let (rid, r_sp) = &r_wr[0];
            diags.push(
                Diagnostic::new(
                    codes::PORT_DRIVER_CONFLICT,
                    r_sp.clone(),
                    format!(
                        "Port `{}` is driven both by incoming wire `{} -> {}` (at {}) and by reaction `{}` `effects` (at {}).",
                        p.qualified_name,
                        hierarchy.ports[src_pid.0].qualified_name,
                        p.qualified_name,
                        w_sp,
                        hierarchy.reactions[rid.0].qualified_name,
                        r_sp
                    ),
                )
                .with_repairs([
                    format!(
                        "Remove `{} -> {}` if reaction `{}` owns driving `{}`",
                        hierarchy.ports[src_pid.0].qualified_name,
                        p.qualified_name,
                        hierarchy.reactions[rid.0].qualified_name,
                        p.qualified_name
                    ),
                    format!(
                        "remove `{}` from `effects` of reaction `{}`",
                        p.name, hierarchy.reactions[rid.0].decl.name
                    ),
                ]),
            );
        }

        if p.ty.is_linear() && r_wr.len() >= 2 {
            let (r1, sp1) = &r_wr[0];
            let (r2, sp2) = &r_wr[1];
            diags.push(
                Diagnostic::new(
                    codes::LINEAR_MULTIWRITER,
                    sp2.clone(),
                    format!(
                        "Linear port `{} : {}` (`¬Unrestricted({})`) has {} writer reactions (`{}` at {}, `{}` at {}); a lower-priority reaction would overwrite and leak an earlier linear payload at tag `g`.",
                        p.qualified_name,
                        p.ty,
                        p.ty,
                        r_wr.len(),
                        hierarchy.reactions[r1.0].qualified_name,
                        sp1,
                        hierarchy.reactions[r2.0].qualified_name,
                        sp2
                    ),
                )
                .with_repairs([
                    format!(
                        "Declare separate linear output ports for `{}` and `{}`",
                        hierarchy.reactions[r1.0].decl.name, hierarchy.reactions[r2.0].decl.name
                    ),
                    format!(
                        "merge `{}` and `{}` into one reaction with disjunctive `triggers`",
                        hierarchy.reactions[r1.0].decl.name, hierarchy.reactions[r2.0].decl.name
                    ),
                ]),
            );
        }
    }

    // Compute transitive `Readers(q)` for all source ports `q` (`incoming_wires[q]` empty).
    let mut transitive_readers: BTreeMap<PortNodeId, Vec<ResolvedReader>> = BTreeMap::new();
    for q in &hierarchy.ports {
        if incoming_wires.contains_key(&q.id) {
            continue;
        }
        let mut readers = Vec::new();
        let mut visited = BTreeSet::new();
        collect_transitive_readers(
            hierarchy,
            q.id,
            None,
            &outgoing_wires,
            &direct_readers,
            &mut visited,
            &mut readers,
        );

        let is_root_input = q.owner == hierarchy.root_id && q.direction == PortDirection::Input;
        let is_reaction_driven = reaction_writers.contains_key(&q.id);

        if q.ty.is_linear() && (is_root_input || is_reaction_driven) {
            if readers.len() > 1 {
                let second_span = readers[1].span.clone();
                let desc: Vec<String> = readers
                    .iter()
                    .map(|rd| {
                        format!(
                            "`{}` at {}",
                            hierarchy.ports[rd.endpoint_port.0].qualified_name, rd.span
                        )
                    })
                    .collect();
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_FANOUT,
                        second_span,
                        format!(
                            "Linear port `{}` of type `{}` (`¬Unrestricted({})`) fans out to {} downstream consumers ({}). Linear move ports require `|Readers| == 1` to avoid aliasing or runtime reference counting.",
                            q.qualified_name,
                            q.ty,
                            q.ty,
                            readers.len(),
                            desc.join(", ")
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Freeze the payload to a sharable type (`!Bytes` via `freeze_buf`) and change port types from `{}` to `!Bytes`",
                            q.ty
                        ),
                        format!(
                            "chain the downstream consumers as a 1-to-1 linear `{}` pipeline",
                            q.ty
                        ),
                        format!(
                            "declare distinct output ports `{}1 : {}, {}2 : {}` on `{}` and explicitly clone the resource before sending",
                            q.name,
                            q.ty,
                            q.name,
                            q.ty,
                            hierarchy.instances[q.owner.0].decl_name
                        ),
                    ]),
                );
            } else if readers.is_empty() {
                let span = reaction_writers
                    .get(&q.id)
                    .and_then(|v| v.first().map(|(_, sp)| sp.clone()))
                    .unwrap_or_else(|| q.span.clone());
                diags.push(
                    Diagnostic::new(
                        codes::LINEAR_UNCONNECTED,
                        span,
                        format!(
                            "Linear port `{} : {}` (`¬Unrestricted({})`) has `|Readers| == 0` (unconnected/unconsumed); any emitted `{}` at tag `g` would leak when ephemeral ports reset.",
                            q.qualified_name, q.ty, q.ty, q.ty
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Connect `{}` to exactly one downstream reaction `triggers` port (or root `output` port)",
                            q.qualified_name
                        ),
                        format!(
                            "consume/free the `{}` value inside the producer reaction instead of sending it over `{}`",
                            q.ty, q.qualified_name
                        ),
                    ]),
                );
            }
        }

        transitive_readers.insert(q.id, readers);
    }

    OwnershipSummary {
        wire_driver,
        reaction_writers: writers_summary,
        transitive_readers,
    }
}

fn collect_transitive_readers(
    hierarchy: &FlattenedHierarchy,
    curr: PortNodeId,
    incoming_wire_span: Option<&Span>,
    outgoing_wires: &BTreeMap<PortNodeId, Vec<(PortNodeId, Span)>>,
    direct_readers: &BTreeMap<PortNodeId, Vec<(ReactionNodeId, ReaderKind, Span)>>,
    visited: &mut BTreeSet<PortNodeId>,
    out: &mut Vec<ResolvedReader>,
) {
    if !visited.insert(curr) {
        return;
    }

    if let Some(r_list) = direct_readers.get(&curr) {
        for (rid, kind, bind_span) in r_list {
            let span = incoming_wire_span.cloned().unwrap_or_else(|| bind_span.clone());
            out.push(ResolvedReader {
                endpoint_port: curr,
                reaction: Some(*rid),
                kind: *kind,
                span,
            });
        }
    }

    let p_inst = &hierarchy.ports[curr.0];
    if p_inst.owner == hierarchy.root_id && p_inst.direction == PortDirection::Output {
        let span = incoming_wire_span
            .cloned()
            .unwrap_or_else(|| p_inst.span.clone());
        out.push(ResolvedReader {
            endpoint_port: curr,
            reaction: None,
            kind: ReaderKind::RootOutput,
            span,
        });
    }

    if let Some(nexts) = outgoing_wires.get(&curr) {
        for (dst, wire_sp) in nexts {
            collect_transitive_readers(
                hierarchy,
                *dst,
                Some(wire_sp),
                outgoing_wires,
                direct_readers,
                visited,
                out,
            );
        }
    }
}
