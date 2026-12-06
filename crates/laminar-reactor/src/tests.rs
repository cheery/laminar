//! Automated positive (`POS-01`..`POS-04`) and negative (`NEG-01`..`NEG-05` + all
//! `E-REACTOR-*` error codes) verification and lowering tests for `laminar-reactor`
//! (`specs/002-reactor-ownership.md`).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{
    CmpOp, FlowType, LpvmBody, LpvmEnd, LpvmModule, LpvmProc, LpvmVal, ParamType, PlainType,
    RetType, Span, TypedReg,
};

use crate::{
    can_run_now, clamp_physical_floor, codes, compile_module, compute_reactor_feedthrough,
    verify_module, AccessKind, ActionCapBinding, ActionDecl, ActionOrigin, ChildDecl, Connection,
    EffectBinding, EventQueue, PortDecl, PortRef, Priority, PushOutcome, ReactionBlock,
    ReactionBody, ReactionDecl, ReactionOp, ReactionTarget, ReactorDecl, ReactorModule, ReaderKind,
    ScheduleOutcome, SourceBinding, SpacingPolicy, StateDecl, Tag, TriggerBinding,
    CAUSALITY_CYCLE_CODE, DEFAULT_PHYSICAL_CAPACITY,
};

// ============================================================================
// Mechanical `LPVM_L` Well-Formedness & Linear Single-Use Self-Checker (`specs/001` §2.2)
// ============================================================================

/// Verifies on every root-to-leaf path of every `LpvmProc` in `module`:
/// 1. All registers carry non-unit-erased plain types,
/// 2. Clause-local single assignment and use-after-definition,
/// 3. Every head output register is defined before leaf exit, and
/// 4. Exact syntactic use-count `== 1` (goal inputs + head outputs) for every
///    register `v : A` where `A.is_linear()` (`T05`).
fn assert_lpvm_well_formed_and_linear(module: &LpvmModule) {
    assert!(!module.procs.is_empty(), "lowered LpvmModule must be non-empty");
    for proc_ir in &module.procs {
        check_proc_paths(proc_ir);
    }
}

fn check_proc_paths(proc_ir: &LpvmProc) {
    let mut defs: BTreeMap<String, PlainType> = BTreeMap::new();
    let mut uses: BTreeMap<String, usize> = BTreeMap::new();

    for inp in &proc_ir.inputs {
        assert!(
            !inp.ty.is_unit_erased(),
            "proc `{}` has unit-erased input `{}`",
            proc_ir.name,
            inp.name
        );
        let prev = defs.insert(inp.name.clone(), inp.ty.clone());
        assert!(
            prev.is_none(),
            "proc `{}` has duplicate head input `{}`",
            proc_ir.name,
            inp.name
        );
        uses.insert(inp.name.clone(), 0);
    }

    for out in &proc_ir.outputs {
        assert!(
            !out.ty.is_unit_erased(),
            "proc `{}` has unit-erased output `{}`",
            proc_ir.name,
            out.name
        );
    }

    check_body_paths(&proc_ir.name, &proc_ir.body, &proc_ir.outputs, defs, uses);
}

fn check_body_paths(
    proc_name: &str,
    body: &LpvmBody,
    head_outputs: &[TypedReg],
    mut defs: BTreeMap<String, PlainType>,
    mut uses: BTreeMap<String, usize>,
) {
    for goal in &body.goals {
        for r_in in goal.input_regs() {
            assert!(
                defs.contains_key(r_in),
                "proc `{}` reads undefined register `{}` in goal `{}`",
                proc_name,
                r_in,
                goal
            );
            *uses.get_mut(r_in).expect("tracked") += 1;
        }
        for r_def in goal.defined_regs() {
            assert!(
                !r_def.ty.is_unit_erased(),
                "proc `{}` defines unit-erased register `{}`",
                proc_name,
                r_def.name
            );
            let prev = defs.insert(r_def.name.clone(), r_def.ty.clone());
            assert!(
                prev.is_none(),
                "proc `{}` violates single-assignment on register `{}`",
                proc_name,
                r_def.name
            );
            uses.insert(r_def.name.clone(), 0);
        }
    }

    match &body.end {
        LpvmEnd::Done => {
            for out in head_outputs {
                let Some(def_ty) = defs.get(&out.name) else {
                    panic!(
                        "proc `{}` fails to bind head output `{}` on a leaf path",
                        proc_name, out.name
                    );
                };
                assert_eq!(
                    def_ty, &out.ty,
                    "proc `{}` binds head output `{}` with mismatched type",
                    proc_name, out.name
                );
                *uses.get_mut(&out.name).expect("tracked") += 1;
            }
            for (reg_name, ty) in &defs {
                if ty.is_linear() {
                    let count = uses[reg_name];
                    assert_eq!(
                        count, 1,
                        "proc `{}` violates linear single-use on `{}` (`{}`): use-count == {}",
                        proc_name, reg_name, ty, count
                    );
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
            for opnd in [lhs, rhs] {
                if let Some(r_name) = opnd.as_reg() {
                    assert!(
                        defs.contains_key(r_name),
                        "proc `{}` switch_cmp reads undefined register `{}`",
                        proc_name,
                        r_name
                    );
                    assert!(
                        defs[r_name].is_unrestricted(),
                        "proc `{}` switch_cmp branches directly on linear register `{}`",
                        proc_name,
                        r_name
                    );
                    *uses.get_mut(r_name).expect("tracked") += 1;
                }
            }
            check_body_paths(proc_name, on_true, head_outputs, defs.clone(), uses.clone());
            check_body_paths(proc_name, on_false, head_outputs, defs, uses);
        }
    }
}

// ============================================================================
// Reusable Fixtures (`Producer`, `Consumer`)
// ============================================================================

fn build_producer_decl(file: &str) -> ReactorDecl {
    let buf = PlainType::resource("Buf");
    let mut prod = ReactorDecl::new("Producer", Span::point(file, 1, 1));
    prod.inputs
        .push(PortDecl::new("seed", PlainType::int(), Span::point(file, 2, 3)));
    prod.outputs
        .push(PortDecl::new("pkt", buf.clone(), Span::point(file, 3, 3)));
    prod.reactions.push(ReactionDecl {
        name: "emit".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "s_0",
            PortRef::local("seed"),
            Span::point(file, 5, 17),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("pkt"),
            Span::point(file, 6, 17),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::CallStepProc {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("s_0")],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
                span: Span::point(file, 8, 5),
            },
            ReactionOp::CallStepProc {
                callee: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("b_1", buf)],
                span: Span::point(file, 9, 5),
            },
            ReactionOp::SendPort {
                port: PortRef::local("pkt"),
                val: Some(LpvmVal::reg("b_1")),
                span: Span::point(file, 10, 5),
            },
        ])),
        span: Span::point(file, 4, 3),
    });
    prod
}

fn build_consumer_decl(file: &str) -> ReactorDecl {
    let buf = PlainType::resource("Buf");
    let mut cons = ReactorDecl::new("Consumer", Span::point(file, 12, 1));
    cons.state = Some(StateDecl::with_init(
        "total",
        PlainType::int(),
        Span::point(file, 13, 3),
    ));
    cons.inputs
        .push(PortDecl::new("pkt", buf, Span::point(file, 14, 3)));
    cons.reactions.push(ReactionDecl {
        name: "ingest".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "b_in",
            PortRef::local("pkt"),
            Span::point(file, 17, 17),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "tot_0",
            ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("b_in")],
                    outputs: vec![TypedReg::new("sum_0", PlainType::int())],
                    span: Span::point(file, 19, 5),
                },
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("sum_0")],
                    outputs: vec![TypedReg::new("tot_1", PlainType::int())],
                    span: Span::point(file, 20, 5),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("tot_1"),
                    span: Span::point(file, 20, 5),
                },
            ]),
        ),
        span: Span::point(file, 15, 3),
    });
    cons
}

// ============================================================================
// Positive Spec Fixtures (`POS-01` .. `POS-04` + Superdense Tags + Lifecycle)
// ============================================================================

#[test]
fn superdense_tag_order_and_advance_obey_spec_002_section_1_1() {
    let g0 = Tag::ORIGIN;
    let g0_1 = g0.advance(0);
    let g0_2 = g0_1.advance(0);
    let g5_0 = g0_2.advance(5);

    assert_eq!(g0_1, Tag::new(0, 1));
    assert_eq!(g0_2, Tag::new(0, 2));
    assert_eq!(g5_0, Tag::new(5, 0));
    assert!(g0 < g0_1 && g0_1 < g0_2 && g0_2 < g5_0);
    assert_eq!(g0_2.to_string(), "(0, 2)");
}

#[test]
fn pos_01_linear_buf_pipeline_verifies_and_lowers_to_single_use_step_tag() {
    let prod = build_producer_decl("pipeline.lam");
    let cons = build_consumer_decl("pipeline.lam");

    let mut pipe = ReactorDecl::new("Pipeline", Span::point("pipeline.lam", 25, 1));
    pipe.inputs.push(PortDecl::new(
        "seed",
        PlainType::int(),
        Span::point("pipeline.lam", 26, 3),
    ));
    pipe.children.push(ChildDecl::new(
        "prod",
        "Producer",
        Span::point("pipeline.lam", 27, 3),
    ));
    pipe.children.push(ChildDecl::new(
        "cons",
        "Consumer",
        Span::point("pipeline.lam", 28, 3),
    ));
    pipe.connections.push(Connection::new(
        PortRef::local("seed"),
        PortRef::child("prod", "seed"),
        Span::point("pipeline.lam", 29, 3),
    ));
    pipe.connections.push(Connection::new(
        PortRef::child("prod", "pkt"),
        PortRef::child("cons", "pkt"),
        Span::point("pipeline.lam", 30, 3),
    ));

    let module = ReactorModule::new(vec![prod, cons, pipe], "Pipeline");
    let (verified, lpvm) = compile_module(&module).expect("POS-01 pipeline must verify");

    // Check schedule: `prod.emit` (level 0) -> `cons.ingest` (level 1).
    let r_emit = verified
        .schedule
        .reaction_by_name("prod.emit")
        .expect("prod.emit");
    let r_ingest = verified
        .schedule
        .reaction_by_name("cons.ingest")
        .expect("cons.ingest");
    assert_eq!(r_emit.level, 0);
    assert_eq!(r_ingest.level, 1);

    // Check 1-to-1 linear port ownership on `prod.pkt`.
    let prod_pkt_id = verified
        .hierarchy
        .ports
        .iter()
        .find(|p| p.qualified_name == "prod.pkt")
        .expect("prod.pkt")
        .id;
    let readers = &verified.ownership.transitive_readers[&prod_pkt_id];
    assert_eq!(readers.len(), 1);
    assert_eq!(readers[0].kind, ReaderKind::Trigger);

    // Check lowered procedures (`react_emit`, `react_ingest`, `step_tag_Pipeline`, `join_cons`).
    let proc_names: Vec<&str> = lpvm.procs.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(
        proc_names,
        vec!["react_emit", "react_ingest", "step_tag_Pipeline", "join_cons"]
    );

    let step_rendered = lpvm.procs[2].to_string();
    let join_rendered = lpvm.procs[3].to_string();
    assert!(step_rendered.contains("inspect_tag(seed_in ;"));
    assert!(step_rendered.contains("pack_inl( ;"));
    assert!(step_rendered.contains("join_cons("));
    assert!(join_rendered.contains("unpack_inl("));
    assert!(join_rendered.contains(" ; )"));
    assert!(join_rendered.contains("unpack_inr("));
    assert!(join_rendered.contains("react_ingest("));

    // Mechanical proof of `T05` linear single-consumption across every path!
    assert_lpvm_well_formed_and_linear(&lpvm);
}

#[test]
fn pos_02_shared_bytes_multicast_synthesizes_parallel_chain_masks_and_zero_refcount_lpvm() {
    let buf = PlainType::resource("Buf");
    let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

    let mut framer = ReactorDecl::new("Framer", Span::synthetic("pos02.lam"));
    framer
        .inputs
        .push(PortDecl::new("raw", buf.clone(), Span::synthetic("pos02.lam")));
    framer.outputs.push(PortDecl::new(
        "frame",
        shared_bytes.clone(),
        Span::synthetic("pos02.lam"),
    ));
    framer.reactions.push(ReactionDecl {
        name: "emit".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "b_0",
            PortRef::local("raw"),
            Span::synthetic("pos02.lam"),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("frame"),
            Span::synthetic("pos02.lam"),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::CallStepProc {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("fr_0", shared_bytes.clone())],
                span: Span::synthetic("pos02.lam"),
            },
            ReactionOp::SetSharedPort {
                port: PortRef::local("frame"),
                val: Some(LpvmVal::reg("fr_0")),
                span: Span::synthetic("pos02.lam"),
            },
        ])),
        span: Span::synthetic("pos02.lam"),
    });

    let make_worker = |decl_name: &str, op_name: &str| {
        let mut w = ReactorDecl::new(decl_name, Span::synthetic("pos02.lam"));
        w.inputs.push(PortDecl::new(
            "inp",
            shared_bytes.clone(),
            Span::synthetic("pos02.lam"),
        ));
        w.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::port(
                "f_0",
                PortRef::local("inp"),
                Span::synthetic("pos02.lam"),
            )],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::CallStepProc {
                callee: op_name.into(),
                inputs: vec![LpvmVal::reg("f_0")],
                outputs: vec![],
                span: Span::synthetic("pos02.lam"),
            }])),
            span: Span::synthetic("pos02.lam"),
        });
        w
    };

    let hasher = make_worker("Hasher", "record_hash");
    let metrics = make_worker("Metrics", "record_len");

    let mut audit = ReactorDecl::new("Audit", Span::synthetic("pos02.lam"));
    audit
        .inputs
        .push(PortDecl::new("tick", PlainType::unit(), Span::synthetic("pos02.lam")));
    audit.inputs.push(PortDecl::new(
        "latest_frame",
        shared_bytes,
        Span::synthetic("pos02.lam"),
    ));
    audit.reactions.push(ReactionDecl {
        name: "snap".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::unit_port(
            PortRef::local("tick"),
            Span::synthetic("pos02.lam"),
        )],
        sources: vec![SourceBinding::new(
            "opt_f",
            PortRef::local("latest_frame"),
            Span::synthetic("pos02.lam"),
        )],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::CallStepProc {
            callee: "audit_snapshot".into(),
            inputs: vec![LpvmVal::reg("opt_f")],
            outputs: vec![],
            span: Span::synthetic("pos02.lam"),
        }])),
        span: Span::synthetic("pos02.lam"),
    });

    let mut root = ReactorDecl::new("FanOutApp", Span::synthetic("pos02.lam"));
    root.inputs
        .push(PortDecl::new("raw", buf, Span::synthetic("pos02.lam")));
    root.inputs.push(PortDecl::new(
        "tick",
        PlainType::unit(),
        Span::synthetic("pos02.lam"),
    ));
    root.children.push(ChildDecl::new(
        "Framer",
        "Framer",
        Span::synthetic("pos02.lam"),
    ));
    root.children.push(ChildDecl::new(
        "Hasher",
        "Hasher",
        Span::synthetic("pos02.lam"),
    ));
    root.children.push(ChildDecl::new(
        "Metrics",
        "Metrics",
        Span::synthetic("pos02.lam"),
    ));
    root.children
        .push(ChildDecl::new("Audit", "Audit", Span::synthetic("pos02.lam")));
    root.connections.push(Connection::new(
        PortRef::local("raw"),
        PortRef::child("Framer", "raw"),
        Span::synthetic("pos02.lam"),
    ));
    root.connections.push(Connection::new(
        PortRef::local("tick"),
        PortRef::child("Audit", "tick"),
        Span::synthetic("pos02.lam"),
    ));
    root.connections.push(Connection::new(
        PortRef::child("Framer", "frame"),
        PortRef::child("Hasher", "inp"),
        Span::synthetic("pos02.lam"),
    ));
    root.connections.push(Connection::new(
        PortRef::child("Framer", "frame"),
        PortRef::child("Metrics", "inp"),
        Span::synthetic("pos02.lam"),
    ));
    root.connections.push(Connection::new(
        PortRef::child("Framer", "frame"),
        PortRef::child("Audit", "latest_frame"),
        Span::synthetic("pos02.lam"),
    ));

    let module = ReactorModule::new(vec![framer, hasher, metrics, audit, root], "FanOutApp");
    let (verified, lpvm) = compile_module(&module).expect("POS-02 multicast must verify");

    let frame_pid = verified
        .hierarchy
        .ports
        .iter()
        .find(|p| p.qualified_name == "Framer.frame")
        .expect("Framer.frame")
        .id;
    assert_eq!(verified.ownership.transitive_readers[&frame_pid].len(), 3);

    let s_framer = verified
        .schedule
        .reaction_by_name("Framer.emit")
        .expect("Framer.emit");
    let s_hasher = verified
        .schedule
        .reaction_by_name("Hasher.run")
        .expect("Hasher.run");
    let s_metrics = verified
        .schedule
        .reaction_by_name("Metrics.run")
        .expect("Metrics.run");
    let s_audit = verified
        .schedule
        .reaction_by_name("Audit.snap")
        .expect("Audit.snap");

    // Exact match against `specs/002-reactor-ownership.md` `POS-02`!
    assert_eq!((s_framer.level, s_framer.chain_id, s_framer.chain_mask), (0, 0, 0b001));
    assert_eq!((s_hasher.level, s_hasher.chain_id, s_hasher.chain_mask), (1, 0, 0b001));
    assert_eq!((s_metrics.level, s_metrics.chain_id, s_metrics.chain_mask), (1, 1, 0b011));
    assert_eq!((s_audit.level, s_audit.chain_id, s_audit.chain_mask), (1, 2, 0b101));

    // O(1) bitmask readiness check (`can_run_now`):
    let pending_before = verified.schedule.pending_mask_for([s_framer.id]);
    assert!(can_run_now(0, s_framer));
    assert!(!can_run_now(pending_before, s_hasher));
    assert!(!can_run_now(pending_before, s_metrics));
    assert!(!can_run_now(pending_before, s_audit));

    // Once `Framer.emit` completes (`pending_after = 0`), all 3 downstream reactions run concurrently!
    let pending_after = verified.schedule.pending_mask_for([]);
    assert!(can_run_now(pending_after, s_hasher));
    assert!(can_run_now(pending_after, s_metrics));
    assert!(can_run_now(pending_after, s_audit));

    assert_lpvm_well_formed_and_linear(&lpvm);
}

#[test]
fn pos_03_retry_worker_priority_and_superdense_defer_microstep_collision() {
    let buf = PlainType::resource("Buf");
    let mut worker = ReactorDecl::new("RetryWorker", Span::point("retry.lam", 1, 1));
    worker.state = Some(StateDecl::with_init(
        "attempts",
        PlainType::int(),
        Span::point("retry.lam", 2, 3),
    ));
    worker
        .inputs
        .push(PortDecl::new("job", buf.clone(), Span::point("retry.lam", 3, 3)));
    worker.outputs.push(PortDecl::new(
        "done",
        PlainType::int(),
        Span::point("retry.lam", 4, 3),
    ));
    worker.actions.push(
        ActionDecl::logical("retry", buf.clone(), Span::point("retry.lam", 5, 3))
            .with_min_delay(0)
            .with_min_spacing(0)
            .with_policy(SpacingPolicy::Defer),
    );

    worker.reactions.push(ReactionDecl {
        name: "start".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "b_job",
            PortRef::local("job"),
            Span::point("retry.lam", 8, 17),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![ActionCapBinding::new("retry", Span::point("retry.lam", 9, 17))],
        body: ReactionBody::with_state_in(
            "att_0",
            ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("att_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("att_1", PlainType::int())],
                    span: Span::point("retry.lam", 11, 5),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("att_1"),
                    span: Span::point("retry.lam", 11, 5),
                },
                ReactionOp::ScheduleAction {
                    action: "retry".into(),
                    delay: LpvmVal::IntLit(0),
                    payload: Some(LpvmVal::reg("b_job")),
                    span: Span::point("retry.lam", 12, 5),
                },
            ]),
        ),
        span: Span::point("retry.lam", 7, 3),
    });

    worker.reactions.push(ReactionDecl {
        name: "process".into(),
        priority: Priority::Ordered(2),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::action(
            "b_ret",
            "retry",
            Span::point("retry.lam", 16, 17),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("done"),
            Span::point("retry.lam", 17, 17),
        )],
        actions: vec![ActionCapBinding::new("retry", Span::point("retry.lam", 18, 17))],
        body: ReactionBody::with_state_in(
            "att_0",
            ReactionBlock::switch_cmp(
                vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("att_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("att_1", PlainType::int())],
                        span: Span::point("retry.lam", 20, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("att_1"),
                        span: Span::point("retry.lam", 20, 5),
                    },
                    ReactionOp::CallStepProc {
                        callee: "step_attempt".into(),
                        inputs: vec![LpvmVal::reg("b_ret"), LpvmVal::reg("att_1")],
                        outputs: vec![
                            TypedReg::new("ok_0", PlainType::bool_ty()),
                            TypedReg::new("b_ret_1", buf),
                        ],
                        span: Span::point("retry.lam", 21, 8),
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("ok_0"),
                LpvmVal::BoolLit(true),
                ReactionBlock::done(vec![
                    ReactionOp::CallStepProc {
                        callee: "finalize_buf".into(),
                        inputs: vec![LpvmVal::reg("b_ret_1")],
                        outputs: vec![TypedReg::new("res_0", PlainType::int())],
                        span: Span::point("retry.lam", 22, 7),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("done"),
                        val: Some(LpvmVal::reg("res_0")),
                        span: Span::point("retry.lam", 23, 7),
                    },
                ]),
                ReactionBlock::done(vec![ReactionOp::ScheduleAction {
                    action: "retry".into(),
                    delay: LpvmVal::IntLit(0),
                    payload: Some(LpvmVal::reg("b_ret_1")),
                    span: Span::point("retry.lam", 25, 7),
                }]),
                Span::point("retry.lam", 21, 5),
            ),
        ),
        span: Span::point("retry.lam", 15, 3),
    });

    let module = ReactorModule::new(vec![worker], "RetryWorker");
    let (verified, lpvm) = compile_module(&module).expect("POS-03 RetryWorker must verify");

    // Single priority edge `start -> process`, same chain `0`, zero cycle from `schedule(~retry)`.
    let s_start = verified.schedule.reaction_by_name("start").expect("start");
    let s_proc = verified.schedule.reaction_by_name("process").expect("process");
    assert_eq!(s_start.level, 0);
    assert_eq!(s_proc.level, 1);
    assert_eq!(s_start.chain_id, s_proc.chain_id);

    assert_lpvm_well_formed_and_linear(&lpvm);

    // Execute superdense `EventQueue` collision scenario from `POS-03`:
    // Suppose `retry` initially gets scheduled from `(10, 0)` -> fires at `(10, 1)`.
    // At `(10, 1)`, BOTH `start` (priority 1) and `process` (priority 2) call `schedule(~retry, 0, ...)`.
    let mut eq: EventQueue<&str> = EventQueue::from_hierarchy(&verified.hierarchy);
    assert_eq!(
        eq.schedule_logical("retry", Tag::new(10, 0), 0, "seed_buf"),
        ScheduleOutcome::Scheduled(Tag::new(10, 1))
    );
    let (fired_tag, fired_map) = eq.pop_next_tag().expect("fires (10, 1)");
    assert_eq!(fired_tag, Tag::new(10, 1));
    assert_eq!(fired_map["retry"], "seed_buf");

    // At `fired_tag == (10, 1)`, `start` schedules `"start_buf"` -> `(10, 2)`,
    // and `process` schedules `"proc_buf"` -> collision with `(10, 2)`, deferred to `(10, 3)`!
    let out_start = eq.schedule_logical("retry", fired_tag, 0, "start_buf");
    let out_proc = eq.schedule_logical("retry", fired_tag, 0, "proc_buf");
    assert_eq!(out_start, ScheduleOutcome::Scheduled(Tag::new(10, 2)));
    assert_eq!(out_proc, ScheduleOutcome::Scheduled(Tag::new(10, 3)));

    let (t1, m1) = eq.pop_next_tag().expect("first deferred");
    let (t2, m2) = eq.pop_next_tag().expect("second deferred");
    assert_eq!((t1, m1["retry"]), (Tag::new(10, 2), "start_buf"));
    assert_eq!((t2, m2["retry"]), (Tag::new(10, 3), "proc_buf"));
    assert!(eq.is_empty());
}

#[test]
fn pos_04_conservation_two_reactor_step_tag_lowering() {
    let mut sender = ReactorDecl::new("Sender", Span::synthetic("pos04.lam"));
    sender.state = Some(StateDecl::with_init(
        "sent",
        PlainType::int(),
        Span::synthetic("pos04.lam"),
    ));
    sender.inputs.push(PortDecl::new(
        "tick",
        PlainType::unit(),
        Span::synthetic("pos04.lam"),
    ));
    sender.outputs.push(PortDecl::new(
        "xfer",
        PlainType::int(),
        Span::synthetic("pos04.lam"),
    ));
    sender.reactions.push(ReactionDecl {
        name: "emit".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::unit_port(
            PortRef::local("tick"),
            Span::synthetic("pos04.lam"),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("xfer"),
            Span::synthetic("pos04.lam"),
        )],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "sent_0",
            ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("sent_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("sent_1", PlainType::int())],
                    span: Span::synthetic("pos04.lam"),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("sent_1"),
                    span: Span::synthetic("pos04.lam"),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("xfer"),
                    val: Some(LpvmVal::IntLit(1)),
                    span: Span::synthetic("pos04.lam"),
                },
            ]),
        ),
        span: Span::synthetic("pos04.lam"),
    });

    let mut receiver = ReactorDecl::new("Receiver", Span::synthetic("pos04.lam"));
    receiver.state = Some(StateDecl::with_init(
        "rcvd",
        PlainType::int(),
        Span::synthetic("pos04.lam"),
    ));
    receiver.inputs.push(PortDecl::new(
        "xfer",
        PlainType::int(),
        Span::synthetic("pos04.lam"),
    ));
    receiver.reactions.push(ReactionDecl {
        name: "ingest".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "v_0",
            PortRef::local("xfer"),
            Span::synthetic("pos04.lam"),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "rcvd_0",
            ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("rcvd_0"), LpvmVal::reg("v_0")],
                    outputs: vec![TypedReg::new("rcvd_1", PlainType::int())],
                    span: Span::synthetic("pos04.lam"),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("rcvd_1"),
                    span: Span::synthetic("pos04.lam"),
                },
            ]),
        ),
        span: Span::synthetic("pos04.lam"),
    });

    let mut conservation = ReactorDecl::new("Conservation", Span::synthetic("pos04.lam"));
    conservation.inputs.push(PortDecl::new(
        "tick",
        PlainType::unit(),
        Span::synthetic("pos04.lam"),
    ));
    conservation.children.push(ChildDecl::new(
        "sender",
        "Sender",
        Span::synthetic("pos04.lam"),
    ));
    conservation.children.push(ChildDecl::new(
        "rcvr",
        "Receiver",
        Span::synthetic("pos04.lam"),
    ));
    conservation.connections.push(Connection::new(
        PortRef::local("tick"),
        PortRef::child("sender", "tick"),
        Span::synthetic("pos04.lam"),
    ));
    conservation.connections.push(Connection::new(
        PortRef::child("sender", "xfer"),
        PortRef::child("rcvr", "xfer"),
        Span::synthetic("pos04.lam"),
    ));

    let module = ReactorModule::new(vec![sender, receiver, conservation], "Conservation");
    let (_, lpvm) = compile_module(&module).expect("POS-04 Conservation must verify");

    let step_proc = lpvm
        .procs
        .iter()
        .find(|p| p.name == "step_tag_Conservation")
        .expect("step_tag_Conservation");
    assert_eq!(step_proc.inputs.len(), 3); // sent_0, rcvd_0, tick_in
    assert_eq!(step_proc.outputs.len(), 2); // sent_out, rcvd_out
    assert!(lpvm.procs.iter().any(|p| p.name == "join_rcvr"));

    assert_lpvm_well_formed_and_linear(&lpvm);
}

#[test]
fn event_queue_drop_replace_physical_backpressure_and_shutdown_drain() {
    let mut eq: EventQueue<i64> = EventQueue::new();
    eq.register_action(
        "lossy_drop",
        &ActionDecl::logical("lossy_drop", PlainType::int(), Span::synthetic("q.lam"))
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Drop),
    );
    eq.register_action(
        "lossy_replace",
        &ActionDecl::logical("lossy_replace", PlainType::int(), Span::synthetic("q.lam"))
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Replace),
    );
    eq.register_action(
        "phys_in",
        &ActionDecl::physical("phys_in", PlainType::resource("Buf"), Span::synthetic("q.lam")),
    );

    // `Drop`: second event violating `min_spacing: 10` is dropped cleanly.
    assert_eq!(
        eq.schedule_logical("lossy_drop", Tag::new(0, 0), 2, 100),
        ScheduleOutcome::Scheduled(Tag::new(2, 0))
    );
    assert_eq!(
        eq.schedule_logical("lossy_drop", Tag::new(0, 0), 5, 200),
        ScheduleOutcome::Dropped(200)
    );

    // `Replace`: overwrites queued future event at `(2, 0)` and returns displaced `10`.
    assert_eq!(
        eq.schedule_logical("lossy_replace", Tag::new(0, 0), 2, 10),
        ScheduleOutcome::Scheduled(Tag::new(2, 0))
    );
    assert_eq!(
        eq.schedule_logical("lossy_replace", Tag::new(0, 0), 5, 20),
        ScheduleOutcome::Replaced {
            tag: Tag::new(2, 0),
            displaced: 10
        }
    );

    // Bounded physical ingress (`try_push_physical`): returns `Err(payload)` when full.
    assert_eq!(
        eq.try_push_physical("phys_in", Tag::new(1, 0), 1, 77),
        Ok(Tag::new(1, 0))
    );
    assert_eq!(
        eq.try_push_physical("phys_in", Tag::new(1, 0), 1, 88),
        Err(88)
    );

    let drained = eq.drain_for_shutdown();
    assert_eq!(
        drained,
        vec![
            (Tag::new(1, 0), "phys_in".to_string(), 77),
            (Tag::new(2, 0), "lossy_drop".to_string(), 100),
            (Tag::new(2, 0), "lossy_replace".to_string(), 20),
        ]
    );
}

#[test]
fn linear_state_with_startup_and_shutdown_lifecycle_passes() {
    let handle = PlainType::resource("OpenHandle");
    let mut r = ReactorDecl::new("Logger", Span::synthetic("logger.lam"));
    r.state = Some(StateDecl::uninit(
        "h",
        handle.clone(),
        Span::synthetic("logger.lam"),
    ));
    r.inputs.push(PortDecl::new(
        "msg",
        PlainType::int(),
        Span::synthetic("logger.lam"),
    ));
    r.reactions.push(ReactionDecl {
        name: "init".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::new(PlainType::unit(), handle.clone())),
        triggers: vec![TriggerBinding::startup(Span::synthetic("logger.lam"))],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::CallStepProc {
                callee: "open_log".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("h_init", handle.clone())],
                span: Span::synthetic("logger.lam"),
            },
            ReactionOp::WriteState {
                val: LpvmVal::reg("h_init"),
                span: Span::synthetic("logger.lam"),
            },
        ])),
        span: Span::synthetic("logger.lam"),
    });
    r.reactions.push(ReactionDecl {
        name: "write_entry".into(),
        priority: Priority::Ordered(2),
        state_flow: Some(FlowType::invariant(handle.clone())),
        triggers: vec![TriggerBinding::port(
            "m_0",
            PortRef::local("msg"),
            Span::synthetic("logger.lam"),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "h_0",
            ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "log_int".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("m_0")],
                    outputs: vec![TypedReg::new("h_1", handle.clone())],
                    span: Span::synthetic("logger.lam"),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("h_1"),
                    span: Span::synthetic("logger.lam"),
                },
            ]),
        ),
        span: Span::synthetic("logger.lam"),
    });
    r.reactions.push(ReactionDecl {
        name: "cleanup".into(),
        priority: Priority::Ordered(3),
        state_flow: Some(FlowType::new(handle, PlainType::unit())),
        triggers: vec![TriggerBinding::shutdown(Span::synthetic("logger.lam"))],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "h_fin",
            ReactionBlock::done(vec![ReactionOp::CallStepProc {
                callee: "close_log".into(),
                inputs: vec![LpvmVal::reg("h_fin")],
                outputs: vec![],
                span: Span::synthetic("logger.lam"),
            }]),
        ),
        span: Span::synthetic("logger.lam"),
    });

    let module = ReactorModule::new(vec![r], "Logger");
    let (_, lpvm) = compile_module(&module).expect("valid linear state lifecycle must pass");
    assert_lpvm_well_formed_and_linear(&lpvm);
}

// ============================================================================
// Negative Spec Fixtures (`NEG-01` .. `NEG-05` + All `E-REACTOR-*` Codes)
// ============================================================================

#[test]
fn neg_01_linear_port_multicast_fanout_rejected() {
    let prod = build_producer_decl("bad_broadcast.lam");
    let cons = build_consumer_decl("bad_broadcast.lam");

    let mut bad = ReactorDecl::new("BadBroadcast", Span::point("bad_broadcast.lam", 1, 1));
    bad.inputs.push(PortDecl::new(
        "seed",
        PlainType::int(),
        Span::point("bad_broadcast.lam", 1, 10),
    ));
    bad.children.push(ChildDecl::new(
        "src",
        "Producer",
        Span::point("bad_broadcast.lam", 2, 3),
    ));
    bad.children.push(ChildDecl::new(
        "c1",
        "Consumer",
        Span::point("bad_broadcast.lam", 3, 3),
    ));
    bad.children.push(ChildDecl::new(
        "c2",
        "Consumer",
        Span::point("bad_broadcast.lam", 4, 3),
    ));
    bad.connections.push(Connection::new(
        PortRef::local("seed"),
        PortRef::child("src", "seed"),
        Span::point("bad_broadcast.lam", 4, 20),
    ));
    bad.connections.push(Connection::new(
        PortRef::child("src", "pkt"),
        PortRef::child("c1", "pkt"),
        Span::point("bad_broadcast.lam", 5, 3),
    ));
    bad.connections.push(Connection::new(
        PortRef::child("src", "pkt"),
        PortRef::child("c2", "pkt"),
        Span::point("bad_broadcast.lam", 6, 3),
    ));

    let module = ReactorModule::new(vec![prod, cons, bad], "BadBroadcast");
    let errs = verify_module(&module).expect_err("NEG-01 must fail");
    assert_eq!(errs.len(), 1);
    let d = &errs[0];
    assert_eq!(d.code, codes::LINEAR_FANOUT);
    assert_eq!(d.location, Span::point("bad_broadcast.lam", 6, 3));
    assert!(d.violation.contains("src.pkt"));
    assert!(d.violation.contains("c1.pkt"));
    assert!(d.violation.contains("c2.pkt"));
    assert!(d.repair.len() >= 2);
}

#[test]
fn neg_02_priority_induced_false_causality_cycle_and_controller_feedthrough() {
    let mut ctrl = ReactorDecl::new("Controller", Span::point("closed_loop.lam", 1, 1));
    ctrl.state = Some(StateDecl::with_init(
        "log_count",
        PlainType::int(),
        Span::point("closed_loop.lam", 2, 3),
    ));
    ctrl.inputs.push(PortDecl::new(
        "in_ack",
        PlainType::int(),
        Span::point("closed_loop.lam", 3, 3),
    ));
    ctrl.inputs.push(PortDecl::new(
        "in_sensor",
        PlainType::int(),
        Span::point("closed_loop.lam", 4, 3),
    ));
    ctrl.outputs.push(PortDecl::new(
        "out_cmd",
        PlainType::int(),
        Span::point("closed_loop.lam", 5, 3),
    ));
    ctrl.outputs.push(PortDecl::new(
        "out_req",
        PlainType::int(),
        Span::point("closed_loop.lam", 6, 3),
    ));

    ctrl.reactions.push(ReactionDecl {
        name: "handle_ack".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "a",
            PortRef::local("in_ack"),
            Span::point("closed_loop.lam", 5, 10),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out_cmd"),
            Span::point("closed_loop.lam", 5, 30),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
            port: PortRef::local("out_cmd"),
            val: Some(LpvmVal::reg("a")),
            span: Span::point("closed_loop.lam", 5, 50),
        }])),
        span: Span::point("closed_loop.lam", 5, 3),
    });

    ctrl.reactions.push(ReactionDecl {
        name: "send_req".into(),
        priority: Priority::Ordered(2),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "s",
            PortRef::local("in_sensor"),
            Span::point("closed_loop.lam", 7, 10),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out_req"),
            Span::point("closed_loop.lam", 7, 30),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
            port: PortRef::local("out_req"),
            val: Some(LpvmVal::reg("s")),
            span: Span::point("closed_loop.lam", 7, 50),
        }])),
        span: Span::point("closed_loop.lam", 7, 3),
    });

    let mut plant = ReactorDecl::new("Plant", Span::point("closed_loop.lam", 10, 1));
    plant.inputs.push(PortDecl::new(
        "in_req",
        PlainType::int(),
        Span::point("closed_loop.lam", 11, 3),
    ));
    plant.outputs.push(PortDecl::new(
        "out_ack",
        PlainType::int(),
        Span::point("closed_loop.lam", 12, 3),
    ));
    plant.reactions.push(ReactionDecl {
        name: "respond".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "r",
            PortRef::local("in_req"),
            Span::point("closed_loop.lam", 14, 15),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out_ack"),
            Span::point("closed_loop.lam", 14, 35),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
            port: PortRef::local("out_ack"),
            val: Some(LpvmVal::reg("r")),
            span: Span::point("closed_loop.lam", 15, 5),
        }])),
        span: Span::point("closed_loop.lam", 13, 3),
    });

    let mut closed = ReactorDecl::new("ClosedLoop", Span::point("closed_loop.lam", 18, 1));
    closed.inputs.push(PortDecl::new(
        "sensor",
        PlainType::int(),
        Span::point("closed_loop.lam", 19, 3),
    ));
    closed.children.push(ChildDecl::new(
        "ctrl",
        "Controller",
        Span::point("closed_loop.lam", 20, 3),
    ));
    closed.children.push(ChildDecl::new(
        "plant",
        "Plant",
        Span::point("closed_loop.lam", 21, 3),
    ));
    closed.connections.push(Connection::new(
        PortRef::local("sensor"),
        PortRef::child("ctrl", "in_sensor"),
        Span::point("closed_loop.lam", 22, 3),
    ));
    closed.connections.push(Connection::new(
        PortRef::child("ctrl", "out_req"),
        PortRef::child("plant", "in_req"),
        Span::point("closed_loop.lam", 23, 3),
    ));
    closed.connections.push(Connection::new(
        PortRef::child("plant", "out_ack"),
        PortRef::child("ctrl", "in_ack"),
        Span::point("closed_loop.lam", 24, 3),
    ));

    let module = ReactorModule::new(vec![ctrl, plant, closed], "ClosedLoop");

    // Verify compositional feedthrough interface `δ_Controller`:
    // `in_ack` reaches both `out_cmd` AND `out_req` (via internal priority `1 < 2`)!
    let delta_ctrl =
        compute_reactor_feedthrough(&module, "Controller").expect("Controller feedthrough");
    assert_eq!(
        delta_ctrl["in_ack"],
        BTreeSet::from(["out_cmd".to_string(), "out_req".to_string()])
    );
    assert_eq!(
        delta_ctrl["in_sensor"],
        BTreeSet::from(["out_req".to_string()])
    );

    // Verify `ClosedLoop` fails with `E-REACTOR-CAUSALITY-CYCLE` + minimal witness + repairs!
    let errs = verify_module(&module).expect_err("NEG-02 must fail");
    assert_eq!(errs.len(), 1);
    let d = &errs[0];
    assert_eq!(d.code, CAUSALITY_CYCLE_CODE);
    assert_eq!(d.location, Span::point("closed_loop.lam", 7, 3));
    assert!(d
        .violation
        .contains("ctrl.handle_ack -> ctrl.send_req -> plant.respond -> ctrl.handle_ack"));
    assert!(d.violation.contains("-[priority 1 < 2]->"));
    assert!(d
        .violation
        .contains("ctrl.out_req ∈ δ_Controller(ctrl.in_ack)"));
    assert_eq!(d.repair.len(), 4);
    assert!(d.blind_spot.as_deref().unwrap_or("").contains("T03"));
}

#[test]
fn neg_03_linear_action_drop_or_replace_policy_and_missing_reader_rejected() {
    let buf = PlainType::resource("Buf");

    // Case A (`NEG-03` verbatim): `policy: Replace` on linear action `pending : Buf`.
    let mut leaky = ReactorDecl::new("LeakyQueue", Span::point("leaky_queue.lam", 1, 1));
    leaky.actions.push(
        ActionDecl::logical("pending", buf.clone(), Span::point("leaky_queue.lam", 2, 3))
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Replace),
    );
    let module_a = ReactorModule::new(vec![leaky], "LeakyQueue");
    let errs_a = verify_module(&module_a).expect_err("NEG-03 Replace must fail");
    assert_eq!(errs_a.len(), 1);
    assert_eq!(errs_a[0].code, codes::LINEAR_DROP_POLICY);
    assert_eq!(errs_a[0].location, Span::point("leaky_queue.lam", 2, 3));
    assert!(!errs_a[0].repair.is_empty());

    // Case B: `policy: Defer` on linear action `pending : Buf`, but 0 triggered readers!
    let mut no_reader = ReactorDecl::new("OrphanAction", Span::point("orphan.lam", 1, 1));
    no_reader.actions.push(
        ActionDecl::logical("pending", buf, Span::point("orphan.lam", 2, 3))
            .with_policy(SpacingPolicy::Defer),
    );
    let module_b = ReactorModule::new(vec![no_reader], "OrphanAction");
    let errs_b = verify_module(&module_b).expect_err("0-reader linear action must fail");
    assert_eq!(errs_b[0].code, codes::LINEAR_DROP_POLICY);
    assert!(!errs_b[0].repair.is_empty());
}

#[test]
fn neg_04a_linear_port_in_non_triggering_sources_rejected() {
    let buf = PlainType::resource("Buf");
    let mut leak = ReactorDecl::new("LeakOnIdle", Span::point("leak_on_idle.lam", 1, 1));
    leak.inputs.push(PortDecl::new(
        "tick",
        PlainType::int(),
        Span::point("leak_on_idle.lam", 2, 3),
    ));
    leak.inputs
        .push(PortDecl::new("pkt", buf, Span::point("leak_on_idle.lam", 3, 3)));
    leak.reactions.push(ReactionDecl {
        name: "sample".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "t",
            PortRef::local("tick"),
            Span::point("leak_on_idle.lam", 5, 17),
        )],
        sources: vec![SourceBinding::new(
            "p",
            PortRef::local("pkt"),
            Span::point("leak_on_idle.lam", 6, 15),
        )],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::empty(),
        span: Span::point("leak_on_idle.lam", 4, 3),
    });

    let module = ReactorModule::new(vec![leak], "LeakOnIdle");
    let errs = verify_module(&module).expect_err("NEG-04A must fail");
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].code, codes::LINEAR_UNTRIGGERED);
    assert_eq!(errs[0].location, Span::point("leak_on_idle.lam", 6, 15));
    assert!(!errs[0].repair.is_empty());
}

#[test]
fn neg_04b_double_linear_send_and_branch_omission_rejected() {
    let buf = PlainType::resource("Buf");

    // Subcase 1: Sequential double `send(~pkt, ...)` (`NEG-04B`).
    let mut dup = ReactorDecl::new("DoubleSend", Span::point("double_send.lam", 1, 1));
    dup.inputs.push(PortDecl::new(
        "seed",
        PlainType::int(),
        Span::point("double_send.lam", 2, 3),
    ));
    dup.outputs.push(PortDecl::new(
        "pkt",
        buf.clone(),
        Span::point("double_send.lam", 3, 3),
    ));
    dup.reactions.push(ReactionDecl {
        name: "dup".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "s",
            PortRef::local("seed"),
            Span::point("double_send.lam", 5, 17),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("pkt"),
            Span::point("double_send.lam", 6, 17),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::SendPort {
                port: PortRef::local("pkt"),
                val: Some(LpvmVal::reg("b1")),
                span: Span::point("double_send.lam", 8, 13),
            },
            ReactionOp::SendPort {
                port: PortRef::local("pkt"),
                val: Some(LpvmVal::reg("b2")),
                span: Span::point("double_send.lam", 9, 5),
            },
        ])),
        span: Span::point("double_send.lam", 4, 3),
    });

    let mod_dup = ReactorModule::new(vec![dup], "DoubleSend");
    let errs_dup = verify_module(&mod_dup).expect_err("NEG-04B double send must fail");
    assert_eq!(errs_dup.len(), 1);
    assert_eq!(errs_dup[0].code, codes::LINEAR_OVERWRITE);
    assert_eq!(errs_dup[0].location, Span::point("double_send.lam", 9, 5));
    assert!(errs_dup[0].violation.contains("double_send.lam:8:13"));
    assert!(!errs_dup[0].repair.is_empty());

    // Subcase 2: Branch-asymmetric omission (`send` on `true`, missing `omit` on `false`).
    let mut asym = ReactorDecl::new("AsymBranch", Span::point("asym.lam", 1, 1));
    asym.inputs.push(PortDecl::new(
        "seed",
        PlainType::int(),
        Span::point("asym.lam", 2, 3),
    ));
    asym.outputs
        .push(PortDecl::new("pkt", buf, Span::point("asym.lam", 3, 3)));
    asym.reactions.push(ReactionDecl {
        name: "emit_cond".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "s",
            PortRef::local("seed"),
            Span::point("asym.lam", 5, 17),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("pkt"),
            Span::point("asym.lam", 6, 17),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::switch_cmp(
            vec![],
            CmpOp::Gt,
            LpvmVal::reg("s"),
            LpvmVal::IntLit(0),
            ReactionBlock::done(vec![ReactionOp::SendPort {
                port: PortRef::local("pkt"),
                val: Some(LpvmVal::reg("b_pos")),
                span: Span::point("asym.lam", 8, 7),
            }]),
            ReactionBlock::done(vec![]), // forgot `omit(~pkt)`!
            Span::point("asym.lam", 7, 5),
        )),
        span: Span::point("asym.lam", 4, 3),
    });

    let mod_asym = ReactorModule::new(vec![asym], "AsymBranch");
    let errs_asym = verify_module(&mod_asym).expect_err("asymmetric OutLin branch must fail");
    assert_eq!(errs_asym[0].code, codes::LINEAR_OVERWRITE);
    assert!(errs_asym[0].repair.iter().any(|r| r.contains("omit")));
}

#[test]
fn neg_05a_closure_escape_of_reaction_capability_rejected() {
    let fn_ty = PlainType::func(
        vec![ParamType::value(PlainType::int())],
        RetType::Plain(PlainType::unit()),
    );
    let mut esc = ReactorDecl::new("EscapeAttempt", Span::point("escape.lam", 1, 1));
    esc.outputs.push(PortDecl::new(
        "out",
        PlainType::int(),
        Span::point("escape.lam", 2, 3),
    ));
    esc.outputs.push(PortDecl::new(
        "callback",
        fn_ty,
        Span::point("escape.lam", 3, 3),
    ));
    esc.reactions.push(ReactionDecl {
        name: "leak_cap".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::startup(Span::point("escape.lam", 5, 17))],
        sources: vec![],
        effects: vec![
            EffectBinding::new(PortRef::local("out"), Span::point("escape.lam", 6, 17)),
            EffectBinding::new(PortRef::local("callback"), Span::point("escape.lam", 6, 38)),
        ],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::CaptureInClosure {
                closure_label: "fn(x: Int)".into(),
                captured: ReactionTarget::Port(PortRef::local("out")),
                span: Span::point("escape.lam", 8, 21),
            },
            ReactionOp::OmitPort {
                port: PortRef::local("callback"),
                span: Span::point("escape.lam", 8, 5),
            },
        ])),
        span: Span::point("escape.lam", 4, 3),
    });

    let module = ReactorModule::new(vec![esc], "EscapeAttempt");
    let errs = verify_module(&module).expect_err("NEG-05A must fail");
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].code, codes::CLOSURE_ESCAPE);
    assert_eq!(errs[0].location, Span::point("escape.lam", 8, 21));
    assert!(errs[0].violation.contains("OutShare(Int)"));
    assert!(errs[0].violation.contains("T01"));
    assert!(!errs[0].repair.is_empty());
}

#[test]
fn neg_05b_undeclared_port_state_and_action_access_rejected() {
    let mut undecl = ReactorDecl::new("UndeclaredWrite", Span::point("undeclared.lam", 1, 1));
    undecl.state = Some(StateDecl::with_init(
        "secret",
        PlainType::int(),
        Span::point("undeclared.lam", 1, 20),
    ));
    undecl.inputs.push(PortDecl::new(
        "inp",
        PlainType::int(),
        Span::point("undeclared.lam", 2, 3),
    ));
    undecl.outputs.push(PortDecl::new(
        "out",
        PlainType::int(),
        Span::point("undeclared.lam", 3, 3),
    ));
    undecl.actions.push(ActionDecl::logical(
        "ping",
        PlainType::int(),
        Span::point("undeclared.lam", 3, 20),
    ));
    undecl.reactions.push(ReactionDecl {
        name: "sneaky".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "x",
            PortRef::local("inp"),
            Span::point("undeclared.lam", 5, 17),
        )],
        sources: vec![],
        effects: vec![], // omits `out`!
        actions: vec![], // omits `ping`!
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::SetSharedPort {
                port: PortRef::local("out"),
                val: Some(LpvmVal::reg("x")),
                span: Span::point("undeclared.lam", 7, 10),
            },
            ReactionOp::ScheduleAction {
                action: "ping".into(),
                delay: LpvmVal::IntLit(1),
                payload: Some(LpvmVal::reg("x")),
                span: Span::point("undeclared.lam", 8, 10),
            },
            ReactionOp::AccessSymbol {
                target: ReactionTarget::State("secret".into()),
                kind: AccessKind::Read,
                span: Span::point("undeclared.lam", 9, 10),
            },
        ])),
        span: Span::point("undeclared.lam", 4, 3),
    });

    let module = ReactorModule::new(vec![undecl], "UndeclaredWrite");
    let errs = verify_module(&module).expect_err("NEG-05B must fail");
    assert_eq!(errs.len(), 3);
    for e in &errs {
        assert_eq!(e.code, codes::UNDECLARED_ACCESS);
        assert!(!e.repair.is_empty());
    }
    assert!(errs[0].repair[0].contains("effects: (out : OutShare(Int))"));
}

#[test]
fn linear_state_leak_and_missing_startup_init_rejected() {
    let handle = PlainType::resource("OpenHandle");
    let mut r = ReactorDecl::new("LeakyState", Span::point("state_leak.lam", 1, 1));
    // Uninitialized linear state with NEITHER `startup` (`1 / OpenHandle`) NOR `shutdown` (`OpenHandle / 1`)!
    r.state = Some(StateDecl::uninit(
        "sock",
        handle,
        Span::point("state_leak.lam", 2, 3),
    ));

    let module = ReactorModule::new(vec![r], "LeakyState");
    let errs = verify_module(&module).expect_err("linear state leak must fail");
    assert_eq!(errs.len(), 2);
    assert!(errs.iter().all(|e| e.code == codes::LINEAR_STATE_LEAK));
    assert!(errs.iter().all(|e| !e.repair.is_empty()));
}

#[test]
fn priority_conflicts_stateless_state_shared_effect_and_duplicate_priority_rejected() {
    let mut r = ReactorDecl::new("BadPrio", Span::point("prio.lam", 1, 1));
    r.state = Some(StateDecl::with_init(
        "cnt",
        PlainType::int(),
        Span::point("prio.lam", 2, 3),
    ));
    r.inputs.push(PortDecl::new(
        "in1",
        PlainType::int(),
        Span::point("prio.lam", 3, 3),
    ));
    r.outputs.push(PortDecl::new(
        "out1",
        PlainType::int(),
        Span::point("prio.lam", 4, 3),
    ));

    // `r1`: `stateless` while accessing `state` AND sharing `out1` with `r2`!
    r.reactions.push(ReactionDecl {
        name: "r1".into(),
        priority: Priority::Stateless,
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::port(
            "x",
            PortRef::local("in1"),
            Span::point("prio.lam", 5, 10),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out1"),
            Span::point("prio.lam", 5, 25),
        )],
        actions: vec![],
        body: ReactionBody::empty(),
        span: Span::point("prio.lam", 5, 3),
    });

    // `r2` and `r3`: duplicate `priority 1`!
    for (name, line) in [("r2", 6), ("r3", 7)] {
        r.reactions.push(ReactionDecl {
            name: name.into(),
            priority: Priority::Ordered(1),
            state_flow: None,
            triggers: vec![TriggerBinding::port(
                "x",
                PortRef::local("in1"),
                Span::point("prio.lam", line, 10),
            )],
            sources: vec![],
            effects: vec![EffectBinding::new(
                PortRef::local("out1"),
                Span::point("prio.lam", line, 25),
            )],
            actions: vec![],
            body: ReactionBody::empty(),
            span: Span::point("prio.lam", line, 3),
        });
    }

    let module = ReactorModule::new(vec![r], "BadPrio");
    let errs = verify_module(&module).expect_err("priority conflicts must fail");
    assert!(errs.len() >= 3);
    assert!(errs.iter().all(|e| e.code == codes::PRIORITY_CONFLICT));
    assert!(errs.iter().all(|e| !e.repair.is_empty()));
}

#[test]
fn port_driver_conflict_linear_multiwriter_and_unconnected_linear_port_rejected() {
    let buf = PlainType::resource("Buf");

    // 1. `E-REACTOR-PORT-DRIVER-CONFLICT`: `out` driven by wire `inp -> out` AND reaction `effects`.
    let mut drv = ReactorDecl::new("DriverClash", Span::point("drv.lam", 1, 1));
    drv.inputs.push(PortDecl::new(
        "inp",
        PlainType::int(),
        Span::point("drv.lam", 2, 3),
    ));
    drv.outputs.push(PortDecl::new(
        "out",
        PlainType::int(),
        Span::point("drv.lam", 3, 3),
    ));
    drv.connections.push(Connection::new(
        PortRef::local("inp"),
        PortRef::local("out"),
        Span::point("drv.lam", 4, 3),
    ));
    drv.reactions.push(ReactionDecl {
        name: "also_write".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "x",
            PortRef::local("inp"),
            Span::point("drv.lam", 5, 10),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out"),
            Span::point("drv.lam", 5, 25),
        )],
        actions: vec![],
        body: ReactionBody::empty(),
        span: Span::point("drv.lam", 5, 3),
    });
    let errs_drv = verify_module(&ReactorModule::new(vec![drv], "DriverClash"))
        .expect_err("driver conflict must fail");
    assert!(errs_drv.iter().any(|e| e.code == codes::PORT_DRIVER_CONFLICT));

    // 2. `E-REACTOR-LINEAR-MULTIWRITER`: 2 reactions writing linear `pkt : Buf`.
    let mut mw = ReactorDecl::new("MultiWriter", Span::point("mw.lam", 1, 1));
    mw.inputs.push(PortDecl::new(
        "s1",
        PlainType::int(),
        Span::point("mw.lam", 2, 3),
    ));
    mw.outputs
        .push(PortDecl::new("pkt", buf, Span::point("mw.lam", 3, 3)));
    for (name, prio, line) in [("w1", 1, 4), ("w2", 2, 5)] {
        mw.reactions.push(ReactionDecl {
            name: name.into(),
            priority: Priority::Ordered(prio),
            state_flow: None,
            triggers: vec![TriggerBinding::port(
                "x",
                PortRef::local("s1"),
                Span::point("mw.lam", line, 10),
            )],
            sources: vec![],
            effects: vec![EffectBinding::new(
                PortRef::local("pkt"),
                Span::point("mw.lam", line, 25),
            )],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::OmitPort {
                port: PortRef::local("pkt"),
                span: Span::point("mw.lam", line, 35),
            }])),
            span: Span::point("mw.lam", line, 3),
        });
    }
    let errs_mw = verify_module(&ReactorModule::new(vec![mw], "MultiWriter"))
        .expect_err("linear multiwriter must fail");
    assert_eq!(errs_mw[0].code, codes::LINEAR_MULTIWRITER);
    assert!(!errs_mw[0].repair.is_empty());

    // 3. `E-REACTOR-LINEAR-UNCONNECTED`: `prod.pkt : Buf` dangling inside `DanglingPipe`.
    let prod = build_producer_decl("dangling.lam");
    let mut dangling = ReactorDecl::new("DanglingPipe", Span::point("dangling.lam", 20, 1));
    dangling.inputs.push(PortDecl::new(
        "seed",
        PlainType::int(),
        Span::point("dangling.lam", 21, 3),
    ));
    dangling.children.push(ChildDecl::new(
        "prod",
        "Producer",
        Span::point("dangling.lam", 22, 3),
    ));
    dangling.connections.push(Connection::new(
        PortRef::local("seed"),
        PortRef::child("prod", "seed"),
        Span::point("dangling.lam", 23, 3),
    ));
    let errs_dang = verify_module(&ReactorModule::new(vec![prod, dangling], "DanglingPipe"))
        .expect_err("unconnected linear port must fail");
    assert_eq!(errs_dang[0].code, codes::LINEAR_UNCONNECTED);
    assert!(!errs_dang[0].repair.is_empty());
}

#[test]
fn recursive_containment_cycle_rejected_during_flattening() {
    let mut a = ReactorDecl::new("NodeA", Span::point("rec.lam", 1, 1));
    a.children
        .push(ChildDecl::new("b", "NodeB", Span::point("rec.lam", 2, 3)));
    let mut b = ReactorDecl::new("NodeB", Span::point("rec.lam", 4, 1));
    b.children
        .push(ChildDecl::new("a", "NodeA", Span::point("rec.lam", 5, 3)));

    let errs = verify_module(&ReactorModule::new(vec![a, b], "NodeA"))
        .expect_err("containment cycle must fail");
    assert_eq!(errs[0].code, "E-REACTOR-CONTAINMENT-CYCLE");
    assert!(!errs[0].repair.is_empty());
}

#[test]
fn disjunctive_multi_trigger_with_linear_port_and_multiwriter_shared_port_lowers_cleanly() {
    let buf = PlainType::resource("Buf");
    let maybe_buf = PlainType::sum(PlainType::unit(), buf.clone());

    let mut mux = ReactorDecl::new("DisjunctiveMux", Span::synthetic("mux.lam"));
    mux.inputs
        .push(PortDecl::new("pkt", buf.clone(), Span::synthetic("mux.lam")));
    mux.inputs.push(PortDecl::new(
        "ctrl",
        PlainType::int(),
        Span::synthetic("mux.lam"),
    ));
    mux.outputs.push(PortDecl::new(
        "status",
        PlainType::int(),
        Span::synthetic("mux.lam"),
    ));

    // Reaction 1 (`priority 1`): disjunctive trigger `(pkt : 1 ⊕ Buf, ctrl : 1 ⊕ Int)` + shared `status`.
    mux.reactions.push(ReactionDecl {
        name: "merge".into(),
        priority: Priority::Ordered(1),
        state_flow: None,
        triggers: vec![
            TriggerBinding::port("opt_b", PortRef::local("pkt"), Span::synthetic("mux.lam")),
            TriggerBinding::port("opt_c", PortRef::local("ctrl"), Span::synthetic("mux.lam")),
        ],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("status"),
            Span::synthetic("mux.lam"),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::switch_cmp(
            vec![ReactionOp::InspectTag {
                sum_in: "opt_b".into(),
                tag_out: TypedReg::new("tag_b", PlainType::int()),
                sum_out: TypedReg::new("opt_b_1", maybe_buf),
                span: Span::synthetic("mux.lam"),
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_b"),
            LpvmVal::IntLit(0),
            ReactionBlock::done(vec![
                ReactionOp::UnpackInl {
                    sum_in: "opt_b_1".into(),
                    out: None,
                    span: Span::synthetic("mux.lam"),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("status"),
                    val: Some(LpvmVal::IntLit(1)),
                    span: Span::synthetic("mux.lam"),
                },
            ]),
            ReactionBlock::done(vec![
                ReactionOp::UnpackInr {
                    sum_in: "opt_b_1".into(),
                    out: Some(TypedReg::new("b_0", buf)),
                    span: Span::synthetic("mux.lam"),
                },
                ReactionOp::CallStepProc {
                    callee: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("cs_0", PlainType::int())],
                    span: Span::synthetic("mux.lam"),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("status"),
                    val: Some(LpvmVal::reg("cs_0")),
                    span: Span::synthetic("mux.lam"),
                },
            ]),
            Span::synthetic("mux.lam"),
        )),
        span: Span::synthetic("mux.lam"),
    });

    // Reaction 2 (`priority 2`): second prioritized writer to unrestricted `status : OutShare(Int)`!
    mux.reactions.push(ReactionDecl {
        name: "override_status".into(),
        priority: Priority::Ordered(2),
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "c_val",
            PortRef::local("ctrl"),
            Span::synthetic("mux.lam"),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("status"),
            Span::synthetic("mux.lam"),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
            port: PortRef::local("status"),
            val: Some(LpvmVal::reg("c_val")),
            span: Span::synthetic("mux.lam"),
        }])),
        span: Span::synthetic("mux.lam"),
    });

    let (_, lpvm) = compile_module(&ReactorModule::new(vec![mux], "DisjunctiveMux"))
        .expect("disjunctive linear trigger + multi-writer OutShare must compile");
    let step_str = lpvm
        .procs
        .iter()
        .find(|p| p.name == "step_tag_DisjunctiveMux")
        .expect("step_tag_DisjunctiveMux")
        .to_string();
    assert!(step_str.contains("or_int("));
    assert!(step_str.contains("unpack_inl("));
    assert_lpvm_well_formed_and_linear(&lpvm);
}

#[test]
fn direct_algebraic_feedback_loop_rejected_with_logical_action_repair() {
    let mut node = ReactorDecl::new("PassThrough", Span::point("alg.lam", 1, 1));
    node.inputs.push(PortDecl::new(
        "inp",
        PlainType::int(),
        Span::point("alg.lam", 2, 3),
    ));
    node.outputs.push(PortDecl::new(
        "out",
        PlainType::int(),
        Span::point("alg.lam", 3, 3),
    ));
    node.reactions.push(ReactionDecl {
        name: "fwd".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::port(
            "x",
            PortRef::local("inp"),
            Span::point("alg.lam", 4, 15),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("out"),
            Span::point("alg.lam", 4, 30),
        )],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
            port: PortRef::local("out"),
            val: Some(LpvmVal::reg("x")),
            span: Span::point("alg.lam", 5, 5),
        }])),
        span: Span::point("alg.lam", 4, 3),
    });

    let mut loop_root = ReactorDecl::new("DirectLoop", Span::point("alg.lam", 8, 1));
    loop_root
        .children
        .push(ChildDecl::new("a", "PassThrough", Span::point("alg.lam", 9, 3)));
    loop_root
        .children
        .push(ChildDecl::new("b", "PassThrough", Span::point("alg.lam", 10, 3)));
    loop_root.connections.push(Connection::new(
        PortRef::child("a", "out"),
        PortRef::child("b", "inp"),
        Span::point("alg.lam", 11, 3),
    ));
    loop_root.connections.push(Connection::new(
        PortRef::child("b", "out"),
        PortRef::child("a", "inp"),
        Span::point("alg.lam", 12, 3),
    ));

    let errs = verify_module(&ReactorModule::new(vec![node, loop_root], "DirectLoop"))
        .expect_err("direct algebraic loop must fail");
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].code, CAUSALITY_CYCLE_CODE);
    assert!(errs[0].violation.contains("a.fwd -> b.fwd -> a.fwd"));
    assert!(errs[0].repair.iter().any(|r| r.contains("logical action")));
    assert!(errs[0].blind_spot.as_deref().unwrap_or("").contains("T03"));
}

// ============================================================================
// Bounded `physical action` Ingress & `A_P` Scheduling (`specs/007-host-ffi.md` §3–§4)
// ============================================================================

/// Non-`Clone` linear test payload proving `EventQueue::push_physical` never clones
/// capabilities and returns unconsumed resources intact on `Full` / `Closed`.
#[derive(Debug, PartialEq, Eq)]
struct LinearTestBuf {
    id: u64,
    words: Vec<i64>,
}

#[derive(Debug, PartialEq, Eq)]
struct LinearTestHandle {
    id: u64,
    label: &'static str,
}

#[test]
fn spec_007_action_decl_capacity_defaults_and_effective_capacity() {
    assert_eq!(DEFAULT_PHYSICAL_CAPACITY, 64);

    let phys_default = ActionDecl::physical("rx", PlainType::int(), Span::synthetic("cap.lam"));
    assert_eq!(phys_default.origin, ActionOrigin::Physical);
    assert_eq!(phys_default.capacity, None);
    assert_eq!(
        phys_default.effective_capacity(),
        Some(DEFAULT_PHYSICAL_CAPACITY)
    );

    let phys_bounded = ActionDecl::physical("rx", PlainType::int(), Span::synthetic("cap.lam"))
        .with_capacity(8);
    assert_eq!(phys_bounded.capacity, Some(8));
    assert_eq!(phys_bounded.effective_capacity(), Some(8));

    let log_default = ActionDecl::logical("tick", PlainType::int(), Span::synthetic("cap.lam"));
    assert_eq!(log_default.origin, ActionOrigin::Logical);
    assert_eq!(log_default.capacity, None);
    assert_eq!(log_default.effective_capacity(), None);
}

#[test]
fn spec_007_neg_03_reaction_scheduling_physical_action_rejected_without_duplicates() {
    let buf = PlainType::resource("Buf");

    // Subcase A (`specs/007` `NEG-03` verbatim): `BadLoopback.bounce` binds `rx_pkt : ActCap(Buf)`
    // AND invokes `ScheduleAction { action: "rx_pkt", .. }`. Must emit exactly 1 diagnostic!
    let mut bad = ReactorDecl::new("BadLoopback", Span::point("bad_phys_sched.lam", 3, 1));
    bad.actions.push(
        ActionDecl::physical("rx_pkt", buf.clone(), Span::point("bad_phys_sched.lam", 4, 3))
            .with_min_delay(1)
            .with_policy(SpacingPolicy::Defer)
            .with_capacity(8),
    );
    bad.reactions.push(ReactionDecl {
        name: "bounce".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::action(
            "pkt",
            "rx_pkt",
            Span::point("bad_phys_sched.lam", 7, 16),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![ActionCapBinding::new(
            "rx_pkt",
            Span::point("bad_phys_sched.lam", 8, 16),
        )],
        body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::ScheduleAction {
            action: "rx_pkt".into(),
            delay: LpvmVal::IntLit(1),
            payload: Some(LpvmVal::reg("pkt")),
            span: Span::point("bad_phys_sched.lam", 10, 5),
        }])),
        span: Span::point("bad_phys_sched.lam", 6, 3),
    });

    let errs_a = verify_module(&ReactorModule::new(vec![bad], "BadLoopback"))
        .expect_err("NEG-03 physical action ActCap + schedule must fail");
    assert_eq!(
        errs_a.len(),
        1,
        "must deduplicate header ActCap and body ScheduleAction on same physical action"
    );
    let d_a = &errs_a[0];
    assert_eq!(d_a.code, codes::PHYSICAL_SCHEDULE);
    assert_eq!(d_a.location, Span::point("bad_phys_sched.lam", 8, 16));
    assert!(d_a.violation.contains("BadLoopback.bounce"));
    assert!(d_a.violation.contains("rx_pkt : ActCap(Buf)"));
    assert!(d_a.violation.contains("ActionOrigin::Physical"));
    let formatted_a = d_a.format_block();
    assert!(
        formatted_a.contains(
            "(1) Change `physical action rx_pkt` to `logical action rx_pkt : Buf [min_delay: 1, policy: Defer];` if `rx_pkt` is scheduled internally; OR (2) keep `physical action rx_pkt` for host ingress and declare a separate `logical action retry_pkt : Buf [min_delay: 1, policy: Defer];` for intra-reactor `schedule(~retry_pkt, ...)`"
        ),
        "unexpected repair block:\n{formatted_a}"
    );
    assert!(d_a.blind_spot.as_deref().unwrap_or("").contains("T03"));

    // Subcase B: Body `ScheduleAction` on a physical action WITHOUT declaring `ActCap` in header
    // (across both branches of a `SwitchCmp`) must still report `E-REACTOR-PHYSICAL-SCHEDULE` once!
    let mut direct_sched = ReactorDecl::new("DirectPhysSched", Span::point("direct_phys.lam", 1, 1));
    direct_sched.actions.push(
        ActionDecl::physical("irq", PlainType::int(), Span::point("direct_phys.lam", 2, 3))
            .with_capacity(4),
    );
    direct_sched.reactions.push(ReactionDecl {
        name: "bad_body".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::action(
            "x",
            "irq",
            Span::point("direct_phys.lam", 4, 15),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::switch_cmp(
            vec![],
            CmpOp::Gt,
            LpvmVal::reg("x"),
            LpvmVal::IntLit(0),
            ReactionBlock::done(vec![ReactionOp::ScheduleAction {
                action: "irq".into(),
                delay: LpvmVal::IntLit(1),
                payload: Some(LpvmVal::reg("x")),
                span: Span::point("direct_phys.lam", 6, 7),
            }]),
            ReactionBlock::done(vec![ReactionOp::AccessSymbol {
                target: ReactionTarget::Action("irq".into()),
                kind: AccessKind::Schedule,
                span: Span::point("direct_phys.lam", 8, 7),
            }]),
            Span::point("direct_phys.lam", 5, 5),
        )),
        span: Span::point("direct_phys.lam", 4, 3),
    });

    let errs_b = verify_module(&ReactorModule::new(vec![direct_sched], "DirectPhysSched"))
        .expect_err("body schedule on physical action without ActCap must fail");
    assert_eq!(errs_b.len(), 1);
    assert_eq!(errs_b[0].code, codes::PHYSICAL_SCHEDULE);
    assert_eq!(errs_b[0].location, Span::point("direct_phys.lam", 6, 7));
    assert!(errs_b[0].violation.contains("schedule(~irq, ...)"));
    assert!(errs_b[0].repair.iter().any(|r| r.contains("retry_irq")));
}

#[test]
fn spec_007_neg_04_invalid_action_capacities_and_linear_physical_drop_policies_rejected() {
    // Subcase A (`specs/007` `NEG-04` A verbatim): `capacity: 0` on physical action AND
    // `capacity: 16` on logical action both rejected with `E-REACTOR-INVALID-CAPACITY`.
    let mut bad_q = ReactorDecl::new("BadQueues", Span::point("bad_capacity.lam", 1, 1));
    bad_q.actions.push(
        ActionDecl::physical("rx_zero", PlainType::int(), Span::point("bad_capacity.lam", 2, 3))
            .with_capacity(0),
    );
    bad_q.actions.push(
        ActionDecl::logical("tick", PlainType::int(), Span::point("bad_capacity.lam", 3, 3))
            .with_min_delay(1)
            .with_capacity(16),
    );
    bad_q.reactions.push(ReactionDecl {
        name: "r1".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::action(
            "x",
            "rx_zero",
            Span::point("bad_capacity.lam", 5, 35),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::empty(),
        span: Span::point("bad_capacity.lam", 5, 3),
    });
    bad_q.reactions.push(ReactionDecl {
        name: "r2".into(),
        priority: Priority::Stateless,
        state_flow: None,
        triggers: vec![TriggerBinding::action(
            "y",
            "tick",
            Span::point("bad_capacity.lam", 6, 35),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::empty(),
        span: Span::point("bad_capacity.lam", 6, 3),
    });

    let errs_a = verify_module(&ReactorModule::new(vec![bad_q], "BadQueues"))
        .expect_err("NEG-04 invalid capacities must fail");
    assert_eq!(errs_a.len(), 2);

    // Note: `BTreeMap` orders `"rx_zero"` before `"tick"`.
    assert_eq!(errs_a[0].code, codes::INVALID_CAPACITY);
    assert_eq!(errs_a[0].location, Span::point("bad_capacity.lam", 2, 3));
    assert!(errs_a[0].violation.contains("BadQueues.rx_zero"));
    assert_eq!(
        errs_a[0].repair,
        vec!["Set a positive capacity such as `[capacity: 64]` on `rx_zero`, or omit `capacity` to use the default (`64`)"]
    );

    assert_eq!(errs_a[1].code, codes::INVALID_CAPACITY);
    assert_eq!(errs_a[1].location, Span::point("bad_capacity.lam", 3, 3));
    assert!(errs_a[1].violation.contains("BadQueues.tick"));
    let tick_block = errs_a[1].format_block();
    assert!(
        tick_block.contains(
            "(1) Remove `capacity: 16` from `logical action tick`; OR (2) change `logical action tick` to `physical action tick` if driven asynchronously from the host"
        ),
        "unexpected repair block:\n{tick_block}"
    );

    // Subcase B (`specs/007` `NEG-04` B): linear `physical action` with `Drop` or `Replace`
    // rejected with `E-REACTOR-LINEAR-DROP-POLICY`.
    let buf = PlainType::resource("Buf");
    for bad_policy in [SpacingPolicy::Drop, SpacingPolicy::Replace] {
        let mut leaky_nic = ReactorDecl::new("LeakyNic", Span::point("bad_phys_drop.lam", 3, 1));
        leaky_nic.actions.push(
            ActionDecl::physical("rx_pkt", buf.clone(), Span::point("bad_phys_drop.lam", 4, 3))
                .with_min_spacing(5)
                .with_policy(bad_policy)
                .with_capacity(16),
        );
        leaky_nic.reactions.push(ReactionDecl {
            name: "drain".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::action(
                "pkt",
                "rx_pkt",
                Span::point("bad_phys_drop.lam", 6, 33),
            )],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::CallStepProc {
                callee: "checksum_and_free".into(),
                inputs: vec![LpvmVal::reg("pkt")],
                outputs: vec![TypedReg::new("cs_0", PlainType::int())],
                span: Span::point("bad_phys_drop.lam", 7, 5),
            }])),
            span: Span::point("bad_phys_drop.lam", 6, 3),
        });

        let errs_b = verify_module(&ReactorModule::new(vec![leaky_nic], "LeakyNic"))
            .expect_err("linear physical action with Drop/Replace must fail");
        assert_eq!(errs_b.len(), 1);
        assert_eq!(errs_b[0].code, codes::LINEAR_DROP_POLICY);
        assert_eq!(errs_b[0].location, Span::point("bad_phys_drop.lam", 4, 3));
        assert!(errs_b[0].repair[0].contains("PushOutcome::Full"));
        assert!(errs_b[0].repair[0].contains("capacity: 16"));
    }
}

#[test]
fn spec_007_pos_02_nic_ingress_step_tag_zero_actq_and_bounded_clamping_trace() {
    let buf = PlainType::resource("Buf");

    // Build `NicIngress` (`specs/007` `POS-02`) plus an internal logical telemetry action
    // to verify physical actions appear ONLY in `triggered_actions` (`1 ⊕ Buf` input) and
    // NEVER in `scheduled_actions` (`ActQ` inputs/outputs)!
    let mut nic = ReactorDecl::new("NicIngress", Span::point("nic_driver.lam", 4, 1));
    nic.state = Some(StateDecl::with_init(
        "total_sum",
        PlainType::int(),
        Span::point("nic_driver.lam", 5, 3),
    ));
    nic.outputs.push(PortDecl::new(
        "last_mtu_ok",
        PlainType::bool_ty(),
        Span::point("nic_driver.lam", 6, 3),
    ));
    nic.actions.push(
        ActionDecl::physical("rx_pkt", buf.clone(), Span::point("nic_driver.lam", 7, 3))
            .with_min_delay(1)
            .with_min_spacing(5)
            .with_policy(SpacingPolicy::Defer)
            .with_capacity(2),
    );
    nic.actions.push(
        ActionDecl::logical("audit_tick", PlainType::int(), Span::point("nic_driver.lam", 8, 3))
            .with_min_delay(1),
    );

    nic.reactions.push(ReactionDecl {
        name: "on_packet".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::invariant(PlainType::int())),
        triggers: vec![TriggerBinding::action(
            "pkt",
            "rx_pkt",
            Span::point("nic_driver.lam", 11, 17),
        )],
        sources: vec![],
        effects: vec![EffectBinding::new(
            PortRef::local("last_mtu_ok"),
            Span::point("nic_driver.lam", 12, 17),
        )],
        actions: vec![ActionCapBinding::new(
            "audit_tick",
            Span::point("nic_driver.lam", 13, 17),
        )],
        body: ReactionBody::with_state_in(
            "tot_0",
            ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("pkt")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("pkt_1", buf),
                    ],
                    span: Span::point("nic_driver.lam", 15, 5),
                },
                ReactionOp::CallStepProc {
                    callee: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("pkt_1")],
                    outputs: vec![TypedReg::new("c_0", PlainType::int())],
                    span: Span::point("nic_driver.lam", 16, 5),
                },
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("c_0")],
                    outputs: vec![TypedReg::new("tot_1", PlainType::int())],
                    span: Span::point("nic_driver.lam", 17, 5),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("tot_1"),
                    span: Span::point("nic_driver.lam", 17, 5),
                },
                ReactionOp::PrimOp {
                    op: "le_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1500)],
                    outputs: vec![TypedReg::new("ok_0", PlainType::bool_ty())],
                    span: Span::point("nic_driver.lam", 18, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("last_mtu_ok"),
                    val: Some(LpvmVal::reg("ok_0")),
                    span: Span::point("nic_driver.lam", 19, 5),
                },
                ReactionOp::ScheduleAction {
                    action: "audit_tick".into(),
                    delay: LpvmVal::IntLit(1),
                    payload: Some(LpvmVal::reg("n_0")),
                    span: Span::point("nic_driver.lam", 20, 5),
                },
            ]),
        ),
        span: Span::point("nic_driver.lam", 9, 3),
    });

    let (verified, lpvm) =
        compile_module(&ReactorModule::new(vec![nic], "NicIngress")).expect("POS-02 must verify");
    assert_lpvm_well_formed_and_linear(&lpvm);

    let step_proc = lpvm
        .procs
        .iter()
        .find(|p| p.name == "step_tag_NicIngress")
        .expect("step_tag_NicIngress");
    let step_in_names: Vec<&str> = step_proc.inputs.iter().map(|r| r.name.as_str()).collect();
    let step_out_names: Vec<&str> = step_proc.outputs.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(
        step_in_names,
        vec!["total_sum_0", "rx_pkt_in", "actq_audit_tick_0"]
    );
    assert_eq!(
        step_out_names,
        vec!["total_sum_out", "actq_audit_tick_out", "last_mtu_ok_out"]
    );
    assert!(
        !step_in_names.iter().any(|n| n.contains("actq_rx_pkt"))
            && !step_out_names.iter().any(|n| n.contains("actq_rx_pkt")),
        "physical action `rx_pkt` must NEVER produce an `ActQ` register"
    );

    // Execute exact 6-step `POS-02` trace with non-`Clone` `LinearTestBuf`:
    let mut eq: EventQueue<LinearTestBuf> = EventQueue::from_hierarchy(&verified.hierarchy);
    assert_eq!(eq.action_capacity("rx_pkt"), Some(2));
    assert_eq!(eq.action_origin("rx_pkt"), Some(ActionOrigin::Physical));
    assert_eq!(eq.action_capacity("audit_tick"), None);
    assert_eq!(eq.action_origin("audit_tick"), Some(ActionOrigin::Logical));

    let has_startup = false;
    let mut last_tag: Option<Tag> = None;

    // 1. Push 1 (`t_phys = 10`, `Buf#1`): `g_floor = (10, 0)`, `min_delay: 1` => `(11, 0)`.
    let f1 = clamp_physical_floor(10, last_tag, has_startup);
    assert_eq!(f1, Tag::new(10, 0));
    assert_eq!(
        eq.push_physical(
            "rx_pkt",
            f1,
            LinearTestBuf {
                id: 1,
                words: vec![100, 20]
            }
        ),
        PushOutcome::Scheduled(Tag::new(11, 0))
    );
    assert_eq!(eq.pending_for_action("rx_pkt"), 1);

    // 2. Push 2 (`t_phys = 12`, `Buf#2`): `g_floor = (12, 0)`, `g_base = (13, 0)` < `11 + 5` => `(16, 0)`.
    let f2 = clamp_physical_floor(12, last_tag, has_startup);
    assert_eq!(f2, Tag::new(12, 0));
    assert_eq!(
        eq.push_physical(
            "rx_pkt",
            f2,
            LinearTestBuf {
                id: 2,
                words: vec![300]
            }
        ),
        PushOutcome::Scheduled(Tag::new(16, 0))
    );
    assert_eq!(eq.pending_for_action("rx_pkt"), 2);

    // 3. Push 3 Load Spike (`t_phys = 13`, `Buf#3`): `pending == 2 == capacity` => `Full` returning `Buf#3` intact!
    let f3 = clamp_physical_floor(13, last_tag, has_startup);
    let b3 = match eq.push_physical(
        "rx_pkt",
        f3,
        LinearTestBuf {
            id: 3,
            words: vec![400],
        },
    ) {
        PushOutcome::Full {
            capacity: 2,
            returned,
        } => returned,
        other => panic!("expected PushOutcome::Full, got {other:?}"),
    };
    assert_eq!(b3.id, 3);
    assert_eq!(b3.words, vec![400]);
    assert_eq!(eq.pending_for_action("rx_pkt"), 2);

    // 4. Step 1: pop `(11, 0)` (`Buf#1`), updating `last_tag = Some((11, 0))` and `pending = 1`.
    let (popped_tag, mut popped_events) = eq.pop_next_tag().expect("pops (11, 0)");
    assert_eq!(popped_tag, Tag::new(11, 0));
    assert_eq!(popped_events.remove("rx_pkt").expect("rx_pkt").id, 1);
    last_tag = Some(popped_tag);
    assert_eq!(eq.pending_for_action("rx_pkt"), 1);

    // 5. Retry Push 3 with skewed clock (`t_phys = 9 <= 11`):
    // `g_floor = (11, 1)`, `g_base = (12, 0)`, deferred past `(16, 0)` by `min_spacing: 5` => `(21, 0)`!
    let f3_retry = clamp_physical_floor(9, last_tag, has_startup);
    assert_eq!(f3_retry, Tag::new(11, 1));
    assert_eq!(
        eq.push_physical("rx_pkt", f3_retry, b3),
        PushOutcome::Scheduled(Tag::new(21, 0))
    );
    assert_eq!(eq.pending_for_action("rx_pkt"), 2);

    // 6. Drain remaining tags `(16, 0)` (`Buf#2`) and `(21, 0)` (`Buf#3`).
    let (t_next_1, mut ev_1) = eq.pop_next_tag().expect("pops (16, 0)");
    let (t_next_2, mut ev_2) = eq.pop_next_tag().expect("pops (21, 0)");
    assert_eq!((t_next_1, ev_1.remove("rx_pkt").expect("b2").id), (Tag::new(16, 0), 2));
    assert_eq!((t_next_2, ev_2.remove("rx_pkt").expect("b3").id), (Tag::new(21, 0), 3));
    assert!(eq.is_empty());
}

#[test]
fn spec_007_pos_03_startup_origin_clamping_shutdown_seal_and_unrestricted_drop_replace() {
    // 1. Exhaustive branch check of `clamp_physical_floor` (`specs/007` §4.2):
    assert_eq!(clamp_physical_floor(0, None, true), Tag::new(0, 1));
    assert_eq!(clamp_physical_floor(5, None, true), Tag::new(5, 0));
    assert_eq!(clamp_physical_floor(0, None, false), Tag::ORIGIN);
    assert_eq!(clamp_physical_floor(5, None, false), Tag::new(5, 0));
    assert_eq!(
        clamp_physical_floor(10, Some(Tag::new(10, 0)), false),
        Tag::new(10, 1)
    );
    assert_eq!(
        clamp_physical_floor(3, Some(Tag::new(10, 4)), true),
        Tag::new(10, 5)
    );
    assert_eq!(
        clamp_physical_floor(11, Some(Tag::new(10, 4)), true),
        Tag::new(11, 0)
    );

    // 2. `POS-03` `AuditWorker` linear `Handle` lifecycle + `t_phys = 0` startup origin preservation:
    let handle = PlainType::resource("Handle");
    let mut worker = ReactorDecl::new("AuditWorker", Span::synthetic("handle_drain.lam"));
    worker.state = Some(StateDecl::uninit(
        "log",
        handle.clone(),
        Span::synthetic("handle_drain.lam"),
    ));
    worker.actions.push(
        ActionDecl::physical("job_in", handle.clone(), Span::synthetic("handle_drain.lam"))
            .with_min_delay(0)
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Defer)
            .with_capacity(4),
    );
    worker.reactions.push(ReactionDecl {
        name: "init".into(),
        priority: Priority::Ordered(1),
        state_flow: Some(FlowType::new(PlainType::unit(), handle.clone())),
        triggers: vec![TriggerBinding::startup(Span::synthetic("handle_drain.lam"))],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::new(ReactionBlock::done(vec![
            ReactionOp::CallStepProc {
                callee: "open_audit_log".into(),
                inputs: vec![LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("log_0", handle.clone())],
                span: Span::synthetic("handle_drain.lam"),
            },
            ReactionOp::WriteState {
                val: LpvmVal::reg("log_0"),
                span: Span::synthetic("handle_drain.lam"),
            },
        ])),
        span: Span::synthetic("handle_drain.lam"),
    });
    worker.reactions.push(ReactionDecl {
        name: "process".into(),
        priority: Priority::Ordered(2),
        state_flow: Some(FlowType::invariant(handle.clone())),
        triggers: vec![TriggerBinding::action(
            "job",
            "job_in",
            Span::synthetic("handle_drain.lam"),
        )],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "log_in",
            ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "archive_job_handle".into(),
                    inputs: vec![LpvmVal::reg("log_in"), LpvmVal::reg("job")],
                    outputs: vec![TypedReg::new("log_next", handle.clone())],
                    span: Span::synthetic("handle_drain.lam"),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("log_next"),
                    span: Span::synthetic("handle_drain.lam"),
                },
            ]),
        ),
        span: Span::synthetic("handle_drain.lam"),
    });
    worker.reactions.push(ReactionDecl {
        name: "teardown".into(),
        priority: Priority::Ordered(3),
        state_flow: Some(FlowType::new(handle, PlainType::unit())),
        triggers: vec![TriggerBinding::shutdown(Span::synthetic("handle_drain.lam"))],
        sources: vec![],
        effects: vec![],
        actions: vec![],
        body: ReactionBody::with_state_in(
            "log_fin",
            ReactionBlock::done(vec![ReactionOp::CallStepProc {
                callee: "close_handle".into(),
                inputs: vec![LpvmVal::reg("log_fin")],
                outputs: vec![],
                span: Span::synthetic("handle_drain.lam"),
            }]),
        ),
        span: Span::synthetic("handle_drain.lam"),
    });

    let (verified, lpvm) = compile_module(&ReactorModule::new(vec![worker], "AuditWorker"))
        .expect("POS-03 AuditWorker must verify");
    assert_lpvm_well_formed_and_linear(&lpvm);

    let mut hq: EventQueue<LinearTestHandle> = EventQueue::from_hierarchy(&verified.hierarchy);
    let floor_0 = clamp_physical_floor(0, None, true);
    assert_eq!(floor_0, Tag::new(0, 1)); // `(0, 0)` preserved for `startup`!
    assert_eq!(
        hq.push_physical(
            "job_in",
            floor_0,
            LinearTestHandle {
                id: 1,
                label: "job:A"
            }
        ),
        PushOutcome::Scheduled(Tag::new(0, 1))
    );
    assert_eq!(
        hq.push_physical(
            "job_in",
            floor_0,
            LinearTestHandle {
                id: 2,
                label: "job:B"
            }
        ),
        PushOutcome::Scheduled(Tag::new(10, 0))
    );

    let (t_first, mut m_first) = hq.pop_next_tag().expect("pops (0, 1)");
    assert_eq!(t_first, Tag::new(0, 1));
    assert_eq!(m_first.remove("job_in").expect("job:A").id, 1);

    // Early shutdown drains `(10, 0)` (`Handle#2`) and seals subsequent ingress (`Closed`).
    let drained = hq.drain_for_shutdown();
    assert!(hq.is_closed());
    assert_eq!(drained.len(), 1);
    assert_eq!(drained[0].0, Tag::new(10, 0));
    assert_eq!(drained[0].1, "job_in");
    assert_eq!(drained[0].2.id, 2);

    let h4 = match hq.push_physical(
        "job_in",
        Tag::new(12, 0),
        LinearTestHandle {
            id: 4,
            label: "job:D",
        },
    ) {
        PushOutcome::Closed { returned } => returned,
        other => panic!("expected PushOutcome::Closed, got {other:?}"),
    };
    assert_eq!(h4.id, 4);

    // 3. `Unrestricted` physical actions with `Drop` and `Replace` at capacity (`specs/007` §4.2):
    let mut uq: EventQueue<i64> = EventQueue::new();
    uq.register_action(
        "drop_in",
        &ActionDecl::physical("drop_in", PlainType::int(), Span::synthetic("u.lam"))
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Drop)
            .with_capacity(2),
    );
    uq.register_action(
        "replace_in",
        &ActionDecl::physical("replace_in", PlainType::int(), Span::synthetic("u.lam"))
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Replace)
            .with_capacity(1),
    );

    // `Drop`: accepted at `(2, 0)`, then spacing collision at `(5, 0)` returns `Dropped { conflict_tag: (2, 0), returned }`.
    assert_eq!(
        uq.push_physical("drop_in", Tag::new(2, 0), 100),
        PushOutcome::Scheduled(Tag::new(2, 0))
    );
    assert_eq!(
        uq.push_physical("drop_in", Tag::new(5, 0), 200),
        PushOutcome::Dropped {
            conflict_tag: Tag::new(2, 0),
            returned: 200
        }
    );

    // `Replace` at `capacity: 1`:
    // - Push 1 at `(2, 0)` fills `1/1` capacity.
    // - Push 2 at `(5, 0)` violates `min_spacing: 10` while `(2, 0)` is STILL pending in `Q_E`:
    //   overwrites in place without increasing `pending` (NO false `Full`!).
    // - Push 3 at `(20, 0)` does NOT collide while `(2, 0)` is still pending => returns `Full { capacity: 1, returned: 30 }`!
    assert_eq!(
        uq.push_physical("replace_in", Tag::new(2, 0), 10),
        PushOutcome::Scheduled(Tag::new(2, 0))
    );
    assert_eq!(uq.pending_for_action("replace_in"), 1);
    assert_eq!(
        uq.push_physical("replace_in", Tag::new(5, 0), 20),
        PushOutcome::Scheduled(Tag::new(2, 0))
    );
    assert_eq!(uq.pending_for_action("replace_in"), 1);
    assert_eq!(
        uq.push_physical("replace_in", Tag::new(20, 0), 30),
        PushOutcome::Full {
            capacity: 1,
            returned: 30
        }
    );

    let (popped_t, popped_m) = uq.pop_next_tag().expect("pops (2, 0)");
    assert_eq!(popped_t, Tag::new(2, 0));
    assert_eq!(popped_m["drop_in"], 100);
    assert_eq!(popped_m["replace_in"], 20);

    // After `(2, 0)` has already fired, `Replace` at `(6, 0)` (violating `min_spacing: 10`) advances to `(12, 0)`.
    assert_eq!(
        uq.push_physical("replace_in", Tag::new(6, 0), 40),
        PushOutcome::Scheduled(Tag::new(12, 0))
    );
}

