//! Unified End-to-End Compiler, Relational Horn Verifier (`Oct_≠`),
//! Translation Validator, and Deterministic Multi-Tag Reactor Execution Engine
//! (`C-010`).
//!
//! Unites all five core Laminar crates (`laminar-core`, `laminar-flow`,
//! `laminar-reactor`, `laminar-verify`, and `laminar-lpvm`) around a single
//! strongly-moded Horn intermediate representation (`LPVM_L`):
//!
//! - [`pipeline`]: `ProgramUnit`, `CompileOptions`, `CompiledArtifact`,
//!   6-stage `compile_and_verify` (including pre- and post-DCE translation
//!   validation through `laminar-lpvm`'s small linear single-consumer kernel),
//!   and `render_diagnostics` (`Text` and `JsonLines`).
//! - [`bridge`]: Cross-crate IR seam normalizers for Flow intrinsic assertions,
//!   iso-recursive `Zip_<name>` -> `Zip(A)` zippers, Reactor `ActQ<A>` action
//!   accumulators, and whole-tag causal stage specialization.
//! - [`runtime`]: Deterministic `run_proc` evaluator wrapper and multi-tag
//!   superdense `ReactorSim` step driver.

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod bridge;
pub mod pipeline;
pub mod runtime;

pub use bridge::{
    DispatchEffectTarget, DispatchTriggerSource, ParallelTagPlan, ReactionDispatchAbi,
};
pub use laminar_lpvm::{
    ClockDriver, LoopbackSocketDriver, OsHostDrivers, TimerDriver, HOST_CLOCK_NOW_NS,
    HOST_SOCK_BIND_LOOPBACK, HOST_SOCK_CLOSE, HOST_SOCK_LOCAL_PORT, HOST_SOCK_RECV,
    HOST_SOCK_SEND_TO, HOST_TIMER_ARM, HOST_TIMER_CANCEL, HOST_TIMER_IS_READY,
};
pub use laminar_verify::{
    GoalCoord, OverflowPolicy, OverflowSafeSet, VerifyConfig, VerifyReport, ERR_INT_OVERFLOW,
};
pub use pipeline::{
    compile_and_verify, render_diagnostics, validate_host_bindings,
    validate_parallel_host_bindings, CompileOptions, CompiledArtifact, DiagnosticFormat,
    ProgramUnit, E_FFI_PARALLEL_EFFECT_RACE, E_PIPELINE_INVALID_CONTRACT,
    E_PIPELINE_LENS_EXTERN_UNSUPPORTED, E_PIPELINE_UNKNOWN_CONTRACT_TARGET,
    E_SCHED_INVALID_THREADS,
};
pub use runtime::{
    port_absent, port_present, port_present_unit, run_proc, run_proc_with_host,
    run_proc_with_host_mode, IngressError, IngressErrorKind, PendingQueueEntry, PushOutcome,
    ReactorSim, ReactorSimError, ReactorSimTrace, ShutdownMode, ShutdownReport, TagStepRecord,
    DEFAULT_MAX_TAG_STEPS, DEFAULT_SCHEDULER_THREADS, DEFAULT_STEP_BUDGET, MAX_SCHEDULER_THREADS,
};

#[cfg(test)]
mod tests {
    use laminar_core::{
        CmpOp, FlowType, LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmVal, PlainType, PosTerm,
        ProcContracts, RelAtom, Span, TypedReg, VarExpr,
    };
    use laminar_flow::{
        BinOp, CallArg, Expr, ExternProcDecl, FlowModule, FlowProcDecl, LensExpr, ProcParam,
        E_FLOW_BORROW_CONFLICT,
    };
    use laminar_lpvm::{RtVal, E_LPVM_REDEF};
    use laminar_reactor::{
        codes as reactor_codes, ActionCapBinding, ActionDecl, ChildDecl, Connection, EffectBinding,
        PortDecl, PortRef, Priority, ReactionBlock, ReactionBody, ReactionDecl, ReactionOp,
        ReactorDecl, ReactorModule, SpacingPolicy, StateDecl, Tag, TriggerBinding,
        CAUSALITY_CYCLE_CODE,
    };
    use laminar_verify::{
        ERR_DIV_BY_ZERO, ERR_INT_OVERFLOW, ERR_POSTCOND_UNMET, ERR_PRECOND_UNMET,
        ERR_UNPROVEN_ASSERT, ERR_ZENO_MICROSTEP,
    };

    use crate::{
        compile_and_verify, port_absent, port_present, port_present_unit, render_diagnostics,
        run_proc, CompileOptions, DiagnosticFormat, GoalCoord, OverflowPolicy, OverflowSafeSet,
        ProgramUnit, ReactorSim, ReactorSimError, DEFAULT_STEP_BUDGET,
    };

    fn pt(file: &str, line: u32, col: u32) -> Span {
        Span::point(file, line, col)
    }

    fn var(name: &str) -> LinTerm {
        LinTerm::Base(PosTerm::Var(name.into()))
    }

    fn cst(n: i64) -> LinTerm {
        LinTerm::Base(PosTerm::Const(n))
    }

    fn meas(m: &str, reg: &str) -> LinTerm {
        LinTerm::Base(PosTerm::Measure {
            measure: m.into(),
            reg: reg.into(),
        })
    }

    fn atom(op: CmpOp, lhs: LinTerm, rhs: LinTerm) -> RelAtom {
        RelAtom { op, lhs, rhs }
    }

    fn body_contains_op(body: &LpvmBody, target_op: &str) -> bool {
        for g in &body.goals {
            match g {
                LpvmGoal::PrimOp { op, .. } | LpvmGoal::Call { callee: op, .. }
                    if op == target_op =>
                {
                    return true;
                }
                _ => {}
            }
        }
        if let LpvmEnd::SwitchCmp {
            on_true, on_false, ..
        } = &body.end
        {
            body_contains_op(on_true, target_op) || body_contains_op(on_false, target_op)
        } else {
            false
        }
    }

    fn body_contains_assert(body: &LpvmBody) -> bool {
        if body
            .goals
            .iter()
            .any(|g| matches!(g, LpvmGoal::AssertCmp { .. }))
        {
            return true;
        }
        if let LpvmEnd::SwitchCmp {
            on_true, on_false, ..
        } = &body.end
        {
            body_contains_assert(on_true) || body_contains_assert(on_false)
        } else {
            false
        }
    }

    // =========================================================================
    // Test 1 — Flow -> Horn Verify -> DCE -> Translation Validate -> Execute
    // (`build_packet` + `rotate_both` + `pad_either` from `specs/001`)
    // =========================================================================

    #[test]
    fn test_01_flow_specs_001_verify_dce_validate_and_execute() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let open_h = PlainType::resource("OpenHandle");
        let closed_r = PlainType::resource("ClosedReceipt");
        let pair_r = PlainType::tensor(closed_r.clone(), closed_r.clone());
        let either_buf = PlainType::sum(buf.clone(), buf.clone());
        let f = "spec001_suite.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 1, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 1, 36)),
                ],
                PlainType::unit(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "freeze_buf",
                vec![ProcParam::value("b", buf.clone(), pt(f, 2, 24))],
                shared_bytes.clone(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "close_handle",
                vec![ProcParam::value("h", open_h.clone(), pt(f, 3, 26))],
                closed_r,
                pt(f, 3, 1),
            ),
        ];

        // 1. `build_packet(b: Buf, x: Int) -> !Bytes` (`POS-01`)
        let build_packet = FlowProcDecl::plain(
            "build_packet",
            vec![
                ProcParam::value("b", buf.clone(), pt(f, 5, 19)),
                ProcParam::value("x", PlainType::int(), pt(f, 5, 27)),
            ],
            shared_bytes,
            Expr::let_in(
                "_",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 6, 22))),
                        CallArg::Val(Expr::var("x", pt(f, 6, 26))),
                    ],
                    pt(f, 6, 11),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 7, 22))),
                            CallArg::Val(Expr::bin_op(
                                BinOp::Add,
                                Expr::var("x", pt(f, 7, 26)),
                                Expr::int(1, pt(f, 7, 30)),
                                pt(f, 7, 26),
                            )),
                        ],
                        pt(f, 7, 11),
                    ),
                    Expr::call(
                        "freeze_buf",
                        vec![CallArg::Val(Expr::var("b", pt(f, 8, 14)))],
                        pt(f, 8, 3),
                    ),
                    pt(f, 7, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        // 2. `rotate_both(h: OpenHandle, fresh: OpenHandle) -> ClosedReceipt ⊗ ClosedReceipt` (`POS-02`)
        let rotate_both = FlowProcDecl::plain(
            "rotate_both",
            vec![
                ProcParam::value("h", open_h.clone(), pt(f, 11, 18)),
                ProcParam::value("fresh", open_h, pt(f, 11, 33)),
            ],
            pair_r,
            Expr::let_in(
                "r1",
                Expr::call(
                    "close_handle",
                    vec![CallArg::Val(Expr::var("h", pt(f, 12, 25)))],
                    pt(f, 12, 12),
                ),
                Expr::let_in(
                    "_",
                    Expr::assign(
                        LensExpr::var("h", pt(f, 13, 12)),
                        Expr::var("fresh", pt(f, 13, 18)),
                        pt(f, 13, 12),
                    ),
                    Expr::let_in(
                        "r2",
                        Expr::call(
                            "close_handle",
                            vec![CallArg::Val(Expr::var("h", pt(f, 14, 25)))],
                            pt(f, 14, 12),
                        ),
                        Expr::pair(
                            Expr::var("r1", pt(f, 15, 4)),
                            Expr::var("r2", pt(f, 15, 8)),
                            pt(f, 15, 3),
                        ),
                        pt(f, 14, 3),
                    ),
                    pt(f, 13, 3),
                ),
                pt(f, 12, 3),
            ),
            pt(f, 11, 1),
        );

        // 3. `pad_either(~e: (Buf ⊕ Buf) / (Buf ⊕ Buf), ~log: Buf / Buf) -> 1` (`POS-03`)
        let pad_either = FlowProcDecl::plain(
            "pad_either",
            vec![
                ProcParam::borrow("e", either_buf, pt(f, 18, 17)),
                ProcParam::borrow("log", buf, pt(f, 18, 47)),
            ],
            PlainType::unit(),
            Expr::let_in(
                "_",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("log", pt(f, 19, 22))),
                        CallArg::Val(Expr::int(0, pt(f, 19, 28))),
                    ],
                    pt(f, 19, 11),
                ),
                Expr::case_sum_lens(
                    LensExpr::var("e", pt(f, 20, 8)),
                    "left",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("left", pt(f, 21, 31))),
                            CallArg::Val(Expr::int(1, pt(f, 21, 38))),
                        ],
                        pt(f, 21, 20),
                    ),
                    "right",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("right", pt(f, 22, 31))),
                            CallArg::Val(Expr::int(2, pt(f, 22, 39))),
                        ],
                        pt(f, 22, 20),
                    ),
                    pt(f, 20, 3),
                ),
                pt(f, 19, 3),
            ),
            pt(f, 18, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(
            externs,
            vec![build_packet, rotate_both, pad_either],
        ));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("all specs/001 positive Flow procedures must compile, verify, and validate");

        // Execute `build_packet`:
        let (pkt_outs, pkt_trace) = run_proc(
            &artifact,
            "build_packet",
            vec![RtVal::buf(1, vec![100]), RtVal::Int(7)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("build_packet must execute");
        assert_eq!(pkt_outs, vec![RtVal::shared_bytes(vec![100, 7, 8])]);
        assert_eq!(pkt_trace.frozen_bufs, vec![1]);
        assert!(pkt_trace.live_bufs.is_empty());
        assert!(pkt_trace.freed_bufs.is_empty());

        // Execute `rotate_both`:
        let (rot_outs, rot_trace) = run_proc(
            &artifact,
            "rotate_both",
            vec![RtVal::handle(10, "primary"), RtVal::handle(20, "rotated")],
            DEFAULT_STEP_BUDGET,
        )
        .expect("rotate_both must execute");
        assert_eq!(rot_trace.closed_handles, vec![10, 20]);
        assert!(rot_trace.live_handles.is_empty());
        match &rot_outs[..] {
            [RtVal::Pair(lhs, rhs)] => match (lhs.as_ref(), rhs.as_ref()) {
                (
                    RtVal::Receipt {
                        handle_id: 10,
                        label: l1,
                        ..
                    },
                    RtVal::Receipt {
                        handle_id: 20,
                        label: l2,
                        ..
                    },
                ) => {
                    assert_eq!(l1, "primary");
                    assert_eq!(l2, "rotated");
                }
                other => panic!("unexpected receipt pair: {other:?}"),
            },
            other => panic!("unexpected rotate_both outputs: {other:?}"),
        }

        // Execute `pad_either` on both `Inl` and `Inr` arms:
        let (inl_outs, inl_trace) = run_proc(
            &artifact,
            "pad_either",
            vec![
                RtVal::Inl(Some(Box::new(RtVal::buf(2, vec![50])))),
                RtVal::buf(3, Vec::new()),
            ],
            DEFAULT_STEP_BUDGET,
        )
        .expect("pad_either Inl must execute");
        assert_eq!(
            inl_outs,
            vec![
                RtVal::Inl(Some(Box::new(RtVal::buf(2, vec![50, 1])))),
                RtVal::buf(3, vec![0]),
            ]
        );
        assert_eq!(inl_trace.live_bufs, vec![2, 3]);

        let (inr_outs, inr_trace) = run_proc(
            &artifact,
            "pad_either",
            vec![
                RtVal::Inr(Some(Box::new(RtVal::buf(4, vec![60])))),
                RtVal::buf(5, Vec::new()),
            ],
            DEFAULT_STEP_BUDGET,
        )
        .expect("pad_either Inr must execute");
        assert_eq!(
            inr_outs,
            vec![
                RtVal::Inr(Some(Box::new(RtVal::buf(4, vec![60, 2])))),
                RtVal::buf(5, vec![0]),
            ]
        );
        assert_eq!(inr_trace.live_bufs, vec![4, 5]);
    }

    // =========================================================================
    // Test 2 — End-to-End Recursive Zipper Lens (`nth_buf`) Verified & Executed
    // =========================================================================

    #[test]
    fn test_02_recursive_zipper_nth_buf_verified_and_executed_in_place() {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");
        let head_tail = PlainType::tensor(buf.clone(), list_buf.clone());
        let f = "nth_buf_e2e.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "uncons_buf",
                vec![ProcParam::value("xs", list_buf.clone(), pt(f, 1, 24))],
                head_tail.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "cons_buf",
                vec![
                    ProcParam::value("h", buf.clone(), pt(f, 2, 22)),
                    ProcParam::value("t", list_buf.clone(), pt(f, 2, 31)),
                ],
                list_buf.clone(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 3, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 3, 36)),
                ],
                PlainType::unit(),
                pt(f, 3, 1),
            ),
        ];

        let uncons_lens = LensExpr::lens_lit(
            Expr::call(
                "uncons_buf",
                vec![CallArg::Val(Expr::var("xs", pt(f, 6, 48)))],
                pt(f, 6, 37),
            ),
            "p",
            head_tail,
            Expr::let_pair(
                "h_new",
                "t_new",
                Expr::var("p", pt(f, 7, 26)),
                Expr::assign(
                    LensExpr::var("xs", pt(f, 8, 5)),
                    Expr::call(
                        "cons_buf",
                        vec![
                            CallArg::Val(Expr::var("h_new", pt(f, 8, 21))),
                            CallArg::Val(Expr::var("t_new", pt(f, 8, 28))),
                        ],
                        pt(f, 8, 12),
                    ),
                    pt(f, 8, 5),
                ),
                pt(f, 7, 5),
            ),
            pt(f, 6, 16),
        );

        let nth_body = LensExpr::let_pair_lens(
            "h",
            "t",
            uncons_lens,
            LensExpr::if_lens(
                Expr::bin_op(
                    BinOp::Eq,
                    Expr::var("i", pt(f, 10, 6)),
                    Expr::int(0, pt(f, 10, 11)),
                    pt(f, 10, 6),
                ),
                LensExpr::var("h", pt(f, 11, 5)),
                LensExpr::call_lens(
                    "nth_buf",
                    vec![
                        CallArg::Lens(LensExpr::var("t", pt(f, 13, 13))),
                        CallArg::Val(Expr::bin_op(
                            BinOp::Sub,
                            Expr::var("i", pt(f, 13, 17)),
                            Expr::int(1, pt(f, 13, 21)),
                            pt(f, 13, 17),
                        )),
                    ],
                    pt(f, 13, 5),
                ),
                pt(f, 10, 3),
            ),
            pt(f, 6, 3),
        );

        let nth_proc = FlowProcDecl::lens(
            "nth_buf",
            vec![
                ProcParam::borrow("xs", list_buf.clone(), pt(f, 5, 14)),
                ProcParam::value("i", PlainType::int(), pt(f, 5, 40)),
            ],
            FlowType::invariant(buf),
            nth_body,
            pt(f, 5, 1),
        );

        let mutate_second = FlowProcDecl::plain(
            "mutate_second",
            vec![ProcParam::borrow("xs", list_buf, pt(f, 16, 20))],
            PlainType::unit(),
            Expr::call(
                "append_int",
                vec![
                    CallArg::Lens(LensExpr::call_lens(
                        "nth_buf",
                        vec![
                            CallArg::Lens(LensExpr::var("xs", pt(f, 17, 23))),
                            CallArg::Val(Expr::int(1, pt(f, 17, 27))),
                        ],
                        pt(f, 17, 14),
                    )),
                    CallArg::Val(Expr::int(99, pt(f, 17, 31))),
                ],
                pt(f, 17, 3),
            ),
            pt(f, 16, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![nth_proc, mutate_second]))
            .with_contract(
                "nth_buf",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("i_0")),
                        atom(CmpOp::Lt, var("i_0"), meas("len", "xs_0")),
                    ],
                    ensures: vec![atom(CmpOp::Eq, meas("depth", "z_out"), var("i_0"))],
                    decreases: Some(VarExpr::Term(var("i_0"))),
                },
            )
            .with_contract(
                "mutate_second",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(2), meas("len", "xs_0"))],
                    ensures: vec![],
                    decreases: None,
                },
            )
            .with_public_roots(["mutate_second"]);

        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("recursive nth_buf zipper + caller must verify and translation-validate");

        let input_list = RtVal::List(vec![
            RtVal::buf(1, vec![10]),
            RtVal::buf(2, vec![20]),
            RtVal::buf(3, vec![30]),
        ]);

        let (outs, trace) = run_proc(
            &artifact,
            "mutate_second",
            vec![input_list],
            DEFAULT_STEP_BUDGET,
        )
        .expect("mutate_second must execute cleanly");

        assert_eq!(
            outs,
            vec![RtVal::List(vec![
                RtVal::buf(1, vec![10]),
                RtVal::buf(2, vec![20, 99]),
                RtVal::buf(3, vec![30]),
            ])]
        );
        // Exact buffer IDs #1, #2, #3 preserved in place with zero leaks or clones!
        assert_eq!(trace.live_bufs, vec![1, 2, 3]);
        assert!(trace.freed_bufs.is_empty());
        assert!(trace.frozen_bufs.is_empty());
    }

    // =========================================================================
    // Test 3 — Zero-Cost Verified Linear Bounds Checking Pipeline (`specs/003` `POS-03`)
    // =========================================================================

    #[test]
    fn test_03_zero_cost_verified_linear_bounds_checking_erases_assert_and_len_buf() {
        let buf = PlainType::resource("Buf");
        let f = "pos03_bounds.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "len_buf",
                vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 20))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "assert_lt",
                vec![
                    ProcParam::value("lhs", PlainType::int(), pt(f, 2, 22)),
                    ProcParam::value("rhs", PlainType::int(), pt(f, 2, 33)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "set_buf",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 3, 20)),
                    ProcParam::value("idx", PlainType::int(), pt(f, 3, 33)),
                    ProcParam::value("val", PlainType::int(), pt(f, 3, 44)),
                ],
                PlainType::unit(),
                pt(f, 3, 1),
            ),
        ];

        let write_head_checked = FlowProcDecl::plain(
            "write_head_checked",
            vec![
                ProcParam::borrow("b", buf, pt(f, 5, 25)),
                ProcParam::value("v", PlainType::int(), pt(f, 5, 38)),
            ],
            PlainType::unit(),
            Expr::let_in(
                "n",
                Expr::call(
                    "len_buf",
                    vec![CallArg::Lens(LensExpr::var("b", pt(f, 6, 19)))],
                    pt(f, 6, 11),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "assert_lt",
                        vec![
                            CallArg::Val(Expr::int(0, pt(f, 7, 21))),
                            CallArg::Val(Expr::var("n", pt(f, 7, 24))),
                        ],
                        pt(f, 7, 11),
                    ),
                    Expr::call(
                        "set_buf",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 8, 11))),
                            CallArg::Val(Expr::int(0, pt(f, 8, 15))),
                            CallArg::Val(Expr::var("v", pt(f, 8, 18))),
                        ],
                        pt(f, 8, 3),
                    ),
                    pt(f, 7, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![write_head_checked]))
            .with_contract(
                "write_head_checked",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(1), meas("len", "b_0"))],
                    ensures: vec![atom(CmpOp::Eq, meas("len", "b_out"), meas("len", "b_0"))],
                    decreases: None,
                },
            )
            .with_public_roots(["write_head_checked"]);

        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-03 write_head_checked must verify, optimize, and translation-validate");

        // Pre-optimization module had BOTH `len_buf` and `AssertCmp`:
        let pre_proc = &artifact.pre_opt_lpvm.procs[0];
        assert!(body_contains_op(&pre_proc.body, "len_buf"));
        assert!(body_contains_assert(&pre_proc.body));

        // Final optimized module has ERASED `AssertCmp` AND collapsed `len_buf`!
        assert_eq!(artifact.lpvm.procs.len(), 1);
        let opt_proc = &artifact.lpvm.procs[0];
        assert!(!body_contains_assert(&opt_proc.body));
        assert!(!body_contains_op(&opt_proc.body, "len_buf"));
        assert!(body_contains_op(&opt_proc.body, "set_buf"));
        assert_eq!(
            opt_proc.body.goals.len(),
            1,
            "expected single in-place `set_buf` instruction, got:\n{opt_proc}"
        );

        // Execute in-place mutation via `run_proc`:
        let (outs, trace) = run_proc(
            &artifact,
            "write_head_checked",
            vec![RtVal::buf(42, vec![10, 20, 30]), RtVal::Int(777)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("write_head_checked must execute");

        assert_eq!(outs, vec![RtVal::buf(42, vec![777, 20, 30])]);
        assert_eq!(trace.steps, 1);
        assert_eq!(trace.live_bufs, vec![42]);
        assert!(trace.freed_bufs.is_empty());
    }

    // =========================================================================
    // Test 4 — Cross-Reactor Relational Conservation Proof & Multi-Tag Execution
    // (`specs/002` `POS-04`)
    // =========================================================================

    fn build_conservation_reactor_module(sent_delta_port_val: i64) -> ReactorModule {
        let f = "conservation.lam";

        let mut sender = ReactorDecl::new("Sender", pt(f, 1, 1));
        sender.state = Some(StateDecl::with_init("sent", PlainType::int(), pt(f, 2, 3)));
        sender
            .inputs
            .push(PortDecl::new("tick", PlainType::unit(), pt(f, 3, 3)));
        sender
            .outputs
            .push(PortDecl::new("xfer", PlainType::int(), pt(f, 4, 3)));
        sender.reactions.push(ReactionDecl {
            name: "emit".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::unit_port(
                PortRef::local("tick"),
                pt(f, 6, 17),
            )],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("xfer"), pt(f, 7, 17))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "sent_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("sent_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("sent_1", PlainType::int())],
                        span: pt(f, 9, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("sent_1"),
                        span: pt(f, 9, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("xfer"),
                        val: Some(LpvmVal::IntLit(sent_delta_port_val)),
                        span: pt(f, 10, 5),
                    },
                ]),
            ),
            span: pt(f, 5, 3),
        });

        let mut receiver = ReactorDecl::new("Receiver", pt(f, 13, 1));
        receiver.state = Some(StateDecl::with_init(
            "rcvd",
            PlainType::int(),
            pt(f, 14, 3),
        ));
        receiver
            .inputs
            .push(PortDecl::new("xfer", PlainType::int(), pt(f, 15, 3)));
        receiver.reactions.push(ReactionDecl {
            name: "ingest".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::port(
                "v_0",
                PortRef::local("xfer"),
                pt(f, 17, 17),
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
                        span: pt(f, 19, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("rcvd_1"),
                        span: pt(f, 19, 5),
                    },
                ]),
            ),
            span: pt(f, 16, 3),
        });

        let mut conservation = ReactorDecl::new("Conservation", pt(f, 22, 1));
        conservation
            .inputs
            .push(PortDecl::new("tick", PlainType::unit(), pt(f, 23, 3)));
        conservation
            .children
            .push(ChildDecl::new("sender", "Sender", pt(f, 24, 3)));
        conservation
            .children
            .push(ChildDecl::new("rcvr", "Receiver", pt(f, 25, 3)));
        conservation.connections.push(Connection::new(
            PortRef::local("tick"),
            PortRef::child("sender", "tick"),
            pt(f, 26, 3),
        ));
        conservation.connections.push(Connection::new(
            PortRef::child("sender", "xfer"),
            PortRef::child("rcvr", "xfer"),
            pt(f, 27, 3),
        ));

        ReactorModule::new(vec![sender, receiver, conservation], "Conservation")
    }

    #[test]
    fn test_04_cross_reactor_conservation_proof_and_multi_tag_execution() {
        let conservation_contract = ProcContracts {
            requires: vec![atom(CmpOp::Eq, var("sent_0"), var("rcvd_0"))],
            ensures: vec![atom(CmpOp::Eq, var("sent_1"), var("rcvd_1"))],
            decreases: None,
        };

        // 1. Positive inductive proof + translation validation:
        let unit = ProgramUnit::from_reactors(build_conservation_reactor_module(1))
            .with_contract("step_tag_Conservation", conservation_contract.clone());

        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("step_tag_Conservation must prove `sent == rcvd` inductively via Oct_≠");

        // 2. Non-vacuity check: breaking conservation (`xfer = 2` while `sent += 1`) is rejected!
        let broken_unit = ProgramUnit::from_reactors(build_conservation_reactor_module(2))
            .with_contract("step_tag_Conservation", conservation_contract);
        let broken_errs = compile_and_verify(&broken_unit, &CompileOptions::new())
            .expect_err("broken conservation must fail Oct_≠ postcondition");
        assert!(broken_errs.iter().any(|d| d.code == ERR_POSTCOND_UNMET));

        // 3. Multi-tag deterministic execution across 5 tags (3 Present, 2 Absent):
        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("default states (0, 0)");
        let trace = sim
            .run_timed(vec![
                (Tag::new(0, 0), vec![port_present_unit()]),
                (Tag::new(1, 0), vec![port_absent()]),
                (Tag::new(2, 0), vec![port_present_unit()]),
                (Tag::new(3, 0), vec![port_absent()]),
                (Tag::new(4, 0), vec![port_present_unit()]),
            ])
            .expect("5-tag Conservation simulation must succeed");

        assert_eq!(
            trace.state_history(),
            vec![
                (Tag::new(0, 0), vec![RtVal::Int(1), RtVal::Int(1)]),
                (Tag::new(1, 0), vec![RtVal::Int(1), RtVal::Int(1)]),
                (Tag::new(2, 0), vec![RtVal::Int(2), RtVal::Int(2)]),
                (Tag::new(3, 0), vec![RtVal::Int(2), RtVal::Int(2)]),
                (Tag::new(4, 0), vec![RtVal::Int(3), RtVal::Int(3)]),
            ]
        );
        assert_eq!(trace.final_state, vec![RtVal::Int(3), RtVal::Int(3)]);
    }

    // =========================================================================
    // Test 5 — Zero-Copy Linear `Buf` Reactor Handoff Executed End-to-End (`POS-01`)
    // =========================================================================

    #[test]
    fn test_05_zero_copy_linear_buf_reactor_handoff_with_flow_helpers() {
        let buf = PlainType::resource("Buf");
        let f = "pos01_pipeline.lam";

        // Flow helpers invoked directly from Producer & Consumer reactions!
        let flow_externs = vec![
            ExternProcDecl::plain(
                "alloc_buf",
                vec![ProcParam::value("seed", PlainType::int(), pt(f, 1, 23))],
                buf.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 2, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 2, 36)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "checksum_and_free",
                vec![ProcParam::value("b", buf.clone(), pt(f, 3, 31))],
                PlainType::int(),
                pt(f, 3, 1),
            ),
        ];

        // `build_buf_pkt(seed: Int) -> Buf`: allocates `[seed]` and appends `1` via `~b`.
        let build_buf_pkt = FlowProcDecl::plain(
            "build_buf_pkt",
            vec![ProcParam::value("seed", PlainType::int(), pt(f, 5, 20))],
            buf.clone(),
            Expr::let_in(
                "b",
                Expr::call(
                    "alloc_buf",
                    vec![CallArg::Val(Expr::var("seed", pt(f, 6, 21)))],
                    pt(f, 6, 11),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 7, 22))),
                            CallArg::Val(Expr::int(1, pt(f, 7, 26))),
                        ],
                        pt(f, 7, 11),
                    ),
                    Expr::var("b", pt(f, 8, 3)),
                    pt(f, 7, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        // `consume_buf_pkt(b: Buf) -> Int`: appends trailer `5` and calls `checksum_and_free`.
        let consume_buf_pkt = FlowProcDecl::plain(
            "consume_buf_pkt",
            vec![ProcParam::value("b", buf.clone(), pt(f, 10, 22))],
            PlainType::int(),
            Expr::let_in(
                "_",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 11, 22))),
                        CallArg::Val(Expr::int(5, pt(f, 11, 26))),
                    ],
                    pt(f, 11, 11),
                ),
                Expr::call(
                    "checksum_and_free",
                    vec![CallArg::Val(Expr::var("b", pt(f, 12, 21)))],
                    pt(f, 12, 3),
                ),
                pt(f, 11, 3),
            ),
            pt(f, 10, 1),
        );

        let mut prod = ReactorDecl::new("Producer", pt(f, 15, 1));
        prod.inputs
            .push(PortDecl::new("seed", PlainType::int(), pt(f, 16, 3)));
        prod.outputs
            .push(PortDecl::new("pkt", buf.clone(), pt(f, 17, 3)));
        prod.reactions.push(ReactionDecl {
            name: "emit".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::port(
                "s_0",
                PortRef::local("seed"),
                pt(f, 19, 17),
            )],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("pkt"), pt(f, 20, 17))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "build_buf_pkt".into(),
                    inputs: vec![LpvmVal::reg("s_0")],
                    outputs: vec![TypedReg::new("b_pkt", buf.clone())],
                    span: pt(f, 22, 5),
                },
                ReactionOp::SendPort {
                    port: PortRef::local("pkt"),
                    val: Some(LpvmVal::reg("b_pkt")),
                    span: pt(f, 23, 5),
                },
            ])),
            span: pt(f, 18, 3),
        });

        let mut cons = ReactorDecl::new("Consumer", pt(f, 26, 1));
        cons.state = Some(StateDecl::with_init("total", PlainType::int(), pt(f, 27, 3)));
        cons.inputs.push(PortDecl::new("pkt", buf, pt(f, 28, 3)));
        cons.reactions.push(ReactionDecl {
            name: "ingest".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::port(
                "b_in",
                PortRef::local("pkt"),
                pt(f, 30, 17),
            )],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "tot_0",
                ReactionBlock::done(vec![
                    ReactionOp::CallStepProc {
                        callee: "consume_buf_pkt".into(),
                        inputs: vec![LpvmVal::reg("b_in")],
                        outputs: vec![TypedReg::new("sum_0", PlainType::int())],
                        span: pt(f, 32, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("sum_0")],
                        outputs: vec![TypedReg::new("tot_1", PlainType::int())],
                        span: pt(f, 33, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("tot_1"),
                        span: pt(f, 33, 5),
                    },
                ]),
            ),
            span: pt(f, 29, 3),
        });

        let mut pipe = ReactorDecl::new("Pipeline", pt(f, 36, 1));
        pipe.inputs
            .push(PortDecl::new("seed", PlainType::int(), pt(f, 37, 3)));
        pipe.children
            .push(ChildDecl::new("prod", "Producer", pt(f, 38, 3)));
        pipe.children
            .push(ChildDecl::new("cons", "Consumer", pt(f, 39, 3)));
        pipe.connections.push(Connection::new(
            PortRef::local("seed"),
            PortRef::child("prod", "seed"),
            pt(f, 40, 3),
        ));
        pipe.connections.push(Connection::new(
            PortRef::child("prod", "pkt"),
            PortRef::child("cons", "pkt"),
            pt(f, 41, 3),
        ));

        let unit = ProgramUnit::from_flow(FlowModule::new(
            flow_externs,
            vec![build_buf_pkt, consume_buf_pkt],
        ))
        .with_reactors(ReactorModule::new(vec![prod, cons, pipe], "Pipeline"))
        .with_public_roots(["step_tag_Pipeline"]);

        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("merged Flow + Reactor linear Buf pipeline must compile and validate");

        // Run across 4 tags: Present(10) -> Absent -> Present(20) -> Present(30).
        // Each Present(s) builds `[s, 1, 5]` -> checksum `s + 6` (`16`, `26`, `36`; total = `78`).
        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("default total = 0");
        let trace = sim
            .run_timed(vec![
                (Tag::new(0, 0), vec![port_present(RtVal::Int(10))]),
                (Tag::new(1, 0), vec![port_absent()]),
                (Tag::new(2, 0), vec![port_present(RtVal::Int(20))]),
                (Tag::new(3, 0), vec![port_present(RtVal::Int(30))]),
            ])
            .expect("multi-tag linear Buf handoff must execute");

        assert_eq!(
            trace.state_history(),
            vec![
                (Tag::new(0, 0), vec![RtVal::Int(16)]),
                (Tag::new(1, 0), vec![RtVal::Int(16)]),
                (Tag::new(2, 0), vec![RtVal::Int(42)]),
                (Tag::new(3, 0), vec![RtVal::Int(78)]),
            ]
        );

        // Verify zero buffer leaks (`live_bufs == []`) at EVERY tag and exact 1 alloc+free on Present tags!
        for (idx, step) in trace.steps.iter().enumerate() {
            assert!(
                step.exec_trace.live_bufs.is_empty(),
                "tag step #{idx} leaked live buffers: {:?}",
                step.exec_trace.live_bufs
            );
            if idx == 1 {
                assert!(step.exec_trace.freed_bufs.is_empty());
            } else {
                assert_eq!(step.exec_trace.freed_bufs.len(), 1);
            }
        }
    }

    // =========================================================================
    // Test 6 — Unified Negative Repair Diagnostics Across All Frontends
    // (`Text` & `JsonLines`)
    // =========================================================================

    #[test]
    fn test_06_unified_negative_repair_diagnostics_text_and_jsonlines() {
        let buf = PlainType::resource("Buf");

        // 1. `E-FLOW-BORROW-CONFLICT`: aliased `~b` lens arguments in `FlowModule`
        {
            let f = "neg_flow.lam";
            let flow = FlowModule::new(
                vec![ExternProcDecl::plain(
                    "swap_bufs",
                    vec![
                        ProcParam::borrow("x", buf.clone(), pt(f, 1, 22)),
                        ProcParam::borrow("y", buf.clone(), pt(f, 1, 35)),
                    ],
                    PlainType::unit(),
                    pt(f, 1, 1),
                )],
                vec![FlowProcDecl::plain(
                    "bad_alias",
                    vec![ProcParam::borrow("b", buf.clone(), pt(f, 2, 16))],
                    PlainType::unit(),
                    Expr::call(
                        "swap_bufs",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 3, 14))),
                            CallArg::Lens(LensExpr::var("b", pt(f, 3, 18))),
                        ],
                        pt(f, 3, 3),
                    ),
                    pt(f, 2, 1),
                )],
            );

            let diags = compile_and_verify(&ProgramUnit::from_flow(flow), &CompileOptions::new())
                .expect_err("aliased lenses must fail with E-FLOW-BORROW-CONFLICT");
            assert_eq!(diags[0].code, E_FLOW_BORROW_CONFLICT);

            let txt = render_diagnostics(&diags, DiagnosticFormat::Text);
            let jsl = render_diagnostics(&diags, DiagnosticFormat::JsonLines);
            assert!(txt.starts_with("FAIL [E-FLOW-BORROW-CONFLICT] neg_flow.lam:"));
            assert!(txt.contains("  violation:  "));
            assert!(txt.contains("  repair:     "));
            assert!(jsl.starts_with("{\"code\":\"E-FLOW-BORROW-CONFLICT\""));
            assert!(!jsl.contains('\n') || jsl.lines().count() == diags.len());
        }

        // 2. `E-REACTOR-LINEAR-FANOUT`: 1-to-2 multicast of linear `Buf` port
        {
            let f = "neg_fanout.lam";
            let mut src = ReactorDecl::new("Src", pt(f, 1, 1));
            src.inputs
                .push(PortDecl::new("go", PlainType::unit(), pt(f, 2, 3)));
            src.outputs
                .push(PortDecl::new("out", buf.clone(), pt(f, 3, 3)));
            src.reactions.push(ReactionDecl {
                name: "emit".into(),
                priority: Priority::Stateless,
                state_flow: None,
                triggers: vec![TriggerBinding::unit_port(PortRef::local("go"), pt(f, 4, 10))],
                sources: vec![],
                effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 4, 20))],
                actions: vec![],
                body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::OmitPort {
                    port: PortRef::local("out"),
                    span: pt(f, 5, 5),
                }])),
                span: pt(f, 4, 3),
            });

            let make_sink = |name: &str, line: u32| {
                let mut s = ReactorDecl::new(name, pt(f, line, 1));
                s.inputs
                    .push(PortDecl::new("inp", buf.clone(), pt(f, line + 1, 3)));
                s.reactions.push(ReactionDecl {
                    name: "consume".into(),
                    priority: Priority::Stateless,
                    state_flow: None,
                    triggers: vec![TriggerBinding::port(
                        "b_0",
                        PortRef::local("inp"),
                        pt(f, line + 2, 10),
                    )],
                    sources: vec![],
                    effects: vec![],
                    actions: vec![],
                    body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::PrimOp {
                        op: "checksum_and_free".into(),
                        inputs: vec![LpvmVal::reg("b_0")],
                        outputs: vec![TypedReg::new("ign", PlainType::int())],
                        span: pt(f, line + 3, 5),
                    }])),
                    span: pt(f, line + 2, 3),
                });
                s
            };

            let mut top = ReactorDecl::new("BadFanout", pt(f, 20, 1));
            top.inputs
                .push(PortDecl::new("go", PlainType::unit(), pt(f, 21, 3)));
            top.children.push(ChildDecl::new("s", "Src", pt(f, 22, 3)));
            top.children
                .push(ChildDecl::new("c1", "SinkA", pt(f, 23, 3)));
            top.children
                .push(ChildDecl::new("c2", "SinkB", pt(f, 24, 3)));
            top.connections.push(Connection::new(
                PortRef::local("go"),
                PortRef::child("s", "go"),
                pt(f, 25, 3),
            ));
            top.connections.push(Connection::new(
                PortRef::child("s", "out"),
                PortRef::child("c1", "inp"),
                pt(f, 26, 3),
            ));
            top.connections.push(Connection::new(
                PortRef::child("s", "out"),
                PortRef::child("c2", "inp"),
                pt(f, 27, 3),
            ));

            let r_mod = ReactorModule::new(
                vec![src, make_sink("SinkA", 8), make_sink("SinkB", 14), top],
                "BadFanout",
            );
            let diags =
                compile_and_verify(&ProgramUnit::from_reactors(r_mod), &CompileOptions::new())
                    .expect_err("linear Buf fanout must fail");
            assert!(diags
                .iter()
                .any(|d| d.code == reactor_codes::LINEAR_FANOUT));

            let txt = render_diagnostics(&diags, DiagnosticFormat::Text);
            let jsl = render_diagnostics(&diags, DiagnosticFormat::JsonLines);
            assert!(txt.contains("FAIL [E-REACTOR-LINEAR-FANOUT]"));
            assert!(jsl.contains("\"code\":\"E-REACTOR-LINEAR-FANOUT\""));
        }

        // 3. `E-REACTOR-CAUSALITY-CYCLE`: instantaneous feedback loop without logical action
        {
            let f = "neg_cycle.lam";
            let make_node = |name: &str, line: u32| {
                let mut r = ReactorDecl::new(name, pt(f, line, 1));
                r.inputs
                    .push(PortDecl::new("inp", PlainType::int(), pt(f, line + 1, 3)));
                r.outputs
                    .push(PortDecl::new("out", PlainType::int(), pt(f, line + 2, 3)));
                r.reactions.push(ReactionDecl {
                    name: "step".into(),
                    priority: Priority::Stateless,
                    state_flow: None,
                    triggers: vec![TriggerBinding::port(
                        "x_0",
                        PortRef::local("inp"),
                        pt(f, line + 3, 10),
                    )],
                    sources: vec![],
                    effects: vec![EffectBinding::new(
                        PortRef::local("out"),
                        pt(f, line + 3, 20),
                    )],
                    actions: vec![],
                    body: ReactionBody::new(ReactionBlock::done(vec![
                        ReactionOp::SetSharedPort {
                            port: PortRef::local("out"),
                            val: Some(LpvmVal::reg("x_0")),
                            span: pt(f, line + 4, 5),
                        },
                    ])),
                    span: pt(f, line + 3, 3),
                });
                r
            };

            let mut cyc = ReactorDecl::new("CycleRoot", pt(f, 20, 1));
            cyc.children.push(ChildDecl::new("a", "NodeA", pt(f, 21, 3)));
            cyc.children.push(ChildDecl::new("b", "NodeB", pt(f, 22, 3)));
            cyc.connections.push(Connection::new(
                PortRef::child("a", "out"),
                PortRef::child("b", "inp"),
                pt(f, 23, 3),
            ));
            cyc.connections.push(Connection::new(
                PortRef::child("b", "out"),
                PortRef::child("a", "inp"),
                pt(f, 24, 3),
            ));

            let r_mod =
                ReactorModule::new(vec![make_node("NodeA", 1), make_node("NodeB", 10), cyc], "CycleRoot");
            let diags =
                compile_and_verify(&ProgramUnit::from_reactors(r_mod), &CompileOptions::new())
                    .expect_err("instantaneous causality cycle must fail");
            assert!(diags.iter().any(|d| d.code == CAUSALITY_CYCLE_CODE));

            let txt = render_diagnostics(&diags, DiagnosticFormat::Text);
            let jsl = render_diagnostics(&diags, DiagnosticFormat::JsonLines);
            assert!(txt.contains("FAIL [E-REACTOR-CAUSALITY-CYCLE]"));
            assert!(jsl.contains("\"code\":\"E-REACTOR-CAUSALITY-CYCLE\""));
        }

        // 4. `E-VERIFY-DIV-BY-ZERO`: unguarded `div_int(x, d)` surfaced from `laminar-verify`
        {
            let f = "neg_div.lam";
            let flow = FlowModule::new(
                vec![ExternProcDecl::plain(
                    "div_int",
                    vec![
                        ProcParam::value("x", PlainType::int(), pt(f, 1, 20)),
                        ProcParam::value("d", PlainType::int(), pt(f, 1, 29)),
                    ],
                    PlainType::int(),
                    pt(f, 1, 1),
                )],
                vec![FlowProcDecl::plain(
                    "unchecked_div",
                    vec![
                        ProcParam::value("x", PlainType::int(), pt(f, 2, 20)),
                        ProcParam::value("d", PlainType::int(), pt(f, 2, 28)),
                    ],
                    PlainType::int(),
                    Expr::call(
                        "div_int",
                        vec![
                            CallArg::Val(Expr::var("x", pt(f, 3, 11))),
                            CallArg::Val(Expr::var("d", pt(f, 3, 14))),
                        ],
                        pt(f, 3, 3),
                    ),
                    pt(f, 2, 1),
                )],
            );

            let diags = compile_and_verify(&ProgramUnit::from_flow(flow), &CompileOptions::new())
                .expect_err("unguarded div_int must fail with E-VERIFY-DIV-BY-ZERO");
            assert_eq!(diags[0].code, ERR_DIV_BY_ZERO);

            let txt = render_diagnostics(&diags, DiagnosticFormat::Text);
            let jsl = render_diagnostics(&diags, DiagnosticFormat::JsonLines);
            assert!(txt.starts_with("FAIL [E-VERIFY-DIV-BY-ZERO] neg_div.lam:2:1"));
            assert!(txt.contains("d_0 = 0"));
            assert!(jsl.starts_with("{\"code\":\"E-VERIFY-DIV-BY-ZERO\""));
            assert!(jsl.contains("\"blind_spot\":"));
        }
    }

    // =========================================================================
    // Test 7 — Logical-Action Microsteps (`POS-03`), Monotonicity & Duplicate Procs
    // =========================================================================

    #[test]
    fn test_07_logical_action_microstep_deferral_monotonicity_and_proc_collision() {
        let buf = PlainType::resource("Buf");
        let f = "retry_sim.lam";

        // `RetryOnce`: receives `job : Buf` at `(t, 0)`, schedules logical `retry` (`delay = 0`),
        // and at `(t, 1)` consumes `b_ret` via `checksum_and_free`, adding to `acc`!
        let mut worker = ReactorDecl::new("RetryOnce", pt(f, 1, 1));
        worker.state = Some(StateDecl::with_init("acc", PlainType::int(), pt(f, 2, 3)));
        worker
            .inputs
            .push(PortDecl::new("job", buf.clone(), pt(f, 3, 3)));
        worker.actions.push(
            ActionDecl::logical("retry", buf, pt(f, 4, 3))
                .with_min_delay(0)
                .with_policy(SpacingPolicy::Defer),
        );
        worker.reactions.push(ReactionDecl {
            name: "enqueue".into(),
            priority: Priority::Ordered(1),
            state_flow: None,
            triggers: vec![TriggerBinding::port(
                "b_job",
                PortRef::local("job"),
                pt(f, 6, 17),
            )],
            sources: vec![],
            effects: vec![],
            actions: vec![ActionCapBinding::new("retry", pt(f, 7, 17))],
            body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::ScheduleAction {
                action: "retry".into(),
                delay: LpvmVal::IntLit(0),
                payload: Some(LpvmVal::reg("b_job")),
                span: pt(f, 8, 5),
            }])),
            span: pt(f, 5, 3),
        });
        worker.reactions.push(ReactionDecl {
            name: "drain".into(),
            priority: Priority::Ordered(2),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::action("b_ret", "retry", pt(f, 11, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "acc_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "checksum_and_free".into(),
                        inputs: vec![LpvmVal::reg("b_ret")],
                        outputs: vec![TypedReg::new("c_0", PlainType::int())],
                        span: pt(f, 13, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("c_0")],
                        outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                        span: pt(f, 14, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("acc_1"),
                        span: pt(f, 14, 5),
                    },
                ]),
            ),
            span: pt(f, 10, 3),
        });

        let unit = ProgramUnit::from_reactors(ReactorModule::new(vec![worker.clone()], "RetryOnce"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("RetryOnce logical action reactor must compile and validate");

        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("default acc = 0");
        let trace = sim
            .run_timed(vec![
                (Tag::new(0, 0), vec![port_present(RtVal::buf(90, vec![12, 8]))]),
                (Tag::new(5, 0), vec![port_present(RtVal::buf(91, vec![30]))]),
            ])
            .expect("microstep action schedule must execute monotonically");

        // `(0, 0)` enqueues -> `(0, 1)` drains (+20) -> `(5, 0)` enqueues -> `(5, 1)` drains (+30)!
        assert_eq!(
            trace.state_history(),
            vec![
                (Tag::new(0, 0), vec![RtVal::Int(0)]),
                (Tag::new(0, 1), vec![RtVal::Int(20)]),
                (Tag::new(5, 0), vec![RtVal::Int(20)]),
                (Tag::new(5, 1), vec![RtVal::Int(50)]),
            ]
        );

        // Non-monotonic tag `(5, 1)` or `(4, 0)` after `(5, 1)` must be rejected!
        let err = sim
            .run_timed(vec![(Tag::new(5, 1), vec![port_absent()])])
            .expect_err("duplicate tag must fail monotonicity");
        assert_eq!(
            err,
            ReactorSimError::NonMonotonicTag {
                previous: Tag::new(5, 1),
                attempted: Tag::new(5, 1),
            }
        );

        // Duplicate procedure name collision (`step_tag_RetryOnce` defined in Flow too):
        let colliding_flow = FlowModule::new(
            vec![],
            vec![FlowProcDecl::plain(
                "step_tag_RetryOnce",
                vec![],
                PlainType::unit(),
                Expr::unit(pt(f, 30, 3)),
                pt(f, 30, 1),
            )],
        );
        let dup_diags = compile_and_verify(
            &ProgramUnit::from_flow(colliding_flow)
                .with_reactors(ReactorModule::new(vec![worker], "RetryOnce")),
            &CompileOptions::new(),
        )
        .expect_err("Flow/Reactor procedure collision must fail with E-LPVM-REDEF");
        assert_eq!(dup_diags[0].code, E_LPVM_REDEF);
    }

    #[test]
    fn bug_002_carrier_preserving_startup_reaction_executes_at_origin() {
        let buf = PlainType::resource("Buf");
        let f = "retry_worker.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "alloc_buf",
                vec![ProcParam::value("seed", PlainType::int(), pt(f, 1, 23))],
                buf.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 2, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 2, 36)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "checksum_and_free",
                vec![ProcParam::value("b", buf.clone(), pt(f, 3, 31))],
                PlainType::int(),
                pt(f, 3, 1),
            ),
        ];

        let mut worker = ReactorDecl::new("RetryWorker", pt(f, 5, 1));
        worker.state = Some(StateDecl::with_init("attempts", PlainType::int(), pt(f, 6, 3)));
        worker
            .outputs
            .push(PortDecl::new("done", PlainType::int(), pt(f, 7, 3)));
        worker.actions.push(
            ActionDecl::logical("retry", buf.clone(), pt(f, 8, 3))
                .with_min_delay(0)
                .with_min_spacing(0)
                .with_policy(SpacingPolicy::Defer),
        );

        worker.reactions.push(ReactionDecl {
            name: "boot".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::startup(pt(f, 12, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![ActionCapBinding::new("retry", pt(f, 13, 17))],
            body: ReactionBody::with_state_in(
                "att_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![LpvmVal::IntLit(10)],
                        outputs: vec![TypedReg::new("b_0", buf.clone())],
                        span: pt(f, 15, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::IntLit(1),
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::ScheduleAction {
                        action: "retry".into(),
                        delay: LpvmVal::IntLit(0),
                        payload: Some(LpvmVal::reg("b_0")),
                        span: pt(f, 17, 5),
                    },
                ]),
            ),
            span: pt(f, 10, 3),
        });

        worker.reactions.push(ReactionDecl {
            name: "step".into(),
            priority: Priority::Ordered(2),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::action("b_in", "retry", pt(f, 22, 17))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("done"), pt(f, 23, 17))],
            actions: vec![ActionCapBinding::new("retry", pt(f, 24, 17))],
            body: ReactionBody::with_state_in(
                "att_0",
                ReactionBlock::switch_cmp(
                    vec![ReactionOp::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_in"), LpvmVal::reg("att_0")],
                        outputs: vec![TypedReg::new("b_1", buf)],
                        span: pt(f, 26, 5),
                    }],
                    CmpOp::Ge,
                    LpvmVal::reg("att_0"),
                    LpvmVal::IntLit(3),
                    ReactionBlock::done(vec![
                        ReactionOp::PrimOp {
                            op: "checksum_and_free".into(),
                            inputs: vec![LpvmVal::reg("b_1")],
                            outputs: vec![TypedReg::new("tot_0", PlainType::int())],
                            span: pt(f, 28, 7),
                        },
                        ReactionOp::SetSharedPort {
                            port: PortRef::local("done"),
                            val: Some(LpvmVal::reg("tot_0")),
                            span: pt(f, 29, 7),
                        },
                    ]),
                    ReactionBlock::done(vec![
                        ReactionOp::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("att_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("att_1", PlainType::int())],
                            span: pt(f, 31, 7),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("att_1"),
                            span: pt(f, 31, 7),
                        },
                        ReactionOp::ScheduleAction {
                            action: "retry".into(),
                            delay: LpvmVal::IntLit(0),
                            payload: Some(LpvmVal::reg("b_1")),
                            span: pt(f, 32, 7),
                        },
                    ]),
                    pt(f, 27, 5),
                ),
            ),
            span: pt(f, 20, 3),
        });

        let unannotated_unit = ProgramUnit::from_flow(FlowModule::new(externs.clone(), vec![]))
            .with_reactors(ReactorModule::new(vec![worker.clone()], "RetryWorker"));
        let zeno_diags = compile_and_verify(&unannotated_unit, &CompileOptions::new())
            .expect_err("unannotated RetryWorker must be rejected by Stage 4 Zeno verification");
        assert_eq!(zeno_diags[0].code, ERR_ZENO_MICROSTEP);
        compile_and_verify(&unannotated_unit, &CompileOptions::without_horn_verify())
            .expect("without_horn_verify skips Stage 4 Zeno check (`laminar check` boundary)");

        let worker = worker.with_decreases(
            VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts".into())),
            pt(f, 9, 3),
        );
        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
            .with_reactors(ReactorModule::new(vec![worker], "RetryWorker"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("RetryWorker with decreases 3 - attempts must compile and validate");

        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("default attempts = 0")
            .with_max_tag_steps(5);
        let trace = sim
            .run_timed(vec![(Tag::ORIGIN, vec![])])
            .expect("RetryWorker must step (0, 0)..(0, 3)");

        assert_eq!(trace.steps.len(), 4);
        assert_eq!(trace.steps.last().unwrap().tag, Tag::new(0, 3));
        assert_eq!(trace.final_state, vec![RtVal::Int(3)]);
        assert_eq!(
            trace.steps.last().unwrap().root_outputs,
            vec![port_present(RtVal::Int(16))]
        );
        assert!(trace.steps.last().unwrap().exec_trace.live_bufs.is_empty());
    }

    #[test]
    fn bug_003_extern_proc_contracts_resolve_onto_prim_registry() {
        let f = "extern_contract.lam";
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");

        // 1. Custom `extern proc clamp_pos(x: Int) -> Int requires 0 <= x ensures 1 <= result;`
        let externs = vec![
            ExternProcDecl::plain(
                "clamp_pos",
                vec![ProcParam::value("x", PlainType::int(), pt(f, 1, 23))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "uncons_buf",
                vec![ProcParam::value("xs", list_buf.clone(), pt(f, 2, 24))],
                PlainType::tensor(buf, list_buf),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "div_int",
                vec![
                    ProcParam::value("a", PlainType::int(), pt(f, 3, 21)),
                    ProcParam::value("b", PlainType::int(), pt(f, 3, 29)),
                ],
                PlainType::int(),
                pt(f, 3, 1),
            ),
        ];

        // `safe_scale(n: Int)` requires `0 <= n`, calls `d = clamp_pos(n)` (`1 <= d`), then `div_int(100, d)`!
        let safe_scale = FlowProcDecl::plain(
            "safe_scale",
            vec![ProcParam::value("n", PlainType::int(), pt(f, 5, 17))],
            PlainType::int(),
            Expr::let_in(
                "d",
                Expr::call(
                    "clamp_pos",
                    vec![CallArg::Val(Expr::var("n", pt(f, 6, 21)))],
                    pt(f, 6, 11),
                ),
                Expr::call(
                    "div_int",
                    vec![
                        CallArg::Val(Expr::int(100, pt(f, 7, 11))),
                        CallArg::Val(Expr::var("d", pt(f, 7, 16))),
                    ],
                    pt(f, 7, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(externs.clone(), vec![safe_scale.clone()]))
            .with_contract(
                "clamp_pos",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(0), var("x"))],
                    ensures: vec![atom(CmpOp::Le, cst(1), var("result"))],
                    decreases: None,
                },
            )
            .with_contract(
                "uncons_buf",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(1), meas("len", "xs"))],
                    ensures: vec![atom(CmpOp::Ge, meas("len", "xs"), cst(1))],
                    decreases: None,
                },
            )
            .with_contract(
                "safe_scale",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(0), var("n"))],
                    ensures: vec![],
                    decreases: None,
                },
            );

        compile_and_verify(&unit, &CompileOptions::new())
            .expect("custom and intrinsic extern proc contracts must verify cleanly");

        // Non-vacuity: omitting `requires 0 <= n` on `safe_scale` must fail `clamp_pos` precondition!
        let bad_unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![safe_scale]))
            .with_contract(
                "clamp_pos",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(0), var("x"))],
                    ensures: vec![atom(CmpOp::Le, cst(1), var("result"))],
                    decreases: None,
                },
            );
        let errs = compile_and_verify(&bad_unit, &CompileOptions::new())
            .expect_err("unmet custom extern proc precondition must fail");
        assert!(errs.iter().any(|d| d.code == "E-VERIFY-PRECOND-UNMET"));
    }

    #[test]
    fn bug_004_closures_and_promote_shared_defunctionalize_and_execute() {
        let f = "closures.lam";
        let int_ty = PlainType::int();
        let fn_ty = PlainType::func(
            vec![laminar_core::ParamType::value(int_ty.clone())],
            laminar_core::RetType::Plain(int_ty.clone()),
        );

        // Two distinct closure sites sharing `Fn(Int, Int)` + `!fn(...)` shared closure invoked twice!
        let run_clos = FlowProcDecl::plain(
            "run_clos",
            vec![
                ProcParam::value("x", int_ty.clone(), pt(f, 1, 15)),
                ProcParam::value("flag", PlainType::bool_ty(), pt(f, 1, 23)),
            ],
            int_ty.clone(),
            Expr::let_in(
                "inc",
                Expr::promote_shared(
                    Expr::closure(
                        "v",
                        laminar_core::ParamType::value(int_ty.clone()),
                        int_ty.clone(),
                        Expr::bin_op(
                            BinOp::Add,
                            Expr::var("v", pt(f, 2, 29)),
                            Expr::int(1, pt(f, 2, 33)),
                            pt(f, 2, 29),
                        ),
                        pt(f, 2, 13),
                    ),
                    pt(f, 2, 12),
                ),
                Expr::let_in(
                    "dyn_fn",
                    Expr::if_expr(
                        Expr::var("flag", pt(f, 3, 19)),
                        Expr::closure(
                            "y",
                            laminar_core::ParamType::value(int_ty.clone()),
                            int_ty.clone(),
                            Expr::bin_op(
                                BinOp::Add,
                                Expr::var("y", pt(f, 4, 24)),
                                Expr::var("x", pt(f, 4, 28)),
                                pt(f, 4, 24),
                            ),
                            pt(f, 4, 5),
                        ),
                        Expr::closure(
                            "z",
                            laminar_core::ParamType::value(int_ty.clone()),
                            int_ty,
                            Expr::bin_op(
                                BinOp::Mul,
                                Expr::var("z", pt(f, 5, 24)),
                                Expr::int(2, pt(f, 5, 28)),
                                pt(f, 5, 24),
                            ),
                            pt(f, 5, 5),
                        ),
                        pt(f, 3, 16),
                    ),
                    Expr::apply_closure(
                        Expr::var("inc", pt(f, 7, 3)),
                        CallArg::Val(Expr::apply_closure(
                            Expr::var("inc", pt(f, 7, 7)),
                            CallArg::Val(Expr::apply_closure(
                                Expr::var("dyn_fn", pt(f, 7, 11)),
                                CallArg::Val(Expr::int(5, pt(f, 7, 18))),
                                pt(f, 7, 11),
                            )),
                            pt(f, 7, 7),
                        )),
                        pt(f, 7, 3),
                    ),
                    pt(f, 3, 3),
                ),
                pt(f, 2, 3),
            ),
            pt(f, 1, 1),
        );
        let _ = fn_ty;

        let unit = ProgramUnit::from_flow(FlowModule::new(vec![], vec![run_clos]));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("multi-site closures and !fn(...) must defunctionalize, verify, and validate");

        // `flag == true`: `dyn_fn(5) = 5 + 10 = 15`, `inc(inc(15)) = 17`.
        let (out_t, _) = run_proc(
            &artifact,
            "run_clos",
            vec![RtVal::Int(10), RtVal::Bool(true)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("run_clos true");
        assert_eq!(out_t, vec![RtVal::Int(17)]);

        // `flag == false`: `dyn_fn(5) = 5 * 2 = 10`, `inc(inc(10)) = 12`.
        let (out_f, _) = run_proc(
            &artifact,
            "run_clos",
            vec![RtVal::Int(10), RtVal::Bool(false)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("run_clos false");
        assert_eq!(out_f, vec![RtVal::Int(12)]);
    }

    // =========================================================================
    // BUG-005 Regression — Scalar-Returning Custom `extern proc` Retained as
    // `EffectRoot` Across Stage-4/5 Neededness DCE (`Extern-Effect-Default`)
    // =========================================================================

    #[test]
    fn bug_005_scalar_returning_custom_extern_retained_as_effect_root() {
        use std::cell::RefCell;
        use std::rc::Rc;

        use laminar_lpvm::{ExternSig, HostPurity, HostRegistry};

        use crate::{run_proc_with_host, validate_host_bindings};

        let f = "bug_005.lam";
        let externs = vec![
            ExternProcDecl::plain(
                "record_audit_seq",
                vec![ProcParam::value("seq", PlainType::int(), pt(f, 1, 30))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "pure_hash",
                vec![ProcParam::value("seq", PlainType::int(), pt(f, 2, 23))],
                PlainType::int(),
                pt(f, 2, 1),
            ),
        ];

        // `audit_and_inc(seq: Int) -> Int`:
        //   let _ = record_audit_seq(seq);
        //   let _ = pure_hash(seq);
        //   seq + 1
        let audit_and_inc = FlowProcDecl::plain(
            "audit_and_inc",
            vec![ProcParam::value("seq", PlainType::int(), pt(f, 4, 20))],
            PlainType::int(),
            Expr::let_in(
                "_",
                Expr::call(
                    "record_audit_seq",
                    vec![CallArg::Val(Expr::var("seq", pt(f, 5, 28)))],
                    pt(f, 5, 11),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "pure_hash",
                        vec![CallArg::Val(Expr::var("seq", pt(f, 6, 21)))],
                        pt(f, 6, 11),
                    ),
                    Expr::bin_op(
                        BinOp::Add,
                        Expr::var("seq", pt(f, 7, 3)),
                        Expr::int(1, pt(f, 7, 9)),
                        pt(f, 7, 3),
                    ),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 3),
            ),
            pt(f, 4, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![audit_and_inc]));

        // 1. Under default `CompileOptions::new()`, BOTH custom externs default to `EffectRoot`
        //    even though their `Int` outputs are discarded via `let _ = ...` (`BUG-005` fix).
        let default_art = compile_and_verify(&unit, &CompileOptions::new())
            .expect("custom scalar externs must compile and verify");
        let default_proc = default_art
            .lpvm
            .procs
            .iter()
            .find(|p| p.name == "audit_and_inc")
            .expect("audit_and_inc");
        assert!(
            body_contains_op(&default_proc.body, "record_audit_seq"),
            "Stage-5 DCE must retain ignored scalar-returning custom extern `record_audit_seq` by default"
        );
        assert!(
            body_contains_op(&default_proc.body, "pure_hash"),
            "Stage-5 DCE must retain `pure_hash` unless explicitly opted into `HostPurity::Pure`"
        );

        // 2. With opt-in `CompileOptions::new().with_host_purity("pure_hash", HostPurity::Pure)`,
        //    `pure_hash` is erased while `record_audit_seq` remains intact and executes!
        let opt_in_art = compile_and_verify(
            &unit,
            &CompileOptions::new().with_host_purity("pure_hash", HostPurity::Pure),
        )
        .expect("opt-in HostPurity::Pure must compile and validate");
        let opt_proc = opt_in_art
            .lpvm
            .procs
            .iter()
            .find(|p| p.name == "audit_and_inc")
            .expect("audit_and_inc");
        assert!(body_contains_op(&opt_proc.body, "record_audit_seq"));
        assert!(
            !body_contains_op(&opt_proc.body, "pure_hash"),
            "opt-in `HostPurity::Pure` must permit Stage-5 DCE erasure of dead `pure_hash`"
        );

        let audit_log = Rc::new(RefCell::new(Vec::new()));
        let log_clone = Rc::clone(&audit_log);
        let mut host = HostRegistry::new();
        host.register_int_to_int("record_audit_seq", move |_ctx, seq| {
            let mut log = log_clone.borrow_mut();
            log.push(seq);
            Ok(log.len() as i64)
        })
        .expect("register record_audit_seq");
        host.register_raw(
            ExternSig::new("pure_hash", vec![PlainType::int()], vec![PlainType::int()]),
            HostPurity::Pure,
            |_ctx, args| Ok(args),
        )
        .expect("register pure_hash");

        validate_host_bindings(&opt_in_art, &host).expect("host bindings must validate");
        let (outs, _) = run_proc_with_host(
            &opt_in_art,
            "audit_and_inc",
            vec![RtVal::Int(41)],
            DEFAULT_STEP_BUDGET,
            &mut host,
        )
        .expect("run_proc_with_host");
        assert_eq!(outs, vec![RtVal::Int(42)]);
        assert_eq!(*audit_log.borrow(), vec![41]);
    }

    // =========================================================================
    // Spec 007 POS-01 — Safe-Rust `extern proc` (`Buf / Buf` Lens + `EffectRoot`
    // Telemetry) Retained Across Stage-4 DCE & Executed (`telemetry_host.lam`)
    // =========================================================================

    #[test]
    fn spec_007_pos_01_seal_and_transmit_host_lens_and_telemetry() {
        use std::cell::RefCell;
        use std::rc::Rc;

        use laminar_lpvm::{frozen_bytes_type, HostBuf, HostRegistry, SharedBytes};

        use crate::{run_proc_with_host, validate_host_bindings};

        let f = "telemetry_host.lam";
        let buf = PlainType::resource("Buf");
        let shared_bytes = frozen_bytes_type();

        let externs = vec![
            ExternProcDecl::plain(
                "crc32_buf",
                vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 23))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 2, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 2, 36)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "freeze_buf",
                vec![ProcParam::value("b", buf.clone(), pt(f, 3, 24))],
                shared_bytes.clone(),
                pt(f, 3, 1),
            ),
            ExternProcDecl::plain(
                "emit_frame",
                vec![ProcParam::value("pkt", shared_bytes, pt(f, 4, 24))],
                PlainType::unit(),
                pt(f, 4, 1),
            ),
            ExternProcDecl::plain(
                "record_audit_seq",
                vec![ProcParam::value("seq", PlainType::int(), pt(f, 5, 30))],
                PlainType::int(),
                pt(f, 5, 1),
            ),
        ];

        let seal_and_transmit = FlowProcDecl::plain(
            "seal_and_transmit",
            vec![
                ProcParam::value("b", buf, pt(f, 7, 24)),
                ProcParam::value("seq", PlainType::int(), pt(f, 7, 32)),
            ],
            PlainType::int(),
            Expr::let_in(
                "crc",
                Expr::call(
                    "crc32_buf",
                    vec![CallArg::Lens(LensExpr::var("b", pt(f, 8, 23)))],
                    pt(f, 8, 13),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 9, 14))),
                            CallArg::Val(Expr::var("seq", pt(f, 9, 18))),
                        ],
                        pt(f, 9, 3),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "append_int",
                            vec![
                                CallArg::Lens(LensExpr::var("b", pt(f, 10, 14))),
                                CallArg::Val(Expr::var("crc", pt(f, 10, 18))),
                            ],
                            pt(f, 10, 3),
                        ),
                        Expr::let_in(
                            "pkt",
                            Expr::call(
                                "freeze_buf",
                                vec![CallArg::Val(Expr::var("b", pt(f, 11, 24)))],
                                pt(f, 11, 13),
                            ),
                            Expr::let_in(
                                "_",
                                Expr::call(
                                    "emit_frame",
                                    vec![CallArg::Val(Expr::var("pkt", pt(f, 12, 14)))],
                                    pt(f, 12, 3),
                                ),
                                Expr::let_in(
                                    "_",
                                    Expr::call(
                                        "record_audit_seq",
                                        vec![CallArg::Val(Expr::var("seq", pt(f, 13, 28)))],
                                        pt(f, 13, 11),
                                    ),
                                    Expr::var("crc", pt(f, 14, 3)),
                                    pt(f, 13, 3),
                                ),
                                pt(f, 12, 3),
                            ),
                            pt(f, 11, 3),
                        ),
                        pt(f, 10, 3),
                    ),
                    pt(f, 9, 3),
                ),
                pt(f, 8, 3),
            ),
            pt(f, 7, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![seal_and_transmit]));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-01 seal_and_transmit must compile, verify, and translation-validate");

        let proc_ir = artifact
            .lpvm
            .procs
            .iter()
            .find(|p| p.name == "seal_and_transmit")
            .expect("seal_and_transmit");
        assert!(body_contains_op(&proc_ir.body, "crc32_buf"));
        assert!(body_contains_op(&proc_ir.body, "emit_frame"));
        assert!(body_contains_op(&proc_ir.body, "record_audit_seq"));

        let wire_tx: Rc<RefCell<Vec<Vec<i64>>>> = Rc::new(RefCell::new(Vec::new()));
        let audit_log: Rc<RefCell<Vec<i64>>> = Rc::new(RefCell::new(Vec::new()));
        let mut host = HostRegistry::new();

        host.register_buf_lens_to_int("crc32_buf", |_ctx, buf: &mut HostBuf<'_>| {
            let crc = buf
                .as_slice()
                .iter()
                .fold(0i64, |acc, &w| acc.wrapping_mul(31).wrapping_add(w));
            Ok(crc)
        })
        .expect("register crc32_buf");

        let wire_clone = Rc::clone(&wire_tx);
        host.register_shared_bytes_to_unit("emit_frame", move |_ctx, pkt: SharedBytes| {
            wire_clone.borrow_mut().push(pkt.to_vec());
            Ok(())
        })
        .expect("register emit_frame");

        let audit_clone = Rc::clone(&audit_log);
        host.register_int_to_int("record_audit_seq", move |_ctx, seq: i64| {
            let mut log = audit_clone.borrow_mut();
            log.push(seq);
            Ok(log.len() as i64)
        })
        .expect("register record_audit_seq");

        validate_host_bindings(&artifact, &host)
            .expect("POS-01 validate_host_bindings must accept matching signatures");

        let (outs, trace) = run_proc_with_host(
            &artifact,
            "seal_and_transmit",
            vec![RtVal::buf(1, vec![10, 20]), RtVal::Int(7)],
            DEFAULT_STEP_BUDGET,
            &mut host,
        )
        .expect("POS-01 seal_and_transmit execution");

        assert_eq!(outs, vec![RtVal::Int(330)]);
        assert_eq!(*wire_tx.borrow(), vec![vec![10, 20, 7, 330]]);
        assert_eq!(*audit_log.borrow(), vec![7]);
        assert_eq!(trace.frozen_bufs, vec![1]);
        assert!(trace.live_bufs.is_empty());
    }

    // =========================================================================
    // Spec 007 POS-02 — Bounded `physical action` NIC Ingress (`capacity: 2`,
    // Lossless `PushOutcome::Full`, and Skewed-Clock Clamping)
    // =========================================================================

    #[test]
    fn spec_007_pos_02_nic_ingress_bounded_backpressure_and_clock_skew_clamping() {
        use laminar_lpvm::HostRegistry;

        use crate::PushOutcome;

        let f = "nic_driver.lam";
        let buf = PlainType::resource("Buf");

        let externs = vec![
            ExternProcDecl::plain(
                "len_buf",
                vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 21))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "checksum_and_free",
                vec![ProcParam::value("b", buf.clone(), pt(f, 2, 31))],
                PlainType::int(),
                pt(f, 2, 1),
            ),
        ];

        let mut nic = ReactorDecl::new("NicIngress", pt(f, 4, 1));
        nic.state = Some(StateDecl::with_init("total_sum", PlainType::int(), pt(f, 5, 3)));
        nic.outputs
            .push(PortDecl::new("last_mtu_ok", PlainType::bool_ty(), pt(f, 6, 3)));
        nic.actions.push(
            ActionDecl::physical("rx_pkt", buf.clone(), pt(f, 7, 3))
                .with_min_delay(1)
                .with_min_spacing(5)
                .with_policy(SpacingPolicy::Defer)
                .with_capacity(2),
        );
        nic.reactions.push(ReactionDecl {
            name: "on_packet".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(PlainType::int())),
            triggers: vec![TriggerBinding::action("pkt", "rx_pkt", pt(f, 11, 17))],
            sources: vec![],
            effects: vec![EffectBinding::new(
                PortRef::local("last_mtu_ok"),
                pt(f, 12, 17),
            )],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "tot_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "len_buf".into(),
                        inputs: vec![LpvmVal::reg("pkt")],
                        outputs: vec![
                            TypedReg::new("n_0", PlainType::int()),
                            TypedReg::new("pkt_1", buf),
                        ],
                        span: pt(f, 15, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "checksum_and_free".into(),
                        inputs: vec![LpvmVal::reg("pkt_1")],
                        outputs: vec![TypedReg::new("c_0", PlainType::int())],
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("c_0")],
                        outputs: vec![TypedReg::new("tot_1", PlainType::int())],
                        span: pt(f, 17, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("tot_1"),
                        span: pt(f, 17, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "le_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1500)],
                        outputs: vec![TypedReg::new("mtu_ok_0", PlainType::bool_ty())],
                        span: pt(f, 18, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("last_mtu_ok"),
                        val: Some(LpvmVal::reg("mtu_ok_0")),
                        span: pt(f, 18, 5),
                    },
                ]),
            ),
            span: pt(f, 9, 3),
        });

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
            .with_reactors(ReactorModule::new(vec![nic], "NicIngress"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-02 NicIngress must compile and validate");

        let mut host = HostRegistry::empty();
        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("default total_sum = 0");
        sim.validate_host(&host).expect("only built-in externs");

        // 1. Push 1 (`t_phys = 10`, `Buf#1([100, 20])`) -> `(11, 0)` (`pending = 1/2`).
        let b1 = sim.alloc_host_buf(vec![100, 20]);
        assert_eq!(
            sim.try_push_physical("rx_pkt", 10, b1).unwrap(),
            PushOutcome::Scheduled(Tag::new(11, 0))
        );

        // 2. Push 2 (`t_phys = 12`, `Buf#2([300])`) -> `min_spacing: 5` defers to `(16, 0)` (`pending = 2/2`).
        let b2 = sim.alloc_host_buf(vec![300]);
        assert_eq!(
            sim.try_push_physical("rx_pkt", 12, b2).unwrap(),
            PushOutcome::Scheduled(Tag::new(16, 0))
        );

        // 3. Push 3 Load Spike (`t_phys = 13`, `Buf#3([400])`) -> `Full { capacity: 2, returned: b3 }`!
        let b3 = sim.alloc_host_buf(vec![400]);
        let b3_expected = b3.clone();
        let full_outcome = sim.try_push_physical("rx_pkt", 13, b3).unwrap();
        let PushOutcome::Full {
            capacity,
            returned: b3_ret,
        } = full_outcome
        else {
            panic!("expected PushOutcome::Full at capacity 2, got {full_outcome:?}");
        };
        assert_eq!(capacity, 2);
        assert_eq!(b3_ret, b3_expected);

        // 4. Step 1 (`sim.step_next(&mut host)`) pops `(11, 0)`: `total_sum = 120`, `pending = 1/2`.
        let step1 = sim
            .step_next(&mut host)
            .expect("step_next ok")
            .expect("has tag (11, 0)");
        assert_eq!(step1.tag, Tag::new(11, 0));
        assert_eq!(step1.state_after, vec![RtVal::Int(120)]);
        assert_eq!(step1.root_outputs, vec![port_present(RtVal::Bool(true))]);
        assert_eq!(sim.last_tag(), Some(Tag::new(11, 0)));

        // 5. Retry Push 3 with skewed clock (`t_phys = 9 <= 11`):
        //    `g_floor = (11, 1)`, `g_base = (12, 0)`, `min_spacing: 5` past `(16, 0)` -> `(21, 0)`!
        assert_eq!(
            sim.try_push_physical("rx_pkt", 9, b3_ret).unwrap(),
            PushOutcome::Scheduled(Tag::new(21, 0))
        );

        // 6. Drain remaining tags `(16, 0)` and `(21, 0)` via `run_until_quiescent`.
        let rest = sim
            .run_until_quiescent(&mut host)
            .expect("run_until_quiescent");
        assert_eq!(rest.steps.len(), 2);
        assert_eq!(rest.steps[0].tag, Tag::new(16, 0));
        assert_eq!(rest.steps[1].tag, Tag::new(21, 0));
        assert_eq!(rest.final_state, vec![RtVal::Int(820)]);

        let snap = sim.trace_snapshot();
        assert_eq!(snap.freed_bufs, vec![1, 2, 3]);
        assert!(snap.live_bufs.is_empty(), "zero leaked buffers");
    }

    // =========================================================================
    // Spec 007 POS-03 — Linear `Handle` Lifecycle Across `startup` at `(0, 0)`
    // and Early `ImmediateDrain` Shutdown (`OQ-002-1`)
    // =========================================================================

    #[test]
    fn spec_007_pos_03_audit_worker_linear_handle_startup_and_immediate_drain_shutdown() {
        use std::cell::RefCell;
        use std::rc::Rc;

        use laminar_lpvm::{HostHandle, HostRegistry, OwnedHandle};

        use crate::{PushOutcome, ShutdownMode, validate_host_bindings};

        let f = "handle_drain.lam";
        let handle_ty = PlainType::resource("Handle");

        let externs = vec![
            ExternProcDecl::plain(
                "open_audit_log",
                vec![ProcParam::value("chan_id", PlainType::int(), pt(f, 1, 28))],
                handle_ty.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "archive_job_handle",
                vec![
                    ProcParam::borrow("log", handle_ty.clone(), pt(f, 2, 32)),
                    ProcParam::value("job", handle_ty.clone(), pt(f, 2, 54)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "close_handle",
                vec![ProcParam::value("h", handle_ty.clone(), pt(f, 3, 26))],
                PlainType::unit(),
                pt(f, 3, 1),
            ),
        ];

        let mut worker = ReactorDecl::new("AuditWorker", pt(f, 5, 1));
        worker.state = Some(StateDecl::uninit("log", handle_ty.clone(), pt(f, 6, 3)));
        worker.actions.push(
            ActionDecl::physical("job_in", handle_ty.clone(), pt(f, 7, 3))
                .with_min_delay(0)
                .with_min_spacing(10)
                .with_policy(SpacingPolicy::Defer)
                .with_capacity(4),
        );

        // `init`: `1 / Handle` on `startup`
        worker.reactions.push(ReactionDecl {
            name: "init".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::new(PlainType::unit(), handle_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 11, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: "open_audit_log".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("h_init", handle_ty.clone())],
                    span: pt(f, 13, 5),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("h_init"),
                    span: pt(f, 13, 5),
                },
            ])),
            span: pt(f, 9, 3),
        });

        // `process`: `Handle / Handle` on `job_in`
        worker.reactions.push(ReactionDecl {
            name: "process".into(),
            priority: Priority::Ordered(2),
            state_flow: Some(FlowType::invariant(handle_ty.clone())),
            triggers: vec![TriggerBinding::action("job", "job_in", pt(f, 18, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "log_0",
                ReactionBlock::done(vec![
                    ReactionOp::CallStepProc {
                        callee: "archive_job_handle".into(),
                        inputs: vec![LpvmVal::reg("log_0"), LpvmVal::reg("job")],
                        outputs: vec![TypedReg::new("log_1", handle_ty.clone())],
                        span: pt(f, 20, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("log_1"),
                        span: pt(f, 20, 5),
                    },
                ]),
            ),
            span: pt(f, 16, 3),
        });

        // `teardown`: `Handle / 1` on `shutdown`
        worker.reactions.push(ReactionDecl {
            name: "teardown".into(),
            priority: Priority::Ordered(3),
            state_flow: Some(FlowType::new(handle_ty, PlainType::unit())),
            triggers: vec![TriggerBinding::shutdown(pt(f, 25, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "log_0",
                ReactionBlock::done(vec![ReactionOp::PrimOp {
                    op: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("log_0")],
                    outputs: vec![],
                    span: pt(f, 27, 5),
                }]),
            ),
            span: pt(f, 23, 3),
        });

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
            .with_reactors(ReactorModule::new(vec![worker], "AuditWorker"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-03 AuditWorker must compile, verify, and translation-validate");

        let archived: Rc<RefCell<Vec<(String, String)>>> = Rc::new(RefCell::new(Vec::new()));
        let mut host = HostRegistry::new();
        host.register_int_to_handle("open_audit_log", |ctx, chan_id| {
            Ok(ctx.alloc_handle(format!("audit:{chan_id}")))
        })
        .expect("register open_audit_log");

        let archived_clone = Rc::clone(&archived);
        host.register_handle_lens_and_handle_to_unit(
            "archive_job_handle",
            move |ctx, log: &mut HostHandle<'_>, job: OwnedHandle| {
                archived_clone
                    .borrow_mut()
                    .push((log.label().to_string(), job.label().to_string()));
                ctx.close_handle_unit(job);
                Ok(())
            },
        )
        .expect("register archive_job_handle");

        validate_host_bindings(&artifact, &host)
            .expect("POS-03 host bindings must validate cleanly");

        let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("AuditWorker starts with uninitialized 1 / Handle state");

        // 2. Push `Handle#1` ("job:A") and `Handle#2` ("job:B") at `t_phys = 0` before stepping:
        //    `has_startup && last_tag.is_none() && t_phys == 0` clamps `g_floor = (0, 1)`,
        //    reserving `Tag::ORIGIN = (0, 0)` for `startup`!
        let h1 = sim.alloc_host_handle("job:A");
        let h2 = sim.alloc_host_handle("job:B");
        assert_eq!(
            sim.try_push_physical("job_in", 0, h1).unwrap(),
            PushOutcome::Scheduled(Tag::new(0, 1))
        );
        assert_eq!(
            sim.try_push_physical("job_in", 0, h2).unwrap(),
            PushOutcome::Scheduled(Tag::new(10, 0))
        );

        // 3. Step tags `<= (5, 0)`:
        //    - `(0, 0)` runs `init` (`1 / Handle`), minting `Handle#3` ("audit:1") into `log`.
        let step_origin = sim
            .step_next(&mut host)
            .expect("origin step ok")
            .expect("origin executes startup");
        assert_eq!(step_origin.tag, Tag::ORIGIN);
        assert_eq!(step_origin.state_after, vec![RtVal::handle(3, "audit:1")]);

        //    - `(0, 1)` runs `process`, archiving & closing `Handle#1` while keeping `Handle#3` live.
        let step_job_a = sim
            .step_next(&mut host)
            .expect("job_a step ok")
            .expect("(0, 1) executes process");
        assert_eq!(step_job_a.tag, Tag::new(0, 1));
        assert_eq!(step_job_a.state_after, vec![RtVal::handle(3, "audit:1")]);
        assert_eq!(
            *archived.borrow(),
            vec![("audit:1".to_string(), "job:A".to_string())]
        );
        assert_eq!(sim.event_queue().peek_next_tag(), Some(Tag::new(10, 0)));

        // 4. Early shutdown via `ShutdownMode::ImmediateDrain`:
        //    - Seals ingress, runs `teardown` at `(0, 2)` closing `Handle#3`,
        //    - Drains `((10, 0), "job_in", Handle#2)` and closes `Handle#2`.
        let report = sim
            .shutdown_and_finalize(ShutdownMode::ImmediateDrain, &mut host)
            .expect("ImmediateDrain shutdown must finalize all handles cleanly");
        assert!(sim.is_closed());
        assert_eq!(report.shutdown_tag, Some(Tag::new(0, 2)));
        assert_eq!(report.drained_events, 1);
        assert_eq!(report.closed_handles, vec![1, 2, 3]);
        assert!(sim.trace_snapshot().live_handles.is_empty());

        // 5. Post-shutdown push of `Handle#4` returns `PushOutcome::Closed { returned: Handle#4 }`.
        let h4 = sim.alloc_host_handle("job:C");
        let h4_expected = h4.clone();
        assert_eq!(
            sim.try_push_physical("job_in", 20, h4).unwrap(),
            PushOutcome::Closed {
                returned: h4_expected.clone()
            }
        );
        sim.finalize_host_value(&h4_expected)
            .expect("reclaim rejected post-shutdown handle");
        assert!(sim.trace_snapshot().live_handles.is_empty());

        // 6. Also verify `ShutdownMode::DrainToQuiescence` steps all pending jobs before `teardown`:
        let mut sim_q = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .expect("fresh AuditWorker");
        let j1 = sim_q.alloc_host_handle("job:Q1");
        let j2 = sim_q.alloc_host_handle("job:Q2");
        assert_eq!(
            sim_q.try_push_physical("job_in", 0, j1).unwrap(),
            PushOutcome::Scheduled(Tag::new(0, 1))
        );
        assert_eq!(
            sim_q.try_push_physical("job_in", 0, j2).unwrap(),
            PushOutcome::Scheduled(Tag::new(10, 0))
        );
        let q_report = sim_q
            .shutdown_and_finalize(ShutdownMode::DrainToQuiescence, &mut host)
            .expect("DrainToQuiescence must run (0,0), (0,1), (10,0), and teardown at (10,1)");
        assert_eq!(q_report.shutdown_tag, Some(Tag::new(10, 1)));
        assert_eq!(q_report.drained_events, 0);
        assert_eq!(q_report.closed_handles, vec![1, 2, 3]);
        assert!(sim_q.trace_snapshot().live_handles.is_empty());
    }

    // =========================================================================
    // Spec 007 NEG-01..NEG-03 — Host Link Validation, Runtime Linear Ledger
    // Violations, and Physical Ingress Target/Type/Aliasing Rejections
    // =========================================================================

    #[test]
    fn spec_007_neg_01_through_03_host_validation_linearity_and_ingress_rejections() {
        use laminar_lpvm::{
            frozen_bytes_type, EvalError, ExternSig, HostLinearityViolation, HostPurity,
            HostRegistry, ResTag, E_FFI_BUILTIN_SHADOW, E_FFI_INVALID_INGRESS,
            E_FFI_LINEAR_VIOLATION, E_FFI_SIG_MISMATCH, E_FFI_UNBOUND_EXTERN,
        };

        use crate::{
            run_proc_with_host, validate_host_bindings, IngressErrorKind, PushOutcome,
        };

        let buf = PlainType::resource("Buf");
        let shared_bytes = frozen_bytes_type();

        // ---------------------------------------------------------------------
        // NEG-01 A: Unbound custom `extern proc` (`E-FFI-UNBOUND-EXTERN`)
        // ---------------------------------------------------------------------
        {
            let f = "missing_host.lam";
            let unit = ProgramUnit::from_flow(FlowModule::new(
                vec![ExternProcDecl::plain(
                    "tx_packet",
                    vec![ProcParam::value("pkt", shared_bytes.clone(), pt(f, 1, 23))],
                    PlainType::unit(),
                    pt(f, 1, 1),
                )],
                vec![FlowProcDecl::plain(
                    "send_empty",
                    vec![ProcParam::value("pkt", shared_bytes, pt(f, 3, 17))],
                    PlainType::unit(),
                    Expr::call(
                        "tx_packet",
                        vec![CallArg::Val(Expr::var("pkt", pt(f, 4, 13)))],
                        pt(f, 4, 3),
                    ),
                    pt(f, 3, 1),
                )],
            ));
            let art = compile_and_verify(&unit, &CompileOptions::new()).expect("compiles");
            let diags = validate_host_bindings(&art, &HostRegistry::empty())
                .expect_err("missing host binding must fail before step 0");
            assert_eq!(diags.len(), 1);
            assert_eq!(diags[0].code, E_FFI_UNBOUND_EXTERN);
            assert_eq!(diags[0].location.file, "missing_host.lam");
            assert_eq!(diags[0].location.start_line, 1);
        }

        // ---------------------------------------------------------------------
        // NEG-01 B & C: Erased signature mismatch (`E-FFI-SIG-MISMATCH`) &
        //               built-in shadowing (`E-FFI-BUILTIN-SHADOW`)
        // ---------------------------------------------------------------------
        {
            let f = "bad_lens_bind.lam";
            let unit = ProgramUnit::from_flow(FlowModule::new(
                vec![ExternProcDecl::plain(
                    "crc32_buf",
                    vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 23))],
                    PlainType::int(),
                    pt(f, 1, 1),
                )],
                vec![],
            ));
            let art = compile_and_verify(&unit, &CompileOptions::new()).expect("compiles");

            let mut bad_host = HostRegistry::new();
            // Register consuming `(Buf ; Int)` instead of lens `(Buf ; Int, Buf)`!
            bad_host
                .register_raw(
                    ExternSig::new("crc32_buf", vec![buf.clone()], vec![PlainType::int()]),
                    HostPurity::EffectRoot,
                    |_ctx, _args| Ok(vec![RtVal::Int(0)]),
                )
                .expect("register wrong sig");
            let diags = validate_host_bindings(&art, &bad_host)
                .expect_err("erased lens residual mismatch must fail");
            assert_eq!(diags[0].code, E_FFI_SIG_MISMATCH);
            assert_eq!(diags[0].location.file, "bad_lens_bind.lam");

            // Attempting to shadow built-in `len_buf` fails at registration time!
            let shadow_diag = bad_host
                .register_raw(
                    ExternSig::new(
                        "len_buf",
                        vec![buf.clone()],
                        vec![PlainType::int(), buf.clone()],
                    ),
                    HostPurity::EffectRoot,
                    |_ctx, args| Ok(args),
                )
                .expect_err("built-in shadowing must fail");
            assert_eq!(shadow_diag.code, E_FFI_BUILTIN_SHADOW);
        }

        // ---------------------------------------------------------------------
        // NEG-02 A & B: Host Call Linear Ledger Equation (`E-FFI-LINEAR-VIOLATION`)
        // ---------------------------------------------------------------------
        {
            let f = "leaky_and_alias.lam";
            let buf_pair = PlainType::tensor(buf.clone(), buf.clone());
            let unit = ProgramUnit::from_flow(FlowModule::new(
                vec![
                    ExternProcDecl::plain(
                        "discard_badly",
                        vec![ProcParam::value("b", buf.clone(), pt(f, 1, 27))],
                        PlainType::unit(),
                        pt(f, 1, 1),
                    ),
                    ExternProcDecl::plain(
                        "dup_badly",
                        vec![ProcParam::value("b", buf.clone(), pt(f, 2, 23))],
                        buf_pair.clone(),
                        pt(f, 2, 1),
                    ),
                ],
                vec![
                    FlowProcDecl::plain(
                        "call_discard",
                        vec![ProcParam::value("b", buf.clone(), pt(f, 4, 19))],
                        PlainType::unit(),
                        Expr::call(
                            "discard_badly",
                            vec![CallArg::Val(Expr::var("b", pt(f, 5, 17)))],
                            pt(f, 5, 3),
                        ),
                        pt(f, 4, 1),
                    ),
                    FlowProcDecl::plain(
                        "call_dup",
                        vec![ProcParam::value("b", buf.clone(), pt(f, 8, 15))],
                        buf_pair.clone(),
                        Expr::call(
                            "dup_badly",
                            vec![CallArg::Val(Expr::var("b", pt(f, 9, 13)))],
                            pt(f, 9, 3),
                        ),
                        pt(f, 8, 1),
                    ),
                ],
            ));
            let art = compile_and_verify(&unit, &CompileOptions::new()).expect("compiles");

            let mut host = HostRegistry::new();
            host.register_raw(
                ExternSig::new("discard_badly", vec![buf.clone()], vec![]),
                HostPurity::EffectRoot,
                |_ctx, _args| Ok(vec![]), // drops `Buf#1` without `ctx.consume_buf`!
            )
            .expect("register discard_badly");
            host.register_raw(
                ExternSig::new("dup_badly", vec![buf.clone()], vec![buf_pair]),
                HostPurity::EffectRoot,
                |_ctx, mut args| {
                    let b = args.pop().unwrap();
                    Ok(vec![RtVal::Pair(Box::new(b.clone()), Box::new(b))])
                },
            )
            .expect("register dup_badly");
            validate_host_bindings(&art, &host).expect("signatures match");

            // NEG-02 A: Leaked linear input
            let leak_err = run_proc_with_host(
                &art,
                "call_discard",
                vec![RtVal::buf(1, vec![99])],
                DEFAULT_STEP_BUDGET,
                &mut host,
            )
            .expect_err("silent linear drop must trap with E-FFI-LINEAR-VIOLATION");
            assert!(matches!(
                leak_err,
                EvalError::HostLinearityViolation {
                    violation: HostLinearityViolation::LeakedInput {
                        res: ResTag::Buf,
                        id: 1
                    },
                    ..
                }
            ));
            let leak_diag = leak_err
                .to_ffi_diagnostic(pt(f, 5, 3))
                .expect("ffi diagnostic");
            assert_eq!(leak_diag.code, E_FFI_LINEAR_VIOLATION);

            // NEG-02 B: Aliased linear return
            let alias_err = run_proc_with_host(
                &art,
                "call_dup",
                vec![RtVal::buf(1, vec![99])],
                DEFAULT_STEP_BUDGET,
                &mut host,
            )
            .expect_err("duplicated Buf ID must trap with E-FFI-LINEAR-VIOLATION");
            assert!(matches!(
                alias_err,
                EvalError::HostLinearityViolation {
                    violation: HostLinearityViolation::AliasedReturn {
                        res: ResTag::Buf,
                        id: 1,
                        count: 2
                    },
                    ..
                }
            ));
        }

        // ---------------------------------------------------------------------
        // NEG-03 B: `try_push_physical` rejections (`E-FFI-INVALID-INGRESS`)
        // ---------------------------------------------------------------------
        {
            let f = "ingress_checks.lam";
            let externs = vec![ExternProcDecl::plain(
                "checksum_and_free",
                vec![ProcParam::value("b", buf.clone(), pt(f, 1, 31))],
                PlainType::int(),
                pt(f, 1, 1),
            )];

            let mut r = ReactorDecl::new("IngressGuard", pt(f, 3, 1));
            r.actions.push(
                ActionDecl::physical("rx_pkt", buf.clone(), pt(f, 4, 3))
                    .with_policy(SpacingPolicy::Defer)
                    .with_capacity(4),
            );
            r.actions.push(
                ActionDecl::logical("retry_pkt", buf.clone(), pt(f, 5, 3))
                    .with_min_delay(1)
                    .with_policy(SpacingPolicy::Defer),
            );
            r.reactions.push(ReactionDecl {
                name: "on_rx".into(),
                priority: Priority::Stateless,
                state_flow: None,
                triggers: vec![TriggerBinding::action("p", "rx_pkt", pt(f, 7, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("retry_pkt", pt(f, 8, 17))],
                body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::ScheduleAction {
                    action: "retry_pkt".into(),
                    delay: LpvmVal::IntLit(1),
                    payload: Some(LpvmVal::reg("p")),
                    span: pt(f, 9, 5),
                }])),
                span: pt(f, 6, 3),
            });
            r.reactions.push(ReactionDecl {
                name: "on_retry".into(),
                priority: Priority::Stateless,
                state_flow: None,
                triggers: vec![TriggerBinding::action("q", "retry_pkt", pt(f, 12, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::PrimOp {
                    op: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("q")],
                    outputs: vec![TypedReg::new("s_0", PlainType::int())],
                    span: pt(f, 13, 5),
                }])),
                span: pt(f, 11, 3),
            });

            let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
                .with_reactors(ReactorModule::new(vec![r], "IngressGuard"));
            let art = compile_and_verify(&unit, &CompileOptions::new()).expect("compiles");
            let mut sim =
                ReactorSim::with_default_states(&art, DEFAULT_STEP_BUDGET).expect("sim init");

            let b1 = sim.alloc_host_buf(vec![7, 8]);

            // 1. Unknown action -> returns `b1` unconsumed!
            let err_unknown = sim
                .try_push_physical("no_such_action", 10, b1)
                .expect_err("unknown action must fail");
            assert_eq!(err_unknown.code, E_FFI_INVALID_INGRESS);
            assert_eq!(
                err_unknown.kind,
                IngressErrorKind::UnknownAction {
                    action: "no_such_action".into()
                }
            );
            let b1 = err_unknown.returned;

            // 2. Logical action -> returns `b1` unconsumed (`NEG-03` B)!
            let err_logical = sim
                .try_push_physical("retry_pkt", 10, b1)
                .expect_err("logical action must not be pushable from host");
            assert_eq!(err_logical.code, E_FFI_INVALID_INGRESS);
            assert_eq!(
                err_logical.kind,
                IngressErrorKind::LogicalActionNotPushable {
                    action: "retry_pkt".into()
                }
            );
            assert_eq!(
                err_logical.to_diagnostic(pt(f, 5, 3)).code,
                E_FFI_INVALID_INGRESS
            );
            let b1 = err_logical.returned;

            // 3. Payload type mismatch (`Int` instead of `Buf`) -> rejected!
            let err_ty = sim
                .try_push_physical("rx_pkt", 10, RtVal::Int(42))
                .expect_err("ill-typed payload must fail");
            assert_eq!(err_ty.code, E_FFI_INVALID_INGRESS);
            assert_eq!(
                err_ty.kind,
                IngressErrorKind::PayloadTypeMismatch {
                    action: "rx_pkt".into(),
                    expected: buf
                }
            );

            // 4. Valid push of `b1` succeeds, and a duplicate push of `b1.clone()` fails with `AliasedCapability`!
            let b1_dup = b1.clone();
            assert_eq!(
                sim.try_push_physical("rx_pkt", 10, b1).unwrap(),
                PushOutcome::Scheduled(Tag::new(10, 0))
            );
            let err_alias = sim
                .try_push_physical("rx_pkt", 12, b1_dup)
                .expect_err("aliased in-queue Buf ID must fail");
            assert_eq!(err_alias.code, E_FFI_INVALID_INGRESS);
            assert_eq!(err_alias.kind, IngressErrorKind::AliasedCapability { id: 1 });
        }
    }

    // =========================================================================
    // BUG-006 — `resolve_contracts_for_proc` / `resolve_contracts_for_extern`
    // Must Never Shadow Parameters Named `out` or `ret` with Return Slot `out_0`
    // =========================================================================

    #[test]
    fn bug_006_contract_resolution_preserves_out_and_ret_parameter_names() {
        let f = "bug_006_shadowing.lam";

        // 1. `dec_bad(ret: Int) -> Int` with `ensures result >= ret` (`ret - 1`) MUST FAIL!
        //    Before BUG-006 fix, `ret` resolved to `out_0`, tautologizing `out_0 >= out_0`.
        {
            let dec_bad = FlowProcDecl::plain(
                "dec_bad",
                vec![ProcParam::value("ret", PlainType::int(), pt(f, 2, 14))],
                PlainType::int(),
                Expr::bin_op(
                    BinOp::Sub,
                    Expr::var("ret", pt(f, 3, 3)),
                    Expr::int(1, pt(f, 3, 9)),
                    pt(f, 3, 3),
                ),
                pt(f, 2, 1),
            );
            let unit = ProgramUnit::from_flow(FlowModule::new(vec![], vec![dec_bad]))
                .with_contract(
                    "dec_bad",
                    ProcContracts {
                        requires: vec![],
                        ensures: vec![atom(CmpOp::Ge, var("result"), var("ret"))],
                        decreases: None,
                    },
                )
                .with_public_roots(["dec_bad"]);
            let diags = compile_and_verify(&unit, &CompileOptions::new())
                .expect_err("dec_bad(ret) returning ret - 1 must fail ensures result >= ret");
            assert_eq!(diags.len(), 1);
            assert_eq!(diags[0].code, ERR_POSTCOND_UNMET);
            assert!(
                diags[0].violation.contains("ret_0"),
                "expected parameter `ret_0` in postcondition violation, got: {}",
                diags[0].violation
            );
        }

        // 2. `pass_bad(out: Int) -> Int` with `ensures result > out` (`out`) MUST FAIL!
        //    Before BUG-006 fix, `out` resolved to `out_0`, checking `out_0 > out_0` instead of `out_0 > in_out_reg`.
        {
            let pass_bad = FlowProcDecl::plain(
                "pass_bad",
                vec![ProcParam::value("out", PlainType::int(), pt(f, 6, 15))],
                PlainType::int(),
                Expr::var("out", pt(f, 7, 3)),
                pt(f, 6, 1),
            );
            let unit = ProgramUnit::from_flow(FlowModule::new(vec![], vec![pass_bad]))
                .with_contract(
                    "pass_bad",
                    ProcContracts {
                        requires: vec![],
                        ensures: vec![atom(CmpOp::Gt, var("result"), var("out"))],
                        decreases: None,
                    },
                )
                .with_public_roots(["pass_bad"]);
            let diags = compile_and_verify(&unit, &CompileOptions::new())
                .expect_err("pass_bad(out) returning out must fail ensures result > out");
            assert_eq!(diags.len(), 1);
            assert_eq!(diags[0].code, ERR_POSTCOND_UNMET);
        }

        // 3. Valid Flow & `extern proc` declarations with `out` and `ret` parameters map
        //    cleanly onto `in_0`/`in_1` while `result` maps onto `out_0`!
        {
            let externs = vec![ExternProcDecl::plain(
                "step_cursor",
                vec![
                    ProcParam::value("out", PlainType::int(), pt(f, 10, 25)),
                    ProcParam::value("ret", PlainType::int(), pt(f, 10, 35)),
                ],
                PlainType::int(),
                pt(f, 10, 1),
            )];
            let advance = FlowProcDecl::plain(
                "advance",
                vec![
                    ProcParam::value("out", PlainType::int(), pt(f, 14, 14)),
                    ProcParam::value("ret", PlainType::int(), pt(f, 14, 24)),
                ],
                PlainType::int(),
                Expr::call(
                    "step_cursor",
                    vec![
                        CallArg::Val(Expr::var("out", pt(f, 15, 15))),
                        CallArg::Val(Expr::var("ret", pt(f, 15, 20))),
                    ],
                    pt(f, 15, 3),
                ),
                pt(f, 14, 1),
            );
            let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![advance]))
                .with_contract(
                    "step_cursor",
                    ProcContracts {
                        requires: vec![
                            atom(CmpOp::Le, cst(0), var("out")),
                            atom(CmpOp::Le, var("out"), var("ret")),
                        ],
                        ensures: vec![atom(
                            CmpOp::Eq,
                            var("result"),
                            LinTerm::VarOffset {
                                reg: "out".into(),
                                offset: 1,
                            },
                        )],
                        decreases: None,
                    },
                )
                .with_contract(
                    "advance",
                    ProcContracts {
                        requires: vec![
                            atom(CmpOp::Le, cst(0), var("out")),
                            atom(CmpOp::Le, var("out"), var("ret")),
                        ],
                        ensures: vec![atom(
                            CmpOp::Eq,
                            var("result"),
                            LinTerm::VarOffset {
                                reg: "out".into(),
                                offset: 1,
                            },
                        )],
                        decreases: None,
                    },
                )
                .with_public_roots(["advance"]);

            let art = compile_and_verify(&unit, &CompileOptions::new())
                .expect("step_cursor + advance with `out` and `ret` params must verify");
            let ext_c = art
                .extern_contracts
                .get("step_cursor")
                .expect("canonical extern contract present");
            assert_eq!(
                ext_c.requires,
                vec![
                    atom(CmpOp::Le, cst(0), var("in_0")),
                    atom(CmpOp::Le, var("in_0"), var("in_1")),
                ]
            );
            assert_eq!(
                ext_c.ensures,
                vec![atom(
                    CmpOp::Eq,
                    var("out_0"),
                    LinTerm::VarOffset {
                        reg: "in_0".into(),
                        offset: 1,
                    },
                )]
            );
        }
    }

    // =========================================================================
    // Spec 008 — Monitored Foreign Contracts (`E-FFI-CONTRACT-VIOLATION`),
    // Stage-3 Contract Well-Formedness (`E-PIPELINE-INVALID-CONTRACT`),
    // Layer-2/Layer-3 Precedence, and `ReactorSim` Atomic Trap Propagation
    // =========================================================================

    #[test]
    fn spec_008_host_contract_monitors_pipeline_and_reactor_sim() {
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };

        use laminar_lpvm::{
            frozen_bytes_type, ContractBlame, ContractCheckMode, EvalError, ExternSig, HostPurity,
            HostRegistry, E_FFI_CONTRACT_VIOLATION, E_FFI_LINEAR_VIOLATION,
        };

        use crate::{
            run_proc_with_host, run_proc_with_host_mode, PushOutcome, E_PIPELINE_INVALID_CONTRACT,
        };

        let buf = PlainType::resource("Buf");
        let shared_bytes = frozen_bytes_type();

        // ---------------------------------------------------------------------
        // Stage-3 Validation: `E-PIPELINE-INVALID-CONTRACT` when `requires`
        // references `result` (`out_0`) or measures `len` on scalar `Int`
        // ---------------------------------------------------------------------
        {
            let f = "invalid_ext_contract.lam";
            let unit_res_in_req = ProgramUnit::from_flow(FlowModule::new(
                vec![ExternProcDecl::plain(
                    "bad_req",
                    vec![ProcParam::value("x", PlainType::int(), pt(f, 1, 21))],
                    PlainType::int(),
                    pt(f, 1, 1),
                )],
                vec![],
            ))
            .with_contract(
                "bad_req",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(0), var("result"))],
                    ensures: vec![],
                    decreases: None,
                },
            );
            let diags = compile_and_verify(&unit_res_in_req, &CompileOptions::without_horn_verify())
                .expect_err("requires referencing `result` must fail in Stage 3 even without Horn verify");
            assert_eq!(diags[0].code, E_PIPELINE_INVALID_CONTRACT);

            let unit_bad_meas = ProgramUnit::from_flow(FlowModule::new(
                vec![ExternProcDecl::plain(
                    "bad_meas",
                    vec![ProcParam::value("x", PlainType::int(), pt(f, 2, 22))],
                    PlainType::int(),
                    pt(f, 2, 1),
                )],
                vec![],
            ))
            .with_contract(
                "bad_meas",
                ProcContracts {
                    requires: vec![atom(CmpOp::Le, cst(0), meas("len", "x"))],
                    ensures: vec![],
                    decreases: None,
                },
            );
            let diags2 = compile_and_verify(&unit_bad_meas, &CompileOptions::new())
                .expect_err("len(x) on Int must fail Stage-3 contract validation");
            assert_eq!(diags2[0].code, E_PIPELINE_INVALID_CONTRACT);
        }

        // ---------------------------------------------------------------------
        // POS-01, NEG-01, and NEG-04: `read_u16_be` Static `assert` Erasure,
        // Host Postcondition Trap (`ContractBlame::Host`), and Unverified Caller
        // Precondition Trap (`ContractBlame::Caller` BEFORE callback invocation)
        // ---------------------------------------------------------------------
        {
            let f = "decode_u16.lam";
            let externs = vec![
                ExternProcDecl::plain(
                    "read_u16_be",
                    vec![
                        ProcParam::value("pkt", shared_bytes.clone(), pt(f, 1, 25)),
                        ProcParam::value("off", PlainType::int(), pt(f, 1, 38)),
                    ],
                    PlainType::int(),
                    pt(f, 1, 1),
                ),
                ExternProcDecl::plain(
                    "assert_le",
                    vec![
                        ProcParam::value("a", PlainType::int(), pt(f, 2, 23)),
                        ProcParam::value("b", PlainType::int(), pt(f, 2, 31)),
                    ],
                    PlainType::unit(),
                    pt(f, 2, 1),
                ),
            ];
            let parse_port = FlowProcDecl::plain(
                "parse_port",
                vec![
                    ProcParam::value("pkt", shared_bytes.clone(), pt(f, 5, 17)),
                    ProcParam::value("off", PlainType::int(), pt(f, 5, 30)),
                ],
                PlainType::int(),
                Expr::let_in(
                    "port",
                    Expr::call(
                        "read_u16_be",
                        vec![
                            CallArg::Val(Expr::var("pkt", pt(f, 6, 26))),
                            CallArg::Val(Expr::var("off", pt(f, 6, 31))),
                        ],
                        pt(f, 6, 14),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "assert_le",
                            vec![
                                CallArg::Val(Expr::int(0, pt(f, 7, 21))),
                                CallArg::Val(Expr::var("port", pt(f, 7, 24))),
                            ],
                            pt(f, 7, 11),
                        ),
                        Expr::let_in(
                            "_",
                            Expr::call(
                                "assert_le",
                                vec![
                                    CallArg::Val(Expr::var("port", pt(f, 8, 21))),
                                    CallArg::Val(Expr::int(65535, pt(f, 8, 27))),
                                ],
                                pt(f, 8, 11),
                            ),
                            Expr::var("port", pt(f, 9, 3)),
                            pt(f, 8, 3),
                        ),
                        pt(f, 7, 3),
                    ),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 1),
            );

            let unit = ProgramUnit::from_flow(FlowModule::new(externs.clone(), vec![parse_port]))
                .with_contract(
                    "read_u16_be",
                    ProcContracts {
                        requires: vec![
                            atom(CmpOp::Le, cst(0), var("off")),
                            atom(
                                CmpOp::Le,
                                LinTerm::VarOffset {
                                    reg: "off".into(),
                                    offset: 2,
                                },
                                meas("len", "pkt"),
                            ),
                        ],
                        ensures: vec![
                            atom(CmpOp::Le, cst(0), var("result")),
                            atom(CmpOp::Le, var("result"), cst(65535)),
                        ],
                        decreases: None,
                    },
                )
                .with_contract(
                    "parse_port",
                    ProcContracts {
                        requires: vec![
                            atom(CmpOp::Le, cst(0), var("off")),
                            atom(
                                CmpOp::Le,
                                LinTerm::VarOffset {
                                    reg: "off".into(),
                                    offset: 2,
                                },
                                meas("len", "pkt"),
                            ),
                        ],
                        ensures: vec![
                            atom(CmpOp::Le, cst(0), var("result")),
                            atom(CmpOp::Le, var("result"), cst(65535)),
                        ],
                        decreases: None,
                    },
                )
                .with_public_roots(["parse_port"]);

            let art = compile_and_verify(&unit, &CompileOptions::new())
                .expect("POS-01 parse_port must verify");
            assert!(art.verify_horn);
            assert_eq!(art.default_contract_mode(), ContractCheckMode::EnsuresOnly);
            // Both `assert_cmp` goals erased in final Stage-5 IR:
            assert!(!body_contains_assert(&art.lpvm.procs[0].body));

            // POS-01 valid host execution (`0x01BB == 443`):
            let mut good_host = HostRegistry::new();
            good_host
                .register_raw(
                    ExternSig::new(
                        "read_u16_be",
                        vec![shared_bytes.clone(), PlainType::int()],
                        vec![PlainType::int()],
                    ),
                    HostPurity::EffectRoot,
                    |_ctx, args| match (&args[0], &args[1]) {
                        (RtVal::Shared(inner), RtVal::Int(off)) => match inner.as_ref() {
                            RtVal::Bytes(bv) => {
                                let s = bv.as_slice();
                                let idx = *off as usize;
                                Ok(vec![RtVal::Int((s[idx] << 8) | s[idx + 1])])
                            }
                            _ => unreachable!(),
                        },
                        _ => unreachable!(),
                    },
                )
                .expect("register good read_u16_be");
            let (outs, _) = run_proc_with_host(
                &art,
                "parse_port",
                vec![RtVal::shared_bytes(vec![0x01, 0xBB]), RtVal::Int(0)],
                DEFAULT_STEP_BUDGET,
                &mut good_host,
            )
            .expect("valid host return 443 must pass Layer-3 monitor");
            assert_eq!(outs, vec![RtVal::Int(443)]);

            // NEG-01 faulty host callback returning `-1`:
            let mut bad_host = HostRegistry::new();
            bad_host
                .register_raw(
                    ExternSig::new(
                        "read_u16_be",
                        vec![shared_bytes.clone(), PlainType::int()],
                        vec![PlainType::int()],
                    ),
                    HostPurity::EffectRoot,
                    |_ctx, _args| Ok(vec![RtVal::Int(-1)]),
                )
                .expect("register bad read_u16_be");
            let err = run_proc_with_host(
                &art,
                "parse_port",
                vec![RtVal::shared_bytes(vec![0x01, 0xBB]), RtVal::Int(0)],
                DEFAULT_STEP_BUDGET,
                &mut bad_host,
            )
            .expect_err("negative return from read_u16_be must trap with E-FFI-CONTRACT-VIOLATION");
            match &err {
                EvalError::HostContractViolation(v) => {
                    assert_eq!(v.blame, ContractBlame::Host);
                    assert_eq!(v.extern_name, "read_u16_be");
                    assert_eq!(v.proc_name, "parse_port");
                    assert_eq!(v.lhs_val, 0);
                    assert_eq!(v.rhs_val, -1);
                }
                other => panic!("expected HostContractViolation, got {other:?}"),
            }
            let diag = err
                .to_ffi_diagnostic(art.extern_spans.get("read_u16_be").unwrap().clone())
                .expect("structured FFI diagnostic");
            assert_eq!(diag.code, E_FFI_CONTRACT_VIOLATION);
            let txt = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::Text);
            let json = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::JsonLines);
            assert!(txt.contains("FAIL [E-FFI-CONTRACT-VIOLATION] decode_u16.lam:1:1"));
            assert!(json.contains("\"code\":\"E-FFI-CONTRACT-VIOLATION\""));

            // NEG-04 unverified caller (`without_horn_verify()`) violating `requires`:
            let unsafe_caller = FlowProcDecl::plain(
                "unsafe_read_tail",
                vec![ProcParam::value("pkt", shared_bytes.clone(), pt(f, 12, 23))],
                PlainType::int(),
                Expr::call(
                    "read_u16_be",
                    vec![
                        CallArg::Val(Expr::var("pkt", pt(f, 13, 15))),
                        CallArg::Val(Expr::int(10, pt(f, 13, 20))),
                    ],
                    pt(f, 13, 3),
                ),
                pt(f, 12, 1),
            );
            let unverified_unit =
                ProgramUnit::from_flow(FlowModule::new(vec![externs[0].clone()], vec![unsafe_caller]))
                    .with_contract(
                        "read_u16_be",
                        ProcContracts {
                            requires: vec![
                                atom(CmpOp::Le, cst(0), var("off")),
                                atom(
                                    CmpOp::Le,
                                    LinTerm::VarOffset {
                                        reg: "off".into(),
                                        offset: 2,
                                    },
                                    meas("len", "pkt"),
                                ),
                            ],
                            ensures: vec![
                                atom(CmpOp::Le, cst(0), var("result")),
                                atom(CmpOp::Le, var("result"), cst(65535)),
                            ],
                            decreases: None,
                        },
                    )
                    .with_public_roots(["unsafe_read_tail"]);

            // Stage 4 catches it statically under `CompileOptions::new()`:
            let static_diags = compile_and_verify(&unverified_unit, &CompileOptions::new())
                .expect_err("Stage 4 must reject unverified caller statically");
            assert_eq!(static_diags[0].code, ERR_PRECOND_UNMET);

            // Under `without_horn_verify()`, `default_contract_mode()` is `RequiresAndEnsures`,
            // trapping at Step 3 BEFORE `host.invoke` executes!
            let unverified_art =
                compile_and_verify(&unverified_unit, &CompileOptions::without_horn_verify())
                    .expect("without_horn_verify compiles");
            assert!(!unverified_art.verify_horn);
            assert_eq!(
                unverified_art.default_contract_mode(),
                ContractCheckMode::RequiresAndEnsures
            );
            let called_flag = Arc::new(AtomicBool::new(false));
            let flag_clone = Arc::clone(&called_flag);
            let mut spy_host = HostRegistry::new();
            spy_host
                .register_raw(
                    ExternSig::new(
                        "read_u16_be",
                        vec![shared_bytes, PlainType::int()],
                        vec![PlainType::int()],
                    ),
                    HostPurity::EffectRoot,
                    move |_ctx, _args| {
                        flag_clone.store(true, Ordering::SeqCst);
                        Ok(vec![RtVal::Int(0)])
                    },
                )
                .expect("register spy");
            let caller_err = run_proc_with_host(
                &unverified_art,
                "unsafe_read_tail",
                vec![RtVal::shared_bytes(vec![b'H' as i64, b'I' as i64])],
                DEFAULT_STEP_BUDGET,
                &mut spy_host,
            )
            .expect_err("Step 3 must catch unverified caller precondition violation");
            assert!(
                !called_flag.load(Ordering::SeqCst),
                "host callback MUST NOT run when Step 3 Caller precondition check fails"
            );
            match caller_err {
                EvalError::HostContractViolation(v) => {
                    assert_eq!(v.blame, ContractBlame::Caller);
                    assert_eq!(v.proc_name, "unsafe_read_tail");
                    assert_eq!(v.extern_name, "read_u16_be");
                }
                other => panic!("expected Caller HostContractViolation, got {other:?}"),
            }
            // Explicit `ContractCheckMode::Disabled` skips Layer-3 checks when requested:
            let _ = run_proc_with_host_mode(
                &unverified_art,
                "unsafe_read_tail",
                vec![RtVal::shared_bytes(vec![1, 2])],
                DEFAULT_STEP_BUDGET,
                &mut spy_host,
                ContractCheckMode::Disabled,
            )
            .expect("Disabled mode skips Step 3 check");
            assert!(called_flag.load(Ordering::SeqCst));
        }

        // ---------------------------------------------------------------------
        // NEG-02 (`PreCallSnapshot` `Buf / Buf` lens growth mismatch) &
        // NEG-03 (Layer-2 `E-FFI-LINEAR-VIOLATION` takes precedence over Layer-3!)
        // ---------------------------------------------------------------------
        {
            let f = "lens_and_precedence.lam";
            let externs = vec![
                ExternProcDecl::plain(
                    "append_u32_be",
                    vec![
                        ProcParam::borrow("b", buf.clone(), pt(f, 1, 27)),
                        ProcParam::value("x", PlainType::int(), pt(f, 1, 41)),
                    ],
                    PlainType::int(),
                    pt(f, 1, 1),
                ),
                ExternProcDecl::plain(
                    "buggy_consume_and_score",
                    vec![ProcParam::value("b", buf.clone(), pt(f, 2, 37))],
                    PlainType::int(),
                    pt(f, 2, 1),
                ),
            ];
            let encode_into = FlowProcDecl::plain(
                "encode_into",
                vec![
                    ProcParam::value("b", buf.clone(), pt(f, 4, 18)),
                    ProcParam::value("x", PlainType::int(), pt(f, 4, 26)),
                ],
                buf.clone(),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "append_u32_be",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 5, 25))),
                            CallArg::Val(Expr::var("x", pt(f, 5, 29))),
                        ],
                        pt(f, 5, 11),
                    ),
                    Expr::var("b", pt(f, 6, 3)),
                    pt(f, 5, 3),
                ),
                pt(f, 4, 1),
            );
            let run_buggy = FlowProcDecl::plain(
                "run_buggy",
                vec![ProcParam::value("b", buf.clone(), pt(f, 9, 16))],
                PlainType::int(),
                Expr::call(
                    "buggy_consume_and_score",
                    vec![CallArg::Val(Expr::var("b", pt(f, 10, 27)))],
                    pt(f, 10, 3),
                ),
                pt(f, 9, 1),
            );

            let unit =
                ProgramUnit::from_flow(FlowModule::new(externs, vec![encode_into, run_buggy]))
                    .with_contract(
                        "append_u32_be",
                        ProcContracts {
                            requires: vec![atom(CmpOp::Le, cst(0), var("x"))],
                            ensures: vec![
                                atom(CmpOp::Eq, var("result"), cst(4)),
                                atom(
                                    CmpOp::Eq,
                                    meas("len", "b_out"),
                                    LinTerm::MeasureOffset {
                                        measure: "len".into(),
                                        reg: "b".into(),
                                        offset: 4,
                                    },
                                ),
                            ],
                            decreases: None,
                        },
                    )
                    .with_contract(
                        "encode_into",
                        ProcContracts {
                            requires: vec![atom(CmpOp::Le, cst(0), var("x"))],
                            ensures: vec![],
                            decreases: None,
                        },
                    )
                    .with_contract(
                        "buggy_consume_and_score",
                        ProcContracts {
                            requires: vec![],
                            ensures: vec![atom(CmpOp::Le, cst(1), var("result"))],
                            decreases: None,
                        },
                    )
                    .with_public_roots(["encode_into", "run_buggy"]);
            let art = compile_and_verify(&unit, &CompileOptions::new()).expect("compiles");

            let mut host = HostRegistry::new();
            host.register_raw(
                ExternSig::new(
                    "append_u32_be",
                    vec![buf.clone(), PlainType::int()],
                    vec![PlainType::int(), buf.clone()],
                ),
                HostPurity::EffectRoot,
                |_ctx, mut args| {
                    let _x = args.pop().unwrap();
                    match args.pop().unwrap() {
                        RtVal::Buf { id, mut data } => {
                            // BUG: pushes only 2 elements instead of 4, while returning 4!
                            data.extend_from_slice(&[0xDE, 0xAD]);
                            Ok(vec![RtVal::Int(4), RtVal::Buf { id, data }])
                        }
                        _ => unreachable!(),
                    }
                },
            )
            .expect("register append_u32_be");
            host.register_raw(
                ExternSig::new("buggy_consume_and_score", vec![buf.clone()], vec![PlainType::int()]),
                HostPurity::EffectRoot,
                |_ctx, _args| {
                    // Drops `Buf#1` (Layer-2 violation) AND returns `-5` (Layer-3 violation)!
                    Ok(vec![RtVal::Int(-5)])
                },
            )
            .expect("register buggy_consume_and_score");

            let lens_err = run_proc_with_host(
                &art,
                "encode_into",
                vec![RtVal::buf(1, vec![1, 2, 3]), RtVal::Int(300)],
                DEFAULT_STEP_BUDGET,
                &mut host,
            )
            .expect_err("PreCallSnapshot must catch len(out_1) == 5 != 3 + 4");
            match lens_err {
                EvalError::HostContractViolation(v) => {
                    assert_eq!(v.blame, ContractBlame::Host);
                    assert_eq!(v.lhs_val, 5);
                    assert_eq!(v.rhs_val, 7);
                }
                other => panic!("expected HostContractViolation, got {other:?}"),
            }

            let prec_err = run_proc_with_host(
                &art,
                "run_buggy",
                vec![RtVal::buf(1, vec![7])],
                DEFAULT_STEP_BUDGET,
                &mut host,
            )
            .expect_err("must trap");
            assert!(
                matches!(prec_err, EvalError::HostLinearityViolation { .. }),
                "Layer-2 E-FFI-LINEAR-VIOLATION must fire BEFORE Layer-3 E-FFI-CONTRACT-VIOLATION, got {prec_err:?}"
            );
            assert_eq!(
                prec_err.to_ffi_diagnostic(pt(f, 2, 1)).unwrap().code,
                E_FFI_LINEAR_VIOLATION
            );
        }

        // ---------------------------------------------------------------------
        // POS-04 + Atomic Trap: `MeterNode` `ReactorSim` Proving Inductive
        // Invariant from `decode_delta` `ensures` & Halting Atomically on Fault
        // ---------------------------------------------------------------------
        {
            let f = "telemetry_meter.lam";
            let externs = vec![ExternProcDecl::plain(
                "decode_delta",
                vec![ProcParam::value("b", buf.clone(), pt(f, 1, 26))],
                PlainType::int(),
                pt(f, 1, 1),
            )];

            let mut meter = ReactorDecl::new("IngressMeter", pt(f, 3, 1));
            meter.state = Some(StateDecl::with_init("total_bytes", PlainType::int(), pt(f, 4, 3)));
            meter
                .outputs
                .push(PortDecl::new("pkt_bytes", PlainType::int(), pt(f, 5, 3)));
            meter.actions.push(
                ActionDecl::physical("rx_pkt", buf.clone(), pt(f, 6, 3))
                    .with_min_delay(1)
                    .with_min_spacing(2)
                    .with_policy(SpacingPolicy::Defer)
                    .with_capacity(4),
            );
            meter.reactions.push(ReactionDecl {
                name: "on_packet".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::action("pkt", "rx_pkt", pt(f, 9, 17))],
                sources: vec![],
                effects: vec![EffectBinding::new(PortRef::local("pkt_bytes"), pt(f, 10, 17))],
                actions: vec![],
                body: ReactionBody::with_state_in(
                    "tot_0",
                    ReactionBlock::done(vec![
                        ReactionOp::PrimOp {
                            op: "decode_delta".into(),
                            inputs: vec![LpvmVal::reg("pkt")],
                            outputs: vec![TypedReg::new("n_0", PlainType::int())],
                            span: pt(f, 12, 5),
                        },
                        ReactionOp::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("n_0")],
                            outputs: vec![TypedReg::new("tot_1", PlainType::int())],
                            span: pt(f, 13, 5),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("tot_1"),
                            span: pt(f, 13, 5),
                        },
                        ReactionOp::SetSharedPort {
                            port: PortRef::local("pkt_bytes"),
                            val: Some(LpvmVal::reg("n_0")),
                            span: pt(f, 14, 5),
                        },
                    ]),
                ),
                span: pt(f, 8, 3),
            });

            let mut last = ReactorDecl::new("LastReading", pt(f, 17, 1));
            last.state = Some(StateDecl::with_init("last_len", PlainType::int(), pt(f, 18, 3)));
            last.inputs
                .push(PortDecl::new("pkt_bytes", PlainType::int(), pt(f, 19, 3)));
            last.reactions.push(ReactionDecl {
                name: "update".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::port(
                    "n_in",
                    PortRef::local("pkt_bytes"),
                    pt(f, 21, 17),
                )],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::with_state_in(
                    "last_0",
                    ReactionBlock::done(vec![ReactionOp::WriteState {
                        val: LpvmVal::reg("n_in"),
                        span: pt(f, 23, 5),
                    }]),
                ),
                span: pt(f, 20, 3),
            });

            let mut node = ReactorDecl::new("MeterNode", pt(f, 26, 1));
            node.children
                .push(ChildDecl::new("meter", "IngressMeter", pt(f, 27, 3)));
            node.children
                .push(ChildDecl::new("last", "LastReading", pt(f, 28, 3)));
            node.connections.push(Connection::new(
                PortRef::child("meter", "pkt_bytes"),
                PortRef::child("last", "pkt_bytes"),
                pt(f, 29, 3),
            ));

            let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
                .with_contract(
                    "decode_delta",
                    ProcContracts {
                        requires: vec![],
                        ensures: vec![
                            atom(CmpOp::Le, cst(0), var("result")),
                            atom(CmpOp::Le, var("result"), cst(1500)),
                        ],
                        decreases: None,
                    },
                )
                .with_contract(
                    "step_tag_MeterNode",
                    ProcContracts {
                        requires: vec![
                            atom(CmpOp::Ge, var("total_bytes_0"), var("last_len_0")),
                            atom(CmpOp::Ge, var("last_len_0"), cst(0)),
                        ],
                        ensures: vec![
                            atom(CmpOp::Ge, var("total_bytes_1"), var("last_len_1")),
                            atom(CmpOp::Ge, var("last_len_1"), cst(0)),
                        ],
                        decreases: None,
                    },
                )
                .with_reactors(ReactorModule::new(vec![meter, last, node], "MeterNode"));

            let art = compile_and_verify(&unit, &CompileOptions::new())
                .expect("MeterNode inductive invariant must verify via decode_delta ensures");

            // Valid host execution:
            let mut good_host = HostRegistry::new();
            good_host
                .register_owned_buf_to_int("decode_delta", |ctx, b| {
                    Ok((ctx.consume_buf(b).len() as i64).min(1500))
                })
                .expect("register decode_delta");
            let mut sim =
                ReactorSim::with_default_states(&art, DEFAULT_STEP_BUDGET).expect("sim init");
            let b1 = sim.alloc_host_buf(vec![0; 40]);
            let b2 = sim.alloc_host_buf(vec![0; 25]);
            assert_eq!(
                sim.try_push_physical("meter.rx_pkt", 0, b1).unwrap(),
                PushOutcome::Scheduled(Tag::new(1, 0))
            );
            assert_eq!(
                sim.try_push_physical("meter.rx_pkt", 1, b2).unwrap(),
                PushOutcome::Scheduled(Tag::new(3, 0))
            );
            let trace = sim
                .run_until_quiescent(&mut good_host)
                .expect("valid host satisfies ensures at (1,0) and (3,0)");
            assert_eq!(trace.steps.len(), 2);
            assert_eq!(sim.state(), &[RtVal::Int(65), RtVal::Int(25)]);

            // Faulty host returning `-10` halts `ReactorSim` atomically BEFORE mutating state_slots!
            let mut bad_host = HostRegistry::new();
            bad_host
                .register_owned_buf_to_int("decode_delta", |ctx, b| {
                    let _ = ctx.consume_buf(b);
                    Ok(-10)
                })
                .expect("register bad decode_delta");
            let b3 = sim.alloc_host_buf(vec![0; 10]);
            assert_eq!(
                sim.try_push_physical("meter.rx_pkt", 10, b3).unwrap(),
                PushOutcome::Scheduled(Tag::new(11, 0))
            );
            let sim_err = sim
                .run_until_quiescent(&mut bad_host)
                .expect_err("out-of-contract decode_delta must abort ReactorSim");
            assert_eq!(
                sim_err.to_ffi_diagnostic(pt(f, 1, 1)).unwrap().code,
                E_FFI_CONTRACT_VIOLATION
            );
            assert_eq!(
                sim.state(),
                &[RtVal::Int(65), RtVal::Int(25)],
                "ReactorSim state_slots must remain unchanged when Layer-3 traps at (11, 0)"
            );
        }
    }

    // =========================================================================
    // Spec 009 — Verified Zero-Copy `!Bytes` Sub-Slicing (`slice_bytes`) &
    // `eq_bytes` Branch Length-Equality Refinement Through Pipeline & Runtime
    // =========================================================================

    #[test]
    fn spec_009_bytes_slicing_and_eq_bytes_refinement_pipeline() {
        use laminar_lpvm::{
            frozen_bytes_type, ExternSig, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW,
        };

        let shared_bytes = frozen_bytes_type();
        let f = "spec_009_pipeline.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "len_bytes",
                vec![ProcParam::value("s", shared_bytes.clone(), pt(f, 1, 23))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "eq_bytes",
                vec![
                    ProcParam::value("a", shared_bytes.clone(), pt(f, 2, 22)),
                    ProcParam::value("b", shared_bytes.clone(), pt(f, 2, 35)),
                ],
                PlainType::bool_ty(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "slice_bytes",
                vec![
                    ProcParam::value("s", shared_bytes.clone(), pt(f, 3, 25)),
                    ProcParam::value("off", PlainType::int(), pt(f, 3, 38)),
                    ProcParam::value("n", PlainType::int(), pt(f, 3, 49)),
                ],
                shared_bytes.clone(),
                pt(f, 3, 1),
            ),
            ExternProcDecl::plain(
                "get_byte",
                vec![
                    ProcParam::value("s", shared_bytes.clone(), pt(f, 4, 22)),
                    ProcParam::value("idx", PlainType::int(), pt(f, 4, 35)),
                ],
                PlainType::int(),
                pt(f, 4, 1),
            ),
            ExternProcDecl::plain(
                "assert_eq",
                vec![
                    ProcParam::value("a", PlainType::int(), pt(f, 5, 23)),
                    ProcParam::value("b", PlainType::int(), pt(f, 5, 31)),
                ],
                PlainType::unit(),
                pt(f, 5, 1),
            ),
            ExternProcDecl::plain(
                "assert_ne",
                vec![
                    ProcParam::value("a", PlainType::int(), pt(f, 6, 23)),
                    ProcParam::value("b", PlainType::int(), pt(f, 6, 31)),
                ],
                PlainType::unit(),
                pt(f, 6, 1),
            ),
        ];

        // 1. POS-01: `strip_lam_header(pkt: !Bytes) -> !Bytes`
        let strip_hdr = FlowProcDecl::plain(
            "strip_lam_header",
            vec![ProcParam::value("pkt", shared_bytes.clone(), pt(f, 8, 23))],
            shared_bytes.clone(),
            Expr::if_expr(
                Expr::bin_op(
                    BinOp::Lt,
                    Expr::call(
                        "len_bytes",
                        vec![CallArg::Val(Expr::var("pkt", pt(f, 9, 16)))],
                        pt(f, 9, 6),
                    ),
                    Expr::int(4, pt(f, 9, 23)),
                    pt(f, 9, 6),
                ),
                Expr::bytes(vec![], pt(f, 10, 5)),
                Expr::let_in(
                    "hdr",
                    Expr::call(
                        "slice_bytes",
                        vec![
                            CallArg::Val(Expr::var("pkt", pt(f, 12, 27))),
                            CallArg::Val(Expr::int(0, pt(f, 12, 32))),
                            CallArg::Val(Expr::int(4, pt(f, 12, 35))),
                        ],
                        pt(f, 12, 15),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "assert_eq",
                            vec![
                                CallArg::Val(Expr::call(
                                    "len_bytes",
                                    vec![CallArg::Val(Expr::var("hdr", pt(f, 13, 31)))],
                                    pt(f, 13, 21),
                                )),
                                CallArg::Val(Expr::int(4, pt(f, 13, 37))),
                            ],
                            pt(f, 13, 11),
                        ),
                        Expr::if_expr(
                            Expr::call(
                                "eq_bytes",
                                vec![
                                    CallArg::Val(Expr::var("hdr", pt(f, 14, 17))),
                                    CallArg::Val(Expr::bytes(b"LAM\x01".to_vec(), pt(f, 14, 22))),
                                ],
                                pt(f, 14, 8),
                            ),
                            Expr::let_in(
                                "plen",
                                Expr::call(
                                    "len_bytes",
                                    vec![CallArg::Val(Expr::var("pkt", pt(f, 15, 28)))],
                                    pt(f, 15, 18),
                                ),
                                Expr::call(
                                    "slice_bytes",
                                    vec![
                                        CallArg::Val(Expr::var("pkt", pt(f, 16, 19))),
                                        CallArg::Val(Expr::int(4, pt(f, 16, 24))),
                                        CallArg::Val(Expr::bin_op(
                                            BinOp::Sub,
                                            Expr::var("plen", pt(f, 16, 27)),
                                            Expr::int(4, pt(f, 16, 34)),
                                            pt(f, 16, 27),
                                        )),
                                    ],
                                    pt(f, 16, 7),
                                ),
                                pt(f, 15, 7),
                            ),
                            Expr::bytes(vec![], pt(f, 18, 7)),
                            pt(f, 14, 5),
                        ),
                        pt(f, 13, 5),
                    ),
                    pt(f, 12, 5),
                ),
                pt(f, 9, 3),
            ),
            pt(f, 8, 1),
        );

        // 2. POS-02: `tlv_first_payload_byte` (`Case 3a` `let end = off + pay_len;`)
        let tlv_slicer = FlowProcDecl::plain(
            "tlv_first_payload_byte",
            vec![
                ProcParam::value("frame", shared_bytes.clone(), pt(f, 22, 29)),
                ProcParam::value("off", PlainType::int(), pt(f, 22, 44)),
                ProcParam::value("pay_len", PlainType::int(), pt(f, 22, 54)),
            ],
            PlainType::int(),
            Expr::let_in(
                "end",
                Expr::bin_op(
                    BinOp::Add,
                    Expr::var("off", pt(f, 23, 13)),
                    Expr::var("pay_len", pt(f, 23, 19)),
                    pt(f, 23, 13),
                ),
                Expr::if_expr(
                    Expr::bin_op(
                        BinOp::Le,
                        Expr::var("end", pt(f, 24, 6)),
                        Expr::call(
                            "len_bytes",
                            vec![CallArg::Val(Expr::var("frame", pt(f, 24, 23)))],
                            pt(f, 24, 13),
                        ),
                        pt(f, 24, 6),
                    ),
                    Expr::let_in(
                        "body",
                        Expr::call(
                            "slice_bytes",
                            vec![
                                CallArg::Val(Expr::var("frame", pt(f, 25, 28))),
                                CallArg::Val(Expr::var("off", pt(f, 25, 35))),
                                CallArg::Val(Expr::var("pay_len", pt(f, 25, 40))),
                            ],
                            pt(f, 25, 16),
                        ),
                        Expr::call(
                            "get_byte",
                            vec![
                                CallArg::Val(Expr::var("body", pt(f, 26, 14))),
                                CallArg::Val(Expr::int(0, pt(f, 26, 20))),
                            ],
                            pt(f, 26, 5),
                        ),
                        pt(f, 25, 5),
                    ),
                    Expr::int(0, pt(f, 28, 5)),
                    pt(f, 24, 3),
                ),
                pt(f, 23, 3),
            ),
            pt(f, 22, 1),
        );

        // 3. POS-03: `read_auth_suffix` (`eq_bytes` `true` branch refines `len(tok) == 8`)
        let auth_suffix = FlowProcDecl::plain(
            "read_auth_suffix",
            vec![ProcParam::value("tok", shared_bytes.clone(), pt(f, 32, 23))],
            PlainType::int(),
            Expr::if_expr(
                Expr::call(
                    "eq_bytes",
                    vec![
                        CallArg::Val(Expr::var("tok", pt(f, 33, 15))),
                        CallArg::Val(Expr::bytes(b"AUTH_OK!".to_vec(), pt(f, 33, 20))),
                    ],
                    pt(f, 33, 6),
                ),
                Expr::call(
                    "get_byte",
                    vec![
                        CallArg::Val(Expr::var("tok", pt(f, 34, 14))),
                        CallArg::Val(Expr::int(7, pt(f, 34, 19))),
                    ],
                    pt(f, 34, 5),
                ),
                Expr::int(0, pt(f, 36, 5)),
                pt(f, 33, 3),
            ),
            pt(f, 32, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule::new(
            externs.clone(),
            vec![strip_hdr, tlv_slicer, auth_suffix],
        ))
        .with_contract(
            "strip_lam_header",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), meas("len", "result")),
                    atom(CmpOp::Le, meas("len", "result"), meas("len", "pkt")),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "tlv_first_payload_byte",
            ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("off")),
                    atom(CmpOp::Le, cst(1), var("pay_len")),
                ],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(255)),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "read_auth_suffix",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(255)),
                ],
                decreases: None,
            },
        )
        .with_public_roots([
            "strip_lam_header",
            "tlv_first_payload_byte",
            "read_auth_suffix",
        ]);

        let art = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-01..POS-03 of specs/009 must verify and translation-validate");

        // Verify zero-copy `BytesView::shares_backing_with` on `strip_lam_header`:
        let in_pkt = RtVal::shared_bytes(vec![b'L' as i64, b'A' as i64, b'M' as i64, 1, 0xDE, 0xAD]);
        let (strip_outs, _) = run_proc(
            &art,
            "strip_lam_header",
            vec![in_pkt.clone()],
            DEFAULT_STEP_BUDGET,
        )
        .expect("strip_lam_header executes");
        assert_eq!(strip_outs, vec![RtVal::shared_bytes(vec![0xDE, 0xAD])]);
        match (&in_pkt, &strip_outs[0]) {
            (RtVal::Shared(a), RtVal::Shared(b)) => match (a.as_ref(), b.as_ref()) {
                (RtVal::Bytes(bv_in), RtVal::Bytes(bv_out)) => {
                    assert!(
                        bv_out.shares_storage(bv_in),
                        "slice_bytes output must share O(1) Arc<[i64]> backing with input packet"
                    );
                }
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }

        let (tlv_outs, _) = run_proc(
            &art,
            "tlv_first_payload_byte",
            vec![RtVal::shared_bytes(vec![10, 20, 99, 100]), RtVal::Int(2), RtVal::Int(2)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("tlv_first_payload_byte executes");
        assert_eq!(tlv_outs, vec![RtVal::Int(99)]);

        let (auth_outs, _) = run_proc(
            &art,
            "read_auth_suffix",
            vec![RtVal::shared_bytes(
                b"AUTH_OK!"
                    .iter()
                    .map(|b| i64::from(*b))
                    .collect::<Vec<_>>(),
            )],
            DEFAULT_STEP_BUDGET,
        )
        .expect("read_auth_suffix executes");
        assert_eq!(auth_outs, vec![RtVal::Int(i64::from(b'!'))]);

        // NEG-01: Off-by-one `slice_bytes(pkt, 4, n)` under `n + 4 <= len(pkt) + 1`:
        let off_by_one = FlowProcDecl::plain(
            "slice_off_by_one",
            vec![
                ProcParam::value("pkt", shared_bytes.clone(), pt(f, 40, 23)),
                ProcParam::value("n", PlainType::int(), pt(f, 40, 36)),
            ],
            shared_bytes.clone(),
            Expr::call(
                "slice_bytes",
                vec![
                    CallArg::Val(Expr::var("pkt", pt(f, 41, 15))),
                    CallArg::Val(Expr::int(4, pt(f, 41, 20))),
                    CallArg::Val(Expr::var("n", pt(f, 41, 23))),
                ],
                pt(f, 41, 3),
            ),
            pt(f, 40, 1),
        );
        let neg01_unit = ProgramUnit::from_flow(FlowModule::new(externs.clone(), vec![off_by_one]))
            .with_contract(
                "slice_off_by_one",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("n")),
                        atom(CmpOp::Le, cst(4), meas("len", "pkt")),
                        atom(
                            CmpOp::Le,
                            LinTerm::VarOffset {
                                reg: "n".into(),
                                offset: 4,
                            },
                            LinTerm::MeasureOffset {
                                measure: "len".into(),
                                reg: "pkt".into(),
                                offset: 1,
                            },
                        ),
                    ],
                    ensures: vec![],
                    decreases: None,
                },
            )
            .with_public_roots(["slice_off_by_one"]);
        let neg01_diags = compile_and_verify(&neg01_unit, &CompileOptions::new())
            .expect_err("NEG-01 off-by-one slice must fail");
        assert_eq!(neg01_diags[0].code, ERR_PRECOND_UNMET);

        // NEG-03: Converse trap (`eq_bytes(pkt, b"LAM\x01") == false` does NOT imply `len(pkt) != 4`):
        let bad_converse = FlowProcDecl::plain(
            "reject_eq_converse",
            vec![ProcParam::value("pkt", shared_bytes.clone(), pt(f, 45, 25))],
            PlainType::int(),
            Expr::if_expr(
                Expr::call(
                    "eq_bytes",
                    vec![
                        CallArg::Val(Expr::var("pkt", pt(f, 46, 15))),
                        CallArg::Val(Expr::bytes(b"LAM\x01".to_vec(), pt(f, 46, 20))),
                    ],
                    pt(f, 46, 6),
                ),
                Expr::int(1, pt(f, 47, 5)),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "assert_ne",
                        vec![
                            CallArg::Val(Expr::call(
                                "len_bytes",
                                vec![CallArg::Val(Expr::var("pkt", pt(f, 49, 31)))],
                                pt(f, 49, 21),
                            )),
                            CallArg::Val(Expr::int(4, pt(f, 49, 37))),
                        ],
                        pt(f, 49, 11),
                    ),
                    Expr::int(0, pt(f, 50, 5)),
                    pt(f, 49, 5),
                ),
                pt(f, 46, 3),
            ),
            pt(f, 45, 1),
        );
        let neg03_unit =
            ProgramUnit::from_flow(FlowModule::new(externs, vec![bad_converse]))
                .with_public_roots(["reject_eq_converse"]);
        let neg03_diags = compile_and_verify(&neg03_unit, &CompileOptions::new())
            .expect_err("NEG-03 converse must fail with E-VERIFY-UNPROVEN-ASSERT");
        assert_eq!(neg03_diags[0].code, ERR_UNPROVEN_ASSERT);

        // NEG-04 B: `HostRegistry` rejects shadowing built-in `"slice_bytes"`:
        let mut host = HostRegistry::new();
        let shadow = host
            .register_raw(
                ExternSig::new(
                    "slice_bytes",
                    vec![shared_bytes.clone(), PlainType::int(), PlainType::int()],
                    vec![shared_bytes],
                ),
                HostPurity::Pure,
                |_ctx, args| Ok(vec![args[0].clone()]),
            )
            .expect_err("shadowing slice_bytes must fail");
        assert_eq!(shadow.code, E_FFI_BUILTIN_SHADOW);
    }

    // =========================================================================
    // Spec 010 — Static Reactor Zeno / Stuttering Microstep Bounds (`POS-01`..
    // `POS-04`, `DualWorker` 2-Child Cone Provenance, and `NEG-02`..`NEG-04`)
    // =========================================================================

    #[test]
    fn spec_010_reactor_zeno_bounds_pipeline_pos_and_neg() {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");
        let head_tail = PlainType::tensor(buf.clone(), list_buf.clone());

        // ---------------------------------------------------------------------
        // POS-02: `PacketTokenizer` (External port `pkt_len` resets `rem` cleanly
        // outside `C* = {next_word}`, while `emit_word` strictly decrements `rem`)
        // ---------------------------------------------------------------------
        {
            let f = "packet_tokenizer.lam";
            let mut tok = ReactorDecl::new("PacketTokenizer", pt(f, 1, 1)).with_decreases(
                VarExpr::Term(var("rem")),
                pt(f, 6, 3),
            );
            tok.state = Some(StateDecl::with_init("rem", PlainType::int(), pt(f, 2, 3)));
            tok.inputs
                .push(PortDecl::new("pkt_len", PlainType::int(), pt(f, 3, 3)));
            tok.outputs
                .push(PortDecl::new("word_idx", PlainType::int(), pt(f, 4, 3)));
            tok.actions.push(
                ActionDecl::logical("next_word", PlainType::unit(), pt(f, 5, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            tok.reactions.push(ReactionDecl {
                name: "ingest".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::port(
                    "n_in",
                    PortRef::local("pkt_len"),
                    pt(f, 9, 17),
                )],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("next_word", pt(f, 10, 17))],
                body: ReactionBody::with_state_in(
                    "rem_0",
                    ReactionBlock::switch_cmp(
                        vec![],
                        CmpOp::Gt,
                        LpvmVal::reg("n_in"),
                        LpvmVal::IntLit(0),
                        ReactionBlock::done(vec![
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("n_in"),
                                span: pt(f, 13, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "next_word".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 14, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![ReactionOp::WriteState {
                            val: LpvmVal::IntLit(0),
                            span: pt(f, 16, 7),
                        }]),
                        pt(f, 12, 5),
                    ),
                ),
                span: pt(f, 8, 3),
            });
            tok.reactions.push(ReactionDecl {
                name: "emit_word".into(),
                priority: Priority::Ordered(2),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("next_word", pt(f, 20, 17))],
                sources: vec![],
                effects: vec![EffectBinding::new(PortRef::local("word_idx"), pt(f, 21, 17))],
                actions: vec![ActionCapBinding::new("next_word", pt(f, 22, 17))],
                body: ReactionBody::with_state_in(
                    "rem_0",
                    ReactionBlock::switch_cmp(
                        vec![],
                        CmpOp::Gt,
                        LpvmVal::reg("rem_0"),
                        LpvmVal::IntLit(0),
                        ReactionBlock::done(vec![
                            ReactionOp::SetSharedPort {
                                port: PortRef::local("word_idx"),
                                val: Some(LpvmVal::reg("rem_0")),
                                span: pt(f, 25, 7),
                            },
                            ReactionOp::PrimOp {
                                op: "sub_int".into(),
                                inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                                outputs: vec![TypedReg::new("rem_1", PlainType::int())],
                                span: pt(f, 26, 7),
                            },
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("rem_1"),
                                span: pt(f, 26, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "next_word".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 27, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![]),
                        pt(f, 24, 5),
                    ),
                ),
                span: pt(f, 19, 3),
            });

            let unit = ProgramUnit::from_reactors(ReactorModule::new(vec![tok], "PacketTokenizer"));
            let art = compile_and_verify(&unit, &CompileOptions::new())
                .expect("POS-02 PacketTokenizer must verify Zeno-free");
            assert!(
                art.lpvm
                    .procs
                    .iter()
                    .all(|p| !p.name.starts_with("_zeno_step_")),
                "ephemeral _zeno_step_* procs must never leak into artifact.lpvm"
            );
        }

        // ---------------------------------------------------------------------
        // POS-03: `AdaptiveBackoff` (Dynamic delay register `0` vs `50` split
        // via `SwitchCmp <=(delay_reg, 0)` inside `_zeno_step_AdaptiveBackoff`)
        // ---------------------------------------------------------------------
        {
            let f = "adaptive_backoff.lam";
            let choose_delay = FlowProcDecl::plain(
                "choose_delay",
                vec![ProcParam::value("r", PlainType::int(), pt(f, 1, 19))],
                PlainType::int(),
                Expr::if_expr(
                    Expr::bin_op(
                        BinOp::Lt,
                        Expr::var("r", pt(f, 2, 6)),
                        Expr::int(3, pt(f, 2, 10)),
                        pt(f, 2, 6),
                    ),
                    Expr::int(0, pt(f, 2, 14)),
                    Expr::int(50, pt(f, 2, 24)),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            );

            let mut bo = ReactorDecl::new("AdaptiveBackoff", pt(f, 4, 1)).with_decreases(
                VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("retries".into())),
                pt(f, 7, 3),
            );
            bo.state = Some(StateDecl::with_init("retries", PlainType::int(), pt(f, 5, 3)));
            bo.actions.push(
                ActionDecl::logical("retry", PlainType::unit(), pt(f, 6, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            bo.reactions.push(ReactionDecl {
                name: "attempt".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("retry", pt(f, 10, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("retry", pt(f, 11, 17))],
                body: ReactionBody::with_state_in(
                    "r_0",
                    ReactionBlock::switch_cmp(
                        vec![ReactionOp::CallStepProc {
                            callee: "choose_delay".into(),
                            inputs: vec![LpvmVal::reg("r_0")],
                            outputs: vec![TypedReg::new("d_0", PlainType::int())],
                            span: pt(f, 13, 5),
                        }],
                        CmpOp::Lt,
                        LpvmVal::reg("r_0"),
                        LpvmVal::IntLit(3),
                        ReactionBlock::done(vec![
                            ReactionOp::PrimOp {
                                op: "add_int".into(),
                                inputs: vec![LpvmVal::reg("r_0"), LpvmVal::IntLit(1)],
                                outputs: vec![TypedReg::new("r_1", PlainType::int())],
                                span: pt(f, 15, 7),
                            },
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("r_1"),
                                span: pt(f, 15, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "retry".into(),
                                delay: LpvmVal::reg("d_0"),
                                payload: None,
                                span: pt(f, 16, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![ReactionOp::ScheduleAction {
                            action: "retry".into(),
                            delay: LpvmVal::reg("d_0"),
                            payload: None,
                            span: pt(f, 18, 7),
                        }]),
                        pt(f, 14, 5),
                    ),
                ),
                span: pt(f, 9, 3),
            });

            let unit = ProgramUnit::from_flow(FlowModule::new(vec![], vec![choose_delay]))
                .with_reactors(ReactorModule::new(vec![bo], "AdaptiveBackoff"));
            compile_and_verify(&unit, &CompileOptions::new())
                .expect("POS-03 AdaptiveBackoff dynamic delay must verify Zeno-free");
        }

        // ---------------------------------------------------------------------
        // POS-04: `BatchDrainer` (`decreases len(queue_buf)` over linear `List(Buf)`)
        // ---------------------------------------------------------------------
        {
            let f = "batch_drainer.lam";
            let externs = vec![
                ExternProcDecl::plain(
                    "uncons_buf",
                    vec![ProcParam::value("xs", list_buf.clone(), pt(f, 1, 24))],
                    head_tail,
                    pt(f, 1, 1),
                ),
                ExternProcDecl::plain(
                    "checksum_and_free",
                    vec![ProcParam::value("b", buf.clone(), pt(f, 2, 31))],
                    PlainType::int(),
                    pt(f, 2, 1),
                ),
                ExternProcDecl::plain(
                    "free_buf_list",
                    vec![ProcParam::value("xs", list_buf.clone(), pt(f, 3, 27))],
                    PlainType::unit(),
                    pt(f, 3, 1),
                ),
            ];
            let pop_head = FlowProcDecl::plain(
                "pop_head",
                vec![ProcParam::borrow("xs", list_buf.clone(), pt(f, 4, 15))],
                buf.clone(),
                Expr::let_pair(
                    "h",
                    "t",
                    Expr::call(
                        "uncons_buf",
                        vec![CallArg::Val(Expr::var("xs", pt(f, 5, 29)))],
                        pt(f, 5, 18),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::assign(
                            LensExpr::var("xs", pt(f, 6, 12)),
                            Expr::var("t", pt(f, 6, 19)),
                            pt(f, 6, 12),
                        ),
                        Expr::var("h", pt(f, 7, 5)),
                        pt(f, 6, 5),
                    ),
                    pt(f, 5, 3),
                ),
                pt(f, 4, 1),
            );

            let mut drainer = ReactorDecl::new("BatchDrainer", pt(f, 10, 1)).with_decreases(
                VarExpr::Term(meas("len", "queue_buf")),
                pt(f, 13, 3),
            );
            drainer.state = Some(StateDecl::uninit("queue_buf", list_buf.clone(), pt(f, 11, 3)));
            drainer.actions.push(
                ActionDecl::logical("drain", PlainType::unit(), pt(f, 12, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            drainer.reactions.push(ReactionDecl {
                name: "boot".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::new(PlainType::unit(), list_buf.clone())),
                triggers: vec![TriggerBinding::startup(pt(f, 15, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::new(ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "pack_nil".into(),
                        inputs: vec![],
                        outputs: vec![TypedReg::new("nil_0", list_buf.clone())],
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("nil_0"),
                        span: pt(f, 17, 5),
                    },
                ])),
                span: pt(f, 14, 3),
            });
            drainer.reactions.push(ReactionDecl {
                name: "drain_step".into(),
                priority: Priority::Ordered(2),
                state_flow: Some(FlowType::invariant(list_buf.clone())),
                triggers: vec![TriggerBinding::unit_action("drain", pt(f, 20, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("drain", pt(f, 21, 17))],
                body: ReactionBody::with_state_in(
                    "q_0",
                    ReactionBlock::switch_cmp(
                        vec![ReactionOp::PrimOp {
                            op: "len_list".into(),
                            inputs: vec![LpvmVal::reg("q_0")],
                            outputs: vec![
                                TypedReg::new("n_0", PlainType::int()),
                                TypedReg::new("q_1", list_buf.clone()),
                            ],
                            span: pt(f, 23, 5),
                        }],
                        CmpOp::Gt,
                        LpvmVal::reg("n_0"),
                        LpvmVal::IntLit(0),
                        ReactionBlock::done(vec![
                            ReactionOp::CallStepProc {
                                callee: "pop_head".into(),
                                inputs: vec![LpvmVal::reg("q_1")],
                                outputs: vec![
                                    TypedReg::new("pkt_0", buf.clone()),
                                    TypedReg::new("q_2", list_buf.clone()),
                                ],
                                span: pt(f, 25, 7),
                            },
                            ReactionOp::PrimOp {
                                op: "checksum_and_free".into(),
                                inputs: vec![LpvmVal::reg("pkt_0")],
                                outputs: vec![TypedReg::new("c_0", PlainType::int())],
                                span: pt(f, 26, 7),
                            },
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("q_2"),
                                span: pt(f, 27, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "drain".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 28, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![ReactionOp::WriteState {
                            val: LpvmVal::reg("q_1"),
                            span: pt(f, 30, 7),
                        }]),
                        pt(f, 24, 5),
                    ),
                ),
                span: pt(f, 19, 3),
            });
            drainer.reactions.push(ReactionDecl {
                name: "teardown".into(),
                priority: Priority::Ordered(3),
                state_flow: Some(FlowType::new(list_buf, PlainType::unit())),
                triggers: vec![TriggerBinding::shutdown(pt(f, 33, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::with_state_in(
                    "q_end",
                    ReactionBlock::done(vec![ReactionOp::PrimOp {
                        op: "free_buf_list".into(),
                        inputs: vec![LpvmVal::reg("q_end")],
                        outputs: vec![],
                        span: pt(f, 34, 5),
                    }]),
                ),
                span: pt(f, 32, 3),
            });

            let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![pop_head]))
                .with_contract(
                    "pop_head",
                    ProcContracts {
                        requires: vec![atom(CmpOp::Le, cst(1), meas("len", "xs"))],
                        ensures: vec![atom(
                            CmpOp::Eq,
                            meas("len", "xs"),
                            LinTerm::MeasureOffset {
                                measure: "len".into(),
                                reg: "xs_out".into(),
                                offset: 1,
                            },
                        )],
                        decreases: None,
                    },
                )
                .with_reactors(ReactorModule::new(vec![drainer], "BatchDrainer"));
            compile_and_verify(&unit, &CompileOptions::new())
                .expect("POS-04 BatchDrainer with linear `decreases len(queue_buf)` must verify");
        }

        // ---------------------------------------------------------------------
        // Multi-Child Independent SCC Cones: `DualWorker` (`w1 = Worker`, `w2 = Worker`)
        // Verifies `cone_actq_regs` linear provenance separates `w1.retry` from `w2.retry`!
        // ---------------------------------------------------------------------
        {
            let f = "dual_worker.lam";
            let mut w = ReactorDecl::new("Worker", pt(f, 1, 1)).with_decreases(
                VarExpr::Diff(PosTerm::Const(2), PosTerm::Var("attempts".into())),
                pt(f, 4, 3),
            );
            w.state = Some(StateDecl::with_init("attempts", PlainType::int(), pt(f, 2, 3)));
            w.actions.push(
                ActionDecl::logical("retry", PlainType::unit(), pt(f, 3, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            w.reactions.push(ReactionDecl {
                name: "step".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("retry", pt(f, 6, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("retry", pt(f, 7, 17))],
                body: ReactionBody::with_state_in(
                    "a_0",
                    ReactionBlock::switch_cmp(
                        vec![],
                        CmpOp::Lt,
                        LpvmVal::reg("a_0"),
                        LpvmVal::IntLit(2),
                        ReactionBlock::done(vec![
                            ReactionOp::PrimOp {
                                op: "add_int".into(),
                                inputs: vec![LpvmVal::reg("a_0"), LpvmVal::IntLit(1)],
                                outputs: vec![TypedReg::new("a_1", PlainType::int())],
                                span: pt(f, 9, 7),
                            },
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("a_1"),
                                span: pt(f, 9, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "retry".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 10, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![]),
                        pt(f, 8, 5),
                    ),
                ),
                span: pt(f, 5, 3),
            });

            let mut dual = ReactorDecl::new("DualWorker", pt(f, 13, 1));
            dual.children.push(ChildDecl::new("w1", "Worker", pt(f, 14, 3)));
            dual.children.push(ChildDecl::new("w2", "Worker", pt(f, 15, 3)));

            let unit =
                ProgramUnit::from_reactors(ReactorModule::new(vec![w, dual], "DualWorker"));
            compile_and_verify(&unit, &CompileOptions::new())
                .expect("DualWorker with two independent Worker SCCs must verify Zeno-free");
        }

        // ---------------------------------------------------------------------
        // NEG-02 (`(Zeno-Strict)`), NEG-03 (`(Zeno-Bounded)`), & NEG-04 (`(Zeno-NonIncrease)`)
        // ---------------------------------------------------------------------
        {
            let f = "zeno_neg_suite.lam";

            // NEG-02: ForgotBump (`attempts := attempts` while scheduling `retry` with delay 0)
            let mut forgot = ReactorDecl::new("ForgotBump", pt(f, 1, 1)).with_decreases(
                VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts".into())),
                pt(f, 4, 3),
            );
            forgot.state = Some(StateDecl::with_init("attempts", PlainType::int(), pt(f, 2, 3)));
            forgot.actions.push(
                ActionDecl::logical("retry", PlainType::unit(), pt(f, 3, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            forgot.reactions.push(ReactionDecl {
                name: "step".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("retry", pt(f, 6, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("retry", pt(f, 7, 17))],
                body: ReactionBody::with_state_in(
                    "a_0",
                    ReactionBlock::switch_cmp(
                        vec![],
                        CmpOp::Ge,
                        LpvmVal::reg("a_0"),
                        LpvmVal::IntLit(3),
                        ReactionBlock::done(vec![]),
                        ReactionBlock::done(vec![
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("a_0"),
                                span: pt(f, 10, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "retry".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 11, 7),
                            },
                        ]),
                        pt(f, 8, 5),
                    ),
                ),
                span: pt(f, 5, 3),
            });
            let d2 = compile_and_verify(
                &ProgramUnit::from_reactors(ReactorModule::new(vec![forgot], "ForgotBump")),
                &CompileOptions::new(),
            )
            .expect_err("NEG-02 ForgotBump must fail Zeno-Strict");
            assert_eq!(d2[0].code, ERR_ZENO_MICROSTEP);
            assert!(d2[0].violation.contains("(Zeno-Strict)"));

            // NEG-03: UnboundedCountdown (`rem := rem - 1` without `rem > 0` guard)
            let mut unb = ReactorDecl::new("UnboundedCountdown", pt(f, 20, 1))
                .with_decreases(VarExpr::Term(var("rem")), pt(f, 23, 3));
            unb.state = Some(StateDecl::with_init("rem", PlainType::int(), pt(f, 21, 3)));
            unb.actions.push(
                ActionDecl::logical("tick", PlainType::unit(), pt(f, 22, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            unb.reactions.push(ReactionDecl {
                name: "step".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("tick", pt(f, 25, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("tick", pt(f, 26, 17))],
                body: ReactionBody::with_state_in(
                    "rem_0",
                    ReactionBlock::done(vec![
                        ReactionOp::PrimOp {
                            op: "sub_int".into(),
                            inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("rem_1", PlainType::int())],
                            span: pt(f, 27, 5),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("rem_1"),
                            span: pt(f, 27, 5),
                        },
                        ReactionOp::ScheduleAction {
                            action: "tick".into(),
                            delay: LpvmVal::IntLit(0),
                            payload: None,
                            span: pt(f, 28, 5),
                        },
                    ]),
                ),
                span: pt(f, 24, 3),
            });
            let d3 = compile_and_verify(
                &ProgramUnit::from_reactors(ReactorModule::new(vec![unb], "UnboundedCountdown")),
                &CompileOptions::new(),
            )
            .expect_err("NEG-03 UnboundedCountdown must fail Zeno-Bounded");
            assert_eq!(d3[0].code, ERR_ZENO_MICROSTEP);
            assert!(d3[0].violation.contains("(Zeno-Bounded)"));

            // NEG-04: MultiSchedReset (double `Defer` schedule on `rem > 0`, refuel `rem := 1` on `else`)
            let mut sneak = ReactorDecl::new("MultiSchedReset", pt(f, 35, 1))
                .with_decreases(VarExpr::Term(var("rem")), pt(f, 38, 3));
            sneak.state = Some(StateDecl::with_init("rem", PlainType::int(), pt(f, 36, 3)));
            sneak.actions.push(
                ActionDecl::logical("w", PlainType::unit(), pt(f, 37, 3))
                    .with_min_delay(0)
                    .with_min_spacing(0)
                    .with_policy(SpacingPolicy::Defer),
            );
            sneak.reactions.push(ReactionDecl {
                name: "step".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(PlainType::int())),
                triggers: vec![TriggerBinding::unit_action("w", pt(f, 40, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![ActionCapBinding::new("w", pt(f, 41, 17))],
                body: ReactionBody::with_state_in(
                    "rem_0",
                    ReactionBlock::switch_cmp(
                        vec![],
                        CmpOp::Gt,
                        LpvmVal::reg("rem_0"),
                        LpvmVal::IntLit(0),
                        ReactionBlock::done(vec![
                            ReactionOp::PrimOp {
                                op: "sub_int".into(),
                                inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                                outputs: vec![TypedReg::new("rem_1", PlainType::int())],
                                span: pt(f, 43, 7),
                            },
                            ReactionOp::WriteState {
                                val: LpvmVal::reg("rem_1"),
                                span: pt(f, 43, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "w".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 44, 7),
                            },
                            ReactionOp::ScheduleAction {
                                action: "w".into(),
                                delay: LpvmVal::IntLit(0),
                                payload: None,
                                span: pt(f, 45, 7),
                            },
                        ]),
                        ReactionBlock::done(vec![ReactionOp::WriteState {
                            val: LpvmVal::IntLit(1),
                            span: pt(f, 47, 7),
                        }]),
                        pt(f, 42, 5),
                    ),
                ),
                span: pt(f, 39, 3),
            });
            let d4 = compile_and_verify(
                &ProgramUnit::from_reactors(ReactorModule::new(vec![sneak], "MultiSchedReset")),
                &CompileOptions::new(),
            )
            .expect_err("NEG-04 MultiSchedReset must fail Zeno-NonIncrease");
            assert_eq!(d4[0].code, ERR_ZENO_MICROSTEP);
            assert!(d4[0].violation.contains("(Zeno-NonIncrease)"));
        }
    }

    // =========================================================================
    // Specification 011 (`C-032`): Fixed-Width `i64` Overflow Verification &
    // Post-DCE `OverflowSafeSet` Projection in `laminar-pipeline`
    // =========================================================================

    #[test]
    fn spec_011_fixed_width_overflow_pos_01_through_04_and_goal_coord_stability() {
        let f = "spec011_pos.lam";
        let buf = PlainType::resource("Buf");
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));

        // POS-01: `clamped_step` (`assert` erasure + `len_buf` DCE collapse + GoalCoord shift)
        {
            let externs = vec![
                ExternProcDecl::plain(
                    "len_buf",
                    vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 21))],
                    PlainType::int(),
                    pt(f, 1, 1),
                ),
                ExternProcDecl::plain(
                    "assert_lt",
                    vec![
                        ProcParam::value("a", PlainType::int(), pt(f, 2, 23)),
                        ProcParam::value("b", PlainType::int(), pt(f, 2, 31)),
                    ],
                    PlainType::unit(),
                    pt(f, 2, 1),
                ),
            ];
            let clamped_step = FlowProcDecl::plain(
                "clamped_step",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 4, 19)),
                    ProcParam::value("x", PlainType::int(), pt(f, 4, 34)),
                    ProcParam::value("delta", PlainType::int(), pt(f, 4, 42)),
                ],
                PlainType::int(),
                Expr::let_in(
                    "n",
                    Expr::call(
                        "len_buf",
                        vec![CallArg::Lens(LensExpr::var("b", pt(f, 5, 19)))],
                        pt(f, 5, 11),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "assert_lt",
                            vec![
                                CallArg::Val(Expr::int(0, pt(f, 6, 13))),
                                CallArg::Val(Expr::var("n", pt(f, 6, 16))),
                            ],
                            pt(f, 6, 3),
                        ),
                        Expr::if_expr(
                            Expr::bin_op(
                                BinOp::Le,
                                Expr::var("x", pt(f, 7, 6)),
                                Expr::int(i64::MAX - 100, pt(f, 7, 11)),
                                pt(f, 7, 6),
                            ),
                            Expr::bin_op(
                                BinOp::Add,
                                Expr::var("x", pt(f, 8, 5)),
                                Expr::var("delta", pt(f, 8, 9)),
                                pt(f, 8, 5),
                            ),
                            Expr::bin_op(
                                BinOp::Sub,
                                Expr::var("x", pt(f, 10, 5)),
                                Expr::var("delta", pt(f, 10, 9)),
                                pt(f, 10, 5),
                            ),
                            pt(f, 7, 3),
                        ),
                        pt(f, 6, 3),
                    ),
                    pt(f, 5, 3),
                ),
                pt(f, 4, 1),
            );
            let unit = ProgramUnit::from_flow(FlowModule {
                externs,
                procs: vec![clamped_step],
            })
            .with_contract(
                "clamped_step",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(1), meas("len", "b")),
                        atom(CmpOp::Le, cst(0), var("delta")),
                        atom(CmpOp::Le, var("delta"), cst(100)),
                    ],
                    ensures: vec![],
                    decreases: None,
                },
            );

            let expected: OverflowSafeSet = [
                ("clamped_step".to_string(), vec![false], 0usize),
                ("clamped_step".to_string(), vec![true], 0usize),
            ]
            .into_iter()
            .collect();

            for opts in [
                CompileOptions::new(),
                CompileOptions::with_strict_i64(),
                CompileOptions::new().with_overflow_policy(OverflowPolicy::StrictI64),
            ] {
                let art = compile_and_verify(&unit, &opts)
                    .expect("POS-01 clamped_step must compile cleanly");
                assert_eq!(art.overflow_policy, opts.overflow_policy);
                assert!(!body_contains_assert(&art.lpvm.procs[0].body));
                assert!(!body_contains_op(&art.lpvm.procs[0].body, "len_buf"));
                assert_eq!(art.overflow_safe, expected);
            }

            let unverified = compile_and_verify(&unit, &CompileOptions::without_horn_verify())
                .expect("without_horn_verify must succeed");
            assert!(unverified.overflow_safe.is_empty());
        }

        // POS-03: `payload_bit_len` + `tile_area`
        {
            let externs = vec![ExternProcDecl::plain(
                "len_bytes",
                vec![ProcParam::value("s", bytes_ty.clone(), pt(f, 1, 23))],
                PlainType::int(),
                pt(f, 1, 1),
            )];
            let payload_bit_len = FlowProcDecl::plain(
                "payload_bit_len",
                vec![ProcParam::value("pkt", bytes_ty.clone(), pt(f, 4, 22))],
                PlainType::int(),
                Expr::let_in(
                    "body_bytes",
                    Expr::bin_op(
                        BinOp::Sub,
                        Expr::call(
                            "len_bytes",
                            vec![CallArg::Val(Expr::var("pkt", pt(f, 5, 30)))],
                            pt(f, 5, 20),
                        ),
                        Expr::int(4, pt(f, 5, 37)),
                        pt(f, 5, 20),
                    ),
                    Expr::bin_op(
                        BinOp::Mul,
                        Expr::var("body_bytes", pt(f, 6, 3)),
                        Expr::int(8, pt(f, 6, 16)),
                        pt(f, 6, 3),
                    ),
                    pt(f, 5, 3),
                ),
                pt(f, 4, 1),
            );
            let tile_area = FlowProcDecl::plain(
                "tile_area",
                vec![
                    ProcParam::value("w", PlainType::int(), pt(f, 10, 16)),
                    ProcParam::value("h", PlainType::int(), pt(f, 10, 24)),
                ],
                PlainType::int(),
                Expr::bin_op(
                    BinOp::Mul,
                    Expr::var("w", pt(f, 11, 3)),
                    Expr::var("h", pt(f, 11, 7)),
                    pt(f, 11, 3),
                ),
                pt(f, 10, 1),
            );

            let unit = ProgramUnit::from_flow(FlowModule {
                externs,
                procs: vec![payload_bit_len, tile_area],
            })
            .with_contract(
                "payload_bit_len",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(4), meas("len", "pkt")),
                        atom(CmpOp::Le, meas("len", "pkt"), cst(65535)),
                    ],
                    ensures: vec![
                        atom(CmpOp::Le, cst(0), var("result")),
                        atom(CmpOp::Le, var("result"), cst(524248)),
                    ],
                    decreases: None,
                },
            )
            .with_contract(
                "tile_area",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("w")),
                        atom(CmpOp::Le, var("w"), cst(4096)),
                        atom(CmpOp::Le, cst(0), var("h")),
                        atom(CmpOp::Le, var("h"), cst(4096)),
                    ],
                    ensures: vec![
                        atom(CmpOp::Le, cst(0), var("result")),
                        atom(CmpOp::Le, var("result"), cst(16777216)),
                    ],
                    decreases: None,
                },
            );

            let art = compile_and_verify(&unit, &CompileOptions::with_strict_i64())
                .expect("POS-03 must verify under StrictI64");
            let expected: OverflowSafeSet = [
                ("payload_bit_len".to_string(), vec![], 1usize),
                ("payload_bit_len".to_string(), vec![], 2usize),
                ("tile_area".to_string(), vec![], 0usize),
            ]
            .into_iter()
            .collect();
            assert_eq!(art.overflow_safe, expected);

            let (outs, _) = run_proc(
                &art,
                "tile_area",
                vec![RtVal::Int(1920), RtVal::Int(1080)],
                DEFAULT_STEP_BUDGET,
            )
            .expect("tile_area execution");
            assert_eq!(outs, vec![RtVal::Int(2_073_600)]);
        }

        // POS-04: `accumulate_clamped` (selective fast-path elision under AllowMathematical)
        {
            let accumulate_clamped = FlowProcDecl::plain(
                "accumulate_clamped",
                vec![
                    ProcParam::value("acc", PlainType::int(), pt(f, 1, 25)),
                    ProcParam::value("sample", PlainType::int(), pt(f, 1, 35)),
                ],
                PlainType::int(),
                Expr::let_in(
                    "clamped",
                    Expr::if_expr(
                        Expr::bin_op(
                            BinOp::Lt,
                            Expr::var("sample", pt(f, 2, 20)),
                            Expr::int(0, pt(f, 2, 29)),
                            pt(f, 2, 20),
                        ),
                        Expr::int(0, pt(f, 3, 5)),
                        Expr::if_expr(
                            Expr::bin_op(
                                BinOp::Gt,
                                Expr::var("sample", pt(f, 4, 14)),
                                Expr::int(1000, pt(f, 4, 23)),
                                pt(f, 4, 14),
                            ),
                            Expr::int(1000, pt(f, 5, 5)),
                            Expr::var("sample", pt(f, 7, 5)),
                            pt(f, 4, 11),
                        ),
                        pt(f, 2, 17),
                    ),
                    Expr::let_in(
                        "scaled",
                        Expr::bin_op(
                            BinOp::Mul,
                            Expr::var("clamped", pt(f, 9, 16)),
                            Expr::int(10, pt(f, 9, 26)),
                            pt(f, 9, 16),
                        ),
                        Expr::bin_op(
                            BinOp::Add,
                            Expr::var("acc", pt(f, 10, 3)),
                            Expr::var("scaled", pt(f, 10, 9)),
                            pt(f, 10, 3),
                        ),
                        pt(f, 9, 3),
                    ),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            );
            let unit = ProgramUnit::from_flow(FlowModule {
                externs: vec![],
                procs: vec![accumulate_clamped],
            });
            let art_math = compile_and_verify(&unit, &CompileOptions::new())
                .expect("POS-04 must verify under default AllowMathematical");
            let mul_coord: GoalCoord = ("accumulate_clamped".to_string(), vec![], 1);
            let add_coord: GoalCoord = ("accumulate_clamped".to_string(), vec![], 2);
            assert!(
                art_math.overflow_safe.contains(&mul_coord),
                "expected mul_int at {mul_coord:?} in overflow_safe, got: {:?}",
                art_math.overflow_safe
            );
            assert!(
                !art_math.overflow_safe.contains(&add_coord),
                "add_int at {add_coord:?} must NOT be in overflow_safe"
            );

            let err_strict = compile_and_verify(&unit, &CompileOptions::with_strict_i64())
                .expect_err("POS-04 must reject unbounded acc + scaled under StrictI64");
            assert_eq!(err_strict[0].code, ERR_INT_OVERFLOW);
        }
    }

    #[test]
    fn spec_011_fixed_width_overflow_neg_01_through_04_and_diagnostics() {
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));

        // NEG-01: `tlv_slice_unchecked_sum` + repaired subtraction variant
        {
            let f = "tlv_overflow.lam";
            let externs = vec![
                ExternProcDecl::plain(
                    "len_bytes",
                    vec![ProcParam::value("s", bytes_ty.clone(), pt(f, 1, 23))],
                    PlainType::int(),
                    pt(f, 1, 1),
                ),
                ExternProcDecl::plain(
                    "slice_bytes",
                    vec![
                        ProcParam::value("s", bytes_ty.clone(), pt(f, 2, 25)),
                        ProcParam::value("off", PlainType::int(), pt(f, 2, 36)),
                        ProcParam::value("n", PlainType::int(), pt(f, 2, 46)),
                    ],
                    bytes_ty.clone(),
                    pt(f, 2, 1),
                ),
            ];
            let bad_proc = FlowProcDecl::plain(
                "tlv_slice_unchecked_sum",
                vec![
                    ProcParam::value("frame", bytes_ty.clone(), pt(f, 5, 30)),
                    ProcParam::value("off", PlainType::int(), pt(f, 5, 45)),
                    ProcParam::value("pay_len", PlainType::int(), pt(f, 5, 55)),
                ],
                bytes_ty.clone(),
                Expr::let_in(
                    "end",
                    Expr::bin_op(
                        BinOp::Add,
                        Expr::var("off", pt(f, 6, 13)),
                        Expr::var("pay_len", pt(f, 6, 19)),
                        pt(f, 6, 13),
                    ),
                    Expr::if_expr(
                        Expr::bin_op(
                            BinOp::Le,
                            Expr::var("end", pt(f, 7, 6)),
                            Expr::call(
                                "len_bytes",
                                vec![CallArg::Val(Expr::var("frame", pt(f, 7, 23)))],
                                pt(f, 7, 13),
                            ),
                            pt(f, 7, 6),
                        ),
                        Expr::call(
                            "slice_bytes",
                            vec![
                                CallArg::Val(Expr::var("frame", pt(f, 8, 17))),
                                CallArg::Val(Expr::var("off", pt(f, 8, 24))),
                                CallArg::Val(Expr::var("pay_len", pt(f, 8, 29))),
                            ],
                            pt(f, 8, 5),
                        ),
                        Expr::bytes(vec![], pt(f, 10, 5)),
                        pt(f, 7, 3),
                    ),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 1),
            );
            let bad_unit = ProgramUnit::from_flow(FlowModule {
                externs: externs.clone(),
                procs: vec![bad_proc],
            })
            .with_contract(
                "tlv_slice_unchecked_sum",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("off")),
                        atom(CmpOp::Le, cst(1), var("pay_len")),
                    ],
                    ensures: vec![],
                    decreases: None,
                },
            );

            compile_and_verify(&bad_unit, &CompileOptions::new())
                .expect("NEG-01 must still verify under default AllowMathematical");
            let diags = compile_and_verify(&bad_unit, &CompileOptions::with_strict_i64())
                .expect_err("NEG-01 must fail under StrictI64");
            assert_eq!(diags[0].code, ERR_INT_OVERFLOW);
            let text = render_diagnostics(&diags, DiagnosticFormat::Text);
            assert!(text.contains("FAIL [E-VERIFY-INT-OVERFLOW] tlv_overflow.lam:5:1"));
            assert!(text.contains("off_0 = 1, pay_len_0 = 9223372036854775807, len(frame_0) = 0"));
            assert!(text.contains("1 + 9223372036854775807 = 9223372036854775808"));
            let jsonl = render_diagnostics(&diags, DiagnosticFormat::JsonLines);
            assert!(jsonl.contains("\"code\":\"E-VERIFY-INT-OVERFLOW\""));

            // Repaired subtraction check passes StrictI64 cleanly!
            let good_proc = FlowProcDecl::plain(
                "tlv_slice_safe_sub",
                vec![
                    ProcParam::value("frame", bytes_ty.clone(), pt(f, 15, 25)),
                    ProcParam::value("off", PlainType::int(), pt(f, 15, 40)),
                    ProcParam::value("pay_len", PlainType::int(), pt(f, 15, 50)),
                ],
                bytes_ty.clone(),
                Expr::let_in(
                    "total",
                    Expr::call(
                        "len_bytes",
                        vec![CallArg::Val(Expr::var("frame", pt(f, 16, 25)))],
                        pt(f, 16, 15),
                    ),
                    Expr::if_expr(
                        Expr::bin_op(
                            BinOp::Le,
                            Expr::var("off", pt(f, 17, 6)),
                            Expr::var("total", pt(f, 17, 13)),
                            pt(f, 17, 6),
                        ),
                        Expr::let_in(
                            "rem",
                            Expr::bin_op(
                                BinOp::Sub,
                                Expr::var("total", pt(f, 18, 15)),
                                Expr::var("off", pt(f, 18, 23)),
                                pt(f, 18, 15),
                            ),
                            Expr::if_expr(
                                Expr::bin_op(
                                    BinOp::Le,
                                    Expr::var("pay_len", pt(f, 19, 8)),
                                    Expr::var("rem", pt(f, 19, 19)),
                                    pt(f, 19, 8),
                                ),
                                Expr::call(
                                    "slice_bytes",
                                    vec![
                                        CallArg::Val(Expr::var("frame", pt(f, 20, 19))),
                                        CallArg::Val(Expr::var("off", pt(f, 20, 26))),
                                        CallArg::Val(Expr::var("pay_len", pt(f, 20, 31))),
                                    ],
                                    pt(f, 20, 7),
                                ),
                                Expr::bytes(vec![], pt(f, 22, 7)),
                                pt(f, 19, 5),
                            ),
                            pt(f, 18, 5),
                        ),
                        Expr::bytes(vec![], pt(f, 25, 5)),
                        pt(f, 17, 3),
                    ),
                    pt(f, 16, 3),
                ),
                pt(f, 15, 1),
            );
            let good_unit = ProgramUnit::from_flow(FlowModule {
                externs,
                procs: vec![good_proc],
            })
            .with_contract(
                "tlv_slice_safe_sub",
                ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("off")),
                        atom(CmpOp::Le, cst(1), var("pay_len")),
                    ],
                    ensures: vec![],
                    decreases: None,
                },
            );
            let good_art = compile_and_verify(&good_unit, &CompileOptions::with_strict_i64())
                .expect("repaired subtraction TLV slicer must pass StrictI64");
            assert!(good_art
                .overflow_safe
                .contains(&("tlv_slice_safe_sub".to_string(), vec![true], 0)));
        }

        // NEG-03 + NEG-04: div_int precedence and page_byte_offset
        {
            let f = "neg03_04.lam";
            let unguarded_quot = FlowProcDecl::plain(
                "unguarded_quot",
                vec![
                    ProcParam::value("x", PlainType::int(), pt(f, 1, 21)),
                    ProcParam::value("d", PlainType::int(), pt(f, 1, 29)),
                ],
                PlainType::int(),
                Expr::call(
                    "div_int",
                    vec![
                        CallArg::Val(Expr::var("x", pt(f, 2, 11))),
                        CallArg::Val(Expr::var("d", pt(f, 2, 14))),
                    ],
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            );
            let div_ext = ExternProcDecl::plain(
                "div_int",
                vec![
                    ProcParam::value("x", PlainType::int(), pt(f, 1, 1)),
                    ProcParam::value("d", PlainType::int(), pt(f, 1, 1)),
                ],
                PlainType::int(),
                pt(f, 1, 1),
            );
            let d3a = compile_and_verify(
                &ProgramUnit::from_flow(FlowModule {
                    externs: vec![div_ext.clone()],
                    procs: vec![unguarded_quot],
                }),
                &CompileOptions::with_strict_i64(),
            )
            .expect_err("NEG-03A must emit E-VERIFY-DIV-BY-ZERO");
            assert_eq!(d3a.len(), 1);
            assert_eq!(d3a[0].code, ERR_DIV_BY_ZERO);

            let div_nonzero_only = FlowProcDecl::plain(
                "div_nonzero_only",
                vec![
                    ProcParam::value("x", PlainType::int(), pt(f, 5, 23)),
                    ProcParam::value("d", PlainType::int(), pt(f, 5, 31)),
                ],
                PlainType::int(),
                Expr::if_expr(
                    Expr::bin_op(
                        BinOp::Ne,
                        Expr::var("d", pt(f, 6, 6)),
                        Expr::int(0, pt(f, 6, 11)),
                        pt(f, 6, 6),
                    ),
                    Expr::call(
                        "div_int",
                        vec![
                            CallArg::Val(Expr::var("x", pt(f, 7, 13))),
                            CallArg::Val(Expr::var("d", pt(f, 7, 16))),
                        ],
                        pt(f, 7, 5),
                    ),
                    Expr::int(0, pt(f, 9, 5)),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 1),
            );
            let d3b = compile_and_verify(
                &ProgramUnit::from_flow(FlowModule {
                    externs: vec![div_ext],
                    procs: vec![div_nonzero_only],
                }),
                &CompileOptions::with_strict_i64(),
            )
            .expect_err("NEG-03B must emit E-VERIFY-INT-OVERFLOW at (i64::MIN, -1)");
            assert_eq!(d3b.len(), 1);
            assert_eq!(d3b[0].code, ERR_INT_OVERFLOW);
            assert!(d3b[0]
                .violation
                .contains("x_0 = -9223372036854775808, d_0 = -1"));

            let page_byte_offset = FlowProcDecl::plain(
                "page_byte_offset",
                vec![ProcParam::value("page_idx", PlainType::int(), pt(f, 12, 23))],
                PlainType::int(),
                Expr::bin_op(
                    BinOp::Mul,
                    Expr::var("page_idx", pt(f, 13, 3)),
                    Expr::int(65536, pt(f, 13, 14)),
                    pt(f, 13, 3),
                ),
                pt(f, 12, 1),
            );
            let d4 = compile_and_verify(
                &ProgramUnit::from_flow(FlowModule {
                    externs: vec![],
                    procs: vec![page_byte_offset],
                })
                .with_contract(
                    "page_byte_offset",
                    ProcContracts {
                        requires: vec![atom(CmpOp::Le, cst(0), var("page_idx"))],
                        ensures: vec![],
                        decreases: None,
                    },
                ),
                &CompileOptions::with_strict_i64(),
            )
            .expect_err("NEG-04 must emit E-VERIFY-INT-OVERFLOW at page_idx_0 = 140737488355328");
            assert_eq!(d4.len(), 1);
            assert_eq!(d4[0].code, ERR_INT_OVERFLOW);
            assert!(d4[0]
                .violation
                .contains("140737488355328 * 65536 = 9223372036854775808"));
        }
    }

    // ========================================================================
    // C-038 / Specification 013: Multi-Worker Parallel Reactor Scheduler Tests
    // ========================================================================

    fn assert_semantic_trace_eq(lhs: &crate::ReactorSimTrace, rhs: &crate::ReactorSimTrace) {
        assert_eq!(lhs.final_state, rhs.final_state, "final_state mismatch");
        assert_eq!(lhs.steps.len(), rhs.steps.len(), "step count mismatch");
        for (i, (a, b)) in lhs.steps.iter().zip(&rhs.steps).enumerate() {
            assert_eq!(a.tag, b.tag, "tag mismatch at step {i}");
            assert_eq!(a.state_after, b.state_after, "state_after mismatch at step {i}");
            assert_eq!(a.root_outputs, b.root_outputs, "root_outputs mismatch at step {i}");
            assert_eq!(
                a.exec_trace.live_bufs, b.exec_trace.live_bufs,
                "live_bufs mismatch at step {i}"
            );
            assert_eq!(
                a.exec_trace.frozen_bufs, b.exec_trace.frozen_bufs,
                "frozen_bufs mismatch at step {i}"
            );
            assert_eq!(
                a.exec_trace.freed_bufs, b.exec_trace.freed_bufs,
                "freed_bufs mismatch at step {i}"
            );
            assert_eq!(
                a.exec_trace.live_handles, b.exec_trace.live_handles,
                "live_handles mismatch at step {i}"
            );
            assert_eq!(
                a.exec_trace.closed_handles, b.exec_trace.closed_handles,
                "closed_handles mismatch at step {i}"
            );
        }
    }

    #[test]
    fn test_parallel_pos01_diamond_bytes_multicast_trace_equivalence() {
        let f = "multicast_router.lam";
        let int_ty = PlainType::int();
        let buf_ty = PlainType::resource("Buf");
        let bytes_ty = laminar_lpvm::frozen_bytes_type();

        let mut framer = ReactorDecl::new("Framer", pt(f, 1, 1));
        framer.outputs.push(PortDecl::new("frame", bytes_ty.clone(), pt(f, 2, 3)));
        framer.reactions.push(ReactionDecl {
            name: "emit".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::startup(pt(f, 3, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("frame"), pt(f, 3, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(7)],
                    outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                    span: pt(f, 4, 5),
                },
                ReactionOp::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(42)],
                    outputs: vec![TypedReg::new("b_1", buf_ty)],
                    span: pt(f, 5, 5),
                },
                ReactionOp::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("s_0", bytes_ty.clone())],
                    span: pt(f, 6, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("frame"),
                    val: Some(LpvmVal::reg("s_0")),
                    span: pt(f, 7, 5),
                },
            ])),
            span: pt(f, 3, 3),
        });

        let mut slow = ReactorDecl::new("SlowAux", pt(f, 10, 1));
        slow.state = Some(StateDecl::with_init("ticks", int_ty.clone(), pt(f, 11, 3)));
        slow.outputs.push(PortDecl::new("aux_out", int_ty.clone(), pt(f, 12, 3)));
        slow.reactions.push(ReactionDecl {
            name: "work".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 13, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("aux_out"), pt(f, 13, 25))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "ticks_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("ticks_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("ticks_1", int_ty.clone())],
                        span: pt(f, 14, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("ticks_1"),
                        span: pt(f, 14, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("aux_out"),
                        val: Some(LpvmVal::reg("ticks_1")),
                        span: pt(f, 15, 5),
                    },
                ]),
            ),
            span: pt(f, 13, 3),
        });

        let mut hasher = ReactorDecl::new("Hasher", pt(f, 18, 1));
        hasher.inputs.push(PortDecl::new("inp", bytes_ty.clone(), pt(f, 19, 3)));
        hasher.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 20, 3)));
        hasher.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::port("p", PortRef::local("inp"), pt(f, 21, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 21, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("p")],
                    outputs: vec![TypedReg::new("n", int_ty.clone())],
                    span: pt(f, 22, 5),
                },
                ReactionOp::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(10)],
                    outputs: vec![TypedReg::new("res", int_ty.clone())],
                    span: pt(f, 23, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("out"),
                    val: Some(LpvmVal::reg("res")),
                    span: pt(f, 24, 5),
                },
            ])),
            span: pt(f, 21, 3),
        });

        let mut metrics = ReactorDecl::new("Metrics", pt(f, 27, 1));
        metrics.inputs.push(PortDecl::new("inp", bytes_ty, pt(f, 28, 3)));
        metrics.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 29, 3)));
        metrics.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::port("p", PortRef::local("inp"), pt(f, 30, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 30, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("p")],
                    outputs: vec![TypedReg::new("n", int_ty.clone())],
                    span: pt(f, 31, 5),
                },
                ReactionOp::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(100)],
                    outputs: vec![TypedReg::new("res", int_ty.clone())],
                    span: pt(f, 32, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("out"),
                    val: Some(LpvmVal::reg("res")),
                    span: pt(f, 33, 5),
                },
            ])),
            span: pt(f, 30, 3),
        });

        let mut agg = ReactorDecl::new("Aggregator", pt(f, 36, 1));
        agg.state = Some(StateDecl::with_init("total", int_ty.clone(), pt(f, 37, 3)));
        agg.inputs.push(PortDecl::new("a", int_ty.clone(), pt(f, 38, 3)));
        agg.inputs.push(PortDecl::new("b", int_ty.clone(), pt(f, 39, 3)));
        agg.outputs.push(PortDecl::new("sum", int_ty.clone(), pt(f, 40, 3)));
        let maybe_int = laminar_reactor::maybe_type(&int_ty);
        // Unpack `xa` and `xb` (`1 ⊕ Int`) cleanly with `switch_cmp`.
        let inner_b_absent = ReactionBlock::done(vec![
            ReactionOp::UnpackInl {
                sum_in: "xb_1".into(),
                out: None,
                span: pt(f, 44, 5),
            },
            ReactionOp::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("total_0"), LpvmVal::reg("va")],
                outputs: vec![TypedReg::new("total_1", int_ty.clone())],
                span: pt(f, 45, 5),
            },
            ReactionOp::WriteState {
                val: LpvmVal::reg("total_1"),
                span: pt(f, 45, 5),
            },
            ReactionOp::SetSharedPort {
                port: PortRef::local("sum"),
                val: Some(LpvmVal::reg("total_1")),
                span: pt(f, 46, 5),
            },
        ]);
        let inner_b_present = ReactionBlock::done(vec![
            ReactionOp::UnpackInr {
                sum_in: "xb_1".into(),
                out: Some(TypedReg::new("vb", int_ty.clone())),
                span: pt(f, 44, 5),
            },
            ReactionOp::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("va"), LpvmVal::reg("vb")],
                outputs: vec![TypedReg::new("vab", int_ty.clone())],
                span: pt(f, 45, 5),
            },
            ReactionOp::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("total_0"), LpvmVal::reg("vab")],
                outputs: vec![TypedReg::new("total_1", int_ty.clone())],
                span: pt(f, 46, 5),
            },
            ReactionOp::WriteState {
                val: LpvmVal::reg("total_1"),
                span: pt(f, 46, 5),
            },
            ReactionOp::SetSharedPort {
                port: PortRef::local("sum"),
                val: Some(LpvmVal::reg("total_1")),
                span: pt(f, 47, 5),
            },
        ]);
        let branch_b = |prefix_ops: Vec<ReactionOp>| ReactionBlock {
            ops: prefix_ops,
            end: laminar_reactor::ReactionEnd::SwitchCmp {
                op: CmpOp::Eq,
                lhs: LpvmVal::reg("tb"),
                rhs: LpvmVal::IntLit(0),
                on_true: Box::new(inner_b_absent.clone()),
                on_false: Box::new(inner_b_present.clone()),
                span: pt(f, 44, 5),
            },
        };
        agg.reactions.push(ReactionDecl {
            name: "combine".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![
                TriggerBinding::port("xa", PortRef::local("a"), pt(f, 41, 10)),
                TriggerBinding::port("xb", PortRef::local("b"), pt(f, 41, 20)),
            ],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("sum"), pt(f, 41, 35))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "total_0",
                ReactionBlock {
                    ops: vec![
                        ReactionOp::InspectTag {
                            sum_in: "xa".into(),
                            tag_out: TypedReg::new("ta", int_ty.clone()),
                            sum_out: TypedReg::new("xa_1", maybe_int.clone()),
                            span: pt(f, 42, 5),
                        },
                        ReactionOp::InspectTag {
                            sum_in: "xb".into(),
                            tag_out: TypedReg::new("tb", int_ty.clone()),
                            sum_out: TypedReg::new("xb_1", maybe_int),
                            span: pt(f, 42, 5),
                        },
                    ],
                    end: laminar_reactor::ReactionEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::reg("ta"),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(branch_b(vec![
                            ReactionOp::UnpackInl {
                                sum_in: "xa_1".into(),
                                out: None,
                                span: pt(f, 43, 5),
                            },
                            ReactionOp::PrimOp {
                                op: "const_int".into(),
                                inputs: vec![LpvmVal::IntLit(0)],
                                outputs: vec![TypedReg::new("va", int_ty.clone())],
                                span: pt(f, 43, 5),
                            },
                        ])),
                        on_false: Box::new(branch_b(vec![ReactionOp::UnpackInr {
                            sum_in: "xa_1".into(),
                            out: Some(TypedReg::new("va", int_ty.clone())),
                            span: pt(f, 43, 5),
                        }])),
                        span: pt(f, 43, 5),
                    },
                },
            ),
            span: pt(f, 41, 3),
        });

        let mut router = ReactorDecl::new("Router", pt(f, 50, 1));
        router.outputs.push(PortDecl::new("sum", int_ty.clone(), pt(f, 51, 3)));
        router.outputs.push(PortDecl::new("aux", int_ty, pt(f, 52, 3)));
        router.children.push(ChildDecl::new("framer", "Framer", pt(f, 53, 3)));
        router.children.push(ChildDecl::new("slow", "SlowAux", pt(f, 54, 3)));
        router.children.push(ChildDecl::new("hasher", "Hasher", pt(f, 55, 3)));
        router.children.push(ChildDecl::new("metrics", "Metrics", pt(f, 56, 3)));
        router.children.push(ChildDecl::new("agg", "Aggregator", pt(f, 57, 3)));
        router.connections.push(Connection::new(
            PortRef::child("framer", "frame"),
            PortRef::child("hasher", "inp"),
            pt(f, 58, 3),
        ));
        router.connections.push(Connection::new(
            PortRef::child("framer", "frame"),
            PortRef::child("metrics", "inp"),
            pt(f, 59, 3),
        ));
        router.connections.push(Connection::new(
            PortRef::child("hasher", "out"),
            PortRef::child("agg", "a"),
            pt(f, 60, 3),
        ));
        router.connections.push(Connection::new(
            PortRef::child("metrics", "out"),
            PortRef::child("agg", "b"),
            pt(f, 61, 3),
        ));
        router.connections.push(Connection::new(
            PortRef::child("agg", "sum"),
            PortRef::local("sum"),
            pt(f, 62, 3),
        ));
        router.connections.push(Connection::new(
            PortRef::child("slow", "aux_out"),
            PortRef::local("aux"),
            pt(f, 63, 3),
        ));

        let unit = ProgramUnit::from_reactors(ReactorModule::new(
            vec![framer, slow, hasher, metrics, agg, router],
            "Router",
        ));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-01 Router compiles and verifies");
        assert!(artifact.parallel_plan.is_some());

        let mut baseline_sim =
            ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET).unwrap();
        let baseline = baseline_sim.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
        assert_eq!(baseline.final_state, vec![RtVal::Int(1), RtVal::Int(122)]);
        assert_eq!(
            baseline.steps[0].root_outputs,
            vec![port_present(RtVal::Int(1)), port_present(RtVal::Int(122))]
        );
        assert_eq!(baseline.steps[0].exec_trace.frozen_bufs, vec![1]);
        assert!(baseline.steps[0].exec_trace.live_bufs.is_empty());

        for threads in [2, 4, 8] {
            let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            assert_eq!(sim.threads(), threads);
            let trace = sim.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
            assert_semantic_trace_eq(&baseline, &trace);
        }
    }

    #[test]
    fn test_parallel_pos02_dual_linear_buf_pipelines_lane_canonicalization() {
        let f = "dual_pipe.lam";
        let int_ty = PlainType::int();
        let buf_ty = PlainType::resource("Buf");

        let make_prod = |name: &str, seed: i64| {
            let mut r = ReactorDecl::new(name, pt(f, 1, 1));
            r.outputs.push(PortDecl::new("pkt", buf_ty.clone(), pt(f, 2, 3)));
            r.reactions.push(ReactionDecl {
                name: "prod".into(),
                priority: Priority::Stateless,
                state_flow: None,
                triggers: vec![TriggerBinding::startup(pt(f, 3, 10))],
                sources: vec![],
                effects: vec![EffectBinding::new(PortRef::local("pkt"), pt(f, 3, 25))],
                actions: vec![],
                body: ReactionBody::new(ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![LpvmVal::IntLit(seed)],
                        outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                        span: pt(f, 4, 5),
                    },
                    ReactionOp::SendPort {
                        port: PortRef::local("pkt"),
                        val: Some(LpvmVal::reg("b_0")),
                        span: pt(f, 5, 5),
                    },
                ])),
                span: pt(f, 3, 3),
            });
            r
        };

        let mut cons = ReactorDecl::new("Cons", pt(f, 10, 1));
        cons.state = Some(StateDecl::with_init("sum", int_ty.clone(), pt(f, 11, 3)));
        cons.inputs.push(PortDecl::new("pkt", buf_ty.clone(), pt(f, 12, 3)));
        cons.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 13, 3)));
        cons.reactions.push(ReactionDecl {
            name: "cons".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::port("b", PortRef::local("pkt"), pt(f, 14, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 14, 25))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "sum_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "checksum_and_free".into(),
                        inputs: vec![LpvmVal::reg("b")],
                        outputs: vec![TypedReg::new("c", int_ty.clone())],
                        span: pt(f, 15, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("sum_0"), LpvmVal::reg("c")],
                        outputs: vec![TypedReg::new("sum_1", int_ty.clone())],
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("sum_1"),
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("out"),
                        val: Some(LpvmVal::reg("sum_1")),
                        span: pt(f, 17, 5),
                    },
                ]),
            ),
            span: pt(f, 14, 3),
        });

        let mut root = ReactorDecl::new("DualPipe", pt(f, 20, 1));
        root.outputs.push(PortDecl::new("out_a", int_ty.clone(), pt(f, 21, 3)));
        root.outputs.push(PortDecl::new("out_b", int_ty, pt(f, 22, 3)));
        root.children.push(ChildDecl::new("prod_a", "ProdA", pt(f, 23, 3)));
        root.children.push(ChildDecl::new("cons_a", "Cons", pt(f, 24, 3)));
        root.children.push(ChildDecl::new("prod_b", "ProdB", pt(f, 25, 3)));
        root.children.push(ChildDecl::new("cons_b", "Cons", pt(f, 26, 3)));
        root.connections.push(Connection::new(
            PortRef::child("prod_a", "pkt"),
            PortRef::child("cons_a", "pkt"),
            pt(f, 27, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("prod_b", "pkt"),
            PortRef::child("cons_b", "pkt"),
            pt(f, 28, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("cons_a", "out"),
            PortRef::local("out_a"),
            pt(f, 29, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("cons_b", "out"),
            PortRef::local("out_b"),
            pt(f, 30, 3),
        ));

        let unit = ProgramUnit::from_reactors(ReactorModule::new(
            vec![make_prod("ProdA", 10), make_prod("ProdB", 20), cons, root],
            "DualPipe",
        ));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-02 DualPipe compiles and verifies");

        let mut base_sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET).unwrap();
        let baseline = base_sim.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
        assert_eq!(baseline.final_state, vec![RtVal::Int(10), RtVal::Int(20)]);
        assert_eq!(baseline.steps[0].exec_trace.freed_bufs, vec![1, 2]);
        assert!(baseline.steps[0].exec_trace.live_bufs.is_empty());

        for _ in 0..8 {
            for threads in [2, 4, 8] {
                let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                    .unwrap()
                    .with_threads(threads)
                    .unwrap();
                let trace = sim.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
                assert_semantic_trace_eq(&baseline, &trace);
            }
        }
    }

    #[test]
    fn test_parallel_pos03_sync_pure_and_chained_effect_root_host_callbacks() {
        use std::sync::{Arc, Mutex};

        use laminar_lpvm::{HostPurity, HostRegistry, SharedBytes};

        let f = "parallel_host_pipeline.lam";
        let int_ty = PlainType::int();
        let buf_ty = PlainType::resource("Buf");
        let bytes_ty = laminar_lpvm::frozen_bytes_type();

        let flow = FlowModule {
            externs: vec![
                ExternProcDecl::plain(
                    "crc32_buf",
                    vec![ProcParam::flow("b", buf_ty.clone(), buf_ty.clone(), pt(f, 2, 23))],
                    int_ty.clone(),
                    pt(f, 2, 1),
                ),
                ExternProcDecl::plain(
                    "score_bytes",
                    vec![ProcParam::value("pkt", bytes_ty.clone(), pt(f, 4, 25))],
                    int_ty.clone(),
                    pt(f, 4, 1),
                ),
                ExternProcDecl::plain(
                    "emit_summary",
                    vec![ProcParam::value("total", int_ty.clone(), pt(f, 6, 26))],
                    PlainType::unit(),
                    pt(f, 6, 1),
                ),
            ],
            procs: vec![],
        };

        let mut left = ReactorDecl::new("LeftBranch", pt(f, 10, 1));
        left.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 11, 3)));
        left.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::startup(pt(f, 12, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 12, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(15)],
                    outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                    span: pt(f, 13, 5),
                },
                ReactionOp::CallStepProc {
                    callee: "crc32_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("crc", int_ty.clone()),
                        TypedReg::new("b_1", buf_ty),
                    ],
                    span: pt(f, 14, 5),
                },
                ReactionOp::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("frozen", bytes_ty.clone())],
                    span: pt(f, 15, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("out"),
                    val: Some(LpvmVal::reg("crc")),
                    span: pt(f, 16, 5),
                },
            ])),
            span: pt(f, 12, 3),
        });

        let mut right = ReactorDecl::new("RightBranch", pt(f, 20, 1));
        right.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 21, 3)));
        right.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::startup(pt(f, 22, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 22, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::Bytes(vec![1, 2, 3])],
                    outputs: vec![TypedReg::new("pkt", bytes_ty)],
                    span: pt(f, 23, 5),
                },
                ReactionOp::CallStepProc {
                    callee: "score_bytes".into(),
                    inputs: vec![LpvmVal::reg("pkt")],
                    outputs: vec![TypedReg::new("sc", int_ty.clone())],
                    span: pt(f, 24, 5),
                },
                ReactionOp::SetSharedPort {
                    port: PortRef::local("out"),
                    val: Some(LpvmVal::reg("sc")),
                    span: pt(f, 25, 5),
                },
            ])),
            span: pt(f, 22, 3),
        });

        let mut sink = ReactorDecl::new("Sink", pt(f, 30, 1));
        sink.inputs.push(PortDecl::new("a", int_ty.clone(), pt(f, 31, 3)));
        sink.inputs.push(PortDecl::new("b", int_ty.clone(), pt(f, 32, 3)));
        sink.outputs.push(PortDecl::new("total", int_ty.clone(), pt(f, 33, 3)));
        let maybe_int = laminar_reactor::maybe_type(&int_ty);
        sink.reactions.push(ReactionDecl {
            name: "emit".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![
                TriggerBinding::port("xa", PortRef::local("a"), pt(f, 34, 10)),
                TriggerBinding::port("xb", PortRef::local("b"), pt(f, 34, 20)),
            ],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("total"), pt(f, 34, 35))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock {
                ops: vec![
                    ReactionOp::InspectTag {
                        sum_in: "xa".into(),
                        tag_out: TypedReg::new("ta", int_ty.clone()),
                        sum_out: TypedReg::new("xa_1", maybe_int.clone()),
                        span: pt(f, 35, 5),
                    },
                    ReactionOp::InspectTag {
                        sum_in: "xb".into(),
                        tag_out: TypedReg::new("tb", int_ty.clone()),
                        sum_out: TypedReg::new("xb_1", maybe_int),
                        span: pt(f, 35, 5),
                    },
                ],
                end: laminar_reactor::ReactionEnd::SwitchCmp {
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg("ta"),
                    rhs: LpvmVal::IntLit(0),
                    on_true: Box::new(ReactionBlock::done(vec![
                        ReactionOp::UnpackInl {
                            sum_in: "xa_1".into(),
                            out: None,
                            span: pt(f, 36, 5),
                        },
                    ])),
                    on_false: Box::new(ReactionBlock {
                        ops: vec![ReactionOp::UnpackInr {
                            sum_in: "xa_1".into(),
                            out: Some(TypedReg::new("va", int_ty.clone())),
                            span: pt(f, 37, 5),
                        }],
                        end: laminar_reactor::ReactionEnd::SwitchCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("tb"),
                            rhs: LpvmVal::IntLit(0),
                            on_true: Box::new(ReactionBlock::done(vec![
                                ReactionOp::UnpackInl {
                                    sum_in: "xb_1".into(),
                                    out: None,
                                    span: pt(f, 38, 5),
                                },
                            ])),
                            on_false: Box::new(ReactionBlock::done(vec![
                                ReactionOp::UnpackInr {
                                    sum_in: "xb_1".into(),
                                    out: Some(TypedReg::new("vb", int_ty.clone())),
                                    span: pt(f, 39, 5),
                                },
                                ReactionOp::PrimOp {
                                    op: "add_int".into(),
                                    inputs: vec![LpvmVal::reg("va"), LpvmVal::reg("vb")],
                                    outputs: vec![TypedReg::new("tot", int_ty.clone())],
                                    span: pt(f, 40, 5),
                                },
                                ReactionOp::CallStepProc {
                                    callee: "emit_summary".into(),
                                    inputs: vec![LpvmVal::reg("tot")],
                                    outputs: vec![],
                                    span: pt(f, 41, 5),
                                },
                                ReactionOp::SetSharedPort {
                                    port: PortRef::local("total"),
                                    val: Some(LpvmVal::reg("tot")),
                                    span: pt(f, 42, 5),
                                },
                            ])),
                            span: pt(f, 38, 5),
                        },
                    }),
                    span: pt(f, 36, 5),
                },
            }),
            span: pt(f, 34, 3),
        });

        let mut root = ReactorDecl::new("HostPipe", pt(f, 50, 1));
        root.outputs.push(PortDecl::new("total", int_ty, pt(f, 51, 3)));
        root.children.push(ChildDecl::new("left", "LeftBranch", pt(f, 52, 3)));
        root.children.push(ChildDecl::new("right", "RightBranch", pt(f, 53, 3)));
        root.children.push(ChildDecl::new("sink", "Sink", pt(f, 54, 3)));
        root.connections.push(Connection::new(
            PortRef::child("left", "out"),
            PortRef::child("sink", "a"),
            pt(f, 55, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("right", "out"),
            PortRef::child("sink", "b"),
            pt(f, 56, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("sink", "total"),
            PortRef::local("total"),
            pt(f, 57, 3),
        ));

        let unit = ProgramUnit::from_flow(flow)
            .with_reactors(ReactorModule::new(vec![left, right, sink, root], "HostPipe"))
            .with_contract(
                "crc32_buf",
                ProcContracts {
                    requires: vec![],
                    ensures: vec![
                        atom(CmpOp::Le, cst(0), var("result")),
                        atom(CmpOp::Eq, meas("len", "out_1"), meas("len", "in_0")),
                    ],
                    decreases: None,
                },
            )
            .with_contract(
                "score_bytes",
                ProcContracts {
                    requires: vec![],
                    ensures: vec![atom(CmpOp::Le, cst(0), var("result"))],
                    decreases: None,
                },
            );

        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("POS-03 HostPipe compiles and verifies");

        let build_host = || {
            let emitted: Arc<Mutex<Vec<i64>>> = Arc::new(Mutex::new(Vec::new()));
            let mut host = HostRegistry::new();
            host.register_sync_buf_lens_to_int(
                "crc32_buf",
                HostPurity::PureObserver {
                    carrier_in: 0,
                    carrier_out: 1,
                },
                |_ctx, buf| Ok(buf.as_slice().iter().map(|&w| w.abs()).sum()),
            )
            .unwrap();
            host.register_sync_shared_bytes_to_int(
                "score_bytes",
                HostPurity::Pure,
                |_ctx, pkt: SharedBytes| Ok((pkt.len() as i64) * 10),
            )
            .unwrap();
            let em_cl = Arc::clone(&emitted);
            host.register_sync_int_to_unit("emit_summary", move |_ctx, total| {
                em_cl.lock().expect("unpoisoned").push(total);
                Ok(())
            })
            .unwrap();
            (host, emitted)
        };

        let (mut h1, em1) = build_host();
        let mut s1 = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET).unwrap();
        let tr1 = s1
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut h1)
            .unwrap();
        assert_eq!(tr1.steps[0].root_outputs, vec![port_present(RtVal::Int(45))]);
        assert_eq!(*em1.lock().unwrap(), vec![45]);

        for threads in [2, 4] {
            let (mut hn, emn) = build_host();
            let mut sn = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let trn = sn
                .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut hn)
                .unwrap();
            assert_semantic_trace_eq(&tr1, &trn);
            assert_eq!(*emn.lock().unwrap(), vec![45]);
        }
    }

    #[test]
    fn test_parallel_pos04_wide_70_chains_140_reactions_trace_equivalence() {
        let f = "wide70.lam";
        let int_ty = PlainType::int();

        let mut stage0 = ReactorDecl::new("Stage0", pt(f, 1, 1));
        stage0.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 2, 3)));
        stage0.reactions.push(ReactionDecl {
            name: "s0".into(),
            priority: Priority::Stateless,
            state_flow: None,
            triggers: vec![TriggerBinding::startup(pt(f, 3, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 3, 25))],
            actions: vec![],
            body: ReactionBody::new(ReactionBlock::done(vec![ReactionOp::SetSharedPort {
                port: PortRef::local("out"),
                val: Some(LpvmVal::IntLit(3)),
                span: pt(f, 4, 5),
            }])),
            span: pt(f, 3, 3),
        });

        let mut stage1 = ReactorDecl::new("Stage1", pt(f, 6, 1));
        stage1.state = Some(StateDecl::with_init("acc", int_ty.clone(), pt(f, 7, 3)));
        stage1.inputs.push(PortDecl::new("inp", int_ty.clone(), pt(f, 8, 3)));
        stage1.reactions.push(ReactionDecl {
            name: "s1".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::port("x", PortRef::local("inp"), pt(f, 9, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "acc_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("x")],
                        outputs: vec![TypedReg::new("acc_1", int_ty)],
                        span: pt(f, 10, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("acc_1"),
                        span: pt(f, 10, 5),
                    },
                ]),
            ),
            span: pt(f, 9, 3),
        });

        let mut wide = ReactorDecl::new("Wide70", pt(f, 12, 1));
        for i in 0..70 {
            let a = format!("a_{i}");
            let b = format!("b_{i}");
            wide.children.push(ChildDecl::new(a.clone(), "Stage0", pt(f, 13, 3)));
            wide.children.push(ChildDecl::new(b.clone(), "Stage1", pt(f, 14, 3)));
            wide.connections.push(Connection::new(
                PortRef::child(a, "out"),
                PortRef::child(b, "inp"),
                pt(f, 15, 3),
            ));
        }

        let unit = ProgramUnit::from_reactors(ReactorModule::new(
            vec![stage0, stage1, wide],
            "Wide70",
        ));
        let artifact = compile_and_verify(&unit, &CompileOptions::without_horn_verify())
            .expect("Wide70 compiles");
        let plan = artifact.parallel_plan.as_ref().unwrap();
        assert_eq!(plan.reactions.len(), 140);
        assert_eq!(plan.num_chains, 70);

        let mut s1 = ReactorSim::with_default_states(&artifact, 50_000).unwrap();
        let tr1 = s1.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
        assert_eq!(tr1.final_state.len(), 70);
        assert!(tr1.final_state.iter().all(|v| *v == RtVal::Int(3)));

        for threads in [2, 4, 8] {
            let mut sn = ReactorSim::with_default_states(&artifact, 50_000)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let trn = sn.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
            assert_semantic_trace_eq(&tr1, &trn);
        }
    }

    #[test]
    fn test_parallel_multi_tag_actions_multiwriter_and_shutdown_equivalence() {
        use laminar_lpvm::HostRegistry;

        let f = "multi_tag_par.lam";
        let int_ty = PlainType::int();

        // Worker reactor with logical action self-scheduling + multi-writer shared output port
        // + regular shutdown reaction.
        let mut w = ReactorDecl::new("Worker", pt(f, 1, 1));
        w.state = Some(StateDecl::with_init("cnt", int_ty.clone(), pt(f, 2, 3)));
        w.inputs.push(PortDecl::new("kick", int_ty.clone(), pt(f, 3, 3)));
        w.outputs.push(PortDecl::new("out", int_ty.clone(), pt(f, 4, 3)));
        w.actions.push(ActionDecl::logical(
            "next",
            int_ty.clone(),
            pt(f, 5, 3),
        ));
        w.reactions.push(ReactionDecl {
            name: "on_kick".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::port("k", PortRef::local("kick"), pt(f, 6, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 6, 25))],
            actions: vec![ActionCapBinding::new("next", pt(f, 6, 35))],
            body: ReactionBody::with_state_in(
                "cnt_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("cnt_0"), LpvmVal::reg("k")],
                        outputs: vec![TypedReg::new("cnt_1", int_ty.clone())],
                        span: pt(f, 7, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("cnt_1"),
                        span: pt(f, 7, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("out"),
                        val: Some(LpvmVal::reg("cnt_1")),
                        span: pt(f, 8, 5),
                    },
                    ReactionOp::ScheduleAction {
                        action: "next".into(),
                        delay: LpvmVal::IntLit(5),
                        payload: Some(LpvmVal::IntLit(10)),
                        span: pt(f, 9, 5),
                    },
                ]),
            ),
            span: pt(f, 6, 3),
        });
        w.reactions.push(ReactionDecl {
            name: "on_next".into(),
            priority: Priority::Ordered(2),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::action("v", "next", pt(f, 11, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 11, 25))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "cnt_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("cnt_0"), LpvmVal::reg("v")],
                        outputs: vec![TypedReg::new("cnt_1", int_ty.clone())],
                        span: pt(f, 12, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("cnt_1"),
                        span: pt(f, 12, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("out"),
                        val: Some(LpvmVal::reg("cnt_1")),
                        span: pt(f, 13, 5),
                    },
                ]),
            ),
            span: pt(f, 11, 3),
        });
        w.reactions.push(ReactionDecl {
            name: "on_shutdown".into(),
            priority: Priority::Ordered(3),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::shutdown(pt(f, 15, 10))],
            sources: vec![],
            effects: vec![EffectBinding::new(PortRef::local("out"), pt(f, 15, 25))],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "cnt_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("cnt_0"), LpvmVal::IntLit(1000)],
                        outputs: vec![TypedReg::new("cnt_1", int_ty.clone())],
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("cnt_1"),
                        span: pt(f, 16, 5),
                    },
                    ReactionOp::SetSharedPort {
                        port: PortRef::local("out"),
                        val: Some(LpvmVal::reg("cnt_1")),
                        span: pt(f, 17, 5),
                    },
                ]),
            ),
            span: pt(f, 15, 3),
        });

        let mut root = ReactorDecl::new("DualWorker", pt(f, 20, 1));
        root.inputs.push(PortDecl::new("in_a", int_ty.clone(), pt(f, 21, 3)));
        root.inputs.push(PortDecl::new("in_b", int_ty.clone(), pt(f, 22, 3)));
        root.outputs.push(PortDecl::new("out_a", int_ty.clone(), pt(f, 23, 3)));
        root.outputs.push(PortDecl::new("out_b", int_ty, pt(f, 24, 3)));
        root.children.push(ChildDecl::new("wa", "Worker", pt(f, 25, 3)));
        root.children.push(ChildDecl::new("wb", "Worker", pt(f, 26, 3)));
        root.connections.push(Connection::new(
            PortRef::local("in_a"),
            PortRef::child("wa", "kick"),
            pt(f, 27, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::local("in_b"),
            PortRef::child("wb", "kick"),
            pt(f, 28, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("wa", "out"),
            PortRef::local("out_a"),
            pt(f, 29, 3),
        ));
        root.connections.push(Connection::new(
            PortRef::child("wb", "out"),
            PortRef::local("out_b"),
            pt(f, 30, 3),
        ));

        let unit = ProgramUnit::from_reactors(ReactorModule::new(vec![w, root], "DualWorker"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("DualWorker compiles and verifies");

        let run_for_threads = |threads: usize| {
            let mut host = HostRegistry::empty();
            let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let tr = sim
                .run_timed_with_host(
                    vec![
                        (Tag::new(1, 0), vec![RtVal::Int(2), RtVal::Int(3)]),
                        (Tag::new(10, 0), vec![RtVal::Int(4), port_absent()]),
                    ],
                    &mut host,
                )
                .unwrap();
            let sd = sim
                .shutdown_and_finalize(crate::ShutdownMode::DrainToQuiescence, &mut host)
                .unwrap();
            (tr, sd)
        };

        let (tr1, sd1) = run_for_threads(1);
        assert_eq!(tr1.final_state, vec![RtVal::Int(26), RtVal::Int(13)]);
        assert_eq!(sd1.shutdown_tag, Some(Tag::new(15, 1)));
        assert_eq!(
            sd1.steps_executed.last().unwrap().state_after,
            vec![RtVal::Int(1026), RtVal::Int(1013)]
        );

        for threads in [2, 4] {
            let (trn, sdn) = run_for_threads(threads);
            assert_semantic_trace_eq(&tr1, &trn);
            assert_eq!(sd1.shutdown_tag, sdn.shutdown_tag);
            assert_eq!(
                sd1.steps_executed.last().unwrap().state_after,
                sdn.steps_executed.last().unwrap().state_after
            );
            assert_eq!(
                sd1.steps_executed.last().unwrap().root_outputs,
                sdn.steps_executed.last().unwrap().root_outputs
            );
        }
    }

    #[test]
    fn test_parallel_neg01_local_fnmut_and_transitive_flow_helper_rejected() {
        use laminar_lpvm::{HostRegistry, E_FFI_NOT_THREAD_SAFE};

        let f = "neg01_local_host.lam";
        let int_ty = PlainType::int();

        // Reaction calls Flow helper `wrap_local` which transitively calls `local_op`.
        let flow = FlowModule {
            externs: vec![ExternProcDecl::plain(
                "local_op",
                vec![ProcParam::value("x", int_ty.clone(), pt(f, 1, 22))],
                int_ty.clone(),
                pt(f, 1, 1),
            )],
            procs: vec![FlowProcDecl::plain(
                "wrap_local",
                vec![ProcParam::value("x", int_ty.clone(), pt(f, 2, 17))],
                int_ty.clone(),
                Expr::call("local_op", vec![CallArg::Val(Expr::var("x", pt(f, 3, 12)))], pt(f, 3, 3)),
                pt(f, 2, 1),
            )],
        };

        let mut r = ReactorDecl::new("LocalUser", pt(f, 6, 1));
        r.state = Some(StateDecl::with_init("v", int_ty.clone(), pt(f, 7, 3)));
        r.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 8, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "v_0",
                ReactionBlock::done(vec![
                    ReactionOp::CallStepProc {
                        callee: "wrap_local".into(),
                        inputs: vec![LpvmVal::reg("v_0")],
                        outputs: vec![TypedReg::new("v_1", int_ty)],
                        span: pt(f, 9, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("v_1"),
                        span: pt(f, 9, 5),
                    },
                ]),
            ),
            span: pt(f, 8, 3),
        });

        let unit = ProgramUnit::from_flow(flow)
            .with_reactors(ReactorModule::new(vec![r], "LocalUser"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new()).unwrap();

        // `!Sync` `Rc<Cell<...>>` `FnMut` callback: valid on `--threads 1`, rejected on `--threads 2`!
        let cell = std::rc::Rc::new(std::cell::Cell::new(10i64));
        let cell_cl = std::rc::Rc::clone(&cell);
        let mut host = HostRegistry::new();
        host.register_int_to_int("local_op", move |_ctx, x| {
            cell_cl.set(cell_cl.get() + 1);
            Ok(x + cell_cl.get())
        })
        .unwrap();

        let mut sim1 = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET).unwrap();
        let tr1 = sim1
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut host)
            .expect("--threads 1 must preserve !Sync FnMut host compatibility");
        assert_eq!(tr1.final_state, vec![RtVal::Int(11)]);

        let mut sim2 = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .unwrap()
            .with_threads(2)
            .unwrap();
        let err = sim2
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut host)
            .expect_err("NEG-01 must reject !Sync FnMut handler on threads >= 2");
        match &err {
            ReactorSimError::ParallelHostRejected { diagnostics } => {
                assert_eq!(diagnostics.len(), 1);
                assert_eq!(diagnostics[0].code, E_FFI_NOT_THREAD_SAFE);
                assert!(diagnostics[0].violation.contains("local_op"));
                assert!(diagnostics[0].violation.contains("run"));
            }
            other => panic!("expected ParallelHostRejected, got {other:?}"),
        }
        assert_eq!(sim2.last_tag(), None, "rejected before step 0");
    }

    #[test]
    fn test_parallel_neg02_effect_race_and_neg03_invalid_threads() {
        use laminar_lpvm::{HostPurity, HostRegistry};

        let f = "effect_race.lam";
        let int_ty = PlainType::int();

        let flow = FlowModule {
            externs: vec![ExternProcDecl::plain(
                "record_audit_seq",
                vec![ProcParam::value("seq", int_ty.clone(), pt(f, 1, 30))],
                int_ty.clone(),
                pt(f, 1, 1),
            )],
            procs: vec![],
        };

        let make_worker = |name: &str, arg: i64| {
            let mut r = ReactorDecl::new(name, pt(f, 3, 1));
            r.state = Some(StateDecl::with_init("last", int_ty.clone(), pt(f, 4, 3)));
            r.reactions.push(ReactionDecl {
                name: "run".into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(int_ty.clone())),
                triggers: vec![TriggerBinding::startup(pt(f, 5, 10))],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::with_state_in(
                    "last_0",
                    ReactionBlock::done(vec![
                        ReactionOp::CallStepProc {
                            callee: "record_audit_seq".into(),
                            inputs: vec![LpvmVal::IntLit(arg)],
                            outputs: vec![TypedReg::new("last_1", int_ty.clone())],
                            span: pt(f, 6, 5),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("last_1"),
                            span: pt(f, 6, 5),
                        },
                    ]),
                ),
                span: pt(f, 5, 3),
            });
            r
        };

        let mut pair = ReactorDecl::new("RacyPair", pt(f, 10, 1));
        pair.children.push(ChildDecl::new("a", "WorkerA", pt(f, 11, 3)));
        pair.children.push(ChildDecl::new("b", "WorkerB", pt(f, 12, 3)));

        let unit = ProgramUnit::from_flow(flow).with_reactors(ReactorModule::new(
            vec![make_worker("WorkerA", 10), make_worker("WorkerB", 20), pair],
            "RacyPair",
        ));
        let artifact = compile_and_verify(&unit, &CompileOptions::new()).unwrap();

        // NEG-03: `with_threads(0)` and `with_threads(257)` -> `InvalidThreadCount` + `E-SCHED-INVALID-THREADS`.
        for bad in [0usize, crate::MAX_SCHEDULER_THREADS + 1] {
            let err = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(bad)
                .expect_err("invalid thread count must fail");
            assert_eq!(
                err,
                ReactorSimError::InvalidThreadCount {
                    requested: bad,
                    max_supported: crate::MAX_SCHEDULER_THREADS,
                }
            );
            let diag = err.to_diagnostic(pt(f, 1, 1)).expect("diagnostic rendered");
            assert_eq!(diag.code, crate::E_SCHED_INVALID_THREADS);
        }

        // NEG-02: `EffectRoot` registered as `Sync` across incomparable `a.run || b.run` -> `E-FFI-PARALLEL-EFFECT-RACE`!
        let mut racy_host = HostRegistry::new();
        racy_host
            .register_sync_int_to_int("record_audit_seq", HostPurity::EffectRoot, |_ctx, x| {
                Ok(x + 1)
            })
            .unwrap();

        let mut sim2 = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .unwrap()
            .with_threads(2)
            .unwrap();
        let err = sim2
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut racy_host)
            .expect_err("NEG-02 must reject concurrent EffectRoot calls");
        match &err {
            ReactorSimError::ParallelHostRejected { diagnostics } => {
                assert_eq!(diagnostics.len(), 1);
                assert_eq!(diagnostics[0].code, crate::E_FFI_PARALLEL_EFFECT_RACE);
                assert!(diagnostics[0].violation.contains("a.run"));
                assert!(diagnostics[0].violation.contains("b.run"));
                assert!(diagnostics[0].violation.contains("record_audit_seq"));
            }
            other => panic!("expected ParallelHostRejected, got {other:?}"),
        }
        assert_eq!(sim2.last_tag(), None, "rejected before step 0");

        // Opting explicitly into `HostPurity::Pure` permits concurrent execution with identical trace.
        let mut pure_host = HostRegistry::new();
        pure_host
            .register_sync_int_to_int("record_audit_seq", HostPurity::Pure, |_ctx, x| Ok(x + 1))
            .unwrap();
        let mut sim_pure = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
            .unwrap()
            .with_threads(2)
            .unwrap();
        let tr = sim_pure
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut pure_host)
            .expect("Pure Sync callbacks run concurrently");
        assert_eq!(tr.final_state, vec![RtVal::Int(11), RtVal::Int(21)]);
    }

    #[test]
    fn test_parallel_neg04_deterministic_fault_precedence_and_atomic_non_commit() {
        use std::time::Duration;

        use laminar_lpvm::{ContractBlame, EvalError, HostPurity, HostRegistry, E_FFI_CONTRACT_VIOLATION};

        let f = "parallel_fault_order.lam";
        let int_ty = PlainType::int();

        let flow = FlowModule {
            externs: vec![ExternProcDecl::plain(
                "compute_nonneg",
                vec![ProcParam::value("x", int_ty.clone(), pt(f, 1, 28))],
                int_ty.clone(),
                pt(f, 1, 1),
            )],
            procs: vec![],
        };

        // Rank 0 (`first.run`): sleeps 25ms in `Pure` host callback and violates `ensures 0 <= result`.
        let mut first = ReactorDecl::new("First", pt(f, 3, 1));
        first.state = Some(StateDecl::with_init("v", int_ty.clone(), pt(f, 4, 3)));
        first.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 5, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "v_0",
                ReactionBlock::done(vec![
                    ReactionOp::CallStepProc {
                        callee: "compute_nonneg".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("v_1", int_ty.clone())],
                        span: pt(f, 6, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("v_1"),
                        span: pt(f, 6, 5),
                    },
                ]),
            ),
            span: pt(f, 5, 3),
        });

        // Rank 1 (`second.run`): immediately hits `10 / 0` (`DivisionByZero`) on another worker!
        let mut second = ReactorDecl::new("Second", pt(f, 10, 1));
        second.state = Some(StateDecl::with_init("v", int_ty.clone(), pt(f, 11, 3)));
        second.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 12, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "v_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "div_int".into(),
                        inputs: vec![LpvmVal::IntLit(10), LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("v_1", int_ty.clone())],
                        span: pt(f, 13, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("v_1"),
                        span: pt(f, 13, 5),
                    },
                ]),
            ),
            span: pt(f, 12, 3),
        });

        // Rank 2 (`third.run`): updates state and schedules a future action (must NOT commit on fault!).
        let mut third = ReactorDecl::new("Third", pt(f, 17, 1));
        third.state = Some(StateDecl::with_init("v", int_ty.clone(), pt(f, 18, 3)));
        third.actions.push(ActionDecl::logical(
            "later",
            int_ty.clone(),
            pt(f, 19, 3),
        ));
        third.reactions.push(ReactionDecl {
            name: "run".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 20, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![ActionCapBinding::new("later", pt(f, 20, 25))],
            body: ReactionBody::with_state_in(
                "v_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("v_0"), LpvmVal::IntLit(99)],
                        outputs: vec![TypedReg::new("v_1", int_ty)],
                        span: pt(f, 21, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("v_1"),
                        span: pt(f, 21, 5),
                    },
                    ReactionOp::ScheduleAction {
                        action: "later".into(),
                        delay: LpvmVal::IntLit(5),
                        payload: Some(LpvmVal::IntLit(77)),
                        span: pt(f, 22, 5),
                    },
                ]),
            ),
            span: pt(f, 20, 3),
        });

        let mut root = ReactorDecl::new("FaultOrder", pt(f, 25, 1));
        root.children.push(ChildDecl::new("first", "First", pt(f, 26, 3)));
        root.children.push(ChildDecl::new("second", "Second", pt(f, 27, 3)));
        root.children.push(ChildDecl::new("third", "Third", pt(f, 28, 3)));

        let unit = ProgramUnit::from_flow(flow)
            .with_reactors(ReactorModule::new(vec![first, second, third, root], "FaultOrder"))
            .with_contract(
                "compute_nonneg",
                ProcContracts {
                    requires: vec![],
                    ensures: vec![atom(CmpOp::Le, cst(0), var("result"))],
                    decreases: None,
                },
            );
        // Disable Horn verify so `10 / 0` in `second.run` reaches runtime evaluation.
        let artifact = compile_and_verify(&unit, &CompileOptions::without_horn_verify()).unwrap();

        let make_host = || {
            let mut host = HostRegistry::new();
            host.register_sync_int_to_int("compute_nonneg", HostPurity::Pure, |_ctx, _x| {
                std::thread::sleep(Duration::from_millis(25));
                Ok(-5)
            })
            .unwrap();
            host
        };

        for threads in [1, 2, 4] {
            let mut host = make_host();
            let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let err = sim
                .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut host)
                .expect_err("NEG-04 must deterministically report rank-0 contract violation");
            match &err {
                ReactorSimError::Eval {
                    tag,
                    source: EvalError::HostContractViolation(v),
                } => {
                    assert_eq!(*tag, Tag::ORIGIN);
                    assert_eq!(v.extern_name, "compute_nonneg");
                    assert_eq!(v.blame, ContractBlame::Host);
                    assert_eq!((v.lhs_val, v.rhs_val), (0, -5));
                }
                other => panic!(
                    "threads={threads}: expected rank-0 HostContractViolation, got {other:?}"
                ),
            }
            let diag = err.to_diagnostic(pt(f, 1, 1)).unwrap();
            assert_eq!(diag.code, E_FFI_CONTRACT_VIOLATION);

            // Atomic non-commit: last_tag, cached_state, and event_queue remain untouched!
            assert_eq!(sim.last_tag(), None);
            assert_eq!(sim.state(), &[RtVal::Int(0), RtVal::Int(0), RtVal::Int(0)]);
            assert!(sim.event_queue().is_empty());
        }
    }

    #[test]
    fn spec_016_wrapping_i64_and_compact_bytes_pipeline() {
        use crate::{validate_host_bindings, validate_parallel_host_bindings};
        use laminar_flow::E_FLOW_TYPE_MISMATCH;
        use laminar_lpvm::{
            frozen_bytes_type, BytesView, ExternSig, HostPurity, HostRegistry,
            E_FFI_BUILTIN_SHADOW,
        };
        use laminar_verify::{
            ERR_NONTERMINATING_RECURSION, ERR_PRECOND_UNMET, ERR_UNPROVEN_ASSERT,
        };

        let int_ty = PlainType::int();
        let buf_ty = PlainType::resource("Buf");
        let bytes_ty = frozen_bytes_type();
        let f = "spec_016_pipeline.lam";

        let common_externs = vec![
            ExternProcDecl::plain(
                "wrapping_add_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 1, 30)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 1, 38)),
                ],
                int_ty.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "wrapping_sub_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 2, 30)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 2, 38)),
                ],
                int_ty.clone(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "wrapping_mul_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 3, 30)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 3, 38)),
                ],
                int_ty.clone(),
                pt(f, 3, 1),
            ),
            ExternProcDecl::plain(
                "len_bytes",
                vec![ProcParam::value("s", bytes_ty.clone(), pt(f, 4, 23))],
                int_ty.clone(),
                pt(f, 4, 1),
            ),
            ExternProcDecl::plain(
                "get_byte",
                vec![
                    ProcParam::value("s", bytes_ty.clone(), pt(f, 5, 22)),
                    ProcParam::value("idx", int_ty.clone(), pt(f, 5, 35)),
                ],
                int_ty.clone(),
                pt(f, 5, 1),
            ),
            ExternProcDecl::plain(
                "slice_bytes",
                vec![
                    ProcParam::value("s", bytes_ty.clone(), pt(f, 6, 25)),
                    ProcParam::value("off", int_ty.clone(), pt(f, 6, 38)),
                    ProcParam::value("n", int_ty.clone(), pt(f, 6, 49)),
                ],
                bytes_ty.clone(),
                pt(f, 6, 1),
            ),
            ExternProcDecl::plain(
                "compact_bytes",
                vec![ProcParam::value("s", bytes_ty.clone(), pt(f, 7, 27))],
                bytes_ty.clone(),
                pt(f, 7, 1),
            ),
            ExternProcDecl::plain(
                "assert_eq",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 8, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 8, 31)),
                ],
                PlainType::unit(),
                pt(f, 8, 1),
            ),
            ExternProcDecl::plain(
                "assert_gt",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 9, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 9, 31)),
                ],
                PlainType::unit(),
                pt(f, 9, 1),
            ),
        ];

        // ------------------------------------------------------------------
        // 1. POS-01: `--strict-i64` wrapping hash mixer + MAX+1 constant fold
        //    + POS-02: `compact_then_slice_first` (LinDef preservation).
        // ------------------------------------------------------------------
        let mix_loop = FlowProcDecl::plain(
            "mix_loop",
            vec![
                ProcParam::value("pkt", bytes_ty.clone(), pt(f, 12, 15)),
                ProcParam::value("idx", int_ty.clone(), pt(f, 12, 28)),
                ProcParam::value("acc", int_ty.clone(), pt(f, 12, 38)),
            ],
            int_ty.clone(),
            Expr::if_expr(
                Expr::bin_op(
                    BinOp::Ge,
                    Expr::var("idx", pt(f, 13, 6)),
                    Expr::call(
                        "len_bytes",
                        vec![CallArg::Val(Expr::var("pkt", pt(f, 13, 23)))],
                        pt(f, 13, 13),
                    ),
                    pt(f, 13, 6),
                ),
                Expr::var("acc", pt(f, 14, 5)),
                Expr::let_in(
                    "byte",
                    Expr::call(
                        "get_byte",
                        vec![
                            CallArg::Val(Expr::var("pkt", pt(f, 16, 25))),
                            CallArg::Val(Expr::var("idx", pt(f, 16, 30))),
                        ],
                        pt(f, 16, 16),
                    ),
                    Expr::let_in(
                        "s1",
                        Expr::call(
                            "wrapping_add_i64",
                            vec![
                                CallArg::Val(Expr::var("acc", pt(f, 17, 31))),
                                CallArg::Val(Expr::var("byte", pt(f, 17, 36))),
                            ],
                            pt(f, 17, 14),
                        ),
                        Expr::let_in(
                            "s2",
                            Expr::call(
                                "wrapping_mul_i64",
                                vec![
                                    CallArg::Val(Expr::var("s1", pt(f, 18, 31))),
                                    CallArg::Val(Expr::int(1_099_511_628_211, pt(f, 18, 35))),
                                ],
                                pt(f, 18, 14),
                            ),
                            Expr::let_in(
                                "s3",
                                Expr::call(
                                    "wrapping_sub_i64",
                                    vec![
                                        CallArg::Val(Expr::var("s2", pt(f, 19, 31))),
                                        CallArg::Val(Expr::int(1, pt(f, 19, 35))),
                                    ],
                                    pt(f, 19, 14),
                                ),
                                Expr::call(
                                    "mix_loop",
                                    vec![
                                        CallArg::Val(Expr::var("pkt", pt(f, 20, 14))),
                                        CallArg::Val(Expr::bin_op(
                                            BinOp::Add,
                                            Expr::var("idx", pt(f, 20, 19)),
                                            Expr::int(1, pt(f, 20, 25)),
                                            pt(f, 20, 19),
                                        )),
                                        CallArg::Val(Expr::var("s3", pt(f, 20, 28))),
                                    ],
                                    pt(f, 20, 5),
                                ),
                                pt(f, 19, 5),
                            ),
                            pt(f, 18, 5),
                        ),
                        pt(f, 17, 5),
                    ),
                    pt(f, 16, 5),
                ),
                pt(f, 13, 3),
            ),
            pt(f, 12, 1),
        );

        let hash_bytes = FlowProcDecl::plain(
            "hash_bytes",
            vec![ProcParam::value("pkt", bytes_ty.clone(), pt(f, 24, 17))],
            int_ty.clone(),
            Expr::call(
                "mix_loop",
                vec![
                    CallArg::Val(Expr::var("pkt", pt(f, 25, 12))),
                    CallArg::Val(Expr::int(0, pt(f, 25, 17))),
                    CallArg::Val(Expr::int(-3_750_763_034_362_895_579, pt(f, 25, 20))),
                ],
                pt(f, 25, 3),
            ),
            pt(f, 24, 1),
        );

        let wrap_max_plus_one = FlowProcDecl::plain(
            "wrap_max_plus_one",
            vec![],
            int_ty.clone(),
            Expr::let_in(
                "w",
                Expr::call(
                    "wrapping_add_i64",
                    vec![
                        CallArg::Val(Expr::int(i64::MAX, pt(f, 29, 28))),
                        CallArg::Val(Expr::int(1, pt(f, 29, 49))),
                    ],
                    pt(f, 29, 11),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "assert_eq",
                        vec![
                            CallArg::Val(Expr::var("w", pt(f, 30, 13))),
                            CallArg::Val(Expr::int(i64::MIN, pt(f, 30, 16))),
                        ],
                        pt(f, 30, 3),
                    ),
                    Expr::var("w", pt(f, 31, 3)),
                    pt(f, 30, 3),
                ),
                pt(f, 29, 3),
            ),
            pt(f, 28, 1),
        );

        let compact_then_slice_first = FlowProcDecl::plain(
            "compact_then_slice_first",
            vec![
                ProcParam::value("frame", bytes_ty.clone(), pt(f, 35, 31)),
                ProcParam::value("off", int_ty.clone(), pt(f, 35, 46)),
                ProcParam::value("pay_len", int_ty.clone(), pt(f, 35, 56)),
            ],
            int_ty.clone(),
            Expr::let_in(
                "end",
                Expr::bin_op(
                    BinOp::Add,
                    Expr::var("off", pt(f, 36, 13)),
                    Expr::var("pay_len", pt(f, 36, 19)),
                    pt(f, 36, 13),
                ),
                Expr::let_in(
                    "detached",
                    Expr::call(
                        "compact_bytes",
                        vec![CallArg::Val(Expr::var("frame", pt(f, 37, 32)))],
                        pt(f, 37, 18),
                    ),
                    Expr::if_expr(
                        Expr::bin_op(
                            BinOp::Le,
                            Expr::var("end", pt(f, 38, 6)),
                            Expr::call(
                                "len_bytes",
                                vec![CallArg::Val(Expr::var("frame", pt(f, 38, 23)))],
                                pt(f, 38, 13),
                            ),
                            pt(f, 38, 6),
                        ),
                        Expr::let_in(
                            "body",
                            Expr::call(
                                "slice_bytes",
                                vec![
                                    CallArg::Val(Expr::var("detached", pt(f, 39, 28))),
                                    CallArg::Val(Expr::var("off", pt(f, 39, 38))),
                                    CallArg::Val(Expr::var("pay_len", pt(f, 39, 43))),
                                ],
                                pt(f, 39, 16),
                            ),
                            Expr::let_in(
                                "_",
                                Expr::call(
                                    "assert_eq",
                                    vec![
                                        CallArg::Val(Expr::call(
                                            "len_bytes",
                                            vec![CallArg::Val(Expr::var("body", pt(f, 40, 25)))],
                                            pt(f, 40, 15),
                                        )),
                                        CallArg::Val(Expr::var("pay_len", pt(f, 40, 32))),
                                    ],
                                    pt(f, 40, 5),
                                ),
                                Expr::call(
                                    "get_byte",
                                    vec![
                                        CallArg::Val(Expr::var("body", pt(f, 41, 14))),
                                        CallArg::Val(Expr::int(0, pt(f, 41, 20))),
                                    ],
                                    pt(f, 41, 5),
                                ),
                                pt(f, 40, 5),
                            ),
                            pt(f, 39, 5),
                        ),
                        Expr::int(0, pt(f, 43, 5)),
                        pt(f, 38, 3),
                    ),
                    pt(f, 37, 3),
                ),
                pt(f, 36, 3),
            ),
            pt(f, 35, 1),
        );

        let mut pos_unit = ProgramUnit::from_flow(FlowModule {
            externs: common_externs.clone(),
            procs: vec![
                mix_loop,
                hash_bytes,
                wrap_max_plus_one,
                compact_then_slice_first,
            ],
        })
        .with_contract(
            "mix_loop",
            ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("idx")),
                    atom(CmpOp::Le, var("idx"), meas("len", "pkt")),
                ],
                ensures: vec![
                    atom(CmpOp::Le, cst(i64::MIN), var("result")),
                    atom(CmpOp::Le, var("result"), cst(i64::MAX)),
                ],
                decreases: Some(VarExpr::Diff(
                    PosTerm::Measure {
                        measure: "len".into(),
                        reg: "pkt".into(),
                    },
                    PosTerm::Var("idx".into()),
                )),
            },
        )
        .with_contract(
            "wrap_max_plus_one",
            ProcContracts {
                requires: vec![],
                ensures: vec![atom(CmpOp::Eq, var("result"), cst(i64::MIN))],
                decreases: None,
            },
        )
        .with_contract(
            "compact_then_slice_first",
            ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("off")),
                    atom(CmpOp::Le, var("off"), cst(4096)),
                    atom(CmpOp::Le, cst(1), var("pay_len")),
                    atom(CmpOp::Le, var("pay_len"), cst(4096)),
                ],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(255)),
                ],
                decreases: None,
            },
        )
        .with_public_roots([
            "mix_loop",
            "hash_bytes",
            "wrap_max_plus_one",
            "compact_then_slice_first",
            "step_tag_BuiltinParallel",
        ]);

        // Also attach a parallel-capable reactor using BOTH `wrapping_add_i64` and `compact_bytes`
        // to verify zero host registration needed under both `--threads 1` and `--threads 2`.
        let mut r_left = ReactorDecl::new("HashLane", pt(f, 50, 1));
        r_left.state = Some(StateDecl::with_init("acc", int_ty.clone(), pt(f, 51, 3)));
        r_left.reactions.push(ReactionDecl {
            name: "step".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(int_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 52, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "acc_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "wrapping_add_i64".into(),
                        inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(i64::MAX)],
                        outputs: vec![TypedReg::new("a1_0", int_ty.clone())],
                        span: pt(f, 53, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "wrapping_add_i64".into(),
                        inputs: vec![LpvmVal::reg("a1_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("a2_0", int_ty.clone())],
                        span: pt(f, 54, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("a2_0"),
                        span: pt(f, 55, 5),
                    },
                ]),
            ),
            span: pt(f, 52, 3),
        });

        let mut r_right = ReactorDecl::new("CompactLane", pt(f, 60, 1));
        r_right.state = Some(StateDecl::with_init("hdr", bytes_ty.clone(), pt(f, 61, 3)));
        r_right.reactions.push(ReactionDecl {
            name: "step".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::invariant(bytes_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 62, 10))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "hdr_0",
                ReactionBlock::done(vec![
                    ReactionOp::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![],
                        outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                        span: pt(f, 63, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(65)],
                        outputs: vec![TypedReg::new("b_1", buf_ty.clone())],
                        span: pt(f, 64, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_1"), LpvmVal::IntLit(66)],
                        outputs: vec![TypedReg::new("b_2", buf_ty.clone())],
                        span: pt(f, 65, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_2"), LpvmVal::IntLit(67)],
                        outputs: vec![TypedReg::new("b_3", buf_ty.clone())],
                        span: pt(f, 66, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "freeze_buf".into(),
                        inputs: vec![LpvmVal::reg("b_3")],
                        outputs: vec![TypedReg::new("big_0", bytes_ty.clone())],
                        span: pt(f, 67, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "slice_bytes".into(),
                        inputs: vec![LpvmVal::reg("big_0"), LpvmVal::IntLit(1), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("sub_0", bytes_ty.clone())],
                        span: pt(f, 68, 5),
                    },
                    ReactionOp::PrimOp {
                        op: "compact_bytes".into(),
                        inputs: vec![LpvmVal::reg("sub_0")],
                        outputs: vec![TypedReg::new("comp_0", bytes_ty.clone())],
                        span: pt(f, 69, 5),
                    },
                    ReactionOp::WriteState {
                        val: LpvmVal::reg("comp_0"),
                        span: pt(f, 70, 5),
                    },
                ]),
            ),
            span: pt(f, 62, 3),
        });

        let mut root_r = ReactorDecl::new("BuiltinParallel", pt(f, 75, 1));
        root_r
            .children
            .push(ChildDecl::new("hash_lane", "HashLane", pt(f, 76, 3)));
        root_r
            .children
            .push(ChildDecl::new("compact_lane", "CompactLane", pt(f, 77, 3)));
        pos_unit = pos_unit.with_reactors(ReactorModule::new(
            vec![r_left, r_right, root_r],
            "BuiltinParallel",
        ));

        let artifact = compile_and_verify(&pos_unit, &CompileOptions::with_strict_i64())
            .expect("POS-01 & POS-02 pipeline with StrictI64 must compile and verify");

        // Builtins require zero entries in HostRegistry (both sequential and parallel).
        let empty_host = HostRegistry::new();
        validate_host_bindings(&artifact, &empty_host)
            .expect("pure Spec-016 builtins require zero host registrations");
        validate_parallel_host_bindings(&artifact, &empty_host)
            .expect("pure Spec-016 builtins are lock-free in parallel reactors");

        // Assertions were erased and `mix_loop`'s checked `idx + 1` is in `overflow_safe`.
        assert!(artifact
            .overflow_safe
            .iter()
            .any(|(p, _, _)| p == "mix_loop"));
        let wrap_proc = artifact
            .lpvm
            .procs
            .iter()
            .find(|p| p.name == "wrap_max_plus_one")
            .unwrap();
        assert!(wrap_proc
            .body
            .goals
            .iter()
            .all(|g| !matches!(g, LpvmGoal::AssertCmp { .. })));

        // Execute `wrap_max_plus_one` and `hash_bytes(b"LAM")` and compare against exact Rust i64 math.
        let (w_outs, _) = run_proc(&artifact, "wrap_max_plus_one", vec![], DEFAULT_STEP_BUDGET)
            .expect("wrap_max_plus_one executes");
        assert_eq!(w_outs, vec![RtVal::Int(i64::MIN)]);

        let mut expected_hash: i64 = -3_750_763_034_362_895_579;
        for &b in b"LAM" {
            expected_hash = expected_hash
                .wrapping_add(i64::from(b))
                .wrapping_mul(1_099_511_628_211)
                .wrapping_sub(1);
        }
        let (h_outs, _) = run_proc(
            &artifact,
            "hash_bytes",
            vec![RtVal::shared_bytes_view(BytesView::from_bytes(b"LAM"))],
            DEFAULT_STEP_BUDGET,
        )
        .expect("hash_bytes executes");
        assert_eq!(h_outs, vec![RtVal::Int(expected_hash)]);

        // Execute `compact_then_slice_first(b"HEADER_PAYLOAD", 7, 7)` -> b'P' (80).
        let (c_outs, _) = run_proc(
            &artifact,
            "compact_then_slice_first",
            vec![
                RtVal::shared_bytes_view(BytesView::from_bytes(b"HEADER_PAYLOAD")),
                RtVal::Int(7),
                RtVal::Int(7),
            ],
            DEFAULT_STEP_BUDGET,
        )
        .expect("compact_then_slice_first executes");
        assert_eq!(c_outs, vec![RtVal::Int(i64::from(b'P'))]);

        // Execute the parallel reactor under 1 and 2 threads -> identical state & ledger!
        let mut states = Vec::new();
        for threads in [1, 2] {
            let mut sim = ReactorSim::with_default_states(&artifact, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let log = sim.run_timed(vec![(Tag::ORIGIN, vec![])]).unwrap();
            assert_eq!(log.steps.len(), 1);
            assert_eq!(sim.state()[0], RtVal::Int(i64::MIN));
            assert_eq!(sim.state()[1].as_frozen_bytes(), Some(&[66, 67][..]));
            states.push(sim.state().to_vec());
        }
        assert_eq!(states[0], states[1]);

        // ------------------------------------------------------------------
        // 2. NEG-01: Symbolic wrapping monotonicity & countdown fail Stage 5.
        // ------------------------------------------------------------------
        let neg_mono_unit = ProgramUnit::from_flow(FlowModule {
            externs: common_externs.clone(),
            procs: vec![FlowProcDecl::plain(
                "bad_wrap_monotone",
                vec![ProcParam::value("x", int_ty.clone(), pt(f, 80, 24))],
                int_ty.clone(),
                Expr::let_in(
                    "y",
                    Expr::call(
                        "wrapping_add_i64",
                        vec![
                            CallArg::Val(Expr::var("x", pt(f, 81, 28))),
                            CallArg::Val(Expr::int(1, pt(f, 81, 31))),
                        ],
                        pt(f, 81, 11),
                    ),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "assert_gt",
                            vec![
                                CallArg::Val(Expr::var("y", pt(f, 82, 13))),
                                CallArg::Val(Expr::var("x", pt(f, 82, 16))),
                            ],
                            pt(f, 82, 3),
                        ),
                        Expr::var("y", pt(f, 83, 3)),
                        pt(f, 82, 3),
                    ),
                    pt(f, 81, 3),
                ),
                pt(f, 80, 1),
            )],
        });
        let neg_mono_diags = compile_and_verify(&neg_mono_unit, &CompileOptions::with_strict_i64())
            .expect_err("NEG-01 bad_wrap_monotone must fail Stage 5");
        assert!(neg_mono_diags
            .iter()
            .any(|d| d.code == ERR_UNPROVEN_ASSERT));

        let neg_countdown_unit = ProgramUnit::from_flow(FlowModule {
            externs: common_externs.clone(),
            procs: vec![FlowProcDecl::plain(
                "bad_wrap_countdown",
                vec![ProcParam::value("n", int_ty.clone(), pt(f, 85, 25))],
                int_ty.clone(),
                Expr::if_expr(
                    Expr::bin_op(
                        BinOp::Eq,
                        Expr::var("n", pt(f, 86, 6)),
                        Expr::int(0, pt(f, 86, 11)),
                        pt(f, 86, 6),
                    ),
                    Expr::int(0, pt(f, 87, 5)),
                    Expr::let_in(
                        "next",
                        Expr::call(
                            "wrapping_sub_i64",
                            vec![
                                CallArg::Val(Expr::var("n", pt(f, 89, 31))),
                                CallArg::Val(Expr::int(1, pt(f, 89, 34))),
                            ],
                            pt(f, 89, 14),
                        ),
                        Expr::call(
                            "bad_wrap_countdown",
                            vec![CallArg::Val(Expr::var("next", pt(f, 90, 24)))],
                            pt(f, 90, 5),
                        ),
                        pt(f, 89, 5),
                    ),
                    pt(f, 86, 3),
                ),
                pt(f, 85, 1),
            )],
        })
        .with_contract(
            "bad_wrap_countdown",
            ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("n"))],
                ensures: vec![],
                decreases: Some(VarExpr::Term(var("n"))),
            },
        );
        let neg_cd_diags =
            compile_and_verify(&neg_countdown_unit, &CompileOptions::with_strict_i64())
                .expect_err("NEG-01 bad_wrap_countdown must fail Stage 5");
        assert!(neg_cd_diags
            .iter()
            .any(|d| d.code == ERR_NONTERMINATING_RECURSION));

        // ------------------------------------------------------------------
        // 3. NEG-02: Shadowing all 4 builtins in HostRegistry -> E-FFI-BUILTIN-SHADOW.
        // ------------------------------------------------------------------
        for op in ["wrapping_add_i64", "wrapping_sub_i64", "wrapping_mul_i64"] {
            let mut host = HostRegistry::new();
            let diag = host
                .register_raw(
                    ExternSig::new(op, vec![int_ty.clone(), int_ty.clone()], vec![int_ty.clone()]),
                    HostPurity::Pure,
                    |_ctx, args| Ok(vec![args[0].clone()]),
                )
                .expect_err("shadowing wrapping builtin must fail");
            assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
        }
        {
            let mut host = HostRegistry::new();
            let diag = host
                .register_raw(
                    ExternSig::new(
                        "compact_bytes",
                        vec![bytes_ty.clone()],
                        vec![bytes_ty.clone()],
                    ),
                    HostPurity::Pure,
                    |_ctx, args| Ok(vec![args[0].clone()]),
                )
                .expect_err("shadowing compact_bytes must fail");
            assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
        }

        // ------------------------------------------------------------------
        // 4. NEG-03 A: Passing linear `Buf` to `compact_bytes` -> E-FLOW-TYPE-MISMATCH.
        // ------------------------------------------------------------------
        let neg_buf_unit = ProgramUnit::from_flow(FlowModule {
            externs: common_externs.clone(),
            procs: vec![FlowProcDecl::plain(
                "bad_compact_buf",
                vec![ProcParam::value("b", buf_ty, pt(f, 95, 22))],
                bytes_ty.clone(),
                Expr::call(
                    "compact_bytes",
                    vec![CallArg::Val(Expr::var("b", pt(f, 96, 17)))],
                    pt(f, 96, 3),
                ),
                pt(f, 95, 1),
            )],
        });
        let neg_buf_diags = compile_and_verify(&neg_buf_unit, &CompileOptions::new())
            .expect_err("passing linear Buf to compact_bytes must fail Flow check");
        assert!(neg_buf_diags
            .iter()
            .any(|d| d.code == E_FLOW_TYPE_MISMATCH));

        // ------------------------------------------------------------------
        // 5. NEG-03 B: `bad_read_after_compact` -> E-VERIFY-PRECOND-UNMET (`len(pkt_0) = 0`).
        // ------------------------------------------------------------------
        let neg_oob_unit = ProgramUnit::from_flow(FlowModule {
            externs: common_externs,
            procs: vec![FlowProcDecl::plain(
                "bad_read_after_compact",
                vec![ProcParam::value("pkt", bytes_ty, pt(f, 100, 29))],
                int_ty,
                Expr::let_in(
                    "c",
                    Expr::call(
                        "compact_bytes",
                        vec![CallArg::Val(Expr::var("pkt", pt(f, 101, 25)))],
                        pt(f, 101, 11),
                    ),
                    Expr::call(
                        "get_byte",
                        vec![
                            CallArg::Val(Expr::var("c", pt(f, 102, 12))),
                            CallArg::Val(Expr::int(4, pt(f, 102, 15))),
                        ],
                        pt(f, 102, 3),
                    ),
                    pt(f, 101, 3),
                ),
                pt(f, 100, 1),
            )],
        });
        let neg_oob_diags = compile_and_verify(&neg_oob_unit, &CompileOptions::new())
            .expect_err("bad_read_after_compact must fail Stage 5");
        assert_eq!(neg_oob_diags.len(), 1);
        assert_eq!(neg_oob_diags[0].code, ERR_PRECOND_UNMET);
        assert!(
            neg_oob_diags[0].violation.contains("len(pkt_0) = 0"),
            "expected witness `len(pkt_0) = 0`, got: {}",
            neg_oob_diags[0].violation
        );
    }

    #[test]
    fn bug_012_linear_sum_case_discarding_unrestricted_arm_passes_pipeline_and_stage5() {
        let f = "bug_012_linear_sum.lam";
        let int_ty = PlainType::int();
        let bool_ty = PlainType::bool_ty();
        let buf_ty = PlainType::resource("Buf");
        let res_ty = PlainType::sum(buf_ty.clone(), int_ty.clone());
        let nested_ty = PlainType::sum(PlainType::unit(), res_ty.clone());

        let externs = vec![
            ExternProcDecl::plain(
                "alloc_buf",
                vec![ProcParam::value("seed", int_ty.clone(), pt(f, 1, 23))],
                buf_ty.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "checksum_and_free",
                vec![ProcParam::value("b", buf_ty.clone(), pt(f, 2, 31))],
                int_ty.clone(),
                pt(f, 2, 1),
            ),
        ];

        // `unwrap_or_zero(r: Buf + Int) -> Int` matching `inl(b) => checksum_and_free(b)`,
        // `inr(_err) => 0` (dead unrestricted `Int` payload on linear sum!).
        let unwrap_or_zero = FlowProcDecl::plain(
            "unwrap_or_zero",
            vec![ProcParam::value("r", res_ty.clone(), pt(f, 5, 21))],
            int_ty.clone(),
            Expr::case_sum(
                Expr::var("r", pt(f, 6, 8)),
                "b",
                Expr::call(
                    "checksum_and_free",
                    vec![CallArg::Val(Expr::var("b", pt(f, 7, 29)))],
                    pt(f, 7, 11),
                ),
                "err",
                Expr::int(0, pt(f, 8, 15)),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        let run_both = FlowProcDecl::plain(
            "run_both",
            vec![ProcParam::value("flag", bool_ty.clone(), pt(f, 11, 15))],
            int_ty.clone(),
            Expr::let_in(
                "r",
                Expr::if_expr(
                    Expr::var("flag", pt(f, 12, 14)),
                    Expr::inl(
                        Expr::call(
                            "alloc_buf",
                            vec![CallArg::Val(Expr::int(42, pt(f, 13, 19)))],
                            pt(f, 13, 9),
                        ),
                        int_ty.clone(),
                        pt(f, 13, 5),
                    ),
                    Expr::inr(buf_ty.clone(), Expr::int(500, pt(f, 15, 9)), pt(f, 15, 5)),
                    pt(f, 12, 11),
                ),
                Expr::call(
                    "unwrap_or_zero",
                    vec![CallArg::Val(Expr::var("r", pt(f, 17, 18)))],
                    pt(f, 17, 3),
                ),
                pt(f, 12, 3),
            ),
            pt(f, 11, 1),
        );

        // Nested 3-variant linear sum `1 + (Buf + Int)` discarding both `1` and `Int`.
        let nested_unwrap = FlowProcDecl::plain(
            "nested_unwrap",
            vec![ProcParam::value("m", nested_ty, pt(f, 20, 20))],
            int_ty.clone(),
            Expr::case_sum(
                Expr::var("m", pt(f, 21, 8)),
                "u",
                Expr::int(1, pt(f, 22, 12)),
                "inner",
                Expr::case_sum(
                    Expr::var("inner", pt(f, 23, 19)),
                    "b",
                    Expr::call(
                        "checksum_and_free",
                        vec![CallArg::Val(Expr::var("b", pt(f, 24, 31)))],
                        pt(f, 24, 13),
                    ),
                    "dead_code",
                    Expr::int(2, pt(f, 25, 22)),
                    pt(f, 23, 14),
                ),
                pt(f, 21, 3),
            ),
            pt(f, 20, 1),
        );

        let unit = ProgramUnit::from_flow(FlowModule {
            externs,
            procs: vec![unwrap_or_zero, run_both, nested_unwrap],
        });

        // Must pass Stage-4 `verify_and_optimize` AND Stage-5 `verify_module` (`TV-4` clean)!
        let artifact = compile_and_verify(&unit, &CompileOptions::with_strict_i64())
            .expect("BUG-012 linear-sum owned case discarding dead unrestricted arm must verify");

        let (outs_true, tr_true) =
            run_proc(&artifact, "run_both", vec![RtVal::Bool(true)], DEFAULT_STEP_BUDGET)
                .expect("run_both(true) must succeed");
        assert_eq!(outs_true, vec![RtVal::Int(42)]);
        assert!(tr_true.live_bufs.is_empty());
        assert_eq!(tr_true.freed_bufs, vec![1]);

        let (outs_false, tr_false) =
            run_proc(&artifact, "run_both", vec![RtVal::Bool(false)], DEFAULT_STEP_BUDGET)
                .expect("run_both(false) must succeed");
        assert_eq!(outs_false, vec![RtVal::Int(0)]);
        assert!(tr_false.live_bufs.is_empty());

        let (outs_nested_err, tr_nested_err) = run_proc(
            &artifact,
            "nested_unwrap",
            vec![RtVal::Inr(Some(Box::new(RtVal::Inr(Some(Box::new(
                RtVal::Int(999),
            ))))))],
            DEFAULT_STEP_BUDGET,
        )
        .expect("nested_unwrap(Inr(Inr(999))) must succeed");
        assert_eq!(outs_nested_err, vec![RtVal::Int(2)]);
        assert!(tr_nested_err.live_bufs.is_empty());
    }

    #[test]
    fn spec_018_bitwise_i64_and_os_host_drivers_pipeline() {
        use laminar_flow::{E_FLOW_TYPE_MISMATCH, E_FLOW_UNCONSUMED_LINEAR};
        use laminar_lpvm::{
            EvalError, ExternSig, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW,
        };
        use laminar_verify::ERR_NONTERMINATING_RECURSION;

        use crate::{
            run_proc_with_host, validate_host_bindings, ClockDriver, LoopbackSocketDriver,
            ShutdownMode, TimerDriver, E_FFI_PARALLEL_EFFECT_RACE, HOST_CLOCK_NOW_NS,
            HOST_SOCK_BIND_LOOPBACK, HOST_SOCK_CLOSE, HOST_SOCK_LOCAL_PORT, HOST_SOCK_RECV,
            HOST_SOCK_SEND_TO, HOST_TIMER_ARM, HOST_TIMER_CANCEL, HOST_TIMER_IS_READY,
        };

        let f = "spec018.lam";
        let int_ty = PlainType::int();
        let bool_ty = PlainType::bool_ty();
        let buf_ty = PlainType::resource("Buf");
        let handle_ty = PlainType::resource("Handle");
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));

        let bitwise_externs = vec![
            ExternProcDecl::plain(
                "bitand_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 1, 24)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 1, 32)),
                ],
                int_ty.clone(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "bitor_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 2, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 2, 31)),
                ],
                int_ty.clone(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "bitxor_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 3, 24)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 3, 32)),
                ],
                int_ty.clone(),
                pt(f, 3, 1),
            ),
            ExternProcDecl::plain(
                "shl_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 4, 21)),
                    ProcParam::value("shift", int_ty.clone(), pt(f, 4, 29)),
                ],
                int_ty.clone(),
                pt(f, 4, 1),
            ),
            ExternProcDecl::plain(
                "lshr_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 5, 22)),
                    ProcParam::value("shift", int_ty.clone(), pt(f, 5, 30)),
                ],
                int_ty.clone(),
                pt(f, 5, 1),
            ),
            ExternProcDecl::plain(
                "rotr_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 6, 22)),
                    ProcParam::value("shift", int_ty.clone(), pt(f, 6, 30)),
                ],
                int_ty.clone(),
                pt(f, 6, 1),
            ),
            ExternProcDecl::plain(
                "wrapping_add_i64",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 7, 30)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 7, 38)),
                ],
                int_ty.clone(),
                pt(f, 7, 1),
            ),
            ExternProcDecl::plain(
                "assert_le",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 8, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 8, 31)),
                ],
                PlainType::unit(),
                pt(f, 8, 1),
            ),
            ExternProcDecl::plain(
                "assert_eq",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 9, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 9, 31)),
                ],
                PlainType::unit(),
                pt(f, 9, 1),
            ),
            ExternProcDecl::plain(
                "assert_gt",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 10, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 10, 31)),
                ],
                PlainType::unit(),
                pt(f, 10, 1),
            ),
        ];

        // ------------------------------------------------------------------
        // 1. POS-01: SipHash/ARX mixer, low_octet, high_octet, edge identities,
        //    and lock-free parallel bitwise reactor under `--strict-i64`.
        // ------------------------------------------------------------------
        let arx_round = FlowProcDecl::plain(
            "arx_round",
            vec![
                ProcParam::value("v0", int_ty.clone(), pt(f, 12, 16)),
                ProcParam::value("v1", int_ty.clone(), pt(f, 12, 25)),
                ProcParam::value("key", int_ty.clone(), pt(f, 12, 34)),
            ],
            int_ty.clone(),
            Expr::let_in(
                "s0",
                Expr::call(
                    "wrapping_add_i64",
                    vec![
                        CallArg::Val(Expr::var("v0", pt(f, 13, 30))),
                        CallArg::Val(Expr::var("v1", pt(f, 13, 34))),
                    ],
                    pt(f, 13, 12),
                ),
                Expr::let_in(
                    "r1",
                    Expr::call(
                        "rotr_i64",
                        vec![
                            CallArg::Val(Expr::var("v1", pt(f, 14, 21))),
                            CallArg::Val(Expr::int(51, pt(f, 14, 25))),
                        ],
                        pt(f, 14, 12),
                    ),
                    Expr::let_in(
                        "x1",
                        Expr::call(
                            "bitxor_i64",
                            vec![
                                CallArg::Val(Expr::var("r1", pt(f, 15, 23))),
                                CallArg::Val(Expr::var("s0", pt(f, 15, 27))),
                            ],
                            pt(f, 15, 12),
                        ),
                        Expr::let_in(
                            "hi",
                            Expr::call(
                                "shl_i64",
                                vec![
                                    CallArg::Val(Expr::var("x1", pt(f, 16, 20))),
                                    CallArg::Val(Expr::int(3, pt(f, 16, 24))),
                                ],
                                pt(f, 16, 12),
                            ),
                            Expr::let_in(
                                "lo",
                                Expr::call(
                                    "lshr_i64",
                                    vec![
                                        CallArg::Val(Expr::var("key", pt(f, 17, 21))),
                                        CallArg::Val(Expr::int(5, pt(f, 17, 26))),
                                    ],
                                    pt(f, 17, 12),
                                ),
                                Expr::call(
                                    "bitor_i64",
                                    vec![
                                        CallArg::Val(Expr::call(
                                            "bitxor_i64",
                                            vec![
                                                CallArg::Val(Expr::var("s0", pt(f, 18, 24))),
                                                CallArg::Val(Expr::var("hi", pt(f, 18, 28))),
                                            ],
                                            pt(f, 18, 13),
                                        )),
                                        CallArg::Val(Expr::var("lo", pt(f, 18, 33))),
                                    ],
                                    pt(f, 18, 3),
                                ),
                                pt(f, 17, 3),
                            ),
                            pt(f, 16, 3),
                        ),
                        pt(f, 15, 3),
                    ),
                    pt(f, 14, 3),
                ),
                pt(f, 13, 3),
            ),
            pt(f, 12, 1),
        );

        let low_octet = FlowProcDecl::plain(
            "low_octet",
            vec![ProcParam::value("word", int_ty.clone(), pt(f, 22, 16))],
            int_ty.clone(),
            Expr::let_in(
                "b",
                Expr::call(
                    "bitand_i64",
                    vec![
                        CallArg::Val(Expr::var("word", pt(f, 23, 22))),
                        CallArg::Val(Expr::int(255, pt(f, 23, 28))),
                    ],
                    pt(f, 23, 11),
                ),
                Expr::let_in(
                    "_a1",
                    Expr::call(
                        "assert_le",
                        vec![
                            CallArg::Val(Expr::int(0, pt(f, 24, 13))),
                            CallArg::Val(Expr::var("b", pt(f, 24, 16))),
                        ],
                        pt(f, 24, 3),
                    ),
                    Expr::let_in(
                        "_a2",
                        Expr::call(
                            "assert_le",
                            vec![
                                CallArg::Val(Expr::var("b", pt(f, 25, 13))),
                                CallArg::Val(Expr::int(255, pt(f, 25, 16))),
                            ],
                            pt(f, 25, 3),
                        ),
                        Expr::var("b", pt(f, 26, 3)),
                        pt(f, 25, 3),
                    ),
                    pt(f, 24, 3),
                ),
                pt(f, 23, 3),
            ),
            pt(f, 22, 1),
        );

        let high_octet = FlowProcDecl::plain(
            "high_octet",
            vec![ProcParam::value("word", int_ty.clone(), pt(f, 30, 17))],
            int_ty.clone(),
            Expr::let_in(
                "b",
                Expr::call(
                    "lshr_i64",
                    vec![
                        CallArg::Val(Expr::var("word", pt(f, 31, 20))),
                        CallArg::Val(Expr::int(56, pt(f, 31, 26))),
                    ],
                    pt(f, 31, 11),
                ),
                Expr::let_in(
                    "_a1",
                    Expr::call(
                        "assert_le",
                        vec![
                            CallArg::Val(Expr::int(0, pt(f, 32, 13))),
                            CallArg::Val(Expr::var("b", pt(f, 32, 16))),
                        ],
                        pt(f, 32, 3),
                    ),
                    Expr::let_in(
                        "_a2",
                        Expr::call(
                            "assert_le",
                            vec![
                                CallArg::Val(Expr::var("b", pt(f, 33, 13))),
                                CallArg::Val(Expr::int(255, pt(f, 33, 16))),
                            ],
                            pt(f, 33, 3),
                        ),
                        Expr::var("b", pt(f, 34, 3)),
                        pt(f, 33, 3),
                    ),
                    pt(f, 32, 3),
                ),
                pt(f, 31, 3),
            ),
            pt(f, 30, 1),
        );

        let bitwise_edges = FlowProcDecl::plain(
            "bitwise_edge_identities",
            vec![],
            int_ty.clone(),
            Expr::let_in(
                "r0",
                Expr::call(
                    "rotr_i64",
                    vec![
                        CallArg::Val(Expr::int(1, pt(f, 38, 21))),
                        CallArg::Val(Expr::int(0, pt(f, 38, 24))),
                    ],
                    pt(f, 38, 12),
                ),
                Expr::let_in(
                    "r64",
                    Expr::call(
                        "rotr_i64",
                        vec![
                            CallArg::Val(Expr::int(1, pt(f, 39, 22))),
                            CallArg::Val(Expr::int(64, pt(f, 39, 25))),
                        ],
                        pt(f, 39, 13),
                    ),
                    Expr::let_in(
                        "r1",
                        Expr::call(
                            "rotr_i64",
                            vec![
                                CallArg::Val(Expr::int(1, pt(f, 40, 21))),
                                CallArg::Val(Expr::int(1, pt(f, 40, 24))),
                            ],
                            pt(f, 40, 12),
                        ),
                        Expr::let_in(
                            "sr",
                            Expr::call(
                                "lshr_i64",
                                vec![
                                    CallArg::Val(Expr::int(-1, pt(f, 41, 21))),
                                    CallArg::Val(Expr::int(1, pt(f, 41, 25))),
                                ],
                                pt(f, 41, 12),
                            ),
                            Expr::let_in(
                                "sl",
                                Expr::call(
                                    "shl_i64",
                                    vec![
                                        CallArg::Val(Expr::int(1, pt(f, 42, 20))),
                                        CallArg::Val(Expr::int(63, pt(f, 42, 23))),
                                    ],
                                    pt(f, 42, 12),
                                ),
                                Expr::let_in(
                                    "_e1",
                                    Expr::call(
                                        "assert_eq",
                                        vec![
                                            CallArg::Val(Expr::var("r0", pt(f, 43, 13))),
                                            CallArg::Val(Expr::int(1, pt(f, 43, 17))),
                                        ],
                                        pt(f, 43, 3),
                                    ),
                                    Expr::let_in(
                                        "_e2",
                                        Expr::call(
                                            "assert_eq",
                                            vec![
                                                CallArg::Val(Expr::var("r64", pt(f, 44, 13))),
                                                CallArg::Val(Expr::int(1, pt(f, 44, 18))),
                                            ],
                                            pt(f, 44, 3),
                                        ),
                                        Expr::let_in(
                                            "_e3",
                                            Expr::call(
                                                "assert_eq",
                                                vec![
                                                    CallArg::Val(Expr::var("r1", pt(f, 45, 13))),
                                                    CallArg::Val(Expr::int(i64::MIN, pt(f, 45, 17))),
                                                ],
                                                pt(f, 45, 3),
                                            ),
                                            Expr::let_in(
                                                "_e4",
                                                Expr::call(
                                                    "assert_eq",
                                                    vec![
                                                        CallArg::Val(Expr::var("sr", pt(f, 46, 13))),
                                                        CallArg::Val(Expr::int(i64::MAX, pt(f, 46, 17))),
                                                    ],
                                                    pt(f, 46, 3),
                                                ),
                                                Expr::let_in(
                                                    "_e5",
                                                    Expr::call(
                                                        "assert_eq",
                                                        vec![
                                                            CallArg::Val(Expr::var("sl", pt(f, 47, 13))),
                                                            CallArg::Val(Expr::int(i64::MIN, pt(f, 47, 17))),
                                                        ],
                                                        pt(f, 47, 3),
                                                    ),
                                                    Expr::var("r1", pt(f, 48, 3)),
                                                    pt(f, 47, 3),
                                                ),
                                                pt(f, 46, 3),
                                            ),
                                            pt(f, 45, 3),
                                        ),
                                        pt(f, 44, 3),
                                    ),
                                    pt(f, 43, 3),
                                ),
                                pt(f, 42, 3),
                            ),
                            pt(f, 41, 3),
                        ),
                        pt(f, 40, 3),
                    ),
                    pt(f, 39, 3),
                ),
                pt(f, 38, 3),
            ),
            pt(f, 37, 1),
        );

        let pos01_unit = ProgramUnit::from_flow(FlowModule {
            externs: bitwise_externs.clone(),
            procs: vec![arx_round, low_octet, high_octet, bitwise_edges],
        })
        .with_contract(
            "arx_round",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(i64::MIN), var("result")),
                    atom(CmpOp::Le, var("result"), cst(i64::MAX)),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "low_octet",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(255)),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "high_octet",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(255)),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "bitwise_edge_identities",
            ProcContracts {
                requires: vec![],
                ensures: vec![atom(CmpOp::Eq, var("result"), cst(i64::MIN))],
                decreases: None,
            },
        );

        let pos01_art = compile_and_verify(&pos01_unit, &CompileOptions::with_strict_i64())
            .expect("POS-01 bitwise/shift/rotate module must verify under --strict-i64");
        assert!(
            pos01_art.overflow_safe.is_empty(),
            "bitwise/wrapping ops must never enter OverflowSafeSet"
        );
        for p in &pos01_art.lpvm.procs {
            assert!(
                !body_contains_assert(&p.body),
                "all proven asserts in {} must be erased",
                p.name
            );
        }
        // Zero HostRegistry entries required for all 6 bitwise builtins!
        validate_host_bindings(&pos01_art, &HostRegistry::new())
            .expect("bitwise builtins require zero HostRegistry entries");

        let (arx_out, _) = run_proc(
            &pos01_art,
            "arx_round",
            vec![
                RtVal::Int(i64::MAX),
                RtVal::Int(i64::MIN),
                RtVal::Int(-1),
            ],
            DEFAULT_STEP_BUDGET,
        )
        .expect("arx_round must evaluate without overflow");
        let expected_arx = {
            let v0 = i64::MAX;
            let v1 = i64::MIN;
            let key = -1i64;
            let s0 = v0.wrapping_add(v1);
            let r1 = (v1 as u64).rotate_right(51) as i64;
            let x1 = r1 ^ s0;
            let hi = ((x1 as u64) << 3) as i64;
            let lo = ((key as u64) >> 5) as i64;
            (s0 ^ hi) | lo
        };
        assert_eq!(arx_out, vec![RtVal::Int(expected_arx)]);

        let (lo_out, _) = run_proc(
            &pos01_art,
            "low_octet",
            vec![RtVal::Int(-1)],
            DEFAULT_STEP_BUDGET,
        )
        .unwrap();
        assert_eq!(lo_out, vec![RtVal::Int(255)]);
        let (hi_out, _) = run_proc(
            &pos01_art,
            "high_octet",
            vec![RtVal::Int(-1)],
            DEFAULT_STEP_BUDGET,
        )
        .unwrap();
        assert_eq!(hi_out, vec![RtVal::Int(255)]);
        let (edge_out, _) = run_proc(
            &pos01_art,
            "bitwise_edge_identities",
            vec![],
            DEFAULT_STEP_BUDGET,
        )
        .unwrap();
        assert_eq!(edge_out, vec![RtVal::Int(i64::MIN)]);

        // ------------------------------------------------------------------
        // 2. NEG-01: Unsound ordering, non-terminating lshr variant,
        //    E-FFI-BUILTIN-SHADOW, and E-FLOW-TYPE-MISMATCH.
        // ------------------------------------------------------------------
        let neg_xor_unit = ProgramUnit::from_flow(FlowModule {
            externs: bitwise_externs.clone(),
            procs: vec![FlowProcDecl::plain(
                "bad_xor_gt",
                vec![ProcParam::value("x", int_ty.clone(), pt(f, 52, 17))],
                int_ty.clone(),
                Expr::let_in(
                    "y",
                    Expr::call(
                        "bitxor_i64",
                        vec![
                            CallArg::Val(Expr::var("x", pt(f, 53, 22))),
                            CallArg::Val(Expr::int(1, pt(f, 53, 25))),
                        ],
                        pt(f, 53, 11),
                    ),
                    Expr::let_in(
                        "_a",
                        Expr::call(
                            "assert_gt",
                            vec![
                                CallArg::Val(Expr::var("y", pt(f, 54, 13))),
                                CallArg::Val(Expr::var("x", pt(f, 54, 16))),
                            ],
                            pt(f, 54, 3),
                        ),
                        Expr::var("y", pt(f, 55, 3)),
                        pt(f, 54, 3),
                    ),
                    pt(f, 53, 3),
                ),
                pt(f, 52, 1),
            )],
        });
        let neg_xor_diags = compile_and_verify(&neg_xor_unit, &CompileOptions::with_strict_i64())
            .expect_err("NEG-01 A bad_xor_gt must fail");
        assert!(neg_xor_diags.iter().any(|d| d.code == ERR_UNPROVEN_ASSERT));

        let neg_shift_unit = ProgramUnit::from_flow(FlowModule {
            externs: bitwise_externs.clone(),
            procs: vec![FlowProcDecl::plain(
                "bad_shift_loop",
                vec![ProcParam::value("n", int_ty.clone(), pt(f, 60, 21))],
                int_ty.clone(),
                Expr::if_expr(
                    Expr::bin_op(
                        BinOp::Eq,
                        Expr::var("n", pt(f, 61, 6)),
                        Expr::int(0, pt(f, 61, 11)),
                        pt(f, 61, 6),
                    ),
                    Expr::int(0, pt(f, 62, 5)),
                    Expr::let_in(
                        "next",
                        Expr::call(
                            "lshr_i64",
                            vec![
                                CallArg::Val(Expr::var("n", pt(f, 64, 25))),
                                CallArg::Val(Expr::int(1, pt(f, 64, 28))),
                            ],
                            pt(f, 64, 16),
                        ),
                        Expr::call(
                            "bad_shift_loop",
                            vec![CallArg::Val(Expr::var("next", pt(f, 65, 20)))],
                            pt(f, 65, 5),
                        ),
                        pt(f, 64, 5),
                    ),
                    pt(f, 61, 3),
                ),
                pt(f, 60, 1),
            )],
        })
        .with_contract(
            "bad_shift_loop",
            ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("n"))],
                ensures: vec![],
                decreases: Some(VarExpr::Term(var("n"))),
            },
        );
        let neg_shift_diags =
            compile_and_verify(&neg_shift_unit, &CompileOptions::with_strict_i64())
                .expect_err("NEG-01 B bad_shift_loop must fail");
        assert!(neg_shift_diags
            .iter()
            .any(|d| d.code == ERR_NONTERMINATING_RECURSION));

        for op in [
            "bitand_i64",
            "bitor_i64",
            "bitxor_i64",
            "shl_i64",
            "lshr_i64",
            "rotr_i64",
        ] {
            let mut host = HostRegistry::new();
            let diag = host
                .register_raw(
                    ExternSig::new(op, vec![int_ty.clone(), int_ty.clone()], vec![int_ty.clone()]),
                    HostPurity::Pure,
                    |_ctx, args| Ok(vec![args[0].clone()]),
                )
                .expect_err("HostRegistry shadowing bitwise builtin must fail");
            assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
        }

        let neg_ty_unit = ProgramUnit::from_flow(FlowModule {
            externs: bitwise_externs,
            procs: vec![FlowProcDecl::plain(
                "bad_bit_ty",
                vec![
                    ProcParam::value("b", buf_ty, pt(f, 70, 17)),
                    ProcParam::value("x", int_ty.clone(), pt(f, 70, 25)),
                ],
                int_ty.clone(),
                Expr::call(
                    "bitxor_i64",
                    vec![
                        CallArg::Val(Expr::var("b", pt(f, 71, 14))),
                        CallArg::Val(Expr::var("x", pt(f, 71, 17))),
                    ],
                    pt(f, 71, 3),
                ),
                pt(f, 70, 1),
            )],
        });
        let neg_ty_diags = compile_and_verify(&neg_ty_unit, &CompileOptions::new())
            .expect_err("passing Buf to bitxor_i64 must fail Flow check");
        assert!(neg_ty_diags
            .iter()
            .any(|d| d.code == E_FLOW_TYPE_MISMATCH));

        // ------------------------------------------------------------------
        // 3. POS-03: `DeadlineWatchdog` reactor with `ClockDriver` + `TimerDriver`
        //    under `--strict-i64`, verified `1`-vs-`2` thread trace equivalence!
        // ------------------------------------------------------------------
        let timer_externs = vec![
            ExternProcDecl::plain(HOST_CLOCK_NOW_NS, vec![], int_ty.clone(), pt(f, 80, 1)),
            ExternProcDecl::plain(
                HOST_TIMER_ARM,
                vec![ProcParam::value("delay_ns", int_ty.clone(), pt(f, 81, 27))],
                handle_ty.clone(),
                pt(f, 81, 1),
            ),
            ExternProcDecl::plain(
                HOST_TIMER_IS_READY,
                vec![ProcParam::borrow("t", handle_ty.clone(), pt(f, 82, 32))],
                bool_ty.clone(),
                pt(f, 82, 1),
            ),
            ExternProcDecl::plain(
                HOST_TIMER_CANCEL,
                vec![ProcParam::value("t", handle_ty.clone(), pt(f, 83, 30))],
                PlainType::unit(),
                pt(f, 83, 1),
            ),
            ExternProcDecl::plain(
                "assert_le",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 84, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 84, 31)),
                ],
                PlainType::unit(),
                pt(f, 84, 1),
            ),
        ];

        let sample_monotonic_ns = FlowProcDecl::plain(
            "sample_monotonic_ns",
            vec![],
            int_ty.clone(),
            Expr::let_in(
                "now",
                Expr::call(HOST_CLOCK_NOW_NS, vec![], pt(f, 86, 13)),
                Expr::let_in(
                    "_a",
                    Expr::call(
                        "assert_le",
                        vec![
                            CallArg::Val(Expr::int(0, pt(f, 87, 13))),
                            CallArg::Val(Expr::var("now", pt(f, 87, 16))),
                        ],
                        pt(f, 87, 3),
                    ),
                    Expr::var("now", pt(f, 88, 3)),
                    pt(f, 87, 3),
                ),
                pt(f, 86, 3),
            ),
            pt(f, 85, 1),
        );

        let mut watchdog = ReactorDecl::new("DeadlineWatchdog", pt(f, 90, 1));
        watchdog.state = Some(StateDecl::uninit("timer", handle_ty.clone(), pt(f, 91, 3)));
        watchdog
            .outputs
            .push(PortDecl::new("fired_at_ns", int_ty.clone(), pt(f, 92, 3)));
        watchdog.actions.push(
            ActionDecl::logical("tick", PlainType::unit(), pt(f, 93, 3))
                .with_min_delay(1_000)
                .with_min_spacing(0)
                .with_policy(SpacingPolicy::Defer),
        );

        watchdog.reactions.push(ReactionDecl {
            name: "boot".into(),
            priority: Priority::Ordered(1),
            state_flow: Some(FlowType::new(PlainType::unit(), handle_ty.clone())),
            triggers: vec![TriggerBinding::startup(pt(f, 95, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![ActionCapBinding::new("tick", pt(f, 96, 17))],
            body: ReactionBody::new(ReactionBlock::done(vec![
                ReactionOp::CallStepProc {
                    callee: HOST_TIMER_ARM.into(),
                    inputs: vec![LpvmVal::IntLit(5_000)],
                    outputs: vec![TypedReg::new("t_init", handle_ty.clone())],
                    span: pt(f, 97, 5),
                },
                ReactionOp::WriteState {
                    val: LpvmVal::reg("t_init"),
                    span: pt(f, 97, 5),
                },
                ReactionOp::ScheduleAction {
                    action: "tick".into(),
                    delay: LpvmVal::IntLit(0),
                    payload: None,
                    span: pt(f, 98, 5),
                },
            ])),
            span: pt(f, 94, 3),
        });

        watchdog.reactions.push(ReactionDecl {
            name: "poll".into(),
            priority: Priority::Ordered(2),
            state_flow: Some(FlowType::invariant(handle_ty.clone())),
            triggers: vec![TriggerBinding::action("_tick", "tick", pt(f, 101, 17))],
            sources: vec![],
            effects: vec![EffectBinding::new(
                PortRef::local("fired_at_ns"),
                pt(f, 102, 17),
            )],
            actions: vec![ActionCapBinding::new("tick", pt(f, 103, 17))],
            body: ReactionBody::with_state_in(
                "timer_0",
                ReactionBlock::switch_cmp(
                    vec![ReactionOp::CallStepProc {
                        callee: HOST_TIMER_IS_READY.into(),
                        inputs: vec![LpvmVal::reg("timer_0")],
                        outputs: vec![
                            TypedReg::new("ready_0", bool_ty.clone()),
                            TypedReg::new("timer_1", handle_ty.clone()),
                        ],
                        span: pt(f, 104, 5),
                    }],
                    CmpOp::Eq,
                    LpvmVal::reg("ready_0"),
                    LpvmVal::BoolLit(true),
                    ReactionBlock::done(vec![
                        ReactionOp::CallStepProc {
                            callee: "sample_monotonic_ns".into(),
                            inputs: vec![],
                            outputs: vec![TypedReg::new("now_0", int_ty.clone())],
                            span: pt(f, 106, 7),
                        },
                        ReactionOp::SetSharedPort {
                            port: PortRef::local("fired_at_ns"),
                            val: Some(LpvmVal::reg("now_0")),
                            span: pt(f, 107, 7),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("timer_1"),
                            span: pt(f, 107, 7),
                        },
                    ]),
                    ReactionBlock::done(vec![
                        ReactionOp::ScheduleAction {
                            action: "tick".into(),
                            delay: LpvmVal::IntLit(0),
                            payload: None,
                            span: pt(f, 109, 7),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("timer_1"),
                            span: pt(f, 109, 7),
                        },
                    ]),
                    pt(f, 105, 5),
                ),
            ),
            span: pt(f, 100, 3),
        });

        watchdog.reactions.push(ReactionDecl {
            name: "teardown".into(),
            priority: Priority::Ordered(3),
            state_flow: Some(FlowType::new(handle_ty.clone(), PlainType::unit())),
            triggers: vec![TriggerBinding::shutdown(pt(f, 113, 17))],
            sources: vec![],
            effects: vec![],
            actions: vec![],
            body: ReactionBody::with_state_in(
                "timer_0",
                ReactionBlock::done(vec![ReactionOp::CallStepProc {
                    callee: HOST_TIMER_CANCEL.into(),
                    inputs: vec![LpvmVal::reg("timer_0")],
                    outputs: vec![],
                    span: pt(f, 114, 5),
                }]),
            ),
            span: pt(f, 112, 3),
        });

        let watchdog_unit = ProgramUnit::from_flow(FlowModule {
            externs: timer_externs.clone(),
            procs: vec![sample_monotonic_ns],
        })
        .with_reactors(ReactorModule::new(vec![watchdog], "DeadlineWatchdog"))
        .with_contract(
            HOST_CLOCK_NOW_NS,
            ProcContracts {
                requires: vec![],
                ensures: vec![atom(CmpOp::Le, cst(0), var("result"))],
                decreases: None,
            },
        )
        .with_contract(
            HOST_TIMER_ARM,
            ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("delay_ns"))],
                ensures: vec![],
                decreases: None,
            },
        )
        .with_contract(
            "sample_monotonic_ns",
            ProcContracts {
                requires: vec![],
                ensures: vec![atom(CmpOp::Le, cst(0), var("result"))],
                decreases: None,
            },
        );

        let watchdog_art =
            compile_and_verify(&watchdog_unit, &CompileOptions::with_strict_i64())
                .expect("POS-03 DeadlineWatchdog must verify under --strict-i64");

        let mut traces_by_threads = Vec::new();
        for threads in [1usize, 2usize] {
            let clock = ClockDriver::virtual_at(1_000, 2_500);
            let timer = TimerDriver::with_clock(clock.clone());
            let mut host = HostRegistry::new();
            clock.register(&mut host).unwrap();
            timer.register(&mut host).unwrap();

            let mut sim = ReactorSim::with_default_states(&watchdog_art, DEFAULT_STEP_BUDGET)
                .unwrap()
                .with_threads(threads)
                .unwrap();
            let tr = sim
                .run_timed_with_host(vec![(Tag::ORIGIN, vec![])], &mut host)
                .expect("DeadlineWatchdog must execute cleanly");
            assert_eq!(tr.steps.len(), 3, "expected tags (0,0), (1000,0), (2000,0)");
            assert_eq!(tr.steps[0].tag, Tag::new(0, 0));
            assert_eq!(tr.steps[0].root_outputs, vec![port_absent()]);
            assert_eq!(tr.steps[1].tag, Tag::new(1_000, 0));
            assert_eq!(tr.steps[1].root_outputs, vec![port_absent()]);
            assert_eq!(tr.steps[2].tag, Tag::new(2_000, 0));
            assert_eq!(
                tr.steps[2].root_outputs,
                vec![port_present(RtVal::Int(8_500))]
            );
            assert_eq!(clock.peek_ns(), 11_000);

            let sd = sim
                .shutdown_and_finalize(ShutdownMode::ImmediateDrain, &mut host)
                .expect("DeadlineWatchdog shutdown must cancel timer handle");
            assert!(sim.trace_snapshot().live_handles.is_empty());
            assert_eq!(sd.closed_handles, vec![1]);
            assert_eq!(timer.active_count(), 0);
            let semantic_steps: Vec<_> = tr
                .steps
                .iter()
                .map(|s| {
                    (
                        s.tag,
                        s.state_after.clone(),
                        s.root_outputs.clone(),
                        s.exec_trace.live_bufs.clone(),
                        s.exec_trace.live_handles.clone(),
                        s.exec_trace.closed_handles.clone(),
                    )
                })
                .collect();
            traces_by_threads.push((
                semantic_steps,
                tr.final_state,
                sd.shutdown_tag,
                sd.drained_events,
                sd.closed_handles,
            ));
        }
        assert_eq!(
            traces_by_threads[0], traces_by_threads[1],
            "POS-03 DeadlineWatchdog 1-vs-2 thread traces must be identical"
        );

        // ------------------------------------------------------------------
        // 4. POS-04: `loopback_ping_pong` under `--strict-i64` in virtual & OS UDP modes.
        // ------------------------------------------------------------------
        let sock_externs = vec![
            ExternProcDecl::plain(
                HOST_SOCK_BIND_LOOPBACK,
                vec![ProcParam::value("port", int_ty.clone(), pt(f, 120, 36))],
                handle_ty.clone(),
                pt(f, 120, 1),
            ),
            ExternProcDecl::plain(
                HOST_SOCK_LOCAL_PORT,
                vec![ProcParam::borrow("s", handle_ty.clone(), pt(f, 121, 33))],
                int_ty.clone(),
                pt(f, 121, 1),
            ),
            ExternProcDecl::plain(
                HOST_SOCK_SEND_TO,
                vec![
                    ProcParam::borrow("s", handle_ty.clone(), pt(f, 122, 30)),
                    ProcParam::value("dst_port", int_ty.clone(), pt(f, 122, 48)),
                    ProcParam::value("payload", bytes_ty.clone(), pt(f, 122, 62)),
                ],
                int_ty.clone(),
                pt(f, 122, 1),
            ),
            ExternProcDecl::plain(
                HOST_SOCK_RECV,
                vec![
                    ProcParam::borrow("s", handle_ty.clone(), pt(f, 123, 27)),
                    ProcParam::value("max_len", int_ty.clone(), pt(f, 123, 45)),
                ],
                bytes_ty.clone(),
                pt(f, 123, 1),
            ),
            ExternProcDecl::plain(
                HOST_SOCK_CLOSE,
                vec![ProcParam::value("s", handle_ty.clone(), pt(f, 124, 28))],
                PlainType::unit(),
                pt(f, 124, 1),
            ),
            ExternProcDecl::plain(
                "len_bytes",
                vec![ProcParam::value("s", bytes_ty.clone(), pt(f, 125, 22))],
                int_ty.clone(),
                pt(f, 125, 1),
            ),
            ExternProcDecl::plain(
                "eq_bytes",
                vec![
                    ProcParam::value("a", bytes_ty.clone(), pt(f, 126, 21)),
                    ProcParam::value("b", bytes_ty.clone(), pt(f, 126, 32)),
                ],
                bool_ty.clone(),
                pt(f, 126, 1),
            ),
            ExternProcDecl::plain(
                "assert_le",
                vec![
                    ProcParam::value("a", int_ty.clone(), pt(f, 127, 23)),
                    ProcParam::value("b", int_ty.clone(), pt(f, 127, 31)),
                ],
                PlainType::unit(),
                pt(f, 127, 1),
            ),
        ];

        let ping_pong_proc = FlowProcDecl::plain(
            "loopback_ping_pong",
            vec![],
            int_ty.clone(),
            Expr::let_in(
                "srv",
                Expr::call(
                    HOST_SOCK_BIND_LOOPBACK,
                    vec![CallArg::Val(Expr::int(0, pt(f, 131, 37)))],
                    pt(f, 131, 13),
                ),
                Expr::let_in(
                    "cli",
                    Expr::call(
                        HOST_SOCK_BIND_LOOPBACK,
                        vec![CallArg::Val(Expr::int(0, pt(f, 132, 37)))],
                        pt(f, 132, 13),
                    ),
                    Expr::let_in(
                        "srv_port",
                        Expr::call(
                            HOST_SOCK_LOCAL_PORT,
                            vec![CallArg::Lens(LensExpr::var("srv", pt(f, 133, 39)))],
                            pt(f, 133, 18),
                        ),
                        Expr::let_in(
                            "sent",
                            Expr::call(
                                HOST_SOCK_SEND_TO,
                                vec![
                                    CallArg::Lens(LensExpr::var("cli", pt(f, 134, 33))),
                                    CallArg::Val(Expr::var("srv_port", pt(f, 134, 38))),
                                    CallArg::Val(Expr::bytes(b"PING".to_vec(), pt(f, 134, 48))),
                                ],
                                pt(f, 134, 14),
                            ),
                            Expr::let_in(
                                "_a1",
                                Expr::call(
                                    "assert_le",
                                    vec![
                                        CallArg::Val(Expr::int(0, pt(f, 135, 13))),
                                        CallArg::Val(Expr::var("sent", pt(f, 135, 16))),
                                    ],
                                    pt(f, 135, 3),
                                ),
                                Expr::let_in(
                                    "_a2",
                                    Expr::call(
                                        "assert_le",
                                        vec![
                                            CallArg::Val(Expr::var("sent", pt(f, 136, 13))),
                                            CallArg::Val(Expr::int(4, pt(f, 136, 19))),
                                        ],
                                        pt(f, 136, 3),
                                    ),
                                    Expr::let_in(
                                        "rx",
                                        Expr::call(
                                            HOST_SOCK_RECV,
                                            vec![
                                                CallArg::Lens(LensExpr::var("srv", pt(f, 137, 28))),
                                                CallArg::Val(Expr::int(64, pt(f, 137, 33))),
                                            ],
                                            pt(f, 137, 12),
                                        ),
                                        Expr::let_in(
                                            "rx_len",
                                            Expr::call(
                                                "len_bytes",
                                                vec![CallArg::Val(Expr::var("rx", pt(f, 138, 26)))],
                                                pt(f, 138, 16),
                                            ),
                                            Expr::let_in(
                                                "_a3",
                                                Expr::call(
                                                    "assert_le",
                                                    vec![
                                                        CallArg::Val(Expr::var(
                                                            "rx_len",
                                                            pt(f, 139, 13),
                                                        )),
                                                        CallArg::Val(Expr::int(64, pt(f, 139, 21))),
                                                    ],
                                                    pt(f, 139, 3),
                                                ),
                                                Expr::let_in(
                                                    "ok",
                                                    Expr::call(
                                                        "eq_bytes",
                                                        vec![
                                                            CallArg::Val(Expr::var(
                                                                "rx",
                                                                pt(f, 140, 21),
                                                            )),
                                                            CallArg::Val(Expr::bytes(
                                                                b"PING".to_vec(),
                                                                pt(f, 140, 25),
                                                            )),
                                                        ],
                                                        pt(f, 140, 12),
                                                    ),
                                                    Expr::let_in(
                                                        "_c1",
                                                        Expr::call(
                                                            HOST_SOCK_CLOSE,
                                                            vec![CallArg::Val(Expr::var(
                                                                "cli",
                                                                pt(f, 141, 19),
                                                            ))],
                                                            pt(f, 141, 3),
                                                        ),
                                                        Expr::let_in(
                                                            "_c2",
                                                            Expr::call(
                                                                HOST_SOCK_CLOSE,
                                                                vec![CallArg::Val(Expr::var(
                                                                    "srv",
                                                                    pt(f, 142, 19),
                                                                ))],
                                                                pt(f, 142, 3),
                                                            ),
                                                            Expr::if_expr(
                                                                Expr::var("ok", pt(f, 143, 6)),
                                                                Expr::var("sent", pt(f, 143, 11)),
                                                                Expr::int(0, pt(f, 143, 24)),
                                                                pt(f, 143, 3),
                                                            ),
                                                            pt(f, 142, 3),
                                                        ),
                                                        pt(f, 141, 3),
                                                    ),
                                                    pt(f, 140, 3),
                                                ),
                                                pt(f, 139, 3),
                                            ),
                                            pt(f, 138, 3),
                                        ),
                                        pt(f, 137, 3),
                                    ),
                                    pt(f, 136, 3),
                                ),
                                pt(f, 135, 3),
                            ),
                            pt(f, 134, 3),
                        ),
                        pt(f, 133, 3),
                    ),
                    pt(f, 132, 3),
                ),
                pt(f, 131, 3),
            ),
            pt(f, 130, 1),
        );

        let sock_unit = ProgramUnit::from_flow(FlowModule {
            externs: sock_externs,
            procs: vec![ping_pong_proc],
        })
        .with_contract(
            HOST_SOCK_BIND_LOOPBACK,
            ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("port")),
                    atom(CmpOp::Le, var("port"), cst(65_535)),
                ],
                ensures: vec![],
                decreases: None,
            },
        )
        .with_contract(
            HOST_SOCK_LOCAL_PORT,
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(65_535)),
                ],
                decreases: None,
            },
        )
        .with_contract(
            HOST_SOCK_SEND_TO,
            ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("dst_port")),
                    atom(CmpOp::Le, var("dst_port"), cst(65_535)),
                ],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), meas("len", "payload")),
                ],
                decreases: None,
            },
        )
        .with_contract(
            HOST_SOCK_RECV,
            ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("max_len"))],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), meas("len", "result")),
                    atom(CmpOp::Le, meas("len", "result"), var("max_len")),
                ],
                decreases: None,
            },
        )
        .with_contract(
            "loopback_ping_pong",
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(0), var("result")),
                    atom(CmpOp::Le, var("result"), cst(4)),
                ],
                decreases: None,
            },
        );

        let sock_art = compile_and_verify(&sock_unit, &CompileOptions::with_strict_i64())
            .expect("POS-04 loopback_ping_pong must verify under --strict-i64");
        assert!(
            !body_contains_assert(&sock_art.lpvm.procs[0].body),
            "all proven assertions in loopback_ping_pong must be erased"
        );

        // Virtual loopback execution
        {
            let vdrv = LoopbackSocketDriver::virtual_loopback();
            let mut vhost = HostRegistry::new();
            vdrv.register(&mut vhost).unwrap();
            let (outs, tr) = run_proc_with_host(
                &sock_art,
                "loopback_ping_pong",
                vec![],
                DEFAULT_STEP_BUDGET,
                &mut vhost,
            )
            .expect("POS-04 virtual loopback_ping_pong must succeed");
            assert_eq!(outs, vec![RtVal::Int(4)]);
            assert!(tr.live_handles.is_empty());
            assert_eq!(tr.closed_handles, vec![1, 2]);
            assert_eq!(vdrv.active_count(), 0);
        }

        // Real OS UDP loopback execution (strictly 127.0.0.1)
        {
            let os_drv = LoopbackSocketDriver::os_udp_loopback();
            let mut os_host = HostRegistry::new();
            os_drv.register(&mut os_host).unwrap();
            match run_proc_with_host(
                &sock_art,
                "loopback_ping_pong",
                vec![],
                DEFAULT_STEP_BUDGET,
                &mut os_host,
            ) {
                Ok((outs, tr)) => {
                    assert_eq!(outs, vec![RtVal::Int(4)]);
                    assert!(tr.live_handles.is_empty());
                    assert_eq!(tr.closed_handles, vec![1, 2]);
                    assert_eq!(os_drv.active_count(), 0);
                }
                Err(EvalError::HostTrap { message, .. })
                    if message.contains("Operation not permitted")
                        || message.contains("Permission denied") =>
                {
                    assert_eq!(os_drv.active_count(), 0);
                }
                Err(other) => panic!("unexpected OS loopback error: {other}"),
            }
        }

        // ------------------------------------------------------------------
        // 5. NEG-04 A: Concurrent EffectRoot `host_clock_now_ns` under `--threads 2`
        //    -> `E-FFI-PARALLEL-EFFECT-RACE` (succeeds under `--threads 1`).
        // ------------------------------------------------------------------
        let make_clock_child = |rname: &str, rxn_name: &str| {
            let mut r = ReactorDecl::new(rname, pt(f, 150, 1));
            r.state = Some(StateDecl::with_init("ts", int_ty.clone(), pt(f, 151, 3)));
            r.inputs
                .push(PortDecl::new("go", PlainType::unit(), pt(f, 152, 3)));
            r.reactions.push(ReactionDecl {
                name: rxn_name.into(),
                priority: Priority::Ordered(1),
                state_flow: Some(FlowType::invariant(int_ty.clone())),
                triggers: vec![TriggerBinding::port("_g", PortRef::local("go"), pt(f, 154, 17))],
                sources: vec![],
                effects: vec![],
                actions: vec![],
                body: ReactionBody::with_state_in(
                    "ts_0",
                    ReactionBlock::done(vec![
                        ReactionOp::CallStepProc {
                            callee: HOST_CLOCK_NOW_NS.into(),
                            inputs: vec![],
                            outputs: vec![TypedReg::new("ts_1", int_ty.clone())],
                            span: pt(f, 155, 5),
                        },
                        ReactionOp::WriteState {
                            val: LpvmVal::reg("ts_1"),
                            span: pt(f, 155, 5),
                        },
                    ]),
                ),
                span: pt(f, 153, 3),
            });
            r
        };

        let mut race_root = ReactorDecl::new("ClockRace", pt(f, 160, 1));
        race_root
            .inputs
            .push(PortDecl::new("go", PlainType::unit(), pt(f, 161, 3)));
        race_root
            .children
            .push(ChildDecl::new("left", "ClockLeft", pt(f, 162, 3)));
        race_root
            .children
            .push(ChildDecl::new("right", "ClockRight", pt(f, 163, 3)));
        race_root.connections.push(Connection::new(
            PortRef::local("go"),
            PortRef::child("left", "go"),
            pt(f, 164, 3),
        ));
        race_root.connections.push(Connection::new(
            PortRef::local("go"),
            PortRef::child("right", "go"),
            pt(f, 165, 3),
        ));

        let race_unit = ProgramUnit::from_flow(FlowModule {
            externs: vec![ExternProcDecl::plain(
                HOST_CLOCK_NOW_NS,
                vec![],
                int_ty.clone(),
                pt(f, 149, 1),
            )],
            procs: vec![],
        })
        .with_reactors(ReactorModule::new(
            vec![
                make_clock_child("ClockLeft", "r_left"),
                make_clock_child("ClockRight", "r_right"),
                race_root,
            ],
            "ClockRace",
        ));

        let race_art = compile_and_verify(&race_unit, &CompileOptions::with_strict_i64())
            .expect("ClockRace compiles cleanly");
        let race_clock = ClockDriver::virtual_at(10, 5);
        let mut race_host = HostRegistry::new();
        race_clock.register(&mut race_host).unwrap();

        let mut race_sim2 = ReactorSim::with_default_states(&race_art, DEFAULT_STEP_BUDGET)
            .unwrap()
            .with_threads(2)
            .unwrap();
        let race_err = race_sim2
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![port_present_unit()])], &mut race_host)
            .expect_err("NEG-04 A concurrent EffectRoot ClockDriver must fail under --threads 2");
        match race_err {
            ReactorSimError::ParallelHostRejected { diagnostics } => {
                assert_eq!(diagnostics.len(), 1);
                assert_eq!(diagnostics[0].code, E_FFI_PARALLEL_EFFECT_RACE);
                assert!(diagnostics[0].violation.contains("left.r_left"));
                assert!(diagnostics[0].violation.contains("right.r_right"));
                assert!(diagnostics[0].violation.contains(HOST_CLOCK_NOW_NS));
            }
            other => panic!("expected ParallelHostRejected, got {other:?}"),
        }

        // Single-threaded `--threads 1` succeeds deterministically.
        let mut race_sim1 = ReactorSim::with_default_states(&race_art, DEFAULT_STEP_BUDGET)
            .unwrap()
            .with_threads(1)
            .unwrap();
        let race_tr1 = race_sim1
            .run_timed_with_host(vec![(Tag::ORIGIN, vec![port_present_unit()])], &mut race_host)
            .expect("ClockRace succeeds under --threads 1");
        assert_eq!(race_tr1.final_state, vec![RtVal::Int(10), RtVal::Int(15)]);

        // ------------------------------------------------------------------
        // 6. NEG-04 B: Unclosed linear timer handle -> `E-FLOW-UNCONSUMED-LINEAR`.
        // ------------------------------------------------------------------
        let leak_timer_unit = ProgramUnit::from_flow(FlowModule {
            externs: timer_externs,
            procs: vec![FlowProcDecl::plain(
                "leak_timer",
                vec![],
                bool_ty,
                Expr::let_in(
                    "t",
                    Expr::call(
                        HOST_TIMER_ARM,
                        vec![CallArg::Val(Expr::int(1_000, pt(f, 171, 26)))],
                        pt(f, 171, 11),
                    ),
                    Expr::call(
                        HOST_TIMER_IS_READY,
                        vec![CallArg::Lens(LensExpr::var("t", pt(f, 172, 24)))],
                        pt(f, 172, 3),
                    ),
                    pt(f, 171, 3),
                ),
                pt(f, 170, 1),
            )],
        });
        let leak_diags = compile_and_verify(&leak_timer_unit, &CompileOptions::new())
            .expect_err("NEG-04 B unclosed timer handle must fail Stage-2 linearity");
        assert!(leak_diags
            .iter()
            .any(|d| d.code == E_FLOW_UNCONSUMED_LINEAR));
    }
}
