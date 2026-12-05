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

pub use pipeline::{
    compile_and_verify, render_diagnostics, CompileOptions, CompiledArtifact, DiagnosticFormat,
    ProgramUnit, E_PIPELINE_LENS_EXTERN_UNSUPPORTED, E_PIPELINE_UNKNOWN_CONTRACT_TARGET,
};
pub use runtime::{
    port_absent, port_present, port_present_unit, run_proc, ReactorSim, ReactorSimError,
    ReactorSimTrace, TagStepRecord, DEFAULT_MAX_TAG_STEPS, DEFAULT_STEP_BUDGET,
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
    use laminar_verify::{ERR_DIV_BY_ZERO, ERR_POSTCOND_UNMET};

    use crate::{
        compile_and_verify, port_absent, port_present, port_present_unit, render_diagnostics,
        run_proc, CompileOptions, DiagnosticFormat, ProgramUnit, ReactorSim, ReactorSimError,
        DEFAULT_STEP_BUDGET,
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

        let unit = ProgramUnit::from_flow(FlowModule::new(externs, vec![]))
            .with_reactors(ReactorModule::new(vec![worker], "RetryWorker"));
        let artifact = compile_and_verify(&unit, &CompileOptions::new())
            .expect("RetryWorker with startup reaction must compile and validate");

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
}
