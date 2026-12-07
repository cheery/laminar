use laminar_core::{
    CmpOp, Diagnostic, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, TypedReg,
};

use crate::{
    eval_proc, list_type_of, verify_module, EvalError, ExternSig, RtVal, E_LPVM_ARITY_MISMATCH,
    E_LPVM_LINEAR_DOUBLE_USE, E_LPVM_LINEAR_DROP, E_LPVM_REDEF, E_LPVM_TYPE_MISMATCH,
    E_LPVM_UNBOUND_OUTPUT, E_LPVM_UNBOUND_REG, E_LPVM_UNIT_REG,
};

fn assert_has_diag<'a>(diags: &'a [Diagnostic], expected_code: &str) -> &'a Diagnostic {
    let found = diags
        .iter()
        .find(|d| d.code == expected_code)
        .unwrap_or_else(|| {
            panic!(
                "expected diagnostic code `{expected_code}`, got: {:?}",
                diags.iter().map(|d| &d.code).collect::<Vec<_>>()
            )
        });
    assert!(
        !found.repair.is_empty(),
        "diagnostic `{expected_code}` must carry concrete repair actions: {found:?}"
    );
    assert!(
        found.repair.iter().all(|r| !r.trim().is_empty()),
        "diagnostic `{expected_code}` has blank repair entry: {found:?}"
    );
    let rendered = found.format_block();
    assert!(rendered.contains(expected_code));
    assert!(!found.to_json_line().contains('\n'));
    found
}

#[test]
fn pos_01_build_packet_verifies_and_freezes_buffer() {
    let buf = PlainType::resource("Buf");
    let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

    let build_packet = LpvmProc::new(
        "build_packet",
        vec![
            TypedReg::new("b_0", buf.clone()),
            TypedReg::new("x_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", shared_bytes.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("b_1", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("t_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("t_0")],
                outputs: vec![TypedReg::new("b_2", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_2")],
                outputs: vec![TypedReg::new("out_0", shared_bytes)],
            },
        ]),
    );

    let module = LpvmModule {
        procs: vec![build_packet],
    };
    verify_module(&module, &[]).expect("POS-01 build_packet must satisfy LPVM_L invariants");

    let (outs, trace) = eval_proc(
        &module,
        "build_packet",
        vec![RtVal::buf(42, vec![100]), RtVal::Int(7)],
        64,
    )
    .expect("POS-01 build_packet must evaluate without error");

    assert_eq!(outs, vec![RtVal::shared_bytes(vec![100, 7, 8])]);
    assert_eq!(outs[0].as_frozen_bytes(), Some(&[100, 7, 8][..]));
    assert!(trace.live_bufs.is_empty());
    assert_eq!(trace.frozen_bufs, vec![42]);
    assert!(trace.branches.is_empty());
}

#[test]
fn pos_02_rotate_both_closes_handles_and_packs_receipt_pair() {
    let open_handle = PlainType::resource("OpenHandle");
    let receipt = PlainType::resource("ClosedReceipt");
    let receipt_pair = PlainType::tensor(receipt.clone(), receipt.clone());

    let rotate_both = LpvmProc::new(
        "rotate_both",
        vec![
            TypedReg::new("h_0", open_handle.clone()),
            TypedReg::new("fresh_0", open_handle),
        ],
        vec![TypedReg::new("out_0", receipt_pair.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "close_handle".into(),
                inputs: vec![LpvmVal::reg("h_0")],
                outputs: vec![TypedReg::new("r1_0", receipt.clone())],
            },
            LpvmGoal::PrimOp {
                op: "close_handle".into(),
                inputs: vec![LpvmVal::reg("fresh_0")],
                outputs: vec![TypedReg::new("r2_0", receipt.clone())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("r1_0"),
                right: LpvmVal::reg("r2_0"),
                pair_out: TypedReg::new("out_0", receipt_pair),
            },
        ]),
    );

    let module = LpvmModule {
        procs: vec![rotate_both],
    };
    verify_module(&module, &[]).expect("POS-02 rotate_both must verify cleanly");

    let (outs, trace) = eval_proc(
        &module,
        "rotate_both",
        vec![
            RtVal::handle(10, "log-old"),
            RtVal::handle(20, "log-fresh"),
        ],
        64,
    )
    .expect("POS-02 rotate_both must evaluate cleanly");

    assert!(trace.live_handles.is_empty());
    assert_eq!(trace.closed_handles, vec![10, 20]);
    match &outs[0] {
        RtVal::Pair(lhs, rhs) => match (lhs.as_ref(), rhs.as_ref()) {
            (
                RtVal::Receipt {
                    handle_id: h1,
                    label: l1,
                    ..
                },
                RtVal::Receipt {
                    handle_id: h2,
                    label: l2,
                    ..
                },
            ) => {
                assert_eq!((*h1, l1.as_str()), (10, "log-old"));
                assert_eq!((*h2, l2.as_str()), (20, "log-fresh"));
            }
            other => panic!("expected pair of receipts, got {other:?}"),
        },
        other => panic!("expected RtVal::Pair, got {other:?}"),
    }
}

#[test]
fn pos_03_pad_either_branches_deterministically_and_frames_log() {
    let buf = PlainType::resource("Buf");
    let either_buf = PlainType::sum(buf.clone(), buf.clone());

    let on_true = LpvmBody::done(vec![
        LpvmGoal::UnpackInl {
            sum_in: "e_1".into(),
            out: Some(TypedReg::new("left_0", buf.clone())),
        },
        LpvmGoal::PrimOp {
            op: "append_int".into(),
            inputs: vec![LpvmVal::reg("left_0"), LpvmVal::IntLit(1)],
            outputs: vec![TypedReg::new("left_1", buf.clone())],
        },
        LpvmGoal::PackInl {
            in_val: Some(LpvmVal::reg("left_1")),
            sum_out: TypedReg::new("e_out", either_buf.clone()),
        },
    ]);

    let on_false = LpvmBody::done(vec![
        LpvmGoal::UnpackInr {
            sum_in: "e_1".into(),
            out: Some(TypedReg::new("right_0", buf.clone())),
        },
        LpvmGoal::PrimOp {
            op: "append_int".into(),
            inputs: vec![LpvmVal::reg("right_0"), LpvmVal::IntLit(2)],
            outputs: vec![TypedReg::new("right_1", buf.clone())],
        },
        LpvmGoal::PackInr {
            in_val: Some(LpvmVal::reg("right_1")),
            sum_out: TypedReg::new("e_out", either_buf.clone()),
        },
    ]);

    let pad_either = LpvmProc::new(
        "pad_either",
        vec![
            TypedReg::new("e_0", either_buf.clone()),
            TypedReg::new("log_0", buf.clone()),
        ],
        vec![
            TypedReg::new("e_out", either_buf),
            TypedReg::new("log_1", buf.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("log_0"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("log_1", buf)],
                },
                LpvmGoal::InspectTag {
                    sum_in: "e_0".into(),
                    tag_out: TypedReg::new("tag_0", PlainType::int()),
                    sum_out: TypedReg::new("e_1", PlainType::sum(
                        PlainType::resource("Buf"),
                        PlainType::resource("Buf"),
                    )),
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("tag_0"),
            LpvmVal::IntLit(0),
            on_true,
            on_false,
        ),
    );

    let module = LpvmModule {
        procs: vec![pad_either],
    };
    verify_module(&module, &[]).expect("POS-03 pad_either must verify cleanly");

    // Left arm (`inl`): commits once to `true` with zero backtracking.
    let (outs_l, trace_l) = eval_proc(
        &module,
        "pad_either",
        vec![
            RtVal::Inl(Some(Box::new(RtVal::buf(1, vec![10])))),
            RtVal::buf(9, vec![90]),
        ],
        64,
    )
    .expect("POS-03 left arm must evaluate cleanly");
    assert_eq!(
        outs_l,
        vec![
            RtVal::Inl(Some(Box::new(RtVal::buf(1, vec![10, 1])))),
            RtVal::buf(9, vec![90, 0]),
        ]
    );
    assert_eq!(trace_l.branches.len(), 1);
    assert!(trace_l.branches[0].taken);
    assert_eq!(trace_l.live_bufs, vec![1, 9]);

    // Right arm (`inr`): commits once to `false` with zero backtracking.
    let (outs_r, trace_r) = eval_proc(
        &module,
        "pad_either",
        vec![
            RtVal::Inr(Some(Box::new(RtVal::buf(2, vec![20])))),
            RtVal::buf(9, vec![90]),
        ],
        64,
    )
    .expect("POS-03 right arm must evaluate cleanly");
    assert_eq!(
        outs_r,
        vec![
            RtVal::Inr(Some(Box::new(RtVal::buf(2, vec![20, 2])))),
            RtVal::buf(9, vec![90, 0]),
        ]
    );
    assert_eq!(trace_r.branches.len(), 1);
    assert!(!trace_r.branches[0].taken);
    assert_eq!(trace_r.live_bufs, vec![2, 9]);
}

#[test]
fn pos_04_recursive_zipper_lens_mutates_middle_buffer_in_place() {
    let buf = PlainType::resource("Buf");
    let list_buf = list_type_of(&buf);
    let zip_nth = PlainType::resource("ZipNth");

    // nth_buf_get(xs_0 : List(Buf), i_0 : Int ; focus : Buf, z_out : ZipNth)
    let nth_buf_get = LpvmProc::new(
        "nth_buf_get",
        vec![
            TypedReg::new("xs_0", list_buf.clone()),
            TypedReg::new("i_0", PlainType::int()),
        ],
        vec![
            TypedReg::new("focus", buf.clone()),
            TypedReg::new("z_out", zip_nth.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("i_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_cons".into(),
                    inputs: vec![LpvmVal::reg("xs_0")],
                    outputs: vec![
                        TypedReg::new("focus", buf.clone()),
                        TypedReg::new("t_0", list_buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "pack_zhere".into(),
                    inputs: vec![LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("z_out", zip_nth.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_cons".into(),
                    inputs: vec![LpvmVal::reg("xs_0")],
                    outputs: vec![
                        TypedReg::new("h_0", buf.clone()),
                        TypedReg::new("t_0", list_buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("i_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("i_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "nth_buf_get".into(),
                    inputs: vec![LpvmVal::reg("t_0"), LpvmVal::reg("i_1")],
                    outputs: vec![
                        TypedReg::new("focus", buf.clone()),
                        TypedReg::new("z_sub", zip_nth.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "pack_znext".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("z_sub")],
                    outputs: vec![TypedReg::new("z_out", zip_nth.clone())],
                },
            ]),
        ),
    );

    // nth_buf_put(z_in : ZipNth, focus_new : Buf ; xs_out : List(Buf))
    let nth_buf_put = LpvmProc::new(
        "nth_buf_put",
        vec![
            TypedReg::new("z_in", zip_nth.clone()),
            TypedReg::new("focus_new", buf.clone()),
        ],
        vec![TypedReg::new("xs_out", list_buf.clone())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::PrimOp {
                op: "inspect_ztag".into(),
                inputs: vec![LpvmVal::reg("z_in")],
                outputs: vec![
                    TypedReg::new("tag_0", PlainType::int()),
                    TypedReg::new("z_1", zip_nth.clone()),
                ],
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_zhere".into(),
                    inputs: vec![LpvmVal::reg("z_1")],
                    outputs: vec![TypedReg::new("t_0", list_buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("focus_new"), LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("xs_out", list_buf.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_znext".into(),
                    inputs: vec![LpvmVal::reg("z_1")],
                    outputs: vec![
                        TypedReg::new("h_0", buf.clone()),
                        TypedReg::new("z_sub", zip_nth.clone()),
                    ],
                },
                LpvmGoal::Call {
                    callee: "nth_buf_put".into(),
                    inputs: vec![LpvmVal::reg("z_sub"), LpvmVal::reg("focus_new")],
                    outputs: vec![TypedReg::new("t_1", list_buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("t_1")],
                    outputs: vec![TypedReg::new("xs_out", list_buf.clone())],
                },
            ]),
        ),
    );

    // update_nth_buf: focuses element `i_0`, increments slot 0 and appends `delta_0`, then puts back.
    let update_nth_buf = LpvmProc::new(
        "update_nth_buf",
        vec![
            TypedReg::new("xs_0", list_buf.clone()),
            TypedReg::new("i_0", PlainType::int()),
            TypedReg::new("delta_0", PlainType::int()),
        ],
        vec![TypedReg::new("xs_out", list_buf)],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "nth_buf_get".into(),
                inputs: vec![LpvmVal::reg("xs_0"), LpvmVal::reg("i_0")],
                outputs: vec![
                    TypedReg::new("b_0", buf.clone()),
                    TypedReg::new("z_0", zip_nth.clone()),
                ],
            },
            LpvmGoal::PrimOp {
                op: "len_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![
                    TypedReg::new("n_0", PlainType::int()),
                    TypedReg::new("b_1", buf.clone()),
                ],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Lt,
                lhs: LpvmVal::IntLit(0),
                rhs: LpvmVal::reg("n_0"),
            },
            LpvmGoal::PrimOp {
                op: "get_buf".into(),
                inputs: vec![LpvmVal::reg("b_1"), LpvmVal::IntLit(0)],
                outputs: vec![
                    TypedReg::new("old_0", PlainType::int()),
                    TypedReg::new("b_2", buf.clone()),
                ],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("old_0"), LpvmVal::reg("delta_0")],
                outputs: vec![TypedReg::new("new_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "set_buf".into(),
                inputs: vec![
                    LpvmVal::reg("b_2"),
                    LpvmVal::IntLit(0),
                    LpvmVal::reg("new_0"),
                ],
                outputs: vec![TypedReg::new("b_3", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_3"), LpvmVal::reg("delta_0")],
                outputs: vec![TypedReg::new("b_4", buf)],
            },
            LpvmGoal::Call {
                callee: "nth_buf_put".into(),
                inputs: vec![LpvmVal::reg("z_0"), LpvmVal::reg("b_4")],
                outputs: vec![TypedReg::new("xs_out", PlainType::resource("List(Buf)"))],
            },
        ]),
    );

    let module = LpvmModule {
        procs: vec![nth_buf_get, nth_buf_put, update_nth_buf],
    };
    verify_module(&module, &[]).expect("POS-04 recursive zipper module must verify cleanly");

    let initial_list = RtVal::List(vec![
        RtVal::buf(10, vec![100]),
        RtVal::buf(20, vec![200]),
        RtVal::buf(30, vec![300]),
    ]);

    let (outs, trace) = eval_proc(
        &module,
        "update_nth_buf",
        vec![initial_list, RtVal::Int(1), RtVal::Int(55)],
        128,
    )
    .expect("POS-04 update_nth_buf must mutate element 1 in place");

    assert_eq!(
        outs,
        vec![RtVal::List(vec![
            RtVal::buf(10, vec![100]),
            RtVal::buf(20, vec![255, 55]),
            RtVal::buf(30, vec![300]),
        ])]
    );
    assert_eq!(trace.live_bufs, vec![10, 20, 30]);
    assert!(trace.frozen_bufs.is_empty());
    assert!(trace.freed_bufs.is_empty());
}

#[test]
fn pos_unit_erased_maybe_buf_reactor_step_tag_pipeline() {
    // Exact whole-tag LPVM_L lowering from `specs/002-reactor-ownership.md` `POS-01`:
    // `Maybe(Buf) = 1 ⊕ Buf` with unit-erased `pack_inl( ; pkt_0 : 1 ⊕ Buf)` and
    // `unpack_inl(pkt_1 ; )`.
    let buf = PlainType::resource("Buf");
    let maybe_buf = PlainType::sum(PlainType::unit(), buf.clone());
    let maybe_int = PlainType::sum(PlainType::unit(), PlainType::int());

    let react_emit = LpvmProc::new(
        "react_emit",
        vec![TypedReg::new("s_0", PlainType::int())],
        vec![TypedReg::new("pkt_out", maybe_buf.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("s_0")],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("b_1", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("b_1")),
                sum_out: TypedReg::new("pkt_out", maybe_buf.clone()),
            },
        ]),
    );

    let react_ingest = LpvmProc::new(
        "react_ingest",
        vec![
            TypedReg::new("tot_0", PlainType::int()),
            TypedReg::new("b_in", buf.clone()),
        ],
        vec![TypedReg::new("tot_1", PlainType::int())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "checksum_and_free".into(),
                inputs: vec![LpvmVal::reg("b_in")],
                outputs: vec![TypedReg::new("sum_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("sum_0")],
                outputs: vec![TypedReg::new("tot_1", PlainType::int())],
            },
        ]),
    );

    let join_cons = LpvmProc::new(
        "join_cons",
        vec![
            TypedReg::new("tot_0", PlainType::int()),
            TypedReg::new("pkt_0", maybe_buf.clone()),
        ],
        vec![TypedReg::new("tot_out", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "pkt_0".into(),
                tag_out: TypedReg::new("tag_p", PlainType::int()),
                sum_out: TypedReg::new("pkt_1", maybe_buf.clone()),
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_p"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInl {
                    sum_in: "pkt_1".into(),
                    out: None,
                },
                LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("tot_0")],
                    outputs: vec![TypedReg::new("tot_out", PlainType::int())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "pkt_1".into(),
                    out: Some(TypedReg::new("b_val", buf)),
                },
                LpvmGoal::Call {
                    callee: "react_ingest".into(),
                    inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("b_val")],
                    outputs: vec![TypedReg::new("tot_out", PlainType::int())],
                },
            ]),
        ),
    );

    let step_tag_pipeline = LpvmProc::new(
        "step_tag_pipeline",
        vec![
            TypedReg::new("tot_0", PlainType::int()),
            TypedReg::new("seed_in", maybe_int.clone()),
        ],
        vec![TypedReg::new("tot_out", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "seed_in".into(),
                tag_out: TypedReg::new("tag_s", PlainType::int()),
                sum_out: TypedReg::new("seed_1", maybe_int),
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_s"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("pkt_0", maybe_buf.clone()),
                },
                LpvmGoal::Call {
                    callee: "join_cons".into(),
                    inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("pkt_0")],
                    outputs: vec![TypedReg::new("tot_out", PlainType::int())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "seed_1".into(),
                    out: Some(TypedReg::new("s_val", PlainType::int())),
                },
                LpvmGoal::Call {
                    callee: "react_emit".into(),
                    inputs: vec![LpvmVal::reg("s_val")],
                    outputs: vec![TypedReg::new("pkt_0", maybe_buf)],
                },
                LpvmGoal::Call {
                    callee: "join_cons".into(),
                    inputs: vec![LpvmVal::reg("tot_0"), LpvmVal::reg("pkt_0")],
                    outputs: vec![TypedReg::new("tot_out", PlainType::int())],
                },
            ]),
        ),
    );

    let module = LpvmModule {
        procs: vec![react_emit, react_ingest, join_cons, step_tag_pipeline],
    };
    verify_module(&module, &[]).expect("specs/002 POS-01 step_tag_pipeline must verify cleanly");

    // Absent seed (`inl()`): `pack_inl( ; pkt_0)` and `unpack_inl(pkt_1 ; )` preserve `tot_0 = 5`.
    let (outs_absent, trace_absent) = eval_proc(
        &module,
        "step_tag_pipeline",
        vec![RtVal::Int(5), RtVal::Inl(None)],
        64,
    )
    .expect("Absent tag step must evaluate cleanly");
    assert_eq!(outs_absent, vec![RtVal::Int(5)]);
    assert!(trace_absent.live_bufs.is_empty());
    assert!(trace_absent.freed_bufs.is_empty());

    // Present seed (`inr(10)`): allocates `[10]`, appends `1`, sums `11`, frees buffer, `5 + 11 = 16`.
    let (outs_present, trace_present) = eval_proc(
        &module,
        "step_tag_pipeline",
        vec![
            RtVal::Int(5),
            RtVal::Inr(Some(Box::new(RtVal::Int(10)))),
        ],
        64,
    )
    .expect("Present tag step must evaluate cleanly");
    assert_eq!(outs_present, vec![RtVal::Int(16)]);
    assert!(trace_present.live_bufs.is_empty());
    assert_eq!(trace_present.freed_bufs, vec![1]);
}

#[test]
fn neg_linear_drop_on_false_branch_emits_repair_and_trips_runtime_oracle() {
    let handle = PlainType::resource("Handle");

    let leaky_branch = LpvmProc::new(
        "conditional_close",
        vec![
            TypedReg::new("flag_0", PlainType::bool_ty()),
            TypedReg::new("h_0", handle),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("flag_0"),
            LpvmVal::BoolLit(true),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("h_0")],
                    outputs: vec![],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        ),
    );

    let module = LpvmModule {
        procs: vec![leaky_branch],
    };
    let diags = verify_module(&module, &[]).expect_err("dropping Handle on false arm must fail");
    let drop_diag = assert_has_diag(&diags, E_LPVM_LINEAR_DROP);
    assert!(drop_diag.violation.contains("h_0"));
    assert!(drop_diag.violation.contains("false"));

    // Runtime sanity oracle also rejects unverified execution along the leaky branch.
    let err = eval_proc(
        &module,
        "conditional_close",
        vec![RtVal::Bool(false), RtVal::handle(7, "db-conn")],
        32,
    )
    .expect_err("runtime linear oracle must catch unconsumed Handle");
    assert_eq!(
        err,
        EvalError::LinearLeak {
            proc_name: "conditional_close".into(),
            reg: "h_0".into(),
        }
    );
}

#[test]
fn neg_linear_double_use_t05_side_query_emits_repair() {
    let buf = PlainType::resource("Buf");
    let either_buf = PlainType::sum(buf.clone(), buf.clone());

    // Naive 0-capability-output `tag_of(e_0 ; tag_0)` followed by `unpack_inl(e_0 ; left_0)`
    // double-uses linear `e_0` (`T05` violation).
    let externs = vec![ExternSig::new(
        "tag_of",
        vec![either_buf.clone()],
        vec![PlainType::int()],
    )];

    let bad_inspect = LpvmProc::new(
        "naive_sum_match",
        vec![TypedReg::new("e_0", either_buf)],
        vec![TypedReg::new("out_0", buf.clone())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "tag_of".into(),
                inputs: vec![LpvmVal::reg("e_0")],
                outputs: vec![TypedReg::new("tag_0", PlainType::int())],
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::UnpackInl {
                sum_in: "e_0".into(),
                out: Some(TypedReg::new("out_0", buf.clone())),
            }]),
            LpvmBody::done(vec![LpvmGoal::UnpackInr {
                sum_in: "e_0".into(),
                out: Some(TypedReg::new("out_0", buf)),
            }]),
        ),
    );

    let module = LpvmModule {
        procs: vec![bad_inspect],
    };
    let diags = verify_module(&module, &externs).expect_err("T05 double-use of e_0 must fail");
    let dup_diag = assert_has_diag(&diags, E_LPVM_LINEAR_DOUBLE_USE);
    assert!(dup_diag.violation.contains("e_0"));
    assert!(dup_diag.repair.iter().any(|r| r.contains("inspect_tag")));
}

#[test]
fn neg_redef_unbound_reg_unbound_output_and_unit_reg_diagnostics() {
    // 1. E-LPVM-REDEF: redefining register `x_0` on the same root-to-leaf path.
    let redef_proc = LpvmProc::new(
        "bad_redef",
        vec![TypedReg::new("x_0", PlainType::int())],
        vec![TypedReg::new("x_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "add_int".into(),
            inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
            outputs: vec![TypedReg::new("x_0", PlainType::int())],
        }]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![redef_proc],
        },
        &[],
    )
    .expect_err("redefining x_0 must fail");
    let d_redef = assert_has_diag(&diags, E_LPVM_REDEF);
    assert!(d_redef.violation.contains("x_0"));

    // 2. E-LPVM-UNBOUND-REG: reading undefined register `ghost_0`.
    let unbound_reg_proc = LpvmProc::new(
        "bad_unbound_reg",
        vec![TypedReg::new("x_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "add_int".into(),
            inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("ghost_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![unbound_reg_proc],
        },
        &[],
    )
    .expect_err("reading unbound register must fail");
    let d_unbound = assert_has_diag(&diags, E_LPVM_UNBOUND_REG);
    assert!(d_unbound.violation.contains("ghost_0"));

    // 3. E-LPVM-UNBOUND-OUTPUT: head output `out_0` omitted on `false` leaf.
    let unbound_out_proc = LpvmProc::new(
        "bad_unbound_out",
        vec![TypedReg::new("flag_0", PlainType::bool_ty())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("flag_0"),
            LpvmVal::BoolLit(true),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![]),
        ),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![unbound_out_proc],
        },
        &[],
    )
    .expect_err("missing head output on false branch must fail");
    let d_out = assert_has_diag(&diags, E_LPVM_UNBOUND_OUTPUT);
    assert!(d_out.violation.contains("out_0"));

    // 4. E-LPVM-UNIT-REG: `1`-typed register in procedure inputs/outputs.
    let unit_reg_proc = LpvmProc::new(
        "bad_unit_reg",
        vec![TypedReg::new("u_in", PlainType::unit())],
        vec![TypedReg::new("u_out", PlainType::unit())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "const_int".into(),
            inputs: vec![LpvmVal::IntLit(0)],
            outputs: vec![TypedReg::new("u_out", PlainType::unit())],
        }]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![unit_reg_proc],
        },
        &[],
    )
    .expect_err("unit-typed registers must be rejected");
    let d_unit = assert_has_diag(&diags, E_LPVM_UNIT_REG);
    assert!(d_unit.violation.contains("u_in"));
}

#[test]
fn neg_type_and_arity_mismatch_diagnostics() {
    let buf = PlainType::resource("Buf");
    let maybe_buf = PlainType::sum(PlainType::unit(), buf.clone());

    // Type mismatch: comparing `Int` against `Bool` in `switch_cmp` and passing `Bool` to `add_int`.
    let type_bad = LpvmProc::new(
        "bad_types",
        vec![
            TypedReg::new("x_0", PlainType::int()),
            TypedReg::new("flag_0", PlainType::bool_ty()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("x_0"),
            LpvmVal::reg("flag_0"),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("flag_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        ),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![type_bad],
        },
        &[],
    )
    .expect_err("mismatched comparison and primitive types must fail");
    assert_has_diag(&diags, E_LPVM_TYPE_MISMATCH);

    // Arity mismatch: passing payload to unit-erased `pack_inl` of `1 ⊕ Buf` and wrong `len_buf` outputs.
    let arity_bad = LpvmProc::new(
        "bad_arity",
        vec![TypedReg::new("b_0", buf)],
        vec![TypedReg::new("out_0", maybe_buf.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "len_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("n_0", PlainType::int())],
            },
            LpvmGoal::PackInl {
                in_val: Some(LpvmVal::reg("n_0")),
                sum_out: TypedReg::new("out_0", maybe_buf),
            },
        ]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![arity_bad],
        },
        &[],
    )
    .expect_err("arity mismatches on len_buf and unit-erased pack_inl must fail");
    assert_has_diag(&diags, E_LPVM_ARITY_MISMATCH);
}

#[test]
fn eval_runtime_oracles_catch_aliasing_assert_failure_div_zero_and_budget() {
    let buf = PlainType::resource("Buf");
    let pair_buf = PlainType::tensor(buf.clone(), buf.clone());

    // 1. Aliased linear buffer IDs at entry are rejected immediately.
    let pair_proc = LpvmProc::new(
        "pair_bufs",
        vec![
            TypedReg::new("a_0", buf.clone()),
            TypedReg::new("b_0", buf),
        ],
        vec![TypedReg::new("p_0", pair_buf.clone())],
        LpvmBody::done(vec![LpvmGoal::PackPair {
            left: LpvmVal::reg("a_0"),
            right: LpvmVal::reg("b_0"),
            pair_out: TypedReg::new("p_0", pair_buf),
        }]),
    );
    let pair_mod = LpvmModule {
        procs: vec![pair_proc],
    };
    verify_module(&pair_mod, &[]).expect("pair_bufs is statically valid");
    let alias_err = eval_proc(
        &pair_mod,
        "pair_bufs",
        vec![RtVal::buf(7, vec![1]), RtVal::buf(7, vec![2])],
        16,
    )
    .expect_err("duplicate linear Buf ID must trip runtime aliasing oracle");
    assert_eq!(
        alias_err,
        EvalError::AliasedResourceId {
            kind: "Buf",
            id: 7
        }
    );

    // 2. Runtime `AssertCmp` failure and `div_int` division by zero.
    let div_assert_proc = LpvmProc::new(
        "checked_div",
        vec![
            TypedReg::new("x_0", PlainType::int()),
            TypedReg::new("d_0", PlainType::int()),
        ],
        vec![TypedReg::new("q_0", PlainType::int())],
        LpvmBody::done(vec![
            LpvmGoal::AssertCmp {
                op: CmpOp::Ge,
                lhs: LpvmVal::reg("x_0"),
                rhs: LpvmVal::IntLit(0),
            },
            LpvmGoal::PrimOp {
                op: "div_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("d_0")],
                outputs: vec![TypedReg::new("q_0", PlainType::int())],
            },
        ]),
    );
    let div_mod = LpvmModule {
        procs: vec![div_assert_proc],
    };
    verify_module(&div_mod, &[]).expect("checked_div is structurally well-formed LPVM_L");

    let assert_err = eval_proc(
        &div_mod,
        "checked_div",
        vec![RtVal::Int(-3), RtVal::Int(1)],
        16,
    )
    .expect_err("negative x_0 must fail runtime AssertCmp");
    assert_eq!(
        assert_err,
        EvalError::AssertionFailed {
            proc_name: "checked_div".into(),
            op: CmpOp::Ge,
            lhs: -3,
            rhs: 0,
        }
    );

    let div_err = eval_proc(
        &div_mod,
        "checked_div",
        vec![RtVal::Int(10), RtVal::Int(0)],
        16,
    )
    .expect_err("zero divisor must fail with DivisionByZero");
    assert_eq!(
        div_err,
        EvalError::DivisionByZero {
            proc_name: "checked_div".into()
        }
    );

    // 3. Step budget bounds non-terminating tail recursion (`specs/003` NEG-04).
    let loop_proc = LpvmProc::new(
        "stutter",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "stutter".into(),
            inputs: vec![LpvmVal::reg("n_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );
    let loop_mod = LpvmModule {
        procs: vec![loop_proc],
    };
    verify_module(&loop_mod, &[]).expect("stutter is structurally well-formed LPVM_L");
    let budget_err = eval_proc(&loop_mod, "stutter", vec![RtVal::Int(1)], 10)
        .expect_err("infinite recursion must halt at step_budget");
    assert_eq!(budget_err, EvalError::StepBudgetExceeded { budget: 10 });
}

#[test]
fn pos_reactor_conservation_unit_sum_and_unpack_pair_linear_resources() {
    // 1. `step_tag_Conservation` from `specs/002-reactor-ownership.md` `POS-04`:
    // exercises `1 ⊕ 1` (`Unrestricted(1 ⊕ 1)`) + `1 ⊕ Int` unit-erased `pack_inl( ; xfer_0)`.
    let unit_sum = PlainType::sum(PlainType::unit(), PlainType::unit());
    let maybe_int = PlainType::sum(PlainType::unit(), PlainType::int());

    let join_rcvr = LpvmProc::new(
        "join_rcvr",
        vec![
            TypedReg::new("rcvd_0", PlainType::int()),
            TypedReg::new("xfer_0", maybe_int.clone()),
        ],
        vec![TypedReg::new("rcvd_1", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "xfer_0".into(),
                tag_out: TypedReg::new("tag_x", PlainType::int()),
                sum_out: TypedReg::new("xfer_1", maybe_int.clone()),
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_x"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("rcvd_0")],
                outputs: vec![TypedReg::new("rcvd_1", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "xfer_1".into(),
                    out: Some(TypedReg::new("v_0", PlainType::int())),
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("rcvd_0"), LpvmVal::reg("v_0")],
                    outputs: vec![TypedReg::new("rcvd_1", PlainType::int())],
                },
            ]),
        ),
    );

    let step_conservation = LpvmProc::new(
        "step_tag_Conservation",
        vec![
            TypedReg::new("sent_0", PlainType::int()),
            TypedReg::new("rcvd_0", PlainType::int()),
            TypedReg::new("tick_0", unit_sum.clone()),
        ],
        vec![
            TypedReg::new("sent_1", PlainType::int()),
            TypedReg::new("rcvd_1", PlainType::int()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "tick_0".into(),
                tag_out: TypedReg::new("tag_t", PlainType::int()),
                sum_out: TypedReg::new("tick_1", unit_sum),
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_t"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("sent_0")],
                    outputs: vec![TypedReg::new("sent_1", PlainType::int())],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("xfer_0", maybe_int.clone()),
                },
                LpvmGoal::Call {
                    callee: "join_rcvr".into(),
                    inputs: vec![LpvmVal::reg("rcvd_0"), LpvmVal::reg("xfer_0")],
                    outputs: vec![TypedReg::new("rcvd_1", PlainType::int())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("sent_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("sent_1", PlainType::int())],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::IntLit(1)),
                    sum_out: TypedReg::new("xfer_0", maybe_int),
                },
                LpvmGoal::Call {
                    callee: "join_rcvr".into(),
                    inputs: vec![LpvmVal::reg("rcvd_0"), LpvmVal::reg("xfer_0")],
                    outputs: vec![TypedReg::new("rcvd_1", PlainType::int())],
                },
            ]),
        ),
    );

    let cons_mod = LpvmModule {
        procs: vec![join_rcvr, step_conservation],
    };
    verify_module(&cons_mod, &[]).expect("step_tag_Conservation must verify cleanly");

    let (idle_out, _) = eval_proc(
        &cons_mod,
        "step_tag_Conservation",
        vec![RtVal::Int(12), RtVal::Int(12), RtVal::Inl(None)],
        64,
    )
    .expect("idle tick must evaluate cleanly");
    assert_eq!(idle_out, vec![RtVal::Int(12), RtVal::Int(12)]);

    let (fire_out, _) = eval_proc(
        &cons_mod,
        "step_tag_Conservation",
        vec![RtVal::Int(12), RtVal::Int(12), RtVal::Inr(None)],
        64,
    )
    .expect("present tick must evaluate cleanly");
    assert_eq!(fire_out, vec![RtVal::Int(13), RtVal::Int(13)]);

    // 2. UnpackPair over linear `Buf ⊗ Handle`, consuming each component once.
    let buf = PlainType::resource("Buf");
    let handle = PlainType::resource("Handle");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let pair_ty = PlainType::tensor(buf.clone(), handle.clone());

    let consume_pair = LpvmProc::new(
        "consume_pair",
        vec![TypedReg::new("p_0", pair_ty)],
        vec![TypedReg::new("frozen_0", bytes.clone())],
        LpvmBody::done(vec![
            LpvmGoal::UnpackPair {
                pair_in: "p_0".into(),
                left_out: TypedReg::new("b_0", buf),
                right_out: TypedReg::new("h_0", handle),
            },
            LpvmGoal::PrimOp {
                op: "close_handle".into(),
                inputs: vec![LpvmVal::reg("h_0")],
                outputs: vec![],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("frozen_0", bytes)],
            },
        ]),
    );
    let pair_mod = LpvmModule {
        procs: vec![consume_pair],
    };
    verify_module(&pair_mod, &[]).expect("consume_pair must verify cleanly");
    let (outs, trace) = eval_proc(
        &pair_mod,
        "consume_pair",
        vec![RtVal::Pair(
            Box::new(RtVal::buf(3, vec![4, 5])),
            Box::new(RtVal::handle(8, "sock")),
        )],
        32,
    )
    .expect("consume_pair must evaluate cleanly");
    assert_eq!(outs, vec![RtVal::shared_bytes(vec![4, 5])]);
    assert_eq!(trace.frozen_bufs, vec![3]);
    assert_eq!(trace.closed_handles, vec![8]);
}

#[test]
fn neg_intra_goal_double_use_and_assert_cmp_never_consumes_linear_reg() {
    let buf = PlainType::resource("Buf");
    let externs = vec![ExternSig::new(
        "merge_into",
        vec![buf.clone(), buf.clone()],
        vec![buf.clone()],
    )];

    // Passing `b_0` twice in a single goal (`merge_into(b_0, b_0 ; b_1)`) -> E-LPVM-LINEAR-DOUBLE-USE.
    let self_merge = LpvmProc::new(
        "self_merge",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_1", buf.clone())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "merge_into".into(),
            inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("b_0")],
            outputs: vec![TypedReg::new("b_1", buf.clone())],
        }]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![self_merge],
        },
        &externs,
    )
    .expect_err("intra-goal aliased linear argument must fail");
    assert_has_diag(&diags, E_LPVM_LINEAR_DOUBLE_USE);

    // Passing a linear register to `AssertCmp` emits E-LPVM-TYPE-MISMATCH AND still flags E-LPVM-LINEAR-DROP
    // because `AssertCmp` never counts as consuming a linear resource.
    let launder = LpvmProc::new(
        "launder_via_assert",
        vec![TypedReg::new("b_0", buf)],
        vec![],
        LpvmBody::done(vec![LpvmGoal::AssertCmp {
            op: CmpOp::Eq,
            lhs: LpvmVal::reg("b_0"),
            rhs: LpvmVal::IntLit(0),
        }]),
    );
    let diags = verify_module(
        &LpvmModule {
            procs: vec![launder],
        },
        &[],
    )
    .expect_err("assert_cmp on linear register must fail both type and linear-drop checks");
    assert_has_diag(&diags, E_LPVM_TYPE_MISMATCH);
    assert_has_diag(&diags, E_LPVM_LINEAR_DROP);
}

#[test]
fn spec006_bytes_builtins_verify_and_eval_zero_copy() {
    use crate::{frozen_bytes_type, E_LPVM_ARITY_MISMATCH};

    let buf_ty = PlainType::resource("Buf");
    let bytes_ty = frozen_bytes_type();

    // POS-02 5-slot framer + PNG header byte read + eq_bytes + frozen wide-word `& 0xFF` masking:
    let frame_and_check = LpvmProc::new(
        "frame_and_check",
        vec![TypedReg::new("tag_0", PlainType::int())],
        vec![
            TypedReg::new("out_0", bytes_ty.clone()),
            TypedReg::new("png_b0", PlainType::int()),
            TypedReg::new("masked_neg", PlainType::int()),
            TypedReg::new("same_magic", PlainType::bool_ty()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::bytes(b"LAM\x01".to_vec())],
                outputs: vec![TypedReg::new("magic_0", bytes_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("magic_0")],
                outputs: vec![TypedReg::new("b_1", buf_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("tag_0")],
                outputs: vec![TypedReg::new("b_2", buf_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_2")],
                outputs: vec![TypedReg::new("out_0", bytes_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::bytes(b"\x89PNG\r\n\x1a\n".to_vec())],
                outputs: vec![TypedReg::new("png_0", bytes_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("png_0")],
                outputs: vec![TypedReg::new("png_len", PlainType::int())],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Eq,
                lhs: LpvmVal::reg("png_len"),
                rhs: LpvmVal::IntLit(8),
            },
            LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::reg("png_0"), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("png_b0", PlainType::int())],
            },
            // Wide signed word `-1` frozen into `!Bytes` masks to unsigned low octet `255` (`0xFF`):
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(-1)],
                outputs: vec![TypedReg::new("wb_0", buf_ty)],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("wb_0")],
                outputs: vec![TypedReg::new("ws_0", bytes_ty.clone())],
            },
            LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::reg("ws_0"), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("masked_neg", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "eq_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("magic_0"),
                    LpvmVal::bytes(b"LAM\x01".to_vec()),
                ],
                outputs: vec![TypedReg::new("same_magic", PlainType::bool_ty())],
            },
        ]),
    );

    let module = LpvmModule {
        procs: vec![frame_and_check],
    };
    verify_module(&module, &[]).expect("spec006 !Bytes primitives must verify cleanly");

    let (outs, trace) = eval_proc(&module, "frame_and_check", vec![RtVal::Int(0x7f)], 64)
        .expect("frame_and_check must evaluate cleanly");
    assert_eq!(
        outs,
        vec![
            RtVal::shared_bytes(vec![76, 65, 77, 1, 127]),
            RtVal::Int(0x89),
            RtVal::Int(255),
            RtVal::Bool(true),
        ]
    );
    // `const_bytes` allocates zero `live_bufs`; only the two `alloc_buf` + `freeze_buf` buffers appear.
    assert!(trace.live_bufs.is_empty());
    assert_eq!(trace.frozen_bufs, vec![1, 2]);

    // Out-of-bounds `get_byte` fails dynamically at runtime if unverified, and wrong types/arities fail verify_module:
    let bad_oob = LpvmModule {
        procs: vec![LpvmProc::new(
            "oob_read",
            vec![],
            vec![TypedReg::new("v_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::bytes(b"AB".to_vec()), LpvmVal::IntLit(2)],
                outputs: vec![TypedReg::new("v_0", PlainType::int())],
            }]),
        )],
    };
    verify_module(&bad_oob, &[]).expect("structural types match");
    assert_eq!(
        eval_proc(&bad_oob, "oob_read", vec![], 16).unwrap_err(),
        EvalError::IndexOutOfBounds {
            proc_name: "oob_read".into(),
            op: "get_byte".into(),
            index: 2,
            len: 2,
        }
    );

    let bad_sig = LpvmModule {
        procs: vec![LpvmProc::new(
            "bad_len_bytes",
            vec![],
            vec![TypedReg::new("n_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::IntLit(5)],
                    outputs: vec![TypedReg::new("n_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "eq_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"A".to_vec())],
                    outputs: vec![TypedReg::new("b_0", PlainType::bool_ty())],
                },
            ]),
        )],
    };
    let diags = verify_module(&bad_sig, &[]).expect_err("type/arity mismatch must fail");
    assert_has_diag(&diags, E_LPVM_TYPE_MISMATCH);
    assert_has_diag(&diags, E_LPVM_ARITY_MISMATCH);
}

#[test]
fn spec007_pos_01_and_pos_03_typed_host_registry_buf_lens_and_handle_lifecycle() {
    use std::cell::RefCell;
    use std::rc::Rc;

    use laminar_core::Span;

    use crate::{
        eval_proc_in_state, eval_proc_with_host, frozen_bytes_type, ExecState, HostBuf,
        HostHandle, HostRegistry, OwnedHandle, SharedBytes,
    };

    let buf_ty = PlainType::resource("Buf");
    let bytes_ty = frozen_bytes_type();
    let handle_ty = PlainType::resource("Handle");
    let receipt_ty = PlainType::resource("ClosedReceipt");

    // 1. POS-01: `seal_and_transmit(b_0 : Buf, seq_0 : Int ; crc_0 : Int)`
    let wire_tx: Rc<RefCell<Vec<Vec<i64>>>> = Rc::new(RefCell::new(Vec::new()));
    let audit_log: Rc<RefCell<Vec<i64>>> = Rc::new(RefCell::new(Vec::new()));
    let mut host = HostRegistry::new();

    host.register_buf_lens_to_int("crc32_buf", |_ctx, buf: &mut HostBuf<'_>| {
        assert_eq!(buf.id(), 1);
        let crc = buf
            .as_slice()
            .iter()
            .fold(0i64, |acc, &w| acc.wrapping_mul(31).wrapping_add(w));
        Ok(crc)
    })
    .expect("register crc32_buf");

    let wire_tx_cl = Rc::clone(&wire_tx);
    host.register_shared_bytes_to_unit("emit_frame", move |_ctx, pkt: SharedBytes| {
        wire_tx_cl.borrow_mut().push(pkt.to_vec());
        Ok(())
    })
    .expect("register emit_frame");

    let audit_cl = Rc::clone(&audit_log);
    host.register_int_to_int("record_audit_seq", move |_ctx, seq: i64| {
        let mut log = audit_cl.borrow_mut();
        log.push(seq);
        Ok(log.len() as i64)
    })
    .expect("register record_audit_seq");

    let extern_sigs = vec![
        ExternSig::new("crc32_buf", vec![buf_ty.clone()], vec![PlainType::int(), buf_ty.clone()]),
        ExternSig::new("emit_frame", vec![bytes_ty.clone()], vec![]),
        ExternSig::new("record_audit_seq", vec![PlainType::int()], vec![PlainType::int()]),
    ];
    host.validate_externs(&extern_sigs, |name| Span::point(format!("pos01:{name}"), 1, 1))
        .expect("all POS-01 host bindings match erased ExternSigs");

    let seal_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "seal_and_transmit",
            vec![
                TypedReg::new("b_0", buf_ty.clone()),
                TypedReg::new("seq_0", PlainType::int()),
            ],
            vec![TypedReg::new("crc_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "crc32_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("crc_0", PlainType::int()),
                        TypedReg::new("b_1", buf_ty.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("seq_0")],
                    outputs: vec![TypedReg::new("b_2", buf_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_2"), LpvmVal::reg("crc_0")],
                    outputs: vec![TypedReg::new("b_3", buf_ty)],
                },
                LpvmGoal::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_3")],
                    outputs: vec![TypedReg::new("pkt_0", bytes_ty)],
                },
                LpvmGoal::Call {
                    callee: "emit_frame".into(),
                    inputs: vec![LpvmVal::reg("pkt_0")],
                    outputs: vec![],
                },
                LpvmGoal::Call {
                    callee: "record_audit_seq".into(),
                    inputs: vec![LpvmVal::reg("seq_0")],
                    outputs: vec![TypedReg::new("_unused_0", PlainType::int())],
                },
            ]),
        )],
    };
    verify_module(&seal_mod, &extern_sigs).expect("seal_mod must pass Stage 5 verify_module");

    let (outs, trace) = eval_proc_with_host(
        &seal_mod,
        "seal_and_transmit",
        vec![RtVal::buf(1, vec![10, 20]), RtVal::Int(7)],
        64,
        &mut host,
    )
    .expect("POS-01 seal_and_transmit must execute cleanly");
    assert_eq!(outs, vec![RtVal::Int(330)]);
    assert_eq!(*wire_tx.borrow(), vec![vec![10, 20, 7, 330]]);
    assert_eq!(*audit_log.borrow(), vec![7]);
    assert_eq!(trace.frozen_bufs, vec![1]);
    assert!(trace.live_bufs.is_empty());

    // 2. POS-03: Handle minting, `Handle / Handle` lens + job finalization, receipt close, and shutdown drain.
    let mut handle_host = HostRegistry::new();
    handle_host
        .register_int_to_handle("open_audit_log", |ctx, chan_id| {
            Ok(ctx.alloc_handle(format!("audit:{chan_id}")))
        })
        .expect("register open_audit_log");
    handle_host
        .register_handle_lens_and_handle_to_unit(
            "archive_job_handle",
            |ctx, log: &mut HostHandle<'_>, job: OwnedHandle| {
                log.set_label(format!("{}+{}", log.label(), job.label()));
                ctx.close_handle_unit(job);
                Ok(())
            },
        )
        .expect("register archive_job_handle");

    let handle_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "audit_step",
            vec![TypedReg::new("job_0", handle_ty.clone())],
            vec![TypedReg::new("rec_0", receipt_ty)],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "open_audit_log".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("log_0", handle_ty.clone())],
                },
                LpvmGoal::Call {
                    callee: "archive_job_handle".into(),
                    inputs: vec![LpvmVal::reg("log_0"), LpvmVal::reg("job_0")],
                    outputs: vec![TypedReg::new("log_1", handle_ty)],
                },
                LpvmGoal::PrimOp {
                    op: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("log_1")],
                    outputs: vec![TypedReg::new("rec_0", PlainType::resource("ClosedReceipt"))],
                },
            ]),
        )],
    };

    let mut state = ExecState::new(64);
    let job_a = state.alloc_host_handle("job:A");
    let queued_job_b = state.alloc_host_handle("job:B");
    let queued_buf = state.alloc_host_buf(vec![99]);
    let step_outs = eval_proc_in_state(
        &handle_mod,
        "audit_step",
        vec![job_a],
        &mut state,
        Some(&mut handle_host),
    )
    .expect("audit_step must succeed");
    // Finalize returned receipt + drained queue items (`OQ-002-1`):
    state
        .finalize_value_capabilities(&step_outs[0])
        .expect("finalize receipt");
    state
        .finalize_value_capabilities(&queued_job_b)
        .expect("drain queued handle");
    state
        .finalize_value_capabilities(&queued_buf)
        .expect("drain queued buf");

    let final_trace = state.into_trace();
    assert!(final_trace.live_handles.is_empty());
    assert!(final_trace.live_bufs.is_empty());
    assert_eq!(final_trace.closed_handles, vec![1, 2, 4]);
    assert_eq!(final_trace.freed_bufs, vec![3]);
}

#[test]
fn spec007_neg_01_host_registry_link_and_shadow_diagnostics() {
    use laminar_core::Span;

    use crate::{
        frozen_bytes_type, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW, E_FFI_SIG_MISMATCH,
        E_FFI_UNBOUND_EXTERN,
    };

    let buf_ty = PlainType::resource("Buf");
    let mut host = HostRegistry::empty();

    // Built-ins and Flow intrinsics cannot be shadowed (`E-FFI-BUILTIN-SHADOW`):
    for reserved in ["len_buf", "const_bytes", "assert_lt", "uncons_buf"] {
        let diag = host
            .register_raw(
                ExternSig::new(reserved, vec![], vec![]),
                HostPurity::EffectRoot,
                |_ctx, _args| Ok(vec![]),
            )
            .expect_err("shadowing builtin/intrinsic must fail");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
    }

    // Bad `PureObserver` carrier indices must fail with `E-FFI-SIG-MISMATCH`:
    let bad_obs = host
        .register_raw(
            ExternSig::new("bad_obs", vec![PlainType::int()], vec![PlainType::int()]),
            HostPurity::PureObserver {
                carrier_in: 0,
                carrier_out: 0,
            },
            |_ctx, args| Ok(args),
        )
        .expect_err("non-linear PureObserver carrier must fail");
    assert_eq!(bad_obs.code, E_FFI_SIG_MISMATCH);

    // Register `crc32_buf` omitting residual `Buf` (`(Buf ; Int)` instead of `(Buf ; Int, Buf)`):
    host.register_owned_buf_to_int("crc32_buf", |ctx, b| {
        let len = b.len() as i64;
        ctx.consume_buf(b);
        Ok(len)
    })
    .expect("register consuming crc32_buf");

    let required = vec![
        ExternSig::new("tx_packet", vec![frozen_bytes_type()], vec![]),
        ExternSig::new(
            "crc32_buf",
            vec![buf_ty.clone()],
            vec![PlainType::int(), buf_ty],
        ),
    ];
    let diags = host
        .validate_externs(&required, |name| Span::point(format!("{name}.lam"), 1, 1))
        .expect_err("unbound tx_packet and mismatched crc32_buf must fail");
    assert_eq!(diags.len(), 2);
    assert_eq!(diags[0].code, E_FFI_UNBOUND_EXTERN);
    assert_eq!(diags[1].code, E_FFI_SIG_MISMATCH);
}

#[test]
fn spec007_neg_02_layer2_host_linear_ledger_catches_all_violation_classes() {
    use laminar_core::Span;

    use crate::{
        eval_proc_with_host, HostLinearityViolation, HostPurity, HostRegistry, HostTrap, OwnedBuf,
        ResTag, E_FFI_LINEAR_VIOLATION, E_FFI_TYPE_MISMATCH,
    };

    let buf_ty = PlainType::resource("Buf");
    let pair_buf_ty = PlainType::tensor(buf_ty.clone(), buf_ty.clone());

    let mut host = HostRegistry::new();

    // 1. Leaked linear input (`discard_badly`: drops `RtVal::Buf` without `ctx.consume_buf`)
    host.register_raw(
        ExternSig::new("discard_badly", vec![buf_ty.clone()], vec![]),
        HostPurity::EffectRoot,
        |_ctx, _args| Ok(vec![]),
    )
    .unwrap();

    // 2. Aliased linear return (`dup_badly`: clones `Buf#1` into both pair slots)
    host.register_raw(
        ExternSig::new("dup_badly", vec![buf_ty.clone()], vec![pair_buf_ty.clone()]),
        HostPurity::EffectRoot,
        |_ctx, mut args| {
            let b = args.pop().unwrap();
            Ok(vec![RtVal::Pair(Box::new(b.clone()), Box::new(b))])
        },
    )
    .unwrap();

    // 3. Use-after-finalize resurrection (`resurrect_badly`: calls `consume_buf` AND returns `#1`)
    host.register_raw(
        ExternSig::new("resurrect_badly", vec![buf_ty.clone()], vec![buf_ty.clone()]),
        HostPurity::EffectRoot,
        |ctx, mut args| {
            if let Some(RtVal::Buf { id, data }) = args.pop() {
                let _ = ctx.consume_buf(OwnedBuf { id, data: data.clone() });
                Ok(vec![RtVal::Buf { id, data }])
            } else {
                unreachable!()
            }
        },
    )
    .unwrap();

    // 4. Forged capability ID (`forge_badly`: returns untracked `Buf#999`)
    host.register_raw(
        ExternSig::new("forge_badly", vec![], vec![buf_ty.clone()]),
        HostPurity::EffectRoot,
        |_ctx, _args| Ok(vec![RtVal::buf(999, vec![1, 2, 3])]),
    )
    .unwrap();

    // 5. Ambient finalization (`ambient_badly`: attempts to finalize `Buf#42` not in `L_in`)
    host.register_raw(
        ExternSig::new("ambient_badly", vec![], vec![]),
        HostPurity::EffectRoot,
        |ctx, _args| {
            let _ = ctx.consume_buf(OwnedBuf {
                id: 42,
                data: vec![],
            });
            Ok(vec![])
        },
    )
    .unwrap();

    // 6. Explicit HostTrap and wrong output type (`E-FFI-TYPE-MISMATCH`)
    host.register_raw(
        ExternSig::new("trap_now", vec![], vec![]),
        HostPurity::EffectRoot,
        |_ctx, _args| Err(HostTrap::new("socket reset")),
    )
    .unwrap();
    host.register_raw(
        ExternSig::new("wrong_ret_ty", vec![], vec![PlainType::int()]),
        HostPurity::EffectRoot,
        |_ctx, _args| Ok(vec![RtVal::Bool(true)]),
    )
    .unwrap();

    let run_single = |callee: &str, ins: Vec<TypedReg>, outs: Vec<TypedReg>, args: Vec<RtVal>, h: &mut HostRegistry| {
        let call_ins = ins.iter().map(|r| LpvmVal::reg(r.name.clone())).collect();
        let m = LpvmModule {
            procs: vec![LpvmProc::new(
                "entry",
                ins,
                outs.clone(),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: callee.into(),
                    inputs: call_ins,
                    outputs: outs,
                }]),
            )],
        };
        eval_proc_with_host(&m, "entry", args, 16, h)
    };

    // Assert 1: LeakedInput
    let err_leak = run_single(
        "discard_badly",
        vec![TypedReg::new("b_0", buf_ty.clone())],
        vec![],
        vec![RtVal::buf(1, vec![10])],
        &mut host,
    )
    .unwrap_err();
    assert_eq!(
        err_leak,
        EvalError::HostLinearityViolation {
            proc_name: "entry".into(),
            extern_name: "discard_badly".into(),
            violation: HostLinearityViolation::LeakedInput {
                res: ResTag::Buf,
                id: 1,
            },
        }
    );
    let diag_leak = err_leak
        .to_ffi_diagnostic(Span::point("leaky_host.lam", 4, 3))
        .expect("must render E-FFI-LINEAR-VIOLATION diagnostic");
    assert_eq!(diag_leak.code, E_FFI_LINEAR_VIOLATION);

    // Assert 2: AliasedReturn
    let err_alias = run_single(
        "dup_badly",
        vec![TypedReg::new("b_0", buf_ty.clone())],
        vec![TypedReg::new("p_0", pair_buf_ty)],
        vec![RtVal::buf(1, vec![10])],
        &mut host,
    )
    .unwrap_err();
    assert_eq!(
        err_alias,
        EvalError::HostLinearityViolation {
            proc_name: "entry".into(),
            extern_name: "dup_badly".into(),
            violation: HostLinearityViolation::AliasedReturn {
                res: ResTag::Buf,
                id: 1,
                count: 2,
            },
        }
    );

    // Assert 3: ResurrectedFinalized
    let err_res = run_single(
        "resurrect_badly",
        vec![TypedReg::new("b_0", buf_ty.clone())],
        vec![TypedReg::new("b_1", buf_ty.clone())],
        vec![RtVal::buf(1, vec![10])],
        &mut host,
    )
    .unwrap_err();
    assert_eq!(
        err_res,
        EvalError::HostLinearityViolation {
            proc_name: "entry".into(),
            extern_name: "resurrect_badly".into(),
            violation: HostLinearityViolation::ResurrectedFinalized {
                res: ResTag::Buf,
                id: 1,
            },
        }
    );

    // Assert 4: ForgedOrStashed
    let err_forge = run_single(
        "forge_badly",
        vec![],
        vec![TypedReg::new("b_0", buf_ty)],
        vec![],
        &mut host,
    )
    .unwrap_err();
    assert_eq!(
        err_forge,
        EvalError::HostLinearityViolation {
            proc_name: "entry".into(),
            extern_name: "forge_badly".into(),
            violation: HostLinearityViolation::ForgedOrStashed {
                res: ResTag::Buf,
                id: 999,
            },
        }
    );

    // Assert 5: AmbientFinalization
    let err_amb = run_single("ambient_badly", vec![], vec![], vec![], &mut host).unwrap_err();
    assert_eq!(
        err_amb,
        EvalError::HostLinearityViolation {
            proc_name: "entry".into(),
            extern_name: "ambient_badly".into(),
            violation: HostLinearityViolation::AmbientFinalization {
                res: ResTag::Buf,
                id: 42,
            },
        }
    );

    // Assert 6: HostTrap & HostTypeMismatch (`E-FFI-TYPE-MISMATCH`)
    assert_eq!(
        run_single("trap_now", vec![], vec![], vec![], &mut host).unwrap_err(),
        EvalError::HostTrap {
            proc_name: "entry".into(),
            extern_name: "trap_now".into(),
            message: "socket reset".into(),
        }
    );
    let err_ty = run_single(
        "wrong_ret_ty",
        vec![],
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![],
        &mut host,
    )
    .unwrap_err();
    assert_eq!(
        err_ty
            .to_ffi_diagnostic(Span::point("bad_ty.lam", 1, 1))
            .unwrap()
            .code,
        E_FFI_TYPE_MISMATCH
    );
}

#[test]
fn spec009_bytes_view_zero_copy_sharing_equality_hash_and_empty_normalization() {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    use crate::{BytesView, SharedBytes};

    let hash_of = |v: &BytesView| {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    };

    let parent = BytesView::from_bytes(b"HEADER_PAYLOAD");
    assert_eq!(parent.len(), 14);
    assert!(!parent.is_empty());

    // Non-empty subslice shares underlying Arc<[i64]> in O(1).
    let sliced = parent.subslice(7, 7);
    assert!(sliced.shares_storage(&parent));
    assert_eq!(sliced.as_slice(), &[80, 65, 89, 76, 79, 65, 68]);

    // Deref<Target = [i64]>, AsRef<[i64]>, From<Vec<i64>>, From<&[u8]>
    let collected: Vec<i64> = sliced.iter().copied().collect();
    assert_eq!(collected, sliced.to_vec());
    assert_eq!(sliced.as_ref(), collected.as_slice());

    // Distinct backing Arc with identical logical contents compares equal and hashes identically.
    let literal = BytesView::from(b"PAYLOAD".as_slice());
    assert!(!sliced.shares_storage(&literal));
    assert_eq!(sliced, literal);
    assert_eq!(hash_of(&sliced), hash_of(&literal));

    // Nested flat composition: slice(slice(parent, 2, 12), 5, 7) == b"PAYLOAD" and shares parent Arc.
    let mid = parent.subslice(2, 12);
    let nested = mid.subslice(5, 7);
    assert!(nested.shares_storage(&parent));
    assert_eq!(nested, literal);

    // Zero-length views normalize to BytesView::empty() and release parent storage.
    let zero_sub = parent.try_subslice(4, 0).expect("valid 0-len subslice");
    assert!(zero_sub.is_empty());
    assert!(!zero_sub.shares_storage(&parent));
    assert!(zero_sub.shares_storage(&BytesView::empty()));
    assert!(BytesView::from_vec(vec![]).shares_storage(&BytesView::empty()));
    assert!(BytesView::from_bytes(&[]).shares_storage(&BytesView::empty()));
    assert!(BytesView::default().is_empty());

    // Overflow-safe bounds checking on try_subslice.
    assert_eq!(parent.try_subslice(usize::MAX, 1), None);
    assert_eq!(parent.try_subslice(14, 1), None);
    assert_eq!(parent.try_subslice(14, 0), Some(BytesView::empty()));

    // SharedBytes ergonomics & O(1) view conversion.
    let sb = SharedBytes::from_view(sliced.clone());
    assert_eq!(sb.len(), 7);
    assert!(!sb.is_empty());
    assert_eq!(sb.as_view(), &sliced);
    assert_eq!(sb.as_slice(), sliced.as_slice());
    let rt = sb.into_rtval();
    assert!(rt.as_bytes_view().unwrap().shares_storage(&parent));
}

#[test]
fn spec009_slice_bytes_builtin_verify_shadow_eval_and_overflow_bounds() {
    use laminar_core::Span;

    use crate::{
        frozen_bytes_type, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW, E_LPVM_ARITY_MISMATCH,
        E_LPVM_TYPE_MISMATCH,
    };

    let bytes_ty = frozen_bytes_type();
    let buf_ty = PlainType::resource("Buf");

    // 1. HostRegistry cannot shadow `slice_bytes` (`E-FFI-BUILTIN-SHADOW`).
    let mut host = HostRegistry::new();
    let shadow_diag = host
        .register_raw(
            ExternSig::new(
                "slice_bytes",
                vec![bytes_ty.clone(), PlainType::int(), PlainType::int()],
                vec![bytes_ty.clone()],
            ),
            HostPurity::Pure,
            |_ctx, args| Ok(vec![args[0].clone()]),
        )
        .expect_err("registering slice_bytes in HostRegistry must fail");
    assert_eq!(shadow_diag.code, E_FFI_BUILTIN_SHADOW);

    // 2. Stage 5 verify_module accepts valid `slice_bytes` and rejects bad types/arity.
    let valid_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "nested_slice",
            vec![TypedReg::new("pkt_0", bytes_ty.clone())],
            vec![TypedReg::new("ok_0", PlainType::bool_ty())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![
                        LpvmVal::reg("pkt_0"),
                        LpvmVal::IntLit(2),
                        LpvmVal::IntLit(12),
                    ],
                    outputs: vec![TypedReg::new("mid_0", bytes_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![
                        LpvmVal::reg("mid_0"),
                        LpvmVal::IntLit(5),
                        LpvmVal::IntLit(7),
                    ],
                    outputs: vec![TypedReg::new("pay_0", bytes_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "eq_bytes".into(),
                    inputs: vec![LpvmVal::reg("pay_0"), LpvmVal::bytes(b"PAYLOAD".to_vec())],
                    outputs: vec![TypedReg::new("ok_0", PlainType::bool_ty())],
                },
            ]),
        )],
    };
    verify_module(&valid_mod, &[]).expect("valid slice_bytes module must verify");

    let bad_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "bad_slice",
            vec![TypedReg::new("b_0", buf_ty.clone())],
            vec![TypedReg::new("out_0", bytes_ty.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(0), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", bytes_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"AB".to_vec())],
                    outputs: vec![TypedReg::new("bad_1", bytes_ty.clone())],
                },
            ]),
        )],
    };
    let diags = verify_module(&bad_mod, &[]).expect_err("invalid slice_bytes must fail verify");
    assert_has_diag(&diags, E_LPVM_TYPE_MISMATCH);
    assert_has_diag(&diags, E_LPVM_ARITY_MISMATCH);

    // 3. Zero-copy nested runtime evaluation + empty slice normalization.
    let input = RtVal::shared_bytes(b"HEADER_PAYLOAD".iter().map(|&b| i64::from(b)).collect::<Vec<_>>());
    let (outs, _) = eval_proc(&valid_mod, "nested_slice", vec![input], 32)
        .expect("nested slice_bytes must evaluate cleanly");
    assert_eq!(outs, vec![RtVal::Bool(true)]);

    // Direct slice return shares storage when non-empty and drops backing Arc when n == 0.
    let slice_ret_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "slice_ret",
            vec![
                TypedReg::new("pkt_0", bytes_ty.clone()),
                TypedReg::new("off_0", PlainType::int()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", bytes_ty.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::reg("off_0"),
                    LpvmVal::reg("n_0"),
                ],
                outputs: vec![TypedReg::new("out_0", bytes_ty)],
            }]),
        )],
    };
    verify_module(&slice_ret_mod, &[]).unwrap();

    let pkt = RtVal::shared_bytes(b"LAM\x01\xde\xad".iter().map(|&b| i64::from(b)).collect::<Vec<_>>());
    let (non_empty, _) = eval_proc(
        &slice_ret_mod,
        "slice_ret",
        vec![pkt.clone(), RtVal::Int(4), RtVal::Int(2)],
        16,
    )
    .unwrap();
    assert_eq!(non_empty[0].as_frozen_bytes(), Some(&[0xde, 0xad][..]));
    assert!(non_empty[0]
        .as_bytes_view()
        .unwrap()
        .shares_storage(pkt.as_bytes_view().unwrap()));

    let (empty_out, _) = eval_proc(
        &slice_ret_mod,
        "slice_ret",
        vec![pkt.clone(), RtVal::Int(4), RtVal::Int(0)],
        16,
    )
    .unwrap();
    assert_eq!(empty_out[0].as_frozen_bytes(), Some(&[][..]));
    assert!(!empty_out[0]
        .as_bytes_view()
        .unwrap()
        .shares_storage(pkt.as_bytes_view().unwrap()));

    // 4. Overflow-free IndexOutOfBounds checks (off < 0, n < 0, off + n > len, i64::MAX + 1).
    assert_eq!(
        eval_proc(
            &slice_ret_mod,
            "slice_ret",
            vec![pkt.clone(), RtVal::Int(-1), RtVal::Int(1)],
            16,
        )
        .unwrap_err(),
        EvalError::IndexOutOfBounds {
            proc_name: "slice_ret".into(),
            op: "slice_bytes".into(),
            index: -1,
            len: 6,
        }
    );
    assert_eq!(
        eval_proc(
            &slice_ret_mod,
            "slice_ret",
            vec![pkt.clone(), RtVal::Int(0), RtVal::Int(-2)],
            16,
        )
        .unwrap_err(),
        EvalError::IndexOutOfBounds {
            proc_name: "slice_ret".into(),
            op: "slice_bytes".into(),
            index: -2,
            len: 6,
        }
    );
    assert_eq!(
        eval_proc(
            &slice_ret_mod,
            "slice_ret",
            vec![pkt.clone(), RtVal::Int(4), RtVal::Int(3)],
            16,
        )
        .unwrap_err(),
        EvalError::IndexOutOfBounds {
            proc_name: "slice_ret".into(),
            op: "slice_bytes".into(),
            index: 7,
            len: 6,
        }
    );
    assert_eq!(
        eval_proc(
            &slice_ret_mod,
            "slice_ret",
            vec![pkt, RtVal::Int(i64::MAX), RtVal::Int(1)],
            16,
        )
        .unwrap_err(),
        EvalError::IndexOutOfBounds {
            proc_name: "slice_ret".into(),
            op: "slice_bytes".into(),
            index: i64::MAX,
            len: 6,
        }
    );
    let _ = Span::synthetic("unused");
}

#[test]
fn spec008_layer3_host_contract_monitors_pos_and_neg_with_blame_and_precedence() {
    use std::cell::Cell;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    use laminar_core::{LinTerm, PosTerm, ProcContracts, RelAtom, Span};

    use crate::{
        eval_proc_with_host, eval_proc_with_host_contracts, eval_rel_atom_i128,
        extract_val_measures, frozen_bytes_type, ContractBlame, ContractCheckMode, HostBuf,
        HostLinearityViolation, HostPurity, HostRegistry, OwnedBuf, PreCallSnapshot, ResTag,
        SharedBytes, ZipVal, E_FFI_CONTRACT_VIOLATION, E_FFI_LINEAR_VIOLATION,
    };

    let bytes_ty = frozen_bytes_type();
    let buf_ty = PlainType::resource("Buf");
    let int_ty = PlainType::int();

    // 0. ValMeasures & i128 overflow-free RelAtom evaluation (`i64::MAX + 1`).
    let zip_val = RtVal::Zipper(ZipVal::Next {
        head: Box::new(RtVal::Int(1)),
        rest: Box::new(ZipVal::Next {
            head: Box::new(RtVal::Int(2)),
            rest: Box::new(ZipVal::Here { tail: vec![] }),
        }),
    });
    assert_eq!(extract_val_measures(&zip_val).depth, Some(2));
    assert_eq!(
        extract_val_measures(&RtVal::List(vec![RtVal::Int(1), RtVal::Int(2)])).len,
        Some(2)
    );
    let max_snap = PreCallSnapshot::capture(&[RtVal::Int(i64::MAX)]);
    let no_wrap_atom = RelAtom {
        op: CmpOp::Eq,
        lhs: LinTerm::Base(PosTerm::Var("out_0".into())),
        rhs: LinTerm::VarOffset {
            reg: "in_0".into(),
            offset: 1,
        },
    };
    let (holds, lhs_i128, rhs_i128) =
        eval_rel_atom_i128(&no_wrap_atom, &max_snap, &[RtVal::Int(i64::MAX)])
            .expect("i128 evaluation must succeed");
    assert!(!holds);
    assert_eq!(lhs_i128, i128::from(i64::MAX));
    assert_eq!(rhs_i128, i128::from(i64::MAX) + 1);

    // Build shared contract map for POS-01..03 and NEG-01..04.
    let mut contracts = BTreeMap::new();
    contracts.insert(
        "read_u16_be".to_string(),
        ProcContracts {
            requires: vec![
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Const(0)),
                    rhs: LinTerm::Base(PosTerm::Var("in_1".into())),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::VarOffset {
                        reg: "in_1".into(),
                        offset: 2,
                    },
                    rhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "in_0".into(),
                    }),
                },
            ],
            ensures: vec![
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Const(0)),
                    rhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                    rhs: LinTerm::Base(PosTerm::Const(65535)),
                },
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "append_varint".to_string(),
        ProcContracts {
            requires: vec![RelAtom {
                op: CmpOp::Le,
                lhs: LinTerm::Base(PosTerm::Const(0)),
                rhs: LinTerm::Base(PosTerm::Var("in_1".into())),
            }],
            ensures: vec![
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Const(1)),
                    rhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                    rhs: LinTerm::Base(PosTerm::Const(10)),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 1,
                    },
                    rhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                    rhs: LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 10,
                    },
                },
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "compress_and_freeze".to_string(),
        ProcContracts {
            requires: vec![RelAtom {
                op: CmpOp::Le,
                lhs: LinTerm::Base(PosTerm::Const(1)),
                rhs: LinTerm::Base(PosTerm::Measure {
                    measure: "len".into(),
                    reg: "in_0".into(),
                }),
            }],
            ensures: vec![
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Const(1)),
                    rhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_0".into(),
                    }),
                },
                RelAtom {
                    op: CmpOp::Le,
                    lhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_0".into(),
                    }),
                    rhs: LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 8,
                    },
                },
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "append_u32_be".to_string(),
        ProcContracts {
            requires: vec![],
            ensures: vec![
                RelAtom {
                    op: CmpOp::Eq,
                    lhs: LinTerm::Base(PosTerm::Var("out_0".into())),
                    rhs: LinTerm::Base(PosTerm::Const(4)),
                },
                RelAtom {
                    op: CmpOp::Eq,
                    lhs: LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                    rhs: LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 4,
                    },
                },
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "buggy_consume_and_score".to_string(),
        ProcContracts {
            requires: vec![],
            ensures: vec![RelAtom {
                op: CmpOp::Le,
                lhs: LinTerm::Base(PosTerm::Const(1)),
                rhs: LinTerm::Base(PosTerm::Var("out_0".into())),
            }],
            decreases: None,
        },
    );

    let read_u16_called = Rc::new(Cell::new(false));
    let read_u16_called_cl = Rc::clone(&read_u16_called);
    let return_bad_u16 = Rc::new(Cell::new(false));
    let return_bad_u16_cl = Rc::clone(&return_bad_u16);

    let mut host = HostRegistry::new();
    host.register_raw(
        ExternSig::new(
            "read_u16_be",
            vec![bytes_ty.clone(), int_ty.clone()],
            vec![int_ty.clone()],
        ),
        HostPurity::EffectRoot,
        move |_ctx, args| {
            read_u16_called_cl.set(true);
            if return_bad_u16_cl.get() {
                return Ok(vec![RtVal::Int(-1)]);
            }
            let pkt = args[0].as_frozen_bytes().unwrap();
            let off = match args[1] {
                RtVal::Int(n) => n as usize,
                _ => unreachable!(),
            };
            let val = ((pkt[off] & 0xFF) << 8) | (pkt[off + 1] & 0xFF);
            Ok(vec![RtVal::Int(val)])
        },
    )
    .unwrap();

    host.register_raw(
        ExternSig::new(
            "append_varint",
            vec![buf_ty.clone(), int_ty.clone()],
            vec![int_ty.clone(), buf_ty.clone()],
        ),
        HostPurity::EffectRoot,
        |_ctx, mut args| {
            let x = match args.pop().unwrap() {
                RtVal::Int(v) => v as u64,
                _ => unreachable!(),
            };
            let (id, mut data) = match args.pop().unwrap() {
                RtVal::Buf { id, data } => (id, data),
                _ => unreachable!(),
            };
            let mut hb = HostBuf::new(id, &mut data);
            let mut rem = x;
            let mut written = 0i64;
            loop {
                let byte = (rem & 0x7F) as i64;
                rem >>= 7;
                if rem == 0 {
                    hb.as_mut_vec().push(byte);
                    written += 1;
                    break;
                }
                hb.as_mut_vec().push(byte | 0x80);
                written += 1;
            }
            Ok(vec![RtVal::Int(written), RtVal::Buf { id, data }])
        },
    )
    .unwrap();

    host.register_raw(
        ExternSig::new(
            "compress_and_freeze",
            vec![buf_ty.clone()],
            vec![bytes_ty.clone()],
        ),
        HostPurity::EffectRoot,
        |ctx, mut args| {
            let (id, data) = match args.pop().unwrap() {
                RtVal::Buf { id, data } => (id, data),
                _ => unreachable!(),
            };
            let raw = ctx.consume_buf(OwnedBuf { id, data });
            let compressed = SharedBytes::from_words(vec![raw.len() as i64, raw[0]]);
            Ok(vec![compressed.into_rtval()])
        },
    )
    .unwrap();

    host.register_raw(
        ExternSig::new(
            "append_u32_be",
            vec![buf_ty.clone(), int_ty.clone()],
            vec![int_ty.clone(), buf_ty.clone()],
        ),
        HostPurity::EffectRoot,
        |_ctx, mut args| {
            let _x = args.pop().unwrap();
            let (id, mut data) = match args.pop().unwrap() {
                RtVal::Buf { id, data } => (id, data),
                _ => unreachable!(),
            };
            // Bug: pushes only 2 words instead of 4, while returning 4.
            data.push(0);
            data.push(1);
            Ok(vec![RtVal::Int(4), RtVal::Buf { id, data }])
        },
    )
    .unwrap();

    host.register_raw(
        ExternSig::new(
            "buggy_consume_and_score",
            vec![buf_ty.clone()],
            vec![int_ty.clone()],
        ),
        HostPurity::EffectRoot,
        |_ctx, _args| {
            // Drops `Buf` without `ctx.consume_buf` AND returns -5 (violating `1 <= out_0`).
            Ok(vec![RtVal::Int(-5)])
        },
    )
    .unwrap();

    // POS-01: `read_u16_be(b"\x01\xbb", 0)` -> `443` under `EnsuresOnly`.
    let pos01_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "parse_port",
            vec![
                TypedReg::new("pkt_0", bytes_ty.clone()),
                TypedReg::new("off_0", int_ty.clone()),
            ],
            vec![TypedReg::new("port_0", int_ty.clone())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "read_u16_be".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("off_0")],
                outputs: vec![TypedReg::new("port_0", int_ty.clone())],
            }]),
        )],
    };
    let pkt_2b = RtVal::shared_bytes(vec![0x01, 0xbb]);
    let (outs01, _) = eval_proc_with_host_contracts(
        &pos01_mod,
        "parse_port",
        vec![pkt_2b.clone(), RtVal::Int(0)],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::EnsuresOnly,
    )
    .expect("POS-01 read_u16_be must pass ensures");
    assert_eq!(outs01, vec![RtVal::Int(443)]);

    // POS-02: `append_varint` in-place `Buf / Buf` mutation verified against `PreCallSnapshot`.
    let pos02_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "frame_with_varint",
            vec![
                TypedReg::new("b_0", buf_ty.clone()),
                TypedReg::new("x_0", int_ty.clone()),
            ],
            vec![TypedReg::new("out_0", bytes_ty.clone())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "append_varint".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("x_0")],
                    outputs: vec![
                        TypedReg::new("written_0", int_ty.clone()),
                        TypedReg::new("b_1", buf_ty.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("out_0", bytes_ty.clone())],
                },
            ]),
        )],
    };
    let (outs02, trace02) = eval_proc_with_host_contracts(
        &pos02_mod,
        "frame_with_varint",
        vec![RtVal::buf(1, vec![0xAA, 0xBB, 0xCC]), RtVal::Int(300)],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::RequiresAndEnsures,
    )
    .expect("POS-02 append_varint must pass PreCallSnapshot lens ensures");
    assert_eq!(
        outs02[0].as_frozen_bytes(),
        Some(&[0xAA, 0xBB, 0xCC, 0xAC, 0x02][..])
    );
    assert_eq!(trace02.frozen_bufs, vec![1]);
    assert!(trace02.live_bufs.is_empty());

    // POS-03: `compress_and_freeze` consumes `Buf#1`, yet `PreCallSnapshot` preserves `len(in_0) = 4`.
    let pos03_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "compress_packet",
            vec![TypedReg::new("b_0", buf_ty.clone())],
            vec![TypedReg::new("out_0", bytes_ty.clone())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "compress_and_freeze".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("out_0", bytes_ty)],
            }]),
        )],
    };
    let (outs03, trace03) = eval_proc_with_host_contracts(
        &pos03_mod,
        "compress_packet",
        vec![RtVal::buf(1, vec![10, 10, 10, 10])],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::EnsuresOnly,
    )
    .expect("POS-03 compress_and_freeze must pass post-consumption ensures");
    assert_eq!(outs03[0].as_frozen_bytes(), Some(&[4, 10][..]));
    assert_eq!(trace03.freed_bufs, vec![1]);
    assert!(trace03.live_bufs.is_empty());

    // NEG-01: Buggy host scalar return `-1` triggers `E-FFI-CONTRACT-VIOLATION` (`ContractBlame::Host`).
    return_bad_u16.set(true);
    let err_neg01 = eval_proc_with_host_contracts(
        &pos01_mod,
        "parse_port",
        vec![pkt_2b, RtVal::Int(0)],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::EnsuresOnly,
    )
    .unwrap_err();
    match &err_neg01 {
        EvalError::HostContractViolation(v) => {
            assert_eq!(v.proc_name, "parse_port");
            assert_eq!(v.extern_name, "read_u16_be");
            assert_eq!(v.blame, ContractBlame::Host);
            assert_eq!((v.lhs_val, v.rhs_val), (0, -1));
            assert_eq!(v.witness, "len(in_0) = 2, in_1 = 0, out_0 = -1");
        }
        other => panic!("expected HostContractViolation, got {other:?}"),
    }
    let diag01 = err_neg01
        .to_ffi_diagnostic(Span::point("bad_scalar_return.lam", 1, 1))
        .expect("HostContractViolation must render Diagnostic");
    assert_eq!(diag01.code, E_FFI_CONTRACT_VIOLATION);
    assert!(diag01.format_block().contains("len(in_0) = 2, in_1 = 0, out_0 = -1"));
    assert!(!diag01.to_json_line().contains('\n'));
    return_bad_u16.set(false);

    // NEG-02: Buggy `Buf / Buf` lens pushes 2 words instead of 4 (`5 == 7` is false).
    let neg02_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "encode_into",
            vec![
                TypedReg::new("b_0", buf_ty.clone()),
                TypedReg::new("x_0", int_ty.clone()),
            ],
            vec![TypedReg::new("b_1", buf_ty.clone())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "append_u32_be".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("x_0")],
                outputs: vec![
                    TypedReg::new("n_0", int_ty.clone()),
                    TypedReg::new("b_1", buf_ty.clone()),
                ],
            }]),
        )],
    };
    let err_neg02 = eval_proc_with_host_contracts(
        &neg02_mod,
        "encode_into",
        vec![RtVal::buf(1, vec![1, 2, 3]), RtVal::Int(300)],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::EnsuresOnly,
    )
    .unwrap_err();
    match &err_neg02 {
        EvalError::HostContractViolation(v) => {
            assert_eq!(v.blame, ContractBlame::Host);
            assert_eq!((v.lhs_val, v.rhs_val), (5, 7));
            assert_eq!(v.witness, "len(in_0) = 3, in_1 = 300, out_0 = 4, len(out_1) = 5");
        }
        other => panic!("expected HostContractViolation, got {other:?}"),
    }

    // NEG-03: Layer-2 `E-FFI-LINEAR-VIOLATION` takes precedence over Layer-3 `E-FFI-CONTRACT-VIOLATION`.
    let neg03_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "run_buggy",
            vec![TypedReg::new("b_0", buf_ty)],
            vec![TypedReg::new("n_0", int_ty)],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "buggy_consume_and_score".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("n_0", PlainType::int())],
            }]),
        )],
    };
    let err_neg03 = eval_proc_with_host_contracts(
        &neg03_mod,
        "run_buggy",
        vec![RtVal::buf(1, vec![7])],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::EnsuresOnly,
    )
    .unwrap_err();
    assert_eq!(
        err_neg03,
        EvalError::HostLinearityViolation {
            proc_name: "run_buggy".into(),
            extern_name: "buggy_consume_and_score".into(),
            violation: HostLinearityViolation::LeakedInput {
                res: ResTag::Buf,
                id: 1,
            },
        }
    );
    assert_eq!(
        err_neg03
            .to_ffi_diagnostic(Span::point("drop.lam", 1, 1))
            .unwrap()
            .code,
        E_FFI_LINEAR_VIOLATION
    );

    // NEG-04: `RequiresAndEnsures` catches caller `requires` violation BEFORE `host.invoke` runs.
    read_u16_called.set(false);
    let err_neg04 = eval_proc_with_host_contracts(
        &pos01_mod,
        "parse_port",
        vec![
            RtVal::shared_bytes(vec![i64::from(b'H'), i64::from(b'I')]),
            RtVal::Int(10),
        ],
        32,
        &mut host,
        &contracts,
        ContractCheckMode::RequiresAndEnsures,
    )
    .unwrap_err();
    assert!(!read_u16_called.get(), "host callback must not run on requires violation");
    match &err_neg04 {
        EvalError::HostContractViolation(v) => {
            assert_eq!(v.proc_name, "parse_port");
            assert_eq!(v.extern_name, "read_u16_be");
            assert_eq!(v.blame, ContractBlame::Caller);
            assert_eq!((v.lhs_val, v.rhs_val), (12, 2));
            assert_eq!(v.witness, "len(in_0) = 2, in_1 = 10");
        }
        other => panic!("expected caller HostContractViolation, got {other:?}"),
    }
    let diag04 = err_neg04
        .to_ffi_diagnostic(Span::point("unverified_caller.lam", 5, 1))
        .unwrap();
    assert_eq!(diag04.code, E_FFI_CONTRACT_VIOLATION);
    assert!(diag04.format_block().contains("Unverified caller `parse_port` violated precondition"));

    // Verify `HostRegistry::attach_contracts` + `ContractCheckMode::Disabled` + `eval_proc_with_host`.
    host.attach_contracts(&contracts);
    assert!(host.contract_for("read_u16_be").is_some());
    assert_eq!(host.contract_mode(), ContractCheckMode::EnsuresOnly);
    host.set_contract_mode(ContractCheckMode::Disabled);
    return_bad_u16.set(true);
    let (disabled_outs, _) = eval_proc_with_host(
        &pos01_mod,
        "parse_port",
        vec![
            RtVal::shared_bytes(vec![i64::from(b'H'), i64::from(b'I')]),
            RtVal::Int(10),
        ],
        32,
        &mut host,
    )
    .expect("Disabled mode skips both requires and ensures");
    assert_eq!(disabled_outs, vec![RtVal::Int(-1)]);
}

#[test]
fn test_parallel_host_view_send_sync_contracts_and_linearity() {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    use laminar_core::{LinTerm, PosTerm, ProcContracts, RelAtom, Span};

    use crate::{
        eval_proc_in_state_with_parallel_host, frozen_bytes_type, remap_rtval_ids, ContractBlame,
        ContractCheckMode, ExecState, HostLinearityViolation, HostPurity, HostRegistry,
        ParallelHostView, ResTag, SharedBytes, E_FFI_NOT_THREAD_SAFE, LANE_ID_FLAG, MAX_LANE_ID,
    };

    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ParallelHostView>();

    let int_ty = PlainType::int();
    let buf_ty = PlainType::resource("Buf");
    let bytes_ty = frozen_bytes_type();

    let call_counter = Arc::new(AtomicUsize::new(0));
    let mut host = HostRegistry::new();

    // Register a `!Sync` Local handler (`FnMut` with `Rc<Cell<...>>`).
    let local_counter = std::rc::Rc::new(std::cell::Cell::new(0i64));
    let local_cl = std::rc::Rc::clone(&local_counter);
    host.register_int_to_int("local_inc", move |_ctx, x| {
        local_cl.set(local_cl.get() + 1);
        Ok(x + local_cl.get())
    })
    .unwrap();
    assert!(!host.is_sync("local_inc"));

    // Register `Send + Sync` typed handlers.
    let cc1 = Arc::clone(&call_counter);
    host.register_sync_buf_lens_to_int(
        "crc_buf",
        HostPurity::PureObserver {
            carrier_in: 0,
            carrier_out: 1,
        },
        move |_ctx, buf| {
            cc1.fetch_add(1, Ordering::Relaxed);
            Ok(buf.as_slice().iter().sum())
        },
    )
    .unwrap();
    assert!(host.is_sync("crc_buf"));

    host.register_sync_shared_bytes_to_int("score_bytes", HostPurity::Pure, |_ctx, sb: SharedBytes| {
        Ok((sb.len() as i64) * 10)
    })
    .unwrap();

    host.register_sync_int_to_int("bad_contract_fn", HostPurity::Pure, |_ctx, _x| Ok(-99))
        .unwrap();

    host.register_sync_owned_buf_to_int("leaky_sync", HostPurity::Pure, |_ctx, _b| Ok(7))
        .unwrap();

    // `build_parallel_view` must reject `!Sync` local handler with `E-FFI-NOT-THREAD-SAFE`.
    let bad_req = BTreeSet::from(["local_inc".to_string()]);
    let err_diags = host
        .build_parallel_view(&bad_req, |n| Span::synthetic(n.to_string()))
        .expect_err("Local FnMut handler must be rejected by build_parallel_view");
    assert_eq!(err_diags.len(), 1);
    assert_eq!(err_diags[0].code, E_FFI_NOT_THREAD_SAFE);

    // Build valid `ParallelHostView` for the sync handlers.
    let mut req = BTreeSet::new();
    req.insert("crc_buf".to_string());
    req.insert("score_bytes".to_string());
    req.insert("bad_contract_fn".to_string());
    req.insert("leaky_sync".to_string());
    let view = host
        .build_parallel_view(&req, |n| Span::synthetic(n.to_string()))
        .expect("all required handlers are Sync");
    assert_eq!(view.len(), 4);

    // Module exercising `crc_buf`, `score_bytes`, `bad_contract_fn`, and `leaky_sync`.
    let module = LpvmModule {
        procs: vec![
            LpvmProc::new(
                "worker_crc",
                vec![TypedReg::new("seed_0", int_ty.clone())],
                vec![
                    TypedReg::new("sum_0", int_ty.clone()),
                    TypedReg::new("out_b", buf_ty.clone()),
                ],
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![LpvmVal::reg("seed_0")],
                        outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "crc_buf".into(),
                        inputs: vec![LpvmVal::reg("b_0")],
                        outputs: vec![
                            TypedReg::new("sum_0", int_ty.clone()),
                            TypedReg::new("out_b", buf_ty.clone()),
                        ],
                    },
                ]),
            ),
            LpvmProc::new(
                "worker_bad_contract",
                vec![TypedReg::new("x_0", int_ty.clone())],
                vec![TypedReg::new("r_0", int_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "bad_contract_fn".into(),
                    inputs: vec![LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("r_0", int_ty.clone())],
                }]),
            ),
            LpvmProc::new(
                "worker_leak",
                vec![TypedReg::new("b_0", buf_ty.clone())],
                vec![TypedReg::new("r_0", int_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "leaky_sync".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("r_0", int_ty.clone())],
                }]),
            ),
            LpvmProc::new(
                "worker_score",
                vec![TypedReg::new("pkt_0", bytes_ty)],
                vec![TypedReg::new("r_0", int_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "score_bytes".into(),
                    inputs: vec![LpvmVal::reg("pkt_0")],
                    outputs: vec![TypedReg::new("r_0", int_ty)],
                }]),
            ),
        ],
    };

    let mut contracts = BTreeMap::new();
    contracts.insert(
        "bad_contract_fn".to_string(),
        ProcContracts {
            requires: vec![],
            ensures: vec![RelAtom {
                op: CmpOp::Le,
                lhs: LinTerm::Base(PosTerm::Const(0)),
                rhs: LinTerm::Base(PosTerm::Var("out_0".into())),
            }],
            decreases: None,
        },
    );

    // Concurrent execution inside `std::thread::scope`: lane ID disjointness,
    // Layer-2 linearity enforcement, and Layer-3 `i128` contract enforcement.
    let (res0, res1, res_bad, res_leak) = std::thread::scope(|s| {
        let t0 = s.spawn(|| {
            let mut st = ExecState::new_for_lane(100, 0).unwrap();
            let outs = eval_proc_in_state_with_parallel_host(
                &module,
                "worker_crc",
                vec![RtVal::Int(11)],
                &mut st,
                Some(&view),
                &contracts,
                ContractCheckMode::EnsuresOnly,
            )
            .unwrap();
            (outs, st.take_lane_delta())
        });
        let t1 = s.spawn(|| {
            let mut st = ExecState::new_for_lane(100, 1).unwrap();
            let outs = eval_proc_in_state_with_parallel_host(
                &module,
                "worker_crc",
                vec![RtVal::Int(22)],
                &mut st,
                Some(&view),
                &contracts,
                ContractCheckMode::EnsuresOnly,
            )
            .unwrap();
            (outs, st.take_lane_delta())
        });
        let t_bad = s.spawn(|| {
            let mut st = ExecState::new_for_lane(100, 2).unwrap();
            eval_proc_in_state_with_parallel_host(
                &module,
                "worker_bad_contract",
                vec![RtVal::Int(5)],
                &mut st,
                Some(&view),
                &contracts,
                ContractCheckMode::EnsuresOnly,
            )
            .unwrap_err()
        });
        let t_leak = s.spawn(|| {
            let mut st = ExecState::new_for_lane(100, 3).unwrap();
            let b = RtVal::buf(77, vec![1, 2]);
            st.seed_entry_val(&b).unwrap();
            eval_proc_in_state_with_parallel_host(
                &module,
                "worker_leak",
                vec![b],
                &mut st,
                Some(&view),
                &contracts,
                ContractCheckMode::EnsuresOnly,
            )
            .unwrap_err()
        });
        (
            t0.join().unwrap(),
            t1.join().unwrap(),
            t_bad.join().unwrap(),
            t_leak.join().unwrap(),
        )
    });

    assert_eq!(call_counter.load(Ordering::Relaxed), 2);
    assert_eq!(res0.0[0], RtVal::Int(11));
    assert_eq!(res1.0[0], RtVal::Int(22));
    assert_eq!(res0.1.minted_order, vec![(ResTag::Buf, LANE_ID_FLAG | 1)]);
    assert_eq!(
        res1.1.minted_order,
        vec![(ResTag::Buf, LANE_ID_FLAG | (1u64 << 32) | 1)]
    );

    // Layer-3 contract violation on worker thread.
    match res_bad {
        EvalError::HostContractViolation(v) => {
            assert_eq!(v.extern_name, "bad_contract_fn");
            assert_eq!(v.blame, ContractBlame::Host);
            assert_eq!((v.lhs_val, v.rhs_val), (0, -99));
        }
        other => panic!("expected HostContractViolation, got {other:?}"),
    }

    // Layer-2 linear violation on worker thread.
    match res_leak {
        EvalError::HostLinearityViolation {
            extern_name,
            violation: HostLinearityViolation::LeakedInput { res: ResTag::Buf, id: 77 },
            ..
        } => {
            assert_eq!(extern_name, "leaky_sync");
        }
        other => panic!("expected HostLinearityViolation::LeakedInput, got {other:?}"),
    }

    // Canonical remapping in lane 0 -> lane 1 order produces exact IDs 1, 2.
    let mut main_state = ExecState::new(100);
    let mut remap = BTreeMap::new();
    main_state.allocate_canonical_ids_for_delta(&res0.1, &mut remap);
    main_state.allocate_canonical_ids_for_delta(&res1.1, &mut remap);
    main_state.apply_remapped_delta(res0.1, &remap);
    main_state.apply_remapped_delta(res1.1, &remap);

    let mut b0 = res0.0[1].clone();
    let mut b1 = res1.0[1].clone();
    remap_rtval_ids(&mut b0, &remap);
    remap_rtval_ids(&mut b1, &remap);
    assert_eq!(b0, RtVal::buf(1, vec![11]));
    assert_eq!(b1, RtVal::buf(2, vec![22]));

    // Receipt remapping updates both `id` and `handle_id`.
    let mut receipt = RtVal::Receipt {
        id: LANE_ID_FLAG | (1u64 << 32) | 1,
        handle_id: LANE_ID_FLAG | 1,
        label: "h".into(),
    };
    remap_rtval_ids(&mut receipt, &remap);
    assert_eq!(
        receipt,
        RtVal::Receipt {
            id: 2,
            handle_id: 1,
            label: "h".into(),
        }
    );

    // Overflow guard on lane_id > MAX_LANE_ID.
    let overflow_err = ExecState::new_for_lane(100, MAX_LANE_ID + 1).unwrap_err();
    assert_eq!(overflow_err, EvalError::StepBudgetExceeded { budget: 100 });
}

#[test]
fn spec016_wrapping_i64_and_compact_bytes_lpvm() {
    use crate::{
        frozen_bytes_type, is_builtin_prim, is_reserved_ffi_name, BytesView, ExternSig,
        HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW, E_LPVM_ARITY_MISMATCH,
        E_LPVM_TYPE_MISMATCH,
    };

    let int_ty = PlainType::int();
    let bool_ty = PlainType::bool_ty();
    let buf_ty = PlainType::resource("Buf");
    let bytes_ty = frozen_bytes_type();

    // 1. All four Spec-016 builtins are recognized as builtins & reserved FFI names,
    //    and HostRegistry rejects shadowing every one of them with `E-FFI-BUILTIN-SHADOW`.
    for op in ["wrapping_add_i64", "wrapping_sub_i64", "wrapping_mul_i64"] {
        assert!(is_builtin_prim(op));
        assert!(is_reserved_ffi_name(op));
        let mut host = HostRegistry::new();
        let diag = host
            .register_raw(
                ExternSig::new(op, vec![int_ty.clone(), int_ty.clone()], vec![int_ty.clone()]),
                HostPurity::Pure,
                |_ctx, args| Ok(vec![args[0].clone()]),
            )
            .expect_err("HostRegistry must reject shadowing wrapping_*_i64");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
    }
    assert!(is_builtin_prim("compact_bytes"));
    assert!(is_reserved_ffi_name("compact_bytes"));
    {
        let mut host = HostRegistry::new();
        let diag = host
            .register_raw(
                ExternSig::new("compact_bytes", vec![bytes_ty.clone()], vec![bytes_ty.clone()]),
                HostPurity::Pure,
                |_ctx, args| Ok(vec![args[0].clone()]),
            )
            .expect_err("HostRegistry must reject shadowing compact_bytes");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
    }

    // 2. Stage-5 kernel `verify_module` accepts both `PrimOp` and non-shadowed `Call` forms,
    //    and rejects wrong arity or mismatched operand/output types.
    let valid_mod = LpvmModule {
        procs: vec![
            LpvmProc::new(
                "wrap_ops",
                vec![
                    TypedReg::new("a_0", int_ty.clone()),
                    TypedReg::new("b_0", int_ty.clone()),
                ],
                vec![
                    TypedReg::new("s_0", int_ty.clone()),
                    TypedReg::new("d_0", int_ty.clone()),
                    TypedReg::new("p_0", int_ty.clone()),
                ],
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "wrapping_add_i64".into(),
                        inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                        outputs: vec![TypedReg::new("s_0", int_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "wrapping_sub_i64".into(),
                        inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                        outputs: vec![TypedReg::new("d_0", int_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "wrapping_mul_i64".into(),
                        inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                        outputs: vec![TypedReg::new("p_0", int_ty.clone())],
                    },
                ]),
            ),
            LpvmProc::new(
                "compact_slice_from_buf",
                vec![],
                vec![
                    TypedReg::new("big_0", bytes_ty.clone()),
                    TypedReg::new("sub_0", bytes_ty.clone()),
                    TypedReg::new("comp_0", bytes_ty.clone()),
                    TypedReg::new("empty_c", bytes_ty.clone()),
                ],
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![],
                        outputs: vec![TypedReg::new("b_0", buf_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(10)],
                        outputs: vec![TypedReg::new("b_1", buf_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_1"), LpvmVal::IntLit(20)],
                        outputs: vec![TypedReg::new("b_2", buf_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_2"), LpvmVal::IntLit(30)],
                        outputs: vec![TypedReg::new("b_3", buf_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_3"), LpvmVal::IntLit(40)],
                        outputs: vec![TypedReg::new("b_4", buf_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "freeze_buf".into(),
                        inputs: vec![LpvmVal::reg("b_4")],
                        outputs: vec![TypedReg::new("big_0", bytes_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "slice_bytes".into(),
                        inputs: vec![LpvmVal::reg("big_0"), LpvmVal::IntLit(1), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("sub_0", bytes_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "compact_bytes".into(),
                        inputs: vec![LpvmVal::reg("sub_0")],
                        outputs: vec![TypedReg::new("comp_0", bytes_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "compact_bytes".into(),
                        inputs: vec![LpvmVal::Bytes(vec![])],
                        outputs: vec![TypedReg::new("empty_c", bytes_ty.clone())],
                    },
                ]),
            ),
        ],
    };
    verify_module(&valid_mod, &[]).expect("valid Spec-016 builtins module must verify");

    // Negative LPVM kernel checks: bad types and bad arity.
    let bad_mod = LpvmModule {
        procs: vec![
            LpvmProc::new(
                "bad_wrap_types",
                vec![
                    TypedReg::new("x_0", bool_ty),
                    TypedReg::new("y_0", int_ty.clone()),
                ],
                vec![TypedReg::new("z_0", int_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "wrapping_add_i64".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("y_0")],
                    outputs: vec![TypedReg::new("z_0", int_ty.clone())],
                }]),
            ),
            LpvmProc::new(
                "bad_wrap_arity",
                vec![TypedReg::new("x_0", int_ty.clone())],
                vec![TypedReg::new("z_0", int_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "wrapping_mul_i64".into(),
                    inputs: vec![LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("z_0", int_ty)],
                }]),
            ),
            LpvmProc::new(
                "bad_compact_buf",
                vec![TypedReg::new("b_0", buf_ty)],
                vec![TypedReg::new("out_0", bytes_ty.clone())],
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "compact_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("out_0", bytes_ty)],
                }]),
            ),
        ],
    };
    let bad_diags = verify_module(&bad_mod, &[]).expect_err("invalid builtin calls must fail");
    assert!(bad_diags.iter().any(|d| d.code == E_LPVM_TYPE_MISMATCH));
    assert!(bad_diags.iter().any(|d| d.code == E_LPVM_ARITY_MISMATCH));

    // 3. Exact two's-complement boundary identities (zero ArithmeticOverflow traps).
    let (outs_max, trace_max) = eval_proc(
        &valid_mod,
        "wrap_ops",
        vec![RtVal::Int(i64::MAX), RtVal::Int(1)],
        64,
    )
    .expect("wrapping ops at (MAX, 1) must succeed");
    assert_eq!(
        outs_max,
        vec![
            RtVal::Int(i64::MIN),
            RtVal::Int(i64::MAX - 1),
            RtVal::Int(i64::MAX),
        ]
    );
    assert!(trace_max.live_bufs.is_empty());
    assert!(trace_max.frozen_bufs.is_empty());

    let (outs_min, _) = eval_proc(
        &valid_mod,
        "wrap_ops",
        vec![RtVal::Int(i64::MIN), RtVal::Int(-1)],
        64,
    )
    .expect("wrapping ops at (MIN, -1) must succeed");
    assert_eq!(
        outs_min,
        vec![
            RtVal::Int(i64::MAX),
            RtVal::Int(i64::MIN + 1),
            RtVal::Int(i64::MIN),
        ]
    );

    let (outs_zero_min, _) = eval_proc(
        &valid_mod,
        "wrap_ops",
        vec![RtVal::Int(0), RtVal::Int(i64::MIN)],
        64,
    )
    .expect("wrapping ops at (0, MIN) must succeed");
    assert_eq!(
        outs_zero_min,
        vec![RtVal::Int(i64::MIN), RtVal::Int(i64::MIN), RtVal::Int(0)]
    );

    let (outs_pow2, _) = eval_proc(
        &valid_mod,
        "wrap_ops",
        vec![RtVal::Int(1i64 << 62), RtVal::Int(2)],
        64,
    )
    .expect("wrapping ops at (2^62, 2) must succeed");
    assert_eq!(outs_pow2[2], RtVal::Int(i64::MIN));

    // 4. `BytesView::compact()` direct invariants + `compact_bytes` evaluator invariants.
    let big_view = BytesView::from_vec((0..64).collect());
    let sub_view = big_view.subslice(10, 4);
    assert!(sub_view.shares_storage(&big_view));
    let comp_view = sub_view.compact();
    assert_eq!(comp_view, sub_view);
    assert_eq!(comp_view.as_slice(), &[10, 11, 12, 13]);
    assert_eq!(comp_view.len(), 4);
    assert!(!comp_view.shares_storage(&big_view));
    assert!(!comp_view.shares_storage(&sub_view));

    let empty_sub = big_view.subslice(5, 0);
    let comp_empty = empty_sub.compact();
    assert!(comp_empty.is_empty());
    assert!(comp_empty.shares_storage(&BytesView::empty()));

    let (c_outs, c_trace) = eval_proc(&valid_mod, "compact_slice_from_buf", vec![], 64)
        .expect("compact_slice_from_buf must evaluate cleanly");
    let big_rt = c_outs[0].as_bytes_view().expect("big_0 is !Bytes");
    let sub_rt = c_outs[1].as_bytes_view().expect("sub_0 is !Bytes");
    let comp_rt = c_outs[2].as_bytes_view().expect("comp_0 is !Bytes");
    let empty_rt = c_outs[3].as_bytes_view().expect("empty_c is !Bytes");

    assert!(sub_rt.shares_storage(big_rt));
    assert_eq!(comp_rt, sub_rt);
    assert_eq!(comp_rt.as_slice(), &[20, 30]);
    assert_eq!(comp_rt.len(), 2);
    assert!(
        !comp_rt.shares_storage(big_rt),
        "compact_bytes must detach backing Arc<[i64]> slab"
    );
    assert!(empty_rt.is_empty());
    assert!(empty_rt.shares_storage(&BytesView::empty()));
    // Zero resource-ledger distortion: only the single `freeze_buf` is recorded!
    assert_eq!(c_trace.frozen_bufs, vec![1]);
    assert!(c_trace.live_bufs.is_empty());
    assert!(c_trace.freed_bufs.is_empty());
}

#[test]
fn spec018_bitwise_shift_rotate_i64_lpvm() {
    use laminar_core::{LpvmEnd, ProcContracts, Span};
    use crate::host::{HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW};
    use crate::prim::{is_builtin_prim, is_reserved_ffi_name};

    let sp = |file: &str, line: u32| Span::point(file, line, 1);
    let reg = |name: &str, ty: PlainType| TypedReg::new(name, ty);

    let int_ty = PlainType::int();
    let bool_ty = PlainType::bool_ty();
    let buf_ty = PlainType::resource("Buf");
    let ops = [
        "bitand_i64",
        "bitor_i64",
        "bitxor_i64",
        "shl_i64",
        "lshr_i64",
        "rotr_i64",
    ];

    // 1. Builtin recognition + `E-FFI-BUILTIN-SHADOW` enforcement.
    for op in ops {
        assert!(is_builtin_prim(op), "{op} must be a built-in LPVM_L prim");
        assert!(
            is_reserved_ffi_name(op),
            "{op} must be reserved against HostRegistry shadowing"
        );
        let mut host = HostRegistry::new();
        let diag = host
            .register_raw(
                ExternSig::new(op, vec![int_ty.clone(), int_ty.clone()], vec![int_ty.clone()]),
                HostPurity::Pure,
                |_ctx, args| Ok(vec![args[0].clone()]),
            )
            .expect_err("HostRegistry must reject shadowing bitwise builtin");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW);
        let diag_sync = host
            .register_sync_raw(
                ExternSig::new(op, vec![int_ty.clone(), int_ty.clone()], vec![int_ty.clone()]),
                HostPurity::Pure,
                |_ctx, args| Ok(vec![args[0].clone()]),
            )
            .expect_err("HostRegistry::register_sync_raw must reject shadowing bitwise builtin");
        assert_eq!(diag_sync.code, E_FFI_BUILTIN_SHADOW);
    }

    // 2. Both `PrimOp` and `Call` dispatch verify cleanly and evaluate exact `u64` bit semantics.
    let module = LpvmModule {
        procs: vec![LpvmProc {
        name: "bit_all".into(),
        span: sp("spec018.lam", 1),
        contracts: ProcContracts::default(),
        inputs: vec![reg("a_0", int_ty.clone()), reg("b_0", int_ty.clone())],
        outputs: vec![
            reg("r_and", int_ty.clone()),
            reg("r_or", int_ty.clone()),
            reg("r_xor", int_ty.clone()),
            reg("r_shl", int_ty.clone()),
            reg("r_lshr", int_ty.clone()),
            reg("r_rotr", int_ty.clone()),
        ],
        body: LpvmBody {
            goals: vec![
                LpvmGoal::PrimOp {
                    op: "bitand_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_and", int_ty.clone())],
                },
                LpvmGoal::Call {
                    callee: "bitor_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_or", int_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "bitxor_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_xor", int_ty.clone())],
                },
                LpvmGoal::Call {
                    callee: "shl_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_shl", int_ty.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "lshr_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_lshr", int_ty.clone())],
                },
                LpvmGoal::Call {
                    callee: "rotr_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("r_rotr", int_ty.clone())],
                },
            ],
            end: LpvmEnd::Done,
        },
    }]};
    verify_module(&module, &[]).expect("all six bitwise/shift/rotate builtins must verify");

    // 3. Arity and type mismatches rejected cleanly.
    let bad_mod = LpvmModule {
        procs: vec![
        LpvmProc {
            name: "bad_arity".into(),
            span: sp("spec018.lam", 10),
            contracts: ProcContracts::default(),
            inputs: vec![reg("a_0", int_ty.clone())],
            outputs: vec![reg("z_0", int_ty.clone())],
            body: LpvmBody {
                goals: vec![LpvmGoal::PrimOp {
                    op: "rotr_i64".into(),
                    inputs: vec![LpvmVal::Reg("a_0".into())],
                    outputs: vec![reg("z_0", int_ty.clone())],
                }],
                end: LpvmEnd::Done,
            },
        },
        LpvmProc {
            name: "bad_ty".into(),
            span: sp("spec018.lam", 20),
            contracts: ProcContracts::default(),
            inputs: vec![reg("f_0", bool_ty), reg("b_0", buf_ty)],
            outputs: vec![reg("z_0", int_ty.clone())],
            body: LpvmBody {
                goals: vec![LpvmGoal::PrimOp {
                    op: "bitand_i64".into(),
                    inputs: vec![LpvmVal::Reg("f_0".into()), LpvmVal::Reg("b_0".into())],
                    outputs: vec![reg("z_0", int_ty.clone())],
                }],
                end: LpvmEnd::Done,
            },
        },
    ]};
    let bad_diags = verify_module(&bad_mod, &[]).expect_err("bad arity/types must fail");
    assert!(bad_diags.iter().any(|d| d.code == E_LPVM_ARITY_MISMATCH));
    assert!(bad_diags.iter().any(|d| d.code == E_LPVM_TYPE_MISMATCH));

    // 4. Exhaustive boundary identities from Spec 018 §1.2.
    let cases: Vec<(i64, i64, [i64; 6])> = vec![
        // (a, b, [and, or, xor, shl, lshr, rotr])
        (-1, 255, [255, -1, !255, i64::MIN, 1, -1]),
        (i64::MIN, i64::MAX, [0, -1, -1, 0, 1, 1]),
        (1, 63, [1, 63, 62, i64::MIN, 0, 2]),
        (1, 64, [0, 65, 65, 1, 1, 1]),
        (1, 0, [0, 1, 1, 1, 1, 1]),
        (1, 1, [1, 1, 0, 2, 0, i64::MIN]),
        (1, -1, [1, -1, -2, i64::MIN, 0, 2]),
        (-1, 1, [1, -1, -2, -2, i64::MAX, -1]),
        (-1, 64, [64, -1, !64, -1, -1, -1]),
        (i64::MIN, 1, [0, i64::MIN | 1, i64::MIN | 1, 0, 1i64 << 62, 1i64 << 62]),
        (i64::MIN, 63, [0, i64::MIN | 63, i64::MIN | 63, 0, 1, 1]),
        (1, -64, [0, -63, -63, 1, 1, 1]),
        (1, i64::MIN, [0, i64::MIN | 1, i64::MIN | 1, 1, 1, 1]),
    ];

    for (a, b, expected) in cases {
        let (outs, trace) =
            eval_proc(&module, "bit_all", vec![RtVal::Int(a), RtVal::Int(b)], 64)
                .expect("bitwise ops are total and never overflow");
        let got: Vec<i64> = outs
            .into_iter()
            .map(|v| match v {
                RtVal::Int(n) => n,
                other => panic!("expected Int, got {other:?}"),
            })
            .collect();
        assert_eq!(got, expected.to_vec(), "mismatch for ({a}, {b})");
        assert!(trace.live_bufs.is_empty());
        assert!(trace.frozen_bufs.is_empty());
        assert!(trace.freed_bufs.is_empty());
    }
}

#[test]
fn spec018_os_host_drivers_virtual_and_os_lpvm() {
    use std::collections::BTreeSet;
    use laminar_core::{LpvmEnd, ProcContracts, Span};
    use crate::drivers::{
        ClockDriver, LoopbackSocketDriver, OsHostDrivers, TimerDriver, HOST_CLOCK_NOW_NS,
        HOST_SOCK_BIND_LOOPBACK, HOST_SOCK_CLOSE, HOST_SOCK_LOCAL_PORT, HOST_SOCK_RECV,
        HOST_SOCK_SEND_TO, HOST_TIMER_ARM, HOST_TIMER_CANCEL, HOST_TIMER_IS_READY,
    };
    use crate::eval::eval_proc_with_host;
    use crate::host::{HostPurity, HostRegistry};
    use crate::prim::frozen_bytes_type;

    let sp = |file: &str, line: u32| Span::point(file, line, 1);
    let reg = |name: &str, ty: PlainType| TypedReg::new(name, ty);

    // 1. Virtual clock post-increment, peek_ns, manual advance_ns, and saturation.
    let vclock = ClockDriver::virtual_at(1_000, 2_500);
    assert_eq!(vclock.peek_ns(), 1_000);
    assert_eq!(vclock.now_ns(), 1_000);
    assert_eq!(vclock.peek_ns(), 3_500);
    assert_eq!(vclock.now_ns(), 3_500);
    vclock.advance_ns(500);
    assert_eq!(vclock.peek_ns(), 6_500);

    let manual = ClockDriver::virtual_at(100, 0);
    assert_eq!(manual.now_ns(), 100);
    assert_eq!(manual.now_ns(), 100);
    manual.advance_ns(400);
    assert_eq!(manual.now_ns(), 500);

    let sat = ClockDriver::virtual_at(i64::MAX - 10, 100);
    assert_eq!(sat.now_ns(), i64::MAX - 10);
    assert_eq!(sat.now_ns(), i64::MAX);
    assert_eq!(sat.now_ns(), i64::MAX);

    let os_clock = ClockDriver::os_monotonic();
    let t0 = os_clock.peek_ns();
    let t1 = os_clock.now_ns();
    assert!(t0 >= 0 && t1 >= t0);

    // Negative virtual_at / advance_ns arguments are rejected.
    assert!(std::panic::catch_unwind(|| ClockDriver::virtual_at(-1, 0)).is_err());
    assert!(std::panic::catch_unwind(|| ClockDriver::virtual_at(0, -1)).is_err());
    assert!(std::panic::catch_unwind(|| manual.advance_ns(-5)).is_err());

    // 2. OsHostDrivers::register_all registers all 9 externs as Send + Sync EffectRoot.
    let drivers = OsHostDrivers::virtual_deterministic(1_000, 2_500);
    let mut host = HostRegistry::new();
    drivers
        .register_all(&mut host)
        .expect("OsHostDrivers::register_all must succeed");
    let all_names = [
        HOST_CLOCK_NOW_NS,
        HOST_TIMER_ARM,
        HOST_TIMER_IS_READY,
        HOST_TIMER_CANCEL,
        HOST_SOCK_BIND_LOOPBACK,
        HOST_SOCK_LOCAL_PORT,
        HOST_SOCK_SEND_TO,
        HOST_SOCK_RECV,
        HOST_SOCK_CLOSE,
    ];
    for name in all_names {
        assert!(host.contains(name), "{name} must be registered");
        assert!(host.is_sync(name), "{name} must be Send + Sync");
        assert_eq!(
            host.purity(name),
            Some(HostPurity::EffectRoot),
            "{name} must be EffectRoot"
        );
    }
    let req_set: BTreeSet<String> = all_names.iter().map(|s| (*s).to_string()).collect();
    let pview = host
        .build_parallel_view(&req_set, |n| sp(n, 1))
        .expect("all OS drivers must project cleanly into ParallelHostView");
    assert_eq!(pview.len(), 9);

    // 3. TimerDriver end-to-end LPVM evaluation (arm -> poll false -> poll true -> cancel).
    let int_ty = PlainType::int();
    let bool_ty = PlainType::bool_ty();
    let handle_ty = PlainType::resource("Handle");
    let bytes_ty = frozen_bytes_type();

    let driver_mod = LpvmModule {
        procs: vec![
        LpvmProc {
            name: "timer_cycle".into(),
            span: sp("drv.lam", 1),
            contracts: ProcContracts::default(),
            inputs: vec![],
            outputs: vec![
                reg("r1", bool_ty.clone()),
                reg("r2", bool_ty.clone()),
                reg("now", int_ty.clone()),
            ],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::Call {
                        callee: HOST_TIMER_ARM.into(),
                        inputs: vec![LpvmVal::IntLit(5_000)],
                        outputs: vec![reg("t0", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_TIMER_IS_READY.into(),
                        inputs: vec![LpvmVal::Reg("t0".into())],
                        outputs: vec![reg("r1", bool_ty.clone()), reg("t1", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_TIMER_IS_READY.into(),
                        inputs: vec![LpvmVal::Reg("t1".into())],
                        outputs: vec![reg("r2", bool_ty.clone()), reg("t2", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_CLOCK_NOW_NS.into(),
                        inputs: vec![],
                        outputs: vec![reg("now", int_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_TIMER_CANCEL.into(),
                        inputs: vec![LpvmVal::Reg("t2".into())],
                        outputs: vec![],
                    },
                ],
                end: LpvmEnd::Done,
            },
        },
        LpvmProc {
            name: "sock_cycle".into(),
            span: sp("drv.lam", 20),
            contracts: ProcContracts::default(),
            inputs: vec![reg("bind_port", int_ty.clone()), reg("max_len", int_ty.clone())],
            outputs: vec![
                reg("srv_port", int_ty.clone()),
                reg("empty_len", int_ty.clone()),
                reg("sent", int_ty.clone()),
                reg("rx", bytes_ty.clone()),
            ],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::Call {
                        callee: HOST_SOCK_BIND_LOOPBACK.into(),
                        inputs: vec![LpvmVal::Reg("bind_port".into())],
                        outputs: vec![reg("s0", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_BIND_LOOPBACK.into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![reg("c0", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_LOCAL_PORT.into(),
                        inputs: vec![LpvmVal::Reg("s0".into())],
                        outputs: vec![reg("srv_port", int_ty.clone()), reg("s1", handle_ty.clone())],
                    },
                    // Non-blocking recv on empty queue returns empty !Bytes.
                    LpvmGoal::Call {
                        callee: HOST_SOCK_RECV.into(),
                        inputs: vec![LpvmVal::Reg("s1".into()), LpvmVal::IntLit(16)],
                        outputs: vec![reg("empty_rx", bytes_ty.clone()), reg("s2", handle_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::Reg("empty_rx".into())],
                        outputs: vec![reg("empty_len", int_ty.clone())],
                    },
                    // Send payload from client to server and receive with max_len truncation.
                    LpvmGoal::Call {
                        callee: HOST_SOCK_SEND_TO.into(),
                        inputs: vec![
                            LpvmVal::Reg("c0".into()),
                            LpvmVal::Reg("srv_port".into()),
                            LpvmVal::Bytes(b"PING".to_vec()),
                        ],
                        outputs: vec![reg("sent", int_ty.clone()), reg("c1", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_RECV.into(),
                        inputs: vec![LpvmVal::Reg("s2".into()), LpvmVal::Reg("max_len".into())],
                        outputs: vec![reg("rx", bytes_ty.clone()), reg("s3", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_CLOSE.into(),
                        inputs: vec![LpvmVal::Reg("c1".into())],
                        outputs: vec![],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_CLOSE.into(),
                        inputs: vec![LpvmVal::Reg("s3".into())],
                        outputs: vec![],
                    },
                ],
                end: LpvmEnd::Done,
            },
        },
        LpvmProc {
            name: "bad_unknown_timer".into(),
            span: sp("drv.lam", 50),
            contracts: ProcContracts::default(),
            inputs: vec![reg("h0", handle_ty.clone())],
            outputs: vec![],
            body: LpvmBody {
                goals: vec![LpvmGoal::Call {
                    callee: HOST_TIMER_CANCEL.into(),
                    inputs: vec![LpvmVal::Reg("h0".into())],
                    outputs: vec![],
                }],
                end: LpvmEnd::Done,
            },
        },
        LpvmProc {
            name: "dup_bind_port".into(),
            span: sp("drv.lam", 60),
            contracts: ProcContracts::default(),
            inputs: vec![],
            outputs: vec![],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::Call {
                        callee: HOST_SOCK_BIND_LOOPBACK.into(),
                        inputs: vec![LpvmVal::IntLit(45_123)],
                        outputs: vec![reg("s0", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_BIND_LOOPBACK.into(),
                        inputs: vec![LpvmVal::IntLit(45_123)],
                        outputs: vec![reg("s1", handle_ty.clone())],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_CLOSE.into(),
                        inputs: vec![LpvmVal::Reg("s0".into())],
                        outputs: vec![],
                    },
                    LpvmGoal::Call {
                        callee: HOST_SOCK_CLOSE.into(),
                        inputs: vec![LpvmVal::Reg("s1".into())],
                        outputs: vec![],
                    },
                ],
                end: LpvmEnd::Done,
            },
        },
    ]};

    let extern_sigs: Vec<ExternSig> = host
        .iter_specs()
        .map(|(_, sig, _)| sig.clone())
        .collect();
    verify_module(&driver_mod, &extern_sigs).expect("driver test module must pass verify_module");

    let (t_outs, t_trace) = eval_proc_with_host(&driver_mod, "timer_cycle", vec![], 64, &mut host)
        .expect("timer_cycle must succeed");
    assert_eq!(
        t_outs,
        vec![RtVal::Bool(false), RtVal::Bool(true), RtVal::Int(8_500)]
    );
    assert!(t_trace.live_handles.is_empty());
    assert_eq!(t_trace.closed_handles, vec![1]);
    assert_eq!(drivers.timer.active_count(), 0);

    // Virtual loopback: full recv + truncation.
    let (s_outs, s_trace) = eval_proc_with_host(
        &driver_mod,
        "sock_cycle",
        vec![RtVal::Int(0), RtVal::Int(2)],
        64,
        &mut host,
    )
    .expect("sock_cycle virtual loopback must succeed");
    assert_eq!(s_outs[0], RtVal::Int(40_000));
    assert_eq!(s_outs[1], RtVal::Int(0));
    assert_eq!(s_outs[2], RtVal::Int(4));
    assert_eq!(
        s_outs[3].as_frozen_bytes(),
        Some(&[b'P' as i64, b'I' as i64][..])
    );
    assert!(s_trace.live_handles.is_empty());
    assert_eq!(s_trace.closed_handles, vec![1, 2]);
    assert_eq!(drivers.socket.active_count(), 0);

    // Unknown handle traps cleanly with HostTrap without panicking.
    let err_unknown = eval_proc_with_host(
        &driver_mod,
        "bad_unknown_timer",
        vec![RtVal::handle(999, "foreign")],
        64,
        &mut host,
    )
    .expect_err("unknown timer handle must trap");
    assert!(matches!(err_unknown, EvalError::HostTrap { .. }));

    // Duplicate port bind traps cleanly with HostTrap.
    let err_dup = eval_proc_with_host(&driver_mod, "dup_bind_port", vec![], 64, &mut host)
        .expect_err("duplicate loopback port bind must trap");
    assert!(matches!(err_dup, EvalError::HostTrap { .. }));

    // 4. Real OS `os_udp_loopback` mode (strictly 127.0.0.1).
    let os_sock = LoopbackSocketDriver::os_udp_loopback();
    let mut os_host = HostRegistry::new();
    let os_timer = TimerDriver::with_clock(ClockDriver::os_monotonic());
    os_timer.clock().register(&mut os_host).expect("os clock");
    os_timer.register(&mut os_host).expect("os timer");
    os_sock.register(&mut os_host).expect("os udp loopback");
    match eval_proc_with_host(
        &driver_mod,
        "sock_cycle",
        vec![RtVal::Int(0), RtVal::Int(64)],
        64,
        &mut os_host,
    ) {
        Ok((os_outs, os_trace)) => {
            if let RtVal::Int(port) = os_outs[0] {
                assert!((1..=65535).contains(&port));
            } else {
                panic!("expected Int port");
            }
            assert_eq!(os_outs[1], RtVal::Int(0));
            assert_eq!(os_outs[2], RtVal::Int(4));
            assert_eq!(
                os_outs[3].as_frozen_bytes(),
                Some(&[b'P' as i64, b'I' as i64, b'N' as i64, b'G' as i64][..])
            );
            assert!(os_trace.live_handles.is_empty());
            assert_eq!(os_trace.closed_handles, vec![1, 2]);
            assert_eq!(os_sock.active_count(), 0);
        }
        Err(EvalError::HostTrap { message, .. })
            if message.contains("Operation not permitted")
                || message.contains("Permission denied") =>
        {
            // Restricted OS sandbox without loopback bind permission: trap cleanly without panicking.
            assert_eq!(os_sock.active_count(), 0);
        }
        Err(other) => panic!("unexpected os_udp_loopback error: {other}"),
    }
}
