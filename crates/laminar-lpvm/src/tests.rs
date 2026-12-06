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
        wire_tx_cl.borrow_mut().push(pkt.0);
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
