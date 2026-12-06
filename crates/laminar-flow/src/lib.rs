//! Bidirectional `λ_F⁰` Flow Typechecker and Two-Tier `LPVM_L` Lowerer (`C-006`).
//!
//! Implements `specs/001-flow-to-lpvm.md`:
//! - [`ast`]: Typed `λ_F⁰` AST for procedures, expressions, and lenses.
//! - [`check`]: Stateful bidirectional flow checker (`Live`, `Dead`, `Locked`, `FlowParam`)
//!   emitting structured agent-repair [`laminar_core::Diagnostic`]s.
//! - [`lower`]: Zero-tuple context framing, Tier-1 static split lenses, and Tier-2
//!   defunctionalized linear zippers & closures targeting [`laminar_core::LpvmModule`].

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod ast;
pub mod check;
pub mod lower;

pub use ast::{
    BinOp, CallArg, Expr, ExprKind, ExternProcDecl, FlowBody, FlowModule, FlowProcDecl, LensExpr,
    LensExprKind, ProcParam,
};
pub use check::{
    check_module, typecheck_module, CheckedModule, ProcSig, TypedCallArg, TypedExpr,
    TypedExprKind, TypedFlowBody, TypedLens, TypedLensKind, TypedProc, VarEntry, VarOrigin,
    VarState, E_FLOW_BORROW_CONFLICT, E_FLOW_BRANCH_MISMATCH, E_FLOW_CLOSURE_BORROW,
    E_FLOW_LOCKED_BY_LENS, E_FLOW_RESIDUAL_MISMATCH, E_FLOW_TYPE_MISMATCH,
    E_FLOW_UNCONSUMED_LINEAR, E_FLOW_USE_AFTER_CONSUME,
};
pub use lower::{compile_module, lower_checked_module, verify_lpvm_invariants};

#[cfg(test)]
mod tests {
    use laminar_core::{FlowType, ParamType, PlainType, Span};

    use super::*;

    fn pt(file: &str, line: u32, col: u32) -> Span {
        Span::point(file, line, col)
    }

    #[test]
    fn pos_00_spec000_count_lines_and_close_threads_linear_handle() {
        let handle = PlainType::resource("Handle");
        let f = "pos00.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "count_lines",
                vec![ProcParam::borrow("h", handle.clone(), pt(f, 1, 18))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "close",
                vec![ProcParam::value("h", handle.clone(), pt(f, 2, 12))],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
        ];

        let body = Expr::let_in(
            "n",
            Expr::call(
                "count_lines",
                vec![CallArg::Lens(LensExpr::var("h", pt(f, 4, 23)))],
                pt(f, 4, 11),
            ),
            Expr::let_in(
                "_",
                Expr::call(
                    "close",
                    vec![CallArg::Val(Expr::var("h", pt(f, 5, 17)))],
                    pt(f, 5, 11),
                ),
                Expr::var("n", pt(f, 6, 3)),
                pt(f, 5, 3),
            ),
            pt(f, 4, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "inspect_and_close",
                vec![ProcParam::value("h", handle, pt(f, 3, 24))],
                PlainType::int(),
                body,
                pt(f, 3, 1),
            )],
        );

        let lpvm = compile_module(&module).expect("POS-00 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");
        assert_eq!(lpvm.procs.len(), 1);
        assert_eq!(
            lpvm.procs[0].to_string(),
            concat!(
                "inspect_and_close(h_0 : Handle ; n_0 : Int) <-\n",
                "  count_lines(h_0 ; n_0 : Int, h_1 : Handle),\n",
                "  close(h_1 ; )."
            )
        );
    }

    #[test]
    fn pos_01_build_packet_matches_canonical_spec_lpvm_l() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let f = "pos01.lam";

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
        ];

        let body = Expr::let_in(
            "_",
            Expr::call(
                "append_int",
                vec![
                    CallArg::Lens(LensExpr::var("b", pt(f, 5, 22))),
                    CallArg::Val(Expr::var("x", pt(f, 5, 26))),
                ],
                pt(f, 5, 11),
            ),
            Expr::let_in(
                "_",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 6, 22))),
                        CallArg::Val(Expr::bin_op(
                            BinOp::Add,
                            Expr::var("x", pt(f, 6, 26)),
                            Expr::int(1, pt(f, 6, 30)),
                            pt(f, 6, 26),
                        )),
                    ],
                    pt(f, 6, 11),
                ),
                Expr::call(
                    "freeze_buf",
                    vec![CallArg::Val(Expr::var("b", pt(f, 7, 14)))],
                    pt(f, 7, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "build_packet",
                vec![
                    ProcParam::value("b", buf, pt(f, 4, 19)),
                    ProcParam::value("x", PlainType::int(), pt(f, 4, 27)),
                ],
                shared_bytes,
                body,
                pt(f, 4, 1),
            )],
        );

        let lpvm = compile_module(&module).expect("POS-01 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");
        assert_eq!(lpvm.procs.len(), 1);
        assert_eq!(
            lpvm.procs[0].to_string(),
            concat!(
                "build_packet(b_0 : Buf, x_0 : Int ; out_0 : !Bytes) <-\n",
                "  append_int(b_0, x_0 ; b_1 : Buf),\n",
                "  add_int(x_0, 1 ; t_0 : Int),\n",
                "  append_int(b_1, t_0 ; b_2 : Buf),\n",
                "  freeze_buf(b_2 ; out_0 : !Bytes)."
            )
        );
    }

    #[test]
    fn pos_02_rotate_both_resurrects_dead_var_in_zero_instructions() {
        let open_h = PlainType::resource("OpenHandle");
        let closed_r = PlainType::resource("ClosedReceipt");
        let pair_r = PlainType::tensor(closed_r.clone(), closed_r.clone());
        let f = "pos02.lam";

        let externs = vec![ExternProcDecl::plain(
            "close_handle",
            vec![ProcParam::value("h", open_h.clone(), pt(f, 1, 26))],
            closed_r,
            pt(f, 1, 1),
        )];

        let body = Expr::let_in(
            "r1",
            Expr::call(
                "close_handle",
                vec![CallArg::Val(Expr::var("h", pt(f, 4, 25)))],
                pt(f, 4, 12),
            ),
            Expr::let_in(
                "_",
                Expr::assign(
                    LensExpr::var("h", pt(f, 5, 12)),
                    Expr::var("fresh", pt(f, 5, 18)),
                    pt(f, 5, 12),
                ),
                Expr::let_in(
                    "r2",
                    Expr::call(
                        "close_handle",
                        vec![CallArg::Val(Expr::var("h", pt(f, 6, 25)))],
                        pt(f, 6, 12),
                    ),
                    Expr::pair(
                        Expr::var("r1", pt(f, 7, 4)),
                        Expr::var("r2", pt(f, 7, 8)),
                        pt(f, 7, 3),
                    ),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 3),
            ),
            pt(f, 4, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "rotate_both",
                vec![
                    ProcParam::value("h", open_h.clone(), pt(f, 3, 18)),
                    ProcParam::value("fresh", open_h, pt(f, 3, 33)),
                ],
                pair_r,
                body,
                pt(f, 3, 1),
            )],
        );

        let lpvm = compile_module(&module).expect("POS-02 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");
        assert_eq!(lpvm.procs.len(), 1);
        assert_eq!(
            lpvm.procs[0].to_string(),
            concat!(
                "rotate_both(h_0 : OpenHandle, fresh_0 : OpenHandle ; out_0 : ClosedReceipt ⊗ ClosedReceipt) <-\n",
                "  close_handle(h_0 ; r1_0 : ClosedReceipt),\n",
                "  close_handle(fresh_0 ; r2_0 : ClosedReceipt),\n",
                "  pack_pair(r1_0, r2_0 ; out_0 : ClosedReceipt ⊗ ClosedReceipt)."
            )
        );
    }

    #[test]
    fn pos_03_pad_either_lowers_sum_lens_with_capability_threaded_inspect_tag() {
        let buf = PlainType::resource("Buf");
        let either_buf = PlainType::sum(buf.clone(), buf.clone());
        let f = "pos03.lam";

        let externs = vec![ExternProcDecl::plain(
            "append_int",
            vec![
                ProcParam::borrow("b", buf.clone(), pt(f, 1, 24)),
                ProcParam::value("x", PlainType::int(), pt(f, 1, 36)),
            ],
            PlainType::unit(),
            pt(f, 1, 1),
        )];

        let body = Expr::let_in(
            "_",
            Expr::call(
                "append_int",
                vec![
                    CallArg::Lens(LensExpr::var("log", pt(f, 4, 22))),
                    CallArg::Val(Expr::int(0, pt(f, 4, 28))),
                ],
                pt(f, 4, 11),
            ),
            Expr::case_sum_lens(
                LensExpr::var("e", pt(f, 5, 8)),
                "left",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("left", pt(f, 6, 31))),
                        CallArg::Val(Expr::int(1, pt(f, 6, 38))),
                    ],
                    pt(f, 6, 20),
                ),
                "right",
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("right", pt(f, 7, 31))),
                        CallArg::Val(Expr::int(2, pt(f, 7, 39))),
                    ],
                    pt(f, 7, 20),
                ),
                pt(f, 5, 3),
            ),
            pt(f, 4, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "pad_either",
                vec![
                    ProcParam::borrow("e", either_buf, pt(f, 3, 17)),
                    ProcParam::borrow("log", buf, pt(f, 3, 47)),
                ],
                PlainType::unit(),
                body,
                pt(f, 3, 1),
            )],
        );

        let lpvm = compile_module(&module).expect("POS-03 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");
        assert_eq!(lpvm.procs.len(), 1);
        assert_eq!(
            lpvm.procs[0].to_string(),
            concat!(
                "pad_either(e_0 : Buf ⊕ Buf, log_0 : Buf ; e_out_0 : Buf ⊕ Buf, log_1 : Buf) <-\n",
                "  append_int(log_0, 0 ; log_1 : Buf),\n",
                "  inspect_tag(e_0 ; tag_0 : Int, e_1 : Buf ⊕ Buf),\n",
                "  switch_cmp ==(tag_0, 0) {\n",
                "    true:\n",
                "      unpack_inl(e_1 ; left_0 : Buf),\n",
                "      append_int(left_0, 1 ; left_1 : Buf),\n",
                "      pack_inl(left_1 ; e_out_0 : Buf ⊕ Buf)\n",
                "    false:\n",
                "      unpack_inr(e_1 ; right_0 : Buf),\n",
                "      append_int(right_0, 2 ; right_1 : Buf),\n",
                "      pack_inr(right_1 ; e_out_0 : Buf ⊕ Buf)\n",
                "  }."
            )
        );
    }

    #[test]
    fn pos_04_recursive_nth_buf_lowers_to_first_order_zipper_and_call_site() {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");
        let head_tail = PlainType::tensor(buf.clone(), list_buf.clone());
        let f = "pos04.lam";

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

        // `lens (p : Buf ⊗ List(Buf)) <- uncons_buf(xs) in { let (h_new, t_new) = p in ~xs := cons_buf(h_new, t_new) }`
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
            FlowType::invariant(buf.clone()),
            nth_body,
            pt(f, 5, 1),
        );

        // Caller: `append_int(~nth_buf(~xs, i), 99)`!
        let caller_proc = FlowProcDecl::plain(
            "write_ninety_nine",
            vec![
                ProcParam::borrow("xs", list_buf.clone(), pt(f, 16, 24)),
                ProcParam::value("i", PlainType::int(), pt(f, 16, 50)),
            ],
            PlainType::unit(),
            Expr::call(
                "append_int",
                vec![
                    CallArg::Lens(LensExpr::call_lens(
                        "nth_buf",
                        vec![
                            CallArg::Lens(LensExpr::var("xs", pt(f, 17, 23))),
                            CallArg::Val(Expr::var("i", pt(f, 17, 27))),
                        ],
                        pt(f, 17, 14),
                    )),
                    CallArg::Val(Expr::int(99, pt(f, 17, 31))),
                ],
                pt(f, 17, 3),
            ),
            pt(f, 16, 1),
        );

        let module = FlowModule::new(externs, vec![nth_proc, caller_proc]);
        let lpvm = compile_module(&module).expect("POS-04 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold for recursive zipper");

        let zip_ty = PlainType::resource("Zip_nth_buf");
        let get_proc = lpvm
            .procs
            .iter()
            .find(|p| p.name == "nth_buf_get")
            .expect("nth_buf_get must exist");
        assert_eq!(get_proc.inputs.len(), 2);
        assert_eq!(get_proc.outputs.len(), 2);
        assert_eq!(get_proc.outputs[0].ty, buf);
        assert_eq!(get_proc.outputs[1].ty, zip_ty);

        let put_proc = lpvm
            .procs
            .iter()
            .find(|p| p.name == "nth_buf_put")
            .expect("nth_buf_put must exist");
        assert_eq!(put_proc.inputs.len(), 2);
        assert_eq!(put_proc.inputs[0].ty, zip_ty);
        assert_eq!(put_proc.inputs[1].ty, buf);
        assert_eq!(put_proc.outputs.len(), 1);
        assert_eq!(put_proc.outputs[0].ty, list_buf);

        let caller_ir = lpvm
            .procs
            .iter()
            .find(|p| p.name == "write_ninety_nine")
            .expect("write_ninety_nine must exist");
        assert_eq!(
            caller_ir.to_string(),
            concat!(
                "write_ninety_nine(xs_0 : List(Buf), i_0 : Int ; xs_1 : List(Buf)) <-\n",
                "  nth_buf_get(xs_0, i_0 ; focus_0 : Buf, z_0 : Zip_nth_buf),\n",
                "  append_int(focus_0, 99 ; res_0 : Buf),\n",
                "  nth_buf_put(z_0, res_0 ; xs_1 : List(Buf))."
            )
        );
    }

    #[test]
    fn pos_05_owned_capture_closure_and_promoted_shared_closure() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let f = "pos05.lam";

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
        ];

        // 1. Owned-capture closure consuming `b : Buf` once.
        let owned_clos_proc = FlowProcDecl::plain(
            "capture_and_freeze",
            vec![
                ProcParam::value("b", buf, pt(f, 4, 25)),
                ProcParam::value("base", PlainType::int(), pt(f, 4, 33)),
            ],
            shared_bytes.clone(),
            Expr::let_in(
                "finish",
                Expr::closure(
                    "delta",
                    ParamType::value(PlainType::int()),
                    shared_bytes,
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "append_int",
                            vec![
                                CallArg::Lens(LensExpr::var("b", pt(f, 6, 24))),
                                CallArg::Val(Expr::bin_op(
                                    BinOp::Add,
                                    Expr::var("base", pt(f, 6, 28)),
                                    Expr::var("delta", pt(f, 6, 35)),
                                    pt(f, 6, 28),
                                )),
                            ],
                            pt(f, 6, 13),
                        ),
                        Expr::call(
                            "freeze_buf",
                            vec![CallArg::Val(Expr::var("b", pt(f, 7, 16)))],
                            pt(f, 7, 5),
                        ),
                        pt(f, 6, 5),
                    ),
                    pt(f, 5, 16),
                ),
                Expr::apply_closure(
                    Expr::var("finish", pt(f, 9, 3)),
                    CallArg::Val(Expr::int(10, pt(f, 9, 10))),
                    pt(f, 9, 3),
                ),
                pt(f, 5, 3),
            ),
            pt(f, 4, 1),
        );

        // 2. Unrestricted-capture closure promoted to `!Fn(Int, Int)` and called twice!
        let shared_clos_proc = FlowProcDecl::plain(
            "apply_shared_twice",
            vec![ProcParam::value("k", PlainType::int(), pt(f, 12, 25))],
            PlainType::int(),
            Expr::let_in(
                "inc",
                Expr::promote_shared(
                    Expr::closure(
                        "x",
                        ParamType::value(PlainType::int()),
                        PlainType::int(),
                        Expr::bin_op(
                            BinOp::Add,
                            Expr::var("x", pt(f, 13, 30)),
                            Expr::var("k", pt(f, 13, 34)),
                            pt(f, 13, 30),
                        ),
                        pt(f, 13, 14),
                    ),
                    pt(f, 13, 13),
                ),
                Expr::let_in(
                    "y",
                    Expr::apply_closure(
                        Expr::var("inc", pt(f, 14, 11)),
                        CallArg::Val(Expr::int(5, pt(f, 14, 15))),
                        pt(f, 14, 11),
                    ),
                    Expr::apply_closure(
                        Expr::var("inc", pt(f, 15, 3)),
                        CallArg::Val(Expr::var("y", pt(f, 15, 7))),
                        pt(f, 15, 3),
                    ),
                    pt(f, 14, 3),
                ),
                pt(f, 13, 3),
            ),
            pt(f, 12, 1),
        );

        let module = FlowModule::new(externs, vec![owned_clos_proc, shared_clos_proc]);
        let lpvm = compile_module(&module).expect("POS-05 closures should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold on closures");
    }

    #[test]
    fn pos_06_fst_snd_let_pair_lens_and_non_tail_branch_framing() {
        let buf = PlainType::resource("Buf");
        let pair_ty = PlainType::tensor(buf.clone(), PlainType::int());
        let f = "pos06.lam";

        let externs = vec![ExternProcDecl::plain(
            "append_int",
            vec![
                ProcParam::borrow("b", buf.clone(), pt(f, 1, 24)),
                ProcParam::value("x", PlainType::int(), pt(f, 1, 36)),
            ],
            PlainType::unit(),
            pt(f, 1, 1),
        )];

        // Uses `fst(~p)`, `LetPairLens`, AND a non-tail `if` while keeping `log : Buf` framed!
        let body = Expr::let_in(
            "_",
            Expr::call(
                "append_int",
                vec![
                    CallArg::Lens(LensExpr::fst(
                        LensExpr::var("p", pt(f, 4, 26)),
                        pt(f, 4, 22),
                    )),
                    CallArg::Val(Expr::int(1, pt(f, 4, 30))),
                ],
                pt(f, 4, 11),
            ),
            Expr::let_in(
                "delta",
                Expr::if_expr(
                    Expr::var("flag", pt(f, 5, 18)),
                    Expr::int(10, pt(f, 5, 28)),
                    Expr::int(20, pt(f, 5, 36)),
                    pt(f, 5, 15),
                ),
                Expr::let_pair_lens(
                    "b",
                    "n",
                    LensExpr::var("p", pt(f, 6, 16)),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "append_int",
                            vec![
                                CallArg::Lens(LensExpr::var("log", pt(f, 7, 24))),
                                CallArg::Val(Expr::var("n", pt(f, 7, 29))),
                            ],
                            pt(f, 7, 13),
                        ),
                        Expr::call(
                            "append_int",
                            vec![
                                CallArg::Lens(LensExpr::var("b", pt(f, 8, 16))),
                                CallArg::Val(Expr::var("delta", pt(f, 8, 20))),
                            ],
                            pt(f, 8, 5),
                        ),
                        pt(f, 7, 5),
                    ),
                    pt(f, 6, 3),
                ),
                pt(f, 5, 3),
            ),
            pt(f, 4, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "update_pair",
                vec![
                    ProcParam::borrow("p", pair_ty, pt(f, 3, 18)),
                    ProcParam::borrow("log", buf, pt(f, 3, 45)),
                    ProcParam::value("flag", PlainType::bool_ty(), pt(f, 3, 60)),
                ],
                PlainType::unit(),
                body,
                pt(f, 3, 1),
            )],
        );

        let lpvm = compile_module(&module).expect("POS-06 should compile cleanly");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");

        // Verify `p` and `log` were NOT passed into `update_pair_branch_0` (context framing!).
        let branch_helper = lpvm
            .procs
            .iter()
            .find(|pr| pr.name == "update_pair_branch_0")
            .expect("non-tail branch helper must exist");
        assert_eq!(branch_helper.inputs.len(), 1);
        assert_eq!(branch_helper.inputs[0].ty, PlainType::bool_ty());
    }

    #[test]
    fn neg_00_spec000_use_after_consume_emits_exact_repair() {
        let handle = PlainType::resource("Handle");
        let f = "example.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "count_lines_owned",
                vec![ProcParam::value("h", handle.clone(), pt(f, 1, 24))],
                PlainType::int(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "close",
                vec![ProcParam::value("h", handle.clone(), pt(f, 1, 50))],
                PlainType::unit(),
                pt(f, 1, 40),
            ),
        ];

        let body = Expr::let_in(
            "n",
            Expr::call(
                "count_lines_owned",
                vec![CallArg::Val(Expr::var("h", pt(f, 2, 27)))],
                pt(f, 2, 9),
            ),
            Expr::call(
                "close",
                vec![CallArg::Val(Expr::var("h", pt(f, 2, 34)))],
                pt(f, 2, 28),
            ),
            pt(f, 2, 1),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "bad_close",
                vec![ProcParam::value("h", handle, pt(f, 1, 70))],
                PlainType::unit(),
                body,
                pt(f, 1, 60),
            )],
        );

        let errs = compile_module(&module).expect_err("NEG-00 must fail");
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].code, E_FLOW_USE_AFTER_CONSUME);
        assert_eq!(errs[0].location, pt(f, 2, 34));
        assert!(errs[0].violation.contains("example.lam:2:27"));
        assert!(errs[0].violation.contains("count_lines_owned"));
        assert_eq!(errs[0].repair.len(), 2);
        assert!(errs[0].repair[0].contains("~h"));
    }

    #[test]
    fn neg_01_borrow_conflict_on_aliased_lenses_and_val_plus_lens() {
        let buf = PlainType::resource("Buf");
        let f = "self_merge.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "merge_into",
                vec![
                    ProcParam::borrow("dst", buf.clone(), pt(f, 1, 24)),
                    ProcParam::borrow("src", buf.clone(), pt(f, 1, 39)),
                ],
                PlainType::unit(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "consume_and_borrow",
                vec![
                    ProcParam::value("owned", buf.clone(), pt(f, 1, 60)),
                    ProcParam::borrow("borrowed", buf.clone(), pt(f, 1, 75)),
                ],
                PlainType::unit(),
                pt(f, 1, 50),
            ),
        ];

        // Case A: `merge_into(~b, ~b)` (`specs/001` `NEG-01`)
        let mod_a = FlowModule::new(
            externs.clone(),
            vec![FlowProcDecl::plain(
                "self_merge",
                vec![ProcParam::borrow("b", buf.clone(), pt(f, 2, 17))],
                PlainType::unit(),
                Expr::call(
                    "merge_into",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 3, 14))),
                        CallArg::Lens(LensExpr::var("b", pt(f, 3, 18))),
                    ],
                    pt(f, 3, 3),
                ),
                pt(f, 2, 1),
            )],
        );

        let errs_a = compile_module(&mod_a).expect_err("NEG-01 aliased lenses must fail");
        assert_eq!(errs_a[0].code, E_FLOW_BORROW_CONFLICT);
        assert_eq!(errs_a[0].location, pt(f, 3, 18));
        assert!(errs_a[0].violation.contains("self_merge.lam:3:14"));
        assert!(errs_a[0].violation.contains("merge_into"));
        assert!(errs_a[0].repair.len() >= 2);

        // Case B: `consume_and_borrow(b, ~b)` (simultaneous value + lens in same call)
        let mod_b = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "val_and_lens",
                vec![ProcParam::value("b", buf, pt(f, 2, 17))],
                PlainType::unit(),
                Expr::call(
                    "consume_and_borrow",
                    vec![
                        CallArg::Val(Expr::var("b", pt(f, 3, 22))),
                        CallArg::Lens(LensExpr::var("b", pt(f, 3, 25))),
                    ],
                    pt(f, 3, 3),
                ),
                pt(f, 2, 1),
            )],
        );

        let errs_b = compile_module(&mod_b).expect_err("val + lens conflict must fail");
        assert_eq!(errs_b[0].code, E_FLOW_BORROW_CONFLICT);
        assert_eq!(errs_b[0].location, pt(f, 3, 25));
    }

    #[test]
    fn neg_02_locked_by_lens_in_let_pair_and_case_sum() {
        let buf = PlainType::resource("Buf");
        let pair_ty = PlainType::tensor(buf.clone(), PlainType::int());
        let f = "locked.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "inspect_pair",
                vec![ProcParam::borrow("p", pair_ty.clone(), pt(f, 1, 26))],
                PlainType::unit(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf, pt(f, 1, 50)),
                    ProcParam::value("n", PlainType::int(), pt(f, 1, 62)),
                ],
                PlainType::unit(),
                pt(f, 1, 40),
            ),
        ];

        let body = Expr::let_pair_lens(
            "b",
            "n",
            LensExpr::var("p", pt(f, 2, 16)),
            Expr::let_in(
                "_",
                Expr::call(
                    "inspect_pair",
                    vec![CallArg::Lens(LensExpr::var("p", pt(f, 3, 26)))],
                    pt(f, 3, 13),
                ),
                Expr::call(
                    "append_int",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 4, 16))),
                        CallArg::Val(Expr::var("n", pt(f, 4, 20))),
                    ],
                    pt(f, 4, 5),
                ),
                pt(f, 3, 5),
            ),
            pt(f, 2, 3),
        );

        let module = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "read_while_borrowed",
                vec![ProcParam::borrow("p", pair_ty, pt(f, 1, 80))],
                PlainType::unit(),
                body,
                pt(f, 1, 70),
            )],
        );

        let errs = compile_module(&module).expect_err("NEG-02 locked variable access must fail");
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].code, E_FLOW_LOCKED_BY_LENS);
        assert_eq!(errs[0].location, pt(f, 3, 26));
        assert!(errs[0].violation.contains("p🔒"));
        assert!(errs[0].violation.contains("locked.lam:2:16"));
        assert_eq!(errs[0].repair.len(), 2);
    }

    #[test]
    fn neg_03_branch_mismatch_on_asymmetric_consumption_and_typestate() {
        let handle = PlainType::resource("Handle");
        let closed_h = PlainType::resource("ClosedHandle");
        let f = "branch.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "close_handle",
                vec![ProcParam::value("h", handle.clone(), pt(f, 1, 26))],
                PlainType::unit(),
                pt(f, 1, 1),
            ),
            ExternProcDecl::plain(
                "transition_handle",
                vec![ProcParam::flow(
                    "h",
                    handle.clone(),
                    closed_h,
                    pt(f, 1, 55),
                )],
                PlainType::unit(),
                pt(f, 1, 40),
            ),
        ];

        // Case A: `specs/001` `NEG-03` (`h†` in `then`, `h : Handle` in `else`)
        let mod_a = FlowModule::new(
            externs.clone(),
            vec![FlowProcDecl::plain(
                "conditional_close",
                vec![
                    ProcParam::value("flag", PlainType::bool_ty(), pt(f, 1, 24)),
                    ProcParam::value("h", handle.clone(), pt(f, 1, 36)),
                ],
                PlainType::int(),
                Expr::if_expr(
                    Expr::var("flag", pt(f, 2, 6)),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "close_handle",
                            vec![CallArg::Val(Expr::var("h", pt(f, 2, 26)))],
                            pt(f, 2, 13),
                        ),
                        Expr::int(1, pt(f, 2, 30)),
                        pt(f, 2, 13),
                    ),
                    Expr::int(0, pt(f, 2, 40)),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            )],
        );

        let errs_a = compile_module(&mod_a).expect_err("NEG-03 branch consume mismatch must fail");
        assert_eq!(errs_a[0].code, E_FLOW_BRANCH_MISMATCH);
        assert_eq!(errs_a[0].location, pt(f, 2, 3));
        assert!(errs_a[0].violation.contains("h†"));
        assert!(errs_a[0].violation.contains("branch.lam:2:26"));
        assert_eq!(errs_a[0].repair.len(), 3);

        // Case B: Typestate divergence (`ClosedHandle` in `then`, `Handle` in `else`)
        let mod_b = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "diverging_typestate",
                vec![
                    ProcParam::value("flag", PlainType::bool_ty(), pt(f, 1, 24)),
                    ProcParam::borrow("h", handle, pt(f, 1, 36)),
                ],
                PlainType::unit(),
                Expr::if_expr(
                    Expr::var("flag", pt(f, 2, 6)),
                    Expr::call(
                        "transition_handle",
                        vec![CallArg::Lens(LensExpr::var("h", pt(f, 2, 35)))],
                        pt(f, 2, 17),
                    ),
                    Expr::unit(pt(f, 2, 45)),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            )],
        );

        let errs_b = compile_module(&mod_b).expect_err("typestate divergence must fail");
        assert_eq!(errs_b[0].code, E_FLOW_BRANCH_MISMATCH);
        assert!(errs_b[0].violation.contains("ClosedHandle"));
    }

    #[test]
    fn neg_04_closure_borrow_rejects_flow_param_and_unconsumed_capture() {
        let buf = PlainType::resource("Buf");
        let f = "closure.lam";

        let externs = vec![ExternProcDecl::plain(
            "append_int",
            vec![
                ProcParam::borrow("b", buf.clone(), pt(f, 1, 24)),
                ProcParam::value("x", PlainType::int(), pt(f, 1, 36)),
            ],
            PlainType::unit(),
            pt(f, 1, 1),
        )];

        let fn_ret_ty = PlainType::func(
            vec![ParamType::value(PlainType::int())],
            laminar_core::RetType::Plain(PlainType::unit()),
        );

        // Case A: `specs/001` `NEG-04` (`b : Buf / Buf` flow parameter captured in closure)
        let mod_a = FlowModule::new(
            externs.clone(),
            vec![FlowProcDecl::plain(
                "defer_write",
                vec![ProcParam::borrow("b", buf.clone(), pt(f, 1, 18))],
                fn_ret_ty.clone(),
                Expr::closure(
                    "x",
                    ParamType::value(PlainType::int()),
                    PlainType::unit(),
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 2, 32))),
                            CallArg::Val(Expr::var("x", pt(f, 2, 36))),
                        ],
                        pt(f, 2, 21),
                    ),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            )],
        );

        let errs_a = compile_module(&mod_a).expect_err("NEG-04 closure borrow must fail");
        assert_eq!(errs_a[0].code, E_FLOW_CLOSURE_BORROW);
        assert_eq!(errs_a[0].location, pt(f, 2, 32));
        assert!(errs_a[0].violation.contains("Buf / Buf"));
        assert_eq!(errs_a[0].repair.len(), 2);

        // Case B: Local owned `b : Buf` borrowed via `~b` inside closure without consuming/returning `b`!
        let mod_b = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "leak_in_closure",
                vec![ProcParam::value("b", buf, pt(f, 1, 18))],
                fn_ret_ty,
                Expr::closure(
                    "x",
                    ParamType::value(PlainType::int()),
                    PlainType::unit(),
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 2, 32))),
                            CallArg::Val(Expr::var("x", pt(f, 2, 36))),
                        ],
                        pt(f, 2, 21),
                    ),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 1),
            )],
        );

        let errs_b = compile_module(&mod_b).expect_err("unconsumed linear capture borrow must fail");
        assert_eq!(errs_b[0].code, E_FLOW_CLOSURE_BORROW);
        assert_eq!(errs_b[0].location, pt(f, 2, 32));
    }

    #[test]
    fn neg_05_unconsumed_linear_and_residual_and_promote_shared_errors() {
        let buf = PlainType::resource("Buf");
        let open_h = PlainType::resource("OpenHandle");
        let closed_h = PlainType::resource("ClosedHandle");
        let f = "neg05.lam";

        let externs = vec![ExternProcDecl::plain(
            "make_buf",
            vec![],
            buf.clone(),
            pt(f, 1, 1),
        )];

        // 1. Unconsumed linear local in `let b = make_buf() in 42`
        let mod_unconsumed = FlowModule::new(
            externs.clone(),
            vec![FlowProcDecl::plain(
                "leak_local",
                vec![],
                PlainType::int(),
                Expr::let_in(
                    "b",
                    Expr::call("make_buf", vec![], pt(f, 2, 11)),
                    Expr::int(42, pt(f, 3, 3)),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 20),
            )],
        );
        let errs_u = compile_module(&mod_unconsumed).expect_err("unconsumed local must fail");
        assert_eq!(errs_u[0].code, E_FLOW_UNCONSUMED_LINEAR);

        // 2. Wildcard `let _ = make_buf() in 42`
        let mod_wild = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "leak_wildcard",
                vec![],
                PlainType::int(),
                Expr::let_in(
                    "_",
                    Expr::call("make_buf", vec![], pt(f, 2, 11)),
                    Expr::int(42, pt(f, 3, 3)),
                    pt(f, 2, 3),
                ),
                pt(f, 1, 20),
            )],
        );
        let errs_w = compile_module(&mod_wild).expect_err("wildcard linear drop must fail");
        assert_eq!(errs_w[0].code, E_FLOW_UNCONSUMED_LINEAR);

        // 3. FlowParam residual mismatch (`h : OpenHandle / ClosedHandle` left as `OpenHandle`)
        let mod_res = FlowModule::new(
            vec![],
            vec![FlowProcDecl::plain(
                "forgot_transition",
                vec![ProcParam::flow("h", open_h, closed_h, pt(f, 2, 20))],
                PlainType::unit(),
                Expr::unit(pt(f, 3, 3)),
                pt(f, 2, 1),
            )],
        );
        let errs_r = compile_module(&mod_res).expect_err("residual mismatch must fail");
        assert_eq!(errs_r[0].code, E_FLOW_RESIDUAL_MISMATCH);

        // 4. `PromoteShared` directly on linear `b : Buf`
        let mod_prom = FlowModule::new(
            vec![],
            vec![FlowProcDecl::plain(
                "illegal_promote",
                vec![ProcParam::value("b", buf.clone(), pt(f, 2, 20))],
                PlainType::shared(buf),
                Expr::promote_shared(Expr::var("b", pt(f, 3, 5)), pt(f, 3, 3)),
                pt(f, 2, 1),
            )],
        );
        let errs_p = compile_module(&mod_prom).expect_err("illegal promote must fail");
        assert_eq!(errs_p[0].code, E_FLOW_TYPE_MISMATCH);
    }

    #[test]
    fn pos_07_unit_erased_sums_tier1_lens_lit_and_multi_site_closure_dispatch() {
        let buf = PlainType::resource("Buf");
        let maybe_buf = PlainType::sum(PlainType::unit(), buf.clone());
        let f = "pos07.lam";

        let externs = vec![
            ExternProcDecl::plain(
                "new_buf",
                vec![],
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
                "close_buf",
                vec![ProcParam::value("b", buf.clone(), pt(f, 3, 22))],
                PlainType::int(),
                pt(f, 3, 1),
            ),
        ];

        // Owned `CaseSum` over `1 ⊕ Buf` + `Inl(Unit)` / `Inr(buf)` + live `Assign` swap
        let sum_proc = FlowProcDecl::plain(
            "consume_maybe_buf",
            vec![
                ProcParam::value("opt", maybe_buf.clone(), pt(f, 5, 24)),
                ProcParam::value("flag", PlainType::bool_ty(), pt(f, 5, 42)),
            ],
            PlainType::int(),
            Expr::let_in(
                "rebuilt",
                Expr::case_sum(
                    Expr::var("opt", pt(f, 6, 20)),
                    "_",
                    Expr::inl(Expr::unit(pt(f, 7, 13)), buf.clone(), pt(f, 7, 9)),
                    "b",
                    Expr::let_in(
                        "fresh",
                        Expr::call("new_buf", vec![], pt(f, 8, 21)),
                        Expr::let_in(
                            "displaced",
                            Expr::assign(
                                LensExpr::var("b", pt(f, 9, 25)),
                                Expr::var("fresh", pt(f, 9, 31)),
                                pt(f, 9, 25),
                            ),
                            Expr::let_in(
                                "_",
                                Expr::let_in(
                                    "ignored",
                                    Expr::call(
                                        "close_buf",
                                        vec![CallArg::Val(Expr::var("displaced", pt(f, 10, 31)))],
                                        pt(f, 10, 21),
                                    ),
                                    Expr::unit(pt(f, 10, 42)),
                                    pt(f, 10, 13),
                                ),
                                Expr::inr(
                                    PlainType::unit(),
                                    Expr::var("b", pt(f, 11, 13)),
                                    pt(f, 11, 9),
                                ),
                                pt(f, 10, 9),
                            ),
                            pt(f, 9, 9),
                        ),
                        pt(f, 8, 9),
                    ),
                    pt(f, 6, 15),
                ),
                Expr::case_sum(
                    Expr::var("rebuilt", pt(f, 13, 8)),
                    "_",
                    Expr::int(0, pt(f, 14, 15)),
                    "b2",
                    // Multi-site closure dispatch (`flag` selects between two distinct linear closures!)
                    Expr::let_in(
                        "clos",
                        Expr::if_expr(
                            Expr::var("flag", pt(f, 15, 20)),
                            Expr::closure(
                                "k",
                                ParamType::value(PlainType::int()),
                                PlainType::int(),
                                Expr::let_in(
                                    "_",
                                    Expr::call(
                                        "append_int",
                                        vec![
                                            CallArg::Lens(LensExpr::var("b2", pt(f, 16, 32))),
                                            CallArg::Val(Expr::var("k", pt(f, 16, 37))),
                                        ],
                                        pt(f, 16, 21),
                                    ),
                                    Expr::call(
                                        "close_buf",
                                        vec![CallArg::Val(Expr::var("b2", pt(f, 17, 31)))],
                                        pt(f, 17, 21),
                                    ),
                                    pt(f, 16, 13),
                                ),
                                pt(f, 15, 30),
                            ),
                            Expr::closure(
                                "k",
                                ParamType::value(PlainType::int()),
                                PlainType::int(),
                                Expr::call(
                                    "close_buf",
                                    vec![CallArg::Val(Expr::var("b2", pt(f, 18, 31)))],
                                    pt(f, 18, 21),
                                ),
                                pt(f, 18, 10),
                            ),
                            pt(f, 15, 17),
                        ),
                        Expr::apply_closure(
                            Expr::var("clos", pt(f, 19, 9)),
                            CallArg::Val(Expr::int(7, pt(f, 19, 14))),
                            pt(f, 19, 9),
                        ),
                        pt(f, 15, 7),
                    ),
                    pt(f, 13, 3),
                ),
                pt(f, 6, 3),
            ),
            pt(f, 5, 1),
        );

        let module = FlowModule::new(externs, vec![sum_proc]);
        let lpvm = compile_module(&module).expect("POS-07 should compile cleanly");
        verify_lpvm_invariants(&lpvm)
            .expect("LPVM_L invariants must hold for unit-erased sums & multi-closure dispatch");
    }

    #[test]
    fn neg_06_shadowed_linear_leak_and_live_swap_drop_caught() {
        let buf = PlainType::resource("Buf");
        let f = "neg06.lam";

        let externs = vec![
            ExternProcDecl::plain("new_buf", vec![], buf.clone(), pt(f, 1, 1)),
            ExternProcDecl::plain(
                "close_buf",
                vec![ProcParam::value("b", buf.clone(), pt(f, 2, 22))],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
        ];

        // 1. Shadowing `let b = new_buf() in let b = new_buf() in close_buf(b)` must catch leaked outer `b`!
        let mod_shadow = FlowModule::new(
            externs.clone(),
            vec![FlowProcDecl::plain(
                "shadow_leak",
                vec![],
                PlainType::unit(),
                Expr::let_in(
                    "b",
                    Expr::call("new_buf", vec![], pt(f, 4, 11)),
                    Expr::let_in(
                        "b",
                        Expr::call("new_buf", vec![], pt(f, 5, 11)),
                        Expr::call(
                            "close_buf",
                            vec![CallArg::Val(Expr::var("b", pt(f, 6, 13)))],
                            pt(f, 6, 3),
                        ),
                        pt(f, 5, 3),
                    ),
                    pt(f, 4, 3),
                ),
                pt(f, 3, 1),
            )],
        );
        let errs_s = compile_module(&mod_shadow).expect_err("shadowed linear leak must fail");
        assert_eq!(errs_s[0].code, E_FLOW_UNCONSUMED_LINEAR);
        assert_eq!(errs_s[0].location, pt(f, 4, 3));

        // 2. `let _ = (~b := fresh)` when `b : Buf` is LIVE drops displaced `Buf`!
        let mod_swap_drop = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "drop_displaced",
                vec![
                    ProcParam::value("b", buf.clone(), pt(f, 3, 22)),
                    ProcParam::value("fresh", buf, pt(f, 3, 30)),
                ],
                PlainType::unit(),
                Expr::let_in(
                    "_",
                    Expr::assign(
                        LensExpr::var("b", pt(f, 4, 12)),
                        Expr::var("fresh", pt(f, 4, 18)),
                        pt(f, 4, 12),
                    ),
                    Expr::call(
                        "close_buf",
                        vec![CallArg::Val(Expr::var("b", pt(f, 5, 13)))],
                        pt(f, 5, 3),
                    ),
                    pt(f, 4, 3),
                ),
                pt(f, 3, 1),
            )],
        );
        let errs_d = compile_module(&mod_swap_drop).expect_err("dropping displaced linear focus must fail");
        assert_eq!(errs_d[0].code, E_FLOW_UNCONSUMED_LINEAR);
    }

    #[test]
    fn spec006_t_bytes_duplication_shared_closure_and_const_bytes_lowering() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let f = "spec006_pos.lam";

        let externs = vec![
            ExternProcDecl::plain("alloc_buf", vec![], buf.clone(), pt(f, 1, 1)),
            ExternProcDecl::plain(
                "append_bytes",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 2, 26)),
                    ProcParam::value("s", shared_bytes.clone(), pt(f, 2, 41)),
                ],
                PlainType::unit(),
                pt(f, 2, 1),
            ),
            ExternProcDecl::plain(
                "append_int",
                vec![
                    ProcParam::borrow("b", buf.clone(), pt(f, 3, 24)),
                    ProcParam::value("x", PlainType::int(), pt(f, 3, 39)),
                ],
                PlainType::unit(),
                pt(f, 3, 1),
            ),
            ExternProcDecl::plain(
                "freeze_buf",
                vec![ProcParam::value("b", buf.clone(), pt(f, 4, 24))],
                shared_bytes.clone(),
                pt(f, 4, 1),
            ),
            ExternProcDecl::plain(
                "get_byte",
                vec![
                    ProcParam::value("s", shared_bytes.clone(), pt(f, 5, 22)),
                    ProcParam::value("idx", PlainType::int(), pt(f, 5, 33)),
                ],
                PlainType::int(),
                pt(f, 5, 1),
            ),
        ];

        // 1. `POS-02`: `frame_v1_tag(tag: Int) -> !Bytes`
        let frame_body = Expr::let_in(
            "b",
            Expr::call("alloc_buf", vec![], pt(f, 8, 13)),
            Expr::let_in(
                "_",
                Expr::call(
                    "append_bytes",
                    vec![
                        CallArg::Lens(LensExpr::var("b", pt(f, 9, 18))),
                        CallArg::Val(Expr::bytes(b"LAM\x01".as_slice(), pt(f, 9, 22))),
                    ],
                    pt(f, 9, 5),
                ),
                Expr::let_in(
                    "_",
                    Expr::call(
                        "append_int",
                        vec![
                            CallArg::Lens(LensExpr::var("b", pt(f, 10, 16))),
                            CallArg::Val(Expr::var("tag", pt(f, 10, 20))),
                        ],
                        pt(f, 10, 5),
                    ),
                    Expr::call(
                        "freeze_buf",
                        vec![CallArg::Val(Expr::var("b", pt(f, 11, 16)))],
                        pt(f, 11, 5),
                    ),
                    pt(f, 10, 5),
                ),
                pt(f, 9, 5),
            ),
            pt(f, 8, 5),
        );

        let frame_proc = FlowProcDecl::plain(
            "frame_v1_tag",
            vec![ProcParam::value("tag", PlainType::int(), pt(f, 7, 19))],
            shared_bytes.clone(),
            frame_body,
            pt(f, 7, 1),
        );

        // 2. Zero-cleanup drop + unrestricted duplication + `!Fn(Int, Int)` shared closure capture
        let shared_reader_body = Expr::let_in(
            "_",
            Expr::bytes(b"PING".as_slice(), pt(f, 15, 13)),
            Expr::let_in(
                "hdr",
                Expr::bytes(b"LAM\x01".as_slice(), pt(f, 16, 15)),
                Expr::let_in(
                    "sum_first_two",
                    Expr::bin_op(
                        BinOp::Add,
                        Expr::call(
                            "get_byte",
                            vec![
                                CallArg::Val(Expr::var("hdr", pt(f, 17, 32))),
                                CallArg::Val(Expr::int(0, pt(f, 17, 37))),
                            ],
                            pt(f, 17, 23),
                        ),
                        Expr::call(
                            "get_byte",
                            vec![
                                CallArg::Val(Expr::var("hdr", pt(f, 17, 52))),
                                CallArg::Val(Expr::int(1, pt(f, 17, 57))),
                            ],
                            pt(f, 17, 43),
                        ),
                        pt(f, 17, 23),
                    ),
                    Expr::let_in(
                        "read_at",
                        Expr::promote_shared(
                            Expr::closure(
                                "i",
                                ParamType::value(PlainType::int()),
                                PlainType::int(),
                                Expr::call(
                                    "get_byte",
                                    vec![
                                        CallArg::Val(Expr::var("hdr", pt(f, 18, 49))),
                                        CallArg::Val(Expr::var("i", pt(f, 18, 54))),
                                    ],
                                    pt(f, 18, 40),
                                ),
                                pt(f, 18, 20),
                            ),
                            pt(f, 18, 19),
                        ),
                        Expr::bin_op(
                            BinOp::Add,
                            Expr::var("sum_first_two", pt(f, 19, 5)),
                            Expr::bin_op(
                                BinOp::Add,
                                Expr::apply_closure(
                                    Expr::var("read_at", pt(f, 19, 21)),
                                    CallArg::Val(Expr::int(2, pt(f, 19, 29))),
                                    pt(f, 19, 21),
                                ),
                                Expr::apply_closure(
                                    Expr::var("read_at", pt(f, 19, 34)),
                                    CallArg::Val(Expr::int(3, pt(f, 19, 42))),
                                    pt(f, 19, 34),
                                ),
                                pt(f, 19, 21),
                            ),
                            pt(f, 19, 5),
                        ),
                        pt(f, 18, 5),
                    ),
                    pt(f, 17, 5),
                ),
                pt(f, 16, 5),
            ),
            pt(f, 15, 5),
        );

        let reader_proc = FlowProcDecl::plain(
            "sum_header_via_shared_clos",
            vec![],
            PlainType::int(),
            shared_reader_body,
            pt(f, 14, 1),
        );

        let module = FlowModule::new(externs, vec![frame_proc, reader_proc]);
        let lpvm = compile_module(&module).expect("spec006 T-Bytes module must compile");
        verify_lpvm_invariants(&lpvm).expect("LPVM_L invariants must hold");

        let frame_ir = lpvm
            .procs
            .iter()
            .find(|p| p.name == "frame_v1_tag")
            .expect("frame_v1_tag present");
        assert_eq!(
            frame_ir.to_string(),
            concat!(
                "frame_v1_tag(tag_0 : Int ; out_0 : !Bytes) <-\n",
                "  alloc_buf(; b_0 : Buf),\n",
                "  const_bytes(b\"LAM\\x01\" ; bytes_0 : !Bytes),\n",
                "  append_bytes(b_0, bytes_0 ; b_1 : Buf),\n",
                "  append_int(b_1, tag_0 ; b_2 : Buf),\n",
                "  freeze_buf(b_2 ; out_0 : !Bytes)."
            )
        );

        let reader_ir = lpvm
            .procs
            .iter()
            .find(|p| p.name == "sum_header_via_shared_clos")
            .expect("sum_header_via_shared_clos present");
        let reader_text = reader_ir.to_string();
        assert!(reader_text.contains("const_bytes(b\"LAM\\x01\" ; hdr_0 : !Bytes)"));
    }

    #[test]
    fn spec006_neg_03_mutate_bytes_via_buf_lens_and_type_mismatch() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let f = "mutate_bytes.lam";

        let externs = vec![ExternProcDecl::plain(
            "set_buf",
            vec![
                ProcParam::borrow("b", buf.clone(), pt(f, 1, 21)),
                ProcParam::value("idx", PlainType::int(), pt(f, 1, 33)),
                ProcParam::value("val", PlainType::int(), pt(f, 1, 43)),
            ],
            PlainType::unit(),
            pt(f, 1, 1),
        )];

        // 1. `NEG-03`: passing `~hdr` (`hdr : !Bytes`) to `set_buf(b: Buf / Buf, ...)`
        let mod_neg03 = FlowModule::new(
            externs,
            vec![FlowProcDecl::plain(
                "overwrite_literal",
                vec![],
                shared_bytes,
                Expr::let_in(
                    "hdr",
                    Expr::bytes(b"LAM\x01".as_slice(), pt(f, 4, 15)),
                    Expr::let_in(
                        "_",
                        Expr::call(
                            "set_buf",
                            vec![
                                CallArg::Lens(LensExpr::var("hdr", pt(f, 5, 11))),
                                CallArg::Val(Expr::int(0, pt(f, 5, 17))),
                                CallArg::Val(Expr::int(88, pt(f, 5, 20))),
                            ],
                            pt(f, 5, 3),
                        ),
                        Expr::var("hdr", pt(f, 6, 3)),
                        pt(f, 5, 3),
                    ),
                    pt(f, 4, 3),
                ),
                pt(f, 3, 1),
            )],
        );

        let errs = compile_module(&mod_neg03).expect_err("NEG-03 mutating !Bytes as Buf / Buf must fail");
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].code, E_FLOW_TYPE_MISMATCH);
        assert_eq!(errs[0].location, pt(f, 5, 11));
        assert!(errs[0].violation.contains("Buf / Buf"));
        assert!(errs[0].violation.contains("!Bytes"));
        assert!(errs[0].repair[0].contains("append_bytes(~b, hdr)"));

        // 2. Checking `b"LAM\x01"` directly against `Buf` or `Int` fails with `E-FLOW-TYPE-MISMATCH`
        for bad_ret in [buf, PlainType::int()] {
            let mod_bad_ret = FlowModule::new(
                vec![],
                vec![FlowProcDecl::plain(
                    "wrong_ret",
                    vec![],
                    bad_ret,
                    Expr::bytes(b"LAM\x01".as_slice(), pt(f, 2, 3)),
                    pt(f, 1, 1),
                )],
            );
            let errs_ret = compile_module(&mod_bad_ret).expect_err("Bytes literal != Buf / Int");
            assert_eq!(errs_ret[0].code, E_FLOW_TYPE_MISMATCH);
        }
    }
}
