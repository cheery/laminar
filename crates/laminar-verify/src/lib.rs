//! Backward Horn Safety Verification (`Oct_≠`), Verified Assertion Erasure, and
//! Linearity-Preserving Two-Phase Neededness DCE on `LPVM_L`
//! (`specs/003-horn-verification.md`).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod dce;
pub mod octagon;
pub mod verifier;

use laminar_core::{Diagnostic, LpvmModule};

pub use dce::{
    optimize_neededness, optimize_neededness_with_registry, summarize_module_neededness,
    ProcNeedSummary,
};
pub use octagon::{Diseq, OctDomain, DEFAULT_MAX_SPLITS};
pub use verifier::{
    compute_call_sccs, erase_assertions, verify_module, verify_module_with_registry, CallScc,
    PrimEffectClass, PrimRegistry, PrimSpec, ERR_DIV_BY_ZERO, ERR_NONTERMINATING_RECURSION,
    ERR_POSTCOND_UNMET, ERR_PRECOND_UNMET, ERR_UNPROVEN_ASSERT,
};

/// Runs the complete 3-stage `LPVM_L` verification and optimization pipeline
/// (`specs/003-horn-verification.md` §3):
///
/// 1. **Stage 1**: Bidirectional `Oct_≠` safety, contract, and termination verification.
/// 2. **Stage 2**: Verified compile-time `assert_cmp` erasure.
/// 3. **Stage 3**: Linearity-preserving 2-phase interprocedural neededness & carrier-identity DCE.
pub fn verify_and_optimize(
    module: &LpvmModule,
    public_roots: &[&str],
) -> Result<LpvmModule, Vec<Diagnostic>> {
    verify_and_optimize_with_registry(module, public_roots, &PrimRegistry::with_builtins())
}

/// Runs the 3-stage verification and optimization pipeline with a custom [`PrimRegistry`].
pub fn verify_and_optimize_with_registry(
    module: &LpvmModule,
    public_roots: &[&str],
    registry: &PrimRegistry,
) -> Result<LpvmModule, Vec<Diagnostic>> {
    verify_module_with_registry(module, registry)?;
    let mut erased = module.clone();
    erase_assertions(&mut erased);
    Ok(optimize_neededness_with_registry(
        &erased,
        public_roots,
        registry,
    ))
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use laminar_core::{
        CmpOp, LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType,
        PosTerm, ProcContracts, RelAtom, Span, TypedReg, VarExpr,
    };

    use super::{
        optimize_neededness, verify_and_optimize, verify_and_optimize_with_registry,
        verify_module, PrimEffectClass, PrimRegistry, PrimSpec, ERR_DIV_BY_ZERO,
        ERR_NONTERMINATING_RECURSION, ERR_POSTCOND_UNMET, ERR_PRECOND_UNMET, ERR_UNPROVEN_ASSERT,
    };

    fn var(name: &str) -> LinTerm {
        LinTerm::Base(PosTerm::Var(name.into()))
    }

    fn cst(n: i64) -> LinTerm {
        LinTerm::Base(PosTerm::Const(n))
    }

    fn meas(m: &str, r: &str) -> LinTerm {
        LinTerm::Base(PosTerm::Measure {
            measure: m.into(),
            reg: r.into(),
        })
    }

    fn atom(op: CmpOp, lhs: LinTerm, rhs: LinTerm) -> RelAtom {
        RelAtom { op, lhs, rhs }
    }

    /// Asserts that every procedure in `module` obeys single-assignment, scoped
    /// reads, and exact single consumption (`use_count == 1`) of all linear
    /// capabilities along every root-to-leaf path (`T02`, `T05`, `DCE-LinGuard`).
    fn assert_linear_single_use_invariants(module: &LpvmModule) {
        let proc_sigs: BTreeMap<&str, (&[TypedReg], &[TypedReg])> = module
            .procs
            .iter()
            .map(|p| (p.name.as_str(), (p.inputs.as_slice(), p.outputs.as_slice())))
            .collect();

        for proc_ir in &module.procs {
            let mut scope: BTreeMap<String, PlainType> = BTreeMap::new();
            let mut linear_uses: BTreeMap<String, usize> = BTreeMap::new();
            for inp in &proc_ir.inputs {
                assert!(
                    scope.insert(inp.name.clone(), inp.ty.clone()).is_none(),
                    "duplicate input `{}` in `{}`",
                    inp.name,
                    proc_ir.name
                );
                if inp.ty.is_linear() {
                    linear_uses.insert(inp.name.clone(), 0);
                }
            }
            check_body_linearity(
                &proc_ir.name,
                &proc_ir.body,
                &proc_ir.outputs,
                &proc_sigs,
                &scope,
                &linear_uses,
            );
        }
    }

    fn check_body_linearity(
        proc_name: &str,
        body: &LpvmBody,
        head_outputs: &[TypedReg],
        proc_sigs: &BTreeMap<&str, (&[TypedReg], &[TypedReg])>,
        scope_in: &BTreeMap<String, PlainType>,
        uses_in: &BTreeMap<String, usize>,
    ) {
        let mut scope = scope_in.clone();
        let mut uses = uses_in.clone();

        for goal in &body.goals {
            if let LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } = goal
            {
                if let Some(&(exp_in, exp_out)) = proc_sigs.get(callee.as_str()) {
                    assert_eq!(
                        inputs.len(),
                        exp_in.len(),
                        "call arity mismatch on `{}` in `{}`",
                        callee,
                        proc_name
                    );
                    assert_eq!(
                        outputs.len(),
                        exp_out.len(),
                        "call output arity mismatch on `{}` in `{}`",
                        callee,
                        proc_name
                    );
                }
            }

            for r in goal.input_regs() {
                let ty = scope.get(r).unwrap_or_else(|| {
                    panic!(
                        "unbound register `{}` read in `{}` at `{}`",
                        r, proc_name, goal
                    )
                });
                if ty.is_linear() {
                    let count = uses.get_mut(r).expect("tracked linear reg");
                    *count += 1;
                    assert_eq!(
                        *count, 1,
                        "linear register `{}` consumed {} times in `{}`",
                        r, *count, proc_name
                    );
                }
            }

            for def in goal.defined_regs() {
                assert!(
                    scope.insert(def.name.clone(), def.ty.clone()).is_none(),
                    "non-single-assignment redefinition of `{}` in `{}`",
                    def.name,
                    proc_name
                );
                if def.ty.is_linear() {
                    uses.insert(def.name.clone(), 0);
                }
            }
        }

        match &body.end {
            LpvmEnd::Done => {
                let mut seen_out = BTreeSet::new();
                for out_reg in head_outputs {
                    let ty = scope.get(&out_reg.name).unwrap_or_else(|| {
                        panic!("unbound head output `{}` in `{}`", out_reg.name, proc_name)
                    });
                    assert_eq!(ty, &out_reg.ty, "head output type mismatch in `{}`", proc_name);
                    if ty.is_linear() {
                        assert!(
                            seen_out.insert(&out_reg.name),
                            "aliased linear head output `{}` in `{}`",
                            out_reg.name,
                            proc_name
                        );
                        let count = uses.get_mut(&out_reg.name).expect("tracked linear reg");
                        *count += 1;
                    }
                }
                for (lin_reg, count) in &uses {
                    assert_eq!(
                        *count, 1,
                        "linear register `{}` ended path in `{}` with use count {} (expected 1)",
                        lin_reg, proc_name, count
                    );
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
                    if let LpvmVal::Reg(r) = opnd {
                        let ty = scope.get(r).unwrap_or_else(|| {
                            panic!("unbound switch guard `{}` in `{}`", r, proc_name)
                        });
                        assert!(
                            ty.is_unrestricted(),
                            "switch guard `{}` in `{}` must be unrestricted scalar",
                            r,
                            proc_name
                        );
                    }
                }
                check_body_linearity(proc_name, on_true, head_outputs, proc_sigs, &scope, &uses);
                check_body_linearity(proc_name, on_false, head_outputs, proc_sigs, &scope, &uses);
            }
        }
    }

    fn build_nth_buf_get_proc() -> LpvmProc {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");
        let zip_nth = PlainType::resource("ZipNth");

        let on_true = LpvmBody::done(vec![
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
        ]);

        let on_false = LpvmBody::done(vec![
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
        ]);

        LpvmProc::new(
            "nth_buf_get",
            vec![
                TypedReg::new("xs_0", list_buf),
                TypedReg::new("i_0", PlainType::int()),
            ],
            vec![TypedReg::new("focus", buf), TypedReg::new("z_out", zip_nth)],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("i_0"),
                LpvmVal::IntLit(0),
                on_true,
                on_false,
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Lt, var("i_0"), meas("len", "xs_0")),
            ],
            ensures: vec![atom(CmpOp::Eq, meas("depth", "z_out"), var("i_0"))],
            decreases: Some(VarExpr::Term(var("i_0"))),
        })
    }

    #[test]
    fn pos_01_clamped_ratio_discharges_div_by_zero_and_postcondition_across_switch_cmp() {
        let proc_ir = LpvmProc::new(
            "clamped_ratio",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("a_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("a_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("d_0", PlainType::int())],
                }],
                CmpOp::Le,
                LpvmVal::reg("d_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "div_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("d_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Ge, var("x_0"), cst(0))],
            ensures: vec![atom(CmpOp::Ge, var("out_0"), cst(0))],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![proc_ir.clone()],
        };
        let opt = verify_and_optimize(&module, &["clamped_ratio"]).expect("POS-01 must verify");
        assert_eq!(opt.procs.len(), 1);
        assert_eq!(opt.procs[0].body, proc_ir.body);
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn pos_02_recursive_linear_lens_nth_buf_get_verifies_safety_variant_and_ensures() {
        let module = LpvmModule {
            procs: vec![build_nth_buf_get_proc()],
        };
        let opt = verify_and_optimize(&module, &["nth_buf_get"]).expect("POS-02 must verify");
        assert_eq!(opt.procs.len(), 1);
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn pos_03_write_head_checked_erases_assert_and_collapses_len_buf_pure_observer() {
        let buf = PlainType::resource("Buf");
        let proc_ir = LpvmProc::new(
            "write_head_checked",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("v_0", PlainType::int()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("b_1", buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("idx_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Lt,
                    lhs: LpvmVal::reg("idx_0"),
                    rhs: LpvmVal::reg("n_0"),
                },
                LpvmGoal::PrimOp {
                    op: "set_buf".into(),
                    inputs: vec![
                        LpvmVal::reg("b_1"),
                        LpvmVal::reg("idx_0"),
                        LpvmVal::reg("v_0"),
                    ],
                    outputs: vec![TypedReg::new("b_out", buf.clone())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(1), meas("len", "b_0"))],
            ensures: vec![atom(CmpOp::Eq, meas("len", "b_out"), meas("len", "b_0"))],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![proc_ir],
        };
        let opt =
            verify_and_optimize(&module, &["write_head_checked"]).expect("POS-03 must verify");
        assert_linear_single_use_invariants(&opt);

        let expected_goals = vec![
            LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("idx_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "set_buf".into(),
                inputs: vec![
                    LpvmVal::reg("b_0"),
                    LpvmVal::reg("idx_0"),
                    LpvmVal::reg("v_0"),
                ],
                outputs: vec![TypedReg::new("b_out", buf)],
            },
        ];
        assert_eq!(opt.procs[0].body, LpvmBody::done(expected_goals));
    }

    #[test]
    fn pos_04_interprocedural_dce_strips_framed_linear_passthrough_and_retains_effect_root() {
        let buf = PlainType::resource("Buf");
        let handle = PlainType::resource("Handle");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        let audit_close = LpvmProc::new(
            "audit_close",
            vec![
                TypedReg::new("h_0", handle.clone()),
                TypedReg::new("tag_0", PlainType::int()),
            ],
            vec![TypedReg::new("status_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("h_0")],
                    outputs: vec![],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("tag_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("status_0", PlainType::int())],
                },
            ]),
        );

        let branch_step = LpvmProc::new(
            "branch_step",
            vec![
                TypedReg::new("flag_0", PlainType::bool_ty()),
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("cfg_0", shared_bytes.clone()),
                TypedReg::new("z_0", buf.clone()),
                TypedReg::new("h_0", handle.clone()),
            ],
            vec![
                TypedReg::new("r_0", PlainType::int()),
                TypedReg::new("z_out", buf.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::Call {
                    callee: "audit_close".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("unused_st", PlainType::int())],
                }],
                CmpOp::Eq,
                LpvmVal::reg("flag_0"),
                LpvmVal::IntLit(1),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(10)],
                        outputs: vec![TypedReg::new("r_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_buf".into(),
                        inputs: vec![LpvmVal::reg("z_0")],
                        outputs: vec![
                            TypedReg::new("ghost_n", PlainType::int()),
                            TypedReg::new("z_out", buf.clone()),
                        ],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(10)],
                        outputs: vec![TypedReg::new("r_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_buf".into(),
                        inputs: vec![LpvmVal::reg("z_0")],
                        outputs: vec![
                            TypedReg::new("ghost_m", PlainType::int()),
                            TypedReg::new("z_out", buf.clone()),
                        ],
                    },
                ]),
            ),
        );

        let export_entry = LpvmProc::new(
            "export_entry",
            vec![
                TypedReg::new("flag_0", PlainType::bool_ty()),
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("cfg_0", shared_bytes),
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("h_0", handle.clone()),
            ],
            vec![TypedReg::new("b_2", buf.clone())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "branch_step".into(),
                    inputs: vec![
                        LpvmVal::reg("flag_0"),
                        LpvmVal::reg("x_0"),
                        LpvmVal::reg("cfg_0"),
                        LpvmVal::reg("b_0"),
                        LpvmVal::reg("h_0"),
                    ],
                    outputs: vec![
                        TypedReg::new("r_0", PlainType::int()),
                        TypedReg::new("b_1", buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("r_0")],
                    outputs: vec![TypedReg::new("b_2", buf.clone())],
                },
            ]),
        );

        let module = LpvmModule {
            procs: vec![audit_close, branch_step, export_entry],
        };
        let opt = verify_and_optimize(&module, &["export_entry"]).expect("POS-04 must verify");
        assert_linear_single_use_invariants(&opt);

        let opt_audit = opt
            .procs
            .iter()
            .find(|p| p.name == "audit_close")
            .expect("audit_close retained");
        assert_eq!(opt_audit.inputs, vec![TypedReg::new("h_0", handle.clone())]);
        assert!(opt_audit.outputs.is_empty());
        assert_eq!(
            opt_audit.body,
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "close_handle".into(),
                inputs: vec![LpvmVal::reg("h_0")],
                outputs: vec![],
            }])
        );

        let opt_branch = opt
            .procs
            .iter()
            .find(|p| p.name == "branch_step")
            .expect("branch_step retained");
        assert_eq!(
            opt_branch.inputs,
            vec![
                TypedReg::new("flag_0", PlainType::bool_ty()),
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("h_0", handle),
            ]
        );
        assert_eq!(
            opt_branch.outputs,
            vec![TypedReg::new("r_0", PlainType::int())]
        );

        let opt_entry = opt
            .procs
            .iter()
            .find(|p| p.name == "export_entry")
            .expect("export_entry retained");
        assert_eq!(
            opt_entry.body,
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "branch_step".into(),
                    inputs: vec![
                        LpvmVal::reg("flag_0"),
                        LpvmVal::reg("x_0"),
                        LpvmVal::reg("h_0"),
                    ],
                    outputs: vec![TypedReg::new("r_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("r_0")],
                    outputs: vec![TypedReg::new("b_2", buf)],
                },
            ])
        );
    }

    #[test]
    fn count_up_difference_variant_verifies_recursive_buffer_fill() {
        let buf = PlainType::resource("Buf");
        let fill_zeros = LpvmProc::new(
            "fill_zeros",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("i_0", PlainType::int()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("b_1", buf.clone()),
                    ],
                }],
                CmpOp::Eq,
                LpvmVal::reg("i_0"),
                LpvmVal::reg("n_0"),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![
                        TypedReg::new("unused_n", PlainType::int()),
                        TypedReg::new("b_out", buf.clone()),
                    ],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "set_buf".into(),
                        inputs: vec![
                            LpvmVal::reg("b_1"),
                            LpvmVal::reg("i_0"),
                            LpvmVal::IntLit(0),
                        ],
                        outputs: vec![TypedReg::new("b_2", buf.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("i_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("i_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "fill_zeros".into(),
                        inputs: vec![LpvmVal::reg("b_2"), LpvmVal::reg("i_1")],
                        outputs: vec![TypedReg::new("b_out", buf)],
                    },
                ]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Le, var("i_0"), meas("len", "b_0")),
            ],
            ensures: vec![atom(CmpOp::Eq, meas("len", "b_out"), meas("len", "b_0"))],
            decreases: Some(VarExpr::Diff(
                PosTerm::Measure {
                    measure: "len".into(),
                    reg: "b_0".into(),
                },
                PosTerm::Var("i_0".into()),
            )),
        });

        let module = LpvmModule {
            procs: vec![fill_zeros],
        };
        let opt = verify_and_optimize(&module, &["fill_zeros"])
            .expect("count-up `decreases len(b_0) - i_0` must verify");
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn asymmetric_branch_head_output_preserves_linearity_without_unbound_head_reg() {
        let buf = PlainType::resource("Buf");
        let proc_ir = LpvmProc::new(
            "maybe_append",
            vec![
                TypedReg::new("flag_0", PlainType::bool_ty()),
                TypedReg::new("b_0", buf.clone()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("flag_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("unused_n", PlainType::int()),
                        TypedReg::new("b_out", buf.clone()),
                    ],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(99)],
                    outputs: vec![TypedReg::new("b_out", buf)],
                }]),
            ),
        );

        let opt = optimize_neededness(&LpvmModule { procs: vec![proc_ir] }, &["maybe_append"]);
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn unannotated_helper_summary_and_custom_primitive_registry_verify_end_to_end() {
        let mut registry = PrimRegistry::with_builtins();
        registry.register(PrimSpec {
            name: "step_pos".into(),
            inputs: vec!["x_in".into()],
            outputs: vec!["x_out".into()],
            requires: vec![atom(CmpOp::Ge, var("x_in"), cst(1))],
            ensures: vec![atom(
                CmpOp::Eq,
                var("x_out"),
                LinTerm::VarOffset {
                    reg: "x_in".into(),
                    offset: 2,
                },
            )],
            effect_class: PrimEffectClass::Pure,
        });

        let helper = LpvmProc::new(
            "bump_one",
            vec![TypedReg::new("a_0", PlainType::int())],
            vec![TypedReg::new("r_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("a_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("r_0", PlainType::int())],
            }]),
        );

        let entry = LpvmProc::new(
            "caller",
            vec![TypedReg::new("n_0", PlainType::int())],
            vec![TypedReg::new("y_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "bump_one".into(),
                    inputs: vec![LpvmVal::reg("n_0")],
                    outputs: vec![TypedReg::new("t_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "step_pos".into(),
                    inputs: vec![LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("y_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Ge,
                    lhs: LpvmVal::reg("y_0"),
                    rhs: LpvmVal::IntLit(3),
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Ge, var("n_0"), cst(0))],
            ensures: vec![atom(CmpOp::Ge, var("y_0"), cst(3))],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![helper, entry],
        };
        let opt = verify_and_optimize_with_registry(&module, &["caller"], &registry)
            .expect("inferred helper summary + custom prim must verify");
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn neg_01_unguarded_div_by_zero_reports_exact_offset_witness() {
        let proc_ir = LpvmProc::new(
            "scale_offset",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("a_0", PlainType::int()),
            ],
            vec![TypedReg::new("q_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("a_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("d_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "div_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("d_0")],
                    outputs: vec![TypedReg::new("q_0", PlainType::int())],
                },
            ]),
        )
        .with_span(Span::point("div_bad.lam", 3, 5));

        let errs = verify_module(&LpvmModule { procs: vec![proc_ir] }).unwrap_err();
        assert_eq!(errs.len(), 1);
        let d = &errs[0];
        assert_eq!(d.code, ERR_DIV_BY_ZERO);
        assert_eq!(d.location, Span::point("div_bad.lam", 3, 5));
        assert!(
            d.violation.contains("x_0 = 0, a_0 = -1"),
            "unexpected violation: {}",
            d.violation
        );
        assert!(d.violation.contains("d_0 = 0"));
        assert_eq!(d.repair.len(), 2);
        assert!(d.blind_spot.is_some());
    }

    #[test]
    fn neg_02_off_by_one_assert_cmp_reports_zero_length_buffer_witness() {
        let buf = PlainType::resource("Buf");
        let proc_ir = LpvmProc::new(
            "check_slot_buggy",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("i_0", PlainType::int()),
            ],
            vec![TypedReg::new("b_1", buf.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "len_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("b_1", buf),
                    ],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Lt,
                    lhs: LpvmVal::reg("i_0"),
                    rhs: LpvmVal::reg("n_0"),
                },
            ]),
        )
        .with_span(Span::point("bounds_off_by_one.lam", 4, 5))
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Le, var("i_0"), meas("len", "b_0")),
            ],
            ensures: vec![],
            decreases: None,
        });

        let errs = verify_module(&LpvmModule { procs: vec![proc_ir] }).unwrap_err();
        assert_eq!(errs.len(), 1);
        let d = &errs[0];
        assert_eq!(d.code, ERR_UNPROVEN_ASSERT);
        assert_eq!(d.location, Span::point("bounds_off_by_one.lam", 4, 5));
        assert!(
            d.violation.contains("i_0 = 0, len(b_0) = 0"),
            "unexpected violation: {}",
            d.violation
        );
        assert!(d.violation.contains("n_0 = 0"));
        assert_eq!(d.repair.len(), 2);
        assert!(d.blind_spot.is_some());
    }

    #[test]
    fn neg_03_unmet_callee_precondition_reports_negative_index_witness() {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");
        let zip_nth = PlainType::resource("ZipNth");

        let caller = LpvmProc::new(
            "focus_missing_lower_bound",
            vec![
                TypedReg::new("xs_0", list_buf),
                TypedReg::new("i_0", PlainType::int()),
            ],
            vec![TypedReg::new("focus", buf), TypedReg::new("z_out", zip_nth)],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "nth_buf_get".into(),
                inputs: vec![LpvmVal::reg("xs_0"), LpvmVal::reg("i_0")],
                outputs: vec![
                    TypedReg::new("focus", PlainType::resource("Buf")),
                    TypedReg::new("z_out", PlainType::resource("ZipNth")),
                ],
            }]),
        )
        .with_span(Span::point("focus_bad.lam", 3, 5))
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Lt, var("i_0"), meas("len", "xs_0"))],
            ensures: vec![],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![build_nth_buf_get_proc(), caller],
        };
        let errs = verify_module(&module).unwrap_err();
        assert_eq!(errs.len(), 1);
        let d = &errs[0];
        assert_eq!(d.code, ERR_PRECOND_UNMET);
        assert_eq!(d.location, Span::point("focus_bad.lam", 3, 5));
        assert!(
            d.violation.contains("0 <= i_0") && d.violation.contains("i_0 = -1, len(xs_0) = 0"),
            "unexpected violation: {}",
            d.violation
        );
        assert_eq!(d.repair.len(), 2);
        assert!(d.blind_spot.is_some());
    }

    #[test]
    fn neg_04_stuttering_recursive_variant_reports_non_decreasing_witness() {
        let handle = PlainType::resource("Handle");
        let stutter = LpvmProc::new(
            "poll_retry_stutter",
            vec![
                TypedReg::new("retries_0", PlainType::int()),
                TypedReg::new("h_0", handle.clone()),
            ],
            vec![TypedReg::new("h_out", handle.clone())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("retries_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "touch_handle".into(),
                    inputs: vec![LpvmVal::reg("h_0")],
                    outputs: vec![TypedReg::new("h_out", handle.clone())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "touch_handle".into(),
                        inputs: vec![LpvmVal::reg("h_0")],
                        outputs: vec![TypedReg::new("h_1", handle.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "poll_retry_stutter".into(),
                        inputs: vec![LpvmVal::reg("retries_0"), LpvmVal::reg("h_1")],
                        outputs: vec![TypedReg::new("h_out", handle)],
                    },
                ]),
            ),
        )
        .with_span(Span::point("retry_loop.lam", 9, 9))
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(0), var("retries_0"))],
            ensures: vec![],
            decreases: Some(VarExpr::Term(var("retries_0"))),
        });

        let errs = verify_module(&LpvmModule { procs: vec![stutter] }).unwrap_err();
        assert_eq!(errs.len(), 1);
        let d = &errs[0];
        assert_eq!(d.code, ERR_NONTERMINATING_RECURSION);
        assert_eq!(d.location, Span::point("retry_loop.lam", 9, 9));
        assert!(
            d.violation.contains("retries_0 = 1")
                && d.violation
                    .contains("variant_curr = 1, variant_next = 1"),
            "unexpected violation: {}",
            d.violation
        );
        assert_eq!(d.repair.len(), 2);
        assert!(d.blind_spot.is_some());
    }

    #[test]
    fn missing_decreases_and_broken_ensures_emit_canonical_diagnostics() {
        let missing_dec = LpvmProc::new(
            "inf_loop",
            vec![TypedReg::new("n_0", PlainType::int())],
            vec![TypedReg::new("r_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "inf_loop".into(),
                inputs: vec![LpvmVal::reg("n_0")],
                outputs: vec![TypedReg::new("r_0", PlainType::int())],
            }]),
        );
        let errs_rec = verify_module(&LpvmModule {
            procs: vec![missing_dec],
        })
        .unwrap_err();
        assert_eq!(errs_rec[0].code, ERR_NONTERMINATING_RECURSION);

        let bad_post = LpvmProc::new(
            "bad_abs",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("y_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("y_0", PlainType::int())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(CmpOp::Ge, var("y_0"), cst(0))],
            decreases: None,
        });
        let errs_post = verify_module(&LpvmModule {
            procs: vec![bad_post],
        })
        .unwrap_err();
        assert_eq!(errs_post[0].code, ERR_POSTCOND_UNMET);
        assert!(errs_post[0].violation.contains("x_0 = -1"));
    }

    #[test]
    fn recursive_carrier_identity_strips_linear_passthrough_across_scc() {
        let buf = PlainType::resource("Buf");
        let rec_helper = LpvmProc::new(
            "sum_countdown_framed",
            vec![
                TypedReg::new("i_0", PlainType::int()),
                TypedReg::new("z_0", buf.clone()),
            ],
            vec![
                TypedReg::new("acc_0", PlainType::int()),
                TypedReg::new("z_out", buf.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("i_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("acc_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_buf".into(),
                        inputs: vec![LpvmVal::reg("z_0")],
                        outputs: vec![
                            TypedReg::new("unused_n", PlainType::int()),
                            TypedReg::new("z_out", buf.clone()),
                        ],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("i_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("i_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "sum_countdown_framed".into(),
                        inputs: vec![LpvmVal::reg("i_1"), LpvmVal::reg("z_0")],
                        outputs: vec![
                            TypedReg::new("sub_acc", PlainType::int()),
                            TypedReg::new("z_out", buf.clone()),
                        ],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("sub_acc"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("acc_0", PlainType::int())],
                    },
                ]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Ge, var("i_0"), cst(0))],
            ensures: vec![atom(CmpOp::Eq, var("acc_0"), var("i_0"))],
            decreases: Some(VarExpr::Term(var("i_0"))),
        });

        let root = LpvmProc::new(
            "entry_framed",
            vec![
                TypedReg::new("n_0", PlainType::int()),
                TypedReg::new("b_0", buf.clone()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "sum_countdown_framed".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("cnt_0", PlainType::int()),
                        TypedReg::new("b_1", buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("cnt_0")],
                    outputs: vec![TypedReg::new("b_out", buf)],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Ge, var("n_0"), cst(0))],
            ensures: vec![],
            decreases: None,
        });

        let opt = verify_and_optimize(
            &LpvmModule {
                procs: vec![rec_helper, root],
            },
            &["entry_framed"],
        )
        .expect("recursive framed helper must verify");
        assert_linear_single_use_invariants(&opt);

        let opt_rec = opt
            .procs
            .iter()
            .find(|p| p.name == "sum_countdown_framed")
            .expect("retained");
        assert_eq!(opt_rec.inputs, vec![TypedReg::new("i_0", PlainType::int())]);
        assert_eq!(
            opt_rec.outputs,
            vec![TypedReg::new("acc_0", PlainType::int())]
        );
    }

    #[test]
    fn effect_guard_retains_switch_controlling_effectful_subtree() {
        let mut registry = PrimRegistry::with_builtins();
        registry.register(PrimSpec {
            name: "abort_handle".into(),
            inputs: vec!["h_0".into()],
            outputs: vec![],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::EffectRoot,
        });

        let handle = PlainType::resource("Handle");
        let helper = LpvmProc::new(
            "finish_by_mode",
            vec![
                TypedReg::new("mode_0", PlainType::bool_ty()),
                TypedReg::new("dead_0", PlainType::int()),
                TypedReg::new("h_0", handle.clone()),
            ],
            vec![TypedReg::new("unused_code", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("mode_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "close_handle".into(),
                        inputs: vec![LpvmVal::reg("h_0")],
                        outputs: vec![],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("dead_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("unused_code", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "abort_handle".into(),
                        inputs: vec![LpvmVal::reg("h_0")],
                        outputs: vec![],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("dead_0"), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("unused_code", PlainType::int())],
                    },
                ]),
            ),
        );

        let entry = LpvmProc::new(
            "run_finish",
            vec![
                TypedReg::new("mode_0", PlainType::bool_ty()),
                TypedReg::new("dead_0", PlainType::int()),
                TypedReg::new("h_0", handle.clone()),
            ],
            vec![],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "finish_by_mode".into(),
                inputs: vec![
                    LpvmVal::reg("mode_0"),
                    LpvmVal::reg("dead_0"),
                    LpvmVal::reg("h_0"),
                ],
                outputs: vec![TypedReg::new("ignored_0", PlainType::int())],
            }]),
        );

        let opt = verify_and_optimize_with_registry(
            &LpvmModule {
                procs: vec![helper, entry],
            },
            &["run_finish"],
            &registry,
        )
        .expect("effectful switch must verify");
        assert_linear_single_use_invariants(&opt);

        let opt_helper = opt
            .procs
            .iter()
            .find(|p| p.name == "finish_by_mode")
            .expect("retained");
        assert_eq!(
            opt_helper.inputs,
            vec![
                TypedReg::new("mode_0", PlainType::bool_ty()),
                TypedReg::new("h_0", handle),
            ]
        );
        assert!(opt_helper.outputs.is_empty());
    }

    #[test]
    fn exported_pure_observer_coalesces_head_output_to_zero_goals() {
        let buf = PlainType::resource("Buf");
        let proc_ir = LpvmProc::new(
            "assert_non_empty",
            vec![TypedReg::new("b_0", buf.clone())],
            vec![TypedReg::new("b_1", buf.clone())],
            LpvmBody::done(vec![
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
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(1), meas("len", "b_0"))],
            ensures: vec![atom(CmpOp::Eq, meas("len", "b_1"), meas("len", "b_0"))],
            decreases: None,
        });

        let opt = verify_and_optimize(&LpvmModule { procs: vec![proc_ir] }, &["assert_non_empty"])
            .expect("must verify");
        assert_linear_single_use_invariants(&opt);
        assert!(opt.procs[0].body.goals.is_empty());
        assert_eq!(opt.procs[0].outputs, vec![TypedReg::new("b_0", buf)]);
    }

    #[test]
    fn three_variable_add_sub_projects_tight_sum_bounds() {
        let proc_ir = LpvmProc::new(
            "sum_two_bounded",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("y_0", PlainType::int()),
            ],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("y_0")],
                    outputs: vec![TypedReg::new("z_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Ge,
                    lhs: LpvmVal::reg("z_0"),
                    rhs: LpvmVal::IntLit(5),
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Ge, var("x_0"), cst(2)),
                atom(CmpOp::Ge, var("y_0"), cst(3)),
            ],
            ensures: vec![atom(CmpOp::Ge, var("z_0"), cst(5))],
            decreases: None,
        });

        let opt = verify_and_optimize(&LpvmModule { procs: vec![proc_ir] }, &["sum_two_bounded"])
            .expect("3-var tight sum bound must verify");
        assert_eq!(opt.procs[0].body.goals.len(), 1);
    }

    #[test]
    fn bug_001_pinned_head_output_across_stripped_carrier_id_call() {
        let buf = PlainType::resource("Buf");
        let id_helper = LpvmProc::new(
            "_id_Buf",
            vec![TypedReg::new("v_0", buf.clone())],
            vec![TypedReg::new("v_0", buf.clone())],
            LpvmBody::done(vec![]),
        );

        let entry = LpvmProc::new(
            "cond_append_via_id",
            vec![
                TypedReg::new("flag_0", PlainType::int()),
                TypedReg::new("b_0", buf.clone()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("flag_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "_id_Buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("b_out", buf.clone())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(7)],
                        outputs: vec![TypedReg::new("b_tmp", buf.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "_id_Buf".into(),
                        inputs: vec![LpvmVal::reg("b_tmp")],
                        outputs: vec![TypedReg::new("b_out", buf)],
                    },
                ]),
            ),
        );

        let module = LpvmModule {
            procs: vec![id_helper, entry],
        };
        let opt = verify_and_optimize(&module, &["cond_append_via_id"])
            .expect("BUG-001 pinned carrier-id branch join must verify and optimize cleanly");
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn spec006_pos_01_magic_header_parser_erases_assert_and_dead_len_bytes() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let lam_v1 = LpvmVal::bytes(b"LAM\x01".as_slice());

        let inner_match = LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("ver_0"),
            LpvmVal::reg("m3_0"),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );

        let outer_match = LpvmBody::switch_cmp(
            vec![
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("magic_0"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("m0_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("p0_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(3)],
                    outputs: vec![TypedReg::new("ver_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("magic_0"), LpvmVal::IntLit(3)],
                    outputs: vec![TypedReg::new("m3_0", PlainType::int())],
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("p0_0"),
            LpvmVal::reg("m0_0"),
            inner_match,
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );

        let parse_proc = LpvmProc::new(
            "parse_lam_v1_flags",
            vec![TypedReg::new("pkt_0", shared_bytes.clone())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "const_bytes".into(),
                        inputs: vec![lam_v1.clone()],
                        outputs: vec![TypedReg::new("magic_0", shared_bytes.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("magic_0")],
                        outputs: vec![TypedReg::new("n_0", PlainType::int())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::reg("n_0"),
                        rhs: LpvmVal::IntLit(4),
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("pkt_0")],
                        outputs: vec![TypedReg::new("plen_0", PlainType::int())],
                    },
                ],
                CmpOp::Lt,
                LpvmVal::reg("plen_0"),
                LpvmVal::IntLit(5),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                outer_match,
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("out_0")),
                atom(CmpOp::Le, var("out_0"), cst(255)),
            ],
            decreases: None,
        });

        let opt = verify_and_optimize(
            &LpvmModule {
                procs: vec![parse_proc],
            },
            &["parse_lam_v1_flags"],
        )
        .expect("POS-01 magic parser must verify and optimize");
        assert_linear_single_use_invariants(&opt);

        // `assert_cmp` and dead `len_bytes(magic_0 ; n_0)` are erased, while `const_bytes`
        // and `len_bytes(pkt_0 ; plen_0)` remain!
        assert_eq!(opt.procs[0].body.goals.len(), 2);
        assert!(matches!(
            &opt.procs[0].body.goals[0],
            LpvmGoal::PrimOp { op, .. } if op == "const_bytes"
        ));
        assert!(matches!(
            &opt.procs[0].body.goals[1],
            LpvmGoal::PrimOp { op, inputs, .. }
                if op == "len_bytes" && inputs == &[LpvmVal::reg("pkt_0")]
        ));

        // Full `DCE-PureGoal` collapse (`specs/006` §4.3.2): when `hdr_0` has no remaining
        // consumers after assertion erasure, both `len_bytes` and `const_bytes` disappear!
        let compile_time_only = LpvmProc::new(
            "check_hdr_only",
            vec![],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![lam_v1],
                    outputs: vec![TypedReg::new("hdr_0", shared_bytes)],
                },
                LpvmGoal::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("hdr_0")],
                    outputs: vec![TypedReg::new("n_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg("n_0"),
                    rhs: LpvmVal::IntLit(4),
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        );
        let opt_only = verify_and_optimize(
            &LpvmModule {
                procs: vec![compile_time_only],
            },
            &["check_hdr_only"],
        )
        .expect("compile-time byte length check must verify");
        assert_eq!(opt_only.procs[0].body.goals.len(), 1);
        assert!(matches!(
            &opt_only.procs[0].body.goals[0],
            LpvmGoal::PrimOp { op, .. } if op == "const_int"
        ));
    }

    #[test]
    fn spec006_pos_02_packet_framer_and_three_measure_append_bytes_projections() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        // 1. `POS-02`: 5-slot packet framer (`alloc_buf()` + `append_bytes` + `append_int` + `freeze_buf`)
        let frame_v1 = LpvmProc::new(
            "frame_v1_tag",
            vec![TypedReg::new("tag_0", PlainType::int())],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice())],
                    outputs: vec![TypedReg::new("bytes_0", shared_bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("bytes_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("tag_0")],
                    outputs: vec![TypedReg::new("b_2", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_2")],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("tag_0")),
                atom(CmpOp::Le, var("tag_0"), cst(255)),
            ],
            ensures: vec![atom(CmpOp::Eq, meas("len", "out_0"), cst(5))],
            decreases: None,
        });

        // 2. Arity-1 `alloc_buf(seed_0 ; b_0)` -> `len(b_0) == 1` + 4-byte literal -> `len == 5`
        let seeded_frame = LpvmProc::new(
            "seeded_frame",
            vec![TypedReg::new("seed_0", PlainType::int())],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "alloc_buf".into(),
                    inputs: vec![LpvmVal::reg("seed_0")],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice())],
                    outputs: vec![TypedReg::new("hdr_0", shared_bytes.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("hdr_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(CmpOp::Eq, meas("len", "out_0"), cst(5))],
            decreases: None,
        });

        // 3. Symbolic `b_0 : Buf` + static literal `len(hdr_0) == 4` (`specs/006` §4.2 Case A):
        //    proves `len(b_1) == len(b_0) + 4` even when `len(b_0)` is completely symbolic!
        let symbolic_buf_plus_lit = LpvmProc::new(
            "append_magic_suffix",
            vec![TypedReg::new("b_0", buf.clone())],
            vec![TypedReg::new("b_1", buf.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice())],
                    outputs: vec![TypedReg::new("hdr_0", shared_bytes.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("hdr_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(
                CmpOp::Eq,
                meas("len", "b_1"),
                LinTerm::MeasureOffset {
                    measure: "len".into(),
                    reg: "b_0".into(),
                    offset: 4,
                },
            )],
            decreases: None,
        });

        // 4. Empty `alloc_buf( ; b_0)` + symbolic `s_0 : !Bytes` (`specs/006` §4.2 Case B) + `eq_bytes`:
        //    proves `len(out_0) == len(s_0)` and `0 <= eq_0 <= 1` + retains dead-output `freeze_buf` (`EffectRoot`)!
        let clone_and_compare = LpvmProc::new(
            "clone_and_compare",
            vec![
                TypedReg::new("s_0", shared_bytes.clone()),
                TypedReg::new("extra_0", buf.clone()),
            ],
            vec![
                TypedReg::new("out_0", shared_bytes.clone()),
                TypedReg::new("eq_0", PlainType::bool_ty()),
            ],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("extra_0")],
                    outputs: vec![TypedReg::new("unused_frozen_0", shared_bytes.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "alloc_buf".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("s_0")],
                    outputs: vec![TypedReg::new("b_1", buf)],
                },
                LpvmGoal::PrimOp {
                    op: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("out_0", shared_bytes)],
                },
                LpvmGoal::PrimOp {
                    op: "eq_bytes".into(),
                    inputs: vec![LpvmVal::reg("out_0"), LpvmVal::reg("s_0")],
                    outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "out_0"), meas("len", "s_0")),
                atom(CmpOp::Le, cst(0), var("eq_0")),
                atom(CmpOp::Le, var("eq_0"), cst(1)),
            ],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![
                frame_v1,
                seeded_frame,
                symbolic_buf_plus_lit,
                clone_and_compare,
            ],
        };
        let opt = verify_and_optimize(
            &module,
            &[
                "frame_v1_tag",
                "seeded_frame",
                "append_magic_suffix",
                "clone_and_compare",
            ],
        )
        .expect("POS-02 and 3-measure append_bytes cases must verify and optimize");
        assert_linear_single_use_invariants(&opt);

        // Confirm `freeze_buf(extra_0 ; unused_frozen_0)` was retained by `DCE-EffectRoot`!
        let opt_clone = opt
            .procs
            .iter()
            .find(|p| p.name == "clone_and_compare")
            .expect("clone_and_compare present");
        assert!(opt_clone.body.goals.iter().any(|g| matches!(
            g,
            LpvmGoal::PrimOp { op, inputs, .. }
                if op == "freeze_buf" && inputs == &[LpvmVal::reg("extra_0")]
        )));
    }

    #[test]
    fn spec006_pos_03_png_signature_escape_length_and_dead_get_byte_erasure() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let png_bytes = LpvmVal::bytes(b"\x89PNG\r\n\x1a\n".as_slice());
        assert_eq!(png_bytes.as_bytes().expect("bytes").len(), 8);

        let verify_png = LpvmProc::new(
            "verify_png_signature",
            vec![],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![png_bytes],
                    outputs: vec![TypedReg::new("sig_0", shared_bytes)],
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("sig_0"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("first_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("sig_0"), LpvmVal::IntLit(6)],
                    outputs: vec![TypedReg::new("dos_eof_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Ge,
                    lhs: LpvmVal::reg("first_0"),
                    rhs: LpvmVal::IntLit(0),
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Le,
                    lhs: LpvmVal::reg("dos_eof_0"),
                    rhs: LpvmVal::IntLit(255),
                },
                LpvmGoal::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("sig_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(CmpOp::Eq, var("out_0"), cst(8))],
            decreases: None,
        });

        let opt = verify_and_optimize(
            &LpvmModule {
                procs: vec![verify_png],
            },
            &["verify_png_signature"],
        )
        .expect("POS-03 PNG signature check must verify");
        assert_linear_single_use_invariants(&opt);

        // Both assertions and both now-dead `get_byte` calls must be erased!
        assert_eq!(opt.procs[0].body.goals.len(), 2);
        assert!(matches!(
            &opt.procs[0].body.goals[0],
            LpvmGoal::PrimOp { op, .. } if op == "const_bytes"
        ));
        assert!(matches!(
            &opt.procs[0].body.goals[1],
            LpvmGoal::PrimOp { op, .. } if op == "len_bytes"
        ));
    }

    #[test]
    fn spec006_neg_02_and_neg_04_get_byte_bounds_and_entry_witnesses() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        // 1. `NEG-02`: Off-by-one constant index `4` on `b"LAM\x01"` (`len == 4`)
        let neg_02 = LpvmProc::new(
            "read_past_magic",
            vec![],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice())],
                    outputs: vec![TypedReg::new("hdr_0", shared_bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("hdr_0"), LpvmVal::IntLit(4)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        )
        .with_span(Span::point("hdr_off_by_one.lam", 3, 1));

        let errs_02 = verify_module(&LpvmModule {
            procs: vec![neg_02],
        })
        .expect_err("NEG-02 off-by-one get_byte must fail");
        assert_eq!(errs_02.len(), 1);
        assert_eq!(errs_02[0].code, ERR_PRECOND_UNMET);
        assert_eq!(errs_02[0].location, Span::point("hdr_off_by_one.lam", 3, 1));
        assert!(
            errs_02[0].violation.contains("4 < len(hdr_0)")
                && errs_02[0].violation.contains("entry witness `()`"),
            "unexpected NEG-02 violation: {}",
            errs_02[0].violation
        );

        // Direct immediate `LpvmVal::Bytes` operand substitution also catches out-of-bounds:
        let direct_imm_bad = LpvmProc::new(
            "read_direct_imm_past",
            vec![],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice()), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );
        let errs_imm = verify_module(&LpvmModule {
            procs: vec![direct_imm_bad],
        })
        .expect_err("direct immediate Bytes out-of-bounds must fail");
        assert_eq!(errs_imm[0].code, ERR_PRECOND_UNMET);

        // 2. `NEG-04`: Unchecked dynamic slice index (`requires 0 <= idx_0`, missing `idx_0 < len(pkt_0)`)
        let neg_04 = LpvmProc::new(
            "read_dynamic_octet",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("idx_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "get_byte".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("idx_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )
        .with_span(Span::new("unchecked_pkt_idx.lam", 4, 1, 6, 2))
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(0), var("idx_0"))],
            ensures: vec![],
            decreases: None,
        });

        let errs_04 = verify_module(&LpvmModule {
            procs: vec![neg_04],
        })
        .expect_err("NEG-04 unchecked dynamic get_byte must fail");
        assert_eq!(errs_04.len(), 1);
        assert_eq!(errs_04[0].code, ERR_PRECOND_UNMET);
        assert!(
            errs_04[0].violation.contains("idx_0 < len(pkt_0)")
                && errs_04[0]
                    .violation
                    .contains("entry witness `idx_0 = 0, len(pkt_0) = 0`"),
            "unexpected NEG-04 violation: {}",
            errs_04[0].violation
        );

        // 3. Backward `append_bytes` singleton sum refinement (`len(b_1) == 3` => `len(b_0) + len(s_0) == 3`)
        let buf = PlainType::resource("Buf");
        let bad_append_post = LpvmProc::new(
            "forbid_len_three",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("s_0", shared_bytes),
            ],
            vec![TypedReg::new("b_1", buf)],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("s_0")],
                outputs: vec![TypedReg::new("b_1", PlainType::resource("Buf"))],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(CmpOp::Ne, meas("len", "b_1"), cst(3))],
            decreases: None,
        });

        let errs_append = verify_module(&LpvmModule {
            procs: vec![bad_append_post],
        })
        .expect_err("append_bytes can produce len == 3");
        assert_eq!(errs_append[0].code, ERR_POSTCOND_UNMET);
        assert!(
            errs_append[0]
                .violation
                .contains("len(b_0) = 0, len(s_0) = 3"),
            "unexpected backward append_bytes witness: {}",
            errs_append[0].violation
        );
    }
}
