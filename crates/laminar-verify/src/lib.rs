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
    compute_call_sccs, erase_assertions, verify_module, verify_module_with_config,
    verify_module_with_registry, verify_zeno_specs, CallScc, GoalCoord, OverflowPolicy,
    OverflowSafeSet, PrimEffectClass, PrimRegistry, PrimSpec, VerifyConfig, VerifyReport,
    ZenoSpec, ERR_DIV_BY_ZERO, ERR_INT_OVERFLOW, ERR_NONTERMINATING_RECURSION,
    ERR_POSTCOND_UNMET, ERR_PRECOND_UNMET, ERR_UNPROVEN_ASSERT, ERR_ZENO_MICROSTEP,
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

/// Runs the 3-stage verification and optimization pipeline with a custom [`PrimRegistry`]
/// under default [`OverflowPolicy::AllowMathematical`].
pub fn verify_and_optimize_with_registry(
    module: &LpvmModule,
    public_roots: &[&str],
    registry: &PrimRegistry,
) -> Result<LpvmModule, Vec<Diagnostic>> {
    verify_and_optimize_with_config(module, public_roots, registry, &VerifyConfig::new())
        .map(|(optimized, _)| optimized)
}

/// Runs the 3-stage verification and optimization pipeline with built-in primitives
/// and explicit [`VerifyConfig`], returning both the post-DCE [`LpvmModule`] and the
/// projected post-DCE [`VerifyReport`] (`specs/011-fixed-width-overflow.md` §1.2 & §3).
pub fn verify_and_optimize_report(
    module: &LpvmModule,
    public_roots: &[&str],
    config: &VerifyConfig,
) -> Result<(LpvmModule, VerifyReport), Vec<Diagnostic>> {
    verify_and_optimize_with_config(module, public_roots, &PrimRegistry::with_builtins(), config)
}

/// Runs the 3-stage verification and optimization pipeline with a custom [`PrimRegistry`]
/// and explicit [`VerifyConfig`], projecting [`VerifyReport::overflow_safe`] onto exact
/// post-DCE `(proc_name, switch_branch_path, goal_index)` coordinates
/// (`specs/011-fixed-width-overflow.md` §3.2).
pub fn verify_and_optimize_with_config(
    module: &LpvmModule,
    public_roots: &[&str],
    registry: &PrimRegistry,
    config: &VerifyConfig,
) -> Result<(LpvmModule, VerifyReport), Vec<Diagnostic>> {
    let pre_dce_safe = verifier::verify_module_collect_pre_dce(module, registry, config)?;
    let mut erased = module.clone();
    erase_assertions(&mut erased);
    let optimized = optimize_neededness_with_registry(&erased, public_roots, registry);
    let overflow_safe = verifier::project_overflow_safe_set(&optimized, &pre_dce_safe);
    Ok((
        optimized,
        VerifyReport {
            overflow_policy: config.overflow_policy,
            overflow_safe,
        },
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
        optimize_neededness, verify_and_optimize, verify_and_optimize_report,
        verify_and_optimize_with_config, verify_and_optimize_with_registry, verify_module,
        verify_module_with_config, verify_zeno_specs, GoalCoord, OverflowPolicy, OverflowSafeSet,
        PrimEffectClass, PrimRegistry, PrimSpec, VerifyConfig, ZenoSpec, ERR_DIV_BY_ZERO,
        ERR_INT_OVERFLOW, ERR_NONTERMINATING_RECURSION, ERR_POSTCOND_UNMET, ERR_PRECOND_UNMET,
        ERR_UNPROVEN_ASSERT, ERR_ZENO_MICROSTEP,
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

    #[test]
    fn spec009_pos_01_strip_lam_header_case1_and_dce_pure_goal() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let lam_v1 = LpvmVal::bytes(b"LAM\x01".as_slice());

        let eq_true_branch = LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0")],
                outputs: vec![TypedReg::new("plen_1", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "sub_int".into(),
                inputs: vec![LpvmVal::reg("plen_1"), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("rem_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::IntLit(4),
                    LpvmVal::reg("rem_0"),
                ],
                outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("out_0")],
                outputs: vec![TypedReg::new("body_len_0", PlainType::int())],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Eq,
                lhs: LpvmVal::reg("body_len_0"),
                rhs: LpvmVal::reg("rem_0"),
            },
        ]);

        let strip_proc = LpvmProc::new(
            "strip_lam_header",
            vec![TypedReg::new("pkt_0", shared_bytes.clone())],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("pkt_0")],
                    outputs: vec![TypedReg::new("plen_0", PlainType::int())],
                }],
                CmpOp::Lt,
                LpvmVal::reg("plen_0"),
                LpvmVal::IntLit(4),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"".as_slice())],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                }]),
                LpvmBody::switch_cmp(
                    vec![
                        LpvmGoal::PrimOp {
                            op: "slice_bytes".into(),
                            inputs: vec![
                                LpvmVal::reg("pkt_0"),
                                LpvmVal::IntLit(0),
                                LpvmVal::IntLit(4),
                            ],
                            outputs: vec![TypedReg::new("hdr_0", shared_bytes.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "len_bytes".into(),
                            inputs: vec![LpvmVal::reg("hdr_0")],
                            outputs: vec![TypedReg::new("hdr_len_0", PlainType::int())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("hdr_len_0"),
                            rhs: LpvmVal::IntLit(4),
                        },
                        LpvmGoal::PrimOp {
                            op: "const_bytes".into(),
                            inputs: vec![lam_v1],
                            outputs: vec![TypedReg::new("magic_0", shared_bytes.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "eq_bytes".into(),
                            inputs: vec![LpvmVal::reg("hdr_0"), LpvmVal::reg("magic_0")],
                            outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                        },
                    ],
                    CmpOp::Eq,
                    LpvmVal::reg("eq_0"),
                    LpvmVal::BoolLit(true),
                    eq_true_branch,
                    LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_bytes".into(),
                        inputs: vec![LpvmVal::bytes(b"".as_slice())],
                        outputs: vec![TypedReg::new("out_0", shared_bytes)],
                    }]),
                ),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Le, cst(0), meas("len", "out_0")),
                atom(CmpOp::Le, meas("len", "out_0"), meas("len", "pkt_0")),
            ],
            decreases: None,
        });

        let opt = verify_and_optimize(
            &LpvmModule {
                procs: vec![strip_proc],
            },
            &["strip_lam_header"],
        )
        .expect("POS-01 strip_lam_header must verify and optimize");
        assert_linear_single_use_invariants(&opt);

        // Both assertions and both dead `len_bytes(hdr_0)` / `len_bytes(out_0)` observer goals are stripped!
        let LpvmEnd::SwitchCmp { on_false, .. } = &opt.procs[0].body.end else {
            panic!("expected outer switch_cmp");
        };
        assert!(!on_false.goals.iter().any(|g| {
            matches!(g, LpvmGoal::AssertCmp { .. })
                || matches!(g, LpvmGoal::PrimOp { op, outputs, .. } if op == "len_bytes" && outputs[0].name == "hdr_len_0")
        }));
        let LpvmEnd::SwitchCmp { on_true, .. } = &on_false.end else {
            panic!("expected inner switch_cmp");
        };
        assert!(!on_true.goals.iter().any(|g| {
            matches!(g, LpvmGoal::AssertCmp { .. })
                || matches!(g, LpvmGoal::PrimOp { op, outputs, .. } if op == "len_bytes" && outputs[0].name == "body_len_0")
        }));
    }

    #[test]
    fn spec009_slice_bytes_cases_2_3a_3b_and_4() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        // Case 2: Fixed-length slice `slice_bytes(pkt_0, off_0, 8)` at variable offset `off_0`.
        let case2 = LpvmProc::new(
            "slice_fixed_8",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::reg("off_0"),
                    LpvmVal::IntLit(8),
                ],
                outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(
                    CmpOp::Le,
                    LinTerm::VarOffset {
                        reg: "off_0".into(),
                        offset: 8,
                    },
                    meas("len", "pkt_0"),
                ),
            ],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "out_0"), cst(8)),
                atom(CmpOp::Le, meas("len", "out_0"), meas("len", "pkt_0")),
            ],
            decreases: None,
        });

        // Case 3a (`POS-02` TLV slicer): `let end = off + pay_len; if end <= len_bytes(frame)`.
        let case3a = LpvmProc::new(
            "tlv_first_payload_byte",
            vec![
                TypedReg::new("frame_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
                TypedReg::new("pay_len_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("off_0"), LpvmVal::reg("pay_len_0")],
                        outputs: vec![TypedReg::new("end_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("off_0")],
                        outputs: vec![TypedReg::new("off_1", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("frame_0")],
                        outputs: vec![TypedReg::new("flen_0", PlainType::int())],
                    },
                ],
                CmpOp::Le,
                LpvmVal::reg("end_0"),
                LpvmVal::reg("flen_0"),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "slice_bytes".into(),
                        inputs: vec![
                            LpvmVal::reg("frame_0"),
                            LpvmVal::reg("off_1"),
                            LpvmVal::reg("pay_len_0"),
                        ],
                        outputs: vec![TypedReg::new("body_0", shared_bytes.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("body_0")],
                        outputs: vec![TypedReg::new("blen_0", PlainType::int())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::reg("blen_0"),
                        rhs: LpvmVal::reg("pay_len_0"),
                    },
                    LpvmGoal::PrimOp {
                        op: "get_byte".into(),
                        inputs: vec![LpvmVal::reg("body_0"), LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, cst(1), var("pay_len_0")),
            ],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("out_0")),
                atom(CmpOp::Le, var("out_0"), cst(255)),
            ],
            decreases: None,
        });

        // Case 3b: Complementary subtraction cancellation `let rem = len_bytes(frame) - off`.
        let case3b = LpvmProc::new(
            "slice_tail_sub_cancel",
            vec![
                TypedReg::new("frame_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "len_bytes".into(),
                    inputs: vec![LpvmVal::reg("frame_0")],
                    outputs: vec![TypedReg::new("flen_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("flen_0"), LpvmVal::reg("off_0")],
                    outputs: vec![TypedReg::new("rem_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![
                        LpvmVal::reg("frame_0"),
                        LpvmVal::reg("off_0"),
                        LpvmVal::reg("rem_0"),
                    ],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, var("off_0"), meas("len", "frame_0")),
            ],
            ensures: vec![atom(CmpOp::Le, meas("len", "out_0"), meas("len", "frame_0"))],
            decreases: None,
        });

        // Case 4: General octagonal sum fallback `off <= 4 && n <= 8 && 12 <= len(s)`.
        let case4 = LpvmProc::new(
            "slice_independent_unary",
            vec![
                TypedReg::new("s_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes)],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("s_0"),
                    LpvmVal::reg("off_0"),
                    LpvmVal::reg("n_0"),
                ],
                outputs: vec![TypedReg::new("out_0", PlainType::shared(PlainType::resource("Bytes")))],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, var("off_0"), cst(4)),
                atom(CmpOp::Le, cst(0), var("n_0")),
                atom(CmpOp::Le, var("n_0"), cst(8)),
                atom(CmpOp::Le, cst(12), meas("len", "s_0")),
            ],
            ensures: vec![atom(CmpOp::Le, meas("len", "out_0"), cst(8))],
            decreases: None,
        });

        let module = LpvmModule {
            procs: vec![case2, case3a, case3b, case4],
        };
        let opt = verify_and_optimize(
            &module,
            &[
                "slice_fixed_8",
                "tlv_first_payload_byte",
                "slice_tail_sub_cancel",
                "slice_independent_unary",
            ],
        )
        .expect("all 4 Slice-Bound-Check positive cases must verify");
        assert_linear_single_use_invariants(&opt);
    }

    #[test]
    fn spec009_neg_01_and_neg_02_and_case4_slice_bytes_failures() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        // `NEG-01`: `requires 0 <= n && 4 <= len(pkt) && n + 4 <= len(pkt) + 1`, `slice_bytes(pkt, 4, n)`
        let neg_01 = LpvmProc::new(
            "slice_off_by_one",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::IntLit(4),
                    LpvmVal::reg("n_0"),
                ],
                outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
            }]),
        )
        .with_span(Span::point("bad_slice_len.lam", 4, 1))
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("n_0")),
                atom(CmpOp::Le, cst(4), meas("len", "pkt_0")),
                atom(
                    CmpOp::Le,
                    LinTerm::VarOffset {
                        reg: "n_0".into(),
                        offset: 4,
                    },
                    LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "pkt_0".into(),
                        offset: 1,
                    },
                ),
            ],
            ensures: vec![],
            decreases: None,
        });

        let errs_01 = verify_module(&LpvmModule {
            procs: vec![neg_01],
        })
        .expect_err("NEG-01 must fail");
        assert_eq!(errs_01.len(), 1);
        assert_eq!(errs_01[0].code, ERR_PRECOND_UNMET);
        assert!(
            errs_01[0].violation.contains("n_0 + 4 <= len(pkt_0)")
                && errs_01[0].violation.contains("n_0 = 1, len(pkt_0) = 4"),
            "unexpected NEG-01 violation: {}",
            errs_01[0].violation
        );

        // `NEG-02 A`: Unguarded negative offset `off_0 = -1, len(pkt_0) = 4`.
        let neg_02_a = LpvmProc::new(
            "slice_unguarded_offset",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("off_0"), LpvmVal::IntLit(4)],
                        outputs: vec![TypedReg::new("end_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("pkt_0")],
                        outputs: vec![TypedReg::new("plen_0", PlainType::int())],
                    },
                ],
                CmpOp::Le,
                LpvmVal::reg("end_0"),
                LpvmVal::reg("plen_0"),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "slice_bytes".into(),
                    inputs: vec![
                        LpvmVal::reg("pkt_0"),
                        LpvmVal::reg("off_0"),
                        LpvmVal::IntLit(4),
                    ],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"".as_slice())],
                    outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
                }]),
            ),
        )
        .with_span(Span::point("unguarded_offset.lam", 5, 1))
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(4), meas("len", "pkt_0"))],
            ensures: vec![],
            decreases: None,
        });

        let errs_02a = verify_module(&LpvmModule {
            procs: vec![neg_02_a],
        })
        .expect_err("NEG-02A must fail");
        assert_eq!(errs_02a[0].code, ERR_PRECOND_UNMET);
        assert!(
            errs_02a[0].violation.contains("0 <= off_0")
                && errs_02a[0]
                    .violation
                    .contains("off_0 = -1, len(pkt_0) = 4"),
            "unexpected NEG-02A violation: {}",
            errs_02a[0].violation
        );

        // `NEG-02 B`: Negative length `-1`.
        let neg_02_b = LpvmProc::new(
            "slice_negative_len",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::reg("off_0"),
                    LpvmVal::IntLit(-1),
                ],
                outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, var("off_0"), meas("len", "pkt_0")),
            ],
            ensures: vec![],
            decreases: None,
        });

        let errs_02b = verify_module(&LpvmModule {
            procs: vec![neg_02_b],
        })
        .expect_err("NEG-02B must fail");
        assert_eq!(errs_02b[0].code, ERR_PRECOND_UNMET);
        assert!(
            errs_02b[0].violation.contains("0 <= -1")
                && errs_02b[0].violation.contains("off_0 = 0, len(pkt_0) = 0"),
            "unexpected NEG-02B violation: {}",
            errs_02b[0].violation
        );

        // Case 4 failure: `off <= 4 && n <= 8 && 10 <= len(pkt)` (max 12 > 10) proposes `let end = off + n`.
        let neg_case4 = LpvmProc::new(
            "slice_case4_bad",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("off_0", PlainType::int()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes)],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::reg("off_0"),
                    LpvmVal::reg("n_0"),
                ],
                outputs: vec![TypedReg::new(
                    "out_0",
                    PlainType::shared(PlainType::resource("Bytes")),
                )],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, var("off_0"), cst(4)),
                atom(CmpOp::Le, cst(0), var("n_0")),
                atom(CmpOp::Le, var("n_0"), cst(8)),
                atom(CmpOp::Le, cst(10), meas("len", "pkt_0")),
            ],
            ensures: vec![],
            decreases: None,
        });

        let errs_c4 = verify_module(&LpvmModule {
            procs: vec![neg_case4],
        })
        .expect_err("Case 4 insufficient len must fail");
        assert_eq!(errs_c4[0].code, ERR_PRECOND_UNMET);
        assert!(
            errs_c4[0].repair[0].contains("let end = off_0 + n_0; if end <= len_bytes(pkt_0)"),
            "expected Case 4 sum-binding repair hint: {:?}",
            errs_c4[0].repair
        );
    }

    #[test]
    fn spec009_generalized_add_sub_and_slice_bytes_backward_refinement() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        // Generalized one-sided `add_int` backward witness: `assert x_0 + y_0 <= 10` fails with `x_0 + y_0 >= 11`.
        let bad_add_upper = LpvmProc::new(
            "bad_add_upper",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("y_0", PlainType::int()),
            ],
            vec![TypedReg::new("end_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("y_0")],
                    outputs: vec![TypedReg::new("end_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Le,
                    lhs: LpvmVal::reg("end_0"),
                    rhs: LpvmVal::IntLit(10),
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Ge, var("x_0"), cst(0)),
                atom(CmpOp::Ge, var("y_0"), cst(0)),
            ],
            ensures: vec![],
            decreases: None,
        });
        let errs_add = verify_module(&LpvmModule {
            procs: vec![bad_add_upper],
        })
        .expect_err("unbounded sum <= 10 must fail");
        assert_eq!(errs_add[0].code, ERR_UNPROVEN_ASSERT);
        assert!(
            errs_add[0].violation.contains("x_0 = 0, y_0 = 11")
                || errs_add[0].violation.contains("x_0 = 11, y_0 = 0"),
            "unexpected one-sided add_int witness: {}",
            errs_add[0].violation
        );

        // `slice_bytes` backward refinement: `ensures len(out_0) <= 3` propagates `n_0 >= 4, len(pkt_0) >= 4`.
        let bad_slice_post = LpvmProc::new(
            "bad_slice_post",
            vec![
                TypedReg::new("pkt_0", shared_bytes.clone()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("pkt_0"),
                    LpvmVal::IntLit(0),
                    LpvmVal::reg("n_0"),
                ],
                outputs: vec![TypedReg::new("out_0", shared_bytes)],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("n_0")),
                atom(CmpOp::Le, var("n_0"), meas("len", "pkt_0")),
            ],
            ensures: vec![atom(CmpOp::Le, meas("len", "out_0"), cst(3))],
            decreases: None,
        });
        let errs_slice_post = verify_module(&LpvmModule {
            procs: vec![bad_slice_post],
        })
        .expect_err("slice_bytes postcondition can exceed 3");
        assert_eq!(errs_slice_post[0].code, ERR_POSTCOND_UNMET);
        assert!(
            errs_slice_post[0]
                .violation
                .contains("n_0 = 4, len(pkt_0) = 4"),
            "unexpected slice_bytes backward witness: {}",
            errs_slice_post[0].violation
        );
    }

    #[test]
    fn spec009_pos_03_and_neg_03_eq_bytes_branch_length_refinement() {
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let auth_lit = LpvmVal::bytes(b"AUTH_OK!".as_slice());

        // `POS-03`: `get_byte(tok, 7)` inside `if eq_bytes(tok, b"AUTH_OK!")` with zero `len_bytes` calls.
        let pos_03 = LpvmProc::new(
            "read_auth_suffix",
            vec![TypedReg::new("tok_0", shared_bytes.clone())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "const_bytes".into(),
                        inputs: vec![auth_lit.clone()],
                        outputs: vec![TypedReg::new("lit_0", shared_bytes.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "eq_bytes".into(),
                        inputs: vec![LpvmVal::reg("tok_0"), LpvmVal::reg("lit_0")],
                        outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("eq_0"),
                LpvmVal::BoolLit(true),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("tok_0"), LpvmVal::IntLit(7)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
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

        // Inverted `== false` else-branch refinement via `copy_bool`.
        let inverted_eq = LpvmProc::new(
            "read_auth_suffix_inverted",
            vec![TypedReg::new("tok_0", shared_bytes.clone())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "const_bytes".into(),
                        inputs: vec![auth_lit],
                        outputs: vec![TypedReg::new("lit_0", shared_bytes.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "eq_bytes".into(),
                        inputs: vec![LpvmVal::reg("tok_0"), LpvmVal::reg("lit_0")],
                        outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_bool".into(),
                        inputs: vec![LpvmVal::reg("eq_0")],
                        outputs: vec![TypedReg::new("eq_1", PlainType::bool_ty())],
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("eq_1"),
                LpvmVal::BoolLit(false),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("tok_0"), LpvmVal::IntLit(7)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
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

        let opt_pos = verify_and_optimize(
            &LpvmModule {
                procs: vec![pos_03, inverted_eq],
            },
            &["read_auth_suffix", "read_auth_suffix_inverted"],
        )
        .expect("POS-03 and inverted eq_bytes refinement must verify");
        assert_linear_single_use_invariants(&opt_pos);

        // `NEG-03`: Unsound converse `assert len_bytes(pkt) != 4` in `else` branch rejected!
        let neg_03 = LpvmProc::new(
            "reject_eq_converse",
            vec![TypedReg::new("pkt_0", shared_bytes.clone())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "const_bytes".into(),
                        inputs: vec![LpvmVal::bytes(b"LAM\x01".as_slice())],
                        outputs: vec![TypedReg::new("lit_0", shared_bytes)],
                    },
                    LpvmGoal::PrimOp {
                        op: "eq_bytes".into(),
                        inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("lit_0")],
                        outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("eq_0"),
                LpvmVal::BoolLit(true),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::reg("pkt_0")],
                        outputs: vec![TypedReg::new("plen_0", PlainType::int())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Ne,
                        lhs: LpvmVal::reg("plen_0"),
                        rhs: LpvmVal::IntLit(4),
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
            ),
        )
        .with_span(Span::point("bad_eq_converse.lam", 4, 1));

        let errs_03 = verify_module(&LpvmModule {
            procs: vec![neg_03],
        })
        .expect_err("NEG-03 unsound eq_bytes converse must be rejected");
        assert_eq!(errs_03.len(), 1);
        assert_eq!(errs_03[0].code, ERR_UNPROVEN_ASSERT);
        assert!(
            errs_03[0].violation.contains("len(pkt_0) = 4")
                && errs_03[0].violation.contains("plen_0 = 4"),
            "unexpected NEG-03 violation: {}",
            errs_03[0].violation
        );
    }

    #[test]
    fn spec010_pos_01_retry_worker_and_pos_03_adaptive_backoff_zeno_verify() {
        // `POS-01`: `RetryWorker` with `decreases 3 - attempts` and ZERO `invariant`.
        let retry_step = LpvmProc::new(
            "_zeno_step_RetryWorker",
            vec![
                TypedReg::new("attempts_0", PlainType::int()),
                TypedReg::new("tag_retry_0", PlainType::bool_ty()),
            ],
            vec![
                TypedReg::new("attempts_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("tag_retry_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("attempts_0")],
                        outputs: vec![TypedReg::new("attempts_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Ge,
                    LpvmVal::reg("attempts_0"),
                    LpvmVal::IntLit(3),
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "copy_int".into(),
                            inputs: vec![LpvmVal::reg("attempts_0")],
                            outputs: vec![TypedReg::new("attempts_out", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(0)],
                            outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                        },
                    ]),
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("attempts_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("attempts_out", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                        },
                    ]),
                ),
            ),
        );

        let retry_spec = ZenoSpec {
            proc_name: "_zeno_step_RetryWorker".into(),
            reactor_name: "RetryWorker".into(),
            span: Span::point("retry_worker.lam", 8, 3),
            variant_in: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts_0".into())),
            variant_out: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts_out".into())),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`RetryWorker.step` -> `retry` -> `RetryWorker.step`".into(),
        };

        // `POS-03`: `AdaptiveBackoff` with dynamic delay `let d = if retries < 3 { 0 } else { 50 }; switch_cmp <=(d, 0)`.
        let schedule_branch = |d_val: i64, out_reg: &str| {
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(d_val)],
                    outputs: vec![TypedReg::new("d_0", PlainType::int())],
                }],
                CmpOp::Le,
                LpvmVal::reg("d_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg(out_reg)],
                        outputs: vec![TypedReg::new("retries_out", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg(out_reg)],
                        outputs: vec![TypedReg::new("retries_out", PlainType::int())],
                    },
                ]),
            )
        };

        let adaptive_step = LpvmProc::new(
            "_zeno_step_AdaptiveBackoff",
            vec![TypedReg::new("retries_0", PlainType::int())],
            vec![
                TypedReg::new("retries_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Lt,
                LpvmVal::reg("retries_0"),
                LpvmVal::IntLit(3),
                LpvmBody::switch_cmp(
                    vec![LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("retries_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("retries_1", PlainType::int())],
                    }],
                    CmpOp::Eq,
                    LpvmVal::IntLit(0),
                    LpvmVal::IntLit(0),
                    schedule_branch(0, "retries_1"),
                    schedule_branch(0, "retries_1"),
                ),
                schedule_branch(50, "retries_0"),
            ),
        );

        let adaptive_spec = ZenoSpec {
            proc_name: "_zeno_step_AdaptiveBackoff".into(),
            reactor_name: "AdaptiveBackoff".into(),
            span: Span::point("adaptive_backoff.lam", 5, 3),
            variant_in: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("retries_0".into())),
            variant_out: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("retries_out".into())),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`AdaptiveBackoff.attempt` -> `retry` -> `AdaptiveBackoff.attempt`".into(),
        };

        verify_zeno_specs(
            &LpvmModule {
                procs: vec![retry_step, adaptive_step],
            },
            &[retry_spec, adaptive_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect("POS-01 and POS-03 Zeno specs must verify");
    }

    #[test]
    fn spec010_pos_04_batch_drainer_contracted_pop_head_and_diff_cross_state() {
        let buf = PlainType::resource("Buf");
        let list_buf = PlainType::resource("List(Buf)");

        // Contracted `pop_head` helper (`requires 1 <= len(xs_0)`, `ensures len(xs_0) == len(xs_out) + 1`).
        let pop_head = LpvmProc::new(
            "pop_head",
            vec![TypedReg::new("xs_0", list_buf.clone())],
            vec![
                TypedReg::new("h_out", buf),
                TypedReg::new("xs_out", list_buf.clone()),
            ],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "unpack_cons".into(),
                inputs: vec![LpvmVal::reg("xs_0")],
                outputs: vec![
                    TypedReg::new("h_out", PlainType::resource("Buf")),
                    TypedReg::new("xs_out", list_buf.clone()),
                ],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(1), meas("len", "xs_0"))],
            ensures: vec![atom(
                CmpOp::Eq,
                meas("len", "xs_0"),
                LinTerm::MeasureOffset {
                    measure: "len".into(),
                    reg: "xs_out".into(),
                    offset: 1,
                },
            )],
            decreases: None,
        });

        let drainer_step = LpvmProc::new(
            "_zeno_step_BatchDrainer",
            vec![TypedReg::new("queue_buf_0", list_buf.clone())],
            vec![
                TypedReg::new("queue_buf_out", list_buf.clone()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "len_list".into(),
                    inputs: vec![LpvmVal::reg("queue_buf_0")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("queue_buf_1", list_buf.clone()),
                    ],
                }],
                CmpOp::Gt,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "pop_head".into(),
                        inputs: vec![LpvmVal::reg("queue_buf_1")],
                        outputs: vec![
                            TypedReg::new("pkt_0", PlainType::resource("Buf")),
                            TypedReg::new("queue_buf_out", list_buf.clone()),
                        ],
                    },
                    LpvmGoal::PrimOp {
                        op: "close_handle".into(),
                        inputs: vec![LpvmVal::reg("pkt_0")],
                        outputs: vec![],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "len_list".into(),
                        inputs: vec![LpvmVal::reg("queue_buf_1")],
                        outputs: vec![
                            TypedReg::new("unused_n", PlainType::int()),
                            TypedReg::new("queue_buf_out", list_buf),
                        ],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
            ),
        );

        let drainer_spec = ZenoSpec {
            proc_name: "_zeno_step_BatchDrainer".into(),
            reactor_name: "BatchDrainer".into(),
            span: Span::point("batch_drainer.lam", 42, 3),
            variant_in: VarExpr::Term(meas("len", "queue_buf_0")),
            variant_out: VarExpr::Term(meas("len", "queue_buf_out")),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`BatchDrainer.drain_step` -> `drain` -> `BatchDrainer.drain_step`".into(),
        };

        // 2-variable `Diff` cross-state variant `decreases limit - count`.
        let diff_step = LpvmProc::new(
            "_zeno_step_CrossDiff",
            vec![
                TypedReg::new("limit_0", PlainType::int()),
                TypedReg::new("count_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("limit_out", PlainType::int()),
                TypedReg::new("count_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Lt,
                LpvmVal::reg("count_0"),
                LpvmVal::reg("limit_0"),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("limit_0")],
                        outputs: vec![TypedReg::new("limit_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("count_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("count_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("limit_0")],
                        outputs: vec![TypedReg::new("limit_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("count_0")],
                        outputs: vec![TypedReg::new("count_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
            ),
        );

        let diff_spec = ZenoSpec {
            proc_name: "_zeno_step_CrossDiff".into(),
            reactor_name: "CrossDiff".into(),
            span: Span::point("cross_diff.lam", 5, 3),
            variant_in: VarExpr::Diff(PosTerm::Var("limit_0".into()), PosTerm::Var("count_0".into())),
            variant_out: VarExpr::Diff(
                PosTerm::Var("limit_out".into()),
                PosTerm::Var("count_out".into()),
            ),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`CrossDiff.step` -> `tick` -> `CrossDiff.step`".into(),
        };

        verify_zeno_specs(
            &LpvmModule {
                procs: vec![pop_head, drainer_step, diff_step],
            },
            &[drainer_spec, diff_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect("POS-04 BatchDrainer and 2-var Diff Zeno specs must verify");
    }

    #[test]
    fn spec010_neg_02_neg_03_neg_04_and_diff_non_increase_failures() {
        // `NEG-02`: Forgotten bump failing `(Zeno-Strict)` (`attempts_0 = 0`, `attempts_out = 0`).
        let forgot_bump = LpvmProc::new(
            "_zeno_step_ForgotBump",
            vec![TypedReg::new("attempts_0", PlainType::int())],
            vec![
                TypedReg::new("attempts_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Ge,
                LpvmVal::reg("attempts_0"),
                LpvmVal::IntLit(3),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("attempts_0")],
                        outputs: vec![TypedReg::new("attempts_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("attempts_0")],
                        outputs: vec![TypedReg::new("attempts_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
            ),
        );
        let forgot_spec = ZenoSpec {
            proc_name: "_zeno_step_ForgotBump".into(),
            reactor_name: "ForgotBump".into(),
            span: Span::point("forgot_bump.lam", 8, 3),
            variant_in: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts_0".into())),
            variant_out: VarExpr::Diff(PosTerm::Const(3), PosTerm::Var("attempts_out".into())),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`ForgotBump.step` -> `retry` -> `ForgotBump.step`".into(),
        };
        let err_neg02 = verify_zeno_specs(
            &LpvmModule {
                procs: vec![forgot_bump],
            },
            &[forgot_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect_err("NEG-02 must fail (Zeno-Strict)");
        assert_eq!(err_neg02[0].code, ERR_ZENO_MICROSTEP);
        assert!(
            err_neg02[0].violation.contains("(Zeno-Strict)")
                && err_neg02[0].violation.contains("attempts_0 = 0")
                && err_neg02[0].violation.contains("attempts_out = 0")
                && err_neg02[0]
                    .violation
                    .contains("variant_curr = 3, variant_next = 3"),
            "unexpected NEG-02 violation: {}",
            err_neg02[0].violation
        );

        // `NEG-03`: Unbounded countdown failing `(Zeno-Bounded)` (`rem_0 = 0, rem_out = -1`).
        let unbounded = LpvmProc::new(
            "_zeno_step_UnboundedCountdown",
            vec![TypedReg::new("rem_0", PlainType::int())],
            vec![
                TypedReg::new("rem_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("rem_out", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                },
            ]),
        );
        let unbounded_spec = ZenoSpec {
            proc_name: "_zeno_step_UnboundedCountdown".into(),
            reactor_name: "UnboundedCountdown".into(),
            span: Span::point("unbounded_countdown.lam", 4, 3),
            variant_in: VarExpr::Term(var("rem_0")),
            variant_out: VarExpr::Term(var("rem_out")),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`UnboundedCountdown.step` -> `tick` -> `UnboundedCountdown.step`".into(),
        };
        let err_neg03 = verify_zeno_specs(
            &LpvmModule {
                procs: vec![unbounded],
            },
            &[unbounded_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect_err("NEG-03 must fail (Zeno-Bounded)");
        assert_eq!(err_neg03[0].code, ERR_ZENO_MICROSTEP);
        assert!(
            err_neg03[0].violation.contains("(Zeno-Bounded)")
                && err_neg03[0].violation.contains("rem_0 = 0")
                && err_neg03[0].violation.contains("rem_out = -1")
                && err_neg03[0]
                    .violation
                    .contains("variant_curr = 0, variant_next = -1"),
            "unexpected NEG-03 violation: {}",
            err_neg03[0].violation
        );

        // `NEG-04`: Multi-schedule reset sneak attack `else { ~rem := 1; }` failing `(Zeno-NonIncrease)`.
        let multi_sched = LpvmProc::new(
            "_zeno_step_MultiSchedReset",
            vec![TypedReg::new("rem_0", PlainType::int())],
            vec![
                TypedReg::new("rem_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Gt,
                LpvmVal::reg("rem_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("rem_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("rem_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
            ),
        );
        let multi_sched_spec = ZenoSpec {
            proc_name: "_zeno_step_MultiSchedReset".into(),
            reactor_name: "MultiSchedReset".into(),
            span: Span::point("multi_sched_reset.lam", 4, 3),
            variant_in: VarExpr::Term(var("rem_0")),
            variant_out: VarExpr::Term(var("rem_out")),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`MultiSchedReset.step` -> `w` -> `MultiSchedReset.step`".into(),
        };
        let err_neg04 = verify_zeno_specs(
            &LpvmModule {
                procs: vec![multi_sched],
            },
            &[multi_sched_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect_err("NEG-04 must fail (Zeno-NonIncrease)");
        assert_eq!(err_neg04[0].code, ERR_ZENO_MICROSTEP);
        assert!(
            err_neg04[0].violation.contains("(Zeno-NonIncrease)")
                && err_neg04[0].violation.contains("rem_0 = 0")
                && err_neg04[0].violation.contains("rem_out = 1")
                && err_neg04[0]
                    .violation
                    .contains("variant_curr = 0, variant_next = 1"),
            "unexpected NEG-04 violation: {}",
            err_neg04[0].violation
        );

        // 2-variable `Diff` failing `(Zeno-NonIncrease)` (`limit_out = limit_0 + 1` when `zeno_cont == 0`).
        let diff_bad = LpvmProc::new(
            "_zeno_step_DiffNonIncBad",
            vec![
                TypedReg::new("limit_0", PlainType::int()),
                TypedReg::new("count_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("limit_out", PlainType::int()),
                TypedReg::new("count_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("limit_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("limit_out", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("count_0")],
                    outputs: vec![TypedReg::new("count_out", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                },
            ]),
        );
        let diff_bad_spec = ZenoSpec {
            proc_name: "_zeno_step_DiffNonIncBad".into(),
            reactor_name: "DiffNonIncBad".into(),
            span: Span::point("diff_bad.lam", 3, 3),
            variant_in: VarExpr::Diff(PosTerm::Var("limit_0".into()), PosTerm::Var("count_0".into())),
            variant_out: VarExpr::Diff(
                PosTerm::Var("limit_out".into()),
                PosTerm::Var("count_out".into()),
            ),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`DiffNonIncBad.step` -> `w` -> `DiffNonIncBad.step`".into(),
        };
        let err_diff_bad = verify_zeno_specs(
            &LpvmModule {
                procs: vec![diff_bad],
            },
            &[diff_bad_spec],
            &PrimRegistry::with_builtins(),
        )
        .expect_err("2-var Diff (Zeno-NonIncrease) violation must fail");
        assert_eq!(err_diff_bad[0].code, ERR_ZENO_MICROSTEP);
        assert!(
            err_diff_bad[0].violation.contains("(Zeno-NonIncrease)")
                && err_diff_bad[0]
                    .violation
                    .contains("variant_curr = 0, variant_next = 1"),
            "unexpected 2-var Diff violation: {}",
            err_diff_bad[0].violation
        );

        // Adversarial 2-var `Diff` interval regression:
        // Helper `jitter_limit` satisfies `limit_0 - 1 <= limit_out <= limit_0 + 2` while
        // `count_out == count_0 + 2` (`B = -2`, `A in [-1, 2]`). At `limit_out = limit_0 + 2`,
        // `limit_out - count_out == limit_0 - count_0` (`(Zeno-Strict)` fails at the upper endpoint
        // even though `A = 1` inside `A >= 1` would be strictly decreasing!).
        let jitter_limit = LpvmProc::new(
            "jitter_limit",
            vec![TypedReg::new("l_in", PlainType::int())],
            vec![TypedReg::new("l_out", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("l_in"), LpvmVal::IntLit(2)],
                outputs: vec![TypedReg::new("l_out", PlainType::int())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![
                atom(
                    CmpOp::Le,
                    LinTerm::VarOffset {
                        reg: "l_in".into(),
                        offset: -1,
                    },
                    var("l_out"),
                ),
                atom(
                    CmpOp::Le,
                    var("l_out"),
                    LinTerm::VarOffset {
                        reg: "l_in".into(),
                        offset: 2,
                    },
                ),
            ],
            decreases: None,
        });
        let mut reg_with_jitter = PrimRegistry::with_builtins();
        reg_with_jitter.register(PrimSpec {
            name: "ext_jitter_limit".into(),
            inputs: vec!["l_in".into()],
            outputs: vec!["l_out".into()],
            requires: vec![],
            ensures: jitter_limit.contracts.ensures.clone(),
            effect_class: PrimEffectClass::Pure,
        });
        let adv_step = LpvmProc::new(
            "_zeno_step_AdvDiffInterval",
            vec![
                TypedReg::new("limit_0", PlainType::int()),
                TypedReg::new("count_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("limit_out", PlainType::int()),
                TypedReg::new("count_out", PlainType::int()),
                TypedReg::new("zeno_fired", PlainType::int()),
                TypedReg::new("zeno_cont", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("count_0"), LpvmVal::IntLit(3)],
                    outputs: vec![TypedReg::new("thr_0", PlainType::int())],
                }],
                CmpOp::Ge,
                LpvmVal::reg("limit_0"),
                LpvmVal::reg("thr_0"),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "ext_jitter_limit".into(),
                        inputs: vec![LpvmVal::reg("limit_0")],
                        outputs: vec![TypedReg::new("limit_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("count_0"), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("count_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("limit_0")],
                        outputs: vec![TypedReg::new("limit_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::reg("count_0")],
                        outputs: vec![TypedReg::new("count_out", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("zeno_fired", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("zeno_cont", PlainType::int())],
                    },
                ]),
            ),
        );
        let adv_spec = ZenoSpec {
            proc_name: "_zeno_step_AdvDiffInterval".into(),
            reactor_name: "AdvDiffInterval".into(),
            span: Span::point("adv_diff.lam", 4, 3),
            variant_in: VarExpr::Diff(PosTerm::Var("limit_0".into()), PosTerm::Var("count_0".into())),
            variant_out: VarExpr::Diff(
                PosTerm::Var("limit_out".into()),
                PosTerm::Var("count_out".into()),
            ),
            fired_reg: "zeno_fired".into(),
            cont_reg: "zeno_cont".into(),
            cycle_desc: "`AdvDiffInterval.step` -> `w` -> `AdvDiffInterval.step`".into(),
        };
        let err_adv = verify_zeno_specs(
            &LpvmModule {
                procs: vec![adv_step],
            },
            &[adv_spec],
            &reg_with_jitter,
        )
        .expect_err("adversarial 2-var Diff interval failing at upper endpoint must be rejected");
        assert_eq!(err_adv[0].code, ERR_ZENO_MICROSTEP);
        assert!(
            err_adv[0].violation.contains("(Zeno-Strict)")
                && err_adv[0]
                    .violation
                    .contains("variant_curr = 3, variant_next = 3")
                && !err_adv[0].violation.contains("len(limit_0)"),
            "expected clean (Zeno-Strict) witness, got: {}",
            err_adv[0].violation
        );
    }

    #[test]
    fn bug_008_pass_through_identity_proc_summary_preserves_scalar_and_measure_equalities() {
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));
        let id_int = LpvmProc::new(
            "_id_Int",
            vec![TypedReg::new("v_0", PlainType::int())],
            vec![TypedReg::new("v_0", PlainType::int())],
            LpvmBody::done(vec![]),
        );
        let id_bytes = LpvmProc::new(
            "_id_Bytes",
            vec![TypedReg::new("s_0", bytes_ty.clone())],
            vec![TypedReg::new("s_0", bytes_ty.clone())],
            LpvmBody::done(vec![]),
        );
        let caller = LpvmProc::new(
            "check_id_passthrough",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("pkt_0", bytes_ty.clone()),
            ],
            vec![
                TypedReg::new("z_0", PlainType::int()),
                TypedReg::new("y_0", PlainType::int()),
                TypedReg::new("out_b", bytes_ty),
            ],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "_id_Int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("z_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "_id_Int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into())],
                    outputs: vec![TypedReg::new("y_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "_id_Bytes".into(),
                    inputs: vec![LpvmVal::Reg("pkt_0".into())],
                    outputs: vec![TypedReg::new(
                        "out_b",
                        PlainType::shared(PlainType::resource("Bytes")),
                    )],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, var("z_0"), cst(0)),
                atom(CmpOp::Eq, var("y_0"), var("x_0")),
                atom(CmpOp::Eq, meas("len", "out_b"), meas("len", "pkt_0")),
            ],
            decreases: None,
        });

        verify_module(&LpvmModule {
            procs: vec![id_int, id_bytes, caller],
        })
        .expect("BUG-008: pass-through formal_in == formal_out procs must preserve exact equalities");
    }

    fn collect_surviving_arith_coords(module: &LpvmModule) -> OverflowSafeSet {
        let user_procs: BTreeSet<&str> = module.procs.iter().map(|p| p.name.as_str()).collect();
        let mut coords = OverflowSafeSet::new();
        fn walk(
            proc_name: &str,
            body: &LpvmBody,
            user_procs: &BTreeSet<&str>,
            path: &mut Vec<bool>,
            out: &mut OverflowSafeSet,
        ) {
            for (idx, g) in body.goals.iter().enumerate() {
                let (op, ins, outs) = match g {
                    LpvmGoal::PrimOp {
                        op,
                        inputs,
                        outputs,
                    } => (op.as_str(), inputs.as_slice(), outputs.as_slice()),
                    LpvmGoal::Call {
                        callee,
                        inputs,
                        outputs,
                    } if !user_procs.contains(callee.as_str()) => {
                        (callee.as_str(), inputs.as_slice(), outputs.as_slice())
                    }
                    _ => continue,
                };
                let is_arith = match op {
                    "neg_int" => ins.len() == 1 && outs.len() == 1 && outs[0].ty == PlainType::int(),
                    "add_int" | "sub_int" | "mul_int" | "div_int" | "mod_int" => {
                        ins.len() == 2 && outs.len() == 1 && outs[0].ty == PlainType::int()
                    }
                    _ => false,
                };
                if is_arith {
                    out.insert((proc_name.to_string(), path.clone(), idx));
                }
            }
            if let LpvmEnd::SwitchCmp {
                on_true, on_false, ..
            } = &body.end
            {
                path.push(true);
                walk(proc_name, on_true, user_procs, path, out);
                path.pop();
                path.push(false);
                walk(proc_name, on_false, user_procs, path, out);
                path.pop();
            }
        }
        let mut path = Vec::new();
        for p in &module.procs {
            path.clear();
            walk(&p.name, &p.body, &user_procs, &mut path, &mut coords);
        }
        coords
    }

    #[test]
    fn spec011_pos_01_clamped_step_dce_shifting_and_goal_coord_stability() {
        let buf = PlainType::resource("Buf");
        let proc_ir = LpvmProc::new(
            "clamped_step",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("delta_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("out_0", PlainType::int()),
                TypedReg::new("b_1", buf.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "len_buf".into(),
                        inputs: vec![LpvmVal::Reg("b_0".into())],
                        outputs: vec![
                            TypedReg::new("n_0", PlainType::int()),
                            TypedReg::new("b_1", buf),
                        ],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Lt,
                        lhs: LpvmVal::IntLit(0),
                        rhs: LpvmVal::Reg("n_0".into()),
                    },
                ],
                CmpOp::Le,
                LpvmVal::Reg("x_0".into()),
                LpvmVal::IntLit(i64::MAX - 100),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![
                        LpvmVal::Reg("x_0".into()),
                        LpvmVal::Reg("delta_0".into()),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![
                        LpvmVal::Reg("x_0".into()),
                        LpvmVal::Reg("delta_0".into()),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(1), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), var("delta_0")),
                atom(CmpOp::Le, var("delta_0"), cst(100)),
            ],
            ensures: vec![],
            decreases: None,
        })
        .with_span(Span::point("clamped_step.lam", 4, 1));

        let module = LpvmModule {
            procs: vec![proc_ir],
        };
        let expected_safe: OverflowSafeSet = [
            ("clamped_step".to_string(), vec![false], 0usize),
            ("clamped_step".to_string(), vec![true], 0usize),
        ]
        .into_iter()
        .collect();

        for cfg in [VerifyConfig::new(), VerifyConfig::strict_i64()] {
            let (opt, report) =
                verify_and_optimize_report(&module, &["clamped_step"], &cfg)
                    .expect("POS-01 clamped_step must verify under both policies");
            assert_linear_single_use_invariants(&opt);
            assert_eq!(report.overflow_policy, cfg.overflow_policy);
            assert!(
                opt.procs[0].body.goals.is_empty(),
                "len_buf and assert_cmp must both be erased by Stage 2+3 DCE"
            );
            assert_eq!(report.overflow_safe, expected_safe);
            assert_eq!(collect_surviving_arith_coords(&opt), report.overflow_safe);
        }
    }

    #[test]
    fn spec011_pos_02_safe_abs_and_safe_div_mod_diseq_tighten_and_prim_call_dispatch() {
        let safe_abs = LpvmProc::new(
            "safe_abs",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Lt,
                LpvmVal::Reg("x_0".into()),
                LpvmVal::IntLit(0),
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Eq,
                    LpvmVal::Reg("x_0".into()),
                    LpvmVal::IntLit(i64::MIN),
                    LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(i64::MAX)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    }]),
                    LpvmBody::done(vec![LpvmGoal::Call {
                        callee: "neg_int".into(),
                        inputs: vec![LpvmVal::Reg("x_0".into())],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    }]),
                ),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into())],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![],
            ensures: vec![atom(CmpOp::Le, cst(0), var("out_0"))],
            decreases: None,
        })
        .with_span(Span::point("safe_neg_div_mod.lam", 5, 1));

        let safe_div_mod = LpvmProc::new(
            "safe_div_mod",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("d_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("q_0", PlainType::int()),
                TypedReg::new("r_0", PlainType::int()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::Reg("d_0".into()),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("q_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("r_0", PlainType::int())],
                    },
                ]),
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Eq,
                    LpvmVal::Reg("d_0".into()),
                    LpvmVal::IntLit(-1),
                    LpvmBody::switch_cmp(
                        vec![],
                        CmpOp::Eq,
                        LpvmVal::Reg("x_0".into()),
                        LpvmVal::IntLit(i64::MIN),
                        LpvmBody::done(vec![
                            LpvmGoal::PrimOp {
                                op: "const_int".into(),
                                inputs: vec![LpvmVal::IntLit(i64::MAX)],
                                outputs: vec![TypedReg::new("q_0", PlainType::int())],
                            },
                            LpvmGoal::PrimOp {
                                op: "const_int".into(),
                                inputs: vec![LpvmVal::IntLit(0)],
                                outputs: vec![TypedReg::new("r_0", PlainType::int())],
                            },
                        ]),
                        LpvmBody::done(vec![
                            LpvmGoal::Call {
                                callee: "div_int".into(),
                                inputs: vec![
                                    LpvmVal::Reg("x_0".into()),
                                    LpvmVal::Reg("d_0".into()),
                                ],
                                outputs: vec![TypedReg::new("q_0", PlainType::int())],
                            },
                            LpvmGoal::Call {
                                callee: "mod_int".into(),
                                inputs: vec![
                                    LpvmVal::Reg("x_0".into()),
                                    LpvmVal::Reg("d_0".into()),
                                ],
                                outputs: vec![TypedReg::new("r_0", PlainType::int())],
                            },
                        ]),
                    ),
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "div_int".into(),
                            inputs: vec![
                                LpvmVal::Reg("x_0".into()),
                                LpvmVal::Reg("d_0".into()),
                            ],
                            outputs: vec![TypedReg::new("q_0", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "mod_int".into(),
                            inputs: vec![
                                LpvmVal::Reg("x_0".into()),
                                LpvmVal::Reg("d_0".into()),
                            ],
                            outputs: vec![TypedReg::new("r_0", PlainType::int())],
                        },
                    ]),
                ),
            ),
        )
        .with_span(Span::point("safe_neg_div_mod.lam", 17, 1));

        let module = LpvmModule {
            procs: vec![safe_abs, safe_div_mod],
        };
        let (opt, report) = verify_and_optimize_report(
            &module,
            &["safe_abs", "safe_div_mod"],
            &VerifyConfig::strict_i64(),
        )
        .expect("POS-02 safe_abs and safe_div_mod must pass StrictI64 via ≠-Tighten");

        let expected: OverflowSafeSet = [
            ("safe_abs".to_string(), vec![true, false], 0usize),
            ("safe_div_mod".to_string(), vec![false, true, false], 0usize),
            ("safe_div_mod".to_string(), vec![false, true, false], 1usize),
            ("safe_div_mod".to_string(), vec![false, false], 0usize),
            ("safe_div_mod".to_string(), vec![false, false], 1usize),
        ]
        .into_iter()
        .collect();
        assert_eq!(report.overflow_safe, expected);
        assert_eq!(collect_surviving_arith_coords(&opt), report.overflow_safe);
    }

    #[test]
    fn spec011_pos_03_and_pos_04_mul_int_cascade_and_selective_elision() {
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));

        // POS-03: payload_bit_len (Case M2) + tile_area (Case M3)
        let payload_bit_len = LpvmProc::new(
            "payload_bit_len",
            vec![TypedReg::new("pkt_0", bytes_ty)],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "len_bytes".into(),
                    inputs: vec![LpvmVal::Reg("pkt_0".into())],
                    outputs: vec![TypedReg::new("plen_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::Reg("plen_0".into()), LpvmVal::IntLit(4)],
                    outputs: vec![TypedReg::new("body_bytes_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::Reg("body_bytes_0".into()), LpvmVal::IntLit(8)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(4), meas("len", "pkt_0")),
                atom(CmpOp::Le, meas("len", "pkt_0"), cst(65535)),
            ],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("out_0")),
                atom(CmpOp::Le, var("out_0"), cst(524248)),
            ],
            decreases: None,
        });

        let tile_area = LpvmProc::new(
            "tile_area",
            vec![
                TypedReg::new("w_0", PlainType::int()),
                TypedReg::new("h_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "mul_int".into(),
                inputs: vec![LpvmVal::Reg("w_0".into()), LpvmVal::Reg("h_0".into())],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("w_0")),
                atom(CmpOp::Le, var("w_0"), cst(4096)),
                atom(CmpOp::Le, cst(0), var("h_0")),
                atom(CmpOp::Le, var("h_0"), cst(4096)),
            ],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("out_0")),
                atom(CmpOp::Le, var("out_0"), cst(16777216)),
            ],
            decreases: None,
        });

        let pos03_mod = LpvmModule {
            procs: vec![payload_bit_len, tile_area],
        };
        let (opt3, rep3) = verify_and_optimize_report(
            &pos03_mod,
            &["payload_bit_len", "tile_area"],
            &VerifyConfig::strict_i64(),
        )
        .expect("POS-03 must verify under StrictI64");
        let expected_pos03: OverflowSafeSet = [
            ("payload_bit_len".to_string(), vec![], 1usize),
            ("payload_bit_len".to_string(), vec![], 2usize),
            ("tile_area".to_string(), vec![], 0usize),
        ]
        .into_iter()
        .collect();
        assert_eq!(rep3.overflow_safe, expected_pos03);
        assert_eq!(collect_surviving_arith_coords(&opt3), rep3.overflow_safe);

        // POS-04: accumulate_clamped with outlined helper accumulate_clamped_branch_0
        let branch_helper = LpvmProc::new(
            "accumulate_clamped_branch_0",
            vec![TypedReg::new("sample_0", PlainType::int())],
            vec![TypedReg::new("clamped_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Lt,
                LpvmVal::Reg("sample_0".into()),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("clamped_0", PlainType::int())],
                }]),
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Gt,
                    LpvmVal::Reg("sample_0".into()),
                    LpvmVal::IntLit(1000),
                    LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(1000)],
                        outputs: vec![TypedReg::new("clamped_0", PlainType::int())],
                    }]),
                    LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "copy_int".into(),
                        inputs: vec![LpvmVal::Reg("sample_0".into())],
                        outputs: vec![TypedReg::new("clamped_0", PlainType::int())],
                    }]),
                ),
            ),
        );

        let accumulate_clamped = LpvmProc::new(
            "accumulate_clamped",
            vec![
                TypedReg::new("acc_0", PlainType::int()),
                TypedReg::new("sample_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "accumulate_clamped_branch_0".into(),
                    inputs: vec![LpvmVal::Reg("sample_0".into())],
                    outputs: vec![TypedReg::new("clamped_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::Reg("clamped_0".into()), LpvmVal::IntLit(10)],
                    outputs: vec![TypedReg::new("scaled_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![
                        LpvmVal::Reg("acc_0".into()),
                        LpvmVal::Reg("scaled_0".into()),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        );

        let pos04_mod = LpvmModule {
            procs: vec![branch_helper, accumulate_clamped],
        };
        let (_opt4, rep4) = verify_and_optimize_report(
            &pos04_mod,
            &["accumulate_clamped"],
            &VerifyConfig::new(),
        )
        .expect("POS-04 must succeed under default AllowMathematical");
        assert_eq!(rep4.overflow_policy, OverflowPolicy::AllowMathematical);
        assert!(
            rep4.overflow_safe
                .contains(&("accumulate_clamped".to_string(), vec![], 1)),
            "mul_int(clamped_0, 10) must be proven safe in AllowMathematical"
        );
        assert!(
            !rep4
                .overflow_safe
                .contains(&("accumulate_clamped".to_string(), vec![], 2)),
            "add_int(acc_0, scaled_0) must be omitted from overflow_safe"
        );

        let strict_err = verify_and_optimize_report(
            &pos04_mod,
            &["accumulate_clamped"],
            &VerifyConfig::strict_i64(),
        )
        .expect_err("POS-04 must fail StrictI64 on unbounded acc_0 + scaled_0");
        assert_eq!(strict_err.len(), 1);
        assert_eq!(strict_err[0].code, ERR_INT_OVERFLOW);
    }

    #[test]
    fn spec011_neg_01_through_04_boundary_witnesses_precedence_and_jsonl() {
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));

        // NEG-01: tlv_slice_unchecked_sum
        let neg01 = LpvmProc::new(
            "tlv_slice_unchecked_sum",
            vec![
                TypedReg::new("frame_0", bytes_ty.clone()),
                TypedReg::new("off_0", PlainType::int()),
                TypedReg::new("pay_len_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", bytes_ty.clone())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![
                            LpvmVal::Reg("off_0".into()),
                            LpvmVal::Reg("pay_len_0".into()),
                        ],
                        outputs: vec![TypedReg::new("end_0", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "len_bytes".into(),
                        inputs: vec![LpvmVal::Reg("frame_0".into())],
                        outputs: vec![TypedReg::new("flen_0", PlainType::int())],
                    },
                ],
                CmpOp::Le,
                LpvmVal::Reg("end_0".into()),
                LpvmVal::Reg("flen_0".into()),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "slice_bytes".into(),
                    inputs: vec![
                        LpvmVal::Reg("frame_0".into()),
                        LpvmVal::Reg("off_0".into()),
                        LpvmVal::Reg("pay_len_0".into()),
                    ],
                    outputs: vec![TypedReg::new("out_0", bytes_ty.clone())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::Bytes(vec![])],
                    outputs: vec![TypedReg::new("out_0", bytes_ty)],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, cst(1), var("pay_len_0")),
            ],
            ensures: vec![],
            decreases: None,
        })
        .with_span(Span::point("tlv_overflow.lam", 5, 1));

        let neg01_mod = LpvmModule { procs: vec![neg01] };
        let math_rep = verify_module_with_config(
            &neg01_mod,
            &PrimRegistry::with_builtins(),
            &VerifyConfig::new(),
        )
        .expect("NEG-01 must still verify under default AllowMathematical");
        assert!(
            !math_rep
                .overflow_safe
                .contains(&("tlv_slice_unchecked_sum".to_string(), vec![], 0))
        );

        let d1 = verify_module_with_config(
            &neg01_mod,
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("NEG-01 must fail StrictI64");
        assert_eq!(d1.len(), 1);
        assert_eq!(d1[0].code, ERR_INT_OVERFLOW);
        assert_eq!(
            d1[0].violation,
            "Primitive `add_int(off_0, pay_len_0 ; end_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `off_0 = 1, pay_len_0 = 9223372036854775807, len(frame_0) = 0` yields `1 + 9223372036854775807 = 9223372036854775808` (`> 9223372036854775807`)."
        );
        assert_eq!(d1[0].repair.len(), 3);

        // NEG-02: naive_abs (`neg_int` and `sub_int(0, x_0)`)
        let neg02_neg = LpvmProc::new(
            "naive_abs",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Lt,
                LpvmVal::Reg("x_0".into()),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "neg_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into())],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into())],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_span(Span::new("naive_abs.lam", 3, 1, 9, 2));

        let d2 = verify_module_with_config(
            &LpvmModule {
                procs: vec![neg02_neg],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("NEG-02 neg_int must fail StrictI64 at i64::MIN");
        assert_eq!(d2.len(), 1);
        assert_eq!(d2[0].code, ERR_INT_OVERFLOW);
        assert_eq!(
            d2[0].violation,
            "Primitive `neg_int(x_0 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `x_0 = -9223372036854775808` yields `-(-9223372036854775808) = 9223372036854775808` (`> 9223372036854775807`)."
        );
        let d2_json = d2[0].to_json_line();
        assert!(d2_json.contains("\"code\":\"E-VERIFY-INT-OVERFLOW\""));
        assert!(d2_json.contains("x_0 = -9223372036854775808"));

        // Unary `-x` lowered to `sub_int(0, x_0 ; out_0)` catches exact same i64::MIN witness.
        let neg02_sub = LpvmProc::new(
            "naive_abs_sub",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "sub_int".into(),
                inputs: vec![LpvmVal::IntLit(0), LpvmVal::Reg("x_0".into())],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );
        let d2_sub = verify_module_with_config(
            &LpvmModule {
                procs: vec![neg02_sub],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("0 - x_0 must fail StrictI64 at x_0 = i64::MIN");
        assert_eq!(d2_sub[0].code, ERR_INT_OVERFLOW);
        assert!(d2_sub[0]
            .violation
            .contains("0 - -9223372036854775808 = 9223372036854775808"));

        // NEG-03A: unguarded_quot -> E-VERIFY-DIV-BY-ZERO takes precedence (only 1 diagnostic!)
        let neg03a = LpvmProc::new(
            "unguarded_quot",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("d_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "div_int".into(),
                inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("d_0".into())],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )
        .with_span(Span::point("div_unproven_zero.lam", 1, 1));
        let d3a = verify_module_with_config(
            &LpvmModule {
                procs: vec![neg03a],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("NEG-03A must fail with E-VERIFY-DIV-BY-ZERO first");
        assert_eq!(d3a.len(), 1);
        assert_eq!(d3a[0].code, ERR_DIV_BY_ZERO);
        assert!(d3a[0].violation.contains("x_0 = 0, d_0 = 0"));

        // NEG-03B: div_nonzero_only & mod_nonzero_only -> E-VERIFY-INT-OVERFLOW at (MIN_I64, -1)
        for (op_name, sym) in [("div_int", "/"), ("mod_int", "%")] {
            let proc_ir = LpvmProc::new(
                "div_nonzero_only",
                vec![
                    TypedReg::new("x_0", PlainType::int()),
                    TypedReg::new("d_0", PlainType::int()),
                ],
                vec![TypedReg::new("out_0", PlainType::int())],
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Ne,
                    LpvmVal::Reg("d_0".into()),
                    LpvmVal::IntLit(0),
                    LpvmBody::done(vec![LpvmGoal::Call {
                        callee: op_name.into(),
                        inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("d_0".into())],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    }]),
                    LpvmBody::done(vec![LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    }]),
                ),
            )
            .with_span(Span::new("div_min_neg_one.lam", 1, 1, 7, 2));

            let m = LpvmModule {
                procs: vec![proc_ir],
            };
            let ok_math = verify_module_with_config(
                &m,
                &PrimRegistry::with_builtins(),
                &VerifyConfig::new(),
            )
            .expect("d != 0 guarded div/mod must pass AllowMathematical");
            assert!(
                !ok_math
                    .overflow_safe
                    .contains(&("div_nonzero_only".to_string(), vec![true], 0))
            );

            let d3b = verify_module_with_config(
                &m,
                &PrimRegistry::with_builtins(),
                &VerifyConfig::strict_i64(),
            )
            .expect_err("NEG-03B must fail StrictI64 on i64::MIN / -1 or % -1");
            assert_eq!(d3b.len(), 1);
            assert_eq!(d3b[0].code, ERR_INT_OVERFLOW);
            let expected_viol = format!(
                "Primitive `{op_name}(x_0, d_0 ; out_0 : Int)` overflows signed 64-bit `Int` on `i64::MIN {sym} -1`: entry witness `x_0 = -9223372036854775808, d_0 = -1` produces `x_0 = -9223372036854775808, d_0 = -1` (quotient `9223372036854775808 > 9223372036854775807`)."
            );
            assert_eq!(d3b[0].violation, expected_viol);
        }

        // NEG-04: page_byte_offset (`page_idx * 65536`)
        let neg04 = LpvmProc::new(
            "page_byte_offset",
            vec![TypedReg::new("page_idx_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "mul_int".into(),
                inputs: vec![LpvmVal::Reg("page_idx_0".into()), LpvmVal::IntLit(65536)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![atom(CmpOp::Le, cst(0), var("page_idx_0"))],
            ensures: vec![],
            decreases: None,
        })
        .with_span(Span::point("page_offset_bad.lam", 2, 1));

        let d4 = verify_module_with_config(
            &LpvmModule { procs: vec![neg04] },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("NEG-04 must fail StrictI64 at page_idx_0 = 140737488355328");
        assert_eq!(d4.len(), 1);
        assert_eq!(d4[0].code, ERR_INT_OVERFLOW);
        assert_eq!(
            d4[0].violation,
            "Primitive `mul_int(page_idx_0, 65536 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `page_idx_0 = 140737488355328` yields `140737488355328 * 65536 = 9223372036854775808` (`> 9223372036854775807`)."
        );
    }

    #[test]
    fn spec011_soundness_no_premature_clamp_shadowing_unreachable_and_nonlinear() {
        // 1. Critical Soundness Rule (§2.2): failed `x + 1` MUST NOT clamp `y` and prove `x < MAX_I64`.
        let no_clamp = LpvmProc::new(
            "no_premature_clamp",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("y_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("y_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Lt,
                    lhs: LpvmVal::Reg("x_0".into()),
                    rhs: LpvmVal::IntLit(i64::MAX),
                },
            ]),
        );
        let errs = verify_module_with_config(
            &LpvmModule {
                procs: vec![no_clamp],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("failed add_int must not falsely discharge downstream assert");
        assert_eq!(errs.len(), 2);
        assert_eq!(errs[0].code, ERR_INT_OVERFLOW);
        assert_eq!(errs[1].code, ERR_UNPROVEN_ASSERT);

        // 2. User procedure shadowing `neg_int` is NOT treated as built-in ArithOp.
        let user_neg = LpvmProc::new(
            "neg_int",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );
        let caller_shadow = LpvmProc::new(
            "calls_user_neg",
            vec![TypedReg::new("a_0", PlainType::int())],
            vec![TypedReg::new("res_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "neg_int".into(),
                inputs: vec![LpvmVal::Reg("a_0".into())],
                outputs: vec![TypedReg::new("res_0", PlainType::int())],
            }]),
        );
        let shadow_rep = verify_module_with_config(
            &LpvmModule {
                procs: vec![user_neg, caller_shadow],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect("shadowed user proc `neg_int` must not trigger built-in overflow error");
        assert!(shadow_rep.overflow_safe.is_empty());

        // 3. Unreachable subtree vacuous safety + dead ArithOp dropped by DCE + index shift.
        let dead_and_unreachable = LpvmProc::new(
            "dead_and_unreachable",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("dead_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("live_0", PlainType::int())],
                    },
                ],
                CmpOp::Lt,
                LpvmVal::Reg("x_0".into()),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(i64::MIN)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::Reg("live_0".into())],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("x_0")),
                atom(CmpOp::Le, var("x_0"), cst(100)),
            ],
            ensures: vec![],
            decreases: None,
        });
        let (opt_du, rep_du) = verify_and_optimize_report(
            &LpvmModule {
                procs: vec![dead_and_unreachable],
            },
            &["dead_and_unreachable"],
            &VerifyConfig::strict_i64(),
        )
        .expect("unreachable branch must be vacuously safe and dead add_int erased");
        assert_eq!(opt_du.procs[0].body.goals.len(), 1);
        let expected_du: OverflowSafeSet = [
            ("dead_and_unreachable".to_string(), vec![], 0usize),
            ("dead_and_unreachable".to_string(), vec![true], 0usize),
        ]
        .into_iter()
        .collect();
        assert_eq!(rep_du.overflow_safe, expected_du);

        // 4. Tight parity witness on `x + x` (4611686018427387904) and `x * x` (3037000500).
        let double_x = LpvmProc::new(
            "double_x",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("x_0".into())],
                outputs: vec![TypedReg::new("z_0", PlainType::int())],
            }]),
        );
        let d_dbl = verify_module_with_config(
            &LpvmModule {
                procs: vec![double_x],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("x + x overflows at 2^62");
        assert!(d_dbl[0].violation.contains("x_0 = 4611686018427387904"));

        let square_x = LpvmProc::new(
            "square_x",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "mul_int".into(),
                inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("x_0".into())],
                outputs: vec![TypedReg::new("z_0", PlainType::int())],
            }]),
        );
        let d_sq = verify_module_with_config(
            &LpvmModule {
                procs: vec![square_x],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("x * x overflows at isqrt(MAX_I64)+1");
        assert!(d_sq[0].violation.contains("x_0 = 3037000500"));

        // 5. Non-linear hyperbolic cutoff fallback + mod_int forward bounds + mul_int backward refinement.
        let hyperbolic = LpvmProc::new(
            "hyperbolic_cutoff",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("y_0", PlainType::int()),
            ],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("y_0".into())],
                    outputs: vec![TypedReg::new("s_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Le,
                    lhs: LpvmVal::Reg("s_0".into()),
                    rhs: LpvmVal::IntLit(5_000_000_000),
                },
                LpvmGoal::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("y_0".into())],
                    outputs: vec![TypedReg::new("z_0", PlainType::int())],
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("x_0")),
                atom(CmpOp::Le, var("x_0"), cst(4_000_000_000)),
                atom(CmpOp::Le, cst(0), var("y_0")),
                atom(CmpOp::Le, var("y_0"), cst(4_000_000_000)),
                // Enforce x_0 + y_0 <= 5_000_000_000 via octagonal sum on entry via x_0 <= 5e9 - y_0:
            ],
            ensures: vec![],
            decreases: None,
        });
        let hyp_err = verify_module_with_config(
            &LpvmModule {
                procs: vec![hyperbolic],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("hyperbolic product must be rejected conservatively");
        assert!(hyp_err.iter().any(|d| d.code == ERR_INT_OVERFLOW));

        // mod_int forward bounds: `0 <= x && 1 <= d && d <= 16` => `0 <= r <= 15`
        let mod_bounded = LpvmProc::new(
            "mod_bounded",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("d_0", PlainType::int()),
            ],
            vec![TypedReg::new("r_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "mod_int".into(),
                inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("d_0".into())],
                outputs: vec![TypedReg::new("r_0", PlainType::int())],
            }]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("x_0")),
                atom(CmpOp::Le, cst(1), var("d_0")),
                atom(CmpOp::Le, var("d_0"), cst(16)),
            ],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("r_0")),
                atom(CmpOp::Le, var("r_0"), cst(15)),
            ],
            decreases: None,
        });
        let mod_rep = verify_module_with_config(
            &LpvmModule {
                procs: vec![mod_bounded],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect("mod_int forward bounds must discharge ensures 0 <= r <= 15");
        assert!(mod_rep
            .overflow_safe
            .contains(&("mod_bounded".to_string(), vec![], 0)));

        // mul_int backward refinement with register constant `c_0 = 10`
        let mul_back = LpvmProc::new(
            "mul_back_refine",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(10)],
                    outputs: vec![TypedReg::new("c_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("c_0".into())],
                    outputs: vec![TypedReg::new("z_0", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Le,
                    lhs: LpvmVal::Reg("z_0".into()),
                    rhs: LpvmVal::IntLit(100),
                },
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![
                atom(CmpOp::Le, cst(0), var("x_0")),
                atom(CmpOp::Le, var("x_0"), cst(20)),
            ],
            ensures: vec![],
            decreases: None,
        });
        let back_err = verify_module_with_config(
            &LpvmModule {
                procs: vec![mul_back],
            },
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect_err("assert x * 10 <= 100 must fail at x_0 = 11");
        assert_eq!(back_err.len(), 1);
        assert_eq!(back_err[0].code, ERR_UNPROVEN_ASSERT);
        assert!(
            back_err[0].violation.contains("x_0 = 11"),
            "expected backward-refined witness x_0 = 11, got: {}",
            back_err[0].violation
        );

        let _coord_check: GoalCoord = ("mod_bounded".to_string(), vec![], 0);
        let _ = verify_and_optimize_with_config(
            &LpvmModule { procs: vec![] },
            &[],
            &PrimRegistry::with_builtins(),
            &VerifyConfig::new(),
        )
        .expect("empty module");
    }

    #[test]
    fn spec016_wrapping_i64_strict_mode_folding_identities_dce_and_soundness() {
        let int_ty = PlainType::int();
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));
        let reg = PrimRegistry::with_builtins();

        // 1. PrimRegistry registers all three wrapping ops as `Pure` with I64 ensures.
        for op in ["wrapping_add_i64", "wrapping_sub_i64", "wrapping_mul_i64"] {
            let spec = reg.get(op).expect("wrapping builtin must be registered");
            assert_eq!(spec.effect_class, PrimEffectClass::Pure);
            assert!(spec.requires.is_empty());
            assert_eq!(spec.ensures.len(), 2);
        }

        // 2. POS-01: Symbolic wrapping ops + checked `idx + 1` under `--strict-i64`,
        //    plus singleton constant folding (`MAX + 1 == MIN`, `MIN - 1 == MAX`, `MIN * -1 == MIN`)
        //    and zero/self-cancellation identities (`x * 0 == 0`, `x - x == 0`),
        //    plus dead wrapping goal removed by DCE.
        let mix_and_identities = LpvmModule {
            procs: vec![
                LpvmProc::new(
                    "mix_step",
                    vec![
                        TypedReg::new("acc_0", int_ty.clone()),
                        TypedReg::new("byte_0", int_ty.clone()),
                        TypedReg::new("idx_0", int_ty.clone()),
                        TypedReg::new("n_0", int_ty.clone()),
                    ],
                    vec![
                        TypedReg::new("s3_0", int_ty.clone()),
                        TypedReg::new("next_idx", int_ty.clone()),
                    ],
                    LpvmBody::done(vec![
                        LpvmGoal::Call {
                            callee: "wrapping_add_i64".into(),
                            inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("byte_0")],
                            outputs: vec![TypedReg::new("s1_0", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "wrapping_mul_i64".into(),
                            inputs: vec![LpvmVal::reg("s1_0"), LpvmVal::IntLit(1_099_511_628_211)],
                            outputs: vec![TypedReg::new("s2_0", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "wrapping_sub_i64".into(),
                            inputs: vec![LpvmVal::reg("s2_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("s3_0", int_ty.clone())],
                        },
                        // Dead pure wrapping op — must be deleted by DCE.
                        LpvmGoal::PrimOp {
                            op: "wrapping_mul_i64".into(),
                            inputs: vec![LpvmVal::reg("s3_0"), LpvmVal::IntLit(7)],
                            outputs: vec![TypedReg::new("dead_w", int_ty.clone())],
                        },
                        // Checked `idx + 1` (safe because `idx_0 < n_0 <= MAX_I64`).
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("idx_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("next_idx", int_ty.clone())],
                        },
                    ]),
                )
                .with_contracts(ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("idx_0")),
                        atom(CmpOp::Lt, var("idx_0"), var("n_0")),
                    ],
                    ensures: vec![
                        atom(CmpOp::Le, cst(i64::MIN), var("s3_0")),
                        atom(CmpOp::Le, var("s3_0"), cst(i64::MAX)),
                    ],
                    decreases: None,
                }),
                LpvmProc::new(
                    "fold_and_identities",
                    vec![TypedReg::new("x_0", int_ty.clone())],
                    vec![TypedReg::new("w_add", int_ty.clone())],
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(i64::MAX)],
                            outputs: vec![TypedReg::new("max_c", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "wrapping_add_i64".into(),
                            inputs: vec![LpvmVal::reg("max_c"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("w_add", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("w_add"),
                            rhs: LpvmVal::IntLit(i64::MIN),
                        },
                        LpvmGoal::PrimOp {
                            op: "wrapping_sub_i64".into(),
                            inputs: vec![LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("w_sub", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("w_sub"),
                            rhs: LpvmVal::IntLit(i64::MAX),
                        },
                        LpvmGoal::PrimOp {
                            op: "wrapping_mul_i64".into(),
                            inputs: vec![LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(-1)],
                            outputs: vec![TypedReg::new("w_mul", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("w_mul"),
                            rhs: LpvmVal::IntLit(i64::MIN),
                        },
                        LpvmGoal::PrimOp {
                            op: "wrapping_mul_i64".into(),
                            inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(0)],
                            outputs: vec![TypedReg::new("z_mul", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("z_mul"),
                            rhs: LpvmVal::IntLit(0),
                        },
                        LpvmGoal::PrimOp {
                            op: "wrapping_sub_i64".into(),
                            inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("x_0")],
                            outputs: vec![TypedReg::new("z_self", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("z_self"),
                            rhs: LpvmVal::IntLit(0),
                        },
                    ]),
                )
                .with_contracts(ProcContracts {
                    requires: vec![],
                    ensures: vec![atom(CmpOp::Eq, var("w_add"), cst(i64::MIN))],
                    decreases: None,
                }),
            ],
        };

        // Must verify cleanly under BOTH `StrictI64` and `AllowMathematical`.
        verify_module_with_config(&mix_and_identities, &reg, &VerifyConfig::new())
            .expect("wrapping ops + ensures must pass under AllowMathematical");
        let (opt_mod, report) = verify_and_optimize_with_config(
            &mix_and_identities,
            &["mix_step", "fold_and_identities"],
            &reg,
            &VerifyConfig::strict_i64(),
        )
        .expect("wrapping ops + checked idx+1 must pass under StrictI64");

        // Dead `dead_w` goal must be removed; checked `add_int` is now at index 3 and IS in `overflow_safe`;
        // none of indices 0, 1, 2 (`wrapping_*_i64`) may appear in `overflow_safe`.
        let mix_proc = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "mix_step")
            .expect("mix_step retained");
        assert_eq!(mix_proc.body.goals.len(), 4);
        assert!(!report
            .overflow_safe
            .contains(&("mix_step".to_string(), vec![], 0)));
        assert!(!report
            .overflow_safe
            .contains(&("mix_step".to_string(), vec![], 1)));
        assert!(!report
            .overflow_safe
            .contains(&("mix_step".to_string(), vec![], 2)));
        assert!(report
            .overflow_safe
            .contains(&("mix_step".to_string(), vec![], 3)));

        // All assertions in `fold_and_identities` were discharged and erased, and dead intermediates removed.
        let fold_proc = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "fold_and_identities")
            .expect("fold_and_identities retained");
        assert!(fold_proc
            .body
            .goals
            .iter()
            .all(|g| !matches!(g, LpvmGoal::AssertCmp { .. })));

        // 3. NEG-01 A: Symbolic `y = wrapping_add_i64(x, 1); assert y > x` must fail with `ERR_UNPROVEN_ASSERT`.
        let neg_monotone = LpvmModule {
            procs: vec![LpvmProc::new(
                "bad_wrap_monotone",
                vec![TypedReg::new("x_0", int_ty.clone())],
                vec![TypedReg::new("y_0", int_ty.clone())],
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "wrapping_add_i64".into(),
                        inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("y_0", int_ty.clone())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Gt,
                        lhs: LpvmVal::reg("y_0"),
                        rhs: LpvmVal::reg("x_0"),
                    },
                ]),
            )],
        };
        let mono_err = verify_module_with_config(&neg_monotone, &reg, &VerifyConfig::strict_i64())
            .expect_err("symbolic wrapping monotonicity must fail");
        assert_eq!(mono_err.len(), 1);
        assert_eq!(mono_err[0].code, ERR_UNPROVEN_ASSERT);
        assert!(mono_err[0].violation.contains("x_0 = 0"));

        // 4. NEG-01 B: `wrapping_sub_i64` must NOT discharge `decreases n`.
        let neg_countdown = LpvmModule {
            procs: vec![LpvmProc::new(
                "bad_wrap_countdown",
                vec![TypedReg::new("n_0", int_ty.clone())],
                vec![TypedReg::new("out_0", int_ty.clone())],
                LpvmBody {
                    goals: vec![],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::reg("n_0"),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(0)],
                            outputs: vec![TypedReg::new("out_0", int_ty.clone())],
                        }])),
                        on_false: Box::new(LpvmBody {
                            goals: vec![LpvmGoal::Call {
                                callee: "wrapping_sub_i64".into(),
                                inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                                outputs: vec![TypedReg::new("next_0", int_ty.clone())],
                            }],
                            end: LpvmEnd::SwitchCmp {
                                op: CmpOp::Ge,
                                lhs: LpvmVal::reg("next_0"),
                                rhs: LpvmVal::IntLit(0),
                                on_true: Box::new(LpvmBody::done(vec![LpvmGoal::Call {
                                    callee: "bad_wrap_countdown".into(),
                                    inputs: vec![LpvmVal::reg("next_0")],
                                    outputs: vec![TypedReg::new("out_0", int_ty.clone())],
                                }])),
                                on_false: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(0)],
                                    outputs: vec![TypedReg::new("out_0", int_ty.clone())],
                                }])),
                            },
                        }),
                    },
                },
            )
            .with_contracts(ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("n_0"))],
                ensures: vec![],
                decreases: Some(VarExpr::Term(var("n_0"))),
            })],
        };
        let dec_err = verify_module_with_config(&neg_countdown, &reg, &VerifyConfig::strict_i64())
            .expect_err("wrapping_sub_i64 must not discharge decreases n");
        assert!(dec_err
            .iter()
            .any(|d| d.code == ERR_NONTERMINATING_RECURSION));

        // 5. Soundness: `wrapping_add_i64` must NOT insert `LinDef::Add` into `lin_defs`
        //    to discharge `slice_bytes` Case 3a.
        let neg_slice = LpvmModule {
            procs: vec![LpvmProc::new(
                "bad_wrap_slice_guard",
                vec![
                    TypedReg::new("pkt_0", bytes_ty.clone()),
                    TypedReg::new("off_0", int_ty.clone()),
                    TypedReg::new("n_0", int_ty.clone()),
                ],
                vec![TypedReg::new("out_0", bytes_ty.clone())],
                LpvmBody {
                    goals: vec![
                        LpvmGoal::Call {
                            callee: "wrapping_add_i64".into(),
                            inputs: vec![LpvmVal::reg("off_0"), LpvmVal::reg("n_0")],
                            outputs: vec![TypedReg::new("end_0", int_ty.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "len_bytes".into(),
                            inputs: vec![LpvmVal::reg("pkt_0")],
                            outputs: vec![TypedReg::new("plen_0", int_ty.clone())],
                        },
                    ],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Le,
                        lhs: LpvmVal::reg("end_0"),
                        rhs: LpvmVal::reg("plen_0"),
                        on_true: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                            op: "slice_bytes".into(),
                            inputs: vec![
                                LpvmVal::reg("pkt_0"),
                                LpvmVal::reg("off_0"),
                                LpvmVal::reg("n_0"),
                            ],
                            outputs: vec![TypedReg::new("out_0", bytes_ty.clone())],
                        }])),
                        on_false: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                            op: "const_bytes".into(),
                            inputs: vec![LpvmVal::Bytes(vec![])],
                            outputs: vec![TypedReg::new("out_0", bytes_ty)],
                        }])),
                    },
                },
            )
            .with_contracts(ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("off_0")),
                    atom(CmpOp::Le, cst(0), var("n_0")),
                ],
                ensures: vec![],
                decreases: None,
            })],
        };
        let slice_err = verify_module_with_config(&neg_slice, &reg, &VerifyConfig::strict_i64())
            .expect_err("wrapping_add_i64 guard must NOT discharge slice_bytes bounds");
        assert!(slice_err.iter().any(|d| d.code == ERR_PRECOND_UNMET));
    }

    #[test]
    fn spec016_compact_bytes_length_transfer_lindef_eq_witness_dce_and_backward() {
        let int_ty = PlainType::int();
        let bool_ty = PlainType::bool_ty();
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));
        let reg = PrimRegistry::with_builtins();

        // 1. PrimRegistry registers `compact_bytes` as `Pure` with `len(out_0) == len(s_0)`.
        let spec = reg
            .get("compact_bytes")
            .expect("compact_bytes must be registered");
        assert_eq!(spec.effect_class, PrimEffectClass::Pure);
        assert!(spec.requires.is_empty());

        // 2. POS-02 (`compact_then_slice_first`), literal compaction, `EqBytesWitness`
        //    propagation across `compact_bytes`, and dead `compact_bytes` DCE.
        let pos_mod = LpvmModule {
            procs: vec![
                LpvmProc::new(
                    "compact_then_slice_first",
                    vec![
                        TypedReg::new("frame_0", bytes_ty.clone()),
                        TypedReg::new("off_0", int_ty.clone()),
                        TypedReg::new("pay_len_0", int_ty.clone()),
                    ],
                    vec![TypedReg::new("res_0", int_ty.clone())],
                    LpvmBody {
                        goals: vec![
                            LpvmGoal::PrimOp {
                                op: "add_int".into(),
                                inputs: vec![LpvmVal::reg("off_0"), LpvmVal::reg("pay_len_0")],
                                outputs: vec![TypedReg::new("end_0", int_ty.clone())],
                            },
                            LpvmGoal::Call {
                                callee: "compact_bytes".into(),
                                inputs: vec![LpvmVal::reg("frame_0")],
                                outputs: vec![TypedReg::new("detached_0", bytes_ty.clone())],
                            },
                            // Dead pure `compact_bytes` — must be removed by DCE.
                            LpvmGoal::PrimOp {
                                op: "compact_bytes".into(),
                                inputs: vec![LpvmVal::reg("frame_0")],
                                outputs: vec![TypedReg::new("dead_comp", bytes_ty.clone())],
                            },
                            LpvmGoal::PrimOp {
                                op: "len_bytes".into(),
                                inputs: vec![LpvmVal::reg("frame_0")],
                                outputs: vec![TypedReg::new("flen_0", int_ty.clone())],
                            },
                        ],
                        end: LpvmEnd::SwitchCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::reg("end_0"),
                            rhs: LpvmVal::reg("flen_0"),
                            on_true: Box::new(LpvmBody::done(vec![
                                LpvmGoal::PrimOp {
                                    op: "slice_bytes".into(),
                                    inputs: vec![
                                        LpvmVal::reg("detached_0"),
                                        LpvmVal::reg("off_0"),
                                        LpvmVal::reg("pay_len_0"),
                                    ],
                                    outputs: vec![TypedReg::new("body_0", bytes_ty.clone())],
                                },
                                LpvmGoal::PrimOp {
                                    op: "len_bytes".into(),
                                    inputs: vec![LpvmVal::reg("body_0")],
                                    outputs: vec![TypedReg::new("blen_0", int_ty.clone())],
                                },
                                LpvmGoal::AssertCmp {
                                    op: CmpOp::Eq,
                                    lhs: LpvmVal::reg("blen_0"),
                                    rhs: LpvmVal::reg("pay_len_0"),
                                },
                                LpvmGoal::PrimOp {
                                    op: "get_byte".into(),
                                    inputs: vec![LpvmVal::reg("body_0"), LpvmVal::IntLit(0)],
                                    outputs: vec![TypedReg::new("res_0", int_ty.clone())],
                                },
                            ])),
                            on_false: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                                op: "const_int".into(),
                                inputs: vec![LpvmVal::IntLit(0)],
                                outputs: vec![TypedReg::new("res_0", int_ty.clone())],
                            }])),
                        },
                    },
                )
                .with_contracts(ProcContracts {
                    requires: vec![
                        atom(CmpOp::Le, cst(0), var("off_0")),
                        atom(CmpOp::Le, var("off_0"), cst(4096)),
                        atom(CmpOp::Le, cst(1), var("pay_len_0")),
                        atom(CmpOp::Le, var("pay_len_0"), cst(4096)),
                    ],
                    ensures: vec![
                        atom(CmpOp::Le, cst(0), var("res_0")),
                        atom(CmpOp::Le, var("res_0"), cst(255)),
                    ],
                    decreases: None,
                }),
                LpvmProc::new(
                    "compact_lit_and_eq_witness",
                    vec![TypedReg::new("pkt_0", bytes_ty.clone())],
                    vec![TypedReg::new("b_out", int_ty.clone())],
                    LpvmBody {
                        goals: vec![
                            LpvmGoal::PrimOp {
                                op: "compact_bytes".into(),
                                inputs: vec![LpvmVal::Bytes(b"LAM".to_vec())],
                                outputs: vec![TypedReg::new("lit_c", bytes_ty.clone())],
                            },
                            LpvmGoal::PrimOp {
                                op: "get_byte".into(),
                                inputs: vec![LpvmVal::reg("lit_c"), LpvmVal::IntLit(2)],
                                outputs: vec![TypedReg::new("lit_b", int_ty.clone())],
                            },
                            LpvmGoal::Call {
                                callee: "compact_bytes".into(),
                                inputs: vec![LpvmVal::reg("pkt_0")],
                                outputs: vec![TypedReg::new("c_0", bytes_ty.clone())],
                            },
                            LpvmGoal::PrimOp {
                                op: "eq_bytes".into(),
                                inputs: vec![LpvmVal::reg("c_0"), LpvmVal::Bytes(b"LAM\x01".to_vec())],
                                outputs: vec![TypedReg::new("is_hdr", bool_ty)],
                            },
                        ],
                        end: LpvmEnd::SwitchCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::reg("is_hdr"),
                            rhs: LpvmVal::BoolLit(true),
                            on_true: Box::new(LpvmBody::done(vec![
                                LpvmGoal::PrimOp {
                                    op: "len_bytes".into(),
                                    inputs: vec![LpvmVal::reg("pkt_0")],
                                    outputs: vec![TypedReg::new("plen_0", int_ty.clone())],
                                },
                                LpvmGoal::AssertCmp {
                                    op: CmpOp::Eq,
                                    lhs: LpvmVal::reg("plen_0"),
                                    rhs: LpvmVal::IntLit(4),
                                },
                                LpvmGoal::PrimOp {
                                    op: "get_byte".into(),
                                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(3)],
                                    outputs: vec![TypedReg::new("b_out", int_ty.clone())],
                                },
                            ])),
                            on_false: Box::new(LpvmBody::done(vec![LpvmGoal::PrimOp {
                                op: "copy_int".into(),
                                inputs: vec![LpvmVal::reg("lit_b")],
                                outputs: vec![TypedReg::new("b_out", int_ty.clone())],
                            }])),
                        },
                    },
                ),
            ],
        };

        let (opt_pos, _) = verify_and_optimize_with_config(
            &pos_mod,
            &["compact_then_slice_first", "compact_lit_and_eq_witness"],
            &reg,
            &VerifyConfig::strict_i64(),
        )
        .expect("compact_bytes POS-02, literal length, and EqBytesWitness must verify");

        // Dead `dead_comp` must be deleted by DCE.
        let compact_proc = opt_pos
            .procs
            .iter()
            .find(|p| p.name == "compact_then_slice_first")
            .expect("compact_then_slice_first retained");
        assert!(compact_proc
            .body
            .goals
            .iter()
            .all(|g| !g.defined_regs().iter().any(|r| r.name == "dead_comp")));

        // 3. NEG-03 B: `c = compact_bytes(pkt); get_byte(c, 4)` fails with `ERR_PRECOND_UNMET`
        //    and extracts exact minimal entry witness `len(pkt_0) = 0`.
        let neg_oob = LpvmModule {
            procs: vec![LpvmProc::new(
                "bad_read_after_compact",
                vec![TypedReg::new("pkt_0", bytes_ty.clone())],
                vec![TypedReg::new("out_0", int_ty.clone())],
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "compact_bytes".into(),
                        inputs: vec![LpvmVal::reg("pkt_0")],
                        outputs: vec![TypedReg::new("c_0", bytes_ty)],
                    },
                    LpvmGoal::PrimOp {
                        op: "get_byte".into(),
                        inputs: vec![LpvmVal::reg("c_0"), LpvmVal::IntLit(4)],
                        outputs: vec![TypedReg::new("out_0", int_ty)],
                    },
                ]),
            )],
        };
        let oob_err = verify_module_with_config(&neg_oob, &reg, &VerifyConfig::new())
            .expect_err("out-of-bounds read after compact_bytes must fail");
        assert_eq!(oob_err.len(), 1);
        assert_eq!(oob_err[0].code, ERR_PRECOND_UNMET);
        assert!(
            oob_err[0].violation.contains("len(pkt_0) = 0"),
            "expected backward-refined witness `len(pkt_0) = 0`, got: {}",
            oob_err[0].violation
        );
    }

    #[test]
    fn bug_011_large_octagon_negative_cycle_with_i64_min_bounds_returns_bot_without_overflow() {
        use super::OctDomain;

        // Build a closed 66-variable (`dim = 132`) bounded octagon so pairwise
        // coherence populates finite entries across all dimensions, matching
        // large multi-child ADT reactor `step_tag` verification states.
        let mut base = OctDomain::top();
        base.add_var_ge("v_0", 0);
        base.add_var_le("v_0", 1000);
        base.add_var_ge("v_1", 0);
        base.add_var_le("v_1", 1000);
        for idx in 2..66 {
            let name = format!("v_{idx}");
            base.add_var_eq(&name, i128::from(idx as i64));
        }
        assert!(!base.is_bot());

        // Trigger the exact `check_add_overflow` high-side query:
        // `-v_0 - v_1 <= -(i64::MAX + 1)` (`v_0 + v_1 >= 2^63`), which forms a
        // negative cycle of weight `~ -2^64` against `v_0 <= 1000, v_1 <= 1000`.
        let mut hi_overflow = base.clone();
        hi_overflow.add_neg_sum_le("v_0", "v_1", -(i128::from(i64::MAX) + 1));
        assert!(
            hi_overflow.is_bot(),
            "unsatisfiable high-side i64 overflow query must reduce cleanly to bot"
        );

        // Trigger the matching low-side query: `v_0 + v_1 <= i64::MIN - 1`.
        let mut lo_overflow = base.clone();
        lo_overflow.add_sum_le("v_0", "v_1", i128::from(i64::MIN) - 1);
        assert!(
            lo_overflow.is_bot(),
            "unsatisfiable low-side i64 overflow query must reduce cleanly to bot"
        );

        // Extreme `i128` boundary operations must never panic on negation/add/sub.
        let mut extreme = OctDomain::top();
        extreme.add_var_ge("e0", i128::MIN);
        extreme.add_var_le("e0", i128::MAX);
        extreme.add_diff_eq("e1", "e2", i128::MIN);
        extreme.add_sum_eq("e3", "e4", i128::MIN);
        extreme.add_diff_ne("z_var", "a_var", i128::MIN);
        extreme.add_var_ne("e5", i128::MIN);
        extreme.add_var_ne("e6", i128::MAX);
        extreme.add_cmp_normalized(CmpOp::Ge, Some("e7"), i128::MIN, None, i128::MAX);
        extreme.add_cmp_normalized(CmpOp::Lt, None, i128::MAX, Some("e8"), i128::MIN);
        let _ = extreme.first_sat_branch(4);

        // End-to-end strict-i64 verification of a 66-variable procedure performing
        // `add_int` (exercises `check_add_overflow` -> `add_neg_sum_le` on >= 66 vars).
        let int_ty = PlainType::int();
        let mut inputs = Vec::with_capacity(66);
        let mut requires = Vec::with_capacity(68);
        for idx in 0..66 {
            let name = format!("x_{idx}");
            inputs.push(TypedReg::new(name.clone(), int_ty.clone()));
            if idx < 2 {
                requires.push(atom(CmpOp::Ge, var(&name), cst(0)));
                requires.push(atom(CmpOp::Le, var(&name), cst(1000)));
            } else {
                requires.push(atom(CmpOp::Eq, var(&name), cst(idx as i64)));
            }
        }
        let proc_ir = LpvmProc::new(
            "large_strict_add",
            inputs,
            vec![TypedReg::new("sum_0", int_ty.clone())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("x_1")],
                outputs: vec![TypedReg::new("sum_0", int_ty)],
            }]),
        )
        .with_contracts(ProcContracts {
            requires,
            ensures: vec![
                atom(CmpOp::Ge, var("sum_0"), cst(0)),
                atom(CmpOp::Le, var("sum_0"), cst(2000)),
            ],
            decreases: None,
        });
        let module = LpvmModule {
            procs: vec![proc_ir],
        };
        verify_module_with_config(
            &module,
            &PrimRegistry::with_builtins(),
            &VerifyConfig::strict_i64(),
        )
        .expect("66-variable strict-i64 addition must verify cleanly without DBM overflow");
    }

    #[test]
    fn bug_011_satisfiable_large_octagon_with_i64_extremes_preserves_exact_tight_closure() {
        use super::OctDomain;

        let mut sat = OctDomain::top();
        sat.add_var_ge("v_0", 0);
        sat.add_var_le("v_0", 10_000);
        for idx in 1..66 {
            let name = format!("v_{idx}");
            sat.add_var_eq(&name, i128::from(idx as i64));
        }

        // Exact i64::MIN / i64::MAX bounds on additional dimensions in the large DBM.
        let min64 = i128::from(i64::MIN);
        let max64 = i128::from(i64::MAX);
        sat.add_var_ge("lo_var", min64);
        sat.add_var_le("lo_var", min64 + 10);
        sat.add_var_ge("hi_var", max64 - 10);
        sat.add_var_le("hi_var", max64);
        sat.add_diff_eq("lo_alias", "lo_var", 0);
        sat.add_diff_eq("hi_alias", "hi_var", 0);

        // Tight integer parity (`2 * p <= 1` => `p <= 0`) and `Oct_≠` endpoint tightening (`T06`).
        sat.add_var_ge("p_a", 0);
        sat.add_var_ge("p_b", 0);
        sat.add_diff_eq("p_a", "p_b", 0);
        sat.add_sum_le("p_a", "p_b", 1);

        sat.add_var_ge("nz", 0);
        sat.add_var_le("nz", 2);
        sat.add_var_ne("nz", 0);
        sat.add_var_ne("nz", 2);

        assert!(!sat.is_bot());
        assert_eq!(sat.var_bounds("lo_var"), (Some(min64), Some(min64 + 10)));
        assert_eq!(sat.var_bounds("lo_alias"), (Some(min64), Some(min64 + 10)));
        assert_eq!(sat.var_bounds("hi_var"), (Some(max64 - 10), Some(max64)));
        assert_eq!(sat.var_bounds("hi_alias"), (Some(max64 - 10), Some(max64)));
        assert_eq!(
            sat.sum_bounds("lo_var", "hi_var"),
            (Some(min64 + max64 - 10), Some(min64 + max64 + 10))
        );
        assert_eq!(sat.var_bounds("p_a"), (Some(0), Some(0)));
        assert_eq!(sat.var_bounds("p_b"), (Some(0), Some(0)));
        assert_eq!(sat.var_bounds("nz"), (Some(1), Some(1)));
        assert!(sat.diseqs().is_empty());
    }

    #[test]
    fn bug_012_dce_lin_sum_unpack_preserves_linear_sums_and_eliminates_unrestricted_sums() {
        let sp = |file: &str, line: u32| Span::point(file, line, 1);
        let reg = |name: &str, ty: PlainType| TypedReg::new(name, ty);
        let int_ty = PlainType::int();
        let buf_ty = PlainType::resource("Buf");
        let lin_sum_ty = PlainType::sum(buf_ty.clone(), int_ty.clone());
        let rev_lin_sum_ty = PlainType::sum(int_ty.clone(), buf_ty.clone());
        let nested_lin_sum_ty = PlainType::sum(PlainType::unit(), lin_sum_ty.clone());
        let unres_sum_ty = PlainType::sum(PlainType::unit(), int_ty.clone());
        let unres_int_sum_ty = PlainType::sum(int_ty.clone(), int_ty.clone());

        let count_unpack_inr = |body: &LpvmBody| -> usize {
            fn walk(b: &LpvmBody) -> usize {
                let here = b
                    .goals
                    .iter()
                    .filter(|g| matches!(g, LpvmGoal::UnpackInr { .. }))
                    .count();
                match &b.end {
                    LpvmEnd::Done => here,
                    LpvmEnd::SwitchCmp {
                        on_true, on_false, ..
                    } => here + walk(on_true) + walk(on_false),
                }
            }
            walk(body)
        };
        let count_unpack_inl = |body: &LpvmBody| -> usize {
            fn walk(b: &LpvmBody) -> usize {
                let here = b
                    .goals
                    .iter()
                    .filter(|g| matches!(g, LpvmGoal::UnpackInl { .. }))
                    .count();
                match &b.end {
                    LpvmEnd::Done => here,
                    LpvmEnd::SwitchCmp {
                        on_true, on_false, ..
                    } => here + walk(on_true) + walk(on_false),
                }
            }
            walk(body)
        };

        // 1. Linear sum `Buf ⊕ Int` discarding dead unrestricted `err_0 : Int` on `on_false`,
        //    plus a non-root helper exercising Phase-2A `propagate_in_body` alignment,
        //    plus symmetric `Int ⊕ Buf` discarding dead unrestricted `code_0 : Int` on `on_true`,
        //    plus 3-variant nested linear sum `1 ⊕ (Buf ⊕ Int)`.
        let module = LpvmModule {
            procs: vec![
            LpvmProc {
                name: "unwrap_or_zero_helper".into(),
                span: sp("bug012.lam", 1),
                contracts: ProcContracts::default(),
                inputs: vec![reg("r_0", lin_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::InspectTag {
                        sum_in: "r_0".into(),
                        tag_out: reg("tag_0", int_ty.clone()),
                        sum_out: reg("r_1", lin_sum_ty.clone()),
                    }],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg("tag_0".into()),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInl {
                                    sum_in: "r_1".into(),
                                    out: Some(reg("b_0", buf_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "checksum_and_free".into(),
                                    inputs: vec![LpvmVal::Reg("b_0".into())],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                        on_false: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInr {
                                    sum_in: "r_1".into(),
                                    out: Some(reg("err_0", int_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(0)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                    },
                },
            },
            LpvmProc {
                name: "unwrap_or_zero_root".into(),
                span: sp("bug012.lam", 15),
                contracts: ProcContracts::default(),
                inputs: vec![reg("r_0", lin_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::Call {
                        callee: "unwrap_or_zero_helper".into(),
                        inputs: vec![LpvmVal::Reg("r_0".into())],
                        outputs: vec![reg("out_0", int_ty.clone())],
                    }],
                    end: LpvmEnd::Done,
                },
            },
            LpvmProc {
                name: "discard_left_int_linear_sum".into(),
                span: sp("bug012.lam", 25),
                contracts: ProcContracts::default(),
                inputs: vec![reg("s_0", rev_lin_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::InspectTag {
                        sum_in: "s_0".into(),
                        tag_out: reg("tag_0", int_ty.clone()),
                        sum_out: reg("s_1", rev_lin_sum_ty.clone()),
                    }],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg("tag_0".into()),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInl {
                                    sum_in: "s_1".into(),
                                    out: Some(reg("code_0", int_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(7)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                        on_false: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInr {
                                    sum_in: "s_1".into(),
                                    out: Some(reg("b_0", buf_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "checksum_and_free".into(),
                                    inputs: vec![LpvmVal::Reg("b_0".into())],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                    },
                },
            },
            LpvmProc {
                name: "nested_three_variant_linear_enum".into(),
                span: sp("bug012.lam", 40),
                contracts: ProcContracts::default(),
                inputs: vec![reg("m_0", nested_lin_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::InspectTag {
                        sum_in: "m_0".into(),
                        tag_out: reg("t_outer", int_ty.clone()),
                        sum_out: reg("m_1", nested_lin_sum_ty.clone()),
                    }],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg("t_outer".into()),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInl {
                                    sum_in: "m_1".into(),
                                    out: None,
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(1)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                        on_false: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInr {
                                    sum_in: "m_1".into(),
                                    out: Some(reg("inner_0", lin_sum_ty.clone())),
                                },
                                LpvmGoal::InspectTag {
                                    sum_in: "inner_0".into(),
                                    tag_out: reg("t_inner", int_ty.clone()),
                                    sum_out: reg("inner_1", lin_sum_ty.clone()),
                                },
                            ],
                            end: LpvmEnd::SwitchCmp {
                                op: CmpOp::Eq,
                                lhs: LpvmVal::Reg("t_inner".into()),
                                rhs: LpvmVal::IntLit(0),
                                on_true: Box::new(LpvmBody {
                                    goals: vec![
                                        LpvmGoal::UnpackInl {
                                            sum_in: "inner_1".into(),
                                            out: Some(reg("b_0", buf_ty.clone())),
                                        },
                                        LpvmGoal::PrimOp {
                                            op: "checksum_and_free".into(),
                                            inputs: vec![LpvmVal::Reg("b_0".into())],
                                            outputs: vec![reg("out_0", int_ty.clone())],
                                        },
                                    ],
                                    end: LpvmEnd::Done,
                                }),
                                on_false: Box::new(LpvmBody {
                                    goals: vec![
                                        LpvmGoal::UnpackInr {
                                            sum_in: "inner_1".into(),
                                            out: Some(reg("dead_err", int_ty.clone())),
                                        },
                                        LpvmGoal::PrimOp {
                                            op: "const_int".into(),
                                            inputs: vec![LpvmVal::IntLit(2)],
                                            outputs: vec![reg("out_0", int_ty.clone())],
                                        },
                                    ],
                                    end: LpvmEnd::Done,
                                }),
                            },
                        }),
                    },
                },
            },
            // Unrestricted sums whose dead unpacks MUST still be eliminated cleanly by DCE!
            LpvmProc {
                name: "dead_unrestricted_unit_sum".into(),
                span: sp("bug012.lam", 70),
                contracts: ProcContracts::default(),
                inputs: vec![reg("u_0", unres_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::InspectTag {
                        sum_in: "u_0".into(),
                        tag_out: reg("tag_0", int_ty.clone()),
                        sum_out: reg("u_1", unres_sum_ty.clone()),
                    }],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg("tag_0".into()),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInl {
                                    sum_in: "u_1".into(),
                                    out: None,
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(99)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                        on_false: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInr {
                                    sum_in: "u_1".into(),
                                    out: Some(reg("dead_v", int_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(99)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                    },
                },
            },
            LpvmProc {
                name: "dead_unrestricted_int_sum".into(),
                span: sp("bug012.lam", 85),
                contracts: ProcContracts::default(),
                inputs: vec![reg("u_0", unres_int_sum_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![LpvmGoal::InspectTag {
                        sum_in: "u_0".into(),
                        tag_out: reg("tag_0", int_ty.clone()),
                        sum_out: reg("u_1", unres_int_sum_ty.clone()),
                    }],
                    end: LpvmEnd::SwitchCmp {
                        op: CmpOp::Eq,
                        lhs: LpvmVal::Reg("tag_0".into()),
                        rhs: LpvmVal::IntLit(0),
                        on_true: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInl {
                                    sum_in: "u_1".into(),
                                    out: Some(reg("dead_l", int_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(5)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                        on_false: Box::new(LpvmBody {
                            goals: vec![
                                LpvmGoal::UnpackInr {
                                    sum_in: "u_1".into(),
                                    out: Some(reg("dead_r", int_ty.clone())),
                                },
                                LpvmGoal::PrimOp {
                                    op: "const_int".into(),
                                    inputs: vec![LpvmVal::IntLit(6)],
                                    outputs: vec![reg("out_0", int_ty.clone())],
                                },
                            ],
                            end: LpvmEnd::Done,
                        }),
                    },
                },
            },
        ]};

        let opt_mod = verify_and_optimize(
            &module,
            &[
                "unwrap_or_zero_root",
                "discard_left_int_linear_sum",
                "nested_three_variant_linear_enum",
                "dead_unrestricted_unit_sum",
                "dead_unrestricted_int_sum",
            ],
        )
        .expect("BUG-012 linear-sum DCE module must verify and optimize");

        let helper = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "unwrap_or_zero_helper")
            .expect("unwrap_or_zero_helper must survive Phase-2A/2B");
        assert_eq!(
            count_unpack_inr(&helper.body),
            1,
            "DCE-LinSumUnpack must retain dead unrestricted UnpackInr on linear Buf ⊕ Int"
        );
        assert_eq!(count_unpack_inl(&helper.body), 1);

        let rev = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "discard_left_int_linear_sum")
            .expect("discard_left_int_linear_sum");
        assert_eq!(
            count_unpack_inl(&rev.body),
            1,
            "DCE-LinSumUnpack must retain dead unrestricted UnpackInl on linear Int ⊕ Buf"
        );

        let nested = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "nested_three_variant_linear_enum")
            .expect("nested_three_variant_linear_enum");
        assert_eq!(count_unpack_inl(&nested.body), 2);
        assert_eq!(count_unpack_inr(&nested.body), 2);

        // Unrestricted sums must still eliminate dead unpacks cleanly.
        let unres_unit = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "dead_unrestricted_unit_sum")
            .expect("dead_unrestricted_unit_sum");
        assert_eq!(
            count_unpack_inl(&unres_unit.body),
            0,
            "dead UnpackInl on unrestricted 1 ⊕ Int must be eliminated"
        );
        assert_eq!(
            count_unpack_inr(&unres_unit.body),
            0,
            "dead UnpackInr on unrestricted 1 ⊕ Int must be eliminated"
        );
        let unres_int = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "dead_unrestricted_int_sum")
            .expect("dead_unrestricted_int_sum");
        assert_eq!(count_unpack_inl(&unres_int.body), 0);
        assert_eq!(count_unpack_inr(&unres_int.body), 0);
    }

    #[test]
    fn spec018_bitwise_i64_strict_mode_folding_bounds_dce_and_soundness() {
        let sp = |file: &str, line: u32| Span::point(file, line, 1);
        let reg = |name: &str, ty: PlainType| TypedReg::new(name, ty);
        let int_ty = PlainType::int();
        let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));
        let ops = [
            "bitand_i64",
            "bitor_i64",
            "bitxor_i64",
            "shl_i64",
            "lshr_i64",
            "rotr_i64",
        ];

        // 1. PrimRegistry registers all 6 ops as Pure with empty requires and [MIN_I64, MAX_I64] ensures.
        let prims = PrimRegistry::with_builtins();
        for op in ops {
            let spec = prims
                .get(op)
                .unwrap_or_else(|| panic!("{op} must be registered in PrimRegistry"));
            assert_eq!(spec.effect_class, PrimEffectClass::Pure);
            assert!(spec.requires.is_empty());
            assert_eq!(spec.ensures.len(), 2);
        }

        // 2. POS-01: ARX mixer, non-negative bitand mask bounds, positive lshr bounds,
        //    singleton folding, algebraic identities, and dead pure bitwise DCE under StrictI64.
        let pos_mod = LpvmModule {
            procs: vec![
            LpvmProc {
                name: "arx_round".into(),
                span: sp("spec018_pos.lam", 1),
                contracts: ProcContracts {
                    requires: vec![],
                    ensures: vec![
                        atom(CmpOp::Le, cst(i64::MIN), var("out_0")),
                        atom(CmpOp::Le, var("out_0"), cst(i64::MAX)),
                    ],
                    decreases: None,
                },
                inputs: vec![
                    reg("v0_0", int_ty.clone()),
                    reg("v1_0", int_ty.clone()),
                    reg("key_0", int_ty.clone()),
                ],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![
                        LpvmGoal::Call {
                            callee: "wrapping_add_i64".into(),
                            inputs: vec![LpvmVal::Reg("v0_0".into()), LpvmVal::Reg("v1_0".into())],
                            outputs: vec![reg("s0_0", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "rotr_i64".into(),
                            inputs: vec![LpvmVal::Reg("v1_0".into()), LpvmVal::IntLit(51)],
                            outputs: vec![reg("r1_0", int_ty.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "bitxor_i64".into(),
                            inputs: vec![LpvmVal::Reg("r1_0".into()), LpvmVal::Reg("s0_0".into())],
                            outputs: vec![reg("x1_0", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "shl_i64".into(),
                            inputs: vec![LpvmVal::Reg("x1_0".into()), LpvmVal::IntLit(3)],
                            outputs: vec![reg("hi_0", int_ty.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "lshr_i64".into(),
                            inputs: vec![LpvmVal::Reg("key_0".into()), LpvmVal::IntLit(5)],
                            outputs: vec![reg("lo_0", int_ty.clone())],
                        },
                        // Dead pure bitwise op — must be erased by DCE.
                        LpvmGoal::PrimOp {
                            op: "bitand_i64".into(),
                            inputs: vec![LpvmVal::Reg("v0_0".into()), LpvmVal::IntLit(15)],
                            outputs: vec![reg("dead_mask", int_ty.clone())],
                        },
                        LpvmGoal::PrimOp {
                            op: "bitxor_i64".into(),
                            inputs: vec![LpvmVal::Reg("s0_0".into()), LpvmVal::Reg("hi_0".into())],
                            outputs: vec![reg("t0_0", int_ty.clone())],
                        },
                        LpvmGoal::Call {
                            callee: "bitor_i64".into(),
                            inputs: vec![LpvmVal::Reg("t0_0".into()), LpvmVal::Reg("lo_0".into())],
                            outputs: vec![reg("out_0", int_ty.clone())],
                        },
                    ],
                    end: LpvmEnd::Done,
                },
            },
            LpvmProc {
                name: "mask_and_shift_bounds".into(),
                span: sp("spec018_pos.lam", 25),
                contracts: ProcContracts {
                    requires: vec![],
                    ensures: vec![
                        atom(CmpOp::Le, cst(0), var("out_0")),
                        atom(CmpOp::Le, var("out_0"), cst(255)),
                    ],
                    decreases: None,
                },
                inputs: vec![reg("word_0", int_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![
                        LpvmGoal::Call {
                            callee: "bitand_i64".into(),
                            inputs: vec![LpvmVal::Reg("word_0".into()), LpvmVal::IntLit(255)],
                            outputs: vec![reg("lo_r", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::IntLit(0),
                            rhs: LpvmVal::Reg("lo_r".into()),
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::Reg("lo_r".into()),
                            rhs: LpvmVal::IntLit(255),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitand_i64".into(),
                            inputs: vec![LpvmVal::IntLit(255), LpvmVal::Reg("word_0".into())],
                            outputs: vec![reg("lo_l", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::IntLit(0),
                            rhs: LpvmVal::Reg("lo_l".into()),
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::Reg("lo_l".into()),
                            rhs: LpvmVal::IntLit(255),
                        },
                        LpvmGoal::Call {
                            callee: "lshr_i64".into(),
                            inputs: vec![LpvmVal::Reg("word_0".into()), LpvmVal::IntLit(56)],
                            outputs: vec![reg("out_0", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::IntLit(0),
                            rhs: LpvmVal::Reg("out_0".into()),
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Le,
                            lhs: LpvmVal::Reg("out_0".into()),
                            rhs: LpvmVal::IntLit(255),
                        },
                    ],
                    end: LpvmEnd::Done,
                },
            },
            LpvmProc {
                name: "bitwise_edge_and_algebraic_identities".into(),
                span: sp("spec018_pos.lam", 50),
                contracts: ProcContracts {
                    requires: vec![],
                    ensures: vec![atom(CmpOp::Eq, var("out_0"), cst(i64::MIN))],
                    decreases: None,
                },
                inputs: vec![reg("x_0", int_ty.clone()), reg("k_0", int_ty.clone())],
                outputs: vec![reg("out_0", int_ty.clone())],
                body: LpvmBody {
                    goals: vec![
                        LpvmGoal::Call {
                            callee: "rotr_i64".into(),
                            inputs: vec![LpvmVal::IntLit(1), LpvmVal::IntLit(0)],
                            outputs: vec![reg("r0", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("r0".into()),
                            rhs: LpvmVal::IntLit(1),
                        },
                        LpvmGoal::Call {
                            callee: "rotr_i64".into(),
                            inputs: vec![LpvmVal::IntLit(1), LpvmVal::IntLit(64)],
                            outputs: vec![reg("r64", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("r64".into()),
                            rhs: LpvmVal::IntLit(1),
                        },
                        LpvmGoal::Call {
                            callee: "rotr_i64".into(),
                            inputs: vec![LpvmVal::IntLit(1), LpvmVal::IntLit(1)],
                            outputs: vec![reg("out_0", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("out_0".into()),
                            rhs: LpvmVal::IntLit(i64::MIN),
                        },
                        LpvmGoal::PrimOp {
                            op: "lshr_i64".into(),
                            inputs: vec![LpvmVal::IntLit(-1), LpvmVal::IntLit(1)],
                            outputs: vec![reg("sr", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("sr".into()),
                            rhs: LpvmVal::IntLit(i64::MAX),
                        },
                        LpvmGoal::PrimOp {
                            op: "shl_i64".into(),
                            inputs: vec![LpvmVal::IntLit(1), LpvmVal::IntLit(63)],
                            outputs: vec![reg("sl", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("sl".into()),
                            rhs: LpvmVal::IntLit(i64::MIN),
                        },
                        // Algebraic identities on symbolic `x_0` and `k_0`
                        LpvmGoal::PrimOp {
                            op: "bitand_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(0)],
                            outputs: vec![reg("and_zero", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("and_zero".into()),
                            rhs: LpvmVal::IntLit(0),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitand_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("x_0".into())],
                            outputs: vec![reg("and_self", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("and_self".into()),
                            rhs: LpvmVal::Reg("x_0".into()),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitor_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(-1)],
                            outputs: vec![reg("or_all", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("or_all".into()),
                            rhs: LpvmVal::IntLit(-1),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitor_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(0)],
                            outputs: vec![reg("or_zero", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("or_zero".into()),
                            rhs: LpvmVal::Reg("x_0".into()),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitxor_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::Reg("x_0".into())],
                            outputs: vec![reg("xor_self", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("xor_self".into()),
                            rhs: LpvmVal::IntLit(0),
                        },
                        LpvmGoal::PrimOp {
                            op: "bitxor_i64".into(),
                            inputs: vec![LpvmVal::IntLit(0), LpvmVal::Reg("x_0".into())],
                            outputs: vec![reg("xor_zero", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("xor_zero".into()),
                            rhs: LpvmVal::Reg("x_0".into()),
                        },
                        LpvmGoal::PrimOp {
                            op: "shl_i64".into(),
                            inputs: vec![LpvmVal::IntLit(0), LpvmVal::Reg("k_0".into())],
                            outputs: vec![reg("shl_zero", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("shl_zero".into()),
                            rhs: LpvmVal::IntLit(0),
                        },
                        LpvmGoal::PrimOp {
                            op: "rotr_i64".into(),
                            inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(64)],
                            outputs: vec![reg("rot64", int_ty.clone())],
                        },
                        LpvmGoal::AssertCmp {
                            op: CmpOp::Eq,
                            lhs: LpvmVal::Reg("rot64".into()),
                            rhs: LpvmVal::Reg("x_0".into()),
                        },
                    ],
                    end: LpvmEnd::Done,
                },
            },
        ]};

        let strict_cfg = VerifyConfig::strict_i64();
        let (opt_mod, report) = verify_and_optimize_with_config(
            &pos_mod,
            &[
                "arx_round",
                "mask_and_shift_bounds",
                "bitwise_edge_and_algebraic_identities",
            ],
            &prims,
            &strict_cfg,
        )
        .expect("POS-01 bitwise/shift/rotate module must verify under StrictI64");

        // Bitwise/wrapping ops must NEVER enter OverflowSafeSet (`ArithOp::from_name == None`).
        assert!(report.overflow_safe.is_empty());
        // Dead `bitand_i64` in `arx_round` must be erased by DCE.
        let arx = opt_mod
            .procs
            .iter()
            .find(|p| p.name == "arx_round")
            .expect("arx_round");
        assert!(
            !arx.body.goals.iter().any(|g| matches!(
                g,
                LpvmGoal::PrimOp { op, .. } if op == "bitand_i64"
            )),
            "dead pure bitand_i64 must be erased by DCE"
        );
        // All proven assertions must be erased.
        for name in ["mask_and_shift_bounds", "bitwise_edge_and_algebraic_identities"] {
            let p = opt_mod
                .procs
                .iter()
                .find(|p| p.name == name)
                .expect("proc");
            assert!(
                !p.body
                    .goals
                    .iter()
                    .any(|g| matches!(g, LpvmGoal::AssertCmp { .. })),
                "all proven asserts in {name} must be erased"
            );
        }

        // 3. NEG-01 A: Unsound monotonicity `bitxor_i64(x, 1); assert y > x` fails.
        let neg_order = LpvmModule {
            procs: vec![LpvmProc {
            name: "bad_xor_gt".into(),
            span: sp("spec018_neg.lam", 1),
            contracts: ProcContracts::default(),
            inputs: vec![reg("x_0", int_ty.clone())],
            outputs: vec![reg("y_0", int_ty.clone())],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::Call {
                        callee: "bitxor_i64".into(),
                        inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(1)],
                        outputs: vec![reg("y_0", int_ty.clone())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Gt,
                        lhs: LpvmVal::Reg("y_0".into()),
                        rhs: LpvmVal::Reg("x_0".into()),
                    },
                ],
                end: LpvmEnd::Done,
            },
        }]};
        let neg_order_diags =
            verify_and_optimize_with_config(&neg_order, &["bad_xor_gt"], &prims, &strict_cfg)
                .expect_err("symbolic bitxor_i64(x, 1) > x must fail");
        assert!(neg_order_diags.iter().any(|d| d.code == ERR_UNPROVEN_ASSERT));

        // 4. NEG-01 B: `bad_shift_loop` with `decreases n` updated by `lshr_i64(n, 1)` fails.
        let neg_rec = LpvmModule {
            procs: vec![LpvmProc {
            name: "bad_shift_loop".into(),
            span: sp("spec018_neg.lam", 15),
            contracts: ProcContracts {
                requires: vec![atom(CmpOp::Le, cst(0), var("n_0"))],
                ensures: vec![],
                decreases: Some(VarExpr::Term(var("n_0"))),
            },
            inputs: vec![reg("n_0", int_ty.clone())],
            outputs: vec![reg("out_0", int_ty.clone())],
            body: LpvmBody {
                goals: vec![],
                end: LpvmEnd::SwitchCmp {
                    op: CmpOp::Eq,
                    lhs: LpvmVal::Reg("n_0".into()),
                    rhs: LpvmVal::IntLit(0),
                    on_true: Box::new(LpvmBody {
                        goals: vec![LpvmGoal::PrimOp {
                            op: "const_int".into(),
                            inputs: vec![LpvmVal::IntLit(0)],
                            outputs: vec![reg("out_0", int_ty.clone())],
                        }],
                        end: LpvmEnd::Done,
                    }),
                    on_false: Box::new(LpvmBody {
                        goals: vec![
                            LpvmGoal::Call {
                                callee: "lshr_i64".into(),
                                inputs: vec![LpvmVal::Reg("n_0".into()), LpvmVal::IntLit(1)],
                                outputs: vec![reg("next_0", int_ty.clone())],
                            },
                            LpvmGoal::Call {
                                callee: "bad_shift_loop".into(),
                                inputs: vec![LpvmVal::Reg("next_0".into())],
                                outputs: vec![reg("out_0", int_ty.clone())],
                            },
                        ],
                        end: LpvmEnd::Done,
                    }),
                },
            },
        }]};
        let neg_rec_diags =
            verify_and_optimize_with_config(&neg_rec, &["bad_shift_loop"], &prims, &strict_cfg)
                .expect_err("lshr_i64(n, 1) must not discharge non-linear termination variant");
        assert!(neg_rec_diags
            .iter()
            .any(|d| d.code == ERR_NONTERMINATING_RECURSION));

        // 5. Soundness: negative mask `bitand_i64(x, -1)` must NOT assert `0 <= z`, and
        //    bitwise outputs must NOT insert `LinDef` to discharge `slice_bytes` bounds.
        let neg_mask = LpvmModule {
            procs: vec![LpvmProc {
            name: "bad_neg_mask".into(),
            span: sp("spec018_neg.lam", 30),
            contracts: ProcContracts::default(),
            inputs: vec![reg("x_0", int_ty.clone())],
            outputs: vec![reg("z_0", int_ty.clone())],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::PrimOp {
                        op: "bitand_i64".into(),
                        inputs: vec![LpvmVal::Reg("x_0".into()), LpvmVal::IntLit(-1)],
                        outputs: vec![reg("z_0", int_ty.clone())],
                    },
                    LpvmGoal::AssertCmp {
                        op: CmpOp::Le,
                        lhs: LpvmVal::IntLit(0),
                        rhs: LpvmVal::Reg("z_0".into()),
                    },
                ],
                end: LpvmEnd::Done,
            },
        }]};
        let neg_mask_diags =
            verify_and_optimize_with_config(&neg_mask, &["bad_neg_mask"], &prims, &strict_cfg)
                .expect_err("bitand_i64(x, -1) must not assume non-negative output");
        assert!(neg_mask_diags.iter().any(|d| d.code == ERR_UNPROVEN_ASSERT));

        let bad_slice = LpvmModule {
            procs: vec![LpvmProc {
            name: "bad_slice_bitwise".into(),
            span: sp("spec018_neg.lam", 40),
            contracts: ProcContracts {
                requires: vec![
                    atom(CmpOp::Le, cst(0), var("off_0")),
                    atom(CmpOp::Le, cst(0), var("n_0")),
                ],
                ensures: vec![],
                decreases: None,
            },
            inputs: vec![
                reg("pkt_0", bytes_ty.clone()),
                reg("off_0", int_ty.clone()),
                reg("n_0", int_ty.clone()),
            ],
            outputs: vec![reg("out_0", bytes_ty.clone())],
            body: LpvmBody {
                goals: vec![
                    LpvmGoal::Call {
                        callee: "bitor_i64".into(),
                        inputs: vec![LpvmVal::Reg("off_0".into()), LpvmVal::Reg("n_0".into())],
                        outputs: vec![reg("end_0", int_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "len_bytes".into(),
                        inputs: vec![LpvmVal::Reg("pkt_0".into())],
                        outputs: vec![reg("len_0", int_ty.clone())],
                    },
                ],
                end: LpvmEnd::SwitchCmp {
                    op: CmpOp::Le,
                    lhs: LpvmVal::Reg("end_0".into()),
                    rhs: LpvmVal::Reg("len_0".into()),
                    on_true: Box::new(LpvmBody {
                        goals: vec![LpvmGoal::PrimOp {
                            op: "slice_bytes".into(),
                            inputs: vec![
                                LpvmVal::Reg("pkt_0".into()),
                                LpvmVal::Reg("off_0".into()),
                                LpvmVal::Reg("n_0".into()),
                            ],
                            outputs: vec![reg("out_0", bytes_ty.clone())],
                        }],
                        end: LpvmEnd::Done,
                    }),
                    on_false: Box::new(LpvmBody {
                        goals: vec![LpvmGoal::PrimOp {
                            op: "const_bytes".into(),
                            inputs: vec![LpvmVal::Bytes(vec![])],
                            outputs: vec![reg("out_0", bytes_ty)],
                        }],
                        end: LpvmEnd::Done,
                    }),
                },
            },
        }]};
        let bad_slice_diags = verify_and_optimize_with_config(
            &bad_slice,
            &["bad_slice_bitwise"],
            &prims,
            &strict_cfg,
        )
        .expect_err("bitor_i64 must not populate lin_defs to discharge slice_bytes bounds");
        assert!(bad_slice_diags.iter().any(|d| d.code == ERR_PRECOND_UNMET));
    }
}
