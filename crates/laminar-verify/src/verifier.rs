//! Stage 1 Bidirectional Horn Safety & Termination Verifier and Stage 2
//! Verified Assertion Erasure (`specs/003-horn-verification.md` §1, §2, §4).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use laminar_core::{
    CmpOp, Diagnostic, LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal,
    PlainType, PosTerm, RelAtom, ScalarType, TypedReg, VarExpr,
};

use crate::octagon::{OctDomain, DEFAULT_MAX_SPLITS};

/// Diagnostic code: unproven `d != 0` divisor on `div_int`.
pub const ERR_DIV_BY_ZERO: &str = "E-VERIFY-DIV-BY-ZERO";
/// Diagnostic code: unproven compile-time `assert_cmp` obligation.
pub const ERR_UNPROVEN_ASSERT: &str = "E-VERIFY-UNPROVEN-ASSERT";
/// Diagnostic code: unproven primitive or callee `requires` precondition.
pub const ERR_PRECOND_UNMET: &str = "E-VERIFY-PRECOND-UNMET";
/// Diagnostic code: unproven procedure `ensures` postcondition.
pub const ERR_POSTCOND_UNMET: &str = "E-VERIFY-POSTCOND-UNMET";
/// Diagnostic code: missing or non-decreasing `decreases` variant on a recursive SCC.
pub const ERR_NONTERMINATING_RECURSION: &str = "E-VERIFY-NONTERMINATING-RECURSION";

/// Effect and capability-threading classification of an `LPVM_L` primitive
/// (`specs/003-horn-verification.md` §1.3 & §3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrimEffectClass {
    /// Side-effect-free computation; removable iff zero outputs are needed.
    Pure,
    /// Capability-threading linear observer (`T05`), e.g. `len_buf(b_0 ; n_0, b_1)`:
    /// when all outputs other than `carrier_out` are unneeded, collapses `[out_c ↦ in_c]`.
    PureObserver {
        carrier_in: usize,
        carrier_out: usize,
    },
    /// Observable side effect or linear resource finalizer, e.g. `close_handle(h_0 ; )`;
    /// unconditionally retained via virtual `eff` neededness.
    EffectRoot,
}

/// Relational contract and DCE effect signature for a primitive operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimSpec {
    pub name: String,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
    pub requires: Vec<RelAtom>,
    pub ensures: Vec<RelAtom>,
    pub effect_class: PrimEffectClass,
}

/// Extensible table of `LPVM_L` primitive relational contracts and effect classes.
#[derive(Clone, Debug)]
pub struct PrimRegistry {
    specs: BTreeMap<String, PrimSpec>,
}

impl Default for PrimRegistry {
    fn default() -> Self {
        Self::with_builtins()
    }
}

impl PrimRegistry {
    /// Creates a registry populated with Laminar's built-in `LPVM_L` primitives
    /// (`specs/003-horn-verification.md` §1.3).
    pub fn with_builtins() -> Self {
        let mut reg = Self {
            specs: BTreeMap::new(),
        };
        reg.register_builtins();
        reg
    }

    /// Registers or overrides a primitive specification.
    pub fn register(&mut self, spec: PrimSpec) {
        self.specs.insert(spec.name.clone(), spec);
    }

    /// Looks up a primitive specification by name.
    pub fn get(&self, name: &str) -> Option<&PrimSpec> {
        self.specs.get(name)
    }

    /// Returns the [`PrimEffectClass`] of `name` (defaulting to [`PrimEffectClass::Pure`]
    /// for unknown pure external primitives).
    pub fn effect_class(&self, name: &str) -> PrimEffectClass {
        self.specs
            .get(name)
            .map_or(PrimEffectClass::Pure, |s| s.effect_class)
    }

    fn register_builtins(&mut self) {
        let var = |s: &str| LinTerm::Base(PosTerm::Var(s.into()));
        let cst = |c: i64| LinTerm::Base(PosTerm::Const(c));
        let meas = |m: &str, r: &str| {
            LinTerm::Base(PosTerm::Measure {
                measure: m.into(),
                reg: r.into(),
            })
        };
        let meas_off = |m: &str, r: &str, off: i64| LinTerm::MeasureOffset {
            measure: m.into(),
            reg: r.into(),
            offset: off,
        };
        let atom = |op: CmpOp, lhs: LinTerm, rhs: LinTerm| RelAtom { op, lhs, rhs };

        // Scalar constants & copies
        self.register(PrimSpec {
            name: "const_int".into(),
            inputs: vec!["c_0".into()],
            outputs: vec!["y_0".into()],
            requires: vec![],
            ensures: vec![atom(CmpOp::Eq, var("y_0"), var("c_0"))],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "const_bool".into(),
            inputs: vec!["b_0".into()],
            outputs: vec!["y_0".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, var("y_0"), var("b_0")),
                atom(CmpOp::Le, cst(0), var("y_0")),
                atom(CmpOp::Le, var("y_0"), cst(1)),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        for copy_name in ["copy_int", "copy_bool", "mov"] {
            self.register(PrimSpec {
                name: copy_name.into(),
                inputs: vec!["x_0".into()],
                outputs: vec!["y_0".into()],
                requires: vec![],
                ensures: vec![atom(CmpOp::Eq, var("y_0"), var("x_0"))],
                effect_class: PrimEffectClass::Pure,
            });
        }

        // Arithmetic (3-var transfer handled additionally in `apply_prim_post`)
        self.register(PrimSpec {
            name: "add_int".into(),
            inputs: vec!["x_0".into(), "y_0".into()],
            outputs: vec!["z_0".into()],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "sub_int".into(),
            inputs: vec!["x_0".into(), "y_0".into()],
            outputs: vec!["z_0".into()],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "div_int".into(),
            inputs: vec!["x_0".into(), "d_0".into()],
            outputs: vec!["q_0".into()],
            requires: vec![atom(CmpOp::Ne, var("d_0"), cst(0))],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });

        // Linear capability-threading observers (`T05`)
        self.register(PrimSpec {
            name: "len_buf".into(),
            inputs: vec!["b_0".into()],
            outputs: vec!["n_0".into(), "b_1".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, var("n_0"), meas("len", "b_0")),
                atom(CmpOp::Eq, meas("len", "b_1"), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::PureObserver {
                carrier_in: 0,
                carrier_out: 1,
            },
        });
        self.register(PrimSpec {
            name: "len_list".into(),
            inputs: vec!["xs_0".into()],
            outputs: vec!["n_0".into(), "xs_1".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, var("n_0"), meas("len", "xs_0")),
                atom(CmpOp::Eq, meas("len", "xs_1"), meas("len", "xs_0")),
                atom(CmpOp::Le, cst(0), meas("len", "xs_0")),
            ],
            effect_class: PrimEffectClass::PureObserver {
                carrier_in: 0,
                carrier_out: 1,
            },
        });
        self.register(PrimSpec {
            name: "get_buf".into(),
            inputs: vec!["b_0".into(), "i_0".into()],
            outputs: vec!["v_0".into(), "b_1".into()],
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Lt, var("i_0"), meas("len", "b_0")),
            ],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "b_1"), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::PureObserver {
                carrier_in: 0,
                carrier_out: 1,
            },
        });

        // Linear container mutators & structural constructors/destructors
        self.register(PrimSpec {
            name: "set_buf".into(),
            inputs: vec!["b_0".into(), "i_0".into(), "v_0".into()],
            outputs: vec!["b_1".into()],
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Lt, var("i_0"), meas("len", "b_0")),
            ],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "b_1"), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "append_int".into(),
            inputs: vec!["b_0".into(), "x_0".into()],
            outputs: vec!["b_1".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "b_1"), meas_off("len", "b_0", 1)),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "unpack_cons".into(),
            inputs: vec!["xs_0".into()],
            outputs: vec!["h_0".into(), "t_0".into()],
            requires: vec![atom(CmpOp::Le, cst(1), meas("len", "xs_0"))],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "xs_0"), meas_off("len", "t_0", 1)),
                atom(CmpOp::Le, cst(0), meas("len", "t_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "pack_zhere".into(),
            inputs: vec!["t_0".into()],
            outputs: vec!["z_0".into()],
            requires: vec![],
            ensures: vec![atom(CmpOp::Eq, meas("depth", "z_0"), cst(0))],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "pack_znext".into(),
            inputs: vec!["h_0".into(), "z_0".into()],
            outputs: vec!["z_1".into()],
            requires: vec![],
            ensures: vec![
                atom(
                    CmpOp::Eq,
                    meas("depth", "z_1"),
                    meas_off("depth", "z_0", 1),
                ),
                atom(CmpOp::Le, cst(0), meas("depth", "z_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });

        // Resource handles & effect roots
        self.register(PrimSpec {
            name: "close_handle".into(),
            inputs: vec!["h_0".into()],
            outputs: vec![],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::EffectRoot,
        });
        self.register(PrimSpec {
            name: "touch_handle".into(),
            inputs: vec!["h_0".into()],
            outputs: vec!["h_1".into()],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });

        // Verified `!Bytes` & companion `Buf` primitives (`specs/006-byte-literals.md` §3.3)
        self.register(PrimSpec {
            name: "const_bytes".into(),
            inputs: vec!["lit_0".into()],
            outputs: vec!["s_0".into()],
            requires: vec![],
            ensures: vec![atom(CmpOp::Le, cst(0), meas("len", "s_0"))],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "len_bytes".into(),
            inputs: vec!["s_0".into()],
            outputs: vec!["n_0".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, var("n_0"), meas("len", "s_0")),
                atom(CmpOp::Le, cst(0), meas("len", "s_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "get_byte".into(),
            inputs: vec!["s_0".into(), "i_0".into()],
            outputs: vec!["v_0".into()],
            requires: vec![
                atom(CmpOp::Le, cst(0), var("i_0")),
                atom(CmpOp::Lt, var("i_0"), meas("len", "s_0")),
            ],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("v_0")),
                atom(CmpOp::Le, var("v_0"), cst(255)),
                atom(CmpOp::Le, cst(0), meas("len", "s_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "eq_bytes".into(),
            inputs: vec!["a_0".into(), "b_0".into()],
            outputs: vec!["eq_0".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Le, cst(0), var("eq_0")),
                atom(CmpOp::Le, var("eq_0"), cst(1)),
                atom(CmpOp::Le, cst(0), meas("len", "a_0")),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "append_bytes".into(),
            inputs: vec!["b_0".into(), "s_0".into()],
            outputs: vec!["b_1".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), meas("len", "s_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "alloc_buf".into(),
            inputs: vec![],
            outputs: vec!["b_0".into()],
            requires: vec![],
            ensures: vec![atom(CmpOp::Le, cst(0), meas("len", "b_0"))],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "freeze_buf".into(),
            inputs: vec!["b_0".into()],
            outputs: vec!["s_0".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "s_0"), meas("len", "b_0")),
                atom(CmpOp::Le, cst(0), meas("len", "b_0")),
            ],
            effect_class: PrimEffectClass::EffectRoot,
        });
    }
}

/// Strongly connected component of the `LpvmModule` call graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallScc {
    /// Procedure indices in `module.procs` belonging to this SCC.
    pub members: Vec<usize>,
    /// `true` iff `members.len() > 1` or the single member calls itself directly.
    pub is_recursive: bool,
}

/// Computes Tarjan's strongly connected components in **bottom-up** order
/// (callees first, callers last).
pub fn compute_call_sccs(module: &LpvmModule) -> Vec<CallScc> {
    let n = module.procs.len();
    let mut name_to_idx = BTreeMap::new();
    for (idx, p) in module.procs.iter().enumerate() {
        name_to_idx.insert(p.name.as_str(), idx);
    }

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_edge = vec![false; n];
    for (idx, p) in module.procs.iter().enumerate() {
        let mut callees = BTreeSet::new();
        collect_callees(&p.body, &name_to_idx, &mut callees);
        for c in callees {
            if c == idx {
                has_self_edge[idx] = true;
            }
            adj[idx].push(c);
        }
    }

    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        has_self_edge: &'a [bool],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<CallScc>,
    }

    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.adj[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w].unwrap_or(0));
                }
            }

            if Some(self.lowlink[v]) == self.indices[v] {
                let mut members = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                members.sort_unstable();
                let is_recursive =
                    members.len() > 1 || (members.len() == 1 && self.has_self_edge[members[0]]);
                self.sccs.push(CallScc {
                    members,
                    is_recursive,
                });
            }
        }
    }

    let mut tarjan = Tarjan {
        adj: &adj,
        has_self_edge: &has_self_edge,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for v in 0..n {
        if tarjan.indices[v].is_none() {
            tarjan.strongconnect(v);
        }
    }

    tarjan.sccs
}

fn collect_callees(
    body: &LpvmBody,
    name_to_idx: &BTreeMap<&str, usize>,
    out: &mut BTreeSet<usize>,
) {
    for g in &body.goals {
        if let LpvmGoal::Call { callee, .. } = g {
            if let Some(&idx) = name_to_idx.get(callee.as_str()) {
                out.insert(idx);
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_callees(on_true, name_to_idx, out);
        collect_callees(on_false, name_to_idx, out);
    }
}

/// Stage 2: Verified Assertion Erasure (`specs/003-horn-verification.md` §3).
///
/// Deletes all `LpvmGoal::AssertCmp` static proof obligations in place once
/// Stage 1 `Oct_≠` verification has discharged them.
pub fn erase_assertions(module: &mut LpvmModule) {
    for proc_ir in &mut module.procs {
        erase_assertions_in_body(&mut proc_ir.body);
    }
}

fn erase_assertions_in_body(body: &mut LpvmBody) {
    body.goals
        .retain(|goal| !matches!(goal, LpvmGoal::AssertCmp { .. }));
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &mut body.end
    {
        erase_assertions_in_body(on_true);
        erase_assertions_in_body(on_false);
    }
}

/// Stage 1: Verifies safety, contracts, and termination of all procedures in
/// `module` using built-in primitives.
pub fn verify_module(module: &LpvmModule) -> Result<(), Vec<Diagnostic>> {
    verify_module_with_registry(module, &PrimRegistry::with_builtins())
}

/// Stage 1: Verifies safety, contracts, and termination of all procedures in
/// `module` using a custom [`PrimRegistry`].
pub fn verify_module_with_registry(
    module: &LpvmModule,
    registry: &PrimRegistry,
) -> Result<(), Vec<Diagnostic>> {
    let sccs = compute_call_sccs(module);
    let mut name_to_idx = BTreeMap::new();
    let mut scc_of_proc = vec![0usize; module.procs.len()];
    for (idx, p) in module.procs.iter().enumerate() {
        name_to_idx.insert(p.name.as_str(), idx);
    }
    for (scc_idx, scc) in sccs.iter().enumerate() {
        for &p_idx in &scc.members {
            scc_of_proc[p_idx] = scc_idx;
        }
    }

    let mut inferred_summaries: BTreeMap<usize, OctDomain> = BTreeMap::new();
    let mut diagnostics = Vec::new();

    for (scc_idx, scc) in sccs.iter().enumerate() {
        let ctx_base = ModuleVerifyCtx {
            module,
            registry,
            name_to_idx: &name_to_idx,
            scc_of_proc: &scc_of_proc,
            sccs: &sccs,
        };

        if !scc.is_recursive {
            let p_idx = scc.members[0];
            let proc_ir = &module.procs[p_idx];
            let mut proc_diags = Vec::new();
            let leaf_join = verify_Or_summarize_proc(
                &ctx_base,
                p_idx,
                scc_idx,
                &inferred_summaries,
                true,
                &mut proc_diags,
            );
            inferred_summaries.insert(p_idx, project_proc_summary(proc_ir, leaf_join));
            diagnostics.extend(proc_diags);
        } else {
            // For recursive SCCs without explicit `ensures`, compute a sound
            // Kleene + Octagon widening post-fixpoint before checking obligations.
            let needs_kleene = scc
                .members
                .iter()
                .any(|&idx| module.procs[idx].contracts.ensures.is_empty());
            if needs_kleene {
                for &p_idx in &scc.members {
                    if module.procs[p_idx].contracts.ensures.is_empty() {
                        inferred_summaries.insert(p_idx, OctDomain::bot());
                    }
                }
                for iter in 0..6 {
                    let mut any_changed = false;
                    for &p_idx in &scc.members {
                        let proc_ir = &module.procs[p_idx];
                        if !proc_ir.contracts.ensures.is_empty() {
                            continue;
                        }
                        let mut dummy_diags = Vec::new();
                        let raw = verify_Or_summarize_proc(
                            &ctx_base,
                            p_idx,
                            scc_idx,
                            &inferred_summaries,
                            false,
                            &mut dummy_diags,
                        );
                        let next_sum = project_proc_summary(proc_ir, raw);
                        let prev = inferred_summaries
                            .get(&p_idx)
                            .cloned()
                            .unwrap_or_else(OctDomain::bot);
                        let combined = if iter < 2 {
                            prev.join(&next_sum)
                        } else {
                            let mut w = prev.widen(&prev.join(&next_sum));
                            w.close();
                            w
                        };
                        if combined != prev {
                            inferred_summaries.insert(p_idx, combined);
                            any_changed = true;
                        }
                    }
                    if !any_changed {
                        break;
                    }
                }
            }

            for &p_idx in &scc.members {
                let mut proc_diags = Vec::new();
                let _ = verify_Or_summarize_proc(
                    &ctx_base,
                    p_idx,
                    scc_idx,
                    &inferred_summaries,
                    true,
                    &mut proc_diags,
                );
                diagnostics.extend(proc_diags);
            }
        }
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

struct ModuleVerifyCtx<'a> {
    module: &'a LpvmModule,
    registry: &'a PrimRegistry,
    name_to_idx: &'a BTreeMap<&'a str, usize>,
    scc_of_proc: &'a [usize],
    sccs: &'a [CallScc],
}

#[derive(Clone, Debug)]
enum AncestorStep {
    Guard {
        pre_state: OctDomain,
        op: CmpOp,
        lhs_var: Option<String>,
        lhs_c: i128,
        rhs_var: Option<String>,
        rhs_c: i128,
    },
    Goal {
        pre_state: OctDomain,
        goal: LpvmGoal,
    },
}

#[allow(non_snake_case)]
fn verify_Or_summarize_proc(
    ctx: &ModuleVerifyCtx<'_>,
    proc_idx: usize,
    scc_idx: usize,
    inferred_summaries: &BTreeMap<usize, OctDomain>,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
) -> OctDomain {
    let proc_ir = &ctx.module.procs[proc_idx];
    let is_recursive_scc = ctx.sccs[scc_idx].is_recursive;

    // Seed entry state `ψ_0 = ⟦requires_p⟧ ⊓ MeasureAxioms(v_in*)`.
    let mut psi_0 = OctDomain::top();
    for inp in &proc_ir.inputs {
        seed_reg_axioms(&mut psi_0, inp);
    }
    for req in &proc_ir.contracts.requires {
        seed_atom_measure_axioms(&mut psi_0, req);
        psi_0.add_rel_atom(req);
    }
    for ens in &proc_ir.contracts.ensures {
        seed_input_measures_from_atom(&mut psi_0, ens, &proc_ir.inputs);
    }
    if let Some(dec) = &proc_ir.contracts.decreases {
        seed_var_expr_measure_axioms(&mut psi_0, dec);
    }

    // Check if recursive SCC procedure has no recursive call vs missing `decreases`:
    // if a procedure is in a recursive SCC without `decreases` and has no self/mutual call
    // reached (e.g., unreachable branch), still check at recursive call sites (and if never
    // reached on non-bot paths, enforce declaration on recursive SCCs).
    if emit_diagnostics && is_recursive_scc && proc_ir.contracts.decreases.is_none() {
        diagnostics.push(
            Diagnostic::new(
                ERR_NONTERMINATING_RECURSION,
                proc_ir.span.clone(),
                format!(
                    "Procedure `{}` belongs to a recursive SCC without a `decreases` termination variant.",
                    proc_ir.name
                ),
            )
            .with_repairs([
                format!(
                    "Add `decreases <expr>` (e.g., a countdown scalar or `len(...)` measure) to `{}`",
                    proc_ir.name
                ),
                "refactor the call graph to break the recursion cycle if recursion was unintended"
                    .to_string(),
            ])
            .with_blind_spot(
                "Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).",
            ),
        );
    }

    let entry_targets = collect_entry_witness_targets(proc_ir, &psi_0);
    let mut pctx = ProcVerifyWalker {
        mctx: ctx,
        proc_ir,
        scc_idx,
        inferred_summaries,
        entry_targets,
        emit_diagnostics,
        diagnostics,
    };

    let mut ancestors = Vec::new();
    pctx.walk_body(&proc_ir.body, psi_0, &mut ancestors)
}

struct ProcVerifyWalker<'a, 'b> {
    mctx: &'a ModuleVerifyCtx<'a>,
    proc_ir: &'a LpvmProc,
    scc_idx: usize,
    inferred_summaries: &'a BTreeMap<usize, OctDomain>,
    entry_targets: Vec<String>,
    emit_diagnostics: bool,
    diagnostics: &'b mut Vec<Diagnostic>,
}

impl ProcVerifyWalker<'_, '_> {
    fn walk_body(
        &mut self,
        body: &LpvmBody,
        mut psi: OctDomain,
        ancestors: &mut Vec<AncestorStep>,
    ) -> OctDomain {
        if psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            return OctDomain::bot();
        }

        let base_len = ancestors.len();

        for goal in &body.goals {
            if psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                ancestors.truncate(base_len);
                return OctDomain::bot();
            }

            if self.emit_diagnostics {
                self.check_goal_obligations(goal, &psi, ancestors);
            }

            let pre = psi.clone();
            self.apply_goal_forward(goal, &mut psi);
            ancestors.push(AncestorStep::Goal {
                pre_state: pre,
                goal: goal.clone(),
            });
        }

        let result = match &body.end {
            LpvmEnd::Done => {
                if !psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) && self.emit_diagnostics {
                    self.check_leaf_ensures(&psi, ancestors);
                }
                psi
            }
            LpvmEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true,
                on_false,
            } => {
                let (lhs_var, lhs_c) = val_to_norm(lhs);
                let (rhs_var, rhs_c) = val_to_norm(rhs);

                let mut psi_pos = psi.clone();
                psi_pos.add_cmp_normalized(
                    *op,
                    lhs_var.as_deref(),
                    lhs_c,
                    rhs_var.as_deref(),
                    rhs_c,
                );
                let out_pos = if psi_pos.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                    OctDomain::bot()
                } else {
                    ancestors.push(AncestorStep::Guard {
                        pre_state: psi.clone(),
                        op: *op,
                        lhs_var: lhs_var.clone(),
                        lhs_c,
                        rhs_var: rhs_var.clone(),
                        rhs_c,
                    });
                    let r = self.walk_body(on_true, psi_pos, ancestors);
                    ancestors.pop();
                    r
                };

                let neg_op = op.complement();
                let mut psi_neg = psi.clone();
                psi_neg.add_cmp_normalized(
                    neg_op,
                    lhs_var.as_deref(),
                    lhs_c,
                    rhs_var.as_deref(),
                    rhs_c,
                );
                let out_neg = if psi_neg.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                    OctDomain::bot()
                } else {
                    ancestors.push(AncestorStep::Guard {
                        pre_state: psi,
                        op: neg_op,
                        lhs_var,
                        lhs_c,
                        rhs_var,
                        rhs_c,
                    });
                    let r = self.walk_body(on_false, psi_neg, ancestors);
                    ancestors.pop();
                    r
                };

                out_pos.join(&out_neg)
            }
        };

        ancestors.truncate(base_len);
        result
    }

    fn check_goal_obligations(
        &mut self,
        goal: &LpvmGoal,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) {
        match goal {
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                let (lv, lc) = val_to_norm(lhs);
                let (rv, rc) = val_to_norm(rhs);
                if let Some((witness, site_state)) = self.find_counterexample(
                    *op,
                    lv.as_deref(),
                    lc,
                    rv.as_deref(),
                    rc,
                    psi,
                    ancestors,
                ) {
                    let wit_str = self.format_entry_witness(&witness);
                    let extra_note = format_site_operand_hint(lhs, rhs, &witness, &site_state);
                    let cmp_infix = format!("{} {} {}", lhs, op, rhs);
                    self.diagnostics.push(
                        Diagnostic::new(
                            ERR_UNPROVEN_ASSERT,
                            self.proc_ir.span.clone(),
                            format!(
                                "Compile-time assertion `{}` fails for entry witness `{}`{}.",
                                goal, wit_str, extra_note
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Strengthen `{}`'s `requires` contract so `{}` holds on entry",
                                self.proc_ir.name, cmp_infix
                            ),
                            format!(
                                "replace static `{}` with runtime `switch_cmp {}({}, {})` handling the failing boundary",
                                goal, op, lhs, rhs
                            ),
                        ])
                        .with_blind_spot(
                            "Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers.",
                        ),
                    );
                }
            }

            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                self.check_prim_obligations(goal, op, inputs, outputs, psi, ancestors);
            }

            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(&callee_idx) = self.mctx.name_to_idx.get(callee.as_str()) {
                    self.check_proc_call_obligations(
                        goal,
                        callee_idx,
                        inputs,
                        outputs,
                        psi,
                        ancestors,
                    );
                } else {
                    // Unresolved external call treated via primitive registry if registered.
                    self.check_prim_obligations(goal, callee, inputs, outputs, psi, ancestors);
                }
            }

            LpvmGoal::InspectTag { .. }
            | LpvmGoal::UnpackInl { .. }
            | LpvmGoal::UnpackInr { .. }
            | LpvmGoal::PackInl { .. }
            | LpvmGoal::PackInr { .. }
            | LpvmGoal::PackPair { .. }
            | LpvmGoal::UnpackPair { .. } => {}
        }
    }

    fn check_prim_obligations(
        &mut self,
        goal: &LpvmGoal,
        op: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) {
        if op == "div_int" && inputs.len() >= 2 {
            let divisor = &inputs[1];
            let (dv, dc) = val_to_norm(divisor);
            if let Some((witness, site_state)) = self.find_counterexample(
                CmpOp::Ne,
                dv.as_deref(),
                dc,
                None,
                0,
                psi,
                ancestors,
            ) {
                let wit_str = self.format_entry_witness(&witness);
                let div_val = eval_val_in_state(divisor, &site_state).unwrap_or(0);
                self.diagnostics.push(
                    Diagnostic::new(
                        ERR_DIV_BY_ZERO,
                        self.proc_ir.span.clone(),
                        format!(
                            "Primitive `{}` requires `{} != 0`, but entry witness `{}` produces `{} = {}`.",
                            goal, divisor, wit_str, divisor, div_val
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Guard `div_int` inside `switch_cmp !=({}, 0)` with an explicit zero-divisor fallback branch",
                            divisor
                        ),
                        format!(
                            "strengthen `{}`'s `requires` contract to exclude `{}`",
                            self.proc_ir.name, wit_str
                        ),
                    ])
                    .with_blind_spot(
                        "Proves divisor non-zero over mathematical integers `ℤ`; signed `MIN_INT / -1` fixed-width overflow is not checked until machine-width lowering.",
                    ),
                );
            }
            return;
        }

        let Some(spec) = self.mctx.registry.get(op) else {
            return;
        };
        for req in &spec.requires {
            let inst = subst_rel_atom(req, &spec.inputs, &spec.outputs, inputs, outputs);
            let (lv, lc) = OctDomain::normalize_lin_term(&inst.lhs);
            let (rv, rc) = OctDomain::normalize_lin_term(&inst.rhs);
            if let Some((witness, _)) = self.find_counterexample(
                inst.op,
                lv.as_deref(),
                lc,
                rv.as_deref(),
                rc,
                psi,
                ancestors,
            ) {
                let wit_str = self.format_entry_witness(&witness);
                let req_str = fmt_atom_infix(&inst);
                self.diagnostics.push(
                    Diagnostic::new(
                        ERR_PRECOND_UNMET,
                        self.proc_ir.span.clone(),
                        format!(
                            "Primitive `{}` violates precondition `{}` under entry witness `{}`.",
                            goal, req_str, wit_str
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Strengthen `{}`'s contract with `requires {}`",
                            self.proc_ir.name, req_str
                        ),
                        format!(
                            "guard `{}` behind a `switch_cmp` check establishing `{}`",
                            op, req_str
                        ),
                    ])
                    .with_blind_spot(
                        "Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.",
                    ),
                );
                break;
            }
        }
    }

    fn check_proc_call_obligations(
        &mut self,
        goal: &LpvmGoal,
        callee_idx: usize,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) {
        let callee_proc = &self.mctx.module.procs[callee_idx];
        let formal_in: Vec<String> = callee_proc.inputs.iter().map(|r| r.name.clone()).collect();
        let formal_out: Vec<String> = callee_proc.outputs.iter().map(|r| r.name.clone()).collect();

        // 1. Check callee `requires` preconditions (`E-VERIFY-PRECOND-UNMET`).
        for req in &callee_proc.contracts.requires {
            let inst = subst_rel_atom(req, &formal_in, &formal_out, inputs, outputs);
            let (lv, lc) = OctDomain::normalize_lin_term(&inst.lhs);
            let (rv, rc) = OctDomain::normalize_lin_term(&inst.rhs);
            if let Some((witness, _)) = self.find_counterexample(
                inst.op,
                lv.as_deref(),
                lc,
                rv.as_deref(),
                rc,
                psi,
                ancestors,
            ) {
                let wit_str = self.format_entry_witness(&witness);
                let req_str = fmt_atom_infix(&inst);
                self.diagnostics.push(
                    Diagnostic::new(
                        ERR_PRECOND_UNMET,
                        self.proc_ir.span.clone(),
                        format!(
                            "Call to `{}` violates callee precondition `{}` under caller entry witness `{}`.",
                            goal, req_str, wit_str
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Strengthen `{}`'s contract to imply `{}`",
                            self.proc_ir.name, req_str
                        ),
                        format!(
                            "guard the call with `switch_cmp {}({}, {})` before invoking `{}`",
                            inst.op, inst.lhs, inst.rhs, callee_proc.name
                        ),
                    ])
                    .with_blind_spot(
                        "Modular call checking relies on declared contracts rather than inlining unbounded recursive bodies.",
                    ),
                );
                break;
            }
        }

        // 2. Check modular termination variant `TermObl_{p -> q}` if `callee` shares recursive SCC!
        if self.mctx.scc_of_proc[callee_idx] == self.scc_idx
            && self.mctx.sccs[self.scc_idx].is_recursive
        {
            let (Some(dec_curr), Some(dec_next)) = (
                &self.proc_ir.contracts.decreases,
                &callee_proc.contracts.decreases,
            ) else {
                // Missing `decreases` already reported at procedure header.
                return;
            };

            if let Some((witness, v_curr, v_next, reason)) = self.check_variant_decrease(
                dec_curr,
                dec_next,
                &formal_in,
                inputs,
                psi,
                ancestors,
            ) {
                let wit_str = self.format_entry_witness(&witness);
                self.diagnostics.push(
                    Diagnostic::new(
                        ERR_NONTERMINATING_RECURSION,
                        self.proc_ir.span.clone(),
                        format!(
                            "Recursive call `{}` fails `decreases {}`: for entry witness `{}`, {} (`variant_curr = {}, variant_next = {}`).",
                            goal, dec_curr, wit_str, reason, v_curr, v_next
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Update the recursive argument along the branch before calling `{}` so `{}` strictly decreases",
                            callee_proc.name, dec_curr
                        ),
                        "declare a `decreases` expression over an argument or structural measure (`len(...)`) that strictly decreases on every recursive path".to_string(),
                    ])
                    .with_blind_spot(
                        "Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).",
                    ),
                );
            }
        }
    }

    fn check_variant_decrease(
        &self,
        dec_curr: &VarExpr,
        dec_next: &VarExpr,
        formal_in: &[String],
        actual_in: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> Option<(BTreeMap<String, i64>, i64, i64, &'static str)> {
        let curr = eval_var_expr_symbolic(dec_curr, &[], &[]);
        let next = eval_var_expr_symbolic(dec_next, formal_in, actual_in);

        // 1. Check `0 <= curr` (`curr.lhs - curr.rhs + curr.offset >= 0`).
        if let Some((wit, site)) = self.find_counterexample(
            CmpOp::Ge,
            curr.pos_var.as_deref(),
            curr.offset,
            curr.neg_var.as_deref(),
            0,
            psi,
            ancestors,
        ) {
            let vc = eval_symbolic_in_state(&curr, &site);
            let vn = eval_symbolic_in_state(&next, &site);
            return Some((wit, vc, vn, "`variant_curr` can be negative"));
        }

        // 2. Check `0 <= next`.
        if let Some((wit, site)) = self.find_counterexample(
            CmpOp::Ge,
            next.pos_var.as_deref(),
            next.offset,
            next.neg_var.as_deref(),
            0,
            psi,
            ancestors,
        ) {
            let vc = eval_symbolic_in_state(&curr, &site);
            let vn = eval_symbolic_in_state(&next, &site);
            return Some((wit, vc, vn, "`variant_next` can be negative"));
        }

        // 3. Check strict decrease `next < curr` (`(next.pos - next.neg + next.off) < (curr.pos - curr.neg + curr.off)`).
        match (&curr.neg_var, &next.neg_var) {
            (None, None) => {
                // Simple linear variant `X' + c_next < X + c_curr`.
                if let Some((wit, site)) = self.find_counterexample(
                    CmpOp::Lt,
                    next.pos_var.as_deref(),
                    next.offset,
                    curr.pos_var.as_deref(),
                    curr.offset,
                    psi,
                    ancestors,
                ) {
                    let vc = eval_symbolic_in_state(&curr, &site);
                    let vn = eval_symbolic_in_state(&next, &site);
                    return Some((
                        wit,
                        vc,
                        vn,
                        "`variant_next` is not strictly less than `variant_curr`",
                    ));
                }
            }
            _ => {
                // Difference variant `E_curr = X - Y + c_curr`, `E_next = X' - Y' + c_next`
                // (`specs/003-horn-verification.md` §2.1: `(X' - X) + (Y - Y') <= c_curr - c_next - 1`).
                let rhs_bound = curr.offset - next.offset - 1;
                if diff_variant_fast_proven(&curr, &next, rhs_bound, psi) {
                    return None;
                }

                // Decompose negation of `(A <= 0 ∧ B <= -1 + dc) ∨ (A <= -1 + dc ∧ B <= 0)`
                // where `A = X' - X` and `B = Y - Y'` (`dc = curr.offset - next.offset`):
                // test failure cubes `(A >= 1 + dc_pos)`, `(B >= 1 + dc_pos)`, and `(A >= 0 ∧ B >= 0)`
                // when `curr.offset == next.offset`.
                let cubes = build_diff_failure_cubes(&curr, &next);
                for cube in cubes {
                    let mut err = psi.clone();
                    for (op, lv, lc, rv, rc) in &cube {
                        err.add_cmp_normalized(
                            *op,
                            lv.as_deref(),
                            *lc,
                            rv.as_deref(),
                            *rc,
                        );
                    }
                    // Also check that inside `err`, `A + B <= rhs_bound` does not already hold!
                    if diff_variant_fast_proven(&curr, &next, rhs_bound, &err) {
                        continue;
                    }
                    if let Some((wit, site)) = self.propagate_err_backward(err, ancestors) {
                        let vc = eval_symbolic_in_state(&curr, &site);
                        let vn = eval_symbolic_in_state(&next, &site);
                        if vn >= vc {
                            return Some((
                                wit,
                                vc,
                                vn,
                                "`variant_next` is not strictly less than `variant_curr`",
                            ));
                        }
                    }
                }
            }
        }

        None
    }

    fn check_leaf_ensures(&mut self, psi: &OctDomain, ancestors: &[AncestorStep]) {
        for ens in &self.proc_ir.contracts.ensures {
            let (lv, lc) = OctDomain::normalize_lin_term(&ens.lhs);
            let (rv, rc) = OctDomain::normalize_lin_term(&ens.rhs);
            if let Some((witness, _)) = self.find_counterexample(
                ens.op,
                lv.as_deref(),
                lc,
                rv.as_deref(),
                rc,
                psi,
                ancestors,
            ) {
                let wit_str = self.format_entry_witness(&witness);
                let ens_str = fmt_atom_infix(ens);
                self.diagnostics.push(
                    Diagnostic::new(
                        ERR_POSTCOND_UNMET,
                        self.proc_ir.span.clone(),
                        format!(
                            "Procedure `{}` fails postcondition `ensures {}` under entry witness `{}`.",
                            self.proc_ir.name, ens_str, wit_str
                        ),
                    )
                    .with_repairs([
                        format!(
                            "Establish `{}` along every branch reaching return of `{}`",
                            ens_str, self.proc_ir.name
                        ),
                        format!(
                            "adjust `ensures {}` on `{}` to match its intended relational specification",
                            ens_str, self.proc_ir.name
                        ),
                    ])
                    .with_blind_spot(
                        "Verifies unit-coefficient octagonal `ensures` relations over `ℤ`; non-linear postconditions are soundly over-approximated.",
                    ),
                );
                break;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn find_counterexample(
        &self,
        op: CmpOp,
        lhs_var: Option<&str>,
        lhs_c: i128,
        rhs_var: Option<&str>,
        rhs_c: i128,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> Option<(BTreeMap<String, i64>, OctDomain)> {
        let neg_ops: &[CmpOp] = if op == CmpOp::Eq {
            &[CmpOp::Lt, CmpOp::Gt]
        } else {
            match op.complement() {
                CmpOp::Eq => &[CmpOp::Eq],
                CmpOp::Ne => &[CmpOp::Ne],
                CmpOp::Lt => &[CmpOp::Lt],
                CmpOp::Le => &[CmpOp::Le],
                CmpOp::Gt => &[CmpOp::Gt],
                CmpOp::Ge => &[CmpOp::Ge],
            }
        };

        for &neg_op in neg_ops {
            let mut err = psi.clone();
            if let Some(v) = lhs_var {
                if v.contains('(') {
                    err.add_var_ge(v, 0);
                }
            }
            if let Some(v) = rhs_var {
                if v.contains('(') {
                    err.add_var_ge(v, 0);
                }
            }
            err.add_cmp_normalized(neg_op, lhs_var, lhs_c, rhs_var, rhs_c);

            if let Some(cex) = self.propagate_err_backward(err, ancestors) {
                return Some(cex);
            }
        }
        None
    }

    fn propagate_err_backward(
        &self,
        err_at_site: OctDomain,
        ancestors: &[AncestorStep],
    ) -> Option<(BTreeMap<String, i64>, OctDomain)> {
        if err_at_site.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            return None;
        }

        let mut err = err_at_site.clone();
        for step in ancestors.iter().rev() {
            match step {
                AncestorStep::Guard {
                    pre_state,
                    op,
                    lhs_var,
                    lhs_c,
                    rhs_var,
                    rhs_c,
                } => {
                    err.add_cmp_normalized(
                        *op,
                        lhs_var.as_deref(),
                        *lhs_c,
                        rhs_var.as_deref(),
                        *rhs_c,
                    );
                    err = err.meet(pre_state);
                }
                AncestorStep::Goal { pre_state, goal } => {
                    self.apply_goal_backward_rel(goal, pre_state, &mut err);
                    for def in goal.defined_regs() {
                        // Eliminate defined output registers and any measures over them
                        // that did not exist prior to `goal`.
                        if !pre_state.has_var(&def.name) {
                            let suffix = format!("({})", def.name);
                            let meas_vars: Vec<String> = err
                                .vars()
                                .iter()
                                .filter(|v| v.ends_with(&suffix))
                                .cloned()
                                .collect();
                            for mv in meas_vars {
                                if !pre_state.has_var(&mv) {
                                    err.forget_var(&mv);
                                }
                            }
                            err.forget_var(&def.name);
                        }
                    }
                    err = err.meet(pre_state);
                }
            }
            if err.is_bot() {
                return None;
            }
        }

        let (witness, _) = err.extract_witness_with_state(&self.entry_targets)?;
        let mut site_conditioned = err_at_site;
        for (k, v) in &witness {
            site_conditioned.add_var_eq(k, i128::from(*v));
        }
        Some((witness, site_conditioned))
    }

    fn apply_goal_forward(&self, goal: &LpvmGoal, psi: &mut OctDomain) {
        if psi.is_bot() {
            return;
        }
        // Seed measure/bool axioms for any newly defined registers.
        for def in goal.defined_regs() {
            if psi.has_var(&def.name) {
                psi.forget_var(&def.name);
            }
            seed_reg_axioms(psi, def);
        }

        match goal {
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                // Once verified (or while summarizing), conjoin the asserted guard downstream!
                let (lv, lc) = val_to_norm(lhs);
                let (rv, rc) = val_to_norm(rhs);
                psi.add_cmp_normalized(*op, lv.as_deref(), lc, rv.as_deref(), rc);
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                self.apply_prim_post(op, inputs, outputs, psi);
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(&callee_idx) = self.mctx.name_to_idx.get(callee.as_str()) {
                    self.apply_proc_call_post(callee_idx, inputs, outputs, psi);
                } else {
                    self.apply_prim_post(callee, inputs, outputs, psi);
                }
            }
            LpvmGoal::InspectTag { tag_out, .. } => {
                psi.add_var_ge(&tag_out.name, 0);
                psi.add_var_le(&tag_out.name, 1);
            }
            LpvmGoal::UnpackInl { .. }
            | LpvmGoal::UnpackInr { .. }
            | LpvmGoal::PackInl { .. }
            | LpvmGoal::PackInr { .. }
            | LpvmGoal::PackPair { .. }
            | LpvmGoal::UnpackPair { .. } => {}
        }
    }

    fn apply_prim_post(
        &self,
        op: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        psi: &mut OctDomain,
    ) {
        match op {
            "const_bytes" if inputs.len() == 1 && outputs.len() == 1 => {
                let len_out = format!("len({})", outputs[0].name);
                psi.forget_var(&len_out);
                if let LpvmVal::Bytes(lit) = &inputs[0] {
                    let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                    psi.add_var_eq(&len_out, k);
                } else {
                    psi.add_var_ge(&len_out, 0);
                }
                return;
            }
            "alloc_buf" if outputs.len() == 1 => {
                let len_out = format!("len({})", outputs[0].name);
                psi.forget_var(&len_out);
                match inputs.len() {
                    0 => {
                        psi.add_var_eq(&len_out, 0);
                        return;
                    }
                    1 => {
                        psi.add_var_eq(&len_out, 1);
                        return;
                    }
                    _ => {}
                }
            }
            "append_bytes" if inputs.len() == 2 && outputs.len() == 1 => {
                let len_b1 = format!("len({})", outputs[0].name);
                psi.forget_var(&len_b1);
                match (&inputs[0], &inputs[1]) {
                    (LpvmVal::Reg(b_in), LpvmVal::Reg(s_in)) => {
                        let len_b0 = format!("len({})", b_in);
                        let len_s0 = format!("len({})", s_in);
                        psi.add_var_ge(&len_b0, 0);
                        psi.add_var_ge(&len_s0, 0);
                        psi.assign_add_vars(&len_b1, &len_b0, &len_s0);
                    }
                    (LpvmVal::Reg(b_in), LpvmVal::Bytes(lit)) => {
                        let len_b0 = format!("len({})", b_in);
                        let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                        psi.add_var_ge(&len_b0, 0);
                        psi.add_diff_eq(&len_b1, &len_b0, k);
                    }
                    _ => {
                        psi.add_var_ge(&len_b1, 0);
                    }
                }
                return;
            }
            "add_int" if inputs.len() == 2 && outputs.len() == 1 => {
                let z = &outputs[0].name;
                match (&inputs[0], &inputs[1]) {
                    (LpvmVal::IntLit(a), LpvmVal::IntLit(b)) => {
                        psi.add_var_eq(z, i128::from(*a) + i128::from(*b));
                    }
                    (LpvmVal::Reg(x), LpvmVal::IntLit(c))
                    | (LpvmVal::IntLit(c), LpvmVal::Reg(x)) => {
                        psi.add_diff_eq(z, x, i128::from(*c));
                    }
                    (LpvmVal::Reg(x), LpvmVal::Reg(y)) => {
                        psi.assign_add_vars(z, x, y);
                    }
                    _ => {}
                }
                return;
            }
            "sub_int" if inputs.len() == 2 && outputs.len() == 1 => {
                let z = &outputs[0].name;
                match (&inputs[0], &inputs[1]) {
                    (LpvmVal::IntLit(a), LpvmVal::IntLit(b)) => {
                        psi.add_var_eq(z, i128::from(*a) - i128::from(*b));
                    }
                    (LpvmVal::Reg(x), LpvmVal::IntLit(c)) => {
                        psi.add_diff_eq(z, x, -i128::from(*c));
                    }
                    (LpvmVal::IntLit(c), LpvmVal::Reg(y)) => {
                        psi.add_sum_eq(z, y, i128::from(*c));
                    }
                    (LpvmVal::Reg(x), LpvmVal::Reg(y)) => {
                        psi.assign_sub_vars(z, x, y);
                    }
                    _ => {}
                }
                return;
            }
            "div_int" if inputs.len() == 2 && outputs.len() == 1 => {
                let q = &outputs[0].name;
                let (lx, ux) = val_bounds(&inputs[0], psi);
                let (ld, ud) = val_bounds(&inputs[1], psi);

                if lx == Some(0) && ux == Some(0) {
                    psi.add_var_eq(q, 0);
                } else if ld == Some(1) && ud == Some(1) {
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_diff_eq(q, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(q, i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(q, i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if ld == Some(-1) && ud == Some(-1) {
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_sum_eq(q, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(q, -i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(q, -i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if lx.is_some_and(|l| l >= 0) && ld.is_some_and(|l| l >= 1) {
                    psi.add_var_ge(q, 0);
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_diff_le(q, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_le(q, i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_le(q, i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                    if let (Some(u_num), Some(l_den)) = (ux, ld) {
                        if l_den >= 1 {
                            psi.add_var_le(q, u_num / l_den);
                        }
                    }
                }
                return;
            }
            _ => {}
        }

        if let Some(spec) = self.mctx.registry.get(op) {
            for ens in &spec.ensures {
                let inst = subst_rel_atom(ens, &spec.inputs, &spec.outputs, inputs, outputs);
                seed_atom_measure_axioms(psi, &inst);
                psi.add_rel_atom(&inst);
            }
        }
    }

    fn apply_proc_call_post(
        &self,
        callee_idx: usize,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        psi: &mut OctDomain,
    ) {
        let callee_proc = &self.mctx.module.procs[callee_idx];
        let formal_in: Vec<String> = callee_proc.inputs.iter().map(|r| r.name.clone()).collect();
        let formal_out: Vec<String> = callee_proc.outputs.iter().map(|r| r.name.clone()).collect();

        for ens in &callee_proc.contracts.ensures {
            let inst = subst_rel_atom(ens, &formal_in, &formal_out, inputs, outputs);
            seed_atom_measure_axioms(psi, &inst);
            psi.add_rel_atom(&inst);
        }

        if let Some(summary) = self.inferred_summaries.get(&callee_idx) {
            let inst_sum = instantiate_proc_summary(callee_proc, summary, inputs, outputs);
            *psi = psi.meet(&inst_sum);
        }
    }

    fn apply_prim_backward_refinement(
        op: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        err: &mut OctDomain,
    ) {
        if op == "add_int" && inputs.len() == 2 && outputs.len() == 1 {
            let z = &outputs[0].name;
            if let (LpvmVal::Reg(x), LpvmVal::Reg(y)) = (&inputs[0], &inputs[1]) {
                let (lz, uz) = err.var_bounds(z);
                if lz.is_some() && lz == uz {
                    err.add_sum_eq(x, y, lz.unwrap_or(0));
                }
            }
        } else if op == "sub_int" && inputs.len() == 2 && outputs.len() == 1 {
            let z = &outputs[0].name;
            if let (LpvmVal::Reg(x), LpvmVal::Reg(y)) = (&inputs[0], &inputs[1]) {
                let (lz, uz) = err.var_bounds(z);
                if lz.is_some() && lz == uz {
                    err.add_diff_eq(x, y, lz.unwrap_or(0));
                }
            }
        } else if op == "append_bytes" && inputs.len() == 2 && outputs.len() == 1 {
            let len_b1 = format!("len({})", outputs[0].name);
            let (lb1, ub1) = err.var_bounds(&len_b1);
            if let (LpvmVal::Reg(b_in), LpvmVal::Reg(s_in)) = (&inputs[0], &inputs[1]) {
                let len_b0 = format!("len({})", b_in);
                let len_s0 = format!("len({})", s_in);
                if lb1.is_some() || ub1.is_some() {
                    err.add_var_ge(&len_b0, 0);
                    err.add_var_ge(&len_s0, 0);
                }
                if let (Some(l), Some(u)) = (lb1, ub1) {
                    if l == u {
                        err.add_sum_eq(&len_b0, &len_s0, l);
                    } else {
                        err.add_neg_sum_le(&len_b0, &len_s0, -l);
                        err.add_sum_le(&len_b0, &len_s0, u);
                    }
                } else if let Some(l) = lb1 {
                    err.add_neg_sum_le(&len_b0, &len_s0, -l);
                } else if let Some(u) = ub1 {
                    err.add_sum_le(&len_b0, &len_s0, u);
                }
            }
        }
    }

    fn apply_goal_backward_rel(
        &self,
        goal: &LpvmGoal,
        pre_state: &OctDomain,
        err: &mut OctDomain,
    ) {
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                Self::apply_prim_backward_refinement(op, inputs, outputs, err);
                let mut rel = pre_state.clone();
                self.apply_prim_post(op, inputs, outputs, &mut rel);
                *err = err.meet(&rel);
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                let mut rel = pre_state.clone();
                if let Some(&callee_idx) = self.mctx.name_to_idx.get(callee.as_str()) {
                    self.apply_proc_call_post(callee_idx, inputs, outputs, &mut rel);
                } else {
                    Self::apply_prim_backward_refinement(callee, inputs, outputs, err);
                    self.apply_prim_post(callee, inputs, outputs, &mut rel);
                }
                *err = err.meet(&rel);
            }
            _ => {}
        }
    }

    fn format_entry_witness(&self, witness: &BTreeMap<String, i64>) -> String {
        let mut parts = Vec::new();
        for key in &self.entry_targets {
            if let Some(val) = witness.get(key) {
                parts.push(format!("{} = {}", key, val));
            }
        }
        if parts.is_empty() {
            "()".to_string()
        } else {
            parts.join(", ")
        }
    }
}

#[derive(Clone, Debug)]
struct SymbolicDiff {
    pos_var: Option<String>,
    neg_var: Option<String>,
    offset: i128,
}

fn eval_var_expr_symbolic(
    expr: &VarExpr,
    formal_in: &[String],
    actual_in: &[LpvmVal],
) -> SymbolicDiff {
    match expr {
        VarExpr::Term(lt) => {
            let sub = subst_lin_term(lt, formal_in, &[], actual_in, &[]);
            let (pv, off) = OctDomain::normalize_lin_term(&sub);
            SymbolicDiff {
                pos_var: pv,
                neg_var: None,
                offset: off,
            }
        }
        VarExpr::Diff(lhs, rhs) => {
            let sub_l = subst_lin_term(
                &LinTerm::Base(lhs.clone()),
                formal_in,
                &[],
                actual_in,
                &[],
            );
            let sub_r = subst_lin_term(
                &LinTerm::Base(rhs.clone()),
                formal_in,
                &[],
                actual_in,
                &[],
            );
            let (pv, lc) = OctDomain::normalize_lin_term(&sub_l);
            let (nv, rc) = OctDomain::normalize_lin_term(&sub_r);
            SymbolicDiff {
                pos_var: pv,
                neg_var: nv,
                offset: lc - rc,
            }
        }
    }
}

fn diff_variant_fast_proven(
    curr: &SymbolicDiff,
    next: &SymbolicDiff,
    rhs_bound: i128,
    psi: &OctDomain,
) -> bool {
    if psi.is_bot() {
        return true;
    }
    // Check `(X' - X) + (Y - Y') <= rhs_bound` using tight upper bounds in `psi`.
    let ua = term_diff_upper(next.pos_var.as_deref(), curr.pos_var.as_deref(), psi);
    let ub = term_diff_upper(curr.neg_var.as_deref(), next.neg_var.as_deref(), psi);
    if let (Some(a), Some(b)) = (ua, ub) {
        if a + b <= rhs_bound {
            return true;
        }
    }
    // Also check `U(X' - Y') - L(X - Y) <= rhs_bound`.
    let u_next = term_diff_upper(next.pos_var.as_deref(), next.neg_var.as_deref(), psi);
    let l_curr = term_diff_lower(curr.pos_var.as_deref(), curr.neg_var.as_deref(), psi);
    if let (Some(un), Some(lc)) = (u_next, l_curr) {
        if un - lc <= rhs_bound {
            return true;
        }
    }
    false
}

fn term_diff_upper(lhs: Option<&str>, rhs: Option<&str>, psi: &OctDomain) -> Option<i128> {
    match (lhs, rhs) {
        (None, None) => Some(0),
        (Some(u), None) => psi.var_bounds(u).1,
        (None, Some(w)) => psi.var_bounds(w).0.map(|l| -l),
        (Some(u), Some(w)) => psi.diff_bounds(u, w).1,
    }
}

fn term_diff_lower(lhs: Option<&str>, rhs: Option<&str>, psi: &OctDomain) -> Option<i128> {
    match (lhs, rhs) {
        (None, None) => Some(0),
        (Some(u), None) => psi.var_bounds(u).0,
        (None, Some(w)) => psi.var_bounds(w).1.map(|u| -u),
        (Some(u), Some(w)) => psi.diff_bounds(u, w).0,
    }
}

type CubeAtoms = Vec<(CmpOp, Option<String>, i128, Option<String>, i128)>;

fn build_diff_failure_cubes(curr: &SymbolicDiff, next: &SymbolicDiff) -> Vec<CubeAtoms> {
    let dc = curr.offset - next.offset;
    // Negation of `(A <= 0 ∧ B <= dc - 1) ∨ (A <= dc - 1 ∧ B <= 0)`
    // where `A = X' - X` and `B = Y - Y'`:
    // `(A >= 1 ∧ A >= dc) ∨ (B >= 1 ∧ B >= dc) ∨ (A >= 0 ∧ B >= 0 ∧ ...)`.
    let bound_strict = 1i128.max(dc);
    vec![
        vec![(
            CmpOp::Ge,
            next.pos_var.clone(),
            0,
            curr.pos_var.clone(),
            bound_strict,
        )],
        vec![(
            CmpOp::Ge,
            curr.neg_var.clone(),
            0,
            next.neg_var.clone(),
            bound_strict,
        )],
        vec![
            (CmpOp::Ge, next.pos_var.clone(), 0, curr.pos_var.clone(), 0),
            (CmpOp::Ge, curr.neg_var.clone(), 0, next.neg_var.clone(), dc),
        ],
        vec![
            (CmpOp::Ge, next.pos_var.clone(), 0, curr.pos_var.clone(), dc),
            (CmpOp::Ge, curr.neg_var.clone(), 0, next.neg_var.clone(), 0),
        ],
    ]
}

fn eval_symbolic_in_state(sym: &SymbolicDiff, state: &OctDomain) -> i64 {
    let pick = |v: &str| -> i128 {
        let (lo, hi) = state.var_bounds(v);
        match (lo, hi) {
            (Some(l), _) if l > 0 => l,
            (_, Some(u)) if u < 0 => u,
            _ => 0,
        }
    };
    let pv = sym.pos_var.as_deref().map_or(0, pick);
    let nv = sym.neg_var.as_deref().map_or(0, pick);
    (pv - nv + sym.offset).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

fn eval_val_in_state(val: &LpvmVal, state: &OctDomain) -> Option<i64> {
    match val {
        LpvmVal::IntLit(c) => Some(*c),
        LpvmVal::BoolLit(b) => Some(i64::from(*b)),
        LpvmVal::Bytes(_) => None,
        LpvmVal::Reg(r) => {
            let (lo, hi) = state.var_bounds(r);
            match (lo, hi) {
                (Some(l), Some(u)) if l == u => Some(l as i64),
                (Some(l), _) if l > 0 => Some(l as i64),
                (_, Some(u)) if u < 0 => Some(u as i64),
                _ => Some(0),
            }
        }
    }
}

fn format_site_operand_hint(
    lhs: &LpvmVal,
    rhs: &LpvmVal,
    witness: &BTreeMap<String, i64>,
    site_state: &OctDomain,
) -> String {
    let mut notes = Vec::new();
    for operand in [lhs, rhs] {
        if let LpvmVal::Reg(r) = operand {
            if !witness.contains_key(r) {
                if let Some(v) = eval_val_in_state(operand, site_state) {
                    notes.push(format!("{} = {}", r, v));
                }
            }
        }
    }
    if notes.is_empty() {
        String::new()
    } else {
        format!(" (`{}`)", notes.join(", "))
    }
}

fn collect_entry_witness_targets(proc_ir: &LpvmProc, psi_0: &OctDomain) -> Vec<String> {
    let mut targets = Vec::new();
    // 1. Scalar input parameters in declaration order.
    for inp in &proc_ir.inputs {
        if matches!(inp.ty, PlainType::Scalar(ScalarType::Int | ScalarType::Bool)) {
            targets.push(inp.name.clone());
        }
    }
    // 2. Relevant measures on input resource parameters in declaration order.
    let referenced = collect_proc_referenced_measures(proc_ir);
    for inp in &proc_ir.inputs {
        for m in ["len", "depth"] {
            let key = format!("{}({})", m, inp.name);
            if referenced.contains(&key) {
                targets.push(key);
            }
        }
        // Any custom measure mentioned on `inp` in `psi_0`:
        let suffix = format!("({})", inp.name);
        for v in psi_0.vars() {
            if v.ends_with(&suffix) && !targets.contains(v) && referenced.contains(v) {
                targets.push(v.clone());
            }
        }
    }
    targets
}

fn collect_proc_referenced_measures(proc_ir: &LpvmProc) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for atom in proc_ir
        .contracts
        .requires
        .iter()
        .chain(proc_ir.contracts.ensures.iter())
    {
        for lt in [&atom.lhs, &atom.rhs] {
            if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
                if v.contains('(') {
                    set.insert(v);
                }
            }
        }
    }
    if let Some(dec) = &proc_ir.contracts.decreases {
        match dec {
            VarExpr::Term(lt) => {
                if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
                    if v.contains('(') {
                        set.insert(v);
                    }
                }
            }
            VarExpr::Diff(a, b) => {
                for p in [a, b] {
                    if let (Some(v), _) = OctDomain::normalize_pos_term(p) {
                        if v.contains('(') {
                            set.insert(v);
                        }
                    }
                }
            }
        }
    }
    collect_body_measure_uses(&proc_ir.body, &mut set);
    set
}

fn collect_body_measure_uses(body: &LpvmBody, set: &mut BTreeSet<String>) {
    for g in &body.goals {
        match g {
            LpvmGoal::PrimOp { op, inputs, .. } | LpvmGoal::Call { callee: op, inputs, .. } => {
                match op.as_str() {
                    "len_buf" | "len_list" | "get_buf" | "set_buf" | "append_int"
                    | "unpack_cons" | "len_bytes" | "get_byte" | "freeze_buf" => {
                        if let Some(LpvmVal::Reg(r)) = inputs.first() {
                            set.insert(format!("len({})", r));
                        }
                    }
                    "eq_bytes" | "append_bytes" => {
                        for idx in [0usize, 1usize] {
                            if let Some(LpvmVal::Reg(r)) = inputs.get(idx) {
                                set.insert(format!("len({})", r));
                            }
                        }
                    }
                    "const_int" | "const_bool" | "const_bytes" | "copy_int" | "copy_bool"
                    | "mov" | "add_int" | "sub_int" | "mul_int" | "div_int" | "alloc_buf"
                    | "close_handle" | "touch_handle" => {}
                    _ if !inputs.is_empty() => {
                        // Calls to procedures may inspect `len` or `depth` on resource arguments.
                        for inp in inputs {
                            if let LpvmVal::Reg(r) = inp {
                                set.insert(format!("len({})", r));
                                set.insert(format!("depth({})", r));
                            }
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        collect_body_measure_uses(on_true, set);
        collect_body_measure_uses(on_false, set);
    }
}

fn seed_reg_axioms(oct: &mut OctDomain, reg: &TypedReg) {
    match &reg.ty {
        PlainType::Scalar(ScalarType::Bool) => {
            oct.add_var_ge(&reg.name, 0);
            oct.add_var_le(&reg.name, 1);
        }
        PlainType::Scalar(ScalarType::Int) => {
            oct.ensure_var(&reg.name);
        }
        PlainType::Resource(rname) => {
            if rname == "Buf" || rname == "List" || rname.starts_with("List(") {
                oct.add_var_ge(&format!("len({})", reg.name), 0);
            } else if rname == "ZipNth" || rname.starts_with("Zip") {
                oct.add_var_ge(&format!("depth({})", reg.name), 0);
            }
        }
        PlainType::Shared(inner) => {
            if matches!(inner.as_ref(), PlainType::Resource(rname) if rname == "Bytes") {
                oct.add_var_ge(&format!("len({})", reg.name), 0);
            }
        }
        _ => {}
    }
}

fn seed_atom_measure_axioms(oct: &mut OctDomain, atom: &RelAtom) {
    for lt in [&atom.lhs, &atom.rhs] {
        if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
            if v.contains('(') {
                oct.add_var_ge(&v, 0);
            }
        }
    }
}

fn seed_input_measures_from_atom(oct: &mut OctDomain, atom: &RelAtom, inputs: &[TypedReg]) {
    let input_names: BTreeSet<&str> = inputs.iter().map(|r| r.name.as_str()).collect();
    for lt in [&atom.lhs, &atom.rhs] {
        match lt {
            LinTerm::Base(PosTerm::Measure { measure, reg })
            | LinTerm::MeasureOffset { measure, reg, .. }
                if input_names.contains(reg.as_str()) =>
            {
                oct.add_var_ge(&format!("{}({})", measure, reg), 0);
            }
            _ => {}
        }
    }
}

fn seed_var_expr_measure_axioms(oct: &mut OctDomain, expr: &VarExpr) {
    match expr {
        VarExpr::Term(lt) => {
            if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
                if v.contains('(') {
                    oct.add_var_ge(&v, 0);
                }
            }
        }
        VarExpr::Diff(a, b) => {
            for p in [a, b] {
                if let (Some(v), _) = OctDomain::normalize_pos_term(p) {
                    if v.contains('(') {
                        oct.add_var_ge(&v, 0);
                    }
                }
            }
        }
    }
}

fn val_to_norm(val: &LpvmVal) -> (Option<String>, i128) {
    match val {
        LpvmVal::Reg(r) => (Some(r.clone()), 0),
        LpvmVal::IntLit(c) => (None, i128::from(*c)),
        LpvmVal::BoolLit(b) => (None, i128::from(*b)),
        LpvmVal::Bytes(_) => (None, 0),
    }
}

fn val_bounds(val: &LpvmVal, psi: &OctDomain) -> (Option<i128>, Option<i128>) {
    match val {
        LpvmVal::IntLit(c) => (Some(i128::from(*c)), Some(i128::from(*c))),
        LpvmVal::BoolLit(b) => (Some(i128::from(*b)), Some(i128::from(*b))),
        LpvmVal::Bytes(_) => (None, None),
        LpvmVal::Reg(r) => psi.var_bounds(r),
    }
}

fn subst_rel_atom(
    atom: &RelAtom,
    formal_in: &[String],
    formal_out: &[String],
    actual_in: &[LpvmVal],
    actual_out: &[TypedReg],
) -> RelAtom {
    RelAtom {
        op: atom.op,
        lhs: subst_lin_term(&atom.lhs, formal_in, formal_out, actual_in, actual_out),
        rhs: subst_lin_term(&atom.rhs, formal_in, formal_out, actual_in, actual_out),
    }
}

fn subst_lin_term(
    term: &LinTerm,
    formal_in: &[String],
    formal_out: &[String],
    actual_in: &[LpvmVal],
    actual_out: &[TypedReg],
) -> LinTerm {
    let map_var = |name: &str, offset: i64| -> LinTerm {
        if let Some(idx) = formal_in.iter().position(|f| f == name) {
            if let Some(act) = actual_in.get(idx) {
                return match act {
                    LpvmVal::Reg(r) => make_var_lin(r.clone(), offset),
                    LpvmVal::IntLit(c) => LinTerm::Base(PosTerm::Const(c.saturating_add(offset))),
                    LpvmVal::BoolLit(b) => {
                        LinTerm::Base(PosTerm::Const(i64::from(*b).saturating_add(offset)))
                    }
                    LpvmVal::Bytes(_) => make_var_lin(name.to_string(), offset),
                };
            }
        }
        if let Some(idx) = formal_out.iter().position(|f| f == name) {
            if let Some(out) = actual_out.get(idx) {
                return make_var_lin(out.name.clone(), offset);
            }
        }
        make_var_lin(name.to_string(), offset)
    };

    let map_meas = |measure: &str, reg: &str, offset: i64| -> LinTerm {
        if let Some(idx) = formal_in.iter().position(|f| f == reg) {
            if let Some(act) = actual_in.get(idx) {
                match act {
                    LpvmVal::Reg(r) => {
                        return make_meas_lin(measure.to_string(), r.clone(), offset);
                    }
                    LpvmVal::Bytes(lit) if measure == "len" => {
                        let k = i64::try_from(lit.len()).unwrap_or(i64::MAX);
                        return LinTerm::Base(PosTerm::Const(k.saturating_add(offset)));
                    }
                    _ => {}
                }
            }
        } else if let Some(idx) = formal_out.iter().position(|f| f == reg) {
            if let Some(out) = actual_out.get(idx) {
                return make_meas_lin(measure.to_string(), out.name.clone(), offset);
            }
        }
        make_meas_lin(measure.to_string(), reg.to_string(), offset)
    };

    match term {
        LinTerm::Base(PosTerm::Const(c)) => LinTerm::Base(PosTerm::Const(*c)),
        LinTerm::Base(PosTerm::Var(v)) => map_var(v, 0),
        LinTerm::Base(PosTerm::Measure { measure, reg }) => map_meas(measure, reg, 0),
        LinTerm::VarOffset { reg, offset } => map_var(reg, *offset),
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => map_meas(measure, reg, *offset),
    }
}

fn make_var_lin(reg: String, offset: i64) -> LinTerm {
    if offset == 0 {
        LinTerm::Base(PosTerm::Var(reg))
    } else {
        LinTerm::VarOffset { reg, offset }
    }
}

fn make_meas_lin(measure: String, reg: String, offset: i64) -> LinTerm {
    if offset == 0 {
        LinTerm::Base(PosTerm::Measure { measure, reg })
    } else {
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        }
    }
}

fn fmt_atom_infix(atom: &RelAtom) -> String {
    let mut out = String::new();
    let _ = write!(out, "{} {} {}", atom.lhs, atom.op, atom.rhs);
    out
}

fn project_proc_summary(proc_ir: &LpvmProc, mut leaf_join: OctDomain) -> OctDomain {
    if leaf_join.is_bot() {
        return leaf_join;
    }
    let mut keep = BTreeSet::new();
    let io_names: BTreeSet<&str> = proc_ir
        .inputs
        .iter()
        .chain(proc_ir.outputs.iter())
        .map(|r| r.name.as_str())
        .collect();

    for v in leaf_join.vars() {
        if io_names.contains(v.as_str()) {
            keep.insert(v.clone());
        } else if let Some(open) = v.find('(') {
            if v.ends_with(')') {
                let inner = &v[open + 1..v.len() - 1];
                if io_names.contains(inner) {
                    keep.insert(v.clone());
                }
            }
        }
    }
    leaf_join.retain_vars(&keep);
    leaf_join
}

fn instantiate_proc_summary(
    callee_proc: &LpvmProc,
    summary: &OctDomain,
    actual_in: &[LpvmVal],
    actual_out: &[TypedReg],
) -> OctDomain {
    if summary.is_bot() {
        return OctDomain::bot();
    }
    let mut inst = summary.clone();
    let mut rename_map = BTreeMap::new();

    for (formal, actual) in callee_proc.inputs.iter().zip(actual_in.iter()) {
        match actual {
            LpvmVal::IntLit(c) => {
                inst.add_var_eq(&formal.name, i128::from(*c));
                inst.forget_var(&formal.name);
            }
            LpvmVal::BoolLit(b) => {
                inst.add_var_eq(&formal.name, i128::from(*b));
                inst.forget_var(&formal.name);
            }
            LpvmVal::Bytes(lit) => {
                let len_formal = format!("len({})", formal.name);
                let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                inst.add_var_eq(&len_formal, k);
                inst.forget_var(&len_formal);
                inst.forget_var(&formal.name);
            }
            LpvmVal::Reg(act_reg) => {
                rename_reg_and_measures(&inst, &formal.name, act_reg, &mut rename_map);
            }
        }
    }

    for (formal, actual) in callee_proc.outputs.iter().zip(actual_out.iter()) {
        rename_reg_and_measures(&inst, &formal.name, &actual.name, &mut rename_map);
    }

    inst.rename_vars(&rename_map);
    inst
}

fn rename_reg_and_measures(
    oct: &OctDomain,
    from: &str,
    to: &str,
    rename_map: &mut BTreeMap<String, String>,
) {
    rename_map.insert(from.to_string(), to.to_string());
    let suffix = format!("({})", from);
    for v in oct.vars() {
        if let Some(prefix) = v.strip_suffix(&suffix) {
            rename_map.insert(v.clone(), format!("{}({})", prefix, to));
        }
    }
}
