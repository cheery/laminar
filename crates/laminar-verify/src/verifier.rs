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
/// Diagnostic code: unverified or missing superdense zero-delay microstep `decreases` variant (`T03`).
pub const ERR_ZENO_MICROSTEP: &str = "E-VERIFY-ZENO-MICROSTEP";
/// Diagnostic code: unproven fixed-width signed 64-bit `Int` arithmetic range or
/// `i64::MIN / -1` (`i64::MIN % -1`) obligation (`specs/011-fixed-width-overflow.md`).
pub const ERR_INT_OVERFLOW: &str = "E-VERIFY-INT-OVERFLOW";

const MIN_I64: i128 = i64::MIN as i128;
const MAX_I64: i128 = i64::MAX as i128;
const OCT_SAFE_BOUND: i128 = (i128::MAX / 4) / 4;
const ISQRT_MAX_I64_PLUS_1: i128 = 3_037_000_500;
const OVERFLOW_BLIND_SPOT: &str = "Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.";

/// Exact structural coordinate of an `LpvmGoal` in a post-DCE `LpvmModule`:
/// `(proc_name, switch_branch_path, goal_index)` (`specs/011-fixed-width-overflow.md` §3.1).
pub type GoalCoord = (String, Vec<bool>, usize);

/// Ordered set of post-DCE `ArithOp` goal coordinates statically proven free of
/// 64-bit signed integer overflow (`[-2^63, 2^63 - 1]`, plus `rhs != 0` and
/// `!(lhs == i64::MIN && rhs == -1)` for `div_int` and `mod_int`).
pub type OverflowSafeSet = BTreeSet<GoalCoord>;

/// Pre-DCE internal key `(proc_name, switch_branch_path, output_reg_name)` projected
/// onto post-DCE [`GoalCoord`] indices after assertion erasure and DCE.
pub(crate) type PreDceSafeSet = BTreeSet<(String, Vec<bool>, String)>;

/// Policy governing Stage-4/5 `Oct_≠` fixed-width 64-bit signed integer overflow
/// verification (`specs/011-fixed-width-overflow.md` §1, discharging `OQ-003-2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OverflowPolicy {
    /// Default policy: verifies safety, contracts, and termination over mathematical
    /// integers `ℤ` without emitting `E-VERIFY-INT-OVERFLOW` rejections (keeping all
    /// `specs/003`–`specs/010` contracts green), while still computing `OverflowSafeSet`
    /// for native backend guard elision.
    #[default]
    AllowMathematical,
    /// Strict 64-bit machine-integer policy: seeds `i64` range axioms on entry scalars
    /// and structural measures and requires `Oct_≠` to discharge fixed-width `I64`
    /// bounds on every reachable arithmetic goal (`E-VERIFY-INT-OVERFLOW`).
    StrictI64,
}

/// Configuration controlling Stage-1 `Oct_≠` verification in `laminar-verify`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct VerifyConfig {
    pub overflow_policy: OverflowPolicy,
}

impl VerifyConfig {
    /// Default verification configuration (`OverflowPolicy::AllowMathematical`).
    pub const fn new() -> Self {
        Self {
            overflow_policy: OverflowPolicy::AllowMathematical,
        }
    }

    /// Strict fixed-width `i64` verification configuration (`OverflowPolicy::StrictI64`).
    pub const fn strict_i64() -> Self {
        Self {
            overflow_policy: OverflowPolicy::StrictI64,
        }
    }

    /// Builder setter overriding [`VerifyConfig::overflow_policy`].
    pub const fn with_overflow_policy(mut self, policy: OverflowPolicy) -> Self {
        self.overflow_policy = policy;
        self
    }
}

/// Verification metadata returned by config-aware entry points
/// (`specs/011-fixed-width-overflow.md` §3.3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VerifyReport {
    pub overflow_policy: OverflowPolicy,
    pub overflow_safe: OverflowSafeSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArithOp {
    Add,
    Sub,
    Mul,
    Neg,
    Div,
    Mod,
}

impl ArithOp {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "add_int" => Some(Self::Add),
            "sub_int" => Some(Self::Sub),
            "mul_int" => Some(Self::Mul),
            "neg_int" => Some(Self::Neg),
            "div_int" => Some(Self::Div),
            "mod_int" => Some(Self::Mod),
            _ => None,
        }
    }

    const fn expected_input_arity(self) -> usize {
        match self {
            Self::Neg => 1,
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Mod => 2,
        }
    }
}

fn classify_arith_parts<'a>(
    op: &'a str,
    inputs: &'a [LpvmVal],
    outputs: &'a [TypedReg],
) -> Option<(ArithOp, &'a str, &'a [LpvmVal], &'a TypedReg)> {
    let arith = ArithOp::from_name(op)?;
    if inputs.len() == arith.expected_input_arity()
        && outputs.len() == 1
        && outputs[0].ty == PlainType::int()
    {
        Some((arith, op, inputs, &outputs[0]))
    } else {
        None
    }
}

fn classify_arith_goal<'a>(
    goal: &'a LpvmGoal,
    user_procs: &BTreeMap<&str, usize>,
) -> Option<(ArithOp, &'a str, &'a [LpvmVal], &'a TypedReg)> {
    match goal {
        LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } => classify_arith_parts(op, inputs, outputs),
        LpvmGoal::Call {
            callee,
            inputs,
            outputs,
        } => {
            if user_procs.contains_key(callee.as_str()) {
                return None;
            }
            classify_arith_parts(callee, inputs, outputs)
        }
        _ => None,
    }
}

/// Projects a pre-DCE `(proc_name, switch_branch_path, output_reg_name)` safe set onto
/// exact post-DCE `(proc_name, switch_branch_path, goal_index)` coordinates in `module`
/// (`specs/011-fixed-width-overflow.md` §3.2).
pub(crate) fn project_overflow_safe_set(
    module: &LpvmModule,
    pre_dce_safe: &PreDceSafeSet,
) -> OverflowSafeSet {
    let user_procs: BTreeMap<&str, usize> = module
        .procs
        .iter()
        .enumerate()
        .map(|(idx, p)| (p.name.as_str(), idx))
        .collect();
    let mut safe = OverflowSafeSet::new();
    let mut branch_path = Vec::new();
    for proc_ir in &module.procs {
        branch_path.clear();
        project_body_overflow_safe(
            &proc_ir.name,
            &proc_ir.body,
            &user_procs,
            pre_dce_safe,
            &mut branch_path,
            &mut safe,
        );
    }
    safe
}

fn project_body_overflow_safe(
    proc_name: &str,
    body: &LpvmBody,
    user_procs: &BTreeMap<&str, usize>,
    pre_dce_safe: &PreDceSafeSet,
    branch_path: &mut Vec<bool>,
    out_safe: &mut OverflowSafeSet,
) {
    for (goal_idx, goal) in body.goals.iter().enumerate() {
        if let Some((_, _, _, out_reg)) = classify_arith_goal(goal, user_procs) {
            let key = (
                proc_name.to_string(),
                branch_path.clone(),
                out_reg.name.clone(),
            );
            if pre_dce_safe.contains(&key) {
                out_safe.insert((proc_name.to_string(), branch_path.clone(), goal_idx));
            }
        }
    }
    if let LpvmEnd::SwitchCmp {
        on_true, on_false, ..
    } = &body.end
    {
        branch_path.push(true);
        project_body_overflow_safe(
            proc_name,
            on_true,
            user_procs,
            pre_dce_safe,
            branch_path,
            out_safe,
        );
        branch_path.pop();
        branch_path.push(false);
        project_body_overflow_safe(
            proc_name,
            on_false,
            user_procs,
            pre_dce_safe,
            branch_path,
            out_safe,
        );
        branch_path.pop();
    }
}

/// Verification specification for a zero-delay microstep SCC `_zeno_step` procedure
/// (`specs/010-reactor-zeno-bounds.md` §4.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZenoSpec {
    /// Verification-only procedure name in `LpvmModule` (e.g. `"_zeno_step_RetryWorker"`).
    pub proc_name: String,
    /// Reactor/component display name (e.g. `"RetryWorker"`).
    pub reactor_name: String,
    /// Source span of the `decreases` clause (or reactor header).
    pub span: laminar_core::Span,
    /// Entry variant `V(S_0)` over `_zeno_step` head inputs (`attempts_0`, `len(queue_buf_0)`).
    pub variant_in: VarExpr,
    /// Exit variant `V(S_out)` over `_zeno_step` head outputs (`attempts_out`, `len(queue_buf_out)`).
    pub variant_out: VarExpr,
    /// Scalar register indicating `>= 1` `C*` trigger fired (`zeno_fired == 1`).
    pub fired_reg: String,
    /// Scalar register indicating `>= 1` `C*` zero-delay schedule ran (`zeno_cont == 1`).
    pub cont_reg: String,
    /// Formatted cycle description for diagnostics (e.g. "`RetryWorker.step` -> `retry` -> `RetryWorker.step`").
    pub cycle_desc: String,
}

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
            name: "mul_int".into(),
            inputs: vec!["x_0".into(), "y_0".into()],
            outputs: vec!["z_0".into()],
            requires: vec![],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "neg_int".into(),
            inputs: vec!["x_0".into()],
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
        self.register(PrimSpec {
            name: "mod_int".into(),
            inputs: vec!["x_0".into(), "d_0".into()],
            outputs: vec!["r_0".into()],
            requires: vec![atom(CmpOp::Ne, var("d_0"), cst(0))],
            ensures: vec![],
            effect_class: PrimEffectClass::Pure,
        });
        for wrap_op in [
            "wrapping_add_i64",
            "wrapping_sub_i64",
            "wrapping_mul_i64",
            "bitand_i64",
            "bitor_i64",
            "bitxor_i64",
            "shl_i64",
            "lshr_i64",
            "rotr_i64",
        ] {
            self.register(PrimSpec {
                name: wrap_op.into(),
                inputs: vec!["x_0".into(), "y_0".into()],
                outputs: vec!["z_0".into()],
                requires: vec![],
                ensures: vec![
                    atom(CmpOp::Le, cst(i64::MIN), var("z_0")),
                    atom(CmpOp::Le, var("z_0"), cst(i64::MAX)),
                ],
                effect_class: PrimEffectClass::Pure,
            });
        }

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
            name: "slice_bytes".into(),
            inputs: vec!["s_0".into(), "off_0".into(), "n_0".into()],
            outputs: vec!["out_0".into()],
            requires: vec![
                atom(CmpOp::Le, cst(0), var("off_0")),
                atom(CmpOp::Le, cst(0), var("n_0")),
            ],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "out_0"), var("n_0")),
                atom(CmpOp::Le, cst(0), meas("len", "out_0")),
                atom(CmpOp::Le, cst(0), meas("len", "s_0")),
                atom(CmpOp::Le, meas("len", "out_0"), meas("len", "s_0")),
            ],
            effect_class: PrimEffectClass::Pure,
        });
        self.register(PrimSpec {
            name: "compact_bytes".into(),
            inputs: vec!["s_0".into()],
            outputs: vec!["out_0".into()],
            requires: vec![],
            ensures: vec![
                atom(CmpOp::Eq, meas("len", "out_0"), meas("len", "s_0")),
                atom(CmpOp::Le, cst(0), meas("len", "s_0")),
                atom(CmpOp::Le, cst(0), meas("len", "out_0")),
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
/// `module` using a custom [`PrimRegistry`] under default
/// [`OverflowPolicy::AllowMathematical`].
pub fn verify_module_with_registry(
    module: &LpvmModule,
    registry: &PrimRegistry,
) -> Result<(), Vec<Diagnostic>> {
    verify_module_with_config(module, registry, &VerifyConfig::new()).map(|_| ())
}

/// Stage 1: Verifies safety, contracts, termination, and fixed-width `i64`
/// overflow obligations according to `config`, returning a [`VerifyReport`]
/// whose [`VerifyReport::overflow_safe`] coordinates index directly into `module`
/// (`specs/011-fixed-width-overflow.md` §1.2 & §3).
pub fn verify_module_with_config(
    module: &LpvmModule,
    registry: &PrimRegistry,
    config: &VerifyConfig,
) -> Result<VerifyReport, Vec<Diagnostic>> {
    let pre_dce_safe = verify_module_collect_pre_dce(module, registry, config)?;
    let overflow_safe = project_overflow_safe_set(module, &pre_dce_safe);
    Ok(VerifyReport {
        overflow_policy: config.overflow_policy,
        overflow_safe,
    })
}

/// Runs Stage-1 `Oct_≠` verification under `config` and returns the pre-DCE
/// `(proc_name, switch_branch_path, output_reg_name)` overflow-safe set so
/// callers running Stage 2/3 DCE can project it onto the post-DCE `LpvmModule`.
pub(crate) fn verify_module_collect_pre_dce(
    module: &LpvmModule,
    registry: &PrimRegistry,
    config: &VerifyConfig,
) -> Result<PreDceSafeSet, Vec<Diagnostic>> {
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

    let ctx_base = ModuleVerifyCtx {
        module,
        registry,
        name_to_idx: &name_to_idx,
        scc_of_proc: &scc_of_proc,
        sccs: &sccs,
    };

    let mut pre_dce_safe = PreDceSafeSet::new();

    match config.overflow_policy {
        OverflowPolicy::StrictI64 => {
            let strict_mode = VerifyPassMode::STRICT_I64;
            let strict_kleene = VerifyPassMode::STRICT_I64_KLEENE;
            let mut inferred_summaries: BTreeMap<usize, OctDomain> = BTreeMap::new();
            let mut diagnostics = Vec::new();

            for scc in &sccs {
                if !scc.is_recursive {
                    let p_idx = scc.members[0];
                    let proc_ir = &module.procs[p_idx];
                    let mut proc_diags = Vec::new();
                    let leaf_join = verify_or_summarize_proc(
                        &ctx_base,
                        p_idx,
                        &inferred_summaries,
                        strict_mode,
                        None,
                        Some(&mut pre_dce_safe),
                        &mut proc_diags,
                    );
                    inferred_summaries.insert(p_idx, project_proc_summary(proc_ir, leaf_join));
                    diagnostics.extend(proc_diags);
                } else {
                    compute_kleene_scc_summary(
                        &ctx_base,
                        scc,
                        strict_kleene,
                        &mut inferred_summaries,
                    );
                    for &p_idx in &scc.members {
                        let mut proc_diags = Vec::new();
                        let _ = verify_or_summarize_proc(
                            &ctx_base,
                            p_idx,
                            &inferred_summaries,
                            strict_mode,
                            None,
                            Some(&mut pre_dce_safe),
                            &mut proc_diags,
                        );
                        diagnostics.extend(proc_diags);
                    }
                }
            }

            if diagnostics.is_empty() {
                Ok(pre_dce_safe)
            } else {
                Err(diagnostics)
            }
        }
        OverflowPolicy::AllowMathematical => {
            // Pass 1A: Mathematical `ℤ` safety, contract, and termination verification.
            let math_mode = VerifyPassMode::ALLOW_MATH_VERIFY;
            let math_kleene = VerifyPassMode::ALLOW_MATH_KLEENE;
            let mut inferred_summaries: BTreeMap<usize, OctDomain> = BTreeMap::new();
            let mut diagnostics = Vec::new();

            for scc in &sccs {
                if !scc.is_recursive {
                    let p_idx = scc.members[0];
                    let proc_ir = &module.procs[p_idx];
                    let mut proc_diags = Vec::new();
                    let leaf_join = verify_or_summarize_proc(
                        &ctx_base,
                        p_idx,
                        &inferred_summaries,
                        math_mode,
                        None,
                        None,
                        &mut proc_diags,
                    );
                    inferred_summaries.insert(p_idx, project_proc_summary(proc_ir, leaf_join));
                    diagnostics.extend(proc_diags);
                } else {
                    compute_kleene_scc_summary(
                        &ctx_base,
                        scc,
                        math_kleene,
                        &mut inferred_summaries,
                    );
                    for &p_idx in &scc.members {
                        let mut proc_diags = Vec::new();
                        let _ = verify_or_summarize_proc(
                            &ctx_base,
                            p_idx,
                            &inferred_summaries,
                            math_mode,
                            None,
                            None,
                            &mut proc_diags,
                        );
                        diagnostics.extend(proc_diags);
                    }
                }
            }

            if !diagnostics.is_empty() {
                return Err(diagnostics);
            }

            // Pass 1B: Machine-width `OverflowSafeSet` classification sweep with
            // `emit_diagnostics = false` and sound runtime-trap post-clamping.
            let classify_mode = VerifyPassMode::ALLOW_MATH_CLASSIFY;
            let mut machine_summaries: BTreeMap<usize, OctDomain> = BTreeMap::new();
            for scc in &sccs {
                if !scc.is_recursive {
                    let p_idx = scc.members[0];
                    let proc_ir = &module.procs[p_idx];
                    let mut dummy_diags = Vec::new();
                    let leaf_join = verify_or_summarize_proc(
                        &ctx_base,
                        p_idx,
                        &machine_summaries,
                        classify_mode,
                        None,
                        Some(&mut pre_dce_safe),
                        &mut dummy_diags,
                    );
                    machine_summaries.insert(p_idx, project_proc_summary(proc_ir, leaf_join));
                } else {
                    compute_kleene_scc_summary(
                        &ctx_base,
                        scc,
                        classify_mode,
                        &mut machine_summaries,
                    );
                    for &p_idx in &scc.members {
                        let mut dummy_diags = Vec::new();
                        let _ = verify_or_summarize_proc(
                            &ctx_base,
                            p_idx,
                            &machine_summaries,
                            classify_mode,
                            None,
                            Some(&mut pre_dce_safe),
                            &mut dummy_diags,
                        );
                    }
                }
            }

            Ok(pre_dce_safe)
        }
    }
}

/// Stage 1 Zeno Microstep Verification (`specs/010-reactor-zeno-bounds.md` §4.3):
/// verifies `(Zeno-Bounded)`, `(Zeno-Strict)`, and `(Zeno-NonIncrease)` over every
/// specialized `_zeno_step_*` procedure listed in `zeno_specs`.
pub fn verify_zeno_specs(
    module: &LpvmModule,
    zeno_specs: &[ZenoSpec],
    registry: &PrimRegistry,
) -> Result<(), Vec<Diagnostic>> {
    if zeno_specs.is_empty() {
        return Ok(());
    }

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

    let ctx_base = ModuleVerifyCtx {
        module,
        registry,
        name_to_idx: &name_to_idx,
        scc_of_proc: &scc_of_proc,
        sccs: &sccs,
    };
    let zeno_names: BTreeSet<&str> = zeno_specs.iter().map(|z| z.proc_name.as_str()).collect();
    let mut inferred_summaries: BTreeMap<usize, OctDomain> = BTreeMap::new();
    let summary_mode = VerifyPassMode::ALLOW_MATH_KLEENE;

    // Compute bottom-up `Oct_≠` summaries for helper procedures before checking `_zeno_step_*`.
    for scc in &sccs {
        if !scc.is_recursive {
            let p_idx = scc.members[0];
            let proc_ir = &module.procs[p_idx];
            if zeno_names.contains(proc_ir.name.as_str()) {
                continue;
            }
            let mut dummy_diags = Vec::new();
            let leaf_join = verify_or_summarize_proc(
                &ctx_base,
                p_idx,
                &inferred_summaries,
                summary_mode,
                None,
                None,
                &mut dummy_diags,
            );
            inferred_summaries.insert(p_idx, project_proc_summary(proc_ir, leaf_join));
        } else {
            compute_kleene_scc_summary(&ctx_base, scc, summary_mode, &mut inferred_summaries);
        }
    }

    let mut diagnostics = Vec::new();
    for zeno in zeno_specs {
        let Some(&p_idx) = name_to_idx.get(zeno.proc_name.as_str()) else {
            diagnostics.push(
                Diagnostic::new(
                    ERR_ZENO_MICROSTEP,
                    zeno.span.clone(),
                    format!(
                        "Missing specialized Zeno step procedure `{}` for reactor `{}` (`{}`).",
                        zeno.proc_name, zeno.reactor_name, zeno.cycle_desc
                    ),
                )
                .with_repairs([
                    format!(
                        "Add a valid `decreases` state ranking variant on `{}`",
                        zeno.reactor_name
                    ),
                    "or set `min_delay: 1` / `min_spacing: 1` on the cyclic logical action"
                        .to_string(),
                ])
                .with_blind_spot(
                    "Verifies unit-coefficient `Oct_≠` state variants at fixed metric timestamp `t`.",
                ),
            );
            continue;
        };
        let mut zeno_diags = Vec::new();
        let _ = verify_or_summarize_proc(
            &ctx_base,
            p_idx,
            &inferred_summaries,
            summary_mode,
            Some(zeno),
            None,
            &mut zeno_diags,
        );
        diagnostics.extend(zeno_diags);
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

fn compute_kleene_scc_summary(
    ctx_base: &ModuleVerifyCtx<'_>,
    scc: &CallScc,
    mode: VerifyPassMode,
    inferred_summaries: &mut BTreeMap<usize, OctDomain>,
) {
    let needs_kleene = scc
        .members
        .iter()
        .any(|&idx| ctx_base.module.procs[idx].contracts.ensures.is_empty());
    if !needs_kleene {
        return;
    }
    for &p_idx in &scc.members {
        if ctx_base.module.procs[p_idx].contracts.ensures.is_empty() {
            inferred_summaries.insert(p_idx, OctDomain::bot());
        }
    }
    for iter in 0..6 {
        let mut any_changed = false;
        for &p_idx in &scc.members {
            let proc_ir = &ctx_base.module.procs[p_idx];
            if !proc_ir.contracts.ensures.is_empty() {
                continue;
            }
            let mut dummy_diags = Vec::new();
            let raw = verify_or_summarize_proc(
                ctx_base,
                p_idx,
                inferred_summaries,
                mode,
                None,
                None,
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

#[derive(Clone, Copy, Debug)]
struct VerifyPassMode {
    emit_diagnostics: bool,
    machine_width: bool,
    emit_overflow_diagnostics: bool,
    clamp_arith_on_fail: bool,
}

impl VerifyPassMode {
    const ALLOW_MATH_VERIFY: Self = Self {
        emit_diagnostics: true,
        machine_width: false,
        emit_overflow_diagnostics: false,
        clamp_arith_on_fail: false,
    };
    const ALLOW_MATH_KLEENE: Self = Self {
        emit_diagnostics: false,
        machine_width: false,
        emit_overflow_diagnostics: false,
        clamp_arith_on_fail: false,
    };
    const ALLOW_MATH_CLASSIFY: Self = Self {
        emit_diagnostics: false,
        machine_width: true,
        emit_overflow_diagnostics: false,
        clamp_arith_on_fail: true,
    };
    const STRICT_I64: Self = Self {
        emit_diagnostics: true,
        machine_width: true,
        emit_overflow_diagnostics: true,
        clamp_arith_on_fail: false,
    };
    const STRICT_I64_KLEENE: Self = Self {
        emit_diagnostics: false,
        machine_width: true,
        emit_overflow_diagnostics: false,
        clamp_arith_on_fail: false,
    };
}

#[derive(Clone, Copy, Debug)]
struct NormCmp<'a> {
    op: CmpOp,
    lhs_var: Option<&'a str>,
    lhs_c: i128,
    rhs_var: Option<&'a str>,
    rhs_c: i128,
}

impl<'a> NormCmp<'a> {
    const fn new(
        op: CmpOp,
        lhs_var: Option<&'a str>,
        lhs_c: i128,
        rhs_var: Option<&'a str>,
        rhs_c: i128,
    ) -> Self {
        Self {
            op,
            lhs_var,
            lhs_c,
            rhs_var,
            rhs_c,
        }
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
enum LinDef {
    Add(LpvmVal, LpvmVal),
    Sub(LpvmVal, LpvmVal),
    Copy(LpvmVal),
}

#[derive(Clone, Debug)]
struct EqBytesWitness {
    eq_reg: String,
    lhs: LpvmVal,
    rhs: LpvmVal,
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
        eq_witnesses: Vec<EqBytesWitness>,
    },
    Goal {
        pre_state: OctDomain,
        goal: LpvmGoal,
    },
}

fn verify_or_summarize_proc(
    ctx: &ModuleVerifyCtx<'_>,
    proc_idx: usize,
    inferred_summaries: &BTreeMap<usize, OctDomain>,
    mode: VerifyPassMode,
    zeno_spec: Option<&ZenoSpec>,
    overflow_safe_out: Option<&mut PreDceSafeSet>,
    diagnostics: &mut Vec<Diagnostic>,
) -> OctDomain {
    let proc_ir = &ctx.module.procs[proc_idx];
    let scc_idx = ctx.scc_of_proc[proc_idx];
    let is_recursive_scc = ctx.sccs[scc_idx].is_recursive;

    // Seed entry state `ψ_0 = ⟦requires_p⟧ ⊓ MeasureAxioms(v_in*)`.
    let mut psi_0 = OctDomain::top();
    for inp in &proc_ir.inputs {
        seed_reg_axioms(&mut psi_0, inp, mode.machine_width);
    }
    for req in &proc_ir.contracts.requires {
        seed_atom_measure_axioms(&mut psi_0, req, mode.machine_width);
        psi_0.add_rel_atom(req);
    }
    for ens in &proc_ir.contracts.ensures {
        seed_input_measures_from_atom(&mut psi_0, ens, &proc_ir.inputs, mode.machine_width);
    }
    if let Some(dec) = &proc_ir.contracts.decreases {
        seed_var_expr_measure_axioms(&mut psi_0, dec, mode.machine_width);
    }
    if let Some(zeno) = zeno_spec {
        seed_var_expr_measure_axioms(&mut psi_0, &zeno.variant_in, mode.machine_width);
        ensure_var_expr_vars(&mut psi_0, &zeno.variant_in);
    }

    // Check if recursive SCC procedure has no recursive call vs missing `decreases`:
    // if a procedure is in a recursive SCC without `decreases` and has no self/mutual call
    // reached (e.g., unreachable branch), still check at recursive call sites (and if never
    // reached on non-bot paths, enforce declaration on recursive SCCs).
    if mode.emit_diagnostics && is_recursive_scc && proc_ir.contracts.decreases.is_none() {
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

    let mut entry_targets = collect_entry_witness_targets(proc_ir, &psi_0);
    if let Some(zeno) = zeno_spec {
        for tv in var_expr_target_names(&zeno.variant_in) {
            if !entry_targets.contains(&tv) {
                entry_targets.push(tv);
            }
        }
    }

    let mut pctx = ProcVerifyWalker {
        mctx: ctx,
        proc_ir,
        scc_idx,
        inferred_summaries,
        entry_targets,
        mode,
        zeno_spec,
        lin_defs: BTreeMap::new(),
        eq_witnesses: Vec::new(),
        branch_path: Vec::new(),
        overflow_safe_out,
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
    mode: VerifyPassMode,
    zeno_spec: Option<&'a ZenoSpec>,
    lin_defs: BTreeMap<String, LinDef>,
    eq_witnesses: Vec<EqBytesWitness>,
    branch_path: Vec<bool>,
    overflow_safe_out: Option<&'b mut PreDceSafeSet>,
    diagnostics: &'b mut Vec<Diagnostic>,
}

impl ProcVerifyWalker<'_, '_> {
    fn record_arith_safe(&mut self, out_reg: &str) {
        if let Some(safe_out) = self.overflow_safe_out.as_deref_mut() {
            safe_out.insert((
                self.proc_ir.name.clone(),
                self.branch_path.clone(),
                out_reg.to_string(),
            ));
        }
    }

    fn record_unreachable_arith_body(&mut self, body: &LpvmBody) {
        if self.overflow_safe_out.is_none() {
            return;
        }
        self.record_unreachable_arith_from(&body.goals, &body.end);
    }

    fn record_unreachable_arith_from(&mut self, goals: &[LpvmGoal], end: &LpvmEnd) {
        if self.overflow_safe_out.is_none() {
            return;
        }
        for goal in goals {
            if let Some((_, _, _, out_reg)) = classify_arith_goal(goal, self.mctx.name_to_idx) {
                self.record_arith_safe(&out_reg.name);
            }
        }
        if let LpvmEnd::SwitchCmp {
            on_true, on_false, ..
        } = end
        {
            self.branch_path.push(true);
            self.record_unreachable_arith_body(on_true);
            self.branch_path.pop();
            self.branch_path.push(false);
            self.record_unreachable_arith_body(on_false);
            self.branch_path.pop();
        }
    }

    fn walk_body(
        &mut self,
        body: &LpvmBody,
        mut psi: OctDomain,
        ancestors: &mut Vec<AncestorStep>,
    ) -> OctDomain {
        if psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            self.record_unreachable_arith_body(body);
            return OctDomain::bot();
        }

        let base_len = ancestors.len();
        let base_eq_len = self.eq_witnesses.len();
        let saved_lin_defs = self.lin_defs.clone();

        for (goal_idx, goal) in body.goals.iter().enumerate() {
            if psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                self.record_unreachable_arith_from(&body.goals[goal_idx..], &body.end);
                ancestors.truncate(base_len);
                self.eq_witnesses.truncate(base_eq_len);
                self.lin_defs = saved_lin_defs;
                return OctDomain::bot();
            }

            let arith_safe = if self.mode.emit_diagnostics {
                self.check_goal_obligations(goal, &psi, ancestors)
            } else if self.mode.machine_width
                && (self.overflow_safe_out.is_some() || !self.mode.clamp_arith_on_fail)
            {
                self.check_arith_goal_only(goal, &psi, ancestors)
            } else {
                false
            };

            let pre = psi.clone();
            self.apply_goal_forward(goal, &mut psi, arith_safe);
            ancestors.push(AncestorStep::Goal {
                pre_state: pre,
                goal: goal.clone(),
            });
        }

        let result = match &body.end {
            LpvmEnd::Done => {
                if !psi.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                    if self.mode.emit_diagnostics {
                        self.check_leaf_ensures(&psi, ancestors);
                    }
                    if let Some(zeno) = self.zeno_spec {
                        self.check_zeno_leaf(zeno, &psi, ancestors);
                    }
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
                apply_eq_bytes_refinements(&mut psi_pos, &self.eq_witnesses);
                self.branch_path.push(true);
                let out_pos = if psi_pos.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                    self.record_unreachable_arith_body(on_true);
                    OctDomain::bot()
                } else {
                    ancestors.push(AncestorStep::Guard {
                        pre_state: psi.clone(),
                        op: *op,
                        lhs_var: lhs_var.clone(),
                        lhs_c,
                        rhs_var: rhs_var.clone(),
                        rhs_c,
                        eq_witnesses: self.eq_witnesses.clone(),
                    });
                    let r = self.walk_body(on_true, psi_pos, ancestors);
                    ancestors.pop();
                    r
                };
                self.branch_path.pop();

                let neg_op = op.complement();
                let mut psi_neg = psi.clone();
                psi_neg.add_cmp_normalized(
                    neg_op,
                    lhs_var.as_deref(),
                    lhs_c,
                    rhs_var.as_deref(),
                    rhs_c,
                );
                apply_eq_bytes_refinements(&mut psi_neg, &self.eq_witnesses);
                self.branch_path.push(false);
                let out_neg = if psi_neg.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
                    self.record_unreachable_arith_body(on_false);
                    OctDomain::bot()
                } else {
                    ancestors.push(AncestorStep::Guard {
                        pre_state: psi,
                        op: neg_op,
                        lhs_var,
                        lhs_c,
                        rhs_var,
                        rhs_c,
                        eq_witnesses: self.eq_witnesses.clone(),
                    });
                    let r = self.walk_body(on_false, psi_neg, ancestors);
                    ancestors.pop();
                    r
                };
                self.branch_path.pop();

                out_pos.join(&out_neg)
            }
        };

        ancestors.truncate(base_len);
        self.eq_witnesses.truncate(base_eq_len);
        self.lin_defs = saved_lin_defs;
        result
    }

    fn check_arith_goal_only(
        &mut self,
        goal: &LpvmGoal,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        let Some((arith, op, inputs, out_reg)) = classify_arith_goal(goal, self.mctx.name_to_idx)
        else {
            return false;
        };
        let safe = self.check_arith_obligations(goal, arith, op, inputs, psi, ancestors);
        if safe {
            self.record_arith_safe(&out_reg.name);
        }
        safe
    }

    fn check_goal_obligations(
        &mut self,
        goal: &LpvmGoal,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        match goal {
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                let (lv, lc) = val_to_norm(lhs);
                let (rv, rc) = val_to_norm(rhs);
                if let Some((witness, site_state)) = self.find_counterexample(
                    NormCmp::new(*op, lv.as_deref(), lc, rv.as_deref(), rc),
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
                false
            }

            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => self.check_prim_obligations(goal, op, inputs, outputs, psi, ancestors),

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
                    false
                } else {
                    // Unresolved external call treated via primitive registry if registered.
                    self.check_prim_obligations(goal, callee, inputs, outputs, psi, ancestors)
                }
            }

            LpvmGoal::InspectTag { .. }
            | LpvmGoal::UnpackInl { .. }
            | LpvmGoal::UnpackInr { .. }
            | LpvmGoal::PackInl { .. }
            | LpvmGoal::PackInr { .. }
            | LpvmGoal::PackPair { .. }
            | LpvmGoal::UnpackPair { .. } => false,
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
    ) -> bool {
        if op == "slice_bytes" && inputs.len() == 3 && outputs.len() == 1 {
            self.check_slice_bytes_obligations(goal, inputs, psi, ancestors);
            return false;
        }

        if let Some((arith, arith_name, arith_ins, out_reg)) =
            classify_arith_parts(op, inputs, outputs)
        {
            let safe =
                self.check_arith_obligations(goal, arith, arith_name, arith_ins, psi, ancestors);
            if safe {
                self.record_arith_safe(&out_reg.name);
            }
            return safe;
        }

        if (op == "div_int" || op == "mod_int") && inputs.len() >= 2 {
            self.check_divisor_nonzero(goal, op, &inputs[1], psi, ancestors);
            return false;
        }

        let Some(spec) = self.mctx.registry.get(op) else {
            return false;
        };
        for req in &spec.requires {
            let inst = subst_rel_atom(req, &spec.inputs, &spec.outputs, inputs, outputs);
            let (lv, lc) = OctDomain::normalize_lin_term(&inst.lhs);
            let (rv, rc) = OctDomain::normalize_lin_term(&inst.rhs);
            if let Some((witness, _)) = self.find_counterexample(
                NormCmp::new(inst.op, lv.as_deref(), lc, rv.as_deref(), rc),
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
        false
    }

    fn check_divisor_nonzero(
        &mut self,
        goal: &LpvmGoal,
        op: &str,
        divisor: &LpvmVal,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        let (dv, dc) = val_to_norm(divisor);
        if let Some((witness, site_state)) = self.find_counterexample(
            NormCmp::new(CmpOp::Ne, dv.as_deref(), dc, None, 0),
            psi,
            ancestors,
        ) {
            if self.mode.emit_diagnostics {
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
                            "Guard `{}` inside `switch_cmp !=({}, 0)` with an explicit zero-divisor fallback branch",
                            op, divisor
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
            return false;
        }
        true
    }

    fn check_arith_obligations(
        &mut self,
        goal: &LpvmGoal,
        arith: ArithOp,
        op: &str,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        match arith {
            ArithOp::Div | ArithOp::Mod => {
                // Step 1: Divisor non-zero has unconditional first priority (`E-VERIFY-DIV-BY-ZERO`).
                if !self.check_divisor_nonzero(goal, op, &inputs[1], psi, ancestors) {
                    return false;
                }
                if !self.mode.machine_width {
                    return false;
                }
                // Step 2: Signed `i64::MIN / -1` and `i64::MIN % -1` exclusion.
                let (lv, lc) = val_to_norm(&inputs[0]);
                let (rv, rc) = val_to_norm(&inputs[1]);
                let mut err = psi.clone();
                err.add_cmp_normalized(CmpOp::Eq, lv.as_deref(), lc, None, MIN_I64);
                err.add_cmp_normalized(CmpOp::Eq, rv.as_deref(), rc, None, -1);
                if let Some((witness, _site_state)) = self.propagate_err_backward(err, ancestors) {
                    if self.mode.emit_overflow_diagnostics {
                        self.emit_div_min_overflow_diag(goal, op, &inputs[0], &inputs[1], &witness);
                    }
                    return false;
                }
                true
            }
            ArithOp::Add => {
                if !self.mode.machine_width {
                    return false;
                }
                self.check_add_overflow(goal, inputs, psi, ancestors)
            }
            ArithOp::Sub => {
                if !self.mode.machine_width {
                    return false;
                }
                self.check_sub_overflow(goal, inputs, psi, ancestors)
            }
            ArithOp::Neg => {
                if !self.mode.machine_width {
                    return false;
                }
                self.check_neg_overflow(goal, inputs, psi, ancestors)
            }
            ArithOp::Mul => {
                if !self.mode.machine_width {
                    return false;
                }
                self.check_mul_overflow(goal, inputs, psi, ancestors)
            }
        }
    }

    fn check_add_overflow(
        &mut self,
        goal: &LpvmGoal,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        let (lv, lc) = val_to_norm(&inputs[0]);
        let (rv, rc) = val_to_norm(&inputs[1]);

        // `(Add-Ovf-Hi)`: `lhs + rhs <= MAX_I64`
        let hi_cex = match (lv.as_deref(), rv.as_deref()) {
            (None, None) => {
                if lc + rc > MAX_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            (Some(x), None) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(x), lc + rc, None, MAX_I64),
                psi,
                ancestors,
            ),
            (None, Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(y), lc + rc, None, MAX_I64),
                psi,
                ancestors,
            ),
            (Some(x), Some(y)) => {
                let mut err = psi.clone();
                err.add_neg_sum_le(x, y, -(MAX_I64 + 1));
                self.propagate_err_backward(err, ancestors)
            }
        };
        if let Some((witness, site_state)) = hi_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_binary_range_overflow_diag(
                    goal,
                    "add_int",
                    "+",
                    inputs,
                    &witness,
                    &site_state,
                );
            }
            return false;
        }

        // `(Add-Ovf-Lo)`: `MIN_I64 <= lhs + rhs`
        let lo_cex = match (lv.as_deref(), rv.as_deref()) {
            (None, None) => {
                if lc + rc < MIN_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            (Some(x), None) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, None, MIN_I64, Some(x), lc + rc),
                psi,
                ancestors,
            ),
            (None, Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, None, MIN_I64, Some(y), lc + rc),
                psi,
                ancestors,
            ),
            (Some(x), Some(y)) => {
                let mut err = psi.clone();
                err.add_sum_le(x, y, MIN_I64 - 1);
                self.propagate_err_backward(err, ancestors)
            }
        };
        if let Some((witness, site_state)) = lo_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_binary_range_overflow_diag(
                    goal,
                    "add_int",
                    "+",
                    inputs,
                    &witness,
                    &site_state,
                );
            }
            return false;
        }

        true
    }

    fn check_sub_overflow(
        &mut self,
        goal: &LpvmGoal,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        if inputs[0] == inputs[1] {
            return true;
        }
        let (lv, lc) = val_to_norm(&inputs[0]);
        let (rv, rc) = val_to_norm(&inputs[1]);

        // `(Sub-Ovf-Hi)`: `lhs - rhs <= MAX_I64`
        let hi_cex = match (lv.as_deref(), rv.as_deref()) {
            (None, None) => {
                if lc - rc > MAX_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            (Some(x), None) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(x), lc - rc, None, MAX_I64),
                psi,
                ancestors,
            ),
            (None, Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, None, lc - rc, Some(y), MAX_I64),
                psi,
                ancestors,
            ),
            (Some(x), Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(x), 0, Some(y), MAX_I64),
                psi,
                ancestors,
            ),
        };
        if let Some((witness, site_state)) = hi_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_binary_range_overflow_diag(
                    goal,
                    "sub_int",
                    "-",
                    inputs,
                    &witness,
                    &site_state,
                );
            }
            return false;
        }

        // `(Sub-Ovf-Lo)`: `MIN_I64 <= lhs - rhs`
        let lo_cex = match (lv.as_deref(), rv.as_deref()) {
            (None, None) => {
                if lc - rc < MIN_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            (Some(x), None) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, None, MIN_I64, Some(x), lc - rc),
                psi,
                ancestors,
            ),
            (None, Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(y), rc - lc, None, -MIN_I64),
                psi,
                ancestors,
            ),
            (Some(x), Some(y)) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(y), 0, Some(x), -MIN_I64),
                psi,
                ancestors,
            ),
        };
        if let Some((witness, site_state)) = lo_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_binary_range_overflow_diag(
                    goal,
                    "sub_int",
                    "-",
                    inputs,
                    &witness,
                    &site_state,
                );
            }
            return false;
        }

        true
    }

    fn check_neg_overflow(
        &mut self,
        goal: &LpvmGoal,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        let (xv, xc) = val_to_norm(&inputs[0]);

        // `(Neg-Ovf-Hi)`: `-x <= MAX_I64`, i.e., `x >= -MAX_I64`
        let hi_cex = match xv.as_deref() {
            None => {
                if -xc > MAX_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            Some(rx) => self.find_counterexample(
                NormCmp::new(CmpOp::Ge, Some(rx), 0, None, -MAX_I64),
                psi,
                ancestors,
            ),
        };
        if let Some((witness, site_state)) = hi_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_neg_overflow_diag(goal, &inputs[0], &witness, &site_state);
            }
            return false;
        }

        // `(Neg-Ovf-Lo)`: `MIN_I64 <= -x`, i.e., `x <= -MIN_I64`
        let lo_cex = match xv.as_deref() {
            None => {
                if -xc < MIN_I64 {
                    self.propagate_err_backward(psi.clone(), ancestors)
                } else {
                    None
                }
            }
            Some(rx) => self.find_counterexample(
                NormCmp::new(CmpOp::Le, Some(rx), 0, None, -MIN_I64),
                psi,
                ancestors,
            ),
        };
        if let Some((witness, site_state)) = lo_cex {
            if self.mode.emit_overflow_diagnostics {
                self.emit_neg_overflow_diag(goal, &inputs[0], &witness, &site_state);
            }
            return false;
        }

        true
    }

    fn check_mul_overflow(
        &mut self,
        goal: &LpvmGoal,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> bool {
        // Case M1: Zero annihilation.
        let s_lhs = self.singleton_val(&inputs[0], psi);
        let s_rhs = self.singleton_val(&inputs[1], psi);
        if s_lhs == Some(0) || s_rhs == Some(0) {
            return true;
        }

        // Case M2: Constant / singleton multiplier `c != 0`.
        let const_case = if let Some(c) = s_rhs {
            Some((&inputs[0], c))
        } else {
            s_lhs.map(|c| (&inputs[1], c))
        };
        if let Some((other_val, c)) = const_case {
            let (vv, vc) = val_to_norm(other_val);
            let (hi_cmp, lo_cmp) = if c > 0 {
                (
                    NormCmp::new(CmpOp::Le, vv.as_deref(), vc, None, MAX_I64 / c),
                    NormCmp::new(CmpOp::Ge, vv.as_deref(), vc, None, MIN_I64 / c),
                )
            } else {
                let a = -c;
                (
                    NormCmp::new(CmpOp::Ge, vv.as_deref(), vc, None, (-MAX_I64) / a),
                    NormCmp::new(CmpOp::Le, vv.as_deref(), vc, None, (-MIN_I64) / a),
                )
            };

            if let Some((witness, site_state)) = self
                .find_counterexample(hi_cmp, psi, ancestors)
                .or_else(|| self.find_counterexample(lo_cmp, psi, ancestors))
            {
                if self.mode.emit_overflow_diagnostics {
                    self.emit_binary_range_overflow_diag(
                        goal,
                        "mul_int",
                        "*",
                        inputs,
                        &witness,
                        &site_state,
                    );
                }
                return false;
            }
            return true;
        }

        // Case M3: Symbolic × Symbolic `Reg(x) * Reg(y)`.
        let (LpvmVal::Reg(x), LpvmVal::Reg(y)) = (&inputs[0], &inputs[1]) else {
            return false;
        };
        let (lx, ux) = psi.var_bounds(x);
        let (ly, uy) = psi.var_bounds(y);
        if let (Some(lx), Some(ux), Some(ly), Some(uy)) = (lx, ux, ly, uy) {
            if let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                lx.checked_mul(ly),
                lx.checked_mul(uy),
                ux.checked_mul(ly),
                ux.checked_mul(uy),
            ) {
                let p_min = p1.min(p2).min(p3).min(p4);
                let p_max = p1.max(p2).max(p3).max(p4);
                if p_min >= MIN_I64 && p_max <= MAX_I64 {
                    return true;
                }
            }
        }

        if !self.mode.emit_overflow_diagnostics {
            return false;
        }

        let lx_eff = lx.unwrap_or(MIN_I64).max(MIN_I64);
        let ux_eff = ux.unwrap_or(MAX_I64).min(MAX_I64);
        let ly_eff = ly.unwrap_or(MIN_I64).max(MIN_I64);
        let uy_eff = uy.unwrap_or(MAX_I64).min(MAX_I64);

        let mut quadrant_cex: Option<(BTreeMap<String, i64>, OctDomain)> = None;

        // 1. `(+, +)` quadrant: `ux_eff * uy_eff > MAX_I64`
        if quadrant_cex.is_none() && ux_eff >= 1 && uy_eff >= 1 && ux_eff * uy_eff > MAX_I64 {
            if x == y {
                let mut err = psi.clone();
                err.add_var_ge(x, ISQRT_MAX_I64_PLUS_1);
                quadrant_cex = self.propagate_err_backward(err, ancestors);
            } else {
                let mut err1 = psi.clone();
                err1.add_var_ge(x, ux_eff);
                err1.add_var_ge(y, (MAX_I64 / ux_eff) + 1);
                quadrant_cex = self.propagate_err_backward(err1, ancestors).or_else(|| {
                    let mut err2 = psi.clone();
                    err2.add_var_ge(y, uy_eff);
                    err2.add_var_ge(x, (MAX_I64 / uy_eff) + 1);
                    self.propagate_err_backward(err2, ancestors)
                });
            }
        }

        // 2. `(-, -)` quadrant: `lx_eff * ly_eff > MAX_I64`
        if quadrant_cex.is_none() && lx_eff <= -1 && ly_eff <= -1 && lx_eff * ly_eff > MAX_I64 {
            if x == y {
                let mut err = psi.clone();
                err.add_var_le(x, -ISQRT_MAX_I64_PLUS_1);
                quadrant_cex = self.propagate_err_backward(err, ancestors);
            } else {
                let mut err1 = psi.clone();
                err1.add_var_le(x, lx_eff);
                err1.add_var_le(y, -((MAX_I64 / (-lx_eff)) + 1));
                quadrant_cex = self.propagate_err_backward(err1, ancestors).or_else(|| {
                    let mut err2 = psi.clone();
                    err2.add_var_le(y, ly_eff);
                    err2.add_var_le(x, -((MAX_I64 / (-ly_eff)) + 1));
                    self.propagate_err_backward(err2, ancestors)
                });
            }
        }

        // 3. `(+, -)` quadrant: `ux_eff * ly_eff < MIN_I64`
        if quadrant_cex.is_none() && ux_eff >= 1 && ly_eff <= -1 && ux_eff * ly_eff < MIN_I64 {
            let mut err1 = psi.clone();
            err1.add_var_ge(x, ux_eff);
            err1.add_var_le(y, -(((-MIN_I64) / ux_eff) + 1));
            quadrant_cex = self.propagate_err_backward(err1, ancestors).or_else(|| {
                let mut err2 = psi.clone();
                err2.add_var_le(y, ly_eff);
                err2.add_var_ge(x, ((-MIN_I64) / (-ly_eff)) + 1);
                self.propagate_err_backward(err2, ancestors)
            });
        }

        // 4. `(-, +)` quadrant: `lx_eff * uy_eff < MIN_I64`
        if quadrant_cex.is_none() && lx_eff <= -1 && uy_eff >= 1 && lx_eff * uy_eff < MIN_I64 {
            let mut err1 = psi.clone();
            err1.add_var_le(x, lx_eff);
            err1.add_var_ge(y, ((-MIN_I64) / (-lx_eff)) + 1);
            quadrant_cex = self.propagate_err_backward(err1, ancestors).or_else(|| {
                let mut err2 = psi.clone();
                err2.add_var_ge(y, uy_eff);
                err2.add_var_le(x, -(((-MIN_I64) / uy_eff) + 1));
                self.propagate_err_backward(err2, ancestors)
            });
        }

        if let Some((witness, site_state)) = quadrant_cex {
            self.emit_binary_range_overflow_diag(
                goal,
                "mul_int",
                "*",
                inputs,
                &witness,
                &site_state,
            );
            return false;
        }

        // Conservative interval over-approximation fallback when relational constraints cut off corners.
        let p1 = lx_eff * ly_eff;
        let p2 = lx_eff * uy_eff;
        let p3 = ux_eff * ly_eff;
        let p4 = ux_eff * uy_eff;
        let p_min = p1.min(p2).min(p3).min(p4);
        let p_max = p1.max(p2).max(p3).max(p4);
        let witness = self
            .propagate_err_backward(psi.clone(), ancestors)
            .map(|(w, _)| w)
            .or_else(|| psi.extract_witness(&self.entry_targets))
            .unwrap_or_default();
        let wit_str = self.format_entry_witness(&witness);
        self.diagnostics.push(
            Diagnostic::new(
                ERR_INT_OVERFLOW,
                self.proc_ir.span.clone(),
                format!(
                    "Primitive `{}` cannot be proven within signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): abstract product range `[{}, {}]` exceeds `i64` bounds (sample entry witness `{}`).",
                    goal, p_min, p_max, wit_str
                ),
            )
            .with_repairs(self.range_overflow_repairs("mul_int", &wit_str))
            .with_blind_spot(OVERFLOW_BLIND_SPOT),
        );
        false
    }

    fn range_overflow_repairs(&self, op: &str, wit_str: &str) -> [String; 3] {
        [
            format!(
                "Strengthen `{}`'s `requires` contract to bound operands within `i64` range (excluding `{}`)",
                self.proc_ir.name, wit_str
            ),
            format!(
                "guard `{}` behind a `switch_cmp` range check before computing the result",
                op
            ),
            "compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable".to_string(),
        ]
    }

    fn emit_binary_range_overflow_diag(
        &mut self,
        goal: &LpvmGoal,
        op: &str,
        sym: &str,
        inputs: &[LpvmVal],
        witness: &BTreeMap<String, i64>,
        site_state: &OctDomain,
    ) {
        let wit_str = self.format_entry_witness(witness);
        let vals = eval_arith_operands_in_site(inputs, site_state);
        let v_lhs = vals[0];
        let v_rhs = vals[1];
        let v_res = match sym {
            "+" => v_lhs + v_rhs,
            "-" => v_lhs - v_rhs,
            _ => v_lhs * v_rhs,
        };
        let bound_note = if v_res > MAX_I64 {
            "> 9223372036854775807"
        } else {
            "< -9223372036854775808"
        };
        self.diagnostics.push(
            Diagnostic::new(
                ERR_INT_OVERFLOW,
                self.proc_ir.span.clone(),
                format!(
                    "Primitive `{}` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `{}` yields `{} {} {} = {}` (`{}`).",
                    goal, wit_str, v_lhs, sym, v_rhs, v_res, bound_note
                ),
            )
            .with_repairs(self.range_overflow_repairs(op, &wit_str))
            .with_blind_spot(OVERFLOW_BLIND_SPOT),
        );
    }

    fn emit_neg_overflow_diag(
        &mut self,
        goal: &LpvmGoal,
        operand: &LpvmVal,
        witness: &BTreeMap<String, i64>,
        site_state: &OctDomain,
    ) {
        let wit_str = self.format_entry_witness(witness);
        let vals = eval_arith_operands_in_site(std::slice::from_ref(operand), site_state);
        let v_lhs = vals[0];
        let v_res = -v_lhs;
        let bound_note = if v_res > MAX_I64 {
            "> 9223372036854775807"
        } else {
            "< -9223372036854775808"
        };
        self.diagnostics.push(
            Diagnostic::new(
                ERR_INT_OVERFLOW,
                self.proc_ir.span.clone(),
                format!(
                    "Primitive `{}` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `{}` yields `-({}) = {}` (`{}`).",
                    goal, wit_str, v_lhs, v_res, bound_note
                ),
            )
            .with_repairs(self.range_overflow_repairs("neg_int", &wit_str))
            .with_blind_spot(OVERFLOW_BLIND_SPOT),
        );
    }

    fn emit_div_min_overflow_diag(
        &mut self,
        goal: &LpvmGoal,
        op: &str,
        lhs: &LpvmVal,
        rhs: &LpvmVal,
        witness: &BTreeMap<String, i64>,
    ) {
        let wit_str = self.format_entry_witness(witness);
        let sym = if op == "div_int" { "/" } else { "%" };
        self.diagnostics.push(
            Diagnostic::new(
                ERR_INT_OVERFLOW,
                self.proc_ir.span.clone(),
                format!(
                    "Primitive `{}` overflows signed 64-bit `Int` on `i64::MIN {} -1`: entry witness `{}` produces `{} = -9223372036854775808, {} = -1` (quotient `9223372036854775808 > 9223372036854775807`).",
                    goal, sym, wit_str, lhs, rhs
                ),
            )
            .with_repairs([
                format!(
                    "Guard `{}` against `{} == -9223372036854775808 && {} == -1` (e.g., handle `{} == -1` explicitly via `switch_cmp`)",
                    op, lhs, rhs, rhs
                ),
                format!(
                    "strengthen `{}`'s `requires` contract with `{} >= 1` or `{} > -9223372036854775808`",
                    self.proc_ir.name, rhs, lhs
                ),
                "compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable".to_string(),
            ])
            .with_blind_spot(OVERFLOW_BLIND_SPOT),
        );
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
                NormCmp::new(inst.op, lv.as_deref(), lc, rv.as_deref(), rc),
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
            NormCmp::new(
                CmpOp::Ge,
                curr.pos_var.as_deref(),
                curr.offset,
                curr.neg_var.as_deref(),
                0,
            ),
            psi,
            ancestors,
        ) {
            let vc = eval_symbolic_in_state(&curr, &site);
            let vn = eval_symbolic_in_state(&next, &site);
            return Some((wit, vc, vn, "`variant_curr` can be negative"));
        }

        // 2. Check `0 <= next`.
        if let Some((wit, site)) = self.find_counterexample(
            NormCmp::new(
                CmpOp::Ge,
                next.pos_var.as_deref(),
                next.offset,
                next.neg_var.as_deref(),
                0,
            ),
            psi,
            ancestors,
        ) {
            let vc = eval_symbolic_in_state(&curr, &site);
            let vn = eval_symbolic_in_state(&next, &site);
            return Some((wit, vc, vn, "`variant_next` can be negative"));
        }

        // 3. Check strict decrease `next < curr` (`(next.pos - next.neg + next.off) < (curr.pos - curr.neg + curr.off)`).
        if let Some((wit, cond_site)) = self.check_zeno_order(&curr, &next, true, psi, ancestors) {
            let vc = eval_symbolic_in_state(&curr, &cond_site);
            let vn = eval_symbolic_in_state(&next, &cond_site);
            return Some((
                wit,
                vc,
                vn,
                "`variant_next` is not strictly less than `variant_curr`",
            ));
        }

        None
    }

    fn check_leaf_ensures(&mut self, psi: &OctDomain, ancestors: &[AncestorStep]) {
        for ens in &self.proc_ir.contracts.ensures {
            let (lv, lc) = OctDomain::normalize_lin_term(&ens.lhs);
            let (rv, rc) = OctDomain::normalize_lin_term(&ens.rhs);
            if let Some((witness, _)) = self.find_counterexample(
                NormCmp::new(ens.op, lv.as_deref(), lc, rv.as_deref(), rc),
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

    fn find_counterexample(
        &self,
        cmp: NormCmp<'_>,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> Option<(BTreeMap<String, i64>, OctDomain)> {
        let neg_ops: &[CmpOp] = if cmp.op == CmpOp::Eq {
            &[CmpOp::Lt, CmpOp::Gt]
        } else {
            match cmp.op.complement() {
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
            if let Some(v) = cmp.lhs_var {
                if v.contains('(') {
                    err.add_var_ge(v, 0);
                    if self.mode.machine_width {
                        err.add_var_le(v, MAX_I64);
                    }
                }
            }
            if let Some(v) = cmp.rhs_var {
                if v.contains('(') {
                    err.add_var_ge(v, 0);
                    if self.mode.machine_width {
                        err.add_var_le(v, MAX_I64);
                    }
                }
            }
            err.add_cmp_normalized(neg_op, cmp.lhs_var, cmp.lhs_c, cmp.rhs_var, cmp.rhs_c);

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
                    eq_witnesses,
                } => {
                    err.add_cmp_normalized(
                        *op,
                        lhs_var.as_deref(),
                        *lhs_c,
                        rhs_var.as_deref(),
                        *rhs_c,
                    );
                    apply_eq_bytes_refinements(&mut err, eq_witnesses);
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

    fn apply_goal_forward(&mut self, goal: &LpvmGoal, psi: &mut OctDomain, arith_safe: bool) {
        if psi.is_bot() {
            return;
        }
        let arith_out_name =
            classify_arith_goal(goal, self.mctx.name_to_idx).map(|(_, _, _, out)| out.name.clone());
        let is_scalar_copy = match goal {
            LpvmGoal::PrimOp { op, .. } => {
                matches!(
                    op.as_str(),
                    "copy_int" | "copy_bool" | "mov" | "_id_Int" | "_id_Bool"
                )
            }
            LpvmGoal::Call { callee, .. } => {
                !self.mctx.name_to_idx.contains_key(callee.as_str())
                    && matches!(
                        callee.as_str(),
                        "copy_int" | "copy_bool" | "mov" | "_id_Int" | "_id_Bool"
                    )
            }
            _ => false,
        };
        // Seed measure/bool/i64 axioms for newly defined registers, deferring `ArithOp`
        // `Int` output clamping until after post-transfer (`specs/011-fixed-width-overflow.md` §2.2).
        for def in goal.defined_regs() {
            if psi.has_var(&def.name) {
                psi.forget_var(&def.name);
            }
            self.lin_defs.remove(&def.name);
            if (arith_out_name.is_some() || is_scalar_copy) && def.ty == PlainType::int() {
                psi.ensure_var(&def.name);
            } else {
                seed_reg_axioms(psi, def, self.mode.machine_width);
            }
        }

        match goal {
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                // Once verified (or while summarizing), conjoin the asserted guard downstream!
                let (lv, lc) = val_to_norm(lhs);
                let (rv, rc) = val_to_norm(rhs);
                psi.add_cmp_normalized(*op, lv.as_deref(), lc, rv.as_deref(), rc);
                apply_eq_bytes_refinements(psi, &self.eq_witnesses);
            }
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                self.apply_prim_post(op, inputs, outputs, psi);
                self.record_goal_provenance(op, inputs, outputs);
                if outputs.len() == 1 {
                    self.propagate_parallel_linear_diffs(&outputs[0].name, psi);
                }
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
                self.record_goal_provenance(callee, inputs, outputs);
                if outputs.len() == 1 {
                    self.propagate_parallel_linear_diffs(&outputs[0].name, psi);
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

        if let Some(out_name) = arith_out_name {
            if self.mode.machine_width && (arith_safe || self.mode.clamp_arith_on_fail) {
                psi.add_var_ge(&out_name, MIN_I64);
                psi.add_var_le(&out_name, MAX_I64);
            }
        }
    }

    fn apply_prim_post(
        &self,
        op: &str,
        inputs: &[LpvmVal],
        outputs: &[TypedReg],
        psi: &mut OctDomain,
    ) {
        let mw = self.mode.machine_width;
        match op {
            "const_bytes" if inputs.len() == 1 && outputs.len() == 1 => {
                let len_out = format!("len({})", outputs[0].name);
                psi.forget_var(&len_out);
                if let LpvmVal::Bytes(lit) = &inputs[0] {
                    let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                    psi.add_var_eq(&len_out, k);
                } else {
                    psi.add_var_ge(&len_out, 0);
                    if mw {
                        psi.add_var_le(&len_out, MAX_I64);
                    }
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
                        if mw {
                            psi.add_var_le(&len_b0, MAX_I64);
                            psi.add_var_le(&len_s0, MAX_I64);
                        }
                        psi.assign_add_vars(&len_b1, &len_b0, &len_s0);
                    }
                    (LpvmVal::Reg(b_in), LpvmVal::Bytes(lit)) => {
                        let len_b0 = format!("len({})", b_in);
                        let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                        psi.add_var_ge(&len_b0, 0);
                        if mw {
                            psi.add_var_le(&len_b0, MAX_I64);
                        }
                        psi.add_diff_eq(&len_b1, &len_b0, k);
                    }
                    _ => {
                        psi.add_var_ge(&len_b1, 0);
                    }
                }
                if mw {
                    psi.add_var_le(&len_b1, MAX_I64);
                }
                return;
            }
            "slice_bytes" if inputs.len() == 3 && outputs.len() == 1 => {
                let len_out = format!("len({})", outputs[0].name);
                psi.forget_var(&len_out);
                psi.add_var_ge(&len_out, 0);
                if mw {
                    psi.add_var_le(&len_out, MAX_I64);
                }

                let (s_var, s_c) = match &inputs[0] {
                    LpvmVal::Reg(s_reg) => {
                        let len_s = format!("len({})", s_reg);
                        psi.add_var_ge(&len_s, 0);
                        if mw {
                            psi.add_var_le(&len_s, MAX_I64);
                        }
                        (Some(len_s), 0i128)
                    }
                    LpvmVal::Bytes(lit) => (
                        None,
                        i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX)),
                    ),
                    _ => (None, 0i128),
                };

                if let LpvmVal::Reg(off_reg) = &inputs[1] {
                    psi.add_var_ge(off_reg, 0);
                }
                if let LpvmVal::Reg(n_reg) = &inputs[2] {
                    psi.add_var_ge(n_reg, 0);
                }

                match &inputs[2] {
                    LpvmVal::IntLit(k) => psi.add_var_eq(&len_out, i128::from(*k)),
                    LpvmVal::BoolLit(b) => psi.add_var_eq(&len_out, i128::from(*b)),
                    LpvmVal::Reg(n_reg) => psi.add_diff_eq(&len_out, n_reg, 0),
                    LpvmVal::Bytes(_) => {}
                }

                let l_off = val_bounds(&inputs[1], psi).0.unwrap_or(0).max(0);
                psi.add_cmp_normalized(
                    CmpOp::Le,
                    Some(&len_out),
                    l_off,
                    s_var.as_deref(),
                    s_c,
                );
                return;
            }
            "compact_bytes" if inputs.len() == 1 && outputs.len() == 1 => {
                let len_out = format!("len({})", outputs[0].name);
                psi.forget_var(&len_out);
                psi.add_var_ge(&len_out, 0);
                if mw {
                    psi.add_var_le(&len_out, MAX_I64);
                }
                match &inputs[0] {
                    LpvmVal::Reg(s_reg) => {
                        let len_s = format!("len({})", s_reg);
                        psi.add_var_ge(&len_s, 0);
                        if mw {
                            psi.add_var_le(&len_s, MAX_I64);
                        }
                        psi.add_diff_eq(&len_out, &len_s, 0);
                    }
                    LpvmVal::Bytes(lit) => {
                        let k = i128::try_from(lit.len()).unwrap_or(MAX_I64);
                        psi.add_var_eq(&len_out, k);
                    }
                    _ => {}
                }
                return;
            }
            "wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"
                if inputs.len() == 2 && outputs.len() == 1 =>
            {
                let z = &outputs[0].name;
                psi.add_var_ge(z, MIN_I64);
                psi.add_var_le(z, MAX_I64);
                let sx = self.singleton_val(&inputs[0], psi);
                let sy = self.singleton_val(&inputs[1], psi);
                if let (Some(a), Some(b)) = (sx, sy) {
                    if (MIN_I64..=MAX_I64).contains(&a) && (MIN_I64..=MAX_I64).contains(&b) {
                        let res = match op {
                            "wrapping_add_i64" => (a as i64).wrapping_add(b as i64),
                            "wrapping_sub_i64" => (a as i64).wrapping_sub(b as i64),
                            "wrapping_mul_i64" => (a as i64).wrapping_mul(b as i64),
                            _ => unreachable!(),
                        };
                        psi.add_var_eq(z, i128::from(res));
                        return;
                    }
                }
                if op == "wrapping_mul_i64" && (sx == Some(0) || sy == Some(0)) {
                    psi.add_var_eq(z, 0);
                } else if op == "wrapping_sub_i64" {
                    if let (LpvmVal::Reg(r1), LpvmVal::Reg(r2)) = (&inputs[0], &inputs[1]) {
                        if r1 == r2 {
                            psi.add_var_eq(z, 0);
                        }
                    }
                }
                return;
            }
            "bitand_i64" | "bitor_i64" | "bitxor_i64" | "shl_i64" | "lshr_i64" | "rotr_i64"
                if inputs.len() == 2 && outputs.len() == 1 =>
            {
                let z = &outputs[0].name;
                psi.add_var_ge(z, MIN_I64);
                psi.add_var_le(z, MAX_I64);
                let sx = self.singleton_val(&inputs[0], psi);
                let sy = self.singleton_val(&inputs[1], psi);
                if let (Some(a), Some(b)) = (sx, sy) {
                    if (MIN_I64..=MAX_I64).contains(&a) && (MIN_I64..=MAX_I64).contains(&b) {
                        let lhs = a as i64;
                        let rhs = b as i64;
                        let shift = ((rhs as u64) & 63) as u32;
                        let res = match op {
                            "bitand_i64" => lhs & rhs,
                            "bitor_i64" => lhs | rhs,
                            "bitxor_i64" => lhs ^ rhs,
                            "shl_i64" => ((lhs as u64) << shift) as i64,
                            "lshr_i64" => ((lhs as u64) >> shift) as i64,
                            "rotr_i64" => (lhs as u64).rotate_right(shift) as i64,
                            _ => unreachable!(),
                        };
                        psi.add_var_eq(z, i128::from(res));
                        return;
                    }
                }
                let same_reg = match (&inputs[0], &inputs[1]) {
                    (LpvmVal::Reg(r1), LpvmVal::Reg(r2)) if r1 == r2 => Some(r1),
                    _ => None,
                };
                match op {
                    "bitand_i64" => {
                        if sx == Some(0) || sy == Some(0) {
                            psi.add_var_eq(z, 0);
                        } else if let Some(r) = same_reg {
                            psi.add_diff_eq(z, r, 0);
                        }
                        if let Some(m) = sx {
                            if (0..=MAX_I64).contains(&m) {
                                psi.add_var_ge(z, 0);
                                psi.add_var_le(z, m);
                            }
                        }
                        if let Some(m) = sy {
                            if (0..=MAX_I64).contains(&m) {
                                psi.add_var_ge(z, 0);
                                psi.add_var_le(z, m);
                            }
                        }
                    }
                    "bitor_i64" => {
                        if sx == Some(-1) || sy == Some(-1) {
                            psi.add_var_eq(z, -1);
                        } else if let Some(r) = same_reg {
                            psi.add_diff_eq(z, r, 0);
                        } else if sx == Some(0) {
                            if let LpvmVal::Reg(r) = &inputs[1] {
                                psi.add_diff_eq(z, r, 0);
                            }
                        } else if sy == Some(0) {
                            if let LpvmVal::Reg(r) = &inputs[0] {
                                psi.add_diff_eq(z, r, 0);
                            }
                        }
                    }
                    "bitxor_i64" => {
                        if same_reg.is_some() {
                            psi.add_var_eq(z, 0);
                        } else if sx == Some(0) {
                            if let LpvmVal::Reg(r) = &inputs[1] {
                                psi.add_diff_eq(z, r, 0);
                            }
                        } else if sy == Some(0) {
                            if let LpvmVal::Reg(r) = &inputs[0] {
                                psi.add_diff_eq(z, r, 0);
                            }
                        }
                    }
                    "shl_i64" | "lshr_i64" | "rotr_i64" => {
                        if sx == Some(0) {
                            psi.add_var_eq(z, 0);
                        } else if let Some(b) = sy {
                            if (MIN_I64..=MAX_I64).contains(&b) {
                                let k = ((b as i64) as u64) & 63;
                                if k == 0 {
                                    if let LpvmVal::Reg(r) = &inputs[0] {
                                        psi.add_diff_eq(z, r, 0);
                                    }
                                } else if op == "lshr_i64" {
                                    let hi = i128::from((u64::MAX >> k) as i64);
                                    psi.add_var_ge(z, 0);
                                    psi.add_var_le(z, hi);
                                }
                            }
                        }
                    }
                    _ => unreachable!(),
                }
                return;
            }
            "_id_Int" | "_id_Bool" if inputs.len() == 1 && outputs.len() == 1 => {
                let dst = &outputs[0].name;
                match &inputs[0] {
                    LpvmVal::Reg(src) => psi.add_diff_eq(dst, src, 0),
                    LpvmVal::IntLit(c) => psi.add_var_eq(dst, i128::from(*c)),
                    LpvmVal::BoolLit(b) => psi.add_var_eq(dst, i128::from(*b)),
                    LpvmVal::Bytes(_) => {}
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
            "neg_int" if inputs.len() == 1 && outputs.len() == 1 => {
                let z = &outputs[0].name;
                match &inputs[0] {
                    LpvmVal::IntLit(c) => psi.add_var_eq(z, -i128::from(*c)),
                    LpvmVal::BoolLit(b) => psi.add_var_eq(z, -i128::from(*b)),
                    LpvmVal::Reg(rx) => psi.add_sum_eq(z, rx, 0),
                    LpvmVal::Bytes(_) => {}
                }
                return;
            }
            "mul_int" if inputs.len() == 2 && outputs.len() == 1 => {
                let z = &outputs[0].name;
                let sx = self.singleton_val(&inputs[0], psi);
                let sy = self.singleton_val(&inputs[1], psi);
                if sx == Some(0) || sy == Some(0) {
                    psi.add_var_eq(z, 0);
                } else if sy == Some(1) {
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_diff_eq(z, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(z, i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(z, i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if sx == Some(1) {
                    match &inputs[1] {
                        LpvmVal::Reg(y) => psi.add_diff_eq(z, y, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(z, i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(z, i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if sy == Some(-1) {
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_sum_eq(z, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(z, -i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(z, -i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if sx == Some(-1) {
                    match &inputs[1] {
                        LpvmVal::Reg(y) => psi.add_sum_eq(z, y, 0),
                        LpvmVal::IntLit(c) => psi.add_var_eq(z, -i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_eq(z, -i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                } else {
                    let (lx, ux) = val_bounds(&inputs[0], psi);
                    let (ly, uy) = val_bounds(&inputs[1], psi);
                    if let (Some(lx), Some(ux), Some(ly), Some(uy)) = (lx, ux, ly, uy) {
                        if let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                            lx.checked_mul(ly),
                            lx.checked_mul(uy),
                            ux.checked_mul(ly),
                            ux.checked_mul(uy),
                        ) {
                            let p_min = p1.min(p2).min(p3).min(p4);
                            let p_max = p1.max(p2).max(p3).max(p4);
                            if p_min >= -OCT_SAFE_BOUND {
                                psi.add_var_ge(z, p_min);
                            }
                            if p_max <= OCT_SAFE_BOUND {
                                psi.add_var_le(z, p_max);
                            }
                        }
                    } else if let Some((other_bounds, c)) = sy
                        .map(|c| ((lx, ux), c))
                        .or_else(|| sx.map(|c| ((ly, uy), c)))
                    {
                        let (lo, hi) = other_bounds;
                        if c > 0 {
                            if let Some(p) = lo.and_then(|l| l.checked_mul(c)) {
                                if (-OCT_SAFE_BOUND..=OCT_SAFE_BOUND).contains(&p) {
                                    psi.add_var_ge(z, p);
                                }
                            }
                            if let Some(p) = hi.and_then(|u| u.checked_mul(c)) {
                                if (-OCT_SAFE_BOUND..=OCT_SAFE_BOUND).contains(&p) {
                                    psi.add_var_le(z, p);
                                }
                            }
                        } else if c < 0 {
                            if let Some(p) = lo.and_then(|l| l.checked_mul(c)) {
                                if (-OCT_SAFE_BOUND..=OCT_SAFE_BOUND).contains(&p) {
                                    psi.add_var_le(z, p);
                                }
                            }
                            if let Some(p) = hi.and_then(|u| u.checked_mul(c)) {
                                if (-OCT_SAFE_BOUND..=OCT_SAFE_BOUND).contains(&p) {
                                    psi.add_var_ge(z, p);
                                }
                            }
                        }
                    } else if (lx.is_some_and(|l| l >= 0) && ly.is_some_and(|l| l >= 0))
                        || (ux.is_some_and(|u| u <= 0) && uy.is_some_and(|u| u <= 0))
                    {
                        psi.add_var_ge(z, 0);
                    } else if (lx.is_some_and(|l| l >= 0) && uy.is_some_and(|u| u <= 0))
                        || (ux.is_some_and(|u| u <= 0) && ly.is_some_and(|l| l >= 0))
                    {
                        psi.add_var_le(z, 0);
                    }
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
            "mod_int" if inputs.len() == 2 && outputs.len() == 1 => {
                let r = &outputs[0].name;
                let (lx, ux) = val_bounds(&inputs[0], psi);
                let (ld, ud) = val_bounds(&inputs[1], psi);

                if (lx == Some(0) && ux == Some(0))
                    || (ld == Some(1) && ud == Some(1))
                    || (ld == Some(-1) && ud == Some(-1))
                {
                    psi.add_var_eq(r, 0);
                } else if lx.is_some_and(|l| l >= 0) && ld.is_some_and(|l| l >= 1) {
                    psi.add_var_ge(r, 0);
                    match &inputs[0] {
                        LpvmVal::Reg(x) => psi.add_diff_le(r, x, 0),
                        LpvmVal::IntLit(c) => psi.add_var_le(r, i128::from(*c)),
                        LpvmVal::BoolLit(b) => psi.add_var_le(r, i128::from(*b)),
                        LpvmVal::Bytes(_) => {}
                    }
                    match &inputs[1] {
                        LpvmVal::Reg(d_reg) => {
                            psi.add_diff_le(r, d_reg, -1);
                            if let Some(u_d) = ud {
                                psi.add_var_le(r, u_d - 1);
                            }
                        }
                        LpvmVal::IntLit(c) => psi.add_var_le(r, i128::from(*c) - 1),
                        LpvmVal::BoolLit(b) => psi.add_var_le(r, i128::from(*b) - 1),
                        LpvmVal::Bytes(_) => {}
                    }
                } else if let (Some(l_d), Some(u_d)) = (ld, ud) {
                    let m = l_d.abs().max(u_d.abs());
                    if m >= 1 {
                        let bound = m - 1;
                        if bound <= OCT_SAFE_BOUND {
                            let lo = if lx.is_some_and(|l| l >= 0) { 0 } else { -bound };
                            let hi = if ux.is_some_and(|u| u <= 0) { 0 } else { bound };
                            psi.add_var_ge(r, lo);
                            psi.add_var_le(r, hi);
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
                seed_atom_measure_axioms(psi, &inst, mw);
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
            seed_atom_measure_axioms(psi, &inst, self.mode.machine_width);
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
        pre_state: &OctDomain,
        err: &mut OctDomain,
    ) {
        if op == "add_int" && inputs.len() == 2 && outputs.len() == 1 {
            let z = &outputs[0].name;
            if let (LpvmVal::Reg(x), LpvmVal::Reg(y)) = (&inputs[0], &inputs[1]) {
                match err.var_bounds(z) {
                    (Some(l), Some(u)) if l == u => err.add_sum_eq(x, y, l),
                    (Some(l), Some(u)) => {
                        err.add_neg_sum_le(x, y, -l);
                        err.add_sum_le(x, y, u);
                    }
                    (Some(l), None) => err.add_neg_sum_le(x, y, -l),
                    (None, Some(u)) => err.add_sum_le(x, y, u),
                    (None, None) => {}
                }
            }
        } else if op == "sub_int" && inputs.len() == 2 && outputs.len() == 1 {
            let z = &outputs[0].name;
            if let (LpvmVal::Reg(x), LpvmVal::Reg(y)) = (&inputs[0], &inputs[1]) {
                match err.var_bounds(z) {
                    (Some(l), Some(u)) if l == u => err.add_diff_eq(x, y, l),
                    (Some(l), Some(u)) => {
                        err.add_diff_le(y, x, -l);
                        err.add_diff_le(x, y, u);
                    }
                    (Some(l), None) => err.add_diff_le(y, x, -l),
                    (None, Some(u)) => err.add_diff_le(x, y, u),
                    (None, None) => {}
                }
            }
        } else if op == "neg_int" && inputs.len() == 1 && outputs.len() == 1 {
            let z = &outputs[0].name;
            if let LpvmVal::Reg(rx) = &inputs[0] {
                match err.var_bounds(z) {
                    (Some(l), Some(u)) if l == u => err.add_var_eq(rx, -l),
                    (Some(l), Some(u)) => {
                        err.add_var_le(rx, -l);
                        err.add_var_ge(rx, -u);
                    }
                    (Some(l), None) => err.add_var_le(rx, -l),
                    (None, Some(u)) => err.add_var_ge(rx, -u),
                    (None, None) => {}
                }
            }
        } else if op == "mul_int" && inputs.len() == 2 && outputs.len() == 1 {
            let z = &outputs[0].name;
            let (lz, uz) = err.var_bounds(z);
            if lz.is_some() || uz.is_some() {
                let const_mul = match (&inputs[0], &inputs[1]) {
                    (LpvmVal::Reg(rx), rhs) => val_singleton(rhs, err)
                        .or_else(|| val_singleton(rhs, pre_state))
                        .map(|c| (rx.as_str(), c)),
                    (lhs, LpvmVal::Reg(rx)) => val_singleton(lhs, err)
                        .or_else(|| val_singleton(lhs, pre_state))
                        .map(|c| (rx.as_str(), c)),
                    _ => None,
                };
                if let Some((rx, c)) = const_mul {
                    if c > 0 {
                        if let Some(l) = lz {
                            err.add_var_ge(rx, ceil_div_pos(l, c));
                        }
                        if let Some(u) = uz {
                            err.add_var_le(rx, floor_div_pos(u, c));
                        }
                    } else if c < 0 {
                        let a = -c;
                        if let Some(l) = lz {
                            err.add_var_le(rx, floor_div_pos(-l, a));
                        }
                        if let Some(u) = uz {
                            err.add_var_ge(rx, ceil_div_pos(-u, a));
                        }
                    }
                }
            }
        } else if op == "slice_bytes" && inputs.len() == 3 && outputs.len() == 1 {
            let len_out = format!("len({})", outputs[0].name);
            let (lo, hi) = err.var_bounds(&len_out);
            if lo.is_some() || hi.is_some() {
                if let LpvmVal::Reg(n_reg) = &inputs[2] {
                    err.add_diff_eq(&len_out, n_reg, 0);
                }
                if let LpvmVal::Reg(s_reg) = &inputs[0] {
                    let len_s0 = format!("len({})", s_reg);
                    err.add_var_ge(&len_s0, 0);
                    err.add_diff_le(&len_out, &len_s0, 0);
                }
            }
        } else if op == "compact_bytes" && inputs.len() == 1 && outputs.len() == 1 {
            if let LpvmVal::Reg(s_reg) = &inputs[0] {
                let len_out = format!("len({})", outputs[0].name);
                let (lo, hi) = err.var_bounds(&len_out);
                if lo.is_some() || hi.is_some() || err.has_var(&len_out) {
                    let len_s = format!("len({})", s_reg);
                    err.add_var_ge(&len_s, 0);
                    err.add_diff_eq(&len_out, &len_s, 0);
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
                Self::apply_prim_backward_refinement(op, inputs, outputs, pre_state, err);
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
                    Self::apply_prim_backward_refinement(callee, inputs, outputs, pre_state, err);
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

    fn record_goal_provenance(&mut self, op: &str, inputs: &[LpvmVal], outputs: &[TypedReg]) {
        if outputs.len() != 1 {
            return;
        }
        let out_reg = &outputs[0].name;
        match op {
            "add_int" if inputs.len() == 2 => {
                self.lin_defs
                    .insert(out_reg.clone(), LinDef::Add(inputs[0].clone(), inputs[1].clone()));
            }
            "sub_int" if inputs.len() == 2 => {
                self.lin_defs
                    .insert(out_reg.clone(), LinDef::Sub(inputs[0].clone(), inputs[1].clone()));
            }
            "neg_int" if inputs.len() == 1 => {
                self.lin_defs.insert(
                    out_reg.clone(),
                    LinDef::Sub(LpvmVal::IntLit(0), inputs[0].clone()),
                );
            }
            "copy_int" | "mov" | "_id_Int" if inputs.len() == 1 => {
                self.lin_defs
                    .insert(out_reg.clone(), LinDef::Copy(inputs[0].clone()));
            }
            _ => {}
        }

        match op {
            "eq_bytes" if inputs.len() == 2 => {
                self.eq_witnesses.push(EqBytesWitness {
                    eq_reg: out_reg.clone(),
                    lhs: inputs[0].clone(),
                    rhs: inputs[1].clone(),
                });
            }
            "copy_bool" | "mov" | "_id_Bool" if inputs.len() == 1 => {
                if let LpvmVal::Reg(src_reg) = &inputs[0] {
                    let propagated: Vec<EqBytesWitness> = self
                        .eq_witnesses
                        .iter()
                        .filter(|w| w.eq_reg == *src_reg)
                        .map(|w| EqBytesWitness {
                            eq_reg: out_reg.clone(),
                            lhs: w.lhs.clone(),
                            rhs: w.rhs.clone(),
                        })
                        .collect();
                    self.eq_witnesses.extend(propagated);
                }
            }
            _ => {}
        }
    }

    fn resolve_copy_val(&self, mut val: LpvmVal) -> LpvmVal {
        let mut steps = 0usize;
        while let LpvmVal::Reg(ref r) = val {
            if steps >= 64 {
                break;
            }
            if let Some(LinDef::Copy(src)) = self.lin_defs.get(r) {
                val = src.clone();
                steps += 1;
            } else {
                break;
            }
        }
        val
    }

    /// Propagates exact 2-variable difference bounds across parallel `add_int` / `sub_int`
    /// definitions along the current single-assignment path (`(x1 + y1) - (x2 + y2) =
    /// (x1 - x2) + (y1 - y2)`), discharging symbolic multicast conservation invariants such as
    /// `PacketRouter` (`specs/009-bytes-slicing.md` `POS-04`).
    fn propagate_parallel_linear_diffs(&self, new_reg: &str, psi: &mut OctDomain) {
        if psi.is_bot() {
            return;
        }
        let Some(new_def) = self.lin_defs.get(new_reg).cloned() else {
            return;
        };
        match new_def {
            LinDef::Add(raw_a2, raw_b2) => {
                let a2 = self.resolve_copy_val(raw_a2);
                let b2 = self.resolve_copy_val(raw_b2);
                let peers: Vec<(String, LpvmVal, LpvmVal)> = self
                    .lin_defs
                    .iter()
                    .filter_map(|(k, d)| {
                        if k == new_reg {
                            return None;
                        }
                        match d {
                            LinDef::Add(a1, b1) => Some((
                                k.clone(),
                                self.resolve_copy_val(a1.clone()),
                                self.resolve_copy_val(b1.clone()),
                            )),
                            _ => None,
                        }
                    })
                    .collect();
                for (prev_reg, a1, b1) in peers {
                    for (x1, x2, y1, y2) in [(&a1, &a2, &b1, &b2), (&a1, &b2, &b1, &a2)] {
                        let (la, ua) = val_diff_bounds(x1, x2, psi);
                        let (lb, ub) = val_diff_bounds(y1, y2, psi);
                        if let (Some(u1), Some(u2)) = (ua, ub) {
                            psi.add_diff_le(&prev_reg, new_reg, u1 + u2);
                        }
                        if let (Some(l1), Some(l2)) = (la, lb) {
                            psi.add_diff_le(new_reg, &prev_reg, -(l1 + l2));
                        }
                    }
                }
            }
            LinDef::Sub(raw_a2, raw_b2) => {
                let a2 = self.resolve_copy_val(raw_a2);
                let b2 = self.resolve_copy_val(raw_b2);
                let peers: Vec<(String, LpvmVal, LpvmVal)> = self
                    .lin_defs
                    .iter()
                    .filter_map(|(k, d)| {
                        if k == new_reg {
                            return None;
                        }
                        match d {
                            LinDef::Sub(a1, b1) => Some((
                                k.clone(),
                                self.resolve_copy_val(a1.clone()),
                                self.resolve_copy_val(b1.clone()),
                            )),
                            _ => None,
                        }
                    })
                    .collect();
                for (prev_reg, a1, b1) in peers {
                    let (la, ua) = val_diff_bounds(&a1, &a2, psi);
                    let (lb, ub) = val_diff_bounds(&b2, &b1, psi);
                    if let (Some(u1), Some(u2)) = (ua, ub) {
                        psi.add_diff_le(&prev_reg, new_reg, u1 + u2);
                    }
                    if let (Some(l1), Some(l2)) = (la, lb) {
                        psi.add_diff_le(new_reg, &prev_reg, -(l1 + l2));
                    }
                }
            }
            LinDef::Copy(_) => {}
        }
    }

    fn singleton_val(&self, val: &LpvmVal, psi: &OctDomain) -> Option<i128> {
        match val {
            LpvmVal::IntLit(c) => Some(i128::from(*c)),
            LpvmVal::BoolLit(b) => Some(i128::from(*b)),
            LpvmVal::Bytes(_) => None,
            LpvmVal::Reg(r) => match psi.var_bounds(r) {
                (Some(l), Some(u)) if l == u => Some(l),
                _ => None,
            },
        }
    }

    fn check_slice_bytes_obligations(
        &mut self,
        goal: &LpvmGoal,
        inputs: &[LpvmVal],
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) {
        let (off_var, off_c) = val_to_norm(&inputs[1]);
        let (n_var, n_c) = val_to_norm(&inputs[2]);

        // `(Slice-Pre-1)`: `0 <= off_0`
        if let Some((witness, _)) = self.find_counterexample(
            NormCmp::new(CmpOp::Le, None, 0, off_var.as_deref(), off_c),
            psi,
            ancestors,
        ) {
            let req_str = format!("0 <= {}", inputs[1]);
            self.emit_slice_precond_diag(goal, &req_str, &witness, false, inputs, false);
            return;
        }

        // `(Slice-Pre-2)`: `0 <= n_0`
        if let Some((witness, _)) = self.find_counterexample(
            NormCmp::new(CmpOp::Le, None, 0, n_var.as_deref(), n_c),
            psi,
            ancestors,
        ) {
            let req_str = format!("0 <= {}", inputs[2]);
            let is_neg_lit_len = matches!(inputs[2], LpvmVal::IntLit(c) if c < 0);
            self.emit_slice_precond_diag(goal, &req_str, &witness, false, inputs, is_neg_lit_len);
            return;
        }

        // `(Slice-Pre-3)`: `off_0 + n_0 <= len(s_0)` via 4-case `Slice-Bound-Check` cascade.
        let (s_var, s_c, s_disp) = match &inputs[0] {
            LpvmVal::Reg(s_reg) => {
                let sv = format!("len({})", s_reg);
                (Some(sv.clone()), 0i128, sv)
            }
            LpvmVal::Bytes(lit) => {
                let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                (None, k, k.to_string())
            }
            _ => (None, 0i128, "0".to_string()),
        };

        // Case 1: Constant / singleton `off_0 = c` -> check `n_0 + c <= len(s_0)`.
        if let Some(c) = self.singleton_val(&inputs[1], psi) {
            if let Some((witness, _)) = self.find_counterexample(
                NormCmp::new(CmpOp::Le, n_var.as_deref(), n_c + c, s_var.as_deref(), s_c),
                psi,
                ancestors,
            ) {
                let req_str = match (&n_var, c) {
                    (Some(nr), 0) => format!("{} <= {}", nr, s_disp),
                    (Some(nr), _) => format!("{} + {} <= {}", nr, c, s_disp),
                    (None, _) => format!("{} <= {}", n_c + c, s_disp),
                };
                self.emit_slice_precond_diag(goal, &req_str, &witness, false, inputs, false);
            }
            return;
        }

        // Case 2: Constant / singleton `n_0 = k` -> check `off_0 + k <= len(s_0)`.
        if let Some(k) = self.singleton_val(&inputs[2], psi) {
            if let Some((witness, _)) = self.find_counterexample(
                NormCmp::new(
                    CmpOp::Le,
                    off_var.as_deref(),
                    off_c + k,
                    s_var.as_deref(),
                    s_c,
                ),
                psi,
                ancestors,
            ) {
                let req_str = match (&off_var, k) {
                    (Some(or), 0) => format!("{} <= {}", or, s_disp),
                    (Some(or), _) => format!("{} + {} <= {}", or, k, s_disp),
                    (None, _) => format!("{} <= {}", off_c + k, s_disp),
                };
                self.emit_slice_precond_diag(goal, &req_str, &witness, false, inputs, false);
            }
            return;
        }

        // Case 3: Symbolic sum/difference provenance (`LinDef` alias reduction).
        let off_canon = self.resolve_copy_val(inputs[1].clone());
        let n_canon = self.resolve_copy_val(inputs[2].clone());
        let mut candidate_cex: Option<(BTreeMap<String, i64>, String)> = None;

        // Case 3a: Precomputed sum `end_r == off_0 + n_0` -> check `end_r <= len(s_0)`.
        for (end_r, def) in &self.lin_defs {
            if let LinDef::Add(a, b) = def {
                let ac = self.resolve_copy_val(a.clone());
                let bc = self.resolve_copy_val(b.clone());
                if (ac == off_canon && bc == n_canon) || (ac == n_canon && bc == off_canon) {
                    match self.find_counterexample(
                        NormCmp::new(CmpOp::Le, Some(end_r.as_str()), 0, s_var.as_deref(), s_c),
                        psi,
                        ancestors,
                    ) {
                        None => return,
                        Some((wit, _)) => {
                            if candidate_cex.is_none() {
                                candidate_cex = Some((wit, format!("{} <= {}", end_r, s_disp)));
                            }
                        }
                    }
                }
            }
        }

        // Case 3b: Complementary subtraction cancellation (`n_0 <= m - off_0` or `off_0 <= m - n_0`,
        // subsuming exact `n_0 == m - off_0` as well as overflow-free `pay_len <= total - off`
        // guards per `specs/011-fixed-width-overflow.md` `NEG-01`).
        for (rem_r, def) in &self.lin_defs {
            if let LinDef::Sub(m_val, arg) = def {
                let arg_canon = self.resolve_copy_val(arg.clone());
                let m_canon = self.resolve_copy_val(m_val.clone());
                let (mv, mc) = val_to_norm(&m_canon);
                for (sub_arg, other_arg) in [(&off_canon, &n_canon), (&n_canon, &off_canon)] {
                    if arg_canon != *sub_arg {
                        continue;
                    }
                    let (ov, oc) = val_to_norm(other_arg);
                    let other_le_rem = self
                        .find_counterexample(
                            NormCmp::new(CmpOp::Le, ov.as_deref(), oc, Some(rem_r.as_str()), 0),
                            psi,
                            ancestors,
                        )
                        .is_none();
                    if other_le_rem {
                        match self.find_counterexample(
                            NormCmp::new(CmpOp::Le, mv.as_deref(), mc, s_var.as_deref(), s_c),
                            psi,
                            ancestors,
                        ) {
                            None => return,
                            Some((wit, _)) => {
                                if candidate_cex.is_none() {
                                    candidate_cex =
                                        Some((wit, format!("{} <= {}", m_canon, s_disp)));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Case 4: General octagonal sum fallback via `_slice_end = assign_add_vars(off_reg, n_reg)`.
        let (LpvmVal::Reg(off_reg), LpvmVal::Reg(n_reg)) = (&inputs[1], &inputs[2]) else {
            return;
        };
        let mut probe = psi.clone();
        if let Some(ref sv) = s_var {
            probe.add_var_ge(sv, 0);
        }
        probe.assign_add_vars("_slice_end", off_reg, n_reg);
        probe.add_cmp_normalized(CmpOp::Gt, Some("_slice_end"), 0, s_var.as_deref(), s_c);
        if probe.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            return;
        }

        let (witness, req_str) = if let Some((wit, req)) = candidate_cex {
            (wit, req)
        } else {
            let req = format!("{} + {} <= {}", inputs[1], inputs[2], s_disp);
            let wit = if let Some(ref sv) = s_var {
                let s_val = probe
                    .extract_witness_with_state(std::slice::from_ref(sv))
                    .and_then(|(w, _)| w.get(sv).copied().map(i128::from))
                    .unwrap_or(0);
                let mut err = psi.clone();
                err.add_var_ge(sv, 0);
                err.add_var_le(sv, s_val);
                err.add_neg_sum_le(off_reg, n_reg, -(s_val + 1));
                self.propagate_err_backward(err, ancestors)
                    .map(|(w, _)| w)
                    .or_else(|| probe.extract_witness(&self.entry_targets))
                    .unwrap_or_default()
            } else {
                let mut err = psi.clone();
                err.add_neg_sum_le(off_reg, n_reg, -(s_c + 1));
                self.propagate_err_backward(err, ancestors)
                    .map(|(w, _)| w)
                    .or_else(|| probe.extract_witness(&self.entry_targets))
                    .unwrap_or_default()
            };
            (wit, req)
        };
        self.emit_slice_precond_diag(goal, &req_str, &witness, true, inputs, false);
    }

    fn emit_slice_precond_diag(
        &mut self,
        goal: &LpvmGoal,
        req_str: &str,
        witness: &BTreeMap<String, i64>,
        is_case4: bool,
        inputs: &[LpvmVal],
        is_neg_lit_len: bool,
    ) {
        let wit_str = self.format_entry_witness(witness);
        let repairs = if is_neg_lit_len {
            [
                "Pass a non-negative length `n >= 0` to `slice_bytes`".to_string(),
                "guard dynamic length `n` with `if 0 <= n` before slicing".to_string(),
            ]
        } else if is_case4 {
            [
                format!(
                    "Bind an explicit sum `let end = {} + {}; if end <= len_bytes({})` before calling `slice_bytes`",
                    inputs[1], inputs[2], inputs[0]
                ),
                format!(
                    "strengthen `{}`'s contract with tighter bounds establishing `{}`",
                    self.proc_ir.name, req_str
                ),
            ]
        } else {
            [
                format!(
                    "Strengthen `{}`'s contract with `requires {}`",
                    self.proc_ir.name, req_str
                ),
                format!(
                    "guard `slice_bytes` behind a `switch_cmp` check establishing `{}`",
                    req_str
                ),
            ]
        };
        self.diagnostics.push(
            Diagnostic::new(
                ERR_PRECOND_UNMET,
                self.proc_ir.span.clone(),
                format!(
                    "Primitive `{}` violates precondition `{}` under entry witness `{}`.",
                    goal, req_str, wit_str
                ),
            )
            .with_repairs(repairs)
            .with_blind_spot(
                "Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.",
            ),
        );
    }

    fn check_zeno_leaf(&mut self, zeno: &ZenoSpec, psi: &OctDomain, ancestors: &[AncestorStep]) {
        let mut psi_fired = psi.clone();
        psi_fired.add_var_eq(&zeno.fired_reg, 1);
        if psi_fired.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            return;
        }
        seed_var_expr_measure_axioms(&mut psi_fired, &zeno.variant_in, self.mode.machine_width);
        seed_var_expr_measure_axioms(&mut psi_fired, &zeno.variant_out, self.mode.machine_width);

        let curr = eval_var_expr_symbolic(&zeno.variant_in, &[], &[]);
        let next = eval_var_expr_symbolic(&zeno.variant_out, &[], &[]);

        // 1. `zeno_fired == 1 ∧ zeno_cont == 1`: (Zeno-Bounded) and (Zeno-Strict).
        let mut psi_cont1 = psi_fired.clone();
        psi_cont1.add_var_eq(&zeno.cont_reg, 1);
        if !psi_cont1.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            if let Some((wit, site)) = self.find_counterexample(
                NormCmp::new(
                    CmpOp::Ge,
                    next.pos_var.as_deref(),
                    next.offset,
                    next.neg_var.as_deref(),
                    0,
                ),
                &psi_cont1,
                ancestors,
            ) {
                self.push_zeno_diagnostic(
                    zeno,
                    ZenoCheckKind::Bounded,
                    &curr,
                    &next,
                    &wit,
                    site,
                );
                return;
            }
            if let Some((wit, site)) =
                self.check_zeno_order(&curr, &next, true, &psi_cont1, ancestors)
            {
                self.push_zeno_diagnostic(
                    zeno,
                    ZenoCheckKind::Strict,
                    &curr,
                    &next,
                    &wit,
                    site,
                );
                return;
            }
        }

        // 2. `zeno_fired == 1 ∧ zeno_cont == 0`: (Zeno-NonIncrease).
        let mut psi_cont0 = psi_fired;
        psi_cont0.add_var_eq(&zeno.cont_reg, 0);
        if !psi_cont0.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            if let Some((wit, site)) =
                self.check_zeno_order(&curr, &next, false, &psi_cont0, ancestors)
            {
                self.push_zeno_diagnostic(
                    zeno,
                    ZenoCheckKind::NonIncrease,
                    &curr,
                    &next,
                    &wit,
                    site,
                );
            }
        }
    }

    fn check_zeno_order(
        &self,
        curr: &SymbolicDiff,
        next: &SymbolicDiff,
        strict: bool,
        psi: &OctDomain,
        ancestors: &[AncestorStep],
    ) -> Option<(BTreeMap<String, i64>, OctDomain)> {
        let cmp = if strict { CmpOp::Lt } else { CmpOp::Le };
        if curr.neg_var.is_none() && next.neg_var.is_none() {
            return self.find_counterexample(
                NormCmp::new(
                    cmp,
                    next.pos_var.as_deref(),
                    next.offset,
                    curr.pos_var.as_deref(),
                    curr.offset,
                ),
                psi,
                ancestors,
            );
        }
        if curr.pos_var.is_none() && next.pos_var.is_none() {
            // `c_next - Y_next <(=) c_curr - Y_curr`  <=>  `Y_curr - c_curr <(=) Y_next - c_next`.
            return self.find_counterexample(
                NormCmp::new(
                    cmp,
                    curr.neg_var.as_deref(),
                    -curr.offset,
                    next.neg_var.as_deref(),
                    -next.offset,
                ),
                psi,
                ancestors,
            );
        }

        let rhs_bound = if strict {
            curr.offset - next.offset - 1
        } else {
            curr.offset - next.offset
        };
        if diff_variant_fast_proven(curr, next, rhs_bound, psi) {
            return None;
        }

        let target = rhs_bound + 1;
        let base_err = tighten_diff_violation_domain(curr, next, target, psi);
        if base_err.is_unsat_bounded(DEFAULT_MAX_SPLITS)
            || diff_variant_fast_proven(curr, next, rhs_bound, &base_err)
        {
            return None;
        }

        let cubes = build_diff_order_failure_cubes(curr, next, target, &base_err);
        for cube in cubes {
            let mut err = base_err.clone();
            for (op, lv, lc, rv, rc) in &cube {
                err.add_cmp_normalized(*op, lv.as_deref(), *lc, rv.as_deref(), *rc);
            }
            if diff_variant_fast_proven(curr, next, rhs_bound, &err) {
                continue;
            }
            if let Some((wit, site)) = self.propagate_err_backward(err, ancestors) {
                let (vc, vn, cond_site) = eval_curr_next_in_site(curr, next, site, Some(strict));
                let fails = if strict { vn >= vc } else { vn > vc };
                if fails {
                    return Some((wit, cond_site));
                }
            }
        }
        None
    }

    fn push_zeno_diagnostic(
        &mut self,
        zeno: &ZenoSpec,
        kind: ZenoCheckKind,
        curr: &SymbolicDiff,
        next: &SymbolicDiff,
        witness: &BTreeMap<String, i64>,
        site: OctDomain,
    ) {
        let strict_hint = match kind {
            ZenoCheckKind::Bounded => None,
            ZenoCheckKind::Strict => Some(true),
            ZenoCheckKind::NonIncrease => Some(false),
        };
        let (v_curr, v_next, cond_site) = eval_curr_next_in_site(curr, next, site, strict_hint);
        let wit_str = self.format_entry_witness(witness);
        let mut out_parts = Vec::new();
        for v in [&next.pos_var, &next.neg_var].into_iter().flatten() {
            if !out_parts.iter().any(|(k, _): &(String, i64)| k == v) {
                let val = eval_val_in_state(&LpvmVal::Reg(v.clone()), &cond_site).unwrap_or(0);
                out_parts.push((v.clone(), val));
            }
        }
        let out_str = if out_parts.is_empty() {
            format!("V_out = {}", v_next)
        } else {
            out_parts
                .into_iter()
                .map(|(k, v)| format!("{} = {}", k, v))
                .collect::<Vec<_>>()
                .join(", ")
        };

        let (violation, repairs) = match kind {
            ZenoCheckKind::Bounded => (
                format!(
                    "Zero-delay microstep transition in `{}` (`{}`) fails `(Zeno-Bounded)` for `decreases {}`: under entry state witness `{}`, scheduling with delay `<= 0` yields `{} < 0` (`variant_curr = {}, variant_next = {}`).",
                    zeno.reactor_name, zeno.cycle_desc, zeno.variant_in, wit_str, out_str, v_curr, v_next
                ),
                [
                    "Guard state updates and zero-delay `schedule` calls so the ranking variant remains non-negative (`>= 0`)".to_string(),
                    format!(
                        "establish a state `invariant` on `{}` alongside a base-case exit before the variant reaches `0`",
                        zeno.reactor_name
                    ),
                ],
            ),
            ZenoCheckKind::Strict => (
                format!(
                    "Zero-delay microstep transition in `{}` (`{}`) fails `(Zeno-Strict)` for `decreases {}`: under entry state witness `{}`, scheduling with delay `<= 0` yields `{}` (`variant_curr = {}, variant_next = {}`, not strictly decreasing).",
                    zeno.reactor_name, zeno.cycle_desc, zeno.variant_in, wit_str, out_str, v_curr, v_next
                ),
                [
                    format!(
                        "Update state along every zero-delay path in `{}` so `{}` strictly decreases before rescheduling",
                        zeno.reactor_name, zeno.variant_in
                    ),
                    "pass a positive metric delay `>= 1` at `schedule` (or set `min_delay: 1` / `min_spacing: 1`) on the non-decreasing path".to_string(),
                ],
            ),
            ZenoCheckKind::NonIncrease => (
                format!(
                    "Zero-delay microstep transition in `{}` (`{}`) fails `(Zeno-NonIncrease)` for `decreases {}`: under entry state witness `{}`, executing without a zero-delay schedule yields `{}` (`variant_curr = {}, variant_next = {}`), permitting previously queued `Defer` events at timestamp `t` to refuel an infinite Zeno loop.",
                    zeno.reactor_name, zeno.cycle_desc, zeno.variant_in, wit_str, out_str, v_curr, v_next
                ),
                [
                    format!(
                        "Keep `{}` non-increasing (`V_out <= V_0`) on branches that do not schedule a zero-delay continuation",
                        zeno.variant_in
                    ),
                    "guard state resets exclusively behind external ports, `startup`, or `min_delay >= 1` actions".to_string(),
                ],
            ),
        };

        self.diagnostics.push(
            Diagnostic::new(ERR_ZENO_MICROSTEP, zeno.span.clone(), violation)
                .with_repairs(repairs)
                .with_blind_spot(
                    "Verifies unit-coefficient `Oct_≠` state variants at fixed metric timestamp `t`; non-linear variants and advancing-time loops (`min_delay >= 1`) are not bounded statically.",
                ),
        );
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZenoCheckKind {
    Bounded,
    Strict,
    NonIncrease,
}

fn apply_eq_bytes_refinements(psi: &mut OctDomain, witnesses: &[EqBytesWitness]) {
    if psi.is_bot() {
        return;
    }
    for w in witnesses {
        if psi.var_bounds(&w.eq_reg) == (Some(1), Some(1)) {
            match (&w.lhs, &w.rhs) {
                (LpvmVal::Reg(a), LpvmVal::Reg(b)) => {
                    let la = format!("len({})", a);
                    let lb = format!("len({})", b);
                    psi.add_var_ge(&la, 0);
                    psi.add_var_ge(&lb, 0);
                    psi.add_diff_eq(&la, &lb, 0);
                }
                (LpvmVal::Reg(a), LpvmVal::Bytes(lit))
                | (LpvmVal::Bytes(lit), LpvmVal::Reg(a)) => {
                    let la = format!("len({})", a);
                    let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                    psi.add_var_ge(&la, 0);
                    psi.add_var_eq(&la, k);
                }
                (LpvmVal::Bytes(l1), LpvmVal::Bytes(l2)) if l1.len() != l2.len() => {
                    *psi = OctDomain::bot();
                    return;
                }
                _ => {}
            }
            if psi.is_bot() {
                return;
            }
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
    // Pairing 1: `(X' - X) + (Y - Y') <= rhs_bound`.
    let ua = term_diff_upper(next.pos_var.as_deref(), curr.pos_var.as_deref(), psi);
    let ub = term_diff_upper(curr.neg_var.as_deref(), next.neg_var.as_deref(), psi);
    if let (Some(a), Some(b)) = (ua, ub) {
        if a + b <= rhs_bound {
            return true;
        }
    }
    // Pairing 2: `(X' - Y') - (X - Y) <= rhs_bound`.
    let u_next = term_diff_upper(next.pos_var.as_deref(), next.neg_var.as_deref(), psi);
    let l_curr = term_diff_lower(curr.pos_var.as_deref(), curr.neg_var.as_deref(), psi);
    if let (Some(un), Some(lc)) = (u_next, l_curr) {
        if un - lc <= rhs_bound {
            return true;
        }
    }
    // Pairing 3: `(X' + Y) - (X + Y') <= rhs_bound`.
    let u_cross = term_sum_upper(next.pos_var.as_deref(), curr.neg_var.as_deref(), psi);
    let l_cross = term_sum_lower(curr.pos_var.as_deref(), next.neg_var.as_deref(), psi);
    if let (Some(uc), Some(lc)) = (u_cross, l_cross) {
        if uc - lc <= rhs_bound {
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

fn term_sum_upper(lhs: Option<&str>, rhs: Option<&str>, psi: &OctDomain) -> Option<i128> {
    match (lhs, rhs) {
        (None, None) => Some(0),
        (Some(u), None) => psi.var_bounds(u).1,
        (None, Some(w)) => psi.var_bounds(w).1,
        (Some(u), Some(w)) if u == w => psi.var_bounds(u).1.map(|h| 2 * h),
        (Some(u), Some(w)) => psi.sum_bounds(u, w).1,
    }
}

fn term_sum_lower(lhs: Option<&str>, rhs: Option<&str>, psi: &OctDomain) -> Option<i128> {
    match (lhs, rhs) {
        (None, None) => Some(0),
        (Some(u), None) => psi.var_bounds(u).0,
        (None, Some(w)) => psi.var_bounds(w).0,
        (Some(u), Some(w)) if u == w => psi.var_bounds(u).0.map(|l| 2 * l),
        (Some(u), Some(w)) => psi.sum_bounds(u, w).0,
    }
}

fn add_term_sum_ge(oct: &mut OctDomain, lhs: Option<&str>, rhs: Option<&str>, k: i128) {
    match (lhs, rhs) {
        (None, None) => {
            if 0 < k {
                oct.add_cmp_normalized(CmpOp::Ge, None, 0, None, k);
            }
        }
        (Some(u), None) => oct.add_var_ge(u, k),
        (None, Some(w)) => oct.add_var_ge(w, k),
        (Some(u), Some(w)) if u == w => oct.add_var_ge(u, (k + 1).div_euclid(2)),
        (Some(u), Some(w)) => oct.add_neg_sum_le(u, w, -k),
    }
}

fn add_term_sum_le(oct: &mut OctDomain, lhs: Option<&str>, rhs: Option<&str>, k: i128) {
    match (lhs, rhs) {
        (None, None) => {
            if 0 > k {
                oct.add_cmp_normalized(CmpOp::Le, None, 0, None, k);
            }
        }
        (Some(u), None) => oct.add_var_le(u, k),
        (None, Some(w)) => oct.add_var_le(w, k),
        (Some(u), Some(w)) if u == w => oct.add_var_le(u, k.div_euclid(2)),
        (Some(u), Some(w)) => oct.add_sum_le(u, w, k),
    }
}

fn tighten_diff_violation_domain(
    curr: &SymbolicDiff,
    next: &SymbolicDiff,
    target: i128,
    psi: &OctDomain,
) -> OctDomain {
    let mut err = psi.clone();
    for v in [&curr.pos_var, &curr.neg_var, &next.pos_var, &next.neg_var]
        .into_iter()
        .flatten()
    {
        if v.contains('(') {
            err.add_var_ge(v, 0);
        }
    }

    // Tighten `err` using sound necessary consequences of `(X' - X) + (Y - Y') >= target`.
    let ua = term_diff_upper(next.pos_var.as_deref(), curr.pos_var.as_deref(), psi);
    let ub = term_diff_upper(curr.neg_var.as_deref(), next.neg_var.as_deref(), psi);
    if let Some(ub_v) = ub {
        err.add_cmp_normalized(
            CmpOp::Ge,
            next.pos_var.as_deref(),
            0,
            curr.pos_var.as_deref(),
            target - ub_v,
        );
    }
    if let Some(ua_v) = ua {
        err.add_cmp_normalized(
            CmpOp::Ge,
            curr.neg_var.as_deref(),
            0,
            next.neg_var.as_deref(),
            target - ua_v,
        );
    }

    let u_next = term_diff_upper(next.pos_var.as_deref(), next.neg_var.as_deref(), psi);
    let l_curr = term_diff_lower(curr.pos_var.as_deref(), curr.neg_var.as_deref(), psi);
    if let Some(lc_v) = l_curr {
        err.add_cmp_normalized(
            CmpOp::Ge,
            next.pos_var.as_deref(),
            0,
            next.neg_var.as_deref(),
            target + lc_v,
        );
    }
    if let Some(un_v) = u_next {
        err.add_cmp_normalized(
            CmpOp::Le,
            curr.pos_var.as_deref(),
            0,
            curr.neg_var.as_deref(),
            un_v - target,
        );
    }

    let u_cross = term_sum_upper(next.pos_var.as_deref(), curr.neg_var.as_deref(), psi);
    let l_cross = term_sum_lower(curr.pos_var.as_deref(), next.neg_var.as_deref(), psi);
    if let Some(lc_v) = l_cross {
        add_term_sum_ge(
            &mut err,
            next.pos_var.as_deref(),
            curr.neg_var.as_deref(),
            target + lc_v,
        );
    }
    if let Some(uc_v) = u_cross {
        add_term_sum_le(
            &mut err,
            curr.pos_var.as_deref(),
            next.neg_var.as_deref(),
            uc_v - target,
        );
    }

    err
}

type CubeAtoms = Vec<(CmpOp, Option<String>, i128, Option<String>, i128)>;

fn build_diff_order_failure_cubes(
    curr: &SymbolicDiff,
    next: &SymbolicDiff,
    target: i128,
    base_err: &OctDomain,
) -> Vec<CubeAtoms> {
    // Negate `A + B <= target - 1` (`A = X' - X`, `B = Y - Y'`), i.e. `A + B >= target`.
    // 1. Pure failing quadrants `(A >= k ∧ B >= target - k)` contain zero safe points (`A + B >= target` everywhere).
    let ua = term_diff_upper(next.pos_var.as_deref(), curr.pos_var.as_deref(), base_err);
    let la = term_diff_lower(next.pos_var.as_deref(), curr.pos_var.as_deref(), base_err);
    let ub = term_diff_upper(curr.neg_var.as_deref(), next.neg_var.as_deref(), base_err);
    let lb = term_diff_lower(curr.neg_var.as_deref(), next.neg_var.as_deref(), base_err);

    let h_a = (target + 1).div_euclid(2);
    let h_b = target + 1 - h_a;

    let mut ks = Vec::new();
    let mut push_k = |k: i128| {
        if !ks.contains(&k) {
            ks.push(k);
        }
    };
    if let Some(ub_v) = ub {
        push_k(target - ub_v);
    }
    if let Some(ua_v) = ua {
        push_k(ua_v);
    }
    if let Some(la_v) = la {
        push_k(la_v);
    }
    if let Some(lb_v) = lb {
        push_k(target - lb_v);
    }
    for delta in [0, 1, -1, 2, -2] {
        push_k(h_a + delta);
    }

    let mut cubes: Vec<CubeAtoms> = ks
        .into_iter()
        .map(|k| {
            vec![
                (CmpOp::Ge, next.pos_var.clone(), 0, curr.pos_var.clone(), k),
                (
                    CmpOp::Ge,
                    curr.neg_var.clone(),
                    0,
                    next.neg_var.clone(),
                    target - k,
                ),
            ]
        })
        .collect();

    // 2. Exhaustive 2-way integer pigeonhole cover `(A >= h_a) ∨ (B >= h_b)` (`h_a + h_b == target + 1`).
    cubes.push(vec![(
        CmpOp::Ge,
        next.pos_var.clone(),
        0,
        curr.pos_var.clone(),
        h_a,
    )]);
    cubes.push(vec![(
        CmpOp::Ge,
        curr.neg_var.clone(),
        0,
        next.neg_var.clone(),
        h_b,
    )]);
    cubes
}

fn eval_curr_next_in_site(
    curr: &SymbolicDiff,
    next: &SymbolicDiff,
    mut site: OctDomain,
    strict_failure: Option<bool>,
) -> (i64, i64, OctDomain) {
    let mut curr_vars = Vec::new();
    for v in [&curr.pos_var, &curr.neg_var].into_iter().flatten() {
        if !curr_vars.contains(v) {
            curr_vars.push(v.clone());
        }
    }
    if !curr_vars.is_empty() {
        if let Some((_, cond)) = site.extract_witness_with_state(&curr_vars) {
            site = cond;
        }
    }
    let vc = eval_symbolic_in_state(curr, &site);

    // Condition `next` onto the exact 2-variable failure half-space (`next >= vc` or `next > vc`)
    // when available so minimal-magnitude extraction never picks a safe point inside a wide cube.
    if let Some(strict) = strict_failure {
        let fail_cmp = if strict { CmpOp::Ge } else { CmpOp::Gt };
        let mut site_fail = site.clone();
        site_fail.add_cmp_normalized(
            fail_cmp,
            next.pos_var.as_deref(),
            next.offset,
            next.neg_var.as_deref(),
            i128::from(vc),
        );
        if !site_fail.is_unsat_bounded(DEFAULT_MAX_SPLITS) {
            site = site_fail;
        }
    }

    let mut next_vars = Vec::new();
    for v in [&next.pos_var, &next.neg_var].into_iter().flatten() {
        if !next_vars.contains(v) {
            next_vars.push(v.clone());
        }
    }
    if !next_vars.is_empty() {
        if let Some((_, cond)) = site.extract_witness_with_state(&next_vars) {
            site = cond;
        }
    }
    let vn = eval_symbolic_in_state(next, &site);
    (vc, vn, site)
}

fn var_expr_target_names(expr: &VarExpr) -> Vec<String> {
    let mut out = Vec::new();
    match expr {
        VarExpr::Term(lt) => {
            if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
                out.push(v);
            }
        }
        VarExpr::Diff(a, b) => {
            for p in [a, b] {
                if let (Some(v), _) = OctDomain::normalize_pos_term(p) {
                    if !out.contains(&v) {
                        out.push(v);
                    }
                }
            }
        }
    }
    out
}

fn ensure_var_expr_vars(oct: &mut OctDomain, expr: &VarExpr) {
    for v in var_expr_target_names(expr) {
        oct.ensure_var(&v);
    }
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

fn eval_arith_operands_in_site(inputs: &[LpvmVal], site: &OctDomain) -> Vec<i128> {
    let mut reg_targets = Vec::new();
    for inp in inputs {
        if let LpvmVal::Reg(r) = inp {
            if !reg_targets.contains(r) {
                reg_targets.push(r.clone());
            }
        }
    }
    let reg_map = if reg_targets.is_empty() {
        BTreeMap::new()
    } else {
        site.extract_witness(&reg_targets).unwrap_or_default()
    };
    inputs
        .iter()
        .map(|val| match val {
            LpvmVal::IntLit(c) => i128::from(*c),
            LpvmVal::BoolLit(b) => i128::from(*b),
            LpvmVal::Bytes(_) => 0,
            LpvmVal::Reg(r) => reg_map
                .get(r)
                .copied()
                .map(i128::from)
                .or_else(|| eval_val_in_state(val, site).map(i128::from))
                .unwrap_or(0),
        })
        .collect()
}

fn val_singleton(val: &LpvmVal, oct: &OctDomain) -> Option<i128> {
    match val {
        LpvmVal::IntLit(c) => Some(i128::from(*c)),
        LpvmVal::BoolLit(b) => Some(i128::from(*b)),
        LpvmVal::Bytes(_) => None,
        LpvmVal::Reg(r) => match oct.var_bounds(r) {
            (Some(l), Some(u)) if l == u => Some(l),
            _ => None,
        },
    }
}

fn ceil_div_pos(a: i128, c: i128) -> i128 {
    debug_assert!(c > 0);
    -((-a).div_euclid(c))
}

fn floor_div_pos(a: i128, c: i128) -> i128 {
    debug_assert!(c > 0);
    a.div_euclid(c)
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
        if matches!(inp.ty, PlainType::Scalar(_)) {
            continue;
        }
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
                    | "unpack_cons" | "len_bytes" | "get_byte" | "freeze_buf" | "slice_bytes"
                    | "compact_bytes" => {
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
                    | "mov" | "add_int" | "sub_int" | "mul_int" | "neg_int" | "div_int"
                    | "mod_int" | "wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"
                    | "bitand_i64" | "bitor_i64" | "bitxor_i64" | "shl_i64" | "lshr_i64"
                    | "rotr_i64" | "alloc_buf" | "close_handle" | "touch_handle" => {}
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

fn seed_reg_axioms(oct: &mut OctDomain, reg: &TypedReg, machine_width: bool) {
    match &reg.ty {
        PlainType::Scalar(ScalarType::Bool) => {
            oct.add_var_ge(&reg.name, 0);
            oct.add_var_le(&reg.name, 1);
        }
        PlainType::Scalar(ScalarType::Int) => {
            oct.ensure_var(&reg.name);
            if machine_width {
                oct.add_var_ge(&reg.name, MIN_I64);
                oct.add_var_le(&reg.name, MAX_I64);
            }
        }
        PlainType::Resource(rname) => {
            if rname == "Buf" || rname == "List" || rname.starts_with("List(") {
                let m = format!("len({})", reg.name);
                oct.add_var_ge(&m, 0);
                if machine_width {
                    oct.add_var_le(&m, MAX_I64);
                }
            } else if rname == "ZipNth" || rname.starts_with("Zip") {
                let m = format!("depth({})", reg.name);
                oct.add_var_ge(&m, 0);
                if machine_width {
                    oct.add_var_le(&m, MAX_I64);
                }
            }
        }
        PlainType::Shared(inner) => {
            if matches!(inner.as_ref(), PlainType::Resource(rname) if rname == "Bytes") {
                let m = format!("len({})", reg.name);
                oct.add_var_ge(&m, 0);
                if machine_width {
                    oct.add_var_le(&m, MAX_I64);
                }
            }
        }
        _ => {}
    }
}

fn seed_atom_measure_axioms(oct: &mut OctDomain, atom: &RelAtom, machine_width: bool) {
    for lt in [&atom.lhs, &atom.rhs] {
        if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
            if v.contains('(') {
                oct.add_var_ge(&v, 0);
                if machine_width {
                    oct.add_var_le(&v, MAX_I64);
                }
            }
        }
    }
}

fn seed_input_measures_from_atom(
    oct: &mut OctDomain,
    atom: &RelAtom,
    inputs: &[TypedReg],
    machine_width: bool,
) {
    let input_names: BTreeSet<&str> = inputs.iter().map(|r| r.name.as_str()).collect();
    for lt in [&atom.lhs, &atom.rhs] {
        match lt {
            LinTerm::Base(PosTerm::Measure { measure, reg })
            | LinTerm::MeasureOffset { measure, reg, .. }
                if input_names.contains(reg.as_str()) =>
            {
                let m = format!("{}({})", measure, reg);
                oct.add_var_ge(&m, 0);
                if machine_width {
                    oct.add_var_le(&m, MAX_I64);
                }
            }
            _ => {}
        }
    }
}

fn seed_var_expr_measure_axioms(oct: &mut OctDomain, expr: &VarExpr, machine_width: bool) {
    match expr {
        VarExpr::Term(lt) => {
            if let (Some(v), _) = OctDomain::normalize_lin_term(lt) {
                if v.contains('(') {
                    oct.add_var_ge(&v, 0);
                    if machine_width {
                        oct.add_var_le(&v, MAX_I64);
                    }
                }
            }
        }
        VarExpr::Diff(a, b) => {
            for p in [a, b] {
                if let (Some(v), _) = OctDomain::normalize_pos_term(p) {
                    if v.contains('(') {
                        oct.add_var_ge(&v, 0);
                        if machine_width {
                            oct.add_var_le(&v, MAX_I64);
                        }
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

fn val_diff_bounds(lhs: &LpvmVal, rhs: &LpvmVal, psi: &OctDomain) -> (Option<i128>, Option<i128>) {
    match (lhs, rhs) {
        (LpvmVal::Reg(a), LpvmVal::Reg(b)) => psi.diff_bounds(a, b),
        _ => {
            let (l1, u1) = val_bounds(lhs, psi);
            let (l2, u2) = val_bounds(rhs, psi);
            let lo = match (l1, u2) {
                (Some(a), Some(b)) => Some(a - b),
                _ => None,
            };
            let hi = match (u1, l2) {
                (Some(a), Some(b)) => Some(a - b),
                _ => None,
            };
            (lo, hi)
        }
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
    let base_vars: Vec<String> = inst.vars().to_vec();

    // Stage formal inputs and outputs into disjoint `__fin_{i}` / `__fout_{j}` variables
    // BEFORE binding literals or actual registers (`BUG-008`: preserves pass-through
    // `formal_in == formal_out` identities such as `_id_Int(v_0 ; v_0)` and aliased
    // caller arguments `f(x_0, x_0)`).
    for (i, formal) in callee_proc.inputs.iter().enumerate() {
        equate_formal_to_staging(&mut inst, &base_vars, &formal.name, &format!("__fin_{i}"));
    }
    for (j, formal) in callee_proc.outputs.iter().enumerate() {
        equate_formal_to_staging(&mut inst, &base_vars, &formal.name, &format!("__fout_{j}"));
    }

    let mut keep_actual = BTreeSet::new();

    for (i, actual) in actual_in.iter().enumerate() {
        let fin = format!("__fin_{i}");
        match actual {
            LpvmVal::IntLit(c) => {
                inst.add_var_eq(&fin, i128::from(*c));
            }
            LpvmVal::BoolLit(b) => {
                inst.add_var_eq(&fin, i128::from(*b));
            }
            LpvmVal::Bytes(lit) => {
                let k = i128::try_from(lit.len()).unwrap_or(i128::from(i64::MAX));
                inst.add_var_eq(&format!("len({fin})"), k);
            }
            LpvmVal::Reg(act_reg) => {
                bind_staging_to_actual(&mut inst, &fin, act_reg, &mut keep_actual);
            }
        }
    }

    for (j, actual) in actual_out.iter().enumerate() {
        let fout = format!("__fout_{j}");
        bind_staging_to_actual(&mut inst, &fout, &actual.name, &mut keep_actual);
    }

    inst.retain_vars(&keep_actual);
    inst
}

fn equate_formal_to_staging(
    oct: &mut OctDomain,
    base_vars: &[String],
    formal_name: &str,
    staging: &str,
) {
    if oct.has_var(formal_name) {
        oct.add_diff_eq(staging, formal_name, 0);
    }
    let suffix = format!("({formal_name})");
    for v in base_vars {
        if let Some(prefix) = v.strip_suffix(&suffix) {
            oct.add_diff_eq(&format!("{prefix}({staging})"), v, 0);
        }
    }
}

fn bind_staging_to_actual(
    oct: &mut OctDomain,
    staging: &str,
    act_reg: &str,
    keep_actual: &mut BTreeSet<String>,
) {
    if oct.has_var(staging) {
        oct.add_diff_eq(act_reg, staging, 0);
        keep_actual.insert(act_reg.to_string());
    }
    let suffix = format!("({staging})");
    let meas_matches: Vec<String> = oct
        .vars()
        .iter()
        .filter_map(|v| v.strip_suffix(&suffix).map(str::to_string))
        .collect();
    for prefix in meas_matches {
        let act_meas = format!("{prefix}({act_reg})");
        oct.add_diff_eq(&act_meas, &format!("{prefix}({staging})"), 0);
        keep_actual.insert(act_meas);
    }
}
