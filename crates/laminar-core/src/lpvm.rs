//! Typed Deterministic LPVM (`LPVM_L`) IR over factored complementary guard trees
//! (`specs/001-flow-to-lpvm.md` §2.1).

use std::fmt;

use crate::types::{ParamType, PlainType};

/// Typed LPVM register (`v : A`), where `A` is always a plain non-`1` ground/closure type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypedReg {
    pub name: String,
    pub ty: PlainType,
}

/// Immediate operand or register reference in an `LPVM_L` goal or guard.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LpvmVal {
    Reg(String),
    IntLit(i64),
    BoolLit(bool),
}

/// Binary scalar comparison operators for factored complementary guard trees (`T02`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Single-moded deterministic Horn goal in `LPVM_L`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LpvmGoal {
    /// Pure or linear built-in primitive operation `op(inputs ; outputs)`.
    PrimOp {
        op: String,
        inputs: Vec<LpvmVal>,
        outputs: Vec<TypedReg>,
    },
    /// First-order procedure call `callee(inputs ; outputs)`.
    Call {
        callee: String,
        inputs: Vec<LpvmVal>,
        outputs: Vec<TypedReg>,
    },
    /// Linear-safe sum tag inspection `inspect_tag(sum_in ; tag_out, sum_out)` (`T05`).
    InspectTag {
        sum_in: String,
        tag_out: TypedReg,
        sum_out: TypedReg,
    },
    /// Left sum destructor `unpack_inl(sum_in ; out)` under guard `tag == 0`.
    UnpackInl {
        sum_in: String,
        out: TypedReg,
    },
    /// Right sum destructor `unpack_inr(sum_in ; out)` under guard `tag != 0`.
    UnpackInr {
        sum_in: String,
        out: TypedReg,
    },
    /// Left sum constructor `pack_inl(in_val ; sum_out)`.
    PackInl {
        in_val: LpvmVal,
        sum_out: TypedReg,
    },
    /// Right sum constructor `pack_inr(in_val ; sum_out)`.
    PackInr {
        in_val: LpvmVal,
        sum_out: TypedReg,
    },
    /// Multiplicative pair constructor `pack_pair(left, right ; pair_out)`.
    PackPair {
        left: LpvmVal,
        right: LpvmVal,
        pair_out: TypedReg,
    },
    /// Multiplicative pair destructor `unpack_pair(pair_in ; left_out, right_out)`.
    UnpackPair {
        pair_in: String,
        left_out: TypedReg,
        right_out: TypedReg,
    },
}

/// Sequence of sequential goals terminated by a leaf or complementary guard fork.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LpvmBody {
    pub goals: Vec<LpvmGoal>,
    pub end: LpvmEnd,
}

/// Tail of a factored `LPVM_L` guard tree (`ε` leaf or `switch_cmp` fork).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LpvmEnd {
    Done,
    SwitchCmp {
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
        on_true: Box<LpvmBody>,
        on_false: Box<LpvmBody>,
    },
}

/// Top-level `LPVM_L` procedure `name(inputs ; outputs) <- body`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LpvmProc {
    pub name: String,
    pub inputs: Vec<TypedReg>,
    pub outputs: Vec<TypedReg>,
    pub body: LpvmBody,
}

impl TypedReg {
    /// Constructs a typed register `name : ty`.
    pub fn new(name: impl Into<String>, ty: PlainType) -> Self {
        Self {
            name: name.into(),
            ty,
        }
    }
}

impl LpvmVal {
    /// Constructs a register operand `Reg(name)`.
    pub fn reg(name: impl Into<String>) -> Self {
        Self::Reg(name.into())
    }

    /// Returns the register name if this operand is `LpvmVal::Reg`.
    pub fn as_reg(&self) -> Option<&str> {
        match self {
            Self::Reg(name) => Some(name.as_str()),
            Self::IntLit(_) | Self::BoolLit(_) => None,
        }
    }
}

impl CmpOp {
    /// All six scalar comparison operators in canonical order.
    pub const ALL: [Self; 6] = [Self::Eq, Self::Ne, Self::Lt, Self::Le, Self::Gt, Self::Ge];

    /// Exact logical negation (`¬⊘`) enforcing mutually exclusive, exhaustive
    /// complementary Horn guards (`T02`): `Eq <-> Ne`, `Lt <-> Ge`, `Le <-> Gt`.
    pub const fn complement(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Ge => Self::Lt,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
        }
    }
}

impl LpvmGoal {
    /// Returns all register names read as inputs by this goal in left-to-right order.
    pub fn input_regs(&self) -> Vec<&str> {
        match self {
            Self::PrimOp { inputs, .. } | Self::Call { inputs, .. } => {
                inputs.iter().filter_map(LpvmVal::as_reg).collect()
            }
            Self::InspectTag { sum_in, .. }
            | Self::UnpackInl { sum_in, .. }
            | Self::UnpackInr { sum_in, .. } => vec![sum_in.as_str()],
            Self::PackInl { in_val, .. } | Self::PackInr { in_val, .. } => {
                in_val.as_reg().into_iter().collect()
            }
            Self::PackPair { left, right, .. } => {
                [left.as_reg(), right.as_reg()].into_iter().flatten().collect()
            }
            Self::UnpackPair { pair_in, .. } => vec![pair_in.as_str()],
        }
    }

    /// Returns all typed registers defined as outputs by this goal in left-to-right order.
    pub fn defined_regs(&self) -> Vec<&TypedReg> {
        match self {
            Self::PrimOp { outputs, .. } | Self::Call { outputs, .. } => outputs.iter().collect(),
            Self::InspectTag {
                tag_out, sum_out, ..
            } => vec![tag_out, sum_out],
            Self::UnpackInl { out, .. } | Self::UnpackInr { out, .. } => vec![out],
            Self::PackInl { sum_out, .. } | Self::PackInr { sum_out, .. } => vec![sum_out],
            Self::PackPair { pair_out, .. } => vec![pair_out],
            Self::UnpackPair {
                left_out,
                right_out,
                ..
            } => vec![left_out, right_out],
        }
    }
}

impl LpvmBody {
    /// Constructs a straight-line leaf body ending in `LpvmEnd::Done`.
    pub fn done(goals: Vec<LpvmGoal>) -> Self {
        Self {
            goals,
            end: LpvmEnd::Done,
        }
    }

    /// Constructs a body ending in a complementary binary guard fork `switch_cmp`.
    pub fn switch_cmp(
        goals: Vec<LpvmGoal>,
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
        on_true: LpvmBody,
        on_false: LpvmBody,
    ) -> Self {
        Self {
            goals,
            end: LpvmEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true: Box::new(on_true),
                on_false: Box::new(on_false),
            },
        }
    }

    fn fmt_indented(&self, f: &mut fmt::Formatter<'_>, indent: usize) -> fmt::Result {
        let pad = " ".repeat(indent);
        match &self.end {
            LpvmEnd::Done => {
                if self.goals.is_empty() {
                    write!(f, "{}ε", pad)
                } else {
                    for (idx, goal) in self.goals.iter().enumerate() {
                        if idx > 0 {
                            f.write_str(",\n")?;
                        }
                        write!(f, "{}{}", pad, goal)?;
                    }
                    Ok(())
                }
            }
            LpvmEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true,
                on_false,
            } => {
                for goal in &self.goals {
                    writeln!(f, "{}{},", pad, goal)?;
                }
                writeln!(f, "{}switch_cmp {}({}, {}) {{", pad, op, lhs, rhs)?;
                writeln!(f, "{}  true:", pad)?;
                on_true.fmt_indented(f, indent + 4)?;
                f.write_str("\n")?;
                writeln!(f, "{}  false:", pad)?;
                on_false.fmt_indented(f, indent + 4)?;
                f.write_str("\n")?;
                write!(f, "{}}}", pad)
            }
        }
    }
}

/// Lowers a first-order `λ_F⁰` signature `(params, ret)` into erased `LPVM_L`
/// `(inputs, outputs)` plain type lists (`specs/001-flow-to-lpvm.md` §1.1 & §2.1):
///
/// 1. Each parameter `Pᵢ` is viewed as a lens `Aᵢ / Aᵢ'` via [`ParamType::as_flow`]
///    (desugaring value parameters `Aᵢ` to `Aᵢ / 1`).
/// 2. `inputs` collects every non-unit-erased `Aᵢ` (`!Aᵢ.is_unit_erased()`) in parameter order.
/// 3. `outputs` collects `ret` first if `!ret.is_unit_erased()`, followed by every
///    non-unit-erased residual `Aᵢ'` (`!Aᵢ'.is_unit_erased()`) in parameter order
///    (matching `specs/000-spec-standard.md` `POS-02` and `specs/001-flow-to-lpvm.md` `POS-01`/`POS-03`).
pub fn lower_proc_signature(
    params: &[ParamType],
    ret: &PlainType,
) -> (Vec<PlainType>, Vec<PlainType>) {
    let mut inputs = Vec::new();
    let mut residuals = Vec::new();

    for param in params {
        let flow = param.as_flow();
        if !flow.before.is_unit_erased() {
            inputs.push(flow.before);
        }
        if !flow.after.is_unit_erased() {
            residuals.push(flow.after);
        }
    }

    let mut outputs = Vec::new();
    if !ret.is_unit_erased() {
        outputs.push(ret.clone());
    }
    outputs.extend(residuals);

    (inputs, outputs)
}

fn fmt_io_sig<I, O>(f: &mut fmt::Formatter<'_>, inputs: &[I], outputs: &[O]) -> fmt::Result
where
    I: fmt::Display,
    O: fmt::Display,
{
    f.write_str("(")?;
    for (idx, inp) in inputs.iter().enumerate() {
        if idx > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{}", inp)?;
    }
    if !inputs.is_empty() {
        f.write_str(" ")?;
    }
    f.write_str("; ")?;
    for (idx, out) in outputs.iter().enumerate() {
        if idx > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{}", out)?;
    }
    f.write_str(")")
}

impl fmt::Display for TypedReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} : {}", self.name, self.ty)
    }
}

impl fmt::Display for LpvmVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reg(name) => f.write_str(name),
            Self::IntLit(n) => write!(f, "{}", n),
            Self::BoolLit(b) => write!(f, "{}", b),
        }
    }
}

impl fmt::Display for CmpOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Eq => f.write_str("=="),
            Self::Ne => f.write_str("!="),
            Self::Lt => f.write_str("<"),
            Self::Le => f.write_str("<="),
            Self::Gt => f.write_str(">"),
            Self::Ge => f.write_str(">="),
        }
    }
}

impl fmt::Display for LpvmGoal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                f.write_str(op)?;
                fmt_io_sig(f, inputs, outputs)
            }
            Self::Call {
                callee,
                inputs,
                outputs,
            } => {
                f.write_str(callee)?;
                fmt_io_sig(f, inputs, outputs)
            }
            Self::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => write!(f, "inspect_tag({} ; {}, {})", sum_in, tag_out, sum_out),
            Self::UnpackInl { sum_in, out } => write!(f, "unpack_inl({} ; {})", sum_in, out),
            Self::UnpackInr { sum_in, out } => write!(f, "unpack_inr({} ; {})", sum_in, out),
            Self::PackInl { in_val, sum_out } => write!(f, "pack_inl({} ; {})", in_val, sum_out),
            Self::PackInr { in_val, sum_out } => write!(f, "pack_inr({} ; {})", in_val, sum_out),
            Self::PackPair {
                left,
                right,
                pair_out,
            } => write!(f, "pack_pair({}, {} ; {})", left, right, pair_out),
            Self::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } => write!(
                f,
                "unpack_pair({} ; {}, {})",
                pair_in, left_out, right_out
            ),
        }
    }
}

impl fmt::Display for LpvmProc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)?;
        fmt_io_sig(f, &self.inputs, &self.outputs)?;
        if self.body.goals.is_empty() && matches!(self.body.end, LpvmEnd::Done) {
            f.write_str(" <- ε.")
        } else {
            f.write_str(" <-\n")?;
            self.body.fmt_indented(f, 2)?;
            f.write_str(".")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        lower_proc_signature, CmpOp, LpvmBody, LpvmGoal, LpvmProc, LpvmVal, TypedReg,
    };
    use crate::types::{FlowType, ParamType, PlainType};

    #[test]
    fn cmp_op_complement_is_involutive_and_distinct_for_all_six_ops() {
        assert_eq!(CmpOp::Eq.complement(), CmpOp::Ne);
        assert_eq!(CmpOp::Ne.complement(), CmpOp::Eq);
        assert_eq!(CmpOp::Lt.complement(), CmpOp::Ge);
        assert_eq!(CmpOp::Ge.complement(), CmpOp::Lt);
        assert_eq!(CmpOp::Le.complement(), CmpOp::Gt);
        assert_eq!(CmpOp::Gt.complement(), CmpOp::Le);

        for op in CmpOp::ALL {
            let neg = op.complement();
            assert_ne!(op, neg);
            assert_eq!(neg.complement(), op);
        }
    }

    #[test]
    fn signature_lowering_erases_unit_and_threads_flow_residuals() {
        let buf = PlainType::resource("Buf");
        let bytes = PlainType::shared(PlainType::resource("Bytes"));

        // `append_int(b: Buf/Buf, x: Int) -> 1`  ==>  `(Buf, Int ; Buf)`
        let (in_append, out_append) = lower_proc_signature(
            &[
                ParamType::Flow(FlowType::invariant(buf.clone())),
                ParamType::value(PlainType::int()),
            ],
            &PlainType::unit(),
        );
        assert_eq!(in_append, vec![buf.clone(), PlainType::int()]);
        assert_eq!(out_append, vec![buf.clone()]);

        // `build_packet(b: Buf, x: Int) -> !Bytes`  ==>  `(Buf, Int ; !Bytes)`
        let (in_pkt, out_pkt) = lower_proc_signature(
            &[
                ParamType::value(buf.clone()),
                ParamType::value(PlainType::int()),
            ],
            &bytes,
        );
        assert_eq!(in_pkt, vec![buf.clone(), PlainType::int()]);
        assert_eq!(out_pkt, vec![bytes]);

        // `pad_either(either: (Buf ⊕ Buf)/(Buf ⊕ Buf), log: Buf/Buf) -> 1`
        //   ==> `(Buf ⊕ Buf, Buf ; Buf ⊕ Buf, Buf)`
        let either_buf = PlainType::sum(buf.clone(), buf.clone());
        let (in_pad, out_pad) = lower_proc_signature(
            &[
                ParamType::Flow(FlowType::invariant(either_buf.clone())),
                ParamType::Flow(FlowType::invariant(buf.clone())),
            ],
            &PlainType::unit(),
        );
        assert_eq!(in_pad, vec![either_buf.clone(), buf.clone()]);
        assert_eq!(out_pad, vec![either_buf, buf]);

        // `count_lines(h: Handle/Handle) -> Int` (`specs/000` POS-02) ==> `(Handle ; Int, Handle)`
        let handle = PlainType::resource("Handle");
        let (in_cnt, out_cnt) = lower_proc_signature(
            &[ParamType::Flow(FlowType::invariant(handle.clone()))],
            &PlainType::int(),
        );
        assert_eq!(in_cnt, vec![handle.clone()]);
        assert_eq!(out_cnt, vec![PlainType::int(), handle]);
    }

    #[test]
    fn pos_01_build_packet_renders_canonical_lpvm_l() {
        let buf = PlainType::resource("Buf");
        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));

        let proc_ir = LpvmProc {
            name: "build_packet".into(),
            inputs: vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("x_0", PlainType::int()),
            ],
            outputs: vec![TypedReg::new("out_0", shared_bytes.clone())],
            body: LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("t_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("b_2", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_2")],
                    outputs: vec![TypedReg::new("out_0", shared_bytes)],
                },
            ]),
        };

        assert_eq!(
            proc_ir.to_string(),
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
    fn pos_03_pad_either_renders_capability_threaded_switch_cmp() {
        let buf = PlainType::resource("Buf");
        let either_buf = PlainType::sum(buf.clone(), buf.clone());

        let on_true = LpvmBody::done(vec![
            LpvmGoal::UnpackInl {
                sum_in: "e_1".into(),
                out: TypedReg::new("left_0", buf.clone()),
            },
            LpvmGoal::Call {
                callee: "append_int".into(),
                inputs: vec![LpvmVal::reg("left_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("left_1", buf.clone())],
            },
            LpvmGoal::PackInl {
                in_val: LpvmVal::reg("left_1"),
                sum_out: TypedReg::new("e_out", either_buf.clone()),
            },
        ]);

        let on_false = LpvmBody::done(vec![
            LpvmGoal::UnpackInr {
                sum_in: "e_1".into(),
                out: TypedReg::new("right_0", buf.clone()),
            },
            LpvmGoal::Call {
                callee: "append_int".into(),
                inputs: vec![LpvmVal::reg("right_0"), LpvmVal::IntLit(2)],
                outputs: vec![TypedReg::new("right_1", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: LpvmVal::reg("right_1"),
                sum_out: TypedReg::new("e_out", either_buf.clone()),
            },
        ]);

        let proc_ir = LpvmProc {
            name: "pad_either".into(),
            inputs: vec![
                TypedReg::new("e_0", either_buf.clone()),
                TypedReg::new("log_0", buf.clone()),
            ],
            outputs: vec![
                TypedReg::new("e_out", either_buf.clone()),
                TypedReg::new("log_1", buf.clone()),
            ],
            body: LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::Call {
                        callee: "append_int".into(),
                        inputs: vec![LpvmVal::reg("log_0"), LpvmVal::IntLit(0)],
                        outputs: vec![TypedReg::new("log_1", buf)],
                    },
                    LpvmGoal::InspectTag {
                        sum_in: "e_0".into(),
                        tag_out: TypedReg::new("tag_0", PlainType::int()),
                        sum_out: TypedReg::new("e_1", either_buf),
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("tag_0"),
                LpvmVal::IntLit(0),
                on_true,
                on_false,
            ),
        };

        assert_eq!(
            proc_ir.to_string(),
            concat!(
                "pad_either(e_0 : Buf ⊕ Buf, log_0 : Buf ; e_out : Buf ⊕ Buf, log_1 : Buf) <-\n",
                "  append_int(log_0, 0 ; log_1 : Buf),\n",
                "  inspect_tag(e_0 ; tag_0 : Int, e_1 : Buf ⊕ Buf),\n",
                "  switch_cmp ==(tag_0, 0) {\n",
                "    true:\n",
                "      unpack_inl(e_1 ; left_0 : Buf),\n",
                "      append_int(left_0, 1 ; left_1 : Buf),\n",
                "      pack_inl(left_1 ; e_out : Buf ⊕ Buf)\n",
                "    false:\n",
                "      unpack_inr(e_1 ; right_0 : Buf),\n",
                "      append_int(right_0, 2 ; right_1 : Buf),\n",
                "      pack_inr(right_1 ; e_out : Buf ⊕ Buf)\n",
                "  }."
            )
        );
    }

    #[test]
    fn goal_register_queries_track_inputs_and_outputs_uniformly() {
        let buf = PlainType::resource("Buf");
        let either_buf = PlainType::sum(buf.clone(), buf.clone());
        let pair_ty = PlainType::tensor(buf.clone(), PlainType::int());

        let inspect = LpvmGoal::InspectTag {
            sum_in: "e_0".into(),
            tag_out: TypedReg::new("tag_0", PlainType::int()),
            sum_out: TypedReg::new("e_1", either_buf),
        };
        assert_eq!(inspect.input_regs(), vec!["e_0"]);
        assert_eq!(
            inspect
                .defined_regs()
                .into_iter()
                .map(|r| r.name.as_str())
                .collect::<Vec<_>>(),
            vec!["tag_0", "e_1"]
        );

        let pack_pair = LpvmGoal::PackPair {
            left: LpvmVal::reg("b_0"),
            right: LpvmVal::IntLit(7),
            pair_out: TypedReg::new("p_0", pair_ty.clone()),
        };
        assert_eq!(pack_pair.input_regs(), vec!["b_0"]);
        assert_eq!(pack_pair.defined_regs().len(), 1);

        let unpack_pair = LpvmGoal::UnpackPair {
            pair_in: "p_0".into(),
            left_out: TypedReg::new("b_1", buf),
            right_out: TypedReg::new("n_0", PlainType::int()),
        };
        assert_eq!(unpack_pair.input_regs(), vec!["p_0"]);
        assert_eq!(
            unpack_pair
                .defined_regs()
                .into_iter()
                .map(|r| r.name.as_str())
                .collect::<Vec<_>>(),
            vec!["b_1", "n_0"]
        );
    }

    #[test]
    fn empty_input_and_output_lists_format_cleanly() {
        let handle = PlainType::resource("Handle");
        let close_goal = LpvmGoal::Call {
            callee: "close".into(),
            inputs: vec![LpvmVal::reg("h_1")],
            outputs: vec![],
        };
        assert_eq!(close_goal.to_string(), "close(h_1 ; )");

        let seed_goal = LpvmGoal::PrimOp {
            op: "const_zero".into(),
            inputs: vec![],
            outputs: vec![TypedReg::new("x_0", PlainType::int())],
        };
        assert_eq!(seed_goal.to_string(), "const_zero(; x_0 : Int)");

        let noop_proc = LpvmProc {
            name: "noop".into(),
            inputs: vec![TypedReg::new("h_0", handle.clone())],
            outputs: vec![TypedReg::new("h_0", handle)],
            body: LpvmBody::done(vec![]),
        };
        assert_eq!(
            noop_proc.to_string(),
            "noop(h_0 : Handle ; h_0 : Handle) <- ε."
        );
    }
}
