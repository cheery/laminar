//! Typed Deterministic LPVM (`LPVM_L`) IR over factored complementary guard trees
//! (`specs/001-flow-to-lpvm.md` §2.1, `specs/002-reactor-ownership.md` §4, and
//! `specs/003-horn-verification.md` §1.1).

use std::fmt;

use crate::span::Span;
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
    Bytes(Vec<u8>),
}

/// Binary scalar comparison operators for factored complementary guard trees (`T02`)
/// and relational contracts (`specs/003-horn-verification.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Atomic positive term in relational contracts (`c`, `v`, or pure measure `μ(v)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PosTerm {
    Const(i64),
    Var(String),
    Measure { measure: String, reg: String },
}

/// Linear offset term (`PosTerm`, `v + c`, or `μ(v) + c`) in `Oct_≠` contracts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LinTerm {
    Base(PosTerm),
    VarOffset { reg: String, offset: i64 },
    MeasureOffset {
        measure: String,
        reg: String,
        offset: i64,
    },
}

/// Atomic relational comparison `op(lhs, rhs)` in `requires` / `ensures` formulas.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RelAtom {
    pub op: CmpOp,
    pub lhs: LinTerm,
    pub rhs: LinTerm,
}

/// Non-negative integer termination variant (`decreases VarExpr`, supporting both
/// countdown `i_0` and count-up `len(b_0) - i_0`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VarExpr {
    Term(LinTerm),
    Diff(PosTerm, PosTerm),
}

/// Declarative relational contracts on an `LPVM_L` procedure (`specs/003-horn-verification.md` §1.1).
///
/// Empty `requires` / `ensures` slices denote `true`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ProcContracts {
    pub requires: Vec<RelAtom>,
    pub ensures: Vec<RelAtom>,
    pub decreases: Option<VarExpr>,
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
    /// Compile-time relational proof obligation `assert_cmp op(lhs, rhs)` (`specs/003` §1.1).
    /// Erased in Stage 2 after Stage 1 `Oct_≠` verification; never backtracks at runtime.
    AssertCmp {
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
    },
    /// Linear-safe sum tag inspection `inspect_tag(sum_in ; tag_out, sum_out)` (`T05`).
    InspectTag {
        sum_in: String,
        tag_out: TypedReg,
        sum_out: TypedReg,
    },
    /// Left sum destructor `unpack_inl(sum_in ; [out])` under guard `tag == 0`
    /// (`out` is `None` when the left summand is unit-erased `1`, as in `1 ⊕ A`).
    UnpackInl {
        sum_in: String,
        out: Option<TypedReg>,
    },
    /// Right sum destructor `unpack_inr(sum_in ; [out])` under guard `tag != 0`
    /// (`out` is `None` when the right summand is unit-erased `1`, as in `A ⊕ 1`).
    UnpackInr {
        sum_in: String,
        out: Option<TypedReg>,
    },
    /// Left sum constructor `pack_inl([in_val] ; sum_out)`
    /// (`in_val` is `None` when constructing the `1` arm of `1 ⊕ A`, e.g., `OutLin` `omit`).
    PackInl {
        in_val: Option<LpvmVal>,
        sum_out: TypedReg,
    },
    /// Right sum constructor `pack_inr([in_val] ; sum_out)`
    /// (`in_val` is `None` when constructing the `1` arm of `A ⊕ 1`).
    PackInr {
        in_val: Option<LpvmVal>,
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

/// Top-level `LPVM_L` procedure `[contracts] name(inputs ; outputs) <- body`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LpvmProc {
    pub name: String,
    pub span: Span,
    pub contracts: ProcContracts,
    pub inputs: Vec<TypedReg>,
    pub outputs: Vec<TypedReg>,
    pub body: LpvmBody,
}

/// Complete `LPVM_L` module/program (`Prog -> Proc*`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct LpvmModule {
    pub procs: Vec<LpvmProc>,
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

    /// Constructs an immediate immutable byte-slice literal `Bytes(bytes)`.
    pub fn bytes(b: impl Into<Vec<u8>>) -> Self {
        Self::Bytes(b.into())
    }

    /// Returns the register name if this operand is `LpvmVal::Reg`.
    pub fn as_reg(&self) -> Option<&str> {
        match self {
            Self::Reg(name) => Some(name.as_str()),
            Self::IntLit(_) | Self::BoolLit(_) | Self::Bytes(_) => None,
        }
    }

    /// Returns the byte slice if this operand is `LpvmVal::Bytes`.
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Bytes(b) => Some(b.as_slice()),
            Self::Reg(_) | Self::IntLit(_) | Self::BoolLit(_) => None,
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

    /// Evaluates the scalar comparison on concrete `i64` values (with `Bool` encoded as `0`/`1`).
    pub const fn eval_i64(self, lhs: i64, rhs: i64) -> bool {
        match self {
            Self::Eq => lhs == rhs,
            Self::Ne => lhs != rhs,
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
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
            Self::AssertCmp { lhs, rhs, .. } => {
                [lhs.as_reg(), rhs.as_reg()].into_iter().flatten().collect()
            }
            Self::InspectTag { sum_in, .. }
            | Self::UnpackInl { sum_in, .. }
            | Self::UnpackInr { sum_in, .. } => vec![sum_in.as_str()],
            Self::PackInl { in_val, .. } | Self::PackInr { in_val, .. } => {
                in_val.as_ref().and_then(LpvmVal::as_reg).into_iter().collect()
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
            Self::AssertCmp { .. } => Vec::new(),
            Self::InspectTag {
                tag_out, sum_out, ..
            } => vec![tag_out, sum_out],
            Self::UnpackInl { out, .. } | Self::UnpackInr { out, .. } => out.iter().collect(),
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

impl LpvmProc {
    /// Constructs an unannotated `LpvmProc` with a synthetic span and empty contracts.
    pub fn new(
        name: impl Into<String>,
        inputs: Vec<TypedReg>,
        outputs: Vec<TypedReg>,
        body: LpvmBody,
    ) -> Self {
        let name = name.into();
        let span = Span::synthetic(name.clone());
        Self {
            name,
            span,
            contracts: ProcContracts::default(),
            inputs,
            outputs,
            body,
        }
    }

    /// Attaches an explicit source span.
    pub fn with_span(mut self, span: Span) -> Self {
        self.span = span;
        self
    }

    /// Attaches declarative relational contracts (`requires`, `ensures`, `decreases`).
    pub fn with_contracts(mut self, contracts: ProcContracts) -> Self {
        self.contracts = contracts;
        self
    }
}

/// Lowers a first-order `λ_F⁰` signature `(params, ret)` into erased `LPVM_L`
/// `(inputs, outputs)` plain type lists (`specs/001-flow-to-lpvm.md` §1.1 & §2.1):
///
/// 1. Each parameter `Pᵢ` is viewed as a lens `Aᵢ / Aᵢ'` via [`ParamType::as_flow`]
///    (desugaring value parameters `Aᵢ` to `Aᵢ / 1`).
/// 2. `inputs` collects every non-unit-erased `Aᵢ` (`!Aᵢ.is_unit_erased()`) in parameter order.
/// 3. `outputs` collects `ret` first if `!ret.is_unit_erased()`, followed by every
///    non-unit-erased residual `Aᵢ'` (`!Aᵢ'.is_unit_erased()`) in parameter order.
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

fn fmt_byte_literal(f: &mut fmt::Formatter<'_>, bytes: &[u8]) -> fmt::Result {
    f.write_str("b\"")?;
    for &b in bytes {
        match b {
            b'\n' => f.write_str("\\n")?,
            b'\r' => f.write_str("\\r")?,
            b'\t' => f.write_str("\\t")?,
            b'\0' => f.write_str("\\0")?,
            b'\\' => f.write_str("\\\\")?,
            b'"' => f.write_str("\\\"")?,
            0x20..=0x7E => write!(f, "{}", b as char)?,
            other => write!(f, "\\x{:02x}", other)?,
        }
    }
    f.write_str("\"")
}

/// Formats an immutable byte-slice payload in Laminar's canonical deterministic
/// `b"..."` spelling (`specs/006-byte-literals.md` §3.1).
pub fn format_byte_literal(bytes: &[u8]) -> String {
    struct ByteLitFmt<'a>(&'a [u8]);
    impl fmt::Display for ByteLitFmt<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt_byte_literal(f, self.0)
        }
    }
    ByteLitFmt(bytes).to_string()
}

impl fmt::Display for LpvmVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reg(name) => f.write_str(name),
            Self::IntLit(n) => write!(f, "{}", n),
            Self::BoolLit(b) => write!(f, "{}", b),
            Self::Bytes(bytes) => fmt_byte_literal(f, bytes),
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

impl fmt::Display for PosTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(c) => write!(f, "{}", c),
            Self::Var(v) => f.write_str(v),
            Self::Measure { measure, reg } => write!(f, "{}({})", measure, reg),
        }
    }
}

impl fmt::Display for LinTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Base(p) => write!(f, "{}", p),
            Self::VarOffset { reg, offset } => {
                if *offset >= 0 {
                    write!(f, "{} + {}", reg, offset)
                } else {
                    write!(f, "{} - {}", reg, -offset)
                }
            }
            Self::MeasureOffset {
                measure,
                reg,
                offset,
            } => {
                if *offset >= 0 {
                    write!(f, "{}({}) + {}", measure, reg, offset)
                } else {
                    write!(f, "{}({}) - {}", measure, reg, -offset)
                }
            }
        }
    }
}

impl fmt::Display for RelAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}({}, {})", self.op, self.lhs, self.rhs)
    }
}

impl fmt::Display for VarExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Term(t) => write!(f, "{}", t),
            Self::Diff(lhs, rhs) => write!(f, "{} - {}", lhs, rhs),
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
            Self::AssertCmp { op, lhs, rhs } => write!(f, "assert_cmp {}({}, {})", op, lhs, rhs),
            Self::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => write!(f, "inspect_tag({} ; {}, {})", sum_in, tag_out, sum_out),
            Self::UnpackInl {
                sum_in,
                out: Some(out),
            } => write!(f, "unpack_inl({} ; {})", sum_in, out),
            Self::UnpackInl { sum_in, out: None } => write!(f, "unpack_inl({} ; )", sum_in),
            Self::UnpackInr {
                sum_in,
                out: Some(out),
            } => write!(f, "unpack_inr({} ; {})", sum_in, out),
            Self::UnpackInr { sum_in, out: None } => write!(f, "unpack_inr({} ; )", sum_in),
            Self::PackInl {
                in_val: Some(v),
                sum_out,
            } => write!(f, "pack_inl({} ; {})", v, sum_out),
            Self::PackInl {
                in_val: None,
                sum_out,
            } => write!(f, "pack_inl( ; {})", sum_out),
            Self::PackInr {
                in_val: Some(v),
                sum_out,
            } => write!(f, "pack_inr({} ; {})", v, sum_out),
            Self::PackInr {
                in_val: None,
                sum_out,
            } => write!(f, "pack_inr( ; {})", sum_out),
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

fn fmt_conj(f: &mut fmt::Formatter<'_>, atoms: &[RelAtom]) -> fmt::Result {
    for (idx, a) in atoms.iter().enumerate() {
        if idx > 0 {
            f.write_str(" ∧ ")?;
        }
        write!(f, "{}", a)?;
    }
    Ok(())
}

impl fmt::Display for LpvmProc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.contracts.requires.is_empty() {
            f.write_str("requires ")?;
            fmt_conj(f, &self.contracts.requires)?;
            f.write_str("\n")?;
        }
        if !self.contracts.ensures.is_empty() {
            f.write_str("ensures  ")?;
            fmt_conj(f, &self.contracts.ensures)?;
            f.write_str("\n")?;
        }
        if let Some(dec) = &self.contracts.decreases {
            writeln!(f, "decreases {}", dec)?;
        }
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
        lower_proc_signature, CmpOp, LinTerm, LpvmBody, LpvmGoal, LpvmProc, LpvmVal, PosTerm,
        ProcContracts, RelAtom, TypedReg, VarExpr,
    };
    use crate::types::{FlowType, ParamType, PlainType};

    #[test]
    fn cmp_op_complement_is_involutive_and_eval_consistent() {
        for op in CmpOp::ALL {
            let neg = op.complement();
            assert_ne!(op, neg);
            assert_eq!(neg.complement(), op);
            for a in [-2, 0, 3] {
                for b in [-2, 0, 3] {
                    assert_eq!(op.eval_i64(a, b), !neg.eval_i64(a, b));
                }
            }
        }
    }

    #[test]
    fn signature_lowering_erases_unit_and_threads_flow_residuals() {
        let buf = PlainType::resource("Buf");
        let bytes = PlainType::shared(PlainType::resource("Bytes"));

        let (in_append, out_append) = lower_proc_signature(
            &[
                ParamType::Flow(FlowType::invariant(buf.clone())),
                ParamType::value(PlainType::int()),
            ],
            &PlainType::unit(),
        );
        assert_eq!(in_append, vec![buf.clone(), PlainType::int()]);
        assert_eq!(out_append, vec![buf.clone()]);

        let (in_pkt, out_pkt) = lower_proc_signature(
            &[
                ParamType::value(buf.clone()),
                ParamType::value(PlainType::int()),
            ],
            &bytes,
        );
        assert_eq!(in_pkt, vec![buf.clone(), PlainType::int()]);
        assert_eq!(out_pkt, vec![bytes]);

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

        let proc_ir = LpvmProc::new(
            "build_packet",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("x_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", shared_bytes.clone())],
            LpvmBody::done(vec![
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
        );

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
                out: Some(TypedReg::new("left_0", buf.clone())),
            },
            LpvmGoal::Call {
                callee: "append_int".into(),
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
            LpvmGoal::Call {
                callee: "append_int".into(),
                inputs: vec![LpvmVal::reg("right_0"), LpvmVal::IntLit(2)],
                outputs: vec![TypedReg::new("right_1", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("right_1")),
                sum_out: TypedReg::new("e_out", either_buf.clone()),
            },
        ]);

        let proc_ir = LpvmProc::new(
            "pad_either",
            vec![
                TypedReg::new("e_0", either_buf.clone()),
                TypedReg::new("log_0", buf.clone()),
            ],
            vec![
                TypedReg::new("e_out", either_buf.clone()),
                TypedReg::new("log_1", buf.clone()),
            ],
            LpvmBody::switch_cmp(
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
        );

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
    fn unit_erased_sum_ops_assert_cmp_and_contracts_format_and_query_cleanly() {
        let buf = PlainType::resource("Buf");
        let maybe_buf = PlainType::sum(PlainType::unit(), buf.clone());

        let pack_absent = LpvmGoal::PackInl {
            in_val: None,
            sum_out: TypedReg::new("pkt_0", maybe_buf),
        };
        assert_eq!(pack_absent.to_string(), "pack_inl( ; pkt_0 : 1 ⊕ Buf)");
        assert!(pack_absent.input_regs().is_empty());
        assert_eq!(pack_absent.defined_regs().len(), 1);

        let unpack_absent = LpvmGoal::UnpackInl {
            sum_in: "pkt_1".into(),
            out: None,
        };
        assert_eq!(unpack_absent.to_string(), "unpack_inl(pkt_1 ; )");
        assert_eq!(unpack_absent.input_regs(), vec!["pkt_1"]);
        assert!(unpack_absent.defined_regs().is_empty());

        let assert_goal = LpvmGoal::AssertCmp {
            op: CmpOp::Lt,
            lhs: LpvmVal::reg("idx_0"),
            rhs: LpvmVal::reg("n_0"),
        };
        assert_eq!(assert_goal.to_string(), "assert_cmp <(idx_0, n_0)");
        assert_eq!(assert_goal.input_regs(), vec!["idx_0", "n_0"]);
        assert!(assert_goal.defined_regs().is_empty());

        let proc_with_contracts = LpvmProc::new(
            "check_slot",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("idx_0", PlainType::int()),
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
                assert_goal,
            ]),
        )
        .with_contracts(ProcContracts {
            requires: vec![RelAtom {
                op: CmpOp::Le,
                lhs: LinTerm::Base(PosTerm::Const(1)),
                rhs: LinTerm::Base(PosTerm::Measure {
                    measure: "len".into(),
                    reg: "b_0".into(),
                }),
            }],
            ensures: vec![],
            decreases: Some(VarExpr::Term(LinTerm::Base(PosTerm::Var("idx_0".into())))),
        });

        let rendered = proc_with_contracts.to_string();
        assert!(rendered.starts_with("requires <=(1, len(b_0))\ndecreases idx_0\ncheck_slot("));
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
            pair_out: TypedReg::new("p_0", pair_ty),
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

        let noop_proc = LpvmProc::new(
            "noop",
            vec![TypedReg::new("h_0", handle.clone())],
            vec![TypedReg::new("h_0", handle)],
            LpvmBody::done(vec![]),
        );
        assert_eq!(
            noop_proc.to_string(),
            "noop(h_0 : Handle ; h_0 : Handle) <- ε."
        );
    }

    #[test]
    fn bytes_lpvm_val_canonical_display_and_register_queries() {
        use super::format_byte_literal;

        let empty = LpvmVal::bytes([]);
        assert_eq!(empty.to_string(), "b\"\"");
        assert_eq!(empty.as_reg(), None);
        assert_eq!(empty.as_bytes(), Some(&[][..]));

        let lam_magic = LpvmVal::bytes(b"LAM\x01".as_slice());
        assert_eq!(lam_magic.to_string(), "b\"LAM\\x01\"");
        assert_eq!(lam_magic.as_reg(), None);
        assert_eq!(lam_magic.as_bytes(), Some(b"LAM\x01".as_slice()));

        let png_sig = LpvmVal::bytes(b"\x89PNG\r\n\x1a\n".as_slice());
        assert_eq!(png_sig.to_string(), "b\"\\x89PNG\\r\\n\\x1a\\n\"");

        let escapes = LpvmVal::bytes([b'\\', b'"', b'\0', b'\t', b' ', b'~', 0x7F, 0xFF]);
        assert_eq!(escapes.to_string(), "b\"\\\\\\\"\\0\\t ~\\x7f\\xff\"");
        assert_eq!(
            format_byte_literal(&[b'\\', b'"', b'\0', b'\t', b' ', b'~', 0x7F, 0xFF]),
            "b\"\\\\\\\"\\0\\t ~\\x7f\\xff\""
        );

        let reg_v = LpvmVal::reg("hdr_0");
        assert_eq!(reg_v.as_bytes(), None);
        assert_eq!(LpvmVal::IntLit(4).as_bytes(), None);
        assert_eq!(LpvmVal::BoolLit(true).as_bytes(), None);

        let shared_bytes = PlainType::shared(PlainType::resource("Bytes"));
        let const_goal = LpvmGoal::PrimOp {
            op: "const_bytes".into(),
            inputs: vec![lam_magic],
            outputs: vec![TypedReg::new("hdr_0", shared_bytes)],
        };
        assert_eq!(
            const_goal.to_string(),
            "const_bytes(b\"LAM\\x01\" ; hdr_0 : !Bytes)"
        );
        assert!(const_goal.input_regs().is_empty());
        assert_eq!(const_goal.defined_regs().len(), 1);
    }
}
