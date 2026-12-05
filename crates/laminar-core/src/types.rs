//! Core `λ_F⁰` plain types, flow lens types, and `Unrestricted` modality
//! (`specs/001-flow-to-lpvm.md` §1.1).

use std::fmt;

/// Primitive unrestricted scalar types (`1`, `Int`, `Bool`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarType {
    Unit,
    Int,
    Bool,
}

/// First-class plain ground or function types (`A, B, C` in `λ_F⁰` and `LPVM_L`).
///
/// Flow slashes (`A / B`) are forbidden inside [`PlainType::Tensor`],
/// [`PlainType::Sum`], [`PlainType::Shared`], and [`PlainType::Resource`]; they
/// appear strictly at procedure boundaries ([`ParamType`], [`RetType`]) and
/// local lens judgments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PlainType {
    /// Primitive scalar (`1`, `Int`, `Bool`).
    Scalar(ScalarType),
    /// Uninhabited empty type (`0`).
    Empty,
    /// Opaque linear resource (`R`, e.g., `"Buf"`, `"Handle"`).
    Resource(String),
    /// Multiplicative linear pair (`A ⊗ B`).
    Tensor(Box<PlainType>, Box<PlainType>),
    /// Additive tagged sum (`A ⊕ B`).
    Sum(Box<PlainType>, Box<PlainType>),
    /// Exponential sharable/unrestricted modality (`!A`).
    Shared(Box<PlainType>),
    /// Uncurried multi-parameter procedure/closure type (`Fn(Param*, Ret)`).
    Fn {
        params: Vec<ParamType>,
        ret: Box<RetType>,
    },
}

/// Heterogeneous linear lens / flow type (`A / B`: consumes `A`, leaves residual `B`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FlowType {
    pub before: PlainType,
    pub after: PlainType,
}

/// Procedure parameter slot (`A` sugar for `A / 1`, or explicit lens `A / A'`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamType {
    Value(PlainType),
    Flow(FlowType),
}

/// Procedure return slot (plain value `A` or returned lens `A / B`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RetType {
    Plain(PlainType),
    Flow(FlowType),
}

impl PlainType {
    /// Returns the unit scalar type `1`.
    pub const fn unit() -> Self {
        Self::Scalar(ScalarType::Unit)
    }

    /// Returns the integer scalar type `Int`.
    pub const fn int() -> Self {
        Self::Scalar(ScalarType::Int)
    }

    /// Returns the boolean scalar type `Bool`.
    pub const fn bool_ty() -> Self {
        Self::Scalar(ScalarType::Bool)
    }

    /// Constructs an opaque linear resource type `R`.
    pub fn resource(name: impl Into<String>) -> Self {
        Self::Resource(name.into())
    }

    /// Constructs a multiplicative pair `A ⊗ B`.
    pub fn tensor(lhs: PlainType, rhs: PlainType) -> Self {
        Self::Tensor(Box::new(lhs), Box::new(rhs))
    }

    /// Constructs an additive sum `A ⊕ B`.
    pub fn sum(lhs: PlainType, rhs: PlainType) -> Self {
        Self::Sum(Box::new(lhs), Box::new(rhs))
    }

    /// Constructs an unrestricted shared type `!A`.
    pub fn shared(inner: PlainType) -> Self {
        Self::Shared(Box::new(inner))
    }

    /// Constructs an uncurried function type `Fn(params, ret)`.
    pub fn func(params: Vec<ParamType>, ret: RetType) -> Self {
        Self::Fn {
            params,
            ret: Box::new(ret),
        }
    }

    /// Decidable `Unrestricted(A)` predicate (`specs/001-flow-to-lpvm.md` §1.1).
    ///
    /// Values satisfying `is_unrestricted()` admit silent contraction (multiple
    /// LPVM register reads) and silent weakening (zero-op drop at scope exit).
    /// Values with `!is_unrestricted()` obey strict single-consumer linearity.
    pub fn is_unrestricted(&self) -> bool {
        match self {
            Self::Scalar(_) | Self::Empty | Self::Shared(_) => true,
            Self::Resource(_) | Self::Fn { .. } => false,
            Self::Tensor(lhs, rhs) | Self::Sum(lhs, rhs) => {
                lhs.is_unrestricted() && rhs.is_unrestricted()
            }
        }
    }

    /// Convenience negation `!self.is_unrestricted()` (`¬Unrestricted(A)`).
    pub fn is_linear(&self) -> bool {
        !self.is_unrestricted()
    }

    /// Returns `true` iff this type is `1` (`Scalar(Unit)`), which erases to
    /// zero runtime registers in `LPVM_L`.
    pub const fn is_unit_erased(&self) -> bool {
        matches!(self, Self::Scalar(ScalarType::Unit))
    }

    fn is_compound_infix(&self) -> bool {
        matches!(self, Self::Tensor(_, _) | Self::Sum(_, _))
    }

    fn fmt_atom(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_compound_infix() {
            write!(f, "({})", self)
        } else {
            write!(f, "{}", self)
        }
    }
}

impl FlowType {
    /// Constructs `before / after`.
    pub fn new(before: PlainType, after: PlainType) -> Self {
        Self { before, after }
    }

    /// Constructs a type-preserving borrow lens `ty / ty`.
    pub fn invariant(ty: PlainType) -> Self {
        Self {
            before: ty.clone(),
            after: ty,
        }
    }
}

impl ParamType {
    /// Constructs a consuming value parameter `A` (sugar for `A / 1`).
    pub fn value(ty: PlainType) -> Self {
        Self::Value(ty)
    }

    /// Constructs a lens parameter `before / after`.
    pub fn flow(before: PlainType, after: PlainType) -> Self {
        Self::Flow(FlowType::new(before, after))
    }

    /// Canonical `λ_F⁰` desugaring (`specs/001-flow-to-lpvm.md` §1.1):
    /// maps value parameter `A` via `A ≃ A / 1` to `FlowType { before: A, after: 1 }`,
    /// and preserves `Flow(A / A')` unchanged.
    pub fn as_flow(&self) -> FlowType {
        match self {
            Self::Value(plain) => FlowType {
                before: plain.clone(),
                after: PlainType::unit(),
            },
            Self::Flow(flow) => flow.clone(),
        }
    }
}

impl fmt::Display for ScalarType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit => f.write_str("1"),
            Self::Int => f.write_str("Int"),
            Self::Bool => f.write_str("Bool"),
        }
    }
}

impl fmt::Display for PlainType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scalar(s) => write!(f, "{}", s),
            Self::Empty => f.write_str("0"),
            Self::Resource(name) => f.write_str(name),
            Self::Tensor(lhs, rhs) => {
                lhs.fmt_atom(f)?;
                f.write_str(" ⊗ ")?;
                rhs.fmt_atom(f)
            }
            Self::Sum(lhs, rhs) => {
                lhs.fmt_atom(f)?;
                f.write_str(" ⊕ ")?;
                rhs.fmt_atom(f)
            }
            Self::Shared(inner) => {
                f.write_str("!")?;
                inner.fmt_atom(f)
            }
            Self::Fn { params, ret } => {
                f.write_str("Fn(")?;
                match params.as_slice() {
                    [] => f.write_str("()")?,
                    [single] => write!(f, "{}", single)?,
                    many => {
                        f.write_str("(")?;
                        for (idx, p) in many.iter().enumerate() {
                            if idx > 0 {
                                f.write_str(", ")?;
                            }
                            write!(f, "{}", p)?;
                        }
                        f.write_str(")")?;
                    }
                }
                write!(f, ", {})", ret)
            }
        }
    }
}

impl fmt::Display for FlowType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.before.fmt_atom(f)?;
        f.write_str(" / ")?;
        self.after.fmt_atom(f)
    }
}

impl fmt::Display for ParamType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value(plain) => write!(f, "{}", plain),
            Self::Flow(flow) => write!(f, "{}", flow),
        }
    }
}

impl fmt::Display for RetType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plain(plain) => write!(f, "{}", plain),
            Self::Flow(flow) => write!(f, "{}", flow),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{FlowType, ParamType, PlainType, RetType, ScalarType};

    #[test]
    fn unrestricted_modality_positive_and_negative_cases() {
        let buf = PlainType::resource("Buf");
        let shared_buf = PlainType::shared(buf.clone());
        let bare_fn = PlainType::func(
            vec![ParamType::value(PlainType::int())],
            RetType::Plain(PlainType::unit()),
        );
        let shared_fn = PlainType::shared(bare_fn.clone());

        // Positive cases: scalars, empty `0`, `!Buf`, `Int ⊗ !Buf`, `Bool ⊕ !Buf`, `!Fn(...)`
        assert!(PlainType::unit().is_unrestricted());
        assert!(PlainType::int().is_unrestricted());
        assert!(PlainType::bool_ty().is_unrestricted());
        assert!(PlainType::Empty.is_unrestricted());
        assert!(shared_buf.is_unrestricted());
        assert!(PlainType::tensor(PlainType::int(), shared_buf.clone()).is_unrestricted());
        assert!(PlainType::sum(PlainType::bool_ty(), shared_buf).is_unrestricted());
        assert!(shared_fn.is_unrestricted());

        // Negative cases: `Buf`, `Int ⊗ Buf`, `Buf ⊕ Int`, bare `Fn(...)`
        assert!(!buf.is_unrestricted());
        assert!(buf.is_linear());
        assert!(!PlainType::tensor(PlainType::int(), buf.clone()).is_unrestricted());
        assert!(!PlainType::sum(buf, PlainType::int()).is_unrestricted());
        assert!(!bare_fn.is_unrestricted());
    }

    #[test]
    fn unit_erasure_holds_strictly_for_scalar_unit() {
        assert!(PlainType::Scalar(ScalarType::Unit).is_unit_erased());
        assert!(!PlainType::int().is_unit_erased());
        assert!(!PlainType::Empty.is_unit_erased());
        assert!(!PlainType::sum(PlainType::unit(), PlainType::resource("Handle")).is_unit_erased());
        assert!(!PlainType::tensor(PlainType::unit(), PlainType::unit()).is_unit_erased());
    }

    #[test]
    fn param_as_flow_maps_value_to_unit_residual() {
        let val_param = ParamType::value(PlainType::resource("Buf"));
        assert_eq!(
            val_param.as_flow(),
            FlowType::new(PlainType::resource("Buf"), PlainType::unit())
        );

        let lens_param = ParamType::Flow(FlowType::invariant(PlainType::resource("Buf")));
        assert_eq!(
            lens_param.as_flow(),
            FlowType::new(PlainType::resource("Buf"), PlainType::resource("Buf"))
        );
    }

    #[test]
    fn display_formats_types_deterministically() {
        assert_eq!(PlainType::unit().to_string(), "1");
        assert_eq!(PlainType::Empty.to_string(), "0");
        assert_eq!(PlainType::int().to_string(), "Int");
        assert_eq!(PlainType::bool_ty().to_string(), "Bool");

        let buf = PlainType::resource("Buf");
        assert_eq!(PlainType::shared(buf.clone()).to_string(), "!Buf");
        assert_eq!(
            PlainType::tensor(buf.clone(), PlainType::int()).to_string(),
            "Buf ⊗ Int"
        );
        let either_buf = PlainType::sum(buf.clone(), buf.clone());
        assert_eq!(either_buf.to_string(), "Buf ⊕ Buf");
        assert_eq!(
            FlowType::invariant(either_buf).to_string(),
            "(Buf ⊕ Buf) / (Buf ⊕ Buf)"
        );
        assert_eq!(FlowType::invariant(buf).to_string(), "Buf / Buf");
        assert_eq!(
            PlainType::func(
                vec![ParamType::value(PlainType::int())],
                RetType::Plain(PlainType::unit()),
            )
            .to_string(),
            "Fn(Int, 1)"
        );
    }
}
