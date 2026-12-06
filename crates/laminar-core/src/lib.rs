//! Shared core data structures for the Laminar compiler.
//!
//! Provides source spans (`span`), structured agent-repair diagnostics (`diag`,
//! implementing `specs/000-spec-standard.md`), core `λ_F⁰` flow and linear type
//! representations (`types`, implementing `specs/001-flow-to-lpvm.md` §1.1), and
//! typed deterministic LPVM Horn-clause IR (`lpvm`, implementing
//! `specs/001-flow-to-lpvm.md` §2.1).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod diag;
pub mod lpvm;
pub mod span;
pub mod types;

pub use diag::Diagnostic;
pub use lpvm::{
    format_byte_literal, lower_proc_signature, CmpOp, LinTerm, LpvmBody, LpvmEnd, LpvmGoal,
    LpvmModule, LpvmProc, LpvmVal, PosTerm, ProcContracts, RelAtom, TypedReg, VarExpr,
};
pub use span::Span;
pub use types::{FlowType, ParamType, PlainType, RetType, ScalarType};
