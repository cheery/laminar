//! Deterministic Typed LPVM (`LPVM_L`) kernel, Linear Single-Consumer verifier,
//! and zero-backtracking reference evaluator (`specs/001-flow-to-lpvm.md` §2 and
//! `specs/002-reactor-ownership.md` §4).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod eval;
pub mod prim;
pub mod verify;

pub use eval::{eval_proc, BranchRecord, EvalError, ExecState, ExecTrace, RtVal, ZipVal};
pub use prim::{
    frozen_bytes_type, is_builtin_prim, is_handle_resource, list_elem_type, list_type_of,
    zipper_elem_type, ExternSig,
};
pub use verify::{
    verify_module, verify_proc, E_LPVM_ARITY_MISMATCH, E_LPVM_LINEAR_DOUBLE_USE,
    E_LPVM_LINEAR_DROP, E_LPVM_REDEF, E_LPVM_TYPE_MISMATCH, E_LPVM_UNBOUND_OUTPUT,
    E_LPVM_UNBOUND_REG, E_LPVM_UNIT_REG, E_LPVM_UNKNOWN_CALLEE, E_LPVM_UNKNOWN_PRIM,
};

#[cfg(test)]
mod tests;
