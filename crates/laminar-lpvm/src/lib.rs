//! Deterministic Typed LPVM (`LPVM_L`) kernel, Linear Single-Consumer verifier,
//! and zero-backtracking reference evaluator (`specs/001-flow-to-lpvm.md` §2 and
//! `specs/002-reactor-ownership.md` §4).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod drivers;
pub mod eval;
pub mod host;
pub mod prim;
pub mod verify;

pub use drivers::{
    ClockDriver, LoopbackSocketDriver, OsHostDrivers, TimerDriver, HOST_CLOCK_NOW_NS,
    HOST_SOCK_BIND_LOOPBACK, HOST_SOCK_CLOSE, HOST_SOCK_LOCAL_PORT, HOST_SOCK_RECV,
    HOST_SOCK_SEND_TO, HOST_TIMER_ARM, HOST_TIMER_CANCEL, HOST_TIMER_IS_READY,
};
pub use eval::{
    eval_proc, eval_proc_in_state, eval_proc_in_state_with_contracts,
    eval_proc_in_state_with_parallel_host, eval_proc_with_host, eval_proc_with_host_contracts,
    remap_rtval_ids, val_matches_type, BranchRecord, BytesView, EvalError, ExecState, ExecTrace,
    HostContractViolation, LaneLedgerDelta, RtVal, ZipVal, LANE_ID_FLAG, MAX_LANE_ID,
};
pub use host::{
    eval_lin_term_i128, eval_pos_term_i128, eval_rel_atom_i128, extract_capabilities,
    extract_val_measures, ContractBlame, ContractCheckMode, HostBuf, HostCallCtx, HostHandle,
    HostLinearityViolation, HostPurity, HostRegistry, HostTrap, OwnedBuf, OwnedHandle,
    OwnedReceipt, ParallelHostView, PreCallSnapshot, ResTag, SharedBytes, ValMeasures,
    E_FFI_BUILTIN_SHADOW, E_FFI_CONTRACT_VIOLATION, E_FFI_INVALID_INGRESS, E_FFI_LINEAR_VIOLATION,
    E_FFI_NOT_THREAD_SAFE, E_FFI_SIG_MISMATCH, E_FFI_TYPE_MISMATCH, E_FFI_UNBOUND_EXTERN,
};
pub use prim::{
    frozen_bytes_type, is_builtin_prim, is_handle_resource, is_reserved_ffi_name, list_elem_type,
    list_type_of, zipper_elem_type, ExternSig,
};
pub use verify::{
    verify_module, verify_proc, E_LPVM_ARITY_MISMATCH, E_LPVM_LINEAR_DOUBLE_USE,
    E_LPVM_LINEAR_DROP, E_LPVM_REDEF, E_LPVM_TYPE_MISMATCH, E_LPVM_UNBOUND_OUTPUT,
    E_LPVM_UNBOUND_REG, E_LPVM_UNIT_REG, E_LPVM_UNKNOWN_CALLEE, E_LPVM_UNKNOWN_PRIM,
};

#[cfg(test)]
mod tests;
