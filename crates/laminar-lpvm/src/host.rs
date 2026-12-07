//! Capability-safe `#![forbid(unsafe_code)]` Rust host FFI registry, Layer-1 linear
//! capability tokens, and Layer-2 Host Call Linear Ledger verification
//! (`specs/007-host-ffi.md` §1 & §2).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use laminar_core::{CmpOp, Diagnostic, LinTerm, PlainType, PosTerm, ProcContracts, RelAtom, Span};

use crate::eval::{val_matches_type, BytesView, ExecState, HostContractViolation, RtVal, ZipVal};
use crate::prim::{frozen_bytes_type, is_builtin_prim, is_reserved_ffi_name, ExternSig};

/// Diagnostic code emitted when `HostRegistry` attempts to shadow a built-in `LPVM_L`
/// primitive or compiler intrinsic (`specs/007-host-ffi.md` §2.1).
pub const E_FFI_BUILTIN_SHADOW: &str = "E-FFI-BUILTIN-SHADOW";

/// Diagnostic code emitted when a compiled module references a non-builtin `extern proc`
/// with no registered host callback (`specs/007-host-ffi.md` §2.1).
pub const E_FFI_UNBOUND_EXTERN: &str = "E-FFI-UNBOUND-EXTERN";

/// Diagnostic code emitted when a registered host signature disagrees with the `.lam`
/// erased `ExternSig` (`specs/007-host-ffi.md` §2.1).
pub const E_FFI_SIG_MISMATCH: &str = "E-FFI-SIG-MISMATCH";

/// Diagnostic code emitted when a dynamic host callback returns values of the wrong
/// arity or `PlainType` (`specs/007-host-ffi.md` §2.3).
pub const E_FFI_TYPE_MISMATCH: &str = "E-FFI-TYPE-MISMATCH";

/// Diagnostic code emitted when a host callback violates the Host Call Linear Ledger
/// Equation (`specs/007-host-ffi.md` §2.3).
pub const E_FFI_LINEAR_VIOLATION: &str = "E-FFI-LINEAR-VIOLATION";

/// Diagnostic code emitted when external `physical action` ingress targets an invalid
/// action, payload type, or aliased linear resource (`specs/007-host-ffi.md` §4.1).
pub const E_FFI_INVALID_INGRESS: &str = "E-FFI-INVALID-INGRESS";

/// Diagnostic code emitted when a Layer-3 `extern proc` relational `requires`/`ensures`
/// contract is falsified at the host boundary (`specs/008-host-contract-monitors.md`).
pub const E_FFI_CONTRACT_VIOLATION: &str = "E-FFI-CONTRACT-VIOLATION";

/// Diagnostic code emitted when a non-builtin `extern proc` reachable from a regular
/// reaction under `threads >= 2` is registered with a single-threaded `!Sync` `FnMut`
/// handler (`specs/013-parallel-reactor-scheduler.md` §3.2).
pub const E_FFI_NOT_THREAD_SAFE: &str = "E-FFI-NOT-THREAD-SAFE";

/// Identifies which side of the safe-Rust FFI boundary falsified a relational contract
/// (Findler & Felleisen, ICFP 2002; `specs/008-host-contract-monitors.md` §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractBlame {
    /// Host callback returned outputs/post-measures violating an `ensures` atom.
    Host,
    /// Unverified caller supplied inputs violating a `requires` atom before host entry.
    Caller,
}

impl fmt::Display for ContractBlame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Host => f.write_str("host"),
            Self::Caller => f.write_str("caller"),
        }
    }
}

/// Runtime contract-monitoring policy for `invoke_host_checked` and `CompiledArtifact`
/// (`specs/008-host-contract-monitors.md` §1.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ContractCheckMode {
    /// Verified builds (`CompileOptions::verify_horn == true`): Stage 4 `Oct_≠` has
    /// already discharged every `.lam` caller's `requires` obligation statically;
    /// monitor only host `ensures` postconditions on return in `O(|ensures|)`.
    #[default]
    EnsuresOnly,
    /// Unverified builds (`CompileOptions::without_horn_verify()`) or untrusted direct
    /// `eval_proc` embedding: dynamically enforce `requires` before calling `host.invoke`
    /// (`ContractBlame::Caller`) and `ensures` on return (`ContractBlame::Host`).
    RequiresAndEnsures,
    /// Explicit opt-out disabling Layer-3 relational contract checks (never default in `laminar run`).
    Disabled,
}

/// Extracted scalar value and structural measures of a single `RtVal` (`O(1)` for scalars,
/// `Buf`, `!Bytes`, and `List`; `O(depth)` for `ZipVal`; zero heap buffer clones).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ValMeasures {
    /// `Int(n)` -> `Some(n)`, `Bool(b)` -> `Some(i64::from(b))`, else `None`.
    pub scalar: Option<i64>,
    /// `Buf { data, .. }`, `Shared(Bytes(view))`, `Bytes(view)`, or `List(xs)` length.
    pub len: Option<i64>,
    /// `Zipper(z)` inductive focus depth (`0` at `ZipVal::Here`, `1 + depth(rest)` at `Next`).
    pub depth: Option<i64>,
}

fn len_i64(n: usize) -> i64 {
    i64::try_from(n).unwrap_or(i64::MAX)
}

fn zip_depth(zip: &ZipVal) -> i64 {
    let mut depth = 0i64;
    let mut curr = zip;
    while let ZipVal::Next { rest, .. } = curr {
        depth = depth.saturating_add(1);
        curr = rest;
    }
    depth
}

/// Extracts scalar value and structural measures (`len`, `depth`) from `val`
/// in `O(1)` for scalars/`Buf`/`!Bytes`/`List` and `O(depth)` for `ZipVal`,
/// with zero heap buffer clones (`specs/008-host-contract-monitors.md` §3.2).
pub fn extract_val_measures(val: &RtVal) -> ValMeasures {
    match val {
        RtVal::Int(n) => ValMeasures {
            scalar: Some(*n),
            len: None,
            depth: None,
        },
        RtVal::Bool(b) => ValMeasures {
            scalar: Some(i64::from(*b)),
            len: None,
            depth: None,
        },
        RtVal::Buf { data, .. } => ValMeasures {
            scalar: None,
            len: Some(len_i64(data.len())),
            depth: None,
        },
        RtVal::Bytes(view) => ValMeasures {
            scalar: None,
            len: Some(len_i64(view.len())),
            depth: None,
        },
        RtVal::Shared(inner) => extract_val_measures(inner),
        RtVal::List(xs) => ValMeasures {
            scalar: None,
            len: Some(len_i64(xs.len())),
            depth: None,
        },
        RtVal::Zipper(z) => ValMeasures {
            scalar: None,
            len: None,
            depth: Some(zip_depth(z)),
        },
        RtVal::Pair(_, _)
        | RtVal::Inl(_)
        | RtVal::Inr(_)
        | RtVal::Handle { .. }
        | RtVal::Receipt { .. } => ValMeasures::default(),
    }
}

/// Pre-call input snapshot captured immediately before moving `args` into `host.invoke`
/// (`specs/008-host-contract-monitors.md` §3.2).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PreCallSnapshot {
    pub args: Vec<ValMeasures>,
}

impl PreCallSnapshot {
    /// Captures input scalars and structural measures in `O(m)` time with zero heap buffer clones.
    pub fn capture(args: &[RtVal]) -> Self {
        Self {
            args: args.iter().map(extract_val_measures).collect(),
        }
    }

    fn format_witness(&self, out_vals: &[RtVal]) -> String {
        let mut parts = Vec::new();
        for (idx, m) in self.args.iter().enumerate() {
            push_measure_witness(&mut parts, "in", idx, *m);
        }
        for (idx, val) in out_vals.iter().enumerate() {
            push_measure_witness(&mut parts, "out", idx, extract_val_measures(val));
        }
        parts.join(", ")
    }
}

fn push_measure_witness(parts: &mut Vec<String>, prefix: &str, idx: usize, m: ValMeasures) {
    if let Some(v) = m.scalar {
        parts.push(format!("{prefix}_{idx} = {v}"));
    }
    if let Some(len) = m.len {
        parts.push(format!("len({prefix}_{idx}) = {len}"));
    }
    if let Some(depth) = m.depth {
        parts.push(format!("depth({prefix}_{idx}) = {depth}"));
    }
}

fn parse_canonical_reg(reg: &str) -> Result<(bool, usize), String> {
    if let Some(suffix) = reg.strip_prefix("in_") {
        if !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()) {
            let idx = suffix
                .parse::<usize>()
                .map_err(|_| format!("contract input register index overflow in `{reg}`"))?;
            return Ok((true, idx));
        }
    } else if let Some(suffix) = reg.strip_prefix("out_") {
        if !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()) {
            let idx = suffix
                .parse::<usize>()
                .map_err(|_| format!("contract output register index overflow in `{reg}`"))?;
            return Ok((false, idx));
        }
    }
    Err(format!(
        "invalid canonical contract register `{reg}` (expected `in_i` or `out_j`)"
    ))
}

fn lookup_measures(
    reg: &str,
    pre: &PreCallSnapshot,
    out_vals: &[RtVal],
) -> Result<ValMeasures, String> {
    let (is_in, idx) = parse_canonical_reg(reg)?;
    if is_in {
        pre.args.get(idx).copied().ok_or_else(|| {
            format!(
                "contract register `{reg}` out of bounds for {} input(s)",
                pre.args.len()
            )
        })
    } else {
        out_vals.get(idx).map(extract_val_measures).ok_or_else(|| {
            format!(
                "contract register `{reg}` out of bounds for {} output(s)",
                out_vals.len()
            )
        })
    }
}

fn eval_measure_i128(
    measure: &str,
    reg: &str,
    pre: &PreCallSnapshot,
    out_vals: &[RtVal],
) -> Result<i128, String> {
    let m = lookup_measures(reg, pre, out_vals)?;
    match measure {
        "len" => m
            .len
            .map(i128::from)
            .ok_or_else(|| format!("contract measure `len({reg})` is undefined for `{reg}`")),
        "depth" => m
            .depth
            .map(i128::from)
            .ok_or_else(|| format!("contract measure `depth({reg})` is undefined for `{reg}`")),
        other => Err(format!("unsupported contract measure `{other}({reg})`")),
    }
}

/// Evaluates a canonical [`PosTerm`] in exact mathematical `ℤ` (`i128`) against a
/// pre-call input snapshot `pre` and post-call output slice `out_vals`
/// (`specs/008-host-contract-monitors.md` §4.1).
pub fn eval_pos_term_i128(
    term: &PosTerm,
    pre: &PreCallSnapshot,
    out_vals: &[RtVal],
) -> Result<i128, String> {
    match term {
        PosTerm::Const(c) => Ok(i128::from(*c)),
        PosTerm::Var(reg) => {
            let m = lookup_measures(reg, pre, out_vals)?;
            m.scalar.map(i128::from).ok_or_else(|| {
                format!("contract variable `{reg}` does not refer to an `Int`/`Bool` scalar")
            })
        }
        PosTerm::Measure { measure, reg } => eval_measure_i128(measure, reg, pre, out_vals),
    }
}

/// Evaluates a canonical [`LinTerm`] in exact mathematical `ℤ` (`i128`) without `i64`
/// overflow (`specs/008-host-contract-monitors.md` §4.1).
pub fn eval_lin_term_i128(
    term: &LinTerm,
    pre: &PreCallSnapshot,
    out_vals: &[RtVal],
) -> Result<i128, String> {
    match term {
        LinTerm::Base(p) => eval_pos_term_i128(p, pre, out_vals),
        LinTerm::VarOffset { reg, offset } => {
            let m = lookup_measures(reg, pre, out_vals)?;
            let base = m.scalar.map(i128::from).ok_or_else(|| {
                format!("contract variable `{reg}` does not refer to an `Int`/`Bool` scalar")
            })?;
            Ok(base + i128::from(*offset))
        }
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => {
            let base = eval_measure_i128(measure, reg, pre, out_vals)?;
            Ok(base + i128::from(*offset))
        }
    }
}

/// Evaluates a canonical [`RelAtom`] in `i128`, returning `(satisfied, lhs_val, rhs_val)`
/// (`specs/008-host-contract-monitors.md` §4.1).
pub fn eval_rel_atom_i128(
    atom: &RelAtom,
    pre: &PreCallSnapshot,
    out_vals: &[RtVal],
) -> Result<(bool, i128, i128), String> {
    let lhs = eval_lin_term_i128(&atom.lhs, pre, out_vals)?;
    let rhs = eval_lin_term_i128(&atom.rhs, pre, out_vals)?;
    let holds = match atom.op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    };
    Ok((holds, lhs, rhs))
}

/// Stage-4 neededness DCE purity classification declared for a registered host callback
/// (`specs/007-host-ffi.md` §1.2 & §2.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum HostPurity {
    /// Observable host I/O or resource finalizer; never erased by DCE (`PrimEffectClass::EffectRoot`).
    #[default]
    EffectRoot,
    /// Deterministic side-effect-free computation (`PrimEffectClass::Pure`).
    Pure,
    /// Side-effect-free capability-threading linear observer (`T05`, `PrimEffectClass::PureObserver`).
    PureObserver {
        carrier_in: usize,
        carrier_out: usize,
    },
}

/// Explicit operational failure returned by a host callback without corrupting linearity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostTrap {
    pub message: String,
}

impl HostTrap {
    /// Constructs a [`HostTrap`] with `message`.
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl fmt::Display for HostTrap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for HostTrap {}

/// Tracked linear resource kind in `ExecState` (`specs/007-host-ffi.md` §2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResTag {
    Buf,
    Handle,
    Receipt,
}

impl fmt::Display for ResTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Buf => f.write_str("Buf"),
            Self::Handle => f.write_str("Handle"),
            Self::Receipt => f.write_str("Receipt"),
        }
    }
}

/// Extracts the live capability multiset $\mathcal{L}(v)$ from `val` in deterministic
/// left-to-right structural order (`specs/007-host-ffi.md` §2.3).
pub fn extract_capabilities(val: &RtVal) -> Vec<(ResTag, u64)> {
    let mut out = Vec::new();
    collect_caps_into(val, &mut out);
    out
}

fn collect_caps_into(val: &RtVal, out: &mut Vec<(ResTag, u64)>) {
    match val {
        RtVal::Int(_) | RtVal::Bool(_) | RtVal::Bytes(_) | RtVal::Inl(None) | RtVal::Inr(None) => {}
        RtVal::Buf { id, .. } => out.push((ResTag::Buf, *id)),
        RtVal::Handle { id, .. } => out.push((ResTag::Handle, *id)),
        RtVal::Receipt { id, .. } => out.push((ResTag::Receipt, *id)),
        RtVal::Pair(lhs, rhs) => {
            collect_caps_into(lhs, out);
            collect_caps_into(rhs, out);
        }
        RtVal::Inl(Some(inner)) | RtVal::Inr(Some(inner)) | RtVal::Shared(inner) => {
            collect_caps_into(inner, out);
        }
        RtVal::List(items) => {
            for item in items {
                collect_caps_into(item, out);
            }
        }
        RtVal::Zipper(zip) => collect_zip_caps(zip, out),
    }
}

fn collect_zip_caps(zip: &ZipVal, out: &mut Vec<(ResTag, u64)>) {
    match zip {
        ZipVal::Here { tail } => {
            for item in tail {
                collect_caps_into(item, out);
            }
        }
        ZipVal::Next { head, rest } => {
            collect_caps_into(head, out);
            collect_zip_caps(rest, out);
        }
    }
}

/// Exact classification of a Layer-2 Host Call Linear Ledger Equation violation
/// (`specs/007-host-ffi.md` §2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostLinearityViolation {
    /// `(Ledger-1)` failed: `F_call` finalized a capability `(res, id) ∉ set(L_in)`.
    AmbientFinalization { res: ResTag, id: u64 },
    /// Attempted to finalize a capability `(res, id)` that was already finalized.
    DoubleFinalization { res: ResTag, id: u64 },
    /// `(Ledger-2)` failed: `(res, id)` appears `count >= 2` times in `L_out`.
    AliasedReturn { res: ResTag, id: u64, count: usize },
    /// `(Ledger-3)` failed: `(res, id) ∈ (set(L_in) \ F_call) \ set(L_out)` was silently dropped.
    LeakedInput { res: ResTag, id: u64 },
    /// `(Ledger-3)` failed: `(res, id) ∈ set(L_out) ∩ F_call` was finalized and also returned.
    ResurrectedFinalized { res: ResTag, id: u64 },
    /// `(Ledger-3)` failed: `(res, id) ∈ set(L_out)` is neither an unfinalized input nor minted in `M_call`.
    ForgedOrStashed { res: ResTag, id: u64 },
}

impl fmt::Display for HostLinearityViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AmbientFinalization { res, id } => write!(
                f,
                "violated `(Ledger-1: Scoped Finalization)`: capability `({res}, #{id})` was finalized in `F_call` but was not passed in `L_in`"
            ),
            Self::DoubleFinalization { res, id } => write!(
                f,
                "capability `({res}, #{id})` was finalized more than once or was not live in `ExecState`"
            ),
            Self::AliasedReturn { res, id, count } => write!(
                f,
                "violated `(Ledger-2: Unit Multiplicity)`: capability `({res}, #{id})` appears {count} times in `L_out`, creating an illegal mutable linear alias (`T02`)"
            ),
            Self::LeakedInput { res, id } => write!(
                f,
                "violated the Host Call Linear Ledger Equation (`set(L_out) == (set(L_in) \\ F_call) ∪ M_call`): input capability `({res}, #{id}) ∈ L_in` was neither returned in `L_out` nor finalized in `F_call`"
            ),
            Self::ResurrectedFinalized { res, id } => write!(
                f,
                "violated `(Ledger-3: Exact Conservation)`: capability `({res}, #{id})` was finalized in `F_call` and also returned as live in `L_out`"
            ),
            Self::ForgedOrStashed { res, id } => write!(
                f,
                "violated `(Ledger-3: Exact Conservation)`: returned capability `({res}, #{id}) ∈ L_out` was neither passed in `L_in` nor minted via `HostCallCtx` (`M_call`)"
            ),
        }
    }
}

impl HostLinearityViolation {
    /// Converts this ledger violation into a canonical structured [`Diagnostic`]
    /// (`specs/007-host-ffi.md` `NEG-02`).
    pub fn to_diagnostic(&self, extern_name: &str, span: Span) -> Diagnostic {
        let violation = format!("Host callback `{extern_name}` {self}.");
        let repairs: Vec<String> = match self {
            Self::LeakedInput { res, id } => vec![
                format!(
                    "Finalize owned linear inputs explicitly via `HostCallCtx` (e.g., `ctx.consume_buf(b)`, `ctx.freeze_buf(b)`, or `ctx.close_handle(h)`) inside `{extern_name}`"
                ),
                format!(
                    "change the signature to a `{res} / {res}` flow lens so `&mut Host{res}` threads `({res}, #{id})` automatically"
                ),
            ],
            Self::AliasedReturn { res, id, .. } => vec![format!(
                "Allocate a fresh `{res}` for the second output component via `HostCallCtx` instead of duplicating `({res}, #{id})`"
            )],
            Self::AmbientFinalization { res, id } | Self::DoubleFinalization { res, id } => {
                vec![format!(
                    "Finalize only live `{res}` capabilities passed into `{extern_name}` once (offending capability: `({res}, #{id})`)"
                )]
            }
            Self::ResurrectedFinalized { res, id } => vec![format!(
                "Do not return `({res}, #{id})` in `L_out` after finalizing it via `HostCallCtx` inside `{extern_name}`"
            )],
            Self::ForgedOrStashed { res, id } => vec![format!(
                "Mint fresh `{res}` capabilities exclusively through `ctx.alloc_buf(...)` / `ctx.alloc_handle(...)` rather than forging or stashing `{res}#{id}` across calls"
            )],
        };
        Diagnostic::new(E_FFI_LINEAR_VIOLATION, span, violation)
            .with_repairs(repairs)
            .with_blind_spot(
                "Enforces exact linear capability conservation across FFI boundaries; cannot prevent a host callback from copying unrestricted scalar bytes to external logs.",
            )
    }
}

// ============================================================================
// Layer 1: Typed Safe-Rust Capability Tokens (`¬Clone`, `specs/007` §2.2)
// ============================================================================

/// In-place mutable borrow token for a `Buf / Buf` flow-lens parameter (`T02`).
///
/// Cannot be cloned, dropped out of its slot, or assigned a different buffer `id`.
#[derive(Debug)]
pub struct HostBuf<'a> {
    id: u64,
    data: &'a mut Vec<i64>,
}

impl<'a> HostBuf<'a> {
    pub(crate) fn new(id: u64, data: &'a mut Vec<i64>) -> Self {
        Self { id, data }
    }

    /// Unique runtime tracking ID of this linear buffer (`read-only`).
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Number of 64-bit word elements currently stored in the buffer.
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Returns `true` iff the buffer holds zero elements.
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Read-only view of the buffer's elements.
    pub fn as_slice(&self) -> &[i64] {
        self.data.as_slice()
    }

    /// Mutable access to the backing `Vec<i64>` for in-place linear mutation (`T02`).
    pub fn as_mut_vec(&mut self) -> &mut Vec<i64> {
        self.data
    }
}

/// In-place borrow token for a `Handle / Handle` flow-lens parameter (`T05`).
#[derive(Debug)]
pub struct HostHandle<'a> {
    id: u64,
    label: &'a mut String,
}

impl<'a> HostHandle<'a> {
    pub(crate) fn new(id: u64, label: &'a mut String) -> Self {
        Self { id, label }
    }

    /// Unique runtime tracking ID of this linear handle (`read-only`).
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Current handle label.
    pub fn label(&self) -> &str {
        self.label.as_str()
    }

    /// Updates the handle's metadata label in place while preserving its tracked `id`.
    pub fn set_label(&mut self, next: impl Into<String>) {
        *self.label = next.into();
    }
}

/// Move-only owned linear `Buf` token (`¬Clone`).
///
/// Must either be returned to `LPVM_L` or finalized explicitly via [`HostCallCtx`].
#[must_use = "linear `OwnedBuf` must be returned to LPVM or finalized via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedBuf {
    pub(crate) id: u64,
    pub(crate) data: Vec<i64>,
}

impl OwnedBuf {
    /// Unique runtime tracking ID of this owned buffer.
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Number of elements in the buffer.
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Returns `true` iff the buffer is empty.
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Read-only slice of the buffer's elements.
    pub fn as_slice(&self) -> &[i64] {
        self.data.as_slice()
    }

    /// Mutable access to the buffer's elements before returning or finalizing.
    pub fn as_mut_vec(&mut self) -> &mut Vec<i64> {
        &mut self.data
    }

    /// Converts this tracked token into its underlying `RtVal::Buf` representation.
    pub fn into_rtval(self) -> RtVal {
        RtVal::Buf {
            id: self.id,
            data: self.data,
        }
    }
}

/// Move-only owned linear `Handle` token (`¬Clone`).
///
/// Must either be returned to `LPVM_L` or closed explicitly via [`HostCallCtx`].
#[must_use = "linear `OwnedHandle` must be returned to LPVM or closed via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedHandle {
    pub(crate) id: u64,
    pub(crate) label: String,
}

impl OwnedHandle {
    /// Unique runtime tracking ID of this owned handle.
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Human/diagnostic label attached to this handle.
    pub fn label(&self) -> &str {
        self.label.as_str()
    }

    /// Converts this tracked token into its underlying `RtVal::Handle` representation.
    pub fn into_rtval(self) -> RtVal {
        RtVal::Handle {
            id: self.id,
            label: self.label,
        }
    }
}

/// Move-only linear `ClosedReceipt` token (`¬Clone`) proving `handle_id` was finalized.
#[must_use = "linear `OwnedReceipt` must be returned to LPVM or consumed via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedReceipt {
    pub(crate) id: u64,
    pub(crate) handle_id: u64,
    pub(crate) label: String,
}

impl OwnedReceipt {
    /// Unique runtime tracking ID of this receipt.
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Provenance ID of the closed `Handle`.
    pub const fn handle_id(&self) -> u64 {
        self.handle_id
    }

    /// Label inherited from the closed `Handle`.
    pub fn label(&self) -> &str {
        self.label.as_str()
    }

    /// Converts this tracked token into its underlying `RtVal::Receipt` representation.
    pub fn into_rtval(self) -> RtVal {
        RtVal::Receipt {
            id: self.id,
            handle_id: self.handle_id,
            label: self.label,
        }
    }
}

/// Deeply immutable unrestricted byte/word payload (`!Bytes`, `Clone` permitted).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SharedBytes(pub BytesView);

impl SharedBytes {
    /// Wraps unsigned octets into a [`SharedBytes`] payload.
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self(BytesView::from_bytes(bytes))
    }

    /// Wraps 64-bit word values into a [`SharedBytes`] payload.
    pub fn from_words(words: impl Into<Vec<i64>>) -> Self {
        Self(BytesView::from_vec(words.into()))
    }

    /// Wraps an existing zero-copy [`BytesView`].
    pub fn from_view(view: BytesView) -> Self {
        Self(view)
    }

    /// Returns a reference to the underlying zero-copy [`BytesView`].
    pub fn as_view(&self) -> &BytesView {
        &self.0
    }

    /// Read-only slice view.
    pub fn as_slice(&self) -> &[i64] {
        self.0.as_slice()
    }

    /// Number of words in this `!Bytes` payload.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` iff this `!Bytes` payload is empty.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Copies the logical slice into a fresh `Vec<i64>`.
    pub fn to_vec(&self) -> Vec<i64> {
        self.0.to_vec()
    }

    /// Converts into `RtVal::Shared(Box::new(RtVal::Bytes(..)))` in `O(1)`.
    pub fn into_rtval(self) -> RtVal {
        RtVal::shared_bytes_view(self.0)
    }
}

// ============================================================================
// Scoped Host Call Context (`HostCallCtx`, `specs/007` §2.2 & §2.3)
// ============================================================================

/// Scoped capability mediator passed to every host callback, recording `(F_call, M_call)`
/// transitions against [`ExecState`] (`specs/007-host-ffi.md` §2.2).
#[derive(Debug)]
pub struct HostCallCtx<'a> {
    state: &'a mut ExecState,
    in_set: BTreeSet<(ResTag, u64)>,
    finalized: BTreeSet<(ResTag, u64)>,
    minted: BTreeSet<(ResTag, u64)>,
    early_violation: Option<HostLinearityViolation>,
}

impl<'a> HostCallCtx<'a> {
    pub(crate) fn new(state: &'a mut ExecState, in_set: BTreeSet<(ResTag, u64)>) -> Self {
        Self {
            state,
            in_set,
            finalized: BTreeSet::new(),
            minted: BTreeSet::new(),
            early_violation: None,
        }
    }

    fn record_finalize(&mut self, cap: (ResTag, u64)) -> bool {
        if self.minted.remove(&cap) {
            return true;
        }
        if !self.in_set.contains(&cap) {
            if self.early_violation.is_none() {
                self.early_violation = Some(HostLinearityViolation::AmbientFinalization {
                    res: cap.0,
                    id: cap.1,
                });
            }
            return false;
        }
        if !self.finalized.insert(cap) {
            if self.early_violation.is_none() {
                self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                    res: cap.0,
                    id: cap.1,
                });
            }
            return false;
        }
        true
    }

    /// Mints a fresh tracked linear `Buf` (`() -> Buf`), recording `(Buf, id) ∈ M_call`.
    pub fn alloc_buf(&mut self, data: Vec<i64>) -> OwnedBuf {
        let id = self.state.mint_buf_id();
        self.minted.insert((ResTag::Buf, id));
        OwnedBuf { id, data }
    }

    /// Destructively frees `b` (`Buf -> ...`), recording `(Buf, b.id) ∈ F_call`.
    pub fn consume_buf(&mut self, b: OwnedBuf) -> Vec<i64> {
        let cap = (ResTag::Buf, b.id);
        if self.record_finalize(cap)
            && self.state.free_buf_id_checked(b.id).is_err()
            && self.early_violation.is_none()
        {
            self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                res: ResTag::Buf,
                id: b.id,
            });
        }
        b.data
    }

    /// Freezes `b` into immutable [`SharedBytes`] (`Buf -> !Bytes`), recording `(Buf, b.id) ∈ F_call`.
    pub fn freeze_buf(&mut self, b: OwnedBuf) -> SharedBytes {
        let cap = (ResTag::Buf, b.id);
        if self.record_finalize(cap)
            && self.state.freeze_buf_id_checked(b.id).is_err()
            && self.early_violation.is_none()
        {
            self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                res: ResTag::Buf,
                id: b.id,
            });
        }
        SharedBytes::from_words(b.data)
    }

    /// Mints a fresh tracked linear `Handle` (`() -> Handle`), recording `(Handle, id) ∈ M_call`.
    pub fn alloc_handle(&mut self, label: impl Into<String>) -> OwnedHandle {
        let id = self.state.mint_handle_id();
        self.minted.insert((ResTag::Handle, id));
        OwnedHandle {
            id,
            label: label.into(),
        }
    }

    /// Closes `h` into a linear [`OwnedReceipt`] (`Handle -> ClosedReceipt`), recording
    /// `(Handle, h.id) ∈ F_call` and `(Receipt, r.id) ∈ M_call`.
    pub fn close_handle(&mut self, h: OwnedHandle) -> OwnedReceipt {
        let cap = (ResTag::Handle, h.id);
        if self.record_finalize(cap)
            && self.state.close_handle_id_checked(h.id).is_err()
            && self.early_violation.is_none()
        {
            self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                res: ResTag::Handle,
                id: h.id,
            });
        }
        let r_id = self.state.mint_receipt_id();
        self.minted.insert((ResTag::Receipt, r_id));
        OwnedReceipt {
            id: r_id,
            handle_id: h.id,
            label: h.label,
        }
    }

    /// Closes `h` with erased `1` return (`Handle -> 1`), recording `(Handle, h.id) ∈ F_call`.
    pub fn close_handle_unit(&mut self, h: OwnedHandle) {
        let cap = (ResTag::Handle, h.id);
        if self.record_finalize(cap)
            && self.state.close_handle_id_checked(h.id).is_err()
            && self.early_violation.is_none()
        {
            self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                res: ResTag::Handle,
                id: h.id,
            });
        }
    }

    /// Consumes a linear [`OwnedReceipt`] (`ClosedReceipt -> ...`), recording `(Receipt, r.id) ∈ F_call`.
    pub fn consume_receipt(&mut self, r: OwnedReceipt) -> String {
        let cap = (ResTag::Receipt, r.id);
        if self.record_finalize(cap)
            && self.state.consume_receipt_id_checked(r.id).is_err()
            && self.early_violation.is_none()
        {
            self.early_violation = Some(HostLinearityViolation::DoubleFinalization {
                res: ResTag::Receipt,
                id: r.id,
            });
        }
        r.label
    }

    /// Verifies `(Ledger-1)`–`(Ledger-3)` against `out_vals` (`specs/007-host-ffi.md` §2.3).
    pub(crate) fn verify_ledger(&self, out_vals: &[RtVal]) -> Result<(), HostLinearityViolation> {
        if let Some(err) = &self.early_violation {
            return Err(err.clone());
        }

        // (Ledger-1: Scoped Finalization) F_call ⊆ set(L_in)
        for &cap in &self.finalized {
            if !self.in_set.contains(&cap) {
                return Err(HostLinearityViolation::AmbientFinalization {
                    res: cap.0,
                    id: cap.1,
                });
            }
        }

        // Collect L_out and verify (Ledger-2: Unit Multiplicity).
        let mut out_counts: BTreeMap<(ResTag, u64), usize> = BTreeMap::new();
        let mut out_order: Vec<(ResTag, u64)> = Vec::new();
        for v in out_vals {
            for cap in extract_capabilities(v) {
                let entry = out_counts.entry(cap).or_insert(0);
                if *entry == 0 {
                    out_order.push(cap);
                }
                *entry += 1;
            }
        }
        for &cap in &out_order {
            let count = out_counts[&cap];
            if count >= 2 {
                return Err(HostLinearityViolation::AliasedReturn {
                    res: cap.0,
                    id: cap.1,
                    count,
                });
            }
        }

        let out_set: BTreeSet<(ResTag, u64)> = out_counts.into_keys().collect();
        let expected_set: BTreeSet<(ResTag, u64)> = self
            .in_set
            .difference(&self.finalized)
            .copied()
            .chain(self.minted.iter().copied())
            .collect();

        // Check use-after-finalize resurrection first: set(L_out) ∩ F_call != ∅
        if let Some(&cap) = out_set.intersection(&self.finalized).next() {
            return Err(HostLinearityViolation::ResurrectedFinalized {
                res: cap.0,
                id: cap.1,
            });
        }

        // Check forged or stashed IDs: set(L_out) \ expected_set != ∅
        if let Some(&cap) = out_set.difference(&expected_set).next() {
            return Err(HostLinearityViolation::ForgedOrStashed {
                res: cap.0,
                id: cap.1,
            });
        }

        // Check leaked linear input (or unreturned minted capability): expected_set \ set(L_out) != ∅
        if let Some(&cap) = expected_set.difference(&out_set).next() {
            return Err(HostLinearityViolation::LeakedInput {
                res: cap.0,
                id: cap.1,
            });
        }

        Ok(())
    }
}

// ============================================================================
// Host Registry (`HostRegistry`, `specs/007` §2.1 & §2.2)
// ============================================================================

type BoxedLocalHostFn =
    Box<dyn FnMut(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap>>;

type SharedSyncHostFn =
    Arc<dyn Fn(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap> + Send + Sync>;

enum HostHandler {
    /// Single-threaded `FnMut` callback (valid on `--threads 1` only).
    Local(BoxedLocalHostFn),
    /// Thread-safe `Fn + Send + Sync` callback shareable across `std::thread::scope` workers.
    Sync(SharedSyncHostFn),
}

struct HostEntry {
    sig: ExternSig,
    purity: HostPurity,
    handler: HostHandler,
}

#[derive(Clone)]
struct SyncHostEntry {
    sig: ExternSig,
    purity: HostPurity,
    handler: SharedSyncHostFn,
}

/// Immutable, `Send + Sync` projection of [`HostRegistry`] containing only
/// `HostHandler::Sync` entries, contracts, and `ContractCheckMode` for lock-free
/// concurrent worker invocation inside `std::thread::scope`
/// (`specs/013-parallel-reactor-scheduler.md` §3.1).
#[derive(Clone)]
pub struct ParallelHostView {
    entries: BTreeMap<String, SyncHostEntry>,
    contracts: BTreeMap<String, ProcContracts>,
    contract_mode: ContractCheckMode,
}

impl fmt::Debug for ParallelHostView {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ParallelHostView")
            .field(
                "entries",
                &self
                    .entries
                    .iter()
                    .map(|(k, v)| (k.as_str(), (&v.sig, &v.purity)))
                    .collect::<BTreeMap<_, _>>(),
            )
            .field("contracts", &self.contracts)
            .field("contract_mode", &self.contract_mode)
            .finish()
    }
}

impl ParallelHostView {
    /// Creates an empty [`ParallelHostView`].
    pub fn empty() -> Self {
        Self {
            entries: BTreeMap::new(),
            contracts: BTreeMap::new(),
            contract_mode: ContractCheckMode::EnsuresOnly,
        }
    }

    /// Number of thread-safe host procedures in this view.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff zero host procedures are present in this view.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns `true` iff `name` is bound in this parallel view.
    pub fn contains(&self, name: &str) -> bool {
        self.entries.contains_key(name)
    }

    /// Looks up the erased [`ExternSig`] registered for `name`.
    pub fn sig(&self, name: &str) -> Option<&ExternSig> {
        self.entries.get(name).map(|e| &e.sig)
    }

    /// Looks up the [`HostPurity`] classification registered for `name`.
    pub fn purity(&self, name: &str) -> Option<HostPurity> {
        self.entries.get(name).map(|e| e.purity)
    }

    /// Looks up the canonical relational contract attached for `name`, if any.
    pub fn contract_for(&self, name: &str) -> Option<&ProcContracts> {
        self.contracts.get(name)
    }

    /// Returns the configured Layer-3 [`ContractCheckMode`].
    pub const fn contract_mode(&self) -> ContractCheckMode {
        self.contract_mode
    }

    pub(crate) fn invoke(
        &self,
        name: &str,
        ctx: &mut HostCallCtx<'_>,
        args: Vec<RtVal>,
    ) -> Option<(ExternSig, Result<Vec<RtVal>, HostTrap>)> {
        let entry = self.entries.get(name)?;
        let sig = entry.sig.clone();
        let res = (entry.handler)(ctx, args);
        Some((sig, res))
    }
}

pub(crate) enum HostTarget<'a> {
    Mut(&'a mut HostRegistry),
    Shared(&'a ParallelHostView),
}

impl<'a> HostTarget<'a> {
    pub(crate) fn contains(&self, name: &str) -> bool {
        match self {
            Self::Mut(h) => h.contains(name),
            Self::Shared(v) => v.contains(name),
        }
    }

    pub(crate) fn sig(&self, name: &str) -> Option<&ExternSig> {
        match self {
            Self::Mut(h) => h.sig(name),
            Self::Shared(v) => v.sig(name),
        }
    }

    fn contract_mode(&self) -> ContractCheckMode {
        match self {
            Self::Mut(h) => h.contract_mode(),
            Self::Shared(v) => v.contract_mode(),
        }
    }

    fn contract_for(&self, name: &str) -> Option<&ProcContracts> {
        match self {
            Self::Mut(h) => h.contract_for(name),
            Self::Shared(v) => v.contract_for(name),
        }
    }

    fn invoke(
        &mut self,
        name: &str,
        ctx: &mut HostCallCtx<'_>,
        args: Vec<RtVal>,
    ) -> Option<(ExternSig, Result<Vec<RtVal>, HostTrap>)> {
        match self {
            Self::Mut(h) => h.invoke(name, ctx, args),
            Self::Shared(v) => v.invoke(name, ctx, args),
        }
    }
}

/// Capability-safe registry of host Rust callbacks bound to `.lam` `extern proc`
/// declarations (`specs/007-host-ffi.md` §2 & `specs/008-host-contract-monitors.md` §2.3).
#[derive(Default)]
pub struct HostRegistry {
    entries: BTreeMap<String, HostEntry>,
    contracts: BTreeMap<String, ProcContracts>,
    contract_mode: ContractCheckMode,
}

impl fmt::Debug for HostRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostRegistry")
            .field(
                "entries",
                &self
                    .entries
                    .iter()
                    .map(|(k, v)| (k.as_str(), (&v.sig, &v.purity)))
                    .collect::<BTreeMap<_, _>>(),
            )
            .field("contracts", &self.contracts)
            .field("contract_mode", &self.contract_mode)
            .finish()
    }
}

impl HostRegistry {
    /// Creates an empty [`HostRegistry`].
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
            contracts: BTreeMap::new(),
            contract_mode: ContractCheckMode::EnsuresOnly,
        }
    }

    /// Alias for [`HostRegistry::new`] matching `specs/007-host-ffi.md` §2.1.
    pub fn empty() -> Self {
        Self::new()
    }

    /// Attaches canonical `in_i` / `out_j` relational contracts for host `extern proc`s.
    pub fn attach_contracts(&mut self, contracts: &BTreeMap<String, ProcContracts>) {
        for (name, proc_contracts) in contracts {
            self.contracts.insert(name.clone(), proc_contracts.clone());
        }
    }

    /// Attaches or replaces the canonical relational contract for a single `extern proc`.
    pub fn set_contract(&mut self, name: impl Into<String>, contracts: ProcContracts) {
        self.contracts.insert(name.into(), contracts);
    }

    /// Looks up the canonical relational contract attached for `name`, if any.
    pub fn contract_for(&self, name: &str) -> Option<&ProcContracts> {
        self.contracts.get(name)
    }

    /// Builder-style setter for the default Layer-3 [`ContractCheckMode`].
    pub fn with_contract_mode(mut self, mode: ContractCheckMode) -> Self {
        self.contract_mode = mode;
        self
    }

    /// Updates the default Layer-3 [`ContractCheckMode`].
    pub fn set_contract_mode(&mut self, mode: ContractCheckMode) {
        self.contract_mode = mode;
    }

    /// Returns the currently configured Layer-3 [`ContractCheckMode`].
    pub const fn contract_mode(&self) -> ContractCheckMode {
        self.contract_mode
    }

    /// Number of registered host procedures.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff zero host procedures are registered.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns `true` iff `name` has a bound callback in this registry.
    pub fn contains(&self, name: &str) -> bool {
        self.entries.contains_key(name)
    }

    /// Looks up the erased [`ExternSig`] registered for `name`.
    pub fn sig(&self, name: &str) -> Option<&ExternSig> {
        self.entries.get(name).map(|e| &e.sig)
    }

    /// Looks up the [`HostPurity`] classification registered for `name`.
    pub fn purity(&self, name: &str) -> Option<HostPurity> {
        self.entries.get(name).map(|e| e.purity)
    }

    /// Iterates `(name, sig, purity)` over all registered host procedures in deterministic order.
    pub fn iter_specs(&self) -> impl Iterator<Item = (&str, &ExternSig, HostPurity)> {
        self.entries
            .iter()
            .map(|(k, v)| (k.as_str(), &v.sig, v.purity))
    }

    /// Returns `true` iff `name` is registered with a thread-safe `Send + Sync` handler
    /// (`HostHandler::Sync`, `specs/013-parallel-reactor-scheduler.md` §3.1).
    pub fn is_sync(&self, name: &str) -> bool {
        matches!(
            self.entries.get(name).map(|e| &e.handler),
            Some(HostHandler::Sync(_))
        )
    }

    /// Projects `self` into an immutable, `Send + Sync` [`ParallelHostView`] containing all
    /// non-builtin externs in `required_externs`, rejecting unbound externs with
    /// [`E_FFI_UNBOUND_EXTERN`] and `!Sync` handlers with [`E_FFI_NOT_THREAD_SAFE`].
    pub fn build_parallel_view(
        &self,
        required_externs: &BTreeSet<String>,
        span_of: impl Fn(&str) -> Span,
    ) -> Result<ParallelHostView, Vec<Diagnostic>> {
        let mut entries = BTreeMap::new();
        let mut diags = Vec::new();

        for name in required_externs {
            if is_builtin_prim(name) {
                continue;
            }
            let span = span_of(name);
            match self.entries.get(name) {
                None => {
                    diags.push(
                        Diagnostic::new(
                            E_FFI_UNBOUND_EXTERN,
                            span,
                            format!(
                                "External procedure `{name}` is not a built-in `LPVM_L` primitive and has no bound host callback in `HostRegistry`."
                            ),
                        )
                        .with_repair(format!(
                            "Register `{name}` in `HostRegistry` with a `Send + Sync` handler via `register_sync_*`"
                        ))
                        .with_blind_spot(
                            "Verifies presence of `Send + Sync` host bindings before parallel step 0, not internal host callback termination.",
                        ),
                    );
                }
                Some(entry) => match &entry.handler {
                    HostHandler::Local(_) => {
                        diags.push(
                            Diagnostic::new(
                                E_FFI_NOT_THREAD_SAFE,
                                span,
                                format!(
                                    "External procedure `{name}` is registered with a single-threaded (`!Sync` `FnMut`) handler in `HostRegistry`, which cannot be shared safely across parallel worker threads under `#![forbid(unsafe_code)]`."
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Register `{name}` with a `Send + Sync` `Fn` handler via `HostRegistry::register_sync_*` (or `register_sync_raw`)"
                                ),
                                "run the reactor single-threaded with `--threads 1` (`ReactorSim::with_threads(1)`)".to_string(),
                            ])
                            .with_blind_spot(
                                "Enforces Rust `Send + Sync` handler safety before step `0`; does not inspect whether a `Send + Sync` closure internally uses non-deterministic OS entropy or wall-clock time.",
                            ),
                        );
                    }
                    HostHandler::Sync(handler) => {
                        entries.insert(
                            name.clone(),
                            SyncHostEntry {
                                sig: entry.sig.clone(),
                                purity: entry.purity,
                                handler: Arc::clone(handler),
                            },
                        );
                    }
                },
            }
        }

        if diags.is_empty() {
            Ok(ParallelHostView {
                entries,
                contracts: self.contracts.clone(),
                contract_mode: self.contract_mode,
            })
        } else {
            Err(diags)
        }
    }

    fn validate_registration(sig: &ExternSig, purity: HostPurity) -> Result<(), Box<Diagnostic>> {
        if is_reserved_ffi_name(&sig.name) {
            return Err(Box::new(
                Diagnostic::new(
                    E_FFI_BUILTIN_SHADOW,
                    Span::point(format!("host_registry:{}", sig.name), 1, 1),
                    format!(
                        "`HostRegistry` cannot register `{}`: `{}` is a built-in `LPVM_L` primitive or compiler intrinsic whose `Oct_≠` transfer axioms are hardcoded in `PrimRegistry`.",
                        sig.name, sig.name
                    ),
                )
                .with_repair(format!(
                    "Remove `{}` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_{}`).",
                    sig.name, sig.name
                )),
            ));
        }

        if let HostPurity::PureObserver {
            carrier_in,
            carrier_out,
        } = purity
        {
            let valid_carrier = sig
                .inputs
                .get(carrier_in)
                .zip(sig.outputs.get(carrier_out))
                .is_some_and(|(in_ty, out_ty)| in_ty == out_ty && in_ty.is_linear());
            let non_carrier_unrestricted = sig
                .outputs
                .iter()
                .enumerate()
                .all(|(idx, ty)| idx == carrier_out || !ty.is_linear());
            if !valid_carrier || !non_carrier_unrestricted {
                return Err(Box::new(
                    Diagnostic::new(
                        E_FFI_SIG_MISMATCH,
                        Span::point(format!("host_registry:{}", sig.name), 1, 1),
                        format!(
                            "`HostPurity::PureObserver {{ carrier_in: {carrier_in}, carrier_out: {carrier_out} }}` on `{}` requires matching linear carrier types at `inputs[{carrier_in}]`/`outputs[{carrier_out}]` and unrestricted non-carrier outputs.",
                            sig.name
                        ),
                    )
                    .with_repair(format!(
                        "Register `{}` with `HostPurity::EffectRoot` or `HostPurity::Pure`, or fix `(carrier_in, carrier_out)` indices.",
                        sig.name
                    )),
                ));
            }
        }
        Ok(())
    }

    /// Registers a single-threaded dynamic `[RtVal]` callback under `sig` and `purity`,
    /// rejecting built-in/intrinsic shadowing (`E-FFI-BUILTIN-SHADOW`) and ill-formed
    /// `PureObserver` carrier indices.
    pub fn register_raw<F>(
        &mut self,
        sig: ExternSig,
        purity: HostPurity,
        handler: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap> + 'static,
    {
        Self::validate_registration(&sig, purity)?;
        self.entries.insert(
            sig.name.clone(),
            HostEntry {
                sig,
                purity,
                handler: HostHandler::Local(Box::new(handler)),
            },
        );
        Ok(())
    }

    /// Registers a thread-safe `Send + Sync` dynamic `[RtVal]` callback under `sig` and
    /// `purity`, shareable across `std::thread::scope` multi-worker reactor threads
    /// (`specs/013-parallel-reactor-scheduler.md` §3.1).
    pub fn register_sync_raw<F>(
        &mut self,
        sig: ExternSig,
        purity: HostPurity,
        handler: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap>
            + Send
            + Sync
            + 'static,
    {
        Self::validate_registration(&sig, purity)?;
        self.entries.insert(
            sig.name.clone(),
            HostEntry {
                sig,
                purity,
                handler: HostHandler::Sync(Arc::new(handler)),
            },
        );
        Ok(())
    }

    /// Validates that every non-builtin `ext_sig` in `extern_sigs` is bound in `self`
    /// with an identical erased `(inputs ; outputs)` signature (`specs/007-host-ffi.md` §2.1).
    pub fn validate_externs(
        &self,
        extern_sigs: &[ExternSig],
        span_of: impl Fn(&str) -> Span,
    ) -> Result<(), Vec<Diagnostic>> {
        let mut diags = Vec::new();
        for ext_sig in extern_sigs {
            if is_builtin_prim(&ext_sig.name) {
                continue;
            }
            let span = span_of(&ext_sig.name);
            match self.entries.get(&ext_sig.name) {
                None => {
                    let sig_str = fmt_erased_sig(&ext_sig.inputs, &ext_sig.outputs);
                    diags.push(
                        Diagnostic::new(
                            E_FFI_UNBOUND_EXTERN,
                            span,
                            format!(
                                "External procedure `{}{sig_str}` is not a built-in `LPVM_L` primitive and has no bound host callback in `HostRegistry`.",
                                ext_sig.name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Register `{}` in `HostRegistry` with erased signature `{sig_str}`",
                                ext_sig.name
                            ),
                            format!(
                                "replace `extern proc {}` with a concrete `.lam` `proc {}(...) {{ ... }}` definition",
                                ext_sig.name, ext_sig.name
                            ),
                        ])
                        .with_blind_spot(
                            "Verifies presence and erased `(inputs ; outputs)` type agreement of host bindings before step 0, not internal host callback termination.",
                        ),
                    );
                }
                Some(entry) if entry.sig.inputs != ext_sig.inputs || entry.sig.outputs != ext_sig.outputs => {
                    let got_str = fmt_erased_sig(&entry.sig.inputs, &entry.sig.outputs);
                    let exp_str = fmt_erased_sig(&ext_sig.inputs, &ext_sig.outputs);
                    diags.push(
                        Diagnostic::new(
                            E_FFI_SIG_MISMATCH,
                            span,
                            format!(
                                "Host registration for `{}` has erased signature `{got_str}`, expected `{exp_str}`.",
                                ext_sig.name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Update `HostRegistry` registration for `{}` to match erased signature `{exp_str}` (including any trailing residual outputs for `T / T'` flow lenses)",
                                ext_sig.name
                            ),
                            format!(
                                "align the `.lam` `extern proc {}` header with the host signature `{got_str}`",
                                ext_sig.name
                            ),
                        ])
                        .with_blind_spot(
                            "Checks erased ground `PlainType` inputs and outputs; relational `ensures` postconditions rely on runtime assertion wrappers or embedder proof (`OQ-007-1`).",
                        ),
                    );
                }
                Some(_) => {}
            }
        }
        if diags.is_empty() {
            Ok(())
        } else {
            Err(diags)
        }
    }

    pub(crate) fn invoke(
        &mut self,
        name: &str,
        ctx: &mut HostCallCtx<'_>,
        args: Vec<RtVal>,
    ) -> Option<(ExternSig, Result<Vec<RtVal>, HostTrap>)> {
        let entry = self.entries.get_mut(name)?;
        let sig = entry.sig.clone();
        let res = match &mut entry.handler {
            HostHandler::Local(f) => f(ctx, args),
            HostHandler::Sync(f) => f(ctx, args),
        };
        Some((sig, res))
    }

    // ------------------------------------------------------------------------
    // Layer-1 Typed Safe-Rust Registration Adapters (`specs/007` §2.2 & POS-01..03)
    // ------------------------------------------------------------------------

    /// Registers a `Buf / Buf -> Int` host callback (`ExternSig: (Buf ; Int, Buf)`),
    /// borrowing the buffer in place via [`HostBuf`] while preserving its tracked `id`.
    pub fn register_buf_lens_to_int<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, &mut HostBuf<'_>) -> Result<i64, HostTrap> + 'static,
    {
        let buf_ty = PlainType::resource("Buf");
        let sig = ExternSig::new(name, vec![buf_ty.clone()], vec![PlainType::int(), buf_ty]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let (id, mut data) = expect_buf_arg(args.pop())?;
            let out = {
                let mut hb = HostBuf::new(id, &mut data);
                f(ctx, &mut hb)?
            };
            Ok(vec![RtVal::Int(out), RtVal::Buf { id, data }])
        })
    }

    /// Registers a `Buf / Buf -> 1` host callback (`ExternSig: (Buf ; Buf)`).
    pub fn register_buf_lens_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, &mut HostBuf<'_>) -> Result<(), HostTrap> + 'static,
    {
        let buf_ty = PlainType::resource("Buf");
        let sig = ExternSig::new(name, vec![buf_ty.clone()], vec![buf_ty]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let (id, mut data) = expect_buf_arg(args.pop())?;
            {
                let mut hb = HostBuf::new(id, &mut data);
                f(ctx, &mut hb)?;
            }
            Ok(vec![RtVal::Buf { id, data }])
        })
    }

    /// Registers a `!Bytes -> 1` host callback (`ExternSig: (!Bytes ; )`).
    pub fn register_shared_bytes_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, SharedBytes) -> Result<(), HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![frozen_bytes_type()], vec![]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let sb = expect_shared_bytes_arg(args.pop())?;
            f(ctx, sb)?;
            Ok(vec![])
        })
    }

    /// Registers a `!Bytes -> Int` host callback (`ExternSig: (!Bytes ; Int)`).
    pub fn register_shared_bytes_to_int<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, SharedBytes) -> Result<i64, HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![frozen_bytes_type()], vec![PlainType::int()]);
        self.register_raw(sig, purity, move |ctx, mut args| {
            let sb = expect_shared_bytes_arg(args.pop())?;
            Ok(vec![RtVal::Int(f(ctx, sb)?)])
        })
    }

    /// Registers an `Int -> Int` host callback (`ExternSig: (Int ; Int)`, `HostPurity::EffectRoot`).
    pub fn register_int_to_int<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, i64) -> Result<i64, HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::int()], vec![PlainType::int()]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let x = expect_int_arg(args.pop())?;
            Ok(vec![RtVal::Int(f(ctx, x)?)])
        })
    }

    /// Registers an `Int -> 1` host callback (`ExternSig: (Int ; )`).
    pub fn register_int_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, i64) -> Result<(), HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::int()], vec![]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let x = expect_int_arg(args.pop())?;
            f(ctx, x)?;
            Ok(vec![])
        })
    }

    /// Registers a `() -> Buf` linear producer (`ExternSig: ( ; Buf)`).
    pub fn register_unit_to_buf<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>) -> Result<OwnedBuf, HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![], vec![PlainType::resource("Buf")]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, _args| {
            let b = f(ctx)?;
            Ok(vec![b.into_rtval()])
        })
    }

    /// Registers a consuming `Buf -> Int` host callback (`ExternSig: (Buf ; Int)`).
    pub fn register_owned_buf_to_int<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, OwnedBuf) -> Result<i64, HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::resource("Buf")], vec![PlainType::int()]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let (id, data) = expect_buf_arg(args.pop())?;
            let n = f(ctx, OwnedBuf { id, data })?;
            Ok(vec![RtVal::Int(n)])
        })
    }

    /// Registers a consuming `Buf -> 1` host callback (`ExternSig: (Buf ; )`).
    pub fn register_owned_buf_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, OwnedBuf) -> Result<(), HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::resource("Buf")], vec![]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let (id, data) = expect_buf_arg(args.pop())?;
            f(ctx, OwnedBuf { id, data })?;
            Ok(vec![])
        })
    }

    /// Registers an `Int -> Handle` linear handle opener (`ExternSig: (Int ; Handle)`, `POS-03`).
    pub fn register_int_to_handle<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, i64) -> Result<OwnedHandle, HostTrap> + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::int()], vec![PlainType::resource("Handle")]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let chan = expect_int_arg(args.pop())?;
            let h = f(ctx, chan)?;
            Ok(vec![h.into_rtval()])
        })
    }

    /// Registers a `(Handle / Handle, Handle) -> 1` callback (`ExternSig: (Handle, Handle ; Handle)`, `POS-03`).
    pub fn register_handle_lens_and_handle_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        mut f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: FnMut(&mut HostCallCtx<'_>, &mut HostHandle<'_>, OwnedHandle) -> Result<(), HostTrap>
            + 'static,
    {
        let h_ty = PlainType::resource("Handle");
        let sig = ExternSig::new(name, vec![h_ty.clone(), h_ty.clone()], vec![h_ty]);
        self.register_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let (job_id, job_label) = expect_handle_arg(args.pop())?;
            let (log_id, mut log_label) = expect_handle_arg(args.pop())?;
            {
                let mut hh = HostHandle::new(log_id, &mut log_label);
                f(
                    ctx,
                    &mut hh,
                    OwnedHandle {
                        id: job_id,
                        label: job_label,
                    },
                )?;
            }
            Ok(vec![RtVal::Handle {
                id: log_id,
                label: log_label,
            }])
        })
    }

    // ------------------------------------------------------------------------
    // Layer-1 Thread-Safe (`Send + Sync`) Registration Adapters (`specs/013` §3.1)
    // ------------------------------------------------------------------------

    /// Registers a `Send + Sync` `Buf / Buf -> Int` host callback (`ExternSig: (Buf ; Int, Buf)`).
    pub fn register_sync_buf_lens_to_int<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, &mut HostBuf<'_>) -> Result<i64, HostTrap>
            + Send
            + Sync
            + 'static,
    {
        let buf_ty = PlainType::resource("Buf");
        let sig = ExternSig::new(name, vec![buf_ty.clone()], vec![PlainType::int(), buf_ty]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let (id, mut data) = expect_buf_arg(args.pop())?;
            let out = {
                let mut hb = HostBuf::new(id, &mut data);
                f(ctx, &mut hb)?
            };
            Ok(vec![RtVal::Int(out), RtVal::Buf { id, data }])
        })
    }

    /// Registers a `Send + Sync` `Buf / Buf -> 1` host callback (`ExternSig: (Buf ; Buf)`).
    pub fn register_sync_buf_lens_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, &mut HostBuf<'_>) -> Result<(), HostTrap>
            + Send
            + Sync
            + 'static,
    {
        let buf_ty = PlainType::resource("Buf");
        let sig = ExternSig::new(name, vec![buf_ty.clone()], vec![buf_ty]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let (id, mut data) = expect_buf_arg(args.pop())?;
            {
                let mut hb = HostBuf::new(id, &mut data);
                f(ctx, &mut hb)?;
            }
            Ok(vec![RtVal::Buf { id, data }])
        })
    }

    /// Registers a `Send + Sync` `!Bytes -> Int` host callback (`ExternSig: (!Bytes ; Int)`).
    pub fn register_sync_shared_bytes_to_int<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, SharedBytes) -> Result<i64, HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![frozen_bytes_type()], vec![PlainType::int()]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let sb = expect_shared_bytes_arg(args.pop())?;
            Ok(vec![RtVal::Int(f(ctx, sb)?)])
        })
    }

    /// Registers a `Send + Sync` `!Bytes -> 1` host callback (`ExternSig: (!Bytes ; )`,
    /// defaulting to `HostPurity::EffectRoot`).
    pub fn register_sync_shared_bytes_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, SharedBytes) -> Result<(), HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![frozen_bytes_type()], vec![]);
        self.register_sync_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let sb = expect_shared_bytes_arg(args.pop())?;
            f(ctx, sb)?;
            Ok(vec![])
        })
    }

    /// Registers a `Send + Sync` `Int -> Int` host callback (`ExternSig: (Int ; Int)`).
    pub fn register_sync_int_to_int<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, i64) -> Result<i64, HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::int()], vec![PlainType::int()]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let x = expect_int_arg(args.pop())?;
            Ok(vec![RtVal::Int(f(ctx, x)?)])
        })
    }

    /// Registers a `Send + Sync` `Int -> 1` host callback (`ExternSig: (Int ; )`,
    /// defaulting to `HostPurity::EffectRoot`).
    pub fn register_sync_int_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, i64) -> Result<(), HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::int()], vec![]);
        self.register_sync_raw(sig, HostPurity::EffectRoot, move |ctx, mut args| {
            let x = expect_int_arg(args.pop())?;
            f(ctx, x)?;
            Ok(vec![])
        })
    }

    /// Registers a `Send + Sync` consuming `Buf -> Int` host callback (`ExternSig: (Buf ; Int)`).
    pub fn register_sync_owned_buf_to_int<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, OwnedBuf) -> Result<i64, HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::resource("Buf")], vec![PlainType::int()]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let (id, data) = expect_buf_arg(args.pop())?;
            let n = f(ctx, OwnedBuf { id, data })?;
            Ok(vec![RtVal::Int(n)])
        })
    }

    /// Registers a `Send + Sync` consuming `Buf -> 1` host callback (`ExternSig: (Buf ; )`).
    pub fn register_sync_owned_buf_to_unit<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>, OwnedBuf) -> Result<(), HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![PlainType::resource("Buf")], vec![]);
        self.register_sync_raw(sig, purity, move |ctx, mut args| {
            let (id, data) = expect_buf_arg(args.pop())?;
            f(ctx, OwnedBuf { id, data })?;
            Ok(vec![])
        })
    }

    /// Registers a `Send + Sync` `() -> Buf` linear producer (`ExternSig: ( ; Buf)`).
    pub fn register_sync_unit_to_buf<F>(
        &mut self,
        name: impl Into<String>,
        purity: HostPurity,
        f: F,
    ) -> Result<(), Box<Diagnostic>>
    where
        F: Fn(&mut HostCallCtx<'_>) -> Result<OwnedBuf, HostTrap> + Send + Sync + 'static,
    {
        let sig = ExternSig::new(name, vec![], vec![PlainType::resource("Buf")]);
        self.register_sync_raw(sig, purity, move |ctx, _args| {
            let b = f(ctx)?;
            Ok(vec![b.into_rtval()])
        })
    }
}

/// Validates and executes a single host `extern proc` call with full Layer-2 linear-ledger
/// enforcement and Layer-3 relational contract monitoring in exact 7-step precedence
/// (`specs/007-host-ffi.md` §2.3, `specs/008-host-contract-monitors.md` §4.2, and
/// `specs/013-parallel-reactor-scheduler.md` §3.1).
pub(crate) fn invoke_host_checked(
    proc_name: &str,
    extern_name: &str,
    args: Vec<RtVal>,
    state: &mut ExecState,
    host: &mut HostTarget<'_>,
    override_contracts: Option<&BTreeMap<String, ProcContracts>>,
    override_mode: Option<ContractCheckMode>,
) -> Result<Option<Vec<RtVal>>, crate::eval::EvalError> {
    use crate::eval::EvalError;

    // Step 1: Input arity & ground PlainType validation.
    let Some(expected_sig) = host.sig(extern_name).cloned() else {
        return Ok(None);
    };
    if args.len() != expected_sig.inputs.len() {
        return Err(EvalError::ArityMismatch {
            target: extern_name.to_string(),
            expected_in: expected_sig.inputs.len(),
            actual_in: args.len(),
            expected_out: expected_sig.outputs.len(),
            actual_out: expected_sig.outputs.len(),
        });
    }
    for (idx, (val, exp_ty)) in args.iter().zip(&expected_sig.inputs).enumerate() {
        if !val_matches_type(val, exp_ty) {
            return Err(EvalError::HostTypeMismatch {
                proc_name: proc_name.to_string(),
                extern_name: extern_name.to_string(),
                detail: format!(
                    "input #{} of `{extern_name}` expected `{exp_ty}`, got `{val:?}`",
                    idx + 1
                ),
            });
        }
    }

    let effective_mode = override_mode.unwrap_or_else(|| host.contract_mode());
    let effective_contracts = if effective_mode == ContractCheckMode::Disabled {
        None
    } else {
        override_contracts
            .and_then(|map| map.get(extern_name))
            .or_else(|| host.contract_for(extern_name))
            .cloned()
    };

    // Step 2: Zero-copy pre-call measure & capability snapshot (`O(m)`, 0 heap buffer clones).
    let pre_snap = PreCallSnapshot::capture(&args);
    let mut in_set = BTreeSet::new();
    for arg in &args {
        for cap in extract_capabilities(arg) {
            in_set.insert(cap);
        }
    }

    // Step 3: Entry `requires` check when effective mode == `RequiresAndEnsures` (before host.invoke).
    if effective_mode == ContractCheckMode::RequiresAndEnsures {
        if let Some(contracts) = &effective_contracts {
            for req in &contracts.requires {
                match eval_rel_atom_i128(req, &pre_snap, &[]) {
                    Ok((true, _, _)) => {}
                    Ok((false, lhs_val, rhs_val)) => {
                        return Err(EvalError::HostContractViolation(Box::new(
                            HostContractViolation {
                                proc_name: proc_name.to_string(),
                                extern_name: extern_name.to_string(),
                                blame: ContractBlame::Caller,
                                atom: req.clone(),
                                lhs_val,
                                rhs_val,
                                witness: pre_snap.format_witness(&[]),
                            },
                        )));
                    }
                    Err(detail) => {
                        return Err(EvalError::TypeMismatch {
                            proc_name: proc_name.to_string(),
                            detail,
                        });
                    }
                }
            }
        }
    }

    // Step 4: Safe-Rust host callback invocation.
    let mut ctx = HostCallCtx::new(state, in_set);
    let (_sig, raw_result) = host
        .invoke(extern_name, &mut ctx, args)
        .expect("checked `host.sig(extern_name)`");

    let out_vals = raw_result.map_err(|trap| EvalError::HostTrap {
        proc_name: proc_name.to_string(),
        extern_name: extern_name.to_string(),
        message: trap.message,
    })?;

    // Step 5: Output arity & ground PlainType validation (`E-FFI-TYPE-MISMATCH`).
    if out_vals.len() != expected_sig.outputs.len() {
        return Err(EvalError::HostTypeMismatch {
            proc_name: proc_name.to_string(),
            extern_name: extern_name.to_string(),
            detail: format!(
                "expected {} output value(s), got {}",
                expected_sig.outputs.len(),
                out_vals.len()
            ),
        });
    }
    for (idx, (val, exp_ty)) in out_vals.iter().zip(&expected_sig.outputs).enumerate() {
        if !val_matches_type(val, exp_ty) {
            return Err(EvalError::HostTypeMismatch {
                proc_name: proc_name.to_string(),
                extern_name: extern_name.to_string(),
                detail: format!(
                    "output #{} of `{extern_name}` expected `{exp_ty}`, got `{val:?}`",
                    idx + 1
                ),
            });
        }
    }

    // Step 6: Layer-2 Host Call Linear Ledger audit (`E-FFI-LINEAR-VIOLATION` before Layer 3).
    ctx.verify_ledger(&out_vals)
        .map_err(|violation| EvalError::HostLinearityViolation {
            proc_name: proc_name.to_string(),
            extern_name: extern_name.to_string(),
            violation,
        })?;

    // Step 7: Layer-3 `ensures` monitor (`E-FFI-CONTRACT-VIOLATION`) before binding outputs.
    if effective_mode != ContractCheckMode::Disabled {
        if let Some(contracts) = &effective_contracts {
            for ens in &contracts.ensures {
                match eval_rel_atom_i128(ens, &pre_snap, &out_vals) {
                    Ok((true, _, _)) => {}
                    Ok((false, lhs_val, rhs_val)) => {
                        return Err(EvalError::HostContractViolation(Box::new(
                            HostContractViolation {
                                proc_name: proc_name.to_string(),
                                extern_name: extern_name.to_string(),
                                blame: ContractBlame::Host,
                                atom: ens.clone(),
                                lhs_val,
                                rhs_val,
                                witness: pre_snap.format_witness(&out_vals),
                            },
                        )));
                    }
                    Err(detail) => {
                        return Err(EvalError::TypeMismatch {
                            proc_name: proc_name.to_string(),
                            detail,
                        });
                    }
                }
            }
        }
    }

    Ok(Some(out_vals))
}

fn fmt_erased_sig(inputs: &[PlainType], outputs: &[PlainType]) -> String {
    let ins = inputs
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let outs = outputs
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    if outs.is_empty() {
        format!("({ins} ; )")
    } else {
        format!("({ins} ; {outs})")
    }
}

fn expect_int_arg(arg: Option<RtVal>) -> Result<i64, HostTrap> {
    match arg {
        Some(RtVal::Int(n)) => Ok(n),
        other => Err(HostTrap::new(format!("expected `Int` argument, got `{other:?}`"))),
    }
}

fn expect_buf_arg(arg: Option<RtVal>) -> Result<(u64, Vec<i64>), HostTrap> {
    match arg {
        Some(RtVal::Buf { id, data }) => Ok((id, data)),
        other => Err(HostTrap::new(format!("expected `Buf` argument, got `{other:?}`"))),
    }
}

fn expect_handle_arg(arg: Option<RtVal>) -> Result<(u64, String), HostTrap> {
    match arg {
        Some(RtVal::Handle { id, label }) => Ok((id, label)),
        other => Err(HostTrap::new(format!(
            "expected `Handle` argument, got `{other:?}`"
        ))),
    }
}

fn expect_shared_bytes_arg(arg: Option<RtVal>) -> Result<SharedBytes, HostTrap> {
    match arg {
        Some(RtVal::Shared(inner)) => match *inner {
            RtVal::Bytes(view) => Ok(SharedBytes(view)),
            other => Err(HostTrap::new(format!(
                "expected `!Bytes` payload, got `Shared({other:?})`"
            ))),
        },
        other => Err(HostTrap::new(format!(
            "expected `!Bytes` argument, got `{other:?}`"
        ))),
    }
}
