# Specification 018: Pure Bitwise/Shift/Rotate `i64` Builtins, Monitored C99 FFI Contract Wrappers, and Reusable OS Host Drivers

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`, `DEC-008`), `docs/roadmap.md` (Bridge 4), `specs/007-host-ffi.md`, `specs/008-host-contract-monitors.md`, `specs/012-c99-codegen.md` (`OQ-012-3`), and `specs/016-wrapping-compact-tco.md` (`OQ-016-1`) leave three concrete systems-programming gaps between Laminar's Horizon-6 compiler and real cryptographic, wire-protocol, and OS-interfacing native workloads:

1. **Bitwise, Shift, and Rotate `i64` Primitives (`OQ-016-1`)**: Horizon 6 shipped explicit two's-complement wrapping arithmetic (`wrapping_{add,sub,mul}_i64`), which covers polynomial hashes and modular counters, but cryptographic kernels (SipHash, SHA-256, ChaCha20), bitset masks, and wire-protocol field packing/unpacking also require pure, total, UB-free bitwise, shift, and rotate operations over 64-bit two's-complement words. Naive C99 shifts trigger ISO/IEC 9899:1999 §6.5.7¶3–¶4 undefined behavior on negative left-shift operands, shift counts `>= 64`, negative shift counts, and rotate-by-0 `u << (64 - 0)` shifts.
2. **Monitored C99 FFI Contract Wrappers (`OQ-012-3`)**: In Stage-6A Rust execution (`crates/laminar-lpvm/src/host.rs`), `invoke_host_checked` enforces a three-layer boundary over every non-builtin `extern proc`: Layer-1 safe-Rust capability handles, Layer-2 linear ledger conservation (`E-FFI-LINEAR-VIOLATION`), and Layer-3 zero-copy `PreCallSnapshot` + `i128` relational `requires`/`ensures` monitoring (`E-FFI-CONTRACT-VIOLATION`) with asymmetric `ContractBlame::Caller` vs. `ContractBlame::Host` attribution (`specs/008-host-contract-monitors.md`). In Stage-6B ISO C99 output (`crates/laminar-codegen/`), however, `lam_ext_<slug>` calls cross directly into unverified raw C foreign code with zero runtime checks, allowing a buggy C implementation to return `NULL`/corrupted/aliased `lam_buf_t` capabilities or falsify Stage-4 `ensures` axioms relied upon by assertion-erased downstream code.
3. **Reusable Pure-`std` OS Clock, Timer, and Loopback-Socket Host Drivers**: While `HostRegistry` (`specs/007-host-ffi.md`) and `ParallelHostView` (`specs/013-parallel-reactor-scheduler.md`) provide the capability-safe embedding framework, every Rust embedder and C99 test harness currently writes ad-hoc stubs for monotonic clocks, deadline timers, and loopback sockets. Real systems reactors need a canonical, `#![forbid(unsafe_code)]`, pure-`std` Rust driver library supporting both deterministic virtual/mock testing and real OS `Instant`/loopback execution, paired with matching optional C99 `lam_ext_*` driver helpers.

This specification (card `C-049`, implemented across `C-052` in `crates/laminar-lpvm/`, `crates/laminar-verify/`, and `crates/laminar-pipeline/`; `C-054` in `crates/laminar-codegen/`; and `C-055` in `crates/laminar-cli/`) discharges **`OQ-016-1`** and **`OQ-012-3`** with **zero new diagnostic codes** and **zero changes to `crates/laminar-core/`, `crates/laminar-flow/`, or `crates/laminar-syntax/`**:

1. **Six Pure Bitwise, Shift & Rotate `i64` Builtins**: `bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, and `rotr_i64` (`(Int, Int ; Int)`), with exact two's-complement / `uint64_t` semantics, masked shift count `s = (uint64_t)shift & 63u`, UB-free rotate idiom `((u >> s) | (u << ((64u - s) & 63u)))`, `PrimSpec` (`PrimEffectClass::Pure`, `ensures MIN_I64 <= out <= MAX_I64`), `Oct_≠` singleton folding + sound non-negative mask and logical-shift bounds (excluded from `ArithOp` / `OverflowSafeSet` / `lin_defs`), `E-FFI-BUILTIN-SHADOW` protection, and branch-free ISO C99 `uint64_t` lowering.
2. **Optional Monitored C99 FFI Wrappers (`--monitored-ffi`, `C99FfiMonitorMode`, `lam_monitored_ext_*`)**: Opt-in `CodegenOptions` contract wrappers enforcing Layer-2 linear-capability integrity/aliasing/conservation checks (`E-FFI-LINEAR-VIOLATION`) and Layer-3 `PreCallSnapshot` + `requires`/`ensures` checks (`E-FFI-CONTRACT-VIOLATION`, `ContractBlame::Caller` vs. `ContractBlame::Host`) using strictly portable ISO C99 65-bit two-word comparison arithmetic (`lam_i65_t` — **zero `__int128` GNU extensions**, compiling cleanly under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`), with **zero overhead** when `--monitored-ffi` is off.
3. **Reusable Pure-`std` OS Clock / Timer / Loopback-Socket Drivers & C99 Helper Templates**: `#![forbid(unsafe_code)]`, `Send + Sync`, `HostPurity::EffectRoot` Rust `HostRegistry` drivers (`ClockDriver`, `TimerDriver`, `LoopbackSocketDriver`) in deterministic virtual/mock and real OS modes, plus matching ISO C99 (`MockDeterministic`) and POSIX.1-2008 (`PosixOs`) `lam_ext_*` driver generators that pass `--monitored-ffi` Layer-2 and Layer-3 audits cleanly.
4. **Cross-Crate Ownership Matrix (`C-052` / `C-054` / `C-055`), Worked `POS-01`..`POS-04` and `NEG-01`..`NEG-04` Repair Diagnostics, and `OQ-018-*` Open Questions & Blind Spots** (`DEC-004`, `G06`).

---

## Formalism & Design

### 1. Pure Bitwise, Shift, and Rotate `i64` Builtins (`OQ-016-1`)

#### 1.1 Surface Signatures, `λ_F⁰` Typing, and `LPVM_L` Representation
Surface `.lam` programs opt into total, two's-complement 64-bit bitwise operations via standard `extern proc` declarations (requiring zero parser, lexer, or `λ_F⁰` changes):

```lam
extern proc bitand_i64(a: Int, b: Int) -> Int;
extern proc bitor_i64(a: Int, b: Int) -> Int;
extern proc bitxor_i64(a: Int, b: Int) -> Int;
extern proc shl_i64(a: Int, shift: Int) -> Int;
extern proc lshr_i64(a: Int, shift: Int) -> Int;
extern proc rotr_i64(a: Int, shift: Int) -> Int;
```

- **Flow Typing (`λ_F⁰`, `crates/laminar-flow/src/check.rs`)**: All operands and results have unrestricted type `Int` (`Unrestricted(Int)`), threading linear contexts unchanged with zero `T05` residual carrier outputs. Passing any non-`Int` operand (such as `Bool`, `!Bytes`, or linear `Buf`) fails Stage 2 with **`E-FLOW-TYPE-MISMATCH`**.
- **Erased `LPVM_L` Signatures**: Every one of the six builtins lowers to `ExternSig::new(op, vec![PlainType::int(), PlainType::int()], vec![PlainType::int()])`.
- **Uniform `PrimOp` / `Call` Dispatch**: All four crates (`crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/`, `crates/laminar-codegen/`) recognize all six names uniformly across both `LpvmGoal::PrimOp { op, .. }` and `LpvmGoal::Call { callee, .. }` whenever `callee` is not shadowed by a user-defined `LpvmProc` in `module.procs` (matching `wrapping_{add,sub,mul}_i64` in `specs/016-wrapping-compact-tco.md` §1.1).

#### 1.2 Exact Two's-Complement / `uint64_t` Mathematical & Operational Semantics
Let $\mathrm{MIN\_I64} = -2^{63} = -9223372036854775808$, $\mathrm{MAX\_I64} = 2^{63} - 1 = 9223372036854775807$, and $I_{64} = [\mathrm{MIN\_I64}, \mathrm{MAX\_I64}]$. Define the exact two's-complement bijection between $I_{64}$ and $U_{64} = \{0, 1, \dots, 2^{64} - 1\}$:

```text
to_u64(x)   := x mod_euclid 2^64                           ∈ [0, 2^64 - 1]
from_u64(u) := u  if u < 2^63  else  u - 2^64              ∈ [-2^63, 2^63 - 1]
```

For any operands $a, b \in I_{64}$, let $u_a = \mathrm{to\_u64}(a)$, $u_b = \mathrm{to\_u64}(b)$, and define the **masked 6-bit shift count**:

```text
s := to_u64(b) & 63   ∈ {0, 1, ..., 63}
```

*(Note on negative shift counts: under two's-complement `to_u64`, `b = -1` yields `to_u64(-1) & 63 = 63`, `b = -64` yields `0`, and `b = MIN_I64` yields `0`; both Rust `(b as u64) & 63` and ISO C99 `(uint64_t)b & UINT64_C(63)` compute the identical residue $s \in [0, 63]$.)*

| Primitive | Mathematical Bit Semantics | Safe-Rust `laminar-lpvm` Evaluation (`eval.rs`) | Boundary Identities |
| :--- | :--- | :--- | :--- |
| `bitand_i64(a, b ; z)` | `from_u64(u_a & u_b)` | `lhs & rhs` | `bitand_i64(-1, 255) == 255`; `bitand_i64(MIN_I64, MAX_I64) == 0` |
| `bitor_i64(a, b ; z)` | `from_u64(u_a \| u_b)` | `lhs \| rhs` | `bitor_i64(MIN_I64, MAX_I64) == -1`; `bitor_i64(x, 0) == x` |
| `bitxor_i64(a, b ; z)` | `from_u64(u_a ^ u_b)` | `lhs ^ rhs` | `bitxor_i64(x, -1)` is bitwise NOT; `bitxor_i64(x, x) == 0` |
| `shl_i64(a, shift ; z)` | `from_u64((u_a * 2^s) mod 2^64)` | `((lhs as u64) << ((rhs as u64) & 63)) as i64` | `shl_i64(1, 63) == MIN_I64`; `shl_i64(1, 64) == 1`; `shl_i64(MIN_I64, 1) == 0` |
| `lshr_i64(a, shift ; z)` | `from_u64(floor(u_a / 2^s))` *(zero-fill)* | `((lhs as u64) >> ((rhs as u64) & 63)) as i64` | `lshr_i64(-1, 1) == MAX_I64`; `lshr_i64(MIN_I64, 63) == 1`; `lshr_i64(-1, 64) == -1` |
| `rotr_i64(a, shift ; z)` | `from_u64(floor(u_a / 2^s) \| ((u_a * 2^((64 - s) & 63)) mod 2^64))` | `(lhs as u64).rotate_right(((rhs as u64) & 63) as u32) as i64` | `rotr_i64(1, 0) == 1`; `rotr_i64(1, 64) == 1`; `rotr_i64(1, 1) == MIN_I64`; `rotr_i64(1, -1) == 2` |

- **Logical vs. Arithmetic Right Shift Discipline**: `lshr_i64` is strictly a **zero-fill logical right shift** (`u_a >> s`). In `crates/laminar-lpvm/src/eval.rs`, `lshr_i64` MUST cast `lhs` to `u64` before shifting (`((lhs as u64) >> ((rhs as u64) & 63)) as i64`) and MUST NOT call signed `i64::wrapping_shr` (which sign-extends negative inputs).
- **Totality Property**: All six operations are total functions $I_{64} \times I_{64} \to I_{64}$. They **never** return `EvalError::ArithmeticOverflow` in `crates/laminar-lpvm/src/eval.rs` and **never** invoke `lam_trap_overflow` in `crates/laminar-codegen/`.

#### 1.3 Trusted `laminar-lpvm` Kernel, `E-FFI-BUILTIN-SHADOW`, and Parallel Reactor Safety
1. **`crates/laminar-lpvm/src/prim.rs`**: Add `"bitand_i64" | "bitor_i64" | "bitxor_i64" | "shl_i64" | "lshr_i64" | "rotr_i64"` to `is_builtin_prim(name)`.
   - Automatically includes all six names in `is_reserved_ffi_name(name)`, causing `HostRegistry::validate_registration` (`crates/laminar-lpvm/src/host.rs`) to reject any host registration attempt with **`E-FFI-BUILTIN-SHADOW`**.
   - Automatically excludes all six names from `validate_host_bindings`, `validate_parallel_host_bindings` (`E_reg` in `crates/laminar-pipeline/src/pipeline.rs` — making them lock-free and directly usable inside `--threads <N>` parallel reactors with zero `HostRegistry` entries), `resolve_and_validate_extern_contracts`, and `build_pipeline_prim_registry_with_purities`'s user-extern `EffectRoot` fallback (`crates/laminar-pipeline/src/bridge.rs`).
2. **`crates/laminar-lpvm/src/verify.rs`**: In `check_builtin_prim`, validate exact arity `(2 ; 1)` and exact ground types `(Int, Int ; Int)` alongside `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"`.
3. **`crates/laminar-lpvm/src/eval.rs`**: In `exec_prim`, add `"bitand_i64" | "bitor_i64" | "bitxor_i64" | "shl_i64" | "lshr_i64" | "rotr_i64"` with `require_arity(2, 1)?`, `eval_int` on both inputs, exact `u64` semantics from §1.2, and zero `ExecState` ledger mutations.

#### 1.4 Stage-4 `PrimSpec`, `Oct_≠` Transfer, `--strict-i64` Safety, and DCE (`crates/laminar-verify/src/verifier.rs`)
1. **`PrimRegistry::register_builtins()`**: Register each `op ∈ {"bitand_i64", "bitor_i64", "bitxor_i64", "shl_i64", "lshr_i64", "rotr_i64"}` with:
   ```rust
   self.register(PrimSpec {
       name: op.into(),
       inputs: vec!["x_0".into(), "y_0".into()],
       outputs: vec!["z_0".into()],
       requires: vec![],
       ensures: vec![
           atom(CmpOp::Le, cst(i64::MIN), var("z_0")),
           atom(CmpOp::Le, var("z_0"), cst(i64::MAX)),
       ],
       effect_class: PrimEffectClass::Pure,
   });
   ```
   - `effect_class: PrimEffectClass::Pure` allows Stage-4 2-phase neededness DCE (`Rule DCE-PureGoal`) to erase any dead bitwise computation whose output `z_0 ∉ N`.
   - `requires: vec![]` imposes zero preconditions.
   - `ensures` guarantees `MIN_I64 <= z_0 <= MAX_I64` under both `OverflowPolicy::AllowMathematical` and `OverflowPolicy::StrictI64`.
2. **Strict Exclusion from `ArithOp`, `OverflowSafeSet`, and `lin_defs`**:
   - `ArithOp::from_name` (`crates/laminar-verify/src/verifier.rs`) MUST return `None` for all six ops. Under `--strict-i64`, bitwise/shift/rotate operations **never** emit `E-VERIFY-INT-OVERFLOW`, and they are never tracked in `OverflowSafeSet`.
   - `record_goal_provenance` (`crates/laminar-verify/src/verifier.rs`) MUST **NOT** insert any `LinDef` entry for any of the six ops, ensuring bitwise outputs never unsoundly discharge `slice_bytes` `Case 3a`/`3b` bounds or linear difference proofs.
   - `collect_body_measure_uses` (`crates/laminar-verify/src/verifier.rs`) MUST include all six ops in the scalar-only skip arm alongside `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"`.
3. **Sound `Oct_≠` Forward Transfer (`apply_prim_post`)**:
   For `op ∈ {"bitand_i64", "bitor_i64", "bitxor_i64", "shl_i64", "lshr_i64", "rotr_i64"}` (`inputs.len() == 2 && outputs.len() == 1`, `z = &outputs[0].name`):
   1. **Base Machine-Width Bound**: Always conjoin `psi.add_var_ge(z, MIN_I64)` and `psi.add_var_le(z, MAX_I64)`.
   2. **Exact Singleton Constant Folding**: If `self.singleton_val(&inputs[0], psi) == Some(a)` and `self.singleton_val(&inputs[1], psi) == Some(b)` with `(MIN_I64..=MAX_I64).contains(&a)` and `(MIN_I64..=MAX_I64).contains(&b)`, compute the exact §1.2 `i64` result `res` and conjoin `psi.add_var_eq(z, i128::from(res))`.
   3. **Sound Exact Algebraic Identities & Non-Negative Mask / Positive Logical-Shift Bounds**:
      - **`bitand_i64`**:
        - If `sx == Some(0) || sy == Some(0)`: `psi.add_var_eq(z, 0)`.
        - Else if `inputs[0] == Reg(r1) && inputs[1] == Reg(r2) && r1 == r2`: `psi.add_diff_eq(z, r1, 0)` (`x & x == x`).
        - If `sx == Some(m)` with `(0..=MAX_I64).contains(&m)` (or symmetrically `sy == Some(m)` with `(0..=MAX_I64).contains(&m)`): conjoin **`psi.add_var_ge(z, 0)`** and **`psi.add_var_le(z, m)`**.
          *Soundness Proof*: Since $0 \le m \le 2^{63} - 1$, bit 63 of $m$ is $0$, so bit 63 of $u_a \mathbin{\&} u_m$ is $0$ (non-negative in two's-complement) and every remaining bit satisfies $((u_a)_k \wedge m_k) \le m_k$, yielding $0 \le \mathrm{from\_u64}(u_a \mathbin{\&} u_m) \le m$ for every $a \in I_{64}$ (including negative $a$).
      - **`bitor_i64`**:
        - If `sx == Some(-1) || sy == Some(-1)`: `psi.add_var_eq(z, -1)`.
        - Else if `inputs[0] == Reg(r1) && inputs[1] == Reg(r2) && r1 == r2`: `psi.add_diff_eq(z, r1, 0)`.
        - Else if `sx == Some(0)` and `inputs[1] == Reg(r)`: `psi.add_diff_eq(z, r, 0)` (and symmetrically `sy == Some(0)` with `inputs[0] == Reg(r)`).
      - **`bitxor_i64`**:
        - If `inputs[0] == Reg(r1) && inputs[1] == Reg(r2) && r1 == r2`: `psi.add_var_eq(z, 0)` (`x ^ x == 0`).
        - Else if `sx == Some(0)` and `inputs[1] == Reg(r)`: `psi.add_diff_eq(z, r, 0)` (and symmetrically `sy == Some(0)` with `inputs[0] == Reg(r)`).
      - **`shl_i64` / `lshr_i64` / `rotr_i64`**:
        - If `sx == Some(0)`: `psi.add_var_eq(z, 0)`.
        - Else if `sy == Some(b)` with `(MIN_I64..=MAX_I64).contains(&b)`:
          let `k = ((b as i64) as u64) & 63`.
          - If `k == 0` and `inputs[0] == Reg(r)`: `psi.add_diff_eq(z, r, 0)`.
          - If `op == "lshr_i64"` and `k >= 1`: let `hi = i128::from((u64::MAX >> k) as i64)`; conjoin **`psi.add_var_ge(z, 0)`** and **`psi.add_var_le(z, hi)`**.
            *Soundness Proof*: For any $u_a \in [0, 2^{64} - 1]$ and $k \in \{1, \dots, 63\}$, $\lfloor u_a / 2^k \rfloor \in [0, 2^{64-k} - 1] \subseteq [0, 2^{63} - 1]$, so bit 63 is $0$ and $\mathrm{from\_u64}(u_a \gg k) \in [0, \lfloor (2^{64}-1)/2^k \rfloor]$ for every $a \in I_{64}$.
   4. **No Unsound Monotonicity**: For symbolic non-constant operands outside the exact identities above (e.g., `bitxor_i64(x, 1)`, `shl_i64(x, 1)`, `rotr_i64(x, 1)`), `apply_prim_post` MUST NOT assert linear ordering (`z > x`, `z < x`, `z == 2 * x`, etc.). In `apply_prim_backward_refinement`, bitwise operations perform no unsound linear inversion.

#### 1.5 Branch-Free ISO C99 `uint64_t` Lowering (`crates/laminar-codegen/`)
1. **`crates/laminar-codegen/src/prelude.rs`**: Add one 5-line, strictly conforming ISO C99 `static inline` helper for `rotr_i64` (avoiding double evaluation of `x`/`shift` and preventing ISO C99 §6.5.7¶3 shift-by-64 UB):
   ```c
   static inline int64_t lam_rotr_i64(int64_t x, int64_t shift) {
       uint64_t u = (uint64_t)x;
       unsigned int s = (unsigned int)((uint64_t)shift & UINT64_C(63));
       return (int64_t)((u >> s) | (u << ((64U - s) & 63U)));
   }
   ```
   - **ISO C99 §6.5.7¶3 UB-Freedom Proof**: Because `s ∈ {0, ..., 63}`:
     - When `s == 0`: `u >> 0` shifts by `0 < 64`, and `(64U - 0U) & 63U == 0U < 64`, so `u << 0` shifts by `0 < 64` and `(u >> 0) | (u << 0) == u`.
     - When `1 <= s <= 63`: `64U - s ∈ {1, ..., 63}`, so `(64U - s) & 63U == 64U - s < 64`.
     - Neither shift count can ever be negative or `>= 64` for any `int64_t shift`, and both shifts operate on unsigned `uint64_t` (avoiding signed shift UB in §6.5.7¶4–¶5). Modern C compilers (`gcc -O2`, `clang -O2`) recognize this exact idiom and lower it to a single branch-free hardware rotate instruction (`rorq` / `ror`).
2. **`crates/laminar-codegen/src/emit.rs`**:
   - Add all six names to `is_codegen_builtin` (suppressing foreign `extern` prototypes) and to `validate_builtin_arity` (`in_len == 2 && outputs.len() == 1`).
   - Do **NOT** add them to `is_arith_op` (never querying `opts.overflow_safe`, never emitting `lam_*_i64_checked`).
   - In `ProcEmitCtx::emit_builtin`, emit unconditional branch-free `uint64_t` C99 expressions:
     ```c
     /* bitand_i64(a, b ; z) */
     int64_t r_<z> = (int64_t)((uint64_t)(<a>) & (uint64_t)(<b>));

     /* bitor_i64(a, b ; z) */
     int64_t r_<z> = (int64_t)((uint64_t)(<a>) | (uint64_t)(<b>));

     /* bitxor_i64(a, b ; z) */
     int64_t r_<z> = (int64_t)((uint64_t)(<a>) ^ (uint64_t)(<b>));

     /* shl_i64(a, shift ; z) */
     int64_t r_<z> = (int64_t)((uint64_t)(<a>) << (unsigned int)((uint64_t)(<shift>) & UINT64_C(63)));

     /* lshr_i64(a, shift ; z) */
     int64_t r_<z> = (int64_t)((uint64_t)(<a>) >> (unsigned int)((uint64_t)(<shift>) & UINT64_C(63)));

     /* rotr_i64(a, shift ; z) */
     int64_t r_<z> = lam_rotr_i64(<a>, <shift>);
     ```
   All six compile cleanly with zero warnings under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` and `-fsanitize=undefined`.

---

### 2. Monitored C99 FFI Contract Wrappers (`--monitored-ffi`, `lam_monitored_ext_*`, `OQ-012-3`)

#### 2.1 `C99FfiMonitorMode` & `CodegenOptions` Seam (`crates/laminar-codegen/src/lib.rs`)
Because `crates/laminar-codegen/` depends strictly on `crates/laminar-core/` (`DEC-007`), `laminar_core::ProcContracts` is already available with zero new crate dependencies. Extend `crates/laminar-codegen/src/lib.rs` with:

```rust
use std::collections::BTreeMap;
use laminar_core::ProcContracts;

/// Runtime Layer-2 / Layer-3 FFI contract-monitoring mode for generated ISO C99
/// foreign call wrappers (`specs/018-bitwise-and-monitored-c99-ffi.md` §2, `OQ-012-3`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum C99FfiMonitorMode {
    /// Default (`--monitored-ffi` omitted): direct calls to `lam_ext_<slug>` with
    /// zero wrapper functions, zero snapshot overhead, and zero extra prelude helpers.
    #[default]
    Disabled,
    /// Verified `--monitored-ffi` mode (`laminar emit-c --monitored-ffi`): Stage-4
    /// `Oct_≠` has statically discharged `.lam` caller `requires`; generated
    /// `lam_monitored_ext_<slug>` shims enforce Layer-2 linear-capability checks
    /// (`E-FFI-LINEAR-VIOLATION`) and Layer-3 `ensures` postconditions (`ContractBlame::Host`).
    EnsuresOnly,
    /// Full bidirectional boundary monitoring (`CodegenOptions` library / unverified
    /// embedding): enforces Layer-3 `requires` (`ContractBlame::Caller`) before invoking
    /// `lam_ext_<slug>`, then Layer-2 linear checks and Layer-3 `ensures`
    /// (`ContractBlame::Host`) upon return.
    RequiresAndEnsures,
}
```

Extend `CodegenOptions` (keeping `Default::default()` 100% backwards-compatible with zero overhead when disabled) with:
- `pub monitored_ffi: C99FfiMonitorMode` (default `C99FfiMonitorMode::Disabled`);
- `pub extern_contracts: BTreeMap<String, ProcContracts>` (default empty; populated from `artifact.extern_contracts` in `crates/laminar-cli/src/lib.rs` when invoking `emit_c_module`);
- Builder helpers `CodegenOptions::with_monitored_ffi(self, mode: C99FfiMonitorMode) -> Self` and `CodegenOptions::with_extern_contracts(self, contracts: BTreeMap<String, ProcContracts>) -> Self`.

**Zero-Overhead Invariant (`C99FfiMonitorMode::Disabled`)**: When `opts.monitored_ffi == C99FfiMonitorMode::Disabled`, `emit_c_module` emits **zero** `lam_i65_t` helpers, **zero** `lam_trap_ffi_*` helpers, **zero** `lam_monitored_ext_*` shims, and lowers every non-builtin foreign call directly to `lam_ext_<slug>(...)`—producing output 100% identical to Horizon-6 codegen.

**Unchanged Foreign C ABI**: Even when `opts.monitored_ffi != C99FfiMonitorMode::Disabled`, the user-linked external prototype `extern <RetTy> lam_ext_<slug>(...)` (`specs/012-c99-codegen.md` §5.1) is **100% unchanged**. Generated Laminar call sites inside `lam_p_*` invoke `static <RetTy> lam_monitored_ext_<slug>(..., "<caller_proc>")` instead of `lam_ext_<slug>(...)`, passing the originating Laminar procedure name `self.proc_ir.name` (even inside mutual-TCO SCC trampolines, matching `specs/016-wrapping-compact-tco.md` §3.5) for exact blame attribution.

#### 2.2 Strictly Portable ISO C99 Overflow-Safe 65-Bit Contract Arithmetic (`lam_i65_t`, Zero `__int128`)
In `specs/008-host-contract-monitors.md` §4.1, Stage-6A Rust evaluates every `LinTerm` in `i128` to match `OctDomain`'s mathematical $\mathbb{Z}$ semantics without `i64` overflow. ISO/IEC 9899:1999 does **not** define `__int128` (gcc/clang reject `__int128` under `-std=c99 -pedantic -Werror`).

Observe that every `LinTerm` (`Base(Const(c))`, `Base(Var(r))`, `Base(Measure(m, r))`, `VarOffset { reg, offset }`, `MeasureOffset { measure, reg, offset }`) is the sum of at most two `int64_t` values $\text{base} + \text{off} \in [-2^{64},\; 2^{64} - 2]$. Therefore, a two-word sign-extended 65-bit struct `(int64_t hi, uint64_t lo)` representing exact mathematical integer $\text{hi} \cdot 2^{64} + \text{lo}$ ($\text{hi} \in \{-1, 0\}$) is **100% exact, 100% portable ISO C99, and 100% UB-free**:

```c
typedef struct {
    int64_t hi;   /* exact value = hi * 2^64 + lo; hi in {-1, 0} for any i64 + i64 */
    uint64_t lo;
} lam_i65_t;

static inline lam_i65_t lam_i65_add_i64(int64_t a, int64_t b) {
    int64_t ah = (a < 0) ? INT64_C(-1) : INT64_C(0);
    int64_t bh = (b < 0) ? INT64_C(-1) : INT64_C(0);
    uint64_t al = (uint64_t)a;
    uint64_t bl = (uint64_t)b;
    uint64_t lo = al + bl;
    int64_t carry = (lo < al) ? INT64_C(1) : INT64_C(0);
    return (lam_i65_t){ .hi = ah + bh + carry, .lo = lo };
}

static inline int lam_i65_cmp(lam_i65_t x, lam_i65_t y) {
    if (x.hi < y.hi) { return -1; }
    if (x.hi > y.hi) { return 1; }
    if (x.lo < y.lo) { return -1; }
    if (x.lo > y.lo) { return 1; }
    return 0;
}

static inline void lam_fmt_i65(FILE *stream, lam_i65_t v) {
    if (v.hi == 0) {
        fprintf(stream, "%" PRIu64, v.lo);
    } else if (v.hi == -1) {
        if (v.lo == 0) {
            fputs("-18446744073709551616", stream);
        } else {
            uint64_t mag = (uint64_t)0 - v.lo;
            fprintf(stream, "-%" PRIu64, mag);
        }
    }
}
```

- **Exactness & Zero-UB Proof**:
  - For every `int64_t x`: if $x \ge 0$, `xh = 0, xl = x`, so $\text{xh}\cdot 2^{64} + \text{xl} = x$; if $x < 0$, `xh = -1, xl = x + 2^64`, so $\text{xh}\cdot 2^{64} + \text{xl} = -2^{64} + x + 2^{64} = x$.
  - Unsigned `al + bl` wraps iff `al + bl >= 2^64` iff `lo < al`, in which case `carry = 1` adds $2^{64}$ to `hi`, so `(ah + bh + carry) * 2^64 + lo == a + b` identically over $\mathbb{Z}$.
  - Because `ah, bh ∈ {-1, 0}` and `carry ∈ {0, 1}` (and `ah == bh == -1` always yields `al >= 2^63 ∧ bl >= 2^63 => carry == 1`), `ah + bh + carry ∈ {-1, 0}` never overflows `int64_t`.
  - `lam_i65_cmp` orders `(hi, lo)` lexicographically, which is strictly order-isomorphic to $\mathbb{Z}$ since $0 \le \text{lo} < 2^{64}$.
  - `lam_fmt_i65` prints byte-identical decimal integers to Rust `i128::Display` across the entire interval $[-2^{64}, 2^{64} - 2]$ (including `INT64_MAX + 1 = 9223372036854775808`, `INT64_MIN - 1 = -9223372036854775809`, and `INT64_MIN + INT64_MIN = -18446744073709551616`).

#### 2.3 Prelude Handle Minting & Monitored FFI Trap Helpers
1. **Sanctioned C99 Handle Constructor (`crates/laminar-codegen/src/prelude.rs`)**:
   Alongside existing `lam_alloc_buf_*`, `lam_close_handle_void`, and `lam_close_handle_receipt`, add:
   ```c
   static inline lam_handle_t lam_alloc_handle(const char *label) {
       lam_rt_live_handles += 1;
       return (lam_handle_t){ .id = lam_rt_next_id++, .label = (label != NULL) ? label : "" };
   }
   ```
   so C99 foreign functions (including OS timer and loopback-socket drivers in §3.4) mint tracked `lam_handle_t` capabilities matching `lam_rt_live_handles` and `lam_rt_next_id` without forging raw IDs.
2. **Monitored FFI Trap Helpers (emitted ONLY when `opts.monitored_ffi != C99FfiMonitorMode::Disabled`)**:
   ```c
   static inline void lam_trap_ffi_type(const char *ext, const char *proc, const char *detail) {
       fprintf(
           stderr,
           "LAMINAR RUNTIME TRAP [E-FFI-TYPE-MISMATCH]: host `%s` in `%s` failed structural check: %s\n",
           ext, proc, detail
       );
       lam_rt_release_frozen();
       exit(1);
   }

   static inline void lam_trap_ffi_linear(const char *ext, const char *proc, const char *detail) {
       fprintf(
           stderr,
           "LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]: host `%s` in `%s` %s\n",
           ext, proc, detail
       );
       lam_rt_release_frozen();
       exit(1);
   }

   static inline void lam_trap_ffi_contract(
       const char *blame,
       const char *kind,
       const char *ext,
       const char *proc,
       const char *atom_str,
       const char *op_str,
       lam_i65_t lhs,
       lam_i65_t rhs,
       const char *witness
   ) {
       fprintf(
           stderr,
           "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (%s): `%s` in `%s` violated %s `%s` (`",
           blame, ext, proc, kind, atom_str
       );
       lam_fmt_i65(stderr, lhs);
       fprintf(stderr, " %s ", op_str);
       lam_fmt_i65(stderr, rhs);
       if (witness != NULL && witness[0] != '\0') {
           fprintf(stderr, "` is false; witness: `%s`)\n", witness);
       } else {
           fputs("` is false)\n", stderr);
       }
       lam_rt_release_frozen();
       exit(1);
   }
   ```
   *(Notice exact structural alignment with `EvalError::Display` and `to_ffi_diagnostic` in `crates/laminar-lpvm/src/eval.rs` and `specs/008-host-contract-monitors.md` §4.3: `(caller)` + `precondition` for `ContractBlame::Caller`, `(host)` + `postcondition` for `ContractBlame::Host`, exact canonical infix `RelAtom`, exact mathematical `lhs <op> rhs`, concrete boundary `witness`, deterministic `lam_rt_release_frozen()`, and `exit(1)`.)*

#### 2.4 Exact 7-Step Execution Protocol Inside `lam_monitored_ext_<slug>`
For every non-builtin `CodegenExtern` `e` with erased inputs `[A_0, ..., A_{m-1}]`, erased outputs `[B_0, ..., B_{n-1}]`, and optional `contracts = opts.extern_contracts.get(&e.name)`:

Let `mangle::monitored_extern_fn_name(&e.name)` produce `lam_monitored_ext_<mangle_slug(&e.name)>`. Its C99 signature appends `const char *lam_caller_proc` after `e`'s erased parameters (`(const char *lam_caller_proc)` when `m == 0`). If no check inside the wrapper references `lam_caller_proc`, emit `(void)lam_caller_proc;` to guarantee zero `-Werror=unused-parameter` warnings.

The wrapper body executes the exact 7-step precedence order of `specs/008-host-contract-monitors.md` §4.2:

1. **Step 1 — Input Structural Sanity**:
   Validate input `Sum` tags (`tag == 0 || tag == 1`), `!Bytes` headers (`len >= 0 && offset >= 0 && (len == 0 || data != NULL)`), and non-NULL `Zip` pointers before extracting measures (trapping with `lam_trap_ffi_type` on corruption).
2. **Step 2 — Zero-Copy Stack `PreCallSnapshot` & Layer-2 Ledger Snapshot**:
   Before calling `lam_ext_<slug>`, capture:
   - **Layer-3 Measure/Scalar Snapshot** (zero heap copies; stack locals only):
     - `Int`: `int64_t _pre_in_<i> = r_in_<i>;`
     - `Bool`: `int64_t _pre_in_<i> = r_in_<i> ? INT64_C(1) : INT64_C(0);`
     - `Buf`: `int64_t _pre_len_in_<i> = r_in_<i>.len;`
     - `!Bytes`: `int64_t _pre_len_in_<i> = r_in_<i>.len;`
     - `List(T)`: `int64_t _pre_len_in_<i> = (r_in_<i> != NULL) ? r_in_<i>->len : INT64_C(0);`
     - `Zip(T)`: `int64_t _pre_depth_in_<i> = lam_zip_depth_<slug>(r_in_<i>);` (emitted `static inline` loop counting `tag == 1` `Next` links without recursion).
   - **Layer-2 Capability & Counter Snapshot** (emitted whenever any input or output type contains a linear `Buf`, `Handle`, or `ClosedReceipt`):
     - `uint64_t _pre_next_id = lam_rt_next_id;`
     - `size_t _pre_live_bufs = lam_rt_live_bufs;`
     - `size_t _pre_live_handles = lam_rt_live_handles;`
     - Flat call-local capability table `lam_cap_list_t _in_caps` collecting every `(tag ∈ {LAM_CAP_BUF, LAM_CAP_HANDLE, LAM_CAP_RECEIPT}, id, ptr)` recursively reachable from `r_in_0 .. r_in_{m-1}` (storing `b.data` in `ptr` for `Buf` and `NULL` for `Handle`/`Receipt`), plus counts `_in_buf_count` and `_in_handle_count`.
     *(Small inline stack storage e.g. `lam_cap_entry_t inline_buf[16]` with `realloc` spillover only if `> 16` nested capabilities appear in a list, freed before return/trap so zero heap leaks occur.)*
3. **Step 3 — Entry `requires` Check (ONLY when `opts.monitored_ffi == C99FfiMonitorMode::RequiresAndEnsures`)**:
   For each `req ∈ contracts.requires` in declaration order:
   - Compute `_lhs = lam_i65_add_i64(...)` and `_rhs = lam_i65_add_i64(...)` from `_pre_*` locals and constants.
   - If `!(lam_i65_cmp(_lhs, _rhs) <op> 0)`: format witness of captured `in_*` scalars/measures into a stack `char _wit[512]` via `snprintf` (truncating cleanly without buffer overflow) and call `lam_trap_ffi_contract("caller", "precondition", "<e.name>", lam_caller_proc, "<atom>", "<op>", _lhs, _rhs, _wit)` **before** invoking `lam_ext_<slug>`.
4. **Step 4 — Raw Foreign C Invocation**:
   Invoke `lam_ext_<slug>(r_in_0, ..., r_in_{m-1})`, binding `_ret` (`n >= 2`), `_out_0` (`n == 1`), or `void` (`n == 0`).
5. **Step 5 — Output Structural Sanity (`E-FFI-TYPE-MISMATCH`)**:
   Recursively verify every returned `Sum` has `tag == 0 || tag == 1`, every returned `!Bytes` satisfies `s.len >= 0 && s.offset >= 0 && (s.len == 0 || s.data != NULL)`, and every returned `Zip` is non-NULL with valid `tag ∈ {0, 1}`. Any failure calls `lam_trap_ffi_type` before Step 6 or Step 7.
6. **Step 6 — Layer-2 Linear Capability Audit (`E-FFI-LINEAR-VIOLATION`, Strictly Before Step 7)**:
   Whenever any input or output type contains a linear `Buf`, `Handle`, or `ClosedReceipt`, recursively traverse every returned output into `lam_cap_list_t _out_caps` (counting `_out_buf_count` and `_out_handle_count`) and enforce four decidable checks in deterministic order:
   1. **Capability Structural Validity**:
      - Every returned `lam_buf_t b` MUST satisfy `b.data != NULL && b.len >= 0 && b.cap >= b.len && b.id != 0` (catching `NULL` data pointers, zero-initialized `(lam_buf_t){0}`, negative lengths, and `cap < len`).
      - Every returned `lam_handle_t h` MUST satisfy `h.id != 0`.
      - Every returned `lam_receipt_t r` MUST satisfy `r.id != 0 && r.handle_id != 0`.
   2. **Unit Multiplicity & Pointer-Aliasing Check (`(Ledger-2)`)**:
      - No two entries in `_out_caps` may share `(tag, id)` (duplicate capability ID).
      - No two `LAM_CAP_BUF` entries in `_out_caps` may share the same `ptr` (`b1.data == b2.data`), catching buggy C hosts that shallow-copy `lam_buf_t` and bump `.id` to evade ID checks.
   3. **Capability Provenance Check (`(Ledger-3)` Forgery/Stashing)**:
      - Every `(tag, id) ∈ _out_caps` MUST satisfy either `(tag, id) ∈ _in_caps` OR `_pre_next_id <= id && id < lam_rt_next_id` (freshly minted during this call via `lam_alloc_buf_*`, `lam_alloc_handle`, or `lam_close_handle_receipt`). Returning an unminted `id >= lam_rt_next_id` or a stashed `id < _pre_next_id` not in `_in_caps` traps immediately as forged/stashed capability.
   4. **Exact Linear Conservation Count Check (`(Ledger-3)` Leaks & Resurrections)**:
      - Overflow-free `size_t` ledger equations:
        ```c
        if (_in_buf_count + lam_rt_live_bufs != _out_buf_count + _pre_live_bufs) {
            lam_trap_ffi_linear("<e.name>", lam_caller_proc,
                "violated linear `Buf` conservation (leaked input, forged allocation, or resurrected freed buffer)");
        }
        if (_in_handle_count + lam_rt_live_handles != _out_handle_count + _pre_live_handles) {
            lam_trap_ffi_linear("<e.name>", lam_caller_proc,
                "violated linear `Handle` conservation (leaked input, forged handle, or resurrected closed handle)");
        }
        ```
      - *Exact Precedence*: Step 6 runs strictly **before** Step 7 so a buggy C host that both corrupts/leaks/aliases a `lam_buf_t` and falsifies an `ensures` atom traps deterministically with **`E-FFI-LINEAR-VIOLATION`**, matching `specs/008-host-contract-monitors.md` §4.2 & `NEG-03`.
7. **Step 7 — Layer-3 `ensures` Postcondition Monitor (`E-FFI-CONTRACT-VIOLATION`, `ContractBlame::Host`)**:
   For each `ens ∈ contracts.ensures` in declaration order:
   - Evaluate `_lhs = lam_i65_add_i64(...)` and `_rhs = lam_i65_add_i64(...)`, reading `in_i` from `_pre_*` locals and `out_j` from the returned output value(s).
   - If `!(lam_i65_cmp(_lhs, _rhs) <op> 0)`: format the deterministic witness (`in_*` then `out_*` scalars/measures in ascending index order) into `_wit` and call `lam_trap_ffi_contract("host", "postcondition", "<e.name>", lam_caller_proc, "<atom>", "<op>", _lhs, _rhs, _wit)`.
8. **Return**: Free any heap spillover of `_in_caps` / `_out_caps` and return `_ret` / `_out_0` / `void`.

#### 2.5 CLI Integration (`laminar emit-c --monitored-ffi`, Card `C-055`)
Extend `laminar emit-c` (`crates/laminar-cli/src/lib.rs`) with boolean flag `--monitored-ffi`:

```text
laminar emit-c <file.lam> [--package-root <dir>]
                          [--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>]]
                          [--strict-i64]
                          [--monitored-ffi]
                          [--diagnostics=text|json]
```

- Because `laminar emit-c` always runs full Stage 1–5 verification (`verify_horn == true`), `--monitored-ffi` sets `codegen_opts.monitored_ffi = C99FfiMonitorMode::EnsuresOnly` and forwards `codegen_opts.extern_contracts = artifact.extern_contracts`.
- Passing `--monitored-ffi` to any other subcommand (`check`, `verify`, `emit-lpvm`, `run`) fails deterministically on `stderr` with **exit code `2`** (`CLI ERROR: unknown option \`--monitored-ffi\` for \`laminar <subcmd>\`` or explicit subcommand-restriction error).

---

### 3. Reusable Pure-`std` OS Clock, Timer, and Loopback-Socket Host Drivers

#### 3.1 Canonical `.lam` Driver Interface & Relational Contracts
All three reusable OS drivers use the reserved `host_*` prefix (guaranteed never to collide with built-in `LPVM_L` primitives under `E-FFI-BUILTIN-SHADOW`), linear `Handle` / `Handle / Handle` capability threading (`T05`), and pure 2-variable `Oct_≠` `requires`/`ensures` contracts checked statically at Stage 4 and dynamically by Layer-2/Layer-3 monitors in both Rust and `--monitored-ffi` C99:

```lam
// 1. Monotonic Clock Driver (`ClockDriver`)
extern proc host_clock_now_ns() -> Int
  ensures 0 <= result;

// 2. Monotonic Deadline Timer Driver (`TimerDriver`)
extern proc host_timer_arm(delay_ns: Int) -> Handle
  requires 0 <= delay_ns;

extern proc host_timer_is_ready(t: Handle / Handle) -> Bool;

extern proc host_timer_cancel(t: Handle) -> 1;

// 3. Loopback Socket Driver (`LoopbackSocketDriver`, strictly `127.0.0.1`)
extern proc host_sock_bind_loopback(port: Int) -> Handle
  requires 0 <= port && port <= 65535;

extern proc host_sock_local_port(s: Handle / Handle) -> Int
  ensures 0 <= result && result <= 65535;

extern proc host_sock_send_to(s: Handle / Handle, dst_port: Int, payload: !Bytes) -> Int
  requires 0 <= dst_port && dst_port <= 65535
  ensures  0 <= result && result <= len(payload);

extern proc host_sock_recv(s: Handle / Handle, max_len: Int) -> !Bytes
  requires 0 <= max_len
  ensures  0 <= len(result) && len(result) <= max_len;

extern proc host_sock_close(s: Handle) -> 1;
```

*(Note on `Handle -> 1` destructors: Returning `1` from `host_timer_cancel` and `host_sock_close` allows them to run directly inside both ordinary `proc` bodies and `Reactor⁰` `shutdown` reactions (`state: h : Handle / 1, triggers: (shutdown) -> 1`) without leaving an unconsumed linear `ClosedReceipt`, while still enforcing exact linear consumption of every opened `Handle` via `E-FLOW-UNCONSUMED-LINEAR` and `E-FFI-LINEAR-VIOLATION`.)*

#### 3.2 Pure-`std` `#![forbid(unsafe_code)]` Rust Drivers (`crates/laminar-lpvm/`, Card `C-052`)
Add a dedicated `drivers` module inside `crates/laminar-lpvm/src/` (re-exported from `crates/laminar-lpvm/src/lib.rs` and `crates/laminar-pipeline/src/lib.rs`) using strictly Rust `std` (`std::time::Instant`, `std::net::{Ipv4Addr, SocketAddrV4, UdpSocket}`, `std::sync::{Arc, Mutex, atomic::{AtomicI64, AtomicU16, Ordering}}`, `std::collections::{BTreeMap, VecDeque}`):

| Driver Type | Dual Modes | Registered Externs (Erased `ExternSig`) | `Send + Sync` & `HostPurity` |
| :--- | :--- | :--- | :--- |
| **`ClockDriver`** | `ClockDriver::virtual_at(start_ns: i64, step_ns: i64)` (rejects negative args; each `now_ns()` / `host_clock_now_ns` / `TimerDriver` read returns the current counter and **post-increments** by `step_ns`, saturating at `i64::MAX`; also exposes non-advancing `peek_ns()` and `advance_ns(dt: i64)`)<br>`ClockDriver::os_monotonic()` (`Instant::now()` epoch, saturating to `i64::MAX`) | `host_clock_now_ns( ; Int)` | `register_sync_raw`, **`HostPurity::EffectRoot`** |
| **`TimerDriver`** | `TimerDriver::with_clock(clock: ClockDriver)` (inherits virtual or OS clock; stores `BTreeMap<u64, i64>` deadlines keyed by `OwnedHandle::id()` behind `Arc<Mutex<...>>`) | `host_timer_arm(Int ; Handle)`<br>`host_timer_is_ready(Handle ; Bool, Handle)`<br>`host_timer_cancel(Handle ; )` | `register_sync_raw`, **`HostPurity::EffectRoot`** |
| **`LoopbackSocketDriver`** | `LoopbackSocketDriver::virtual_loopback()` (in-memory `Arc<Mutex<...>>` loopback datagram switch, ephemeral ports starting at `40000`, zero OS FDs, 100% deterministic in restricted sandboxes)<br>`LoopbackSocketDriver::os_udp_loopback()` (non-blocking `UdpSocket::bind(SocketAddrV4::new(Ipv4Addr::LOCALHOST, port))`; strictly `127.0.0.1` — never external network) | `host_sock_bind_loopback(Int ; Handle)`<br>`host_sock_local_port(Handle ; Int, Handle)`<br>`host_sock_send_to(Handle, Int, !Bytes ; Int, Handle)`<br>`host_sock_recv(Handle, Int ; !Bytes, Handle)`<br>`host_sock_close(Handle ; )` | `register_sync_raw`, **`HostPurity::EffectRoot`** |

Every driver exposes `pub fn register(&self, host: &mut HostRegistry) -> Result<(), Box<Diagnostic>>` (and a convenience `OsHostDrivers::register_all(&self, host: &mut HostRegistry)` bundle).

**Operational Contracts & Error Discipline**:
1. **Virtual Clock Post-Increment Semantics (`ClockDriver::virtual_at`)**: In virtual mode initialized at `(start_ns, step_ns)` (`start_ns >= 0`, `step_ns >= 0`), every logical clock observation (`ClockDriver::now_ns()`, `host_clock_now_ns()`, and `TimerDriver`'s internal `host_timer_arm` / `host_timer_is_ready` reads) atomically reads the current counter `t` and **post-increments** the counter to `t.saturating_add(step_ns)` (yielding `start_ns`, `start_ns + step_ns`, `start_ns + 2 * step_ns`, ...). Callers needing manual time advancement pass `step_ns = 0` and call `advance_ns(dt)` (`dt >= 0`); `peek_ns()` reads without incrementing.
2. **Non-Blocking Receive Semantics (`host_sock_recv`)**: When the loopback queue is empty (or `os_udp_loopback` returns `ErrorKind::WouldBlock`), `host_sock_recv` returns empty `SharedBytes::from_bytes(&[])` (`len == 0`) rather than blocking the reactor worker thread, preserving `0 <= len(result) <= max_len` and superdense step liveness. If a queued datagram exceeds `max_len`, it truncates deterministically to `max_len` bytes (`0 <= len(result) <= max_len`).
3. **Octet Normalization (`host_sock_send_to`)**: Each word `w` in `payload: !Bytes` transmits its low octet `(w & 0xFF) as u8` (consistent with `get_byte` in `specs/006-byte-literals.md`). Sending to an unbound port in `virtual_loopback` drops the datagram cleanly like UDP and returns `payload.len() as i64` (`0 <= result <= len(payload)`).
4. **Unknown Handle / OS Error Trapping**: Passing a handle ID absent from a driver's internal table, binding an already-bound port, or encountering an OS socket error returns `Err(HostTrap::new(...))` cleanly without panicking and without corrupting `HostCallCtx` linearity.
5. **Linear Capability Accounting**:
   - `host_timer_arm` and `host_sock_bind_loopback` mint `OwnedHandle` exclusively via `ctx.alloc_handle(...)`.
   - `host_timer_is_ready`, `host_sock_local_port`, `host_sock_send_to`, and `host_sock_recv` preserve the exact `Handle` `id` via `&mut HostHandle` (`T05`).
   - `host_timer_cancel` and `host_sock_close` remove the handle's internal entry and call `ctx.close_handle_unit(h)`.

#### 3.3 Thread-Safety & Parallel Reactor Effect Discipline (`specs/013-parallel-reactor-scheduler.md`)
All three drivers deliberately combine **`HostHandler::Sync` (`register_sync_raw`)** with **`HostPurity::EffectRoot`**:
- **Zero `E-FFI-NOT-THREAD-SAFE`**: Every driver handler is `Send + Sync` (internal state protected by `AtomicI64` or `Mutex`), so parallel reactors using `--threads >= 2` can safely embed clock, timer, and loopback-socket drivers inside `std::thread::scope` without `unsafe` code.
- **Deterministic Effect Serialization (`E-FFI-PARALLEL-EFFECT-RACE`)**: Because every driver callback is classified `HostPurity::EffectRoot`:
  1. Stage-4 neededness DCE (`Extern-Effect-Default`, `specs/007-host-ffi.md` §1.2) never erases driver calls even when a caller ignores an `Int` return value (e.g., `let _ = host_sock_send_to(~s, port, pkt);`).
  2. Stage-5.5 `validate_parallel_host_bindings` (`crates/laminar-pipeline/src/pipeline.rs`) **accepts** `--threads >= 2` whenever all reactions calling OS drivers lie along a single causal chain in `γ_N` (while pure bitwise/hash/compaction reactions fan out concurrently across workers), and **rejects** with **`E-FFI-PARALLEL-EFFECT-RACE`** whenever two causally incomparable reactions invoke clock, timer, or socket drivers concurrently (preventing nondeterministic wall-clock or socket-order interleavings from breaking `1`-vs-`N` Banach trace determinism!).

#### 3.4 Optional Matching C99 Driver Helper Generators (`crates/laminar-codegen/`, Card `C-054`)
Add a `drivers` module inside `crates/laminar-codegen/src/` exporting:

```rust
/// Target backend mode for generated C99 OS host driver implementations
/// (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum C99DriverMode {
    /// Strictly portable ISO C99 (`-std=c99 -Wall -Wextra -Werror -pedantic -O2`),
    /// zero POSIX headers: deterministic virtual clock, timer table, and in-memory
    /// loopback datagram queue matching Rust `virtual_*` drivers.
    MockDeterministic,
    /// POSIX.1-2008 C99 (`-std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -pedantic -O2`):
    /// `clock_gettime(CLOCK_MONOTONIC, ...)` and non-blocking `AF_INET` `SOCK_DGRAM`
    /// sockets bound strictly to `INADDR_LOOPBACK` (`127.0.0.1`).
    PosixOs,
}

/// Emits ISO C99 `lam_ext_host_*` function definitions strictly for the subset of
/// canonical OS driver externs present in `externs` (zero duplicate `typedef`s,
/// zero `-Wunused-function` warnings in single-TU compilation).
pub fn emit_c99_driver_impl(externs: &[CodegenExtern], mode: C99DriverMode) -> String;

/// Emits a reusable standalone C99 header template guarded by `#ifndef LAMINAR_OS_DRIVERS_H`
/// and per-function `#ifdef LAMINAR_EXT_<NAME>` macros for multi-TU C host builds.
pub fn emit_c99_driver_header(mode: C99DriverMode) -> String;
```

- **ISO C99 Duplicate-`typedef` Prevention (§6.7)**: Because ISO C99 forbids redeclaring identical `typedef` names in the same scope, `emit_c99_driver_impl` reuses the exact `lam_ret_ext_host_*_t` return structs emitted by `emit_extern_prototypes` (`crates/laminar-codegen/src/emit.rs`), and emits **only** the `lam_ext_host_*` functions declared in `externs` (eliminating `-Werror=unused-function` warnings).
- **`--monitored-ffi` & Tag-Epoch Compliance**: Both `MockDeterministic` and `PosixOs` driver implementations:
  - match Rust's exact post-increment virtual clock semantics in `MockDeterministic` (`lam_drv_mock_clock_init(start_ns, step_ns)` initializes the counter; each `lam_ext_host_clock_now_ns()` or timer read returns the current counter and post-increments by `step_ns`, saturating at `INT64_MAX`, so `POS-03` traces match Rust byte-for-byte);
  - mint handles via `lam_alloc_handle(...)` and release them via `lam_close_handle_void(...)`;
  - construct received `!Bytes` payloads via `lam_alloc_buf_from_words` + `lam_freeze_buf` (or `lam_bytes_empty()` when empty), linking slabs cleanly onto `lam_rt_frozen_head` so `lam_rt_epoch_reclaim()` reclaims ephemeral received packets at tag boundaries with `0` leaks;
  - uphold every `ensures` contract (`0 <= clock_now_ns`, `0 <= port <= 65535`, `0 <= sent <= payload.len`, `0 <= rx.len <= max_len`), passing `--monitored-ffi` Layer-2 and Layer-3 audits cleanly.

---

### 4. Collision-Free Diagnostic Matrix & Cross-Crate Ownership (`DEC-007`)

Specification 018 introduces **zero new diagnostic codes** (verified collision-free against all existing constants in `crates/` and `specs/`), reusing Laminar's canonical structured diagnostics uniformly across Rust and C99:

| Code | Layer / Crate | Trigger in Spec 018 | Primary Repair Action |
| :--- | :--- | :--- | :--- |
| **`E-FFI-BUILTIN-SHADOW`** | `crates/laminar-lpvm/src/host.rs` | `HostRegistry` attempts to register any of `bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, or `rotr_i64` | Remove the built-in name from `HostRegistry` or rename the custom host callback (`host_*`) |
| **`E-FLOW-TYPE-MISMATCH`** | `crates/laminar-flow/src/check.rs` | Non-`Int` operand passed to bitwise/shift/rotate builtins, or wrong handle/scalar type passed to `host_*` drivers | Pass `Int` operands to `*_i64` builtins; match declared `host_*` parameter types |
| **`E-FLOW-UNCONSUMED-LINEAR`** | `crates/laminar-flow/src/check.rs` | Opened `host_timer_arm` or `host_sock_bind_loopback` `Handle` exits lexical scope without `host_timer_cancel` / `host_sock_close` | Consume every linear `Handle` via `host_timer_cancel(t)` / `host_sock_close(s)` or return it |
| **`E-VERIFY-UNPROVEN-ASSERT`** | `crates/laminar-verify/src/verifier.rs` | Static `assert` assumes unsound linear monotonicity on symbolic bitwise/shift outputs (`bitxor_i64(x, 1) > x`) | Use checked `+`/`-`/`*` for monotone arithmetic or guard with runtime `switch_cmp` |
| **`E-VERIFY-NONTERMINATING-RECURSION`** | `crates/laminar-verify/src/verifier.rs` | Recursive `decreases` variant updated via symbolic bitwise/shift/rotate ops (`shl_i64`, `rotr_i64`, `lshr_i64`) | Update terminating loop counters with checked non-wrapping `n - 1` |
| **`E-FFI-LINEAR-VIOLATION`** | `crates/laminar-lpvm/src/host.rs` & C99 `lam_monitored_ext_*` | Foreign callback/C function returns `NULL`/corrupted/aliased `lam_buf_t`, forged ID, leaked input, or resurrected freed capability (fires strictly before Layer 3) | Construct/finalize linear capabilities exclusively via `HostCallCtx` (Rust) or `lam_alloc_buf_*`/`lam_free_buf`/`lam_freeze_buf`/`lam_alloc_handle`/`lam_close_handle_*` (C99) |
| **`E-FFI-TYPE-MISMATCH`** | `crates/laminar-lpvm/src/host.rs` & C99 `lam_monitored_ext_*` | Foreign C function returns invalid `Sum` tag (`∉ {0, 1}`), corrupted `!Bytes` (`len < 0`, `offset < 0`, or `len > 0 && data == NULL`), or `NULL` `Zip` | Populate valid `lam_bytes_t` / tagged sum / zipper fields in `lam_ext_*` |
| **`E-FFI-CONTRACT-VIOLATION`** | `crates/laminar-lpvm/src/host.rs` & C99 `lam_monitored_ext_*` | Foreign C function falsifies `ensures` (`ContractBlame::Host`) or unverified caller falsifies `requires` under `RequiresAndEnsures` (`ContractBlame::Caller`) | Fix `lam_ext_*` implementation to satisfy `ensures`, or weaken `ensures` and re-run `laminar verify` |
| **`E-FFI-PARALLEL-EFFECT-RACE`** | `crates/laminar-pipeline/src/pipeline.rs` | Two causally incomparable regular reactions call `EffectRoot` OS drivers (`host_clock_*`, `host_timer_*`, `host_sock_*`) under `--threads >= 2` | Order the reactions causally via port/priority edge in `γ_N`, or execute with `--threads 1` |

**Cross-Crate Ownership Matrix (Horizon 7 Waves 22–24)**:

| Implementation Card | Disjoint `owns` Footprint | Exact Deliverables from Spec 018 |
| :--- | :--- | :--- |
| **`C-052`** (`standard`) | `BUGS.md`, `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/` | Add `bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, `rotr_i64` across `prim.rs`, `verify.rs`, `eval.rs`, `verifier.rs` (`PrimSpec`, `Oct_≠` singleton + mask/shift transfer, `collect_body_measure_uses`); implement `#![forbid(unsafe_code)]` pure-`std` `ClockDriver`, `TimerDriver`, and `LoopbackSocketDriver` (`virtual` + OS modes) in `crates/laminar-lpvm/` and re-export in `crates/laminar-pipeline/`; unit + pipeline tests covering `POS-01`, `POS-03`, `POS-04`, `NEG-01`, `NEG-04` (alongside `C-050`'s `BUG-012` fix). |
| **`C-054`** (`standard`, after `C-053`) | `crates/laminar-codegen/` | Add `lam_rotr_i64` & `lam_alloc_handle` to `prelude.rs`; add branch-free `uint64_t` lowering for the 6 bitwise/shift/rotate builtins in `emit.rs`; add `C99FfiMonitorMode` + `extern_contracts` to `CodegenOptions` and emit `lam_i65_t` + `lam_monitored_ext_*` Layer-2/Layer-3 wrappers (zero `__int128`, zero overhead when `Disabled`); implement `C99DriverMode`, `emit_c99_driver_impl`, and `emit_c99_driver_header`; add `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential & negative trap oracle tests covering `POS-01`..`POS-04` and `NEG-02`..`NEG-03`. |
| **`C-055`** (`light`, after `C-051`, `C-052`, `C-054`) | `examples/`, `benchmarks/`, `crates/laminar-cli/src/`, `crates/laminar-cli/tests/` | Wire `laminar emit-c --monitored-ffi` (exit code `2` on non-`emit-c` subcommands); add Horizon-7 bitwise-crypto and monitored-FFI showcase examples and repair benchmarks; run full CLI/C99 differential e2e suite. |

*(Coordination note with `C-053` / Specification 017 (`C-048`): `C-054` runs strictly after `C-053` on `crates/laminar-codegen/`. If `C-053` makes `lam_rt_next_id` / `lam_rt_live_bufs` thread-local or synchronized under `emit-c --threads >= 2`, `C-054`'s Layer-2 checks read those exact `C-053` counters.)*

---

## Positive Examples

### POS-01: Pure Bitwise, Shift & Rotate Cryptographic Mixer (`sip_round_kernel.lam`) Under `--strict-i64`
- **File (`sip_round_kernel.lam`)**:
  ```lam
  extern proc bitand_i64(a: Int, b: Int) -> Int;
  extern proc bitor_i64(a: Int, b: Int) -> Int;
  extern proc bitxor_i64(a: Int, b: Int) -> Int;
  extern proc shl_i64(a: Int, shift: Int) -> Int;
  extern proc lshr_i64(a: Int, shift: Int) -> Int;
  extern proc rotr_i64(a: Int, shift: Int) -> Int;
  extern proc wrapping_add_i64(a: Int, b: Int) -> Int;

  ensures -9223372036854775808 <= result && result <= 9223372036854775807
  proc arx_round(v0: Int, v1: Int, key: Int) -> Int {
    let s0 = wrapping_add_i64(v0, v1);
    let r1 = rotr_i64(v1, 51);
    let x1 = bitxor_i64(r1, s0);
    let hi = shl_i64(x1, 3);
    let lo = lshr_i64(key, 5);
    bitor_i64(bitxor_i64(s0, hi), lo)
  }

  ensures 0 <= result && result <= 255
  proc low_octet(word: Int) -> Int {
    let b = bitand_i64(word, 255);
    assert 0 <= b;
    assert b <= 255;
    b
  }

  ensures 0 <= result && result <= 255
  proc high_octet(word: Int) -> Int {
    let b = lshr_i64(word, 56);
    assert 0 <= b;
    assert b <= 255;
    b
  }

  ensures result == -9223372036854775808
  proc bitwise_edge_identities() -> Int {
    let r0 = rotr_i64(1, 0);
    let r64 = rotr_i64(1, 64);
    let r1 = rotr_i64(1, 1);
    let sr = lshr_i64(-1, 1);
    let sl = shl_i64(1, 63);
    assert r0 == 1;
    assert r64 == 1;
    assert r1 == -9223372036854775808;
    assert sr == 9223372036854775807;
    assert sl == -9223372036854775808;
    r1
  }
  ```
- **Stage-4 `--strict-i64` & Stage-6B C99 Trace**:
  1. `laminar verify --strict-i64 sip_round_kernel.lam` succeeds with `OK: verified sip_round_kernel.lam (4 proc(s), 0 reactor(s))` (exit code `0`):
     - None of the six bitwise/shift/rotate builtins enters `ArithOp`, so zero `E-VERIFY-INT-OVERFLOW` errors fire.
     - In `low_octet`, `bitand_i64(word, 255)` seeds `0 <= b <= 255` via the non-negative mask bound, discharging and erasing both `assert`s.
     - In `high_octet`, `lshr_i64(word, 56)` seeds `0 <= b <= (u64::MAX >> 56) = 255`, discharging and erasing both `assert`s.
     - In `bitwise_edge_identities`, singleton folding proves `rotr_i64(1, 0) == 1`, `rotr_i64(1, 64) == 1`, `rotr_i64(1, 1) == -9223372036854775808`, `lshr_i64(-1, 1) == 9223372036854775807`, and `shl_i64(1, 63) == -9223372036854775808`, erasing all five `assert`s.
  2. `laminar emit-c sip_round_kernel.lam --strict-i64` emits **zero** `lam_ext_*` prototypes and **zero** `lam_*_i64_checked` calls, lowering `arx_round` directly to branch-free `uint64_t` expressions:
     ```c
     int64_t lam_p_arx_round(int64_t r_v0_0, int64_t r_v1_0, int64_t r_key_0) {
         int64_t r_s0_0 = (int64_t)((uint64_t)(r_v0_0) + (uint64_t)(r_v1_0));
         int64_t r_r1_0 = lam_rotr_i64(r_v1_0, INT64_C(51));
         int64_t r_x1_0 = (int64_t)((uint64_t)(r_r1_0) ^ (uint64_t)(r_s0_0));
         int64_t r_hi_0 = (int64_t)((uint64_t)(r_x1_0) << (unsigned int)((uint64_t)(INT64_C(3)) & UINT64_C(63)));
         int64_t r_lo_0 = (int64_t)((uint64_t)(r_key_0) >> (unsigned int)((uint64_t)(INT64_C(5)) & UINT64_C(63)));
         int64_t r_t0_0 = (int64_t)((uint64_t)(r_s0_0) ^ (uint64_t)(r_hi_0));
         int64_t r_out_0 = (int64_t)((uint64_t)(r_t0_0) | (uint64_t)(r_lo_0));
         return r_out_0;
     }
     ```
  3. Compiles cleanly under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` and produces bit-identical results to `laminar run` across all boundary inputs (`0`, `-1`, `INT64_MIN`, `INT64_MAX`, shift counts `0`, `1`, `63`, `64`, `-1`).

### POS-02: Monitored C99 FFI (`--monitored-ffi`) Around Scalar & `Buf / Buf` Foreign Calls (`monitored_framer.lam`)
- **File (`monitored_framer.lam`)**:
  ```lam
  extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
    requires 0 <= off && off + 2 <= len(pkt)
    ensures  0 <= result && result <= 65535;

  extern proc append_u32_be(b: Buf / Buf, x: Int) -> Int
    requires 0 <= x
    ensures  result == 4 && len(post(b)) == len(b) + 4;

  extern proc freeze_buf(b: Buf) -> !Bytes;

  requires 0 <= off && off + 2 <= len(pkt)
  ensures  len(result) == len(b) + 4
  proc reframe_port(b: Buf, pkt: !Bytes, off: Int) -> !Bytes {
    let port = read_u16_be(pkt, off);
    let written = append_u32_be(~b, port);
    assert written == 4;
    freeze_buf(b)
  }
  ```
- **Verification & Lowering (`laminar emit-c monitored_framer.lam --strict-i64 --monitored-ffi`)**:
  1. Stage 4 proves `read_u16_be`'s `requires`, assumes `0 <= port <= 65535`, proves `append_u32_be`'s `requires` (`0 <= port`), assumes `written == 4 && len(b_1) == len(b_0) + 4`, erases `assert written == 4`, and proves `ensures len(result) == len(b) + 4`.
  2. External C ABI prototypes remain unchanged:
     ```c
     typedef struct {
         int64_t out_0;
         lam_buf_t out_1;
     } lam_ret_ext_append_u32_be_t;
     extern int64_t lam_ext_read_u16_be(lam_bytes_t r_in_0, int64_t r_in_1);
     extern lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t r_in_0, int64_t r_in_1);
     ```
  3. Because `--monitored-ffi` sets `C99FfiMonitorMode::EnsuresOnly`, `emit_c_module` generates `static lam_ret_ext_append_u32_be_t lam_monitored_ext_append_u32_be(lam_buf_t r_in_0, int64_t r_in_1, const char *lam_caller_proc)`:
     - Captures stack locals `_pre_len_in_0 = r_in_0.len`, `_pre_in_1 = r_in_1`, `_pre_next_id = lam_rt_next_id`, `_pre_live_bufs = lam_rt_live_bufs`, and `_in_caps = { (LAM_CAP_BUF, r_in_0.id, r_in_0.data) }`;
     - Invokes `lam_ret_ext_append_u32_be_t _ret = lam_ext_append_u32_be(r_in_0, r_in_1);`;
     - Runs Layer-2 checks on `_ret.out_1` (`data != NULL && len >= 0 && cap >= len && id != 0`, provenance, and `1 + lam_rt_live_bufs == 1 + _pre_live_bufs`);
     - Runs Layer-3 `lam_i65_add_i64` / `lam_i65_cmp` checks for `out_0 == 4` and `len(out_1) == len(in_0) + 4` (strictly ISO C99, zero `__int128`);
     - Returns `_ret` cleanly when the linked C implementation appends 4 words via `lam_append_int` and returns `4`.
  4. Omitting `--monitored-ffi` emits direct calls to `lam_ext_read_u16_be` and `lam_ext_append_u32_be` with zero wrapper overhead.

### POS-03: Deterministic Clock & Timer `HostRegistry` Drivers in a Linear-Handle Reactor (`deadline_watchdog.lam`)
- **File (`deadline_watchdog.lam`)**:
  ```lam
  extern proc host_clock_now_ns() -> Int
    ensures 0 <= result;
  extern proc host_timer_arm(delay_ns: Int) -> Handle
    requires 0 <= delay_ns;
  extern proc host_timer_is_ready(t: Handle / Handle) -> Bool;
  extern proc host_timer_cancel(t: Handle) -> 1;

  ensures 0 <= result
  proc sample_monotonic_ns() -> Int {
    let now = host_clock_now_ns();
    assert 0 <= now;
    now
  }

  reactor DeadlineWatchdog {
    state timer : Handle;
    output fired_at_ns : Int;
    logical action tick : 1 [min_delay: 1000, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    timer : 1 / Handle,
      triggers: (startup),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      ~timer := host_timer_arm(5000);
      schedule(~tick, 0, ());
    }

    reaction poll priority 2 (
      state:    timer : Handle / Handle,
      triggers: (tick),
      effects:  (fired_at_ns : OutShare(Int)),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      let ready = host_timer_is_ready(~timer);
      if ready {
        let now = sample_monotonic_ns();
        set(~fired_at_ns, now);
      } else {
        schedule(~tick, 0, ());
      }
    }

    reaction teardown priority 3 (
      state:    timer : Handle / 1,
      triggers: (shutdown)
    ) -> 1 {
      host_timer_cancel(timer);
    }
  }
  ```
- **Deterministic Execution Trace (Virtual Rust `HostRegistry` & `--monitored-ffi` C99 `MockDeterministic`)**:
  1. `laminar verify --strict-i64 deadline_watchdog.lam` passes (`OK: verified deadline_watchdog.lam (5 proc(s), 1 reactor(s))`).
  2. Host constructs `let clock = ClockDriver::virtual_at(1_000, 2_500);` and `let timer = TimerDriver::with_clock(clock.clone());`, registers both via `register(&mut host)?` (`Send + Sync`, `HostPurity::EffectRoot`).
  3. Because `boot`, `poll`, and `teardown` are causally ordered (single reactor priority chain) and `d_eff = min_delay + additional_delay = 1000 + 0 = 1000 > 0` (no zero-delay Zeno cycle), `DeadlineWatchdog` runs cleanly under both `--threads 1` and `--threads 2` with identical trace (post-increment virtual clock reads `1000 -> 3500 -> 6000 -> 8500`):
     - Tag `(0, 0)`: `boot` arms `Handle#1` at read `1000` with deadline `1000 + 5000 = 6000` (post-incrementing counter to `3500`) and schedules `tick` at `(1000, 0)`.
     - Tag `(1000, 0)`: `poll` checks `host_timer_is_ready(~timer)` at read `3500`: `3500 < 6000 => false` (post-incrementing counter to `6000`), reschedules `tick` at `(2000, 0)`.
     - Tag `(2000, 0)`: `poll` checks `host_timer_is_ready(~timer)` at read `6000`: `6000 >= 6000 => true` (post-incrementing counter to `8500`), calls `sample_monotonic_ns()` reading `8500` (post-incrementing counter to `11000`, `8500 >= 0`), emits `fired_at_ns = Present(8500)`.
     - `shutdown`: `teardown` calls `host_timer_cancel(timer)` closing `Handle#1`; `live_handles == []`, `closed_handles == [1]`.
  4. Emitting C99 with `--monitored-ffi` and linking `emit_c99_driver_impl(&externs, C99DriverMode::MockDeterministic)` produces identical outputs with zero Layer-2/Layer-3 traps and zero leaked handles.

### POS-04: Loopback Socket Ping-Pong Across Pure-`std` Rust and Monitored C99 Drivers (`loopback_echo.lam`)
- **File (`loopback_echo.lam`)**:
  ```lam
  extern proc host_sock_bind_loopback(port: Int) -> Handle
    requires 0 <= port && port <= 65535;
  extern proc host_sock_local_port(s: Handle / Handle) -> Int
    ensures 0 <= result && result <= 65535;
  extern proc host_sock_send_to(s: Handle / Handle, dst_port: Int, payload: !Bytes) -> Int
    requires 0 <= dst_port && dst_port <= 65535
    ensures  0 <= result && result <= len(payload);
  extern proc host_sock_recv(s: Handle / Handle, max_len: Int) -> !Bytes
    requires 0 <= max_len
    ensures  0 <= len(result) && len(result) <= max_len;
  extern proc host_sock_close(s: Handle) -> 1;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;

  ensures 0 <= result && result <= 4
  proc loopback_ping_pong() -> Int {
    let srv = host_sock_bind_loopback(0);
    let cli = host_sock_bind_loopback(0);
    let srv_port = host_sock_local_port(~srv);
    let sent = host_sock_send_to(~cli, srv_port, b"PING");
    assert 0 <= sent;
    assert sent <= 4;
    let rx = host_sock_recv(~srv, 64);
    let rx_len = len_bytes(rx);
    assert rx_len <= 64;
    let ok = eq_bytes(rx, b"PING");
    host_sock_close(cli);
    host_sock_close(srv);
    if ok { sent } else { 0 }
  }
  ```
- **Static Verification & Cross-Backend Differential Parity**:
  1. `laminar verify --strict-i64 loopback_echo.lam` passes (`OK: verified loopback_echo.lam (1 proc(s), 0 reactor(s))`), statically discharging `0 <= srv_port <= 65535`, `0 <= sent <= 4`, and `rx_len <= 64`, and erasing all three `assert`s.
  2. Under Rust `LoopbackSocketDriver::virtual_loopback()` (and `os_udp_loopback()` on hosts permitting loopback UDP), `loopback_ping_pong()` returns `[RtVal::Int(4)]` with `live_handles == []`, `closed_handles == [1, 2]`.
  3. Under `laminar emit-c loopback_echo.lam --entry loopback_ping_pong --strict-i64 --monitored-ffi` linked with `emit_c99_driver_impl(&externs, C99DriverMode::MockDeterministic)` (and `PosixOs`), `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` compiles cleanly, passes every Layer-2 handle-conservation and Layer-3 `ensures` check, prints `outputs = [4]`, and releases the received `!Bytes` slab via `lam_rt_release_frozen()` with `0` leaked bytes.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unsound Monotonicity (`E-VERIFY-UNPROVEN-ASSERT`), Bad Bitwise `decreases` (`E-VERIFY-NONTERMINATING-RECURSION`), & Built-in Shadowing (`E-FFI-BUILTIN-SHADOW`)
- **Invalid Input A (`bad_bitwise_order.lam`)**:
  ```lam
  extern proc bitxor_i64(a: Int, b: Int) -> Int;

  proc bad_xor_gt(x: Int) -> Int {
    let y = bitxor_i64(x, 1);
    assert y > x;
    y
  }
  ```
- **Expected CLI Output A (`laminar verify --strict-i64 bad_bitwise_order.lam`, exit code `1`)**:
  Because `Oct_≠` intentionally keeps symbolic `bitxor_i64(x, 1)` bounded only to `[MIN_I64, MAX_I64]` (never assuming `y > x`, since `bitxor_i64(1, 1) == 0 < 1`), Stage 4 rejects `assert y > x`:
  ```text
  FAIL [E-VERIFY-UNPROVEN-ASSERT] bad_bitwise_order.lam:3:1
    violation:  Compile-time assertion `assert_cmp >(y_0, x_0)` fails for entry witness `x_0 = 0` (`y_0 = 0`).
    repair:     (1) Strengthen `bad_xor_gt`'s `requires` contract so `y_0 > x_0` holds on entry; OR (2) replace static `assert_cmp >(y_0, x_0)` with runtime `switch_cmp >(y_0, x_0)` handling the failing boundary
    blind_spot: Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers.
  ```
- **Invalid Input B (`bad_shift_decreases.lam`)**:
  ```lam
  extern proc lshr_i64(a: Int, shift: Int) -> Int;

  requires  0 <= n
  decreases n
  proc bad_shift_loop(n: Int) -> Int {
    if n == 0 {
      0
    } else {
      let next = lshr_i64(n, 1);
      bad_shift_loop(next)
    }
  }
  ```
- **Expected CLI Output B (`laminar verify --strict-i64 bad_shift_decreases.lam`, exit code `1`)**:
  Although `lshr_i64(n, 1)` satisfies `0 <= next <= MAX_I64` (discharging callee precondition `0 <= next`), `Oct_≠` does not assert non-linear halving `next < n`, so `TermObl` (`next < n`) fails with **`E-VERIFY-NONTERMINATING-RECURSION`**:
  ```text
  FAIL [E-VERIFY-NONTERMINATING-RECURSION] bad_shift_decreases.lam:5:1
    violation:  Recursive call `bad_shift_loop(next_0 ; out_1 : Int)` fails `decreases n_0`: for entry witness `n_0 = 1`, recursive variant fails strict decrease (`variant_curr = 1, variant_next = 1`).
    repair:     (1) Update the recursive argument along the branch before calling `bad_shift_loop` so `n_0` strictly decreases; OR (2) declare a `decreases` expression over an argument or structural measure (`len(...)`) that strictly decreases on every recursive path
    blind_spot: Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).
  ```
  *(Repair: pass an explicit checked loop-bound parameter `bits_left: Int` with `decreases bits_left` decremented via `bits_left - 1`.)*
- **Invalid Input C (`HostRegistry` Built-in Shadowing)**:
  Calling `host.register_raw(ExternSig::new("rotr_i64", vec![PlainType::int(), PlainType::int()], vec![PlainType::int()]), HostPurity::Pure, ...)` fails immediately with **`E-FFI-BUILTIN-SHADOW`**:
  ```text
  FAIL [E-FFI-BUILTIN-SHADOW] host_registry:rotr_i64:1:1
    violation:  `HostRegistry` cannot register `rotr_i64`: `rotr_i64` is a built-in `LPVM_L` primitive or compiler intrinsic whose `Oct_≠` transfer axioms are hardcoded in `PrimRegistry`.
    repair:     Remove `rotr_i64` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_rotr_i64`).
  ```

### NEG-02: Monitored C99 FFI Layer-2 Linear Capability Trap (`E-FFI-LINEAR-VIOLATION`) Preceding Layer-3 Postconditions
- **Source (`bad_c_ffi_linear.lam`)**:
  ```lam
  extern proc c_corrupt_buf(b: Buf / Buf, x: Int) -> Int
    ensures result == 1 && len(post(b)) == len(b) + 1;

  proc run_corrupt(b: Buf, x: Int) -> Buf {
    let _ = c_corrupt_buf(~b, x);
    b
  }
  ```
- **Faulty Linked C Implementation**:
  ```c
  lam_ret_ext_c_corrupt_buf_t lam_ext_c_corrupt_buf(lam_buf_t b, int64_t x) {
      (void)b;
      (void)x;
      /* Bug: leaks `b`, returns NULL/zeroed `lam_buf_t`, AND violates `ensures result == 1` */
      lam_buf_t bad = { .data = NULL, .len = 0, .cap = 0, .id = 0 };
      return (lam_ret_ext_c_corrupt_buf_t){ .out_0 = INT64_C(-1), .out_1 = bad };
  }
  ```
- **Deterministic Runtime Precedence Outcome (`--monitored-ffi`, exit code `1`)**:
  Inside `lam_monitored_ext_c_corrupt_buf`, Step 6 (Layer-2 linear audit) executes strictly **before** Step 7 (Layer-3 `ensures`), detecting `bad.data == NULL || bad.id == 0` and trapping with **`E-FFI-LINEAR-VIOLATION`** (NOT `E-FFI-CONTRACT-VIOLATION`):
  ```text
  LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]: host `c_corrupt_buf` in `run_corrupt` returned corrupted or NULL linear `lam_buf_t` capability (data=NULL or id=0)
  ```
  *(Symmetrically, a buggy C host returning two `lam_buf_t` outputs sharing the same `.data` pointer—even with distinct `.id` fields—or failing to call `lam_free_buf` on an owned `Buf -> Int` parameter traps at Step 6 with `[E-FFI-LINEAR-VIOLATION]` before Step 7 executes, releasing `lam_rt_release_frozen()` and exiting with code `1`.)*

### NEG-03: Monitored C99 FFI Layer-3 `ContractBlame::Host` vs. `ContractBlame::Caller` Traps (Including `INT64_MAX + 1` `lam_i65_t` Boundary)
- **Case A — Buggy C Host Falsifying `ensures` (`bad_c_host_ensures.lam`, `ContractBlame::Host`)**:
  ```lam
  extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
    requires 0 <= off && off + 2 <= len(pkt)
    ensures  0 <= result && result <= 65535;

  requires 0 <= off && off + 2 <= len(pkt)
  proc decode_port(pkt: !Bytes, off: Int) -> Int {
    let port = read_u16_be(pkt, off);
    assert 0 <= port;
    port
  }
  ```
  When linked with a buggy C `lam_ext_read_u16_be` returning `INT64_C(-1)` on `(b"\x01\xbb", 0)`, `lam_monitored_ext_read_u16_be` traps deterministically at Step 7 (**exit code `1`**) before `port` reaches caller code:
  ```text
  LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (host): `read_u16_be` in `decode_port` violated postcondition `0 <= out_0` (`0 <= -1` is false; witness: `len(in_0) = 2, in_1 = 0, out_0 = -1`)
  ```
- **Case B — Unverified Caller Violating `INT64_MAX + 1` Boundary Under `C99FfiMonitorMode::RequiresAndEnsures` (`ContractBlame::Caller`)**:
  ```lam
  extern proc inc_bounded(x: Int) -> Int
    requires x + 1 <= 9223372036854775807
    ensures  result == x + 1;
  ```
  When compiled via `CodegenOptions::with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)` (e.g., direct `emit_c_module` without Stage-4 caller proofs) and invoked with `x = INT64_MAX` (`9223372036854775807`), `lam_i65_add_i64(INT64_MAX, 1)` evaluates exact mathematical `9223372036854775808` (zero `__int128`, zero C99 signed-overflow UB!) and traps at Step 3 **before** invoking `lam_ext_inc_bounded` (**exit code `1`**):
  ```text
  LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (caller): `inc_bounded` in `call_inc` violated precondition `in_0 + 1 <= 9223372036854775807` (`9223372036854775808 <= 9223372036854775807` is false; witness: `in_0 = 9223372036854775807`)
  ```

### NEG-04: Concurrent `EffectRoot` OS Driver Race (`E-FFI-PARALLEL-EFFECT-RACE`), Leaked Timer Handle (`E-FLOW-UNCONSUMED-LINEAR`), & Invalid CLI Flag Subcommand (Exit Code `2`)
- **Invalid Input A — Concurrent `EffectRoot` Clock Calls Under `--threads 2` (`parallel_clock_race.lam`)**:
  ```lam
  extern proc host_clock_now_ns() -> Int
    ensures 0 <= result;

  reactor ClockLeft {
    state ts : Int = 0;
    input go : 1;
    reaction r_left priority 1 (
      state:    ts : Int / Int,
      triggers: (go)
    ) -> 1 {
      ~ts := host_clock_now_ns();
    }
  }

  reactor ClockRight {
    state ts : Int = 0;
    input go : 1;
    reaction r_right priority 1 (
      state:    ts : Int / Int,
      triggers: (go)
    ) -> 1 {
      ~ts := host_clock_now_ns();
    }
  }

  reactor ClockRace {
    input go : 1;
    child left  = ClockLeft;
    child right = ClockRight;
    connect go -> left.go;
    connect go -> right.go;
  }
  ```
- **Expected Stage-5.5 Output A (`laminar run parallel_clock_race.lam --reactor ClockRace --threads 2`, exit code `1`)**:
  Even though `ClockDriver` registers a `Send + Sync` handler, its `HostPurity::EffectRoot` classification causes `validate_parallel_host_bindings` to reject concurrent execution of causally incomparable `left.r_left` and `right.r_right`:
  ```text
  FAIL [E-FFI-PARALLEL-EFFECT-RACE] parallel_clock_race.lam:1:1
    violation:  Causally incomparable regular reactions `left.r_left` (calling `EffectRoot` extern `host_clock_now_ns`) and `right.r_right` (calling `EffectRoot` extern `host_clock_now_ns`) can execute concurrently under multi-worker scheduling, risking nondeterministic host-effect ordering and `1`-vs-`N` trace divergence.
    repair:     (1) If `host_clock_now_ns` is deterministic and side-effect-free, register it explicitly with `HostPurity::Pure` or `HostPurity::PureObserver`; (2) introduce a causal port or intra-reactor priority dependency ordering `left.r_left` and `right.r_right` in `γ_N(ClockRace)`; OR (3) execute sequentially with `--threads 1` (`ReactorSim::with_threads(1)`)
    blind_spot: Prevents concurrent races among `HostPurity::EffectRoot` externs statically; relies on embedder honesty when opting a callback into `HostPurity::Pure` or `HostPurity::PureObserver`.
  ```
- **Invalid Input B — Unclosed Linear Timer Handle (`leaked_timer_handle.lam`)**:
  ```lam
  extern proc host_timer_arm(delay_ns: Int) -> Handle
    requires 0 <= delay_ns;
  extern proc host_timer_is_ready(t: Handle / Handle) -> Bool;
  extern proc host_timer_cancel(t: Handle) -> 1;

  proc leak_timer() -> Bool {
    let t = host_timer_arm(1000);
    host_timer_is_ready(~t)
  }
  ```
- **Expected CLI Output B (`laminar check leaked_timer_handle.lam`, exit code `1`)**:
  ```text
  FAIL [E-FLOW-UNCONSUMED-LINEAR] leaked_timer_handle.lam:7:3
    violation:  Linear variable `t` (`Handle`) exits its lexical scope without being consumed.
    repair:     (1) Pass `t` to a consuming procedure (e.g., `close(t)` or `freeze_buf(t)`) before scope exit; OR (2) return `t` as part of the block's result
    blind_spot: Enforces single-consumer linearity and disjoint borrows along terminating paths, not recursion termination.
  ```
- **Invalid Input C — `--monitored-ffi` on Non-`emit-c` Subcommand (`laminar verify --monitored-ffi monitored_framer.lam`, exit code `2`)**:
  ```text
  CLI ERROR: unknown option `--monitored-ffi` for `laminar verify`
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-018-1 (Additional Bit-Manipulation Builtins: `bitnot_i64`, `rotl_i64`, `ashr_i64`, `popcnt_i64`, `clz_i64`)**:
  The six binary builtins (`bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, `rotr_i64`) are functionally complete for SipHash, SHA-256, ChaCha20, and wire framing (`bitnot(x) = bitxor_i64(x, -1)`, `rotl(x, k) = rotr_i64(x, wrapping_sub_i64(0, k))`). Adding dedicated unary `bitnot_i64`, `popcnt_i64` (`ensures 0 <= out <= 64`), `clz_i64` (`ensures 0 <= out <= 64`), `rotl_i64`, and portable arithmetic right shift `ashr_i64` can follow the identical §1 `PrimSpec` + ISO C99 `uint64_t` pattern in a future horizon.
- **Open Question OQ-018-2 (Fine-Grained Per-Extern `--monitored-ffi` Filtering & `EntryMode::Library` Entry Monitors)**:
  §2 applies `lam_monitored_ext_*` uniformly to all non-builtin `CodegenExtern`s when `--monitored-ffi` is enabled, and checks `lam_ext_*` returns (`EnsuresOnly` via CLI; `RequiresAndEnsures` via `CodegenOptions`). Generating opt-in `lam_checked_p_<slug>` entry wrappers for untrusted external C callers invoking `EntryMode::Library` procedures directly (checking `lam_p_<slug>`'s `requires` before elided `--strict-i64` fast paths) is a clean future extension.
- **Open Question OQ-018-3 (Non-Blocking TCP / `poll` Physical-Action Reactor Ingress Adapters)**:
  §3 standardizes monotonic clock, deadline timer, and non-blocking UDP loopback-socket drivers (`127.0.0.1`). A future Horizon-8 networking bridge can layer a background `#![forbid(unsafe_code)]` ingress thread pumping incoming TCP/UDP datagrams directly into `ReactorSim::try_push_physical` (`PushOutcome::Full` backpressure, `specs/007-host-ffi.md` §4.1) and POSIX `poll()`-driven C99 physical-action loops.
- **Open Question OQ-018-4 (Interaction of `--monitored-ffi` Layer-2 Counters with Multi-Threaded `--threads >= 2` C99 Reactors)**:
  Under single-threaded C99 emission, `lam_rt_next_id`, `lam_rt_live_bufs`, and `lam_rt_live_handles` are static globals read directly by `lam_monitored_ext_*`. When combined with Specification 017 (`C-048` / `C-053` `emit-c --threads >= 2`), `C-054` must either read thread-local lane counters or serialize `EffectRoot` extern wrappers behind a runtime mutex so concurrent workers never race on Layer-2 counter snapshots.
- **Blind Spots**:
  1. **Raw C Memory Corruption Inside `lam_ext_*` Beyond Layer-2/Layer-3 Checks**: While `lam_monitored_ext_*` detects `NULL`/corrupted/aliased `lam_buf_t` returns, unminted IDs, counter-tracked leaks/resurrections, and `Oct_≠` `requires`/`ensures` violations, ISO C99 cannot intercept raw libc `free(b.data)` calls that bypass `lam_free_buf`, out-of-bounds pointer writes inside user C code, or heap use-after-free on unmonitored C pointers; full C host memory safety still requires AddressSanitizer / Valgrind or keeping host logic inside `#![forbid(unsafe_code)]` Rust.
  2. **ISO C99 Implementation-Defined `uint64_t -> int64_t` Cast (§6.3.1.3¶3)**: Identical to `specs/016-wrapping-compact-tco.md` Blind Spot 1, all bitwise/shift/rotate computations execute completely UB-free in `uint64_t`, while the final `(int64_t)` cast of values $\ge 2^{63}$ relies on exact-width two's-complement conversion (§7.18.1.1, universal across GCC, Clang, MSVC, and POSIX targets and standardized in C23).
  3. **No Bit-Vector Decision Procedure in `Oct_≠`**: Stage-4 `Oct_≠` proves `I64` totality, exact constant singletons, non-negative `bitand_i64` mask upper bounds, and positive-shift `lshr_i64` upper bounds, not general SMT bit-vector identities (such as `(x ^ y) ^ y == x` or parity congruences).
  4. **Real OS Wall-Clock & Loopback UDP Nondeterminism**: `ClockDriver::os_monotonic()` and `LoopbackSocketDriver::os_udp_loopback()` (and `C99DriverMode::PosixOs`) observe real OS time and kernel socket scheduling; deterministic replay and `1`-vs-`N` differential tests must use `ClockDriver::virtual_at` / `LoopbackSocketDriver::virtual_loopback` / `C99DriverMode::MockDeterministic`.
  5. **Monitored C99 Witness String Truncation**: Formatting boundary witnesses into a fixed stack buffer (`char _wit[512]`) via `snprintf` prevents buffer overflows and heap allocation during traps, but truncates extraordinarily wide signatures (> 25 parameters) gracefully at 511 bytes.
