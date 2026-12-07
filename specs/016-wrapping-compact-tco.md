# Specification 016: Explicit Wrapping `i64` Operations, First-Class `compact_bytes`, and Mutual-TCO C99 Trampolines

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`), `docs/roadmap.md` (Bridges 2 & 4), `specs/009-bytes-slicing.md` (`OQ-009-2`), `specs/011-fixed-width-overflow.md` (`OQ-011-1`), `specs/012-c99-codegen.md` (`OQ-012-1`), and `specs/014-c99-epoch-reclamation.md` (`OQ-014-1`) identify three remaining systems-programming gaps between Laminar's Horizon-5 compiler and dependable native systems workloads:

1. **Intentional Two's-Complement Modular Arithmetic (`OQ-011-1`)**: Under `specs/011-fixed-width-overflow.md`, all six standard `Int` arithmetic operations (`add_int`, `sub_int`, `mul_int`, `neg_int`, `div_int`, `mod_int`) denote exact mathematical integer operations bounded to signed 64-bit `I64 = [-2^63, 2^63 - 1]`—rejected statically with `E-VERIFY-INT-OVERFLOW` under `--strict-i64` (`OverflowPolicy::StrictI64`) and trapping deterministically via `lam_*_i64_checked` / `EvalError::ArithmeticOverflow` when unproven under default `OverflowPolicy::AllowMathematical`. Hashing kernels, PRNGs, rolling checksums, and modular sequence counters require opt-in wrapping two's-complement 64-bit arithmetic without weakening `--strict-i64` totality guarantees on standard `+`, `-`, and `*`.
2. **First-Class `!Bytes` Sub-Slice Compaction (`OQ-009-2` / `OQ-014-1`)**: `specs/009-bytes-slicing.md` provides `O(1)` zero-copy sub-slicing (`slice_bytes`) over shared `Arc<[i64]>` (`BytesView`) and `lam_bytes_t` slabs (`specs/014-c99-epoch-reclamation.md`), while `crates/laminar-codegen/src/prelude.rs` already implements `lam_bytes_compact`. However, `.lam` source programs currently have no built-in `compact_bytes` primitive and must hand-write a 3-line `alloc_buf` + `append_bytes` + `freeze_buf` helper (`detach_slice`), which always allocates at least `4` words (`32` bytes), mutates `frozen_bufs` counters, and cannot take `lam_bytes_compact`'s zero-copy fast path on static literals or already-exact-fit slabs.
3. **Mutually Tail-Recursive C99 Stack Depth (`OQ-012-1`)**: While `crates/laminar-lpvm/src/eval.rs` executes arbitrary cross-procedure tail calls in `O(1)` Rust stack depth (`'tco: loop`), `crates/laminar-codegen/src/emit.rs` currently lowers only **direct self-tail-recursion** (`|SCC| == 1`, `callee == proc_ir.name`) to `while (1)` (`specs/012-c99-codegen.md` §3.4). Mutually tail-recursive multi-procedure state machines (`even -> odd -> even`, multi-state protocol parsers, or linear-buffer ping-pong loops) still consume `O(depth)` C call-stack frames, risking stack overflow on stack-constrained native and embedded targets even when Stage-4 `decreases` proves finite termination.

This specification (card `C-042`, implemented across `C-045` for `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/` and `C-046` for `crates/laminar-codegen/`) discharges **`OQ-011-1`**, **`OQ-009-2` / `OQ-014-1`**, and **`OQ-012-1`** with **zero new required fields on `CodegenOptions`**, **zero new CLI flags**, and **zero changes to `crates/laminar-core/` or `crates/laminar-flow/`**:

1. **Pure Builtins `wrapping_add_i64`, `wrapping_sub_i64`, `wrapping_mul_i64`**: Exact two's-complement `i64` semantics, `PrimSpec` (`PrimEffectClass::Pure`, `ensures MIN_I64 <= z_0 <= MAX_I64`), sound `Oct_≠` transfer compatible with `--strict-i64` (never emitting `E-VERIFY-INT-OVERFLOW` or checked overflow traps), `E-FFI-BUILTIN-SHADOW` protection, and unconditional branch-free ISO C99 `uint64_t` lowering with zero C undefined behavior.
2. **Pure Builtin `compact_bytes(s: !Bytes) -> !Bytes`**: `PrimSpec` (`PrimEffectClass::Pure`, `ensures len(out_0) == len(s_0)`), `Oct_≠` length transfer & `LinDef` preservation, `BytesView::from_vec` backing-slab detachment (empty slice -> `BytesView::empty()`), `E-FFI-BUILTIN-SHADOW` protection, and direct C99 lowering to `lam_bytes_compact` (`specs/014-c99-epoch-reclamation.md`) preserving `lam_rt_epoch_reclaim` bounded-memory guarantees.
3. **Mutual-TCO SCC Detection & Tagged `switch` Trampoline Emission (`crates/laminar-codegen/`)**: Tail-call graph construction over lowered `LPVM_L`, Tarjan SCC detection for multi-procedure (`|SCC| >= 2`) mutually tail-recursive groups (coexisting cleanly with existing `|SCC| == 1` self-TCO `while (1)`), ISO C99 return-type and union parameter framing (zero empty structs/unions), `enum` tag + `while (1) { switch (_tag) { ... } }` emission guaranteeing `O(1)` C stack depth, preservation of linear capabilities / `OverflowSafeSet` / `lam_rt_epoch_reclaim` / deterministic traps, and exact fallback rules for mixed, non-tail, and mismatched-return SCCs.
4. **Worked `POS-01`..`POS-04` and `NEG-01`..`NEG-04` Repair Diagnostics** plus Open Questions (`OQ-016-*`) and declared blind spots (`DEC-004`, `G06`).

---

## Formalism & Design

### 1. Explicit Two's-Complement Wrapping `i64` Builtins (`OQ-011-1`)

#### 1.1 Surface Signatures, `λ_F⁰` Typing, and `LPVM_L` Representation
Surface `.lam` programs opt into modular two's-complement 64-bit arithmetic via standard `extern proc` declarations (requiring zero parser or `λ_F⁰` typing changes):

```lam
extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
extern proc wrapping_sub_i64(a: Int, b: Int) -> Int;
extern proc wrapping_mul_i64(a: Int, b: Int) -> Int;
```

- **Flow Typing (`λ_F⁰`, `crates/laminar-flow/src/check.rs`)**: All operands and results have unrestricted type `Int` (`Unrestricted(Int)`), so linear contexts thread unchanged with zero `T05` residual carrier outputs. Passing any non-`Int` operand (such as `Bool`, `!Bytes`, or linear `Buf`) fails Stage 2 with **`E-FLOW-TYPE-MISMATCH`**.
- **Erased `LPVM_L` Signatures**:
  ```text
  ExternSig::new("wrapping_add_i64", vec![PlainType::int(), PlainType::int()], vec![PlainType::int()])
  ExternSig::new("wrapping_sub_i64", vec![PlainType::int(), PlainType::int()], vec![PlainType::int()])
  ExternSig::new("wrapping_mul_i64", vec![PlainType::int(), PlainType::int()], vec![PlainType::int()])
  ```
- **Uniform `PrimOp` / `Call` Dispatch**: Every crate (`crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/`, `crates/laminar-codegen/`) recognizes `"wrapping_add_i64"`, `"wrapping_sub_i64"`, and `"wrapping_mul_i64"` uniformly across both `LpvmGoal::PrimOp { op, .. }` and `LpvmGoal::Call { callee, .. }` whenever `callee` is not shadowed by a user-defined `LpvmProc` in `module.procs` (matching `neg_int` and `mod_int` in `specs/011-fixed-width-overflow.md` §2.1).

#### 1.2 Exact Two's-Complement Mathematical & Operational Semantics
Let $\mathrm{MIN\_I64} = -2^{63} = -9223372036854775808$, $\mathrm{MAX\_I64} = 2^{63} - 1 = 9223372036854775807$, and $I_{64} = [\mathrm{MIN\_I64}, \mathrm{MAX\_I64}]$. Define the unique two's-complement wrap projection $\mathrm{wrap}_{64} : \mathbb{Z} \to I_{64}$ by:

```text
wrap_64(k) := ((k + 2^63) mod_euclid 2^64) - 2^63   ∈ [-2^63, 2^63 - 1]
```

where $x \bmod_{\mathrm{euclid}} 2^{64} \in \{0, 1, \dots, 2^{64} - 1\}$ is the unique non-negative residue modulo $2^{64}$. For all $a, b \in I_{64}$:

| Primitive | Mathematical Semantics | Rust `laminar-lpvm` Evaluation | Boundary Identities |
| :--- | :--- | :--- | :--- |
| `wrapping_add_i64(a, b ; z)` | `z = wrap_64(a + b)` | `lhs.wrapping_add(rhs)` | `wrapping_add_i64(MAX_I64, 1) == MIN_I64`; `wrapping_add_i64(MIN_I64, -1) == MAX_I64` |
| `wrapping_sub_i64(a, b ; z)` | `z = wrap_64(a - b)` | `lhs.wrapping_sub(rhs)` | `wrapping_sub_i64(MIN_I64, 1) == MAX_I64`; `wrapping_sub_i64(0, MIN_I64) == MIN_I64` |
| `wrapping_mul_i64(a, b ; z)` | `z = wrap_64(a * b)` | `lhs.wrapping_mul(rhs)` | `wrapping_mul_i64(MIN_I64, -1) == MIN_I64`; `wrapping_mul_i64(2^62, 2) == MIN_I64` |

**Totality Property**: All three operations are total on $I_{64} \times I_{64} \to I_{64}$. They **never** return `EvalError::ArithmeticOverflow` in `crates/laminar-lpvm/src/eval.rs` and **never** invoke `lam_trap_overflow` in `crates/laminar-codegen/`.

#### 1.3 Trusted `laminar-lpvm` Kernel, `E-FFI-BUILTIN-SHADOW`, and Pipeline Registration
1. **`crates/laminar-lpvm/src/prim.rs`**: Add `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"` to `is_builtin_prim(name)`.
   - Automatically includes all three names in `is_reserved_ffi_name(name)`, causing `HostRegistry::validate_registration` (`crates/laminar-lpvm/src/host.rs`) to reject any host registration attempt with **`E-FFI-BUILTIN-SHADOW`**.
   - Automatically excludes them from `validate_host_bindings`, `validate_parallel_host_bindings` (`E_reg` in `crates/laminar-pipeline/src/pipeline.rs`—making them pure, lock-free, and directly usable inside `--threads <N>` parallel reactors with zero `HostRegistry` entries), `resolve_and_validate_extern_contracts`, and `build_pipeline_prim_registry_with_purities`'s user-extern fallback (`crates/laminar-pipeline/src/bridge.rs`).
2. **`crates/laminar-lpvm/src/verify.rs`**: In `check_builtin_prim`, validate exact arity `(2 ; 1)` and exact ground types `(Int, Int ; Int)` alongside `"add_int" | "sub_int" | "mul_int" | "div_int"`.
3. **`crates/laminar-lpvm/src/eval.rs`**: In `exec_prim`, match `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"`, call `require_arity(2, 1)?`, evaluate `lhs = eval_int(frame, &inputs[0], op)?` and `rhs = eval_int(frame, &inputs[1], op)?`, compute `lhs.wrapping_add(rhs)` / `lhs.wrapping_sub(rhs)` / `lhs.wrapping_mul(rhs)`, and bind `RtVal::Int(res)` to `outputs[0]` with zero `ExecState` resource-ledger mutations.

#### 1.4 Stage-4 `PrimSpec`, `Oct_≠` Transfer, `--strict-i64` Compatibility, and DCE (`crates/laminar-verify/src/verifier.rs`)
1. **`PrimRegistry::register_builtins()`**: Register each `op ∈ {"wrapping_add_i64", "wrapping_sub_i64", "wrapping_mul_i64"}` with:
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
   - `effect_class: PrimEffectClass::Pure` enables Stage-4 2-phase neededness DCE (`Rule DCE-PureGoal` in `crates/laminar-verify/src/dce.rs`) to remove any unused wrapping computation whose output `z_0 ∉ N`.
   - `requires: vec![]` imposes zero preconditions.
   - `ensures` establishes `MIN_I64 <= z_0 <= MAX_I64` under **both** `OverflowPolicy::AllowMathematical` and `OverflowPolicy::StrictI64`.
2. **Strict Exclusion from `ArithOp` & `OverflowSafeSet`**:
   `ArithOp::from_name` (`crates/laminar-verify/src/verifier.rs`) MUST return `None` for `"wrapping_add_i64"`, `"wrapping_sub_i64"`, and `"wrapping_mul_i64"`. Consequently:
   - Under `OverflowPolicy::StrictI64` (`--strict-i64`), wrapping operations **never** emit **`E-VERIFY-INT-OVERFLOW`**, while standard `+`, `-`, `*`, `neg_int`, `/`, and `mod_int` in the same procedure continue to enforce full `specs/011-fixed-width-overflow.md` totality.
   - `OverflowSafeSet` (`project_overflow_safe_set`) tracks only the 6 checked `ArithOp`s; wrapping operations lower unconditionally without consulting `overflow_safe`.
3. **Sound `Oct_≠` Forward Transfer (`apply_prim_post`) & Non-Recording in `lin_defs`**:
   - For `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"` (`inputs.len() == 2 && outputs.len() == 1`, `z = &outputs[0].name`):
     1. Always conjoin `psi.add_var_ge(z, MIN_I64)` and `psi.add_var_le(z, MAX_I64)`.
     2. **Exact Singleton Constant Folding**: If `self.singleton_val(&inputs[0], psi) == Some(a)` and `self.singleton_val(&inputs[1], psi) == Some(b)` with `(MIN_I64..=MAX_I64).contains(&a)` and `(MIN_I64..=MAX_I64).contains(&b)`, compute `res = (a as i64).wrapping_{add,sub,mul}(b as i64)` and conjoin `psi.add_var_eq(z, i128::from(res))`.
     3. **Exact Zero/Self-Cancellation Identities**:
        - `wrapping_mul_i64` with `singleton_val == Some(0)` on either operand: `psi.add_var_eq(z, 0)`.
        - `wrapping_sub_i64(Reg(r1), Reg(r2))` with `r1 == r2`: `psi.add_var_eq(z, 0)`.
     4. **Unconstrained Modular Difference on Non-Constant Operands (Soundness Rule)**: For all other symbolic operand pairs, `apply_prim_post` MUST **NOT** assert `z == x + y`, `z - x == c`, `z == x - y`, or unbounded product bounds, and `record_goal_provenance` MUST **NOT** insert `LinDef::Add` or `LinDef::Sub` into `self.lin_defs` (preventing a wrapping sum from unsoundly discharging `slice_bytes` `Case 3a`/`3b`, `assert y > x`, or a recursive `decreases` variant).
   - Add `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"` to the scalar-only skip arm of `collect_body_measure_uses` (`crates/laminar-verify/src/verifier.rs`) so they never fabricate spurious `len`/`depth` measure variables for `Int` inputs.
   - In `apply_prim_backward_refinement`, wrapping operations perform no unsound linear inversion; `apply_goal_backward_rel` meets `err` with `rel` (which holds `z == res` on constant-folded singletons and `MIN_I64 <= z <= MAX_I64` on symbolic operands).

#### 1.5 Branch-Free ISO C99 `uint64_t` Lowering (`crates/laminar-codegen/src/emit.rs`)
1. Add `"wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64"` to `is_codegen_builtin` (suppressing foreign `extern` prototype emission and enabling inline lowering for both `PrimOp` and non-shadowed `Call`) and to `validate_builtin_arity` (`in_len == 2 && outputs.len() == 1`).
2. Do **NOT** add them to `is_arith_op` (`crates/laminar-codegen/src/emit.rs`), so they never emit `lam_*_i64_checked` calls regardless of `opts.overflow_safe`.
3. In `ProcEmitCtx::emit_builtin`, emit unconditional branch-free `uint64_t` arithmetic:
   ```c
   /* wrapping_add_i64(a, b ; z) */
   int64_t r_<z> = (int64_t)((uint64_t)(<a>) + (uint64_t)(<b>));

   /* wrapping_sub_i64(a, b ; z) */
   int64_t r_<z> = (int64_t)((uint64_t)(<a>) - (uint64_t)(<b>));

   /* wrapping_mul_i64(a, b ; z) */
   int64_t r_<z> = (int64_t)((uint64_t)(<a>) * (uint64_t)(<b>));
   ```
- **ISO C99 Conformance & Zero C UB**: Converting `int64_t` to `uint64_t` reduces strictly modulo $2^{64}$ (ISO/IEC 9899:1999 §6.3.1.3¶2); `uint64_t` `+`, `-`, `*` perform exact arithmetic modulo $2^{64}$ with zero overflow UB (§6.2.5¶9); exact-width `int64_t` is guaranteed two's-complement with no padding bits (§7.18.1.1), so casting back to `int64_t` performs exact two's-complement bit reinterpretation under GCC/Clang/MSVC (`-std=c99 -Wall -Wextra -Werror -pedantic -O2` and `-fsanitize=undefined`) with zero runtime branches and zero signed-overflow undefined behavior.

---

### 2. First-Class Pure Builtin `compact_bytes` (`OQ-009-2` / `OQ-014-1`)

#### 2.1 Surface Signature, `λ_F⁰` Typing, and `LPVM_L` Representation
Surface `.lam` programs declare `compact_bytes` as a built-in pure external procedure (zero parser or `λ_F⁰` typing changes):

```lam
extern proc compact_bytes(s: !Bytes) -> !Bytes;
```

- **Flow Typing (`λ_F⁰`)**: `!Bytes ⊸ !Bytes`. Both input and return satisfy `Unrestricted(!Bytes)`, so linear contexts thread unchanged with zero `T05` residual outputs, and `s` remains readable after compaction. Passing a mutable linear `Buf` (`compact_bytes(b)` or `compact_bytes(~b)`) fails Stage 2 with **`E-FLOW-TYPE-MISMATCH`**.
- **Erased `LPVM_L` Signature**:
  ```text
  ExternSig::new("compact_bytes", vec![frozen_bytes_type()], vec![frozen_bytes_type()])
  ```
- **Uniform `PrimOp` / `Call` Dispatch**: Recognized uniformly across both `LpvmGoal::PrimOp` and non-shadowed `LpvmGoal::Call` in all crates.

#### 2.2 Trusted `laminar-lpvm` Kernel & `BytesView` Backing-Slab Detachment
1. **`crates/laminar-lpvm/src/prim.rs`**: Add `"compact_bytes"` to `is_builtin_prim(name)`.
   - Automatically adds `"compact_bytes"` to `is_reserved_ffi_name(name)`, rejecting any `HostRegistry` registration with **`E-FFI-BUILTIN-SHADOW`**.
   - Automatically excludes `"compact_bytes"` from `validate_host_bindings` and `validate_parallel_host_bindings` (usable inside `--threads <N>` parallel reactors with zero host registration).
2. **`crates/laminar-lpvm/src/verify.rs`**: In `check_builtin_prim`, validate exact arity `(1 ; 1)` and exact ground types `(!Bytes ; !Bytes)`.
3. **`crates/laminar-lpvm/src/eval.rs`**:
   - Add convenience method `BytesView::compact(&self) -> Self` (and call it in `exec_prim("compact_bytes", ...)`):
     ```rust
     pub fn compact(&self) -> Self {
         if self.len == 0 {
             Self::empty()
         } else {
             Self::from_vec(self.as_slice().to_vec())
         }
     }
     ```
   - In `exec_prim("compact_bytes", inputs, outputs, frame, _state)`:
     ```rust
     "compact_bytes" => {
         require_arity(1, 1)?;
         let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
         frame.bind(&outputs[0], RtVal::shared_bytes_view(bytes.compact()))
     }
     ```
   - **Five Runtime Invariants**:
     1. **Empty Normalization**: If `bytes.is_empty()` (`len == 0`), returns canonical `BytesView::empty()` (`OnceLock` zero-length `Arc<[i64]>`, `offset == 0, len == 0`, `0` heap bytes retained).
     2. **Backing-Slab Detachment**: For any non-empty sub-slice `sub = slice_bytes(big, off, n)` (`n >= 1`), `BytesView::from_vec(sub.as_slice().to_vec())` allocates a fresh exact-fit `Arc<[i64]>` of length `n` with `offset == 0`, guaranteeing `!compacted.shares_storage(&big)` (`Arc::ptr_eq` is `false`) so `big`'s oversized `Arc<[i64]>` is released as soon as `big` and `sub` go out of scope.
     3. **Content & Length Identity**: `compacted == bytes`, `compacted.as_slice() == bytes.as_slice()`, and `compacted.len() == bytes.len()`.
     4. **Zero Resource-Ledger Distortion**: `compact_bytes` does **not** touch `ExecState::{live_bufs, frozen_bufs, freed_bufs}`, matching C99 `lam_bytes_compact` which leaves `lam_rt_frozen_bufs` untouched (preserving exact `ExecTrace` differential parity between `laminar run` and `laminar emit-c`).
     5. **Totality**: Never fails with `IndexOutOfBounds` or `InvalidResourceState` on any valid `!Bytes` value.

#### 2.3 Stage-4 `PrimSpec`, `Oct_≠` Length Transfer, `LinDef` Preservation, and DCE (`crates/laminar-verify/src/verifier.rs`)
1. **`PrimRegistry::register_builtins()`**:
   ```rust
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
   ```
   - **`PrimEffectClass::Pure`**: Under Stage-4 2-phase neededness DCE (`Rule DCE-PureGoal`), if `out_0 ∉ N`, dead `compact_bytes` goals are deleted cleanly (never emitting needless allocations in C99).
2. **`collect_body_measure_uses`**: Register `"compact_bytes"` alongside `"len_bytes" | "get_byte" | "freeze_buf" | "slice_bytes"` so an entry `!Bytes` parameter passed to `compact_bytes` seeds `len(s_0)` in `entry_targets` for witness extraction.
3. **Forward `Oct_≠` Transfer (`apply_prim_post`)**:
   Handle `"compact_bytes"` (`inputs.len() == 1 && outputs.len() == 1`) explicitly so both register operands and immediate `LpvmVal::Bytes(lit)` literals transfer exact lengths:
   - Let `len_out = format!("len({})", outputs[0].name)`.
   - `psi.forget_var(&len_out);`
   - `psi.add_var_ge(&len_out, 0);` and if `mw` (`machine_width`), `psi.add_var_le(&len_out, MAX_I64);`
   - If `inputs[0] = LpvmVal::Reg(s_reg)`:
     - Let `len_s = format!("len({})", s_reg)`.
     - `psi.add_var_ge(&len_s, 0);` and if `mw`, `psi.add_var_le(&len_s, MAX_I64);`
     - `psi.add_diff_eq(&len_out, &len_s, 0);` (`len(out_0) == len(s_0)`).
   - If `inputs[0] = LpvmVal::Bytes(lit)`:
     - `psi.add_var_eq(&len_out, i128::try_from(lit.len()).unwrap_or(MAX_I64));` (`len(out_0) == |lit|`).
4. **Preservation of `LinDef` & `EqBytesWitness` Provenance**:
   - Because `out_0` has type `!Bytes` (never overwriting any `Int` scalar register in `self.lin_defs`), every active scalar `LinDef::Add` / `LinDef::Sub` / `LinDef::Copy` provenance entry (`end_0 = off_0 + n_0`, `rem_0 = plen_0 - off_0`) survives across `compact_bytes(s_0 ; out_0)` untouched.
   - Combined with `len(out_0) == len(s_0)` in `psi`, Floyd–Warshall closure immediately propagates every 2-variable bound on `len(s_0)` onto `len(out_0)` (and vice versa):
     - A downstream `slice_bytes(out_0, off_0, n_0)` discharges `Case 1`, `Case 2`, `Case 3a` (`end_0 <= len(out_0)`), `Case 3b` (`m_val <= len(out_0)`), and `Case 4` identically to slicing `s_0` directly.
     - A downstream `if eq_bytes(out_0, b"LAM\x01")` fires `EqBytesWitness` (`len(out_0) == 4`), which closure transitively propagates back to `len(s_0) == 4`.
5. **Backward Witness Refinement (`apply_prim_backward_refinement`)**:
   When stepping backward across `compact_bytes(s_0 ; out_0)` with `inputs[0] = LpvmVal::Reg(s_reg)`:
   - Let `len_out = format!("len({})", outputs[0].name)` and `len_s = format!("len({})", s_reg)`.
   - Whenever `err.var_bounds(&len_out)` has a finite lower or upper bound (or `err.has_var(&len_out)`), conjoin `err.add_var_ge(&len_s, 0)` and `err.add_diff_eq(&len_out, &len_s, 0)` before meeting with `rel` and forgetting `len_out`. Any downstream out-of-bounds read `get_byte(compact_bytes(pkt), 4)` or violated `ensures len(result) >= 4` therefore extracts the exact entry witness `len(pkt_0) = 0`.

#### 2.4 Direct C99 Lowering to `lam_bytes_compact` & Tag-Epoch Reclamation Interaction (`crates/laminar-codegen/`)
1. **`crates/laminar-codegen/src/emit.rs`**:
   - Add `"compact_bytes"` to `is_codegen_builtin` and `validate_builtin_arity` (`in_len == 1 && outputs.len() == 1`).
   - In `ProcEmitCtx::emit_builtin`:
     ```rust
     "compact_bytes" => {
         let s = self.emit_val(&inputs[0]);
         let _ = writeln!(
             self.out,
             "{pad}lam_bytes_t {} = lam_bytes_compact({s});",
             reg_var_name(&outputs[0].name)
         );
     }
     ```
2. **Exact Interaction with `lam_bytes_compact` (`crates/laminar-codegen/src/prelude.rs`) and `lam_rt_epoch_reclaim` (`specs/014-c99-epoch-reclamation.md`)**:
   - **Empty (`s.len <= 0 || s.data == NULL`)**: Returns `lam_bytes_empty()` (`.slab = NULL`, `0` mallocs, `0` slabs).
   - **Static literal / host-borrowed slice (`s.slab == NULL`)**: Returns `s` in `O(1)` (`0` mallocs, `0` copies, `0` dynamic bytes pinned).
   - **Already exact-fit dynamic slab (`s.offset == 0 && (size_t)s.len == s.slab->cap_words`)**: Returns `s` in `O(1)` (`0` mallocs, `0` copies).
   - **Proper sub-slice or over-capacity dynamic slab (`s.offset > 0 || (size_t)s.len < s.slab->cap_words`)**: Allocates exact-fit `word_len = (size_t)s.len` words (`alloc_bytes = word_len * sizeof(int64_t)`—tighter than `detach_slice`'s `4`-word minimum and power-of-2 doubling), copies via `memcpy`, links a new `lam_frozen_node_t` (`word_len = cap_words = s.len, mark_epoch = 0`) onto `lam_rt_frozen_head`, updates `lam_rt_epoch_stats.{live_slabs, live_words, live_bytes, total_slabs_alloc}` and peaks, and leaves `lam_rt_frozen_bufs` unchanged.
   - **Tag-End Sweep**: When a reaction stores `compact_bytes(slice_bytes(big, 0, k))` in persistent reactor `state` (or enqueues it into `Q_E`), `lam_mark_<slug>` stamps only the newly detached `k`-word slab; the unreferenced oversized parent slab `big` receives no mark and is immediately freed by `lam_rt_epoch_reclaim()` at the end of the same superdense tag.

---

### 3. Mutual-TCO SCC Detection and Tagged `switch` Trampoline Emission (`OQ-012-1`)

#### 3.1 Tail-Call Predicate and Directed Tail-Call Graph $G_{\text{tail}}$
All mutual-TCO analysis and lowering lives strictly inside `crates/laminar-codegen/` (in `crates/laminar-codegen/src/emit.rs` and an optional internal helper module inside `crates/laminar-codegen/src/`), operating on the post-DCE, Stage-5-validated `LpvmModule` **after** `validate_module_and_externs` succeeds.

Let `module.procs` be indexed deterministically by `0..N` (`p_0, ..., p_{N-1}`). Given a procedure `p = &module.procs[i]` (`inputs = [x_0 : A_0, ..., x_{m-1} : A_{m-1}]`, `outputs = [y_0 : B_0, ..., y_{n-1} : B_{n-1}]`) and a leaf `LpvmBody` inside `p.body`, a goal is a **eligible tail call to defined procedure `q = &module.procs[j]`** iff all five conditions hold:

1. **`Done` Leaf**: `matches!(body.end, LpvmEnd::Done)`.
2. **Final `Call` to Defined Procedure**: `body.goals.last()` is `Some(LpvmGoal::Call { callee, inputs: args, outputs: call_outs })` where `callee == &q.name` (`q` is in `module.procs`, never a built-in primitive and never a foreign `extern`).
3. **Input Arity Match**: `args.len() == q.inputs.len()`.
4. **Output Arity Match**: `call_outs.len() == p.outputs.len() && q.outputs.len() == p.outputs.len()`.
5. **Direct Head-Output Binding & Exact Return-Type Equality**:
   ```text
   (∀r ∈ 0..n: call_outs[r].name == p.outputs[r].name)
   ∧ (∀r ∈ 0..n: q.outputs[r].ty == p.outputs[r].ty)
   ```
   *(Condition 5 guarantees that `q`'s outputs populate `p`'s head outputs directly in exact order with no post-call conversion, permutation, or move, and that `p` and `q` have identical erased return signatures.)*

Construct the **tail-call graph** $G_{\text{tail}} = (V, E_{\text{tail}})$:
- Vertices $V = \{0, \dots, N - 1\}$.
- Directed edge $(i, j) \in E_{\text{tail}}$ iff `module.procs[i].body` contains at least one leaf satisfying conditions (1)–(5) with target `j`. Adjacency lists `adj[i]` are stored in sorted ascending index order for deterministic Tarjan traversal.

#### 3.2 Tarjan SCC Detection and Coexistence with Direct Self-TCO (`|SCC| == 1`)
Run Tarjan's strongly connected components algorithm on $G_{\text{tail}}$ (mirroring `compute_call_sccs` in `crates/laminar-verify/src/verifier.rs`, using deterministic vertex iteration `0..N` and sorting each SCC's member indices ascending). Sort all multi-procedure SCCs deterministically by their minimum member index `members[0]`, assigning sequential trampoline IDs `scc_id = 0, 1, 2, ...`.

Every procedure `p` belongs to exactly one SCC `C` of $G_{\text{tail}}$, partitioning code emission cleanly into three disjoint modes:

| $G_{\text{tail}}$ SCC Class | Condition | Emitted C99 Form (`crates/laminar-codegen/src/emit.rs`) | C Call-Stack Depth |
| :--- | :--- | :--- | :--- |
| **Non-tail-recursive** | `\|C\| == 1` and `(i, i) ∉ E_tail` | Direct C99 function `lam_p_<slug>` (no loop) | `O(1)` per call |
| **Direct self-tail-recursive** | `\|C\| == 1` and `(i, i) ∈ E_tail` | Existing single-proc `while (1)` loop (`specs/012-c99-codegen.md` §3.4), **100% unchanged** | **`O(1)`** |
| **Mutual tail-recursive SCC** | `\|C\| >= 2` | Shared `static` tagged `switch` trampoline `lam_tco_run_<scc_id>` + thin ABI-preserving wrappers `lam_p_<member>` | **`O(1)` across all intra-SCC tail edges** |

**Lemma (Uniform SCC Return Signature)**: For every SCC `C` of $G_{\text{tail}}$ with `|C| >= 2` and every pair `p, q ∈ C`, strong connectivity in $G_{\text{tail}}$ provides a directed path `p = v_0 -> ... -> v_k = q` in $E_{\text{tail}}$. By condition (5) on every edge, `v_r.outputs.types() == v_{r+1}.outputs.types()`, so **all members of `C` share one identical erased output type vector `R_C = [B_0, ..., B_{n-1}]`**.

#### 3.3 Return-Type Framing, Zero-Empty-Union Parameter Framing, and Tagged `switch` Trampoline Emission
Let `C = [p_0, p_1, ..., p_{k-1}]` (`k >= 2`, sorted by `module.procs` index) be a mutual-TCO SCC with trampoline ID `scc_id` and shared output types `R_C = [B_0, ..., B_{n-1}]`. All generated trampoline symbols stay inside the reserved `lam_tco_*` / `LAM_TCO_*` namespace (zero ISO C99 §7.1.3 collisions):

1. **Dispatch Tag `enum`**:
   ```c
   typedef enum {
       LAM_TCO_<scc_id>_<mangle_slug(p_0.name)> = 0,
       LAM_TCO_<scc_id>_<mangle_slug(p_1.name)> = 1,
       ...
       LAM_TCO_<scc_id>_<mangle_slug(p_{k-1}.name)> = <k - 1>
   } lam_tco_tag_<scc_id>_t;
   ```
2. **Shared Trampoline Return Type `TRet`**:
   - **`n == 0`**: `TRet` is `void`.
   - **`n == 1`**: `TRet` is `⟦B_0⟧_C` (identical C99 type for all `p_i ∈ C`).
   - **`n >= 2`**: Emit one shared return struct (preventing ISO C99 §6.2.7 incompatible-struct-type errors between distinct `lam_ret_<p_i>_t` typedefs):
     ```c
     typedef struct {
         ⟦B_0⟧_C out_0;
         ...
         ⟦B_{n-1}⟧_C out_{n-1};
     } lam_tco_ret_<scc_id>_t;
     ```
     and set `TRet = lam_tco_ret_<scc_id>_t`.
3. **Parameter Union Frame `lam_tco_frame_<scc_id>_t` (ISO C99 §6.7.2.1¶7 Zero-Empty-Struct/Union Rule)**:
   - Let `has_any_inputs = C.iter().any(|p| !p.inputs.is_empty())`.
   - **If `has_any_inputs == false`** (every member in `C` takes `0` parameters): omit the frame `union` completely; `lam_tco_run_<scc_id>` takes only `(lam_tco_tag_<scc_id>_t _tag)`.
   - **If `has_any_inputs == true`**: emit one `typedef union` containing a named sub-struct **only** for members with `p_i.inputs.len() >= 1`:
     ```c
     typedef union {
         /* emitted for each p_i in C with p_i.inputs.len() >= 1: */
         struct {
             ⟦A_{i,0}⟧_C a_0;
             ...
             ⟦A_{i,m_i-1}⟧_C a_{m_i-1};
         } p_<mangle_slug(p_i.name)>;
     } lam_tco_frame_<scc_id>_t;
     ```
     Pass `lam_tco_frame_<scc_id>_t *_frame` **by pointer** to `static <TRet> lam_tco_run_<scc_id>(lam_tco_tag_<scc_id>_t _tag, lam_tco_frame_<scc_id>_t *_frame)`. Passing by pointer avoids copying indeterminate trailing union padding bytes and prevents `-Wmaybe-uninitialized` diagnostics when a member with smaller frame size populates only its own active union field.
4. **Trampoline Loop Body (`static <TRet> lam_tco_run_<scc_id>(...)`)**:
   Emitted **before** the definitions of members of `C` (after `emit_proc_decls`, so all `lam_p_*` forward prototypes are already visible for any non-tail calls inside `C`!):
   ```c
   static <TRet> lam_tco_run_<scc_id>(lam_tco_tag_<scc_id>_t _tag, lam_tco_frame_<scc_id>_t *_frame) {
       while (1) {
           switch (_tag) {
               case LAM_TCO_<scc_id>_<slug_i>: {
                   /* 1. Unpack member p_i's parameters into local C99 registers (if m_i >= 1) */
                   ⟦A_{i,0}⟧_C r_<x_0> = _frame->p_<slug_i>.a_0;
                   ...
                   /* 2. Suppress -Werror=unused-variable on parameters with 0 reads in p_i.body */
                   (void)r_<unused_param>;
                   /* 3. Emit p_i.body with `proc_ir = p_i`, `branch_path = []`, `goal_idx` intact: */
                   /*    - Intra-SCC tail-call leaf targeting q ∈ C (including self-tail q == p_i): */
                   /*      (a) emit body.goals[..len-1]                                            */
                   /*      (b) evaluate all m_q args into fresh locals `_next_0 .. _next_{m_q-1}`  */
                   /*      (c) write `_frame->p_<slug_q>.a_j = _next_j;` (for m_q >= 1)            */
                   /*      (d) `_tag = LAM_TCO_<scc_id>_<slug_q>;`                                 */
                   /*      (e) `continue;`                                                         */
                   /*    - Non-tail call (even to q ∈ C) or cross-SCC call to r ∉ C:               */
                   /*      standard C99 call `lam_p_<target>(...)`                                 */
                   /*    - Non-tail `Done` leaf:                                                   */
                   /*      `return;` (n==0) | `return r_<y_0>;` (n==1)                             */
                   /*      | `return (lam_tco_ret_<scc_id>_t){ .out_0 = r_<y_0>, ... };` (n>=2)    */
               }
               ...
               default:
                   lam_trap_variant("tco_dispatch", "<p_0.name>");
                   continue;
           }
       }
   }
   ```
   - **ISO C99 Warning-Free Proof (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`)**:
     - Each `case` is wrapped in a lexical `{ ... }` block so identically named local registers across members (`r_n_0`, `_next_0`) never collide or shadow.
     - `default: lam_trap_variant("tco_dispatch", "<p_0.name>"); continue;` handles impossible tag values inside `while (1)` without relying on C11 `_Noreturn`, guaranteeing zero `-Wswitch` and zero `-Wreturn-type` warnings.
     - Active-union-member soundness (ISO C99 §6.5.2.3): every `case LAM_TCO_<scc_id>_<slug_i>` reads exclusively `_frame->p_<slug_i>`, which was written immediately before setting `_tag = LAM_TCO_<scc_id>_<slug_i>` either in the thin wrapper or in the preceding tail jump.
     - Evaluating all `m_q` arguments into `_next_0 .. _next_{m_q-1}` before writing `_frame->p_<slug_q>` guarantees zero read-after-write clobbering even on self-tail permutations or overlapping local expressions.
5. **Thin ABI-Preserving Public Wrappers (`lam_p_<slug_i>`)**:
   Every member `p_i ∈ C` retains its **exact existing prototype** from `emit_proc_decls` (`specs/012-c99-codegen.md` §3.2):
   ```c
   /* Example: n == 1, m_i >= 1 */
   ⟦B_0⟧_C lam_p_<slug_i>(⟦A_{i,0}⟧_C r_<x_0>, ...) {
       lam_tco_frame_<scc_id>_t _frame;
       _frame.p_<slug_i>.a_0 = r_<x_0>;
       ...
       return lam_tco_run_<scc_id>(LAM_TCO_<scc_id>_<slug_i>, &_frame);
   }

   /* Example: n >= 2, m_i >= 1 (converts shared `lam_tco_ret_<scc_id>_t` to `lam_ret_<slug_i>_t`) */
   lam_ret_<slug_i>_t lam_p_<slug_i>(⟦A_{i,0}⟧_C r_<x_0>, ...) {
       lam_tco_frame_<scc_id>_t _frame;
       _frame.p_<slug_i>.a_0 = r_<x_0>;
       ...
       lam_tco_ret_<scc_id>_t _res = lam_tco_run_<scc_id>(LAM_TCO_<scc_id>_<slug_i>, &_frame);
       return (lam_ret_<slug_i>_t){ .out_0 = _res.out_0, ..., .out_{n-1} = _res.out_{n-1} };
   }
   ```
   *(When `has_any_inputs == true` and a specific member `p_j` has `m_j == 0`, `lam_p_<slug_j>(void)` declares `lam_tco_frame_<scc_id>_t _frame;` and passes `&_frame`, which `case LAM_TCO_<scc_id>_<slug_j>` never reads before writing a target frame; when `has_any_inputs == false`, `_frame` is omitted altogether.)*
   - External C99 callers (`EntryMode::Library`), `EntryMode::ProcEntry`, and `EntryMode::ReactorSteps` invoke `lam_p_<slug_i>` identically with zero ABI changes.

#### 3.4 Exact Fallback Rules for Mixed, Non-Tail, and Mismatched-Return SCCs
Mutual-TCO trampoline fusion is a **semantics-preserving backend optimization** that never introduces spurious codegen rejections on valid verified `LPVM_L` modules:

| Structural Scenario | Graph Membership in $G_{\text{tail}}$ | Exact Codegen Rule | Stack Depth & Diagnostics |
| :--- | :--- | :--- | :--- |
| **Pure mutual tail SCC** (`even <-> odd`, 3-state FSM, linear `Buf` ping-pong) | `\|C\| >= 2` in $G_{\text{tail}}$; all intra-SCC calls are tail calls | Fuse into `lam_tco_run_<scc_id>` + thin `lam_p_*` wrappers | Strictly **`O(1)`** C stack across all mutual hops; `0` diagnostics |
| **Mixed tail + non-tail mutual SCC** (mutual tail cycle `p ->_tail q ->_tail p` plus a non-tail branch `let x = q(...); x + 1` or self-tail edge `p ->_tail p`) | `\|C\| >= 2` in $G_{\text{tail}}$ | Fuse into `lam_tco_run_<scc_id>`: every intra-SCC **tail** call (including self-tail `p ->_tail p`) compiles to frame update + `_tag = ...; continue;`, while every intra-SCC **non-tail** call compiles to a regular C99 call `lam_p_<q>(...)` | **`O(1)`** along tail paths; exact call-stack semantics on non-tail branches; `0` diagnostics |
| **Purely non-tail mutual SCC** (`f(n) = 1 + g(n-1)`, `g(n) = 1 + f(n-1)`, or one-way tail edge without return tail edge) | No cycle in $G_{\text{tail}}$ (`\|C\| == 1` per proc) | **Fallback**: emit standard C99 functions (or `\|C\| == 1` self-TCO `while (1)` if a member has a direct self-tail-call) | `O(depth)` C stack (bounded by Stage-4 `decreases`); `0` diagnostics |
| **Mismatched-return mutual SCC** (`f(n) -> Int` calls `g(n-1) -> Bool` and maps result to `Int`) | Condition (5) excludes mismatched edges from $E_{\text{tail}}$ (`\|C\| == 1`) | **Fallback**: emit standard C99 functions (or `\|C\| == 1` self-TCO if individually self-tail-recursive) | `O(depth)` C stack; `0` diagnostics |
| **Missing `decreases` on mutual SCC** or **unsupported type (`0`, `!Buf`, unlowered `Fn`) inside SCC** | Rejected **before** trampoline lowering | Stage 4 emits **`E-VERIFY-NONTERMINATING-RECURSION`**; Stage 6B `validate_module_and_externs` emits **`E-CODEGEN-UNSUPPORTED`** | Compilation fails cleanly with structured repair block (`exit code 1`) |

#### 3.5 Preservation of Linear Resources, `OverflowSafeSet`, `lam_rt_epoch_reclaim`, and Deterministic Traps
1. **Zero-GC, Zero-Refcount Linear Capabilities (`T02`, `TV-4`)**: Because Stage 5 verified `uses(v, π) == 1` along every root-to-leaf path of each `p_i ∈ C`, every linear register (`Buf`, `List`, `Zip`, `Handle`, `ClosedReceipt`) live on a tail-call path is either consumed before the tail call or moved by value into `_next_k` -> `_frame->p_<slug_q>.a_k` with **zero** heap allocation, **zero** cloning, and **zero** reference counting. On `continue;`, `p_i`'s lexical `{ ... }` block exits with zero unconsumed linear handles.
2. **Exact `GoalCoord` & `OverflowSafeSet` Invariance**: Emitting `p_i.body` inside `case LAM_TCO_<scc_id>_<slug_i>` sets `self.proc_ir = p_i`, starts `branch_path = vec![]`, and iterates `0..regular_goal_count` on `p_i.body.goals`. Every checked `ArithOp` goal therefore queries its exact post-DCE coordinate `(p_i.name, branch_path, goal_idx)` in `opts.overflow_safe`, preserving 100% of `--strict-i64` fast-path elisions and `AllowMathematical` checked fallbacks.
3. **Deterministic Trap Provenance**: Inside `case LAM_TCO_<scc_id>_<slug_i>`, `proc_str = format_c_str(&p_i.name)` tags every runtime trap (`lam_trap_overflow`, `lam_trap_div_zero`, `lam_trap_bounds`, `lam_trap_variant`, `lam_trap_empty_list`, `lam_trap_assert`) with the exact originating Laminar procedure name `p_i.name`—never the synthetic `lam_tco_run_<scc_id>` identifier—preserving byte-for-byte `stderr` equivalence with non-trampolined execution.
4. **Tag-Epoch `!Bytes` Reclamation Compatibility (`specs/014-c99-epoch-reclamation.md`)**: Mutual-TCO trampolines run synchronously within a procedure call (or inside `step_tag_<root>` while `lam_rt_step_depth > 0`) and never invoke `lam_rt_epoch_reclaim()` mid-loop. All `!Bytes` views held in `_frame->p_<slug_i>` or local registers remain valid throughout the loop; any ephemeral frozen slabs created inside the loop are collected deterministically at the enclosing quiescent tag barrier (`lam_rt_step_depth == 0`) or process teardown (`lam_rt_release_frozen()`).

---

### 4. Summary of Diagnostics & Cross-Crate Ownership Matrix (`DEC-007`)

Specification 016 introduces **zero new diagnostic codes** and **zero new CLI flags**, reusing Laminar's existing canonical diagnostic codes cleanly across all crates:

| Code | Layer | Trigger in Spec 016 | Primary Repair Action |
| :--- | :--- | :--- | :--- |
| **`E-FFI-BUILTIN-SHADOW`** | `crates/laminar-lpvm/src/host.rs` | `HostRegistry` attempts to register `"wrapping_add_i64"`, `"wrapping_sub_i64"`, `"wrapping_mul_i64"`, or `"compact_bytes"` | Remove the built-in name from `HostRegistry` or rename the custom host callback (`host_*`) |
| **`E-FLOW-TYPE-MISMATCH`** | `crates/laminar-flow/src/check.rs` | Non-`Int` operand passed to `wrapping_*_i64`, or linear `Buf` passed directly to `compact_bytes` | Pass `Int` scalars to `wrapping_*_i64`; freeze `Buf` via `freeze_buf(b)` before `compact_bytes` |
| **`E-VERIFY-UNPROVEN-ASSERT`** | `crates/laminar-verify/src/verifier.rs` | Static `assert` assumes mathematical non-wrapping ordering (`y > x` or `y == x + 1`) on symbolic `wrapping_*_i64` output | Use checked `+`/`-`/`*` with range guards for monotone arithmetic, or guard wraparound at runtime |
| **`E-VERIFY-PRECOND-UNMET`** | `crates/laminar-verify/src/verifier.rs` | Unproven bounds on `get_byte` / `slice_bytes` after `compact_bytes` (propagated backward across `len(out) == len(s)`) | Guard index/slice bounds with `if idx < len_bytes(s)` or strengthen `requires` |
| **`E-VERIFY-NONTERMINATING-RECURSION`** | `crates/laminar-verify/src/verifier.rs` | Mutually tail-recursive SCC omits `decreases`, or uses `wrapping_sub_i64` to decrement its `decreases` variant | Add valid `decreases` on every SCC member using checked non-wrapping countdown arithmetic |
| **`E-CODEGEN-UNSUPPORTED`** | `crates/laminar-codegen/src/emit.rs` | Unsupported type (`0`, `!Buf`, unlowered `Fn`) or bad built-in arity inside a mutual-TCO SCC | Replace unsupported boundary types before C99 code generation |

| Implementation Card | `owns` Footprint | Exact Scope |
| :--- | :--- | :--- |
| **`C-045`** | `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/` | Add `wrapping_{add,sub,mul}_i64` and `compact_bytes` to `is_builtin_prim`, `check_builtin_prim`, `exec_prim` (`BytesView::compact`), `PrimRegistry::register_builtins`, `apply_prim_post`, `apply_prim_backward_refinement`, `collect_body_measure_uses`, and pipeline integration tests. |
| **`C-046`** | `crates/laminar-codegen/` | Add `wrapping_{add,sub,mul}_i64` (branch-free `uint64_t`) and `compact_bytes` (`lam_bytes_compact`) to `emit.rs`; implement `G_tail` Tarjan SCC detection and tagged `switch` trampoline emission in `crates/laminar-codegen/`; add `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential oracle tests. |

---

## Positive Examples

### POS-01: `--strict-i64` Wrapping `i64` Hash Mixer & Boundary Folding (`wrapping_hash_kernel.lam`)
- **File (`wrapping_hash_kernel.lam`)**:
  ```lam
  extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
  extern proc wrapping_sub_i64(a: Int, b: Int) -> Int;
  extern proc wrapping_mul_i64(a: Int, b: Int) -> Int;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  requires  0 <= idx && idx <= len(pkt)
  decreases len(pkt) - idx
  ensures   -9223372036854775808 <= result && result <= 9223372036854775807
  proc mix_loop(pkt: !Bytes, idx: Int, acc: Int) -> Int {
    if idx >= len_bytes(pkt) {
      acc
    } else {
      let byte = get_byte(pkt, idx);
      let s1 = wrapping_add_i64(acc, byte);
      let s2 = wrapping_mul_i64(s1, 1099511628211);
      let s3 = wrapping_sub_i64(s2, 1);
      mix_loop(pkt, idx + 1, s3)
    }
  }

  proc hash_bytes(pkt: !Bytes) -> Int {
    mix_loop(pkt, 0, -3750763034362895579)
  }

  ensures result == -9223372036854775808
  proc wrap_max_plus_one() -> Int {
    let w = wrapping_add_i64(9223372036854775807, 1);
    assert w == -9223372036854775808;
    w
  }
  ```
- **Stage-4 `--strict-i64` & Stage-6B C99 Trace**:
  1. In `mix_loop`, `idx_0 < len(pkt_0) <= MAX_I64` proves `idx_0 + 1` overflow-free under `--strict-i64` (`("mix_loop", vec![false], 4) ∈ overflow_safe`) and strictly decreases `len(pkt_0) - idx_0`.
  2. `wrapping_add_i64`, `wrapping_mul_i64`, and `wrapping_sub_i64` are excluded from `ArithOp`, emit zero `E-VERIFY-INT-OVERFLOW` errors, and seed `MIN_I64 <= s3 <= MAX_I64`, discharging `ensures`.
  3. In `wrap_max_plus_one`, singleton constant folding computes `i64::MAX.wrapping_add(1) == i64::MIN`, discharging and erasing `assert w == -9223372036854775808`.
  4. `laminar emit-c wrapping_hash_kernel.lam --entry hash_bytes --arg 'b"LAM"' --strict-i64` lowers `mix_loop` to a single `while (1)` loop containing **zero** `lam_*_i64_checked` calls:
     ```c
     int64_t r_s1_0 = (int64_t)((uint64_t)(r_acc_0) + (uint64_t)(r_byte_0));
     int64_t r_s2_0 = (int64_t)((uint64_t)(r_s1_0) * (uint64_t)(INT64_C(1099511628211)));
     int64_t r_s3_0 = (int64_t)((uint64_t)(r_s2_0) - (uint64_t)(INT64_C(1)));
     ```
  5. Compiling with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` matches `laminar run` bit-for-bit on both `hash_bytes(b"LAM")` and `wrap_max_plus_one()` (`outputs = [-9223372036854775808]`).

### POS-02: First-Class `compact_bytes` with `LinDef` Preservation and Bounded-Heap C99 Epoch Reclamation (`compact_header_cache.lam`)
- **File (`compact_header_cache.lam`)**:
  ```lam
  extern proc alloc_buf() -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc compact_bytes(s: !Bytes) -> !Bytes;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  requires 0 <= off && off <= 4096 && 1 <= pay_len && pay_len <= 4096
  ensures  0 <= result && result <= 255
  proc compact_then_slice_first(frame: !Bytes, off: Int, pay_len: Int) -> Int {
    let end = off + pay_len;
    let detached = compact_bytes(frame);
    if end <= len_bytes(frame) {
      let body = slice_bytes(detached, off, pay_len);
      assert len_bytes(body) == pay_len;
      get_byte(body, 0)
    } else {
      0
    }
  }

  requires  0 <= rem && rem <= 1024
  decreases rem
  ensures   len(post(b)) >= len(b)
  proc fill_words(b: Buf / Buf, rem: Int) -> 1 {
    if rem == 0 {
      ()
    } else {
      append_int(~b, rem);
      fill_words(~b, rem - 1)
    }
  }

  reactor CompactHeaderCache {
    state cached : Int * !Bytes;
    logical action tick : 1 [min_delay: 1, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    cached : 1 / (Int * !Bytes),
      triggers: (startup),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      ~cached := (0, b"");
      schedule(~tick, 0);
    }

    reaction ingest priority 2 (
      state:    cached : (Int * !Bytes) / (Int * !Bytes),
      triggers: (tick),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      let (n, _prev) = cached;
      let b = alloc_buf();
      fill_words(~b, 1024);
      let big = freeze_buf(b);
      if len_bytes(big) >= 2 {
        let hdr = slice_bytes(big, 0, 2);
        let compact = compact_bytes(hdr);
        assert len_bytes(compact) == 2;
        if n < 998 {
          ~cached := (n + 1, compact);
          schedule(~tick, 0);
        } else {
          if n < 999 {
            ~cached := (n + 1, compact);
          } else {
            ~cached := (n, compact);
          }
        }
      } else {
        ~cached := (n, b"");
      }
    }
  }
  ```
- **Verification, `BytesView` Detachment, and C99 Epoch Reclamation Trace (`--steps 1000 --strict-i64`)**:
  1. In `compact_then_slice_first`: `add_int(off_0, pay_len_0 ; end_0)` records `lin_defs["end_0"] = LinDef::Add(Reg("off_0"), Reg("pay_len_0"))`; `compact_bytes(frame_0 ; detached_0)` preserves `lin_defs["end_0"]` and asserts `len(detached_0) == len(frame_0)`. Inside `if end <= len_bytes(frame)`, `Case 3a` reduces `off_0 + pay_len_0 <= len(detached_0)` to `end_0 <= len(detached_0)`, discharged immediately via `end_0 <= len(frame_0) == len(detached_0)`.
  2. In `CompactHeaderCache.ingest`: `compact_bytes(hdr_0 ; compact_0)` lowers directly to `lam_bytes_t r_compact_0 = lam_bytes_compact(r_hdr_0);` (allocating an exact-fit `2`-word = `16`-byte slab, half the `32`-byte minimum of Horizon-5's `detach_slice`, and **512×** smaller than the `8192`-byte `big` parent slab!).
  3. At tag end, `lam_rt_epoch_reclaim()` retains only the `16`-byte compacted slab and frees `big` immediately:
     ```text
     LAMINAR EPOCH STATS: sweeps=1000 live_slabs=1 peak_slabs=3 live_words=2 peak_words=1028 live_bytes=16 peak_bytes=8224 total_alloc=1998 total_freed=1997
     ```
  4. In `crates/laminar-lpvm/`, `compact_bytes(hdr)` produces a `BytesView` with `len == 2`, `offset == 0`, `!compact.shares_storage(&big)`, and identical `frozen_bufs` count to C99; `compact_bytes(b"")` returns `BytesView::empty()`.

### POS-03: Mutually Tail-Recursive 3-State FSM (`|SCC| = 3`) & Linear `Buf`-Threading Mutual-TCO Trampoline (`mutual_tco_fsm.lam`)
- **File (`mutual_tco_fsm.lam`)**:
  ```lam
  extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;

  requires  0 <= n && n <= 1000000
  decreases n
  proc state_a(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else {
      state_b(n - 1, wrapping_add_i64(acc, 3))
    }
  }

  requires  0 <= n && n <= 1000000
  decreases n
  proc state_b(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else {
      state_c(n - 1, wrapping_add_i64(acc, 5))
    }
  }

  requires  0 <= n && n <= 1000000
  decreases n
  proc state_c(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else {
      state_a(n - 1, wrapping_add_i64(acc, 7))
    }
  }

  requires  0 <= n && n <= 100000
  decreases n
  proc ping_buf(b: Buf / Buf, n: Int) -> Int {
    if n == 0 {
      0
    } else {
      append_int(~b, 1);
      pong_buf(~b, n - 1)
    }
  }

  requires  0 <= n && n <= 100000
  decreases n
  proc pong_buf(b: Buf / Buf, n: Int) -> Int {
    if n == 0 {
      1
    } else {
      append_int(~b, 2);
      ping_buf(~b, n - 1)
    }
  }
  ```
- **Tarjan $G_{\text{tail}}$ SCC Detection & Emitted ISO C99 (`laminar emit-c mutual_tco_fsm.lam --strict-i64`)**:
  1. Tarjan SCC detection over $G_{\text{tail}}$ identifies two multi-procedure mutual-TCO SCCs:
     - **SCC 0 (`|C| = 3`, `n_out = 1`)**: `[state_a, state_b, state_c]` sharing output type `[Int]`.
     - **SCC 1 (`|C| = 2`, `n_out = 2`)**: `[ping_buf, pong_buf]` sharing multi-output type `[Int, Buf]`.
  2. Emitted C99 for **SCC 0** (`state_a`/`state_b`/`state_c`):
     ```c
     typedef enum {
         LAM_TCO_0_state_a = 0,
         LAM_TCO_0_state_b = 1,
         LAM_TCO_0_state_c = 2
     } lam_tco_tag_0_t;

     typedef union {
         struct { int64_t a_0; int64_t a_1; } p_state_a;
         struct { int64_t a_0; int64_t a_1; } p_state_b;
         struct { int64_t a_0; int64_t a_1; } p_state_c;
     } lam_tco_frame_0_t;

     static int64_t lam_tco_run_0(lam_tco_tag_0_t _tag, lam_tco_frame_0_t *_frame) {
         while (1) {
             switch (_tag) {
                 case LAM_TCO_0_state_a: {
                     int64_t r_n_0 = _frame->p_state_a.a_0;
                     int64_t r_acc_0 = _frame->p_state_a.a_1;
                     if (r_n_0 == INT64_C(0)) {
                         return r_acc_0;
                     } else {
                         int64_t r_t_0 = (int64_t)((uint64_t)(r_n_0) - (uint64_t)(INT64_C(1)));
                         int64_t r_t_1 = (int64_t)((uint64_t)(r_acc_0) + (uint64_t)(INT64_C(3)));
                         int64_t _next_0 = r_t_0;
                         int64_t _next_1 = r_t_1;
                         _frame->p_state_b.a_0 = _next_0;
                         _frame->p_state_b.a_1 = _next_1;
                         _tag = LAM_TCO_0_state_b;
                         continue;
                     }
                 }
                 /* cases LAM_TCO_0_state_b, LAM_TCO_0_state_c symmetric */
                 default:
                     lam_trap_variant("tco_dispatch", "state_a");
                     continue;
             }
         }
     }

     int64_t lam_p_state_a(int64_t r_n_0, int64_t r_acc_0) {
         lam_tco_frame_0_t _frame;
         _frame.p_state_a.a_0 = r_n_0;
         _frame.p_state_a.a_1 = r_acc_0;
         return lam_tco_run_0(LAM_TCO_0_state_a, &_frame);
     }
     ```
  3. Emitted C99 for **SCC 1** (`ping_buf`/`pong_buf`) uses shared `typedef struct { int64_t out_0; lam_buf_t out_1; } lam_tco_ret_1_t;`, shallow-moving linear `lam_buf_t` across `ping_buf` and `pong_buf` in place with zero refcounting, and thin wrapper `lam_p_ping_buf` converts `lam_tco_ret_1_t` to `lam_ret_ping_buf_t`.
  4. Executing `state_a(300000, 0)` in the compiled C99 binary runs `300,000` mutual hops in **`O(1)` C stack depth** (`outputs = [1500000]`, matching `laminar run`).

### POS-04: Coexistence of Direct Self-TCO (`|SCC| == 1`), Mixed Tail + Non-Tail SCC, and Mismatched-Return Fallback (`mixed_tco_coexistence.lam`)
- **File (`mixed_tco_coexistence.lam`)**:
  ```lam
  requires  0 <= n && n <= 100000
  decreases n
  proc self_loop(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else {
      self_loop(n - 1, acc + 1)
    }
  }

  requires  0 <= n && n <= 1000
  decreases n
  proc mix_even(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else if n == 1 {
      let sub = mix_odd(0, acc);
      sub + 10
    } else {
      mix_odd(n - 1, acc + 1)
    }
  }

  requires  0 <= n && n <= 1000
  decreases n
  proc mix_odd(n: Int, acc: Int) -> Int {
    if n == 0 {
      acc
    } else {
      mix_even(n - 1, acc + 2)
    }
  }

  requires  0 <= n && n <= 1000
  decreases n
  proc parity_int(n: Int) -> Int {
    if n == 0 {
      1
    } else {
      if parity_bool(n - 1) { 1 } else { 0 }
    }
  }

  requires  0 <= n && n <= 1000
  decreases n
  proc parity_bool(n: Int) -> Bool {
    if n == 0 {
      false
    } else {
      parity_int(n - 1) == 1
    }
  }
  ```
- **Expected Lowering Across All Three SCC Modes**:
  1. `self_loop` (`|C| == 1`, self-edge in $G_{\text{tail}}$): lowers via existing single-proc `while (1)` (zero `lam_tco_*` types emitted for `self_loop`).
  2. `{mix_even, mix_odd}` (`|C| == 2` in $G_{\text{tail}}$): fused into `lam_tco_run_0`:
     - Tail branch `mix_even(n, acc) -> mix_odd(n - 1, acc + 1)` and `mix_odd(n, acc) -> mix_even(n - 1, acc + 2)` lower to frame update + `_tag = ...; continue;` (`O(1)` stack).
     - Non-tail branch `n == 1` in `mix_even` lowers to `int64_t r_sub_0 = lam_p_mix_odd(INT64_C(0), r_acc_0);` followed by `r_sub_0 + 10` and `return`, preserving exact evaluation semantics.
  3. `{parity_int, parity_bool}` (mismatched return types `[Int]` vs `[Bool]`): zero edges in $E_{\text{tail}}$, cleanly falling back to standard C99 calls `lam_p_parity_bool` / `lam_p_parity_int` with zero codegen errors and identical outputs against `laminar run` (`parity_int(10) == 1`, `parity_int(11) == 0`).

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unsound Monotonicity / Termination Assumed Over Wrapping `i64` Arithmetic (`E-VERIFY-UNPROVEN-ASSERT` & `E-VERIFY-NONTERMINATING-RECURSION`)
- **Invalid Input A (`bad_wrap_assert.lam`)**:
  ```lam
  extern proc wrapping_add_i64(a: Int, b: Int) -> Int;

  proc bad_wrap_monotone(x: Int) -> Int {
    let y = wrapping_add_i64(x, 1);
    assert y > x;
    y
  }
  ```
- **Backward Failure Trace A**:
  `wrapping_add_i64(x_0, 1 ; y_0)` seeds only `MIN_I64 <= y_0 <= MAX_I64` (never `y_0 == x_0 + 1`, because at `x_0 = 9223372036854775807`, `y_0 = -9223372036854775808 < x_0`). Negating `assert_cmp >(y_0, x_0)` conjoins `y_0 <= x_0`, which is satisfiable alongside `MIN_I64 <= x_0 <= MAX_I64` and `MIN_I64 <= y_0 <= MAX_I64`.
- **Expected CLI Output A (`laminar verify bad_wrap_assert.lam --strict-i64`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-UNPROVEN-ASSERT] bad_wrap_assert.lam:3:1
    violation:  Compile-time assertion `assert_cmp >(y_0, x_0)` fails for entry witness `x_0 = 0` (`y_0 = 0`).
    repair:     (1) Strengthen `bad_wrap_monotone`'s `requires` contract so `y_0 > x_0` holds on entry; OR (2) replace static `assert_cmp >(y_0, x_0)` with runtime `switch_cmp >(y_0, x_0)` handling the failing boundary
    blind_spot: Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers.
  ```
  *(To prove monotonicity statically, replace `wrapping_add_i64(x, 1)` with checked `x + 1` guarded by `requires x < 9223372036854775807`.)*
- **Invalid Input B (`bad_wrap_decreases.lam`)**:
  ```lam
  extern proc wrapping_sub_i64(a: Int, b: Int) -> Int;

  requires  0 <= n
  decreases n
  proc bad_wrap_countdown(n: Int) -> Int {
    if n == 0 {
      0
    } else {
      let next = wrapping_sub_i64(n, 1);
      bad_wrap_countdown(next)
    }
  }
  ```
- **Expected CLI Output B (`laminar verify bad_wrap_decreases.lam --strict-i64`, exit code `1`)**:
  Because `Oct_≠` intentionally keeps `next_0` unconstrained in `[MIN_I64, MAX_I64]` rather than asserting `next_0 == n_0 - 1`, `TermObl` (`next_0 < n_0`) fails with **`E-VERIFY-NONTERMINATING-RECURSION`**:
  ```text
  FAIL [E-VERIFY-NONTERMINATING-RECURSION] bad_wrap_decreases.lam:5:1
    violation:  Recursive call `bad_wrap_countdown(next_0 ; out_0 : Int)` fails `decreases n_0`: for entry witness `n_0 = 1`, recursive variant fails strict decrease (`variant_curr = 1, variant_next = 1`).
    repair:     (1) Update the recursive argument along the branch before calling `bad_wrap_countdown` so `n_0` strictly decreases; OR (2) declare a `decreases` expression over an argument or structural measure (`len(...)`) that strictly decreases on every recursive path
    blind_spot: Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).
  ```
  *(Repair: use checked `n - 1` for the terminating loop counter while using `wrapping_*_i64` only for modular accumulators.)*

### NEG-02: Shadowing `wrapping_{add,sub,mul}_i64` or `compact_bytes` in `HostRegistry` (`E-FFI-BUILTIN-SHADOW`)
- **Invalid Host Registration (`crates/laminar-lpvm/`)**:
  ```rust
  let mut host = HostRegistry::new();
  host.register_raw(
      ExternSig::new("wrapping_add_i64", vec![PlainType::int(), PlainType::int()], vec![PlainType::int()]),
      HostPurity::Pure,
      |_ctx, args| Ok(vec![args[0].clone()]),
  )?;
  // Symmetrically for `wrapping_sub_i64`, `wrapping_mul_i64`, and `compact_bytes`:
  host.register_raw(
      ExternSig::new("compact_bytes", vec![frozen_bytes_type()], vec![frozen_bytes_type()]),
      HostPurity::Pure,
      |_ctx, args| Ok(vec![args[0].clone()]),
  )?;
  ```
- **Expected Diagnostic Output (`E-FFI-BUILTIN-SHADOW`)**:
  ```text
  FAIL [E-FFI-BUILTIN-SHADOW] host_registry:wrapping_add_i64:1:1
    violation:  `HostRegistry` cannot register `wrapping_add_i64`: `wrapping_add_i64` is a built-in `LPVM_L` primitive or compiler intrinsic whose `Oct_≠` transfer axioms are hardcoded in `PrimRegistry`.
    repair:     Remove `wrapping_add_i64` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_wrapping_add_i64`).
  ```
  ```text
  FAIL [E-FFI-BUILTIN-SHADOW] host_registry:compact_bytes:1:1
    violation:  `HostRegistry` cannot register `compact_bytes`: `compact_bytes` is a built-in `LPVM_L` primitive or compiler intrinsic whose `Oct_≠` transfer axioms are hardcoded in `PrimRegistry`.
    repair:     Remove `compact_bytes` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_compact_bytes`).
  ```

### NEG-03: Linear `Buf` Passed to `compact_bytes` (`E-FLOW-TYPE-MISMATCH`) & Out-of-Bounds Read After `compact_bytes` (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input A (`compact_linear_buf.lam`)**:
  ```lam
  extern proc compact_bytes(s: !Bytes) -> !Bytes;

  proc bad_compact_buf(b: Buf) -> !Bytes {
    compact_bytes(b)
  }
  ```
- **Expected CLI Output A (`laminar check compact_linear_buf.lam`, exit code `1`)**:
  ```text
  FAIL [E-FLOW-TYPE-MISMATCH] compact_linear_buf.lam:4:17
    violation:  Expected expression of type `!Bytes`, but synthesized `Buf`.
    repair:     Change expression at `compact_linear_buf.lam:4:17` to produce `!Bytes` or update the enclosing type annotation to `Buf`
    blind_spot: Enforces single-consumer linearity and disjoint borrows along terminating paths, not recursion termination.
  ```
  *(To compact a slice derived from a mutable `Buf`, freeze it into `!Bytes` via `freeze_buf(b)` first.)*
- **Invalid Input B (`compact_oob_read.lam`)**:
  ```lam
  extern proc compact_bytes(s: !Bytes) -> !Bytes;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  proc bad_read_after_compact(pkt: !Bytes) -> Int {
    let c = compact_bytes(pkt);
    get_byte(c, 4)
  }
  ```
- **Backward Failure Trace B**:
  `compact_bytes(pkt_0 ; c_0)` asserts `len(c_0) == len(pkt_0)` and `0 <= len(pkt_0)`. At `get_byte(c_0, 4 ; out_0)`, precondition `4 < len(c_0)` negates to `len(c_0) <= 4`; `apply_prim_backward_refinement` propagates `len(c_0) == len(pkt_0)` backward to `0 <= len(pkt_0) <= 4`, extracting minimal entry witness **`len(pkt_0) = 0`**.
- **Expected CLI Output B (`laminar verify compact_oob_read.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] compact_oob_read.lam:4:1
    violation:  Primitive `get_byte(c_0, 4 ; out_0 : Int)` violates precondition `4 < len(c_0)` under entry witness `len(pkt_0) = 0`.
    repair:     (1) Strengthen `bad_read_after_compact`'s contract with `requires 4 < len(c_0)`; OR (2) guard `get_byte` behind a `switch_cmp` check establishing `4 < len(c_0)`
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```
  ```json
  {"code":"E-VERIFY-PRECOND-UNMET","location":{"file":"compact_oob_read.lam","start_line":4,"start_col":1,"end_line":7,"end_col":2},"violation":"Primitive `get_byte(c_0, 4 ; out_0 : Int)` violates precondition `4 < len(c_0)` under entry witness `len(pkt_0) = 0`.","repair":["Strengthen `bad_read_after_compact`'s contract with `requires 4 < len(c_0)`","guard `get_byte` behind a `switch_cmp` check establishing `4 < len(c_0)`"],"blind_spot":"Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`."}
  ```

### NEG-04: Mutually Tail-Recursive SCC Without `decreases` (`E-VERIFY-NONTERMINATING-RECURSION`) & Unsupported Type Inside Mutual-TCO SCC (`E-CODEGEN-UNSUPPORTED`)
- **Invalid Input A (`mutual_missing_decreases.lam`)**:
  ```lam
  proc bad_even(n: Int) -> Bool {
    if n == 0 {
      true
    } else {
      bad_odd(n - 1)
    }
  }

  proc bad_odd(n: Int) -> Bool {
    if n == 0 {
      false
    } else {
      bad_even(n - 1)
    }
  }
  ```
- **Expected CLI Output A (`laminar emit-c mutual_missing_decreases.lam`, exit code `1`)**:
  Although `bad_even` and `bad_odd` form a valid mutual tail-call SCC in $G_{\text{tail}}$, Stage-4 verification runs before Stage-6B codegen and rejects the unannotated recursive SCC statically (emitting zero C99 code):
  ```text
  FAIL [E-VERIFY-NONTERMINATING-RECURSION] mutual_missing_decreases.lam:1:1
    violation:  Procedure `bad_even` belongs to a recursive SCC without a `decreases` termination variant.
    repair:     (1) Add `decreases <expr>` (e.g., a countdown scalar or `len(...)` measure) to `bad_even`; OR (2) refactor the call graph to break the recursion cycle if recursion was unintended
    blind_spot: Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).

  FAIL [E-VERIFY-NONTERMINATING-RECURSION] mutual_missing_decreases.lam:9:1
    violation:  Procedure `bad_odd` belongs to a recursive SCC without a `decreases` termination variant.
    repair:     (1) Add `decreases <expr>` (e.g., a countdown scalar or `len(...)` measure) to `bad_odd`; OR (2) refactor the call graph to break the recursion cycle if recursion was unintended
    blind_spot: Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).
  ```
- **Invalid Input B (`mutual_empty_param.lam`, passing `laminar verify` but rejected by `laminar emit-c`)**:
  ```lam
  requires  0 <= n
  decreases n
  proc bad_tco_a(n: Int, z: 0) -> Int {
    if n == 0 { 0 } else { bad_tco_b(n - 1, z) }
  }

  requires  0 <= n
  decreases n
  proc bad_tco_b(n: Int, z: 0) -> Int {
    if n == 0 { 1 } else { bad_tco_a(n - 1, z) }
  }
  ```
- **Expected CLI Output B (`laminar emit-c mutual_empty_param.lam`, exit code `1`)**:
  `validate_module_and_externs` runs **before** mutual-TCO SCC fusion and rejects uninhabited `0`-typed parameters (or `!Buf` / unlowered `Fn` types), preventing invalid C99 union fields from ever being emitted:
  ```text
  FAIL [E-CODEGEN-UNSUPPORTED] mutual_empty_param.lam:3:1
    violation:  Procedure `bad_tco_a` parameter `z_0 : 0` uses uninhabited empty type `0`, which has no valid non-empty ISO C99 value representation.
    repair:     (1) Remove unreachable procedures or parameters typed at `0` before C99 code generation; OR (2) represent fallible states explicitly via `1 + A` (`Maybe(A)`) or `Bool`
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.

  FAIL [E-CODEGEN-UNSUPPORTED] mutual_empty_param.lam:9:1
    violation:  Procedure `bad_tco_b` parameter `z_0 : 0` uses uninhabited empty type `0`, which has no valid non-empty ISO C99 value representation.
    repair:     (1) Remove unreachable procedures or parameters typed at `0` before C99 code generation; OR (2) represent fallible states explicitly via `1 + A` (`Maybe(A)`) or `Bool`
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-016-1 (Pure Bitwise & Shift Primitives for Cryptographic Kernels)**:
  `wrapping_add_i64`, `wrapping_sub_i64`, and `wrapping_mul_i64` discharge `OQ-011-1` for FNV, SplitMix, and polynomial rolling hashes. Full cryptographic primitives (SHA-256, SipHash, ChaCha20) additionally need pure bitwise and rotation builtins (`bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, `rotr_i64` with masked shift counts `shift & 63` to prevent ISO C99 §6.5.7¶3 shift UB). These follow the exact same `PrimSpec` (`Pure`, `ensures MIN_I64 <= out <= MAX_I64`) and `uint64_t` C99 lowering pattern and can be added cleanly as a Horizon-7+ extension.
- **Open Question OQ-016-2 (Opt-In `@musttail` / Strict Tail-Call Rejection for Hard Real-Time State Machines)**:
  Under §3.4, mixed, non-tail, and mismatched-return mutual SCCs fall back silently to standard C99 calls rather than failing compilation. Hard real-time embedded authors who want a compile-time guarantee that an accidental non-tail edit inside a protocol FSM cannot silently re-introduce `O(depth)` stack usage may want an opt-in annotation or flag rejecting non-tail intra-SCC edges (`E-CODEGEN-NON-TAIL-SCC`).
- **Open Question OQ-016-3 (Cross-SCC Acyclic Tail Forwarding)**:
  Trampoline fusion in §3 targets multi-procedure SCCs (`|C| >= 2`) in $G_{\text{tail}}$, coexisting with `|C| == 1` direct self-TCO. Tail calls exiting an SCC `C` to an outside procedure `r ∉ C` invoke `return lam_p_<r>(...)` (`1` C stack frame per SCC boundary, bounded statically by the finite height of the DAG condensation of $G_{\text{tail}}$). Fusing acyclic cross-SCC tail chains into a whole-module mega-trampoline is intentionally deferred to preserve modular C99 linkage and compile-time locality.
- **Open Question OQ-016-4 (Non-Wrapping Sub-Range Transfer for `wrapping_*_i64` in `Oct_≠`)**:
  §1.4 deliberately restricts `wrapping_{add,sub,mul}_i64` forward transfer to `[MIN_I64, MAX_I64]` plus exact constant-singleton folding (and `0`/self-subtraction identities), leaving symbolic operands unconstrained modulo $2^{64}$. Recovering exact linear transfer whenever `Oct_≠` proves `x + y ∈ I64` is possible in principle, but blurs the sharp semantic contract that callers wanting relational `Oct_≠` bounds should use checked `+`/`-`/`*` (verified overflow-free under `--strict-i64`).
- **Blind Spots**:
  1. **ISO C99 Implementation-Defined `uint64_t -> int64_t` Cast (§6.3.1.3¶3)**: While converting `int64_t -> uint64_t` (§6.3.1.3¶2) and unsigned `uint64_t` `+`/`-`/`*` (§6.2.5¶9) are 100% defined in ISO C99, converting `uint64_t` values $\ge 2^{63}$ back to `int64_t` is implementation-defined in C99 (standardized as two's-complement modulo $2^{64}$ in C23 and universal across GCC, Clang, MSVC, and POSIX targets providing exact-width `int64_t` per §7.18.1.1). A hypothetical exotic C99 target raising an implementation-defined signal on unsigned-to-signed conversion lies outside the differential test oracle.
  2. **No Bit-Vector or Congruence Precision in `Oct_≠` for Wrapping Operations**: Stage-4 `Oct_≠` proves `I64` totality and exact constant singletons for `wrapping_{add,sub,mul}_i64`, not modular congruences or bit-level hash collision bounds.
  3. **`compact_bytes` Intra-Tag Peak & Allocator OOM**: Calling `compact_bytes(sub)` on a proper sub-slice of a large dynamic slab temporarily allocates `len(sub) * 8` bytes while the parent slab remains linked on `lam_rt_frozen_head` until the enclosing tag-end `lam_rt_epoch_reclaim()` sweep, and traps via `lam_trap_oom("compact_bytes")` if `malloc` returns `NULL`.
  4. **`O(depth)` C Stack on Non-Tail & Mismatched-Return Mutual Recursion**: Mutual recursion outside $G_{\text{tail}}$ (non-tail branches inside mixed SCCs, purely non-tail mutual SCCs, and mismatched-return mutual SCCs) consumes `O(depth)` C call-stack frames even though Stage-4 `decreases` proves finite termination.
  5. **`laminar check` Skips Stage-4 Verification & Stage-6B Codegen**: Consistent with `specs/009-bytes-slicing.md` and `specs/011-fixed-width-overflow.md`, `laminar check` verifies syntax, `λ_F⁰` flow typing (`NEG-03` Case A), and `LPVM_L` linearity, but does not run Stage-4 `Oct_≠` checks (`NEG-01`, `NEG-03` Case B, `NEG-04` Case A) or C99 codegen validation (`NEG-04` Case B).
