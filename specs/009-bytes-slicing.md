# Specification 009: Zero-Copy Byte-Slice Views and Equality-Guard Length Refinement

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`), and `specs/006-byte-literals.md` (`OQ-006-3`, `OQ-006-4`) establish immutable byte payloads (`!Bytes`, `Unrestricted(!Bytes)`) as Laminar's zero-copy counterpart to mutable linear buffers (`Buf`, `¬Unrestricted(Buf)`). Currently, however, two expressiveness and performance gaps limit zero-copy protocol parsing and reactor demultiplexing:

1. **Vector-Copying `!Bytes` Runtime Representation & Missing Sub-Slice Primitive**: In `crates/laminar-lpvm/src/eval.rs` and `crates/laminar-lpvm/src/host.rs`, `RtVal::Bytes(Vec<i64>)` and `SharedBytes(pub Vec<i64>)` duplicate the entire `Vec<i64>` on every unrestricted read (`Frame::consume_reg`), `eval_shared_bytes` extraction, and `OutShare(!Bytes)` port multicast (while `inject_contracted_bytes_id_helper` in `crates/laminar-syntax/src/elaborate.rs` currently allocates and freezes a fresh `Buf` copy inside `_id_Bytes`). Moreover, `.lam` has no primitive to carve a zero-copy header or payload view out of an existing `!Bytes` payload (`OQ-006-3`).
2. **3-Variable Slice Bounds & Missing `eq_bytes` Length-Equality Refinement**: Carving a slice `slice_bytes(s, off, n)` requires proving `0 <= off ∧ 0 <= n ∧ off + n <= len(s)`—a **3-variable** constraint whenever `off`, `n`, and `len(s)` are all symbolic—inside Laminar's 2-variable `Oct_≠` abstract domain (`specs/003-horn-verification.md`). Furthermore, branching on `if eq_bytes(hdr, b"LAM\x01")` does not currently propagate `len(hdr) == 4` into the `true` branch (`OQ-006-4`).

This specification discharges **`OQ-006-3`** and **`OQ-006-4`** (card `C-023`) across four compiler and runtime seams:

1. **`O(1)` Zero-Copy `BytesView` Backing Representation** in `#![forbid(unsafe_code)]` pure-`std` Rust (`crates/laminar-lpvm/` and downstream workspace crates).
2. **`slice_bytes` Built-in Primitive** across `λ_F⁰` typing, `LPVM_L` lowering, `HostRegistry` shadow protection (`E-FFI-BUILTIN-SHADOW`), Stage-4 `Pure` neededness DCE, and overflow-free `Eval`.
3. **4-Case `Oct_≠` `Slice-Bound-Check` Reduction**, exact length transfer (`len(out_0) == n_0`, `len(out_0) <= len(s_0)`), and generalized `add_int` / `slice_bytes` backward witness refinement.
4. **Asymmetric `eq_bytes` Branch Length-Equality Refinement**, propagating `len(a) == len(b)` strictly on branches entailing `eq_reg == 1` while forbidding the unsound converse `len(a) != len(b)` when `eq_reg == 0`.

---

## Formalism & Design

### 1. `O(1)` Zero-Copy Shared Backing Representation (`BytesView`)

#### 1.1 Linear `Buf` vs. Shared `!Bytes` Ownership Invariants
Laminar separates mutable and immutable byte containers along the `Unrestricted` modality (`specs/001-flow-to-lpvm.md` §1.1, `specs/006-byte-literals.md` §2.2):

- **Mutable Linear `Buf` (`RtVal::Buf { id: u64, data: Vec<i64> }`)**: Satisfies `¬Unrestricted(Buf)`. Stage 5 (`crates/laminar-lpvm/src/verify.rs`) enforces exact syntactic single consumption (`uses == 1` per root-to-leaf path), so `ExecState` mutates `data` in place (`set_buf`, `append_int`, `append_bytes`, `&mut HostBuf<'_>`) with **zero reference counting** and **zero aliasing** (`T02`).
- **Immutable Shared `!Bytes` (`PlainType::Shared(PlainType::Resource("Bytes"))`)**: Satisfies `Unrestricted(!Bytes)`. Once created by `const_bytes` or `freeze_buf`, its elements are strictly immutable across all procedures, closures, `state` variables, and `OutShare(!Bytes)` multicast fans. Sharing a read-only reference-counted slice inside `#![forbid(unsafe_code)]` pure-`std` Rust introduces zero mutability aliasing (`T02` unaffected) and turns duplication and sub-slicing from $O(\mathrm{len})$ into $O(1)$.

#### 1.2 Safe-Rust `BytesView` Data Model (`#![forbid(unsafe_code)]`)
Replace the raw vector payload inside `RtVal::Bytes(...)` (`crates/laminar-lpvm/src/eval.rs`) and `SharedBytes` (`crates/laminar-lpvm/src/host.rs`) with an immutable window over a shared atomic slice:

```rust
#[derive(Clone, Debug)]
pub struct BytesView {
    storage: std::sync::Arc<[i64]>,
    offset: usize,
    len: usize,
}
```

Every `BytesView` enforces five structural and algebraic invariants:

1. **Bounds Representation Invariant**:
   At every construction site (`from_vec`, `from_bytes`, `try_subslice`, `subslice`), `BytesView` guarantees:
   ```text
   offset <= storage.len()   ∧   offset + len <= storage.len()   (checked overflow-free)
   ```
2. **Safe Slice Projection (`#![forbid(unsafe_code)]`)**:
   ```rust
   pub fn as_slice(&self) -> &[i64] {
       &self.storage[self.offset..self.offset + self.len]
   }
   ```
   Slice indexing uses standard Rust bounds-checked slicing with zero raw pointers and zero `unsafe` blocks.
3. **Logical Content-Based `PartialEq`, `Eq`, and `Hash`**:
   `PartialEq`, `Eq`, and `Hash` MUST compare **logical slice contents** `self.as_slice()`, **never** `std::sync::Arc::ptr_eq` alone or raw `(offset, len)` fields:
   ```rust
   impl PartialEq for BytesView {
       fn eq(&self, other: &Self) -> bool {
           (std::sync::Arc::ptr_eq(&self.storage, &other.storage)
               && self.offset == other.offset
               && self.len == other.len)
               || self.as_slice() == other.as_slice()
       }
   }

   impl Eq for BytesView {}

   impl std::hash::Hash for BytesView {
       fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
           self.as_slice().hash(state);
       }
   }
   ```
   Consequently, `slice_bytes(b"HEADER_PAYLOAD", 7, 7)` (backing length `14`, `offset = 7, len = 7`) and literal `b"PAYLOAD"` (distinct `Arc`, `offset = 0, len = 7`) compare equal under both `RtVal::eq` and `eq_bytes`, and produce identical hashes (`k1 == k2 => hash(k1) == hash(k2)`).
4. **Canonical Empty View (`BytesView::empty()`)**:
   `BytesView::empty()` (and `BytesView::default()`) returns a zero-length `Arc<[i64]>` (`Arc::from([])`) with `offset: 0, len: 0`. Whenever `from_vec`, `from_bytes`, or `subslice(off, n)` constructs a slice with `len == 0` (`n == 0`), it returns `BytesView::empty()` rather than cloning a non-empty `Arc`, guaranteeing that zero-length slices retain **zero** backing heap memory.
5. **Flat `O(1)` Sub-Slice Composition & `O(1)` Cloning**:
   Given `off <= self.len` and `off.checked_add(n).is_some_and(|end| end <= self.len)`:
   ```rust
   pub fn subslice(&self, off: usize, n: usize) -> Self {
       self.try_subslice(off, n)
           .expect("BytesView::subslice bounds checked by caller")
   }

   pub fn try_subslice(&self, off: usize, n: usize) -> Option<Self> {
       let end = off.checked_add(n)?;
       if end > self.len {
           return None;
       }
       if n == 0 {
           return Some(Self::empty());
       }
       Some(Self {
           storage: std::sync::Arc::clone(&self.storage),
           offset: self.offset + off,
           len: n,
       })
   }
   ```
   Because `BytesView` stores a **flat** `(Arc<[i64]>, offset, len)` triple rather than nested `Slice(Slice(...))` wrappers, arbitrarily deep slicing chains `slice_bytes(slice_bytes(s, off1, n1), off2, n2)` execute in **`O(1)` time and `O(1)` space** (`offset = view.offset + off1 + off2`), and cloning `!Bytes` across `Frame::consume_reg`, `eval_shared_bytes_view`, `SharedBytes`, and reactor `OutShare(!Bytes)` `1`-to-`N` fan-out reduces to an atomic reference-count increment plus two `usize` copies.

#### 1.3 Cross-Crate Representation & API Impact
Migrating `RtVal::Bytes` (`crates/laminar-lpvm/src/eval.rs`) and `SharedBytes` (`crates/laminar-lpvm/src/host.rs`) preserves source ergonomics across the workspace:

- **Ergonomic `RtVal` Constructors & Accessors (`crates/laminar-lpvm/src/eval.rs`)**:
  - `RtVal::shared_bytes(data: impl Into<Vec<i64>>) -> Self` and `RtVal::as_frozen_bytes(&self) -> Option<&[i64]>` keep their exact signatures, constructing `BytesView::from_vec(data.into())` and projecting `view.as_slice()`.
  - Add `RtVal::shared_bytes_view(view: BytesView) -> Self`, `RtVal::as_bytes_view(&self) -> Option<&BytesView>`, and zero-copy evaluator helper `eval_shared_bytes_view` so `const_bytes`, `len_bytes`, `get_byte`, `eq_bytes`, `slice_bytes`, and `append_bytes` read `BytesView` in $O(1)$ without cloning `Vec<i64>` (fixing the existing `eval_shared_bytes` `Vec<i64>` clone on every `len_bytes`/`get_byte`/`eq_bytes` call).
- **Host Capability Wrapper (`crates/laminar-lpvm/src/host.rs`)**:
  - `pub struct SharedBytes(BytesView);` preserves `SharedBytes::from_bytes(&[u8])`, `SharedBytes::as_slice(&self) -> &[i64]`, and `SharedBytes::into_rtval(self) -> RtVal`, adding `SharedBytes::from_words`, `SharedBytes::from_view`, `SharedBytes::as_view`, `SharedBytes::len`, `SharedBytes::is_empty`, and `O(1)` `expect_shared_bytes_arg`. `HostCallCtx::freeze_buf` freezes `OwnedBuf` via `SharedBytes::from_words(b.data)`.
- **Pattern-Match Updates Across Downstream Crates**:
  - `crates/laminar-cli/src/lib.rs` (`format_rtval`, `count_linear_resources`), `crates/laminar-pipeline/src/runtime.rs` (`collect_resource_ids`, `retag_colliding_fresh_ids`), `crates/laminar-pipeline/src/lib.rs` (host closure reading `SharedBytes::as_slice()`), and `crates/laminar-syntax/src/lib.rs` (`RtVal::shared_bytes(...)` in unit tests) migrate from raw `Vec<i64>` tuple-fields on `RtVal::Bytes` / `SharedBytes` to `BytesView` helpers.
  - Additionally, `inject_contracted_bytes_id_helper` (`crates/laminar-syntax/src/elaborate.rs`) and `move_val` lowering (`crates/laminar-pipeline/src/bridge.rs`) can forward `!Bytes` via `slice_bytes(s, 0, len_bytes(s))` (or `copy_bytes`) instead of round-tripping through `alloc_buf` + `append_bytes` + `freeze_buf`, eliminating transient `Buf` allocation during reactor `OutShare(!Bytes)` fan-out while keeping `ensures len(result) == len(s)`.

---

### 2. `slice_bytes` Built-in Primitive (`λ_F⁰`, `LPVM_L`, Neededness DCE, and `Eval`)

#### 2.1 Surface Signature, Typing, and `LPVM_L` Lowering
- **Surface `.lam` Signature**:
  ```lam
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  ```
- **Flow Typing (`λ_F⁰`, `crates/laminar-flow/src/check.rs`)**:
  All inputs (`!Bytes`, `Int`, `Int`) and the return type (`!Bytes`) satisfy `Unrestricted(T)`, so `slice_bytes` threads linear contexts unchanged, requires no `T05` residual carrier output, and may read unrestricted `s` multiple times. Passing a linear `Buf` directly (`slice_bytes(b, 0, 4)`) or as a flow lens (`slice_bytes(~b, 0, 4)`) fails Stage 2 with **`E-FLOW-TYPE-MISMATCH`**, repairing via `freeze_buf` (when freezing `Buf` to `!Bytes` is intended) or `get_buf`/`len_buf`.
- **Erased `LPVM_L` Signature & Shadowing Guard**:
  `lower_proc_signature` (`crates/laminar-core/src/lpvm.rs`) lowers `slice_bytes` to:
  ```text
  ExternSig { name: "slice_bytes", inputs: [!Bytes, Int, Int], outputs: [!Bytes] }
  ```
  and Stage 3 lowers calls to `PrimOp { op: "slice_bytes", inputs: [s_0, off_0, n_0], outputs: [out_0 : !Bytes] }` (or `Call` with `callee: "slice_bytes"`).
  1. `crates/laminar-lpvm/src/prim.rs`: `"slice_bytes"` is added to `is_builtin_prim`, which automatically adds `"slice_bytes"` to `is_reserved_ffi_name`. Any attempt to register `"slice_bytes"` in `HostRegistry` (`crates/laminar-lpvm/src/host.rs`) is rejected with **`E-FFI-BUILTIN-SHADOW`**.
  2. `crates/laminar-lpvm/src/verify.rs`: `check_builtin_prim` validates arity `(3 ; 1)` and exact `PlainType`s `(!Bytes, Int, Int ; !Bytes)`.
  3. `crates/laminar-verify/src/verifier.rs`: `PrimRegistry::register_builtins` classifies `"slice_bytes"` as **`PrimEffectClass::Pure`**. Under Stage-4 2-phase neededness DCE (`Rule DCE-PureGoal` in `crates/laminar-verify/src/dce.rs`), if `out_0 ∉ N` (for example, after Stage-4 assertion erasure drops consumers of a sub-slice), the `slice_bytes` goal is deleted cleanly.

#### 2.2 Operational Semantics (`exec_prim` in `crates/laminar-lpvm/src/eval.rs`)
At runtime (`Stage 6`), `exec_prim("slice_bytes", inputs, outputs, frame, state)` performs:
1. Check arity `(3 ; 1)`.
2. Extract `bytes = eval_shared_bytes_view(frame, &inputs[0], "slice_bytes")?`, `off = eval_int(frame, &inputs[1], "slice_bytes")?`, and `n = eval_int(frame, &inputs[2], "slice_bytes")?`.
3. Validate bounds **overflow-free** in 128-bit unsigned arithmetic (`u128`):
   ```rust
   if off < 0 {
       return Err(EvalError::IndexOutOfBounds {
           proc_name: frame.proc_name.clone(),
           op: "slice_bytes".to_string(),
           index: off,
           len: bytes.len(),
       });
   }
   if n < 0 {
       return Err(EvalError::IndexOutOfBounds {
           proc_name: frame.proc_name.clone(),
           op: "slice_bytes".to_string(),
           index: n,
           len: bytes.len(),
       });
   }
   let end_u128 = (off as u128) + (n as u128);
   if end_u128 > (bytes.len() as u128) {
       let index = i64::try_from(end_u128).unwrap_or(i64::MAX);
       return Err(EvalError::IndexOutOfBounds {
           proc_name: frame.proc_name.clone(),
           op: "slice_bytes".to_string(),
           index,
           len: bytes.len(),
       });
   }
   ```
   Using `u128` addition after checking `off >= 0` and `n >= 0` prevents signed `i64` or `usize` wraparound even on adversarial inputs such as `slice_bytes(pkt, i64::MAX, 1)`.
4. Bind `outputs[0]` to `RtVal::shared_bytes_view(bytes.subslice(off as usize, n as usize))` in $O(1)$ time with zero `ExecState` resource-ledger allocations.

---

### 3. 3-Variable `Oct_≠` Safety Precondition, Length Transfer, and Backward Refinement (`OQ-006-3`)

#### 3.1 Relational Contract & Forward Length Transfer
The mathematical specification of `slice_bytes(s_0 : !Bytes, off_0 : Int, n_0 : Int ; out_0 : !Bytes)` is:

| Condition | Formula | Notes |
| :--- | :--- | :--- |
| `(Slice-Pre-1)` | `0 <= off_0` | Non-negative start offset |
| `(Slice-Pre-2)` | `0 <= n_0` | Non-negative slice length |
| `(Slice-Pre-3)` | `off_0 + n_0 <= len(s_0)` | End bound within source payload (`\|lit\|` for immediate `LpvmVal::Bytes(lit)`) |
| `ensures` | `len(out_0) == n_0 ∧ 0 <= len(out_0) ∧ 0 <= len(s_0) ∧ len(out_0) <= len(s_0)` | Exact length identity + source upper bound |

In `crates/laminar-verify/src/verifier.rs`:
1. **`collect_body_measure_uses`**: Register `"slice_bytes"` alongside `"len_bytes"`, `"get_byte"`, and `"freeze_buf"` so `inputs[0]` seeds `len(s_0)` in `collect_entry_witness_targets` whenever an entry `!Bytes` parameter is sliced.
2. **Forward Post-Transfer (`apply_prim_post`)**:
   - Seed `0 <= len(out_0)` and (when `inputs[0] = Reg(s_reg)`) `0 <= len(s_0)`.
   - Seed `0 <= off_0` and `0 <= n_0` (valid for verified paths because `(Slice-Pre-1)` and `(Slice-Pre-2)` already hold).
   - **Exact Length Transfer**:
     - If `inputs[2] = LpvmVal::IntLit(k)`, conjoin `len(out_0) == k` (`psi.add_var_eq(&len_out, i128::from(*k))`).
     - If `inputs[2] = LpvmVal::Reg(n_reg)`, conjoin `len(out_0) == n_reg` (`psi.add_diff_eq(&len_out, n_reg, 0)`).
   - **Offset-Tight Source Upper Bound**:
     - Let `(s_var, s_c)` be `(Some("len(s_reg)"), 0)` for `Reg(s_reg)` or `(None, lit.len() as i128)` for `Bytes(lit)`.
     - Read `(l_off, _) = val_bounds(&inputs[1], psi)` (defaulting `l_off = l_off.unwrap_or(0).max(0)`).
     - Conjoin `len(out_0) + l_off <= len(s_0)` (`psi.add_cmp_normalized(CmpOp::Le, Some(&len_out), l_off, s_var.as_deref(), s_c)`), which immediately derives `len(out_0) <= len(s_0)` and sharpens to `len(out_0) <= len(s_0) - c` whenever `off_0 >= c` (e.g., `slice_bytes(pkt, 4, n)` derives `len(out_0) <= len(pkt_0) - 4`).

#### 3.2 Exact 4-Case `Oct_≠` `Slice-Bound-Check` Reduction (`(Slice-Pre-3)`)
Because `RelAtom` and `OctDomain` (`crates/laminar-core/src/lpvm.rs`, `crates/laminar-verify/src/octagon.rs`) represent unit-coefficient **2-variable** inequalities `±u ± w <= c`, `(Slice-Pre-3)` (`off_0 + n_0 <= len(s_0)`) spans 3 distinct dimensions when `off_0`, `n_0`, and `len(s_0)` are all symbolic registers.

To verify `slice_bytes(s_0, off_0, n_0 ; out_0)` in `check_prim_obligations` without exponential polyhedral blowup while remaining complete for all standard protocol-parsing idioms, `ProcVerifyWalker` checks `(Slice-Pre-1)` (`0 <= off_0`) and `(Slice-Pre-2)` (`0 <= n_0`) first via `find_counterexample` (failing with **`E-VERIFY-PRECOND-UNMET`** on the first violated unary bound), and then dispatches `(Slice-Pre-3)` through the following deterministic **4-case `Slice-Bound-Check` cascade**:

Let `(s_var, s_c)` be `(Some("len(s_reg)"), 0)` for `inputs[0] = Reg(s_reg)` or `(None, lit.len() as i128)` for `inputs[0] = Bytes(lit)`:

1. **Case 1 — Constant Offset `off_0 = c`** (`LpvmVal::IntLit(c)` or singleton `psi.var_bounds(off_reg) == (Some(c), Some(c))`):
   Reduce `(Slice-Pre-3)` to the exact 2-variable octagonal obligation:
   ```text
   n_0 + c <= len(s_0)     // checked via find_counterexample(Le, n_var, n_c + c, s_var, s_c)
   ```
   *(Covers fixed-header stripping such as `slice_bytes(pkt, 4, body_len)` and `slice_bytes(pkt, 4, len_bytes(pkt) - 4)`.)*
2. **Case 2 — Constant Length `n_0 = k`** (`LpvmVal::IntLit(k)` or singleton `psi.var_bounds(n_reg) == (Some(k), Some(k))`):
   Reduce `(Slice-Pre-3)` to the exact 2-variable octagonal obligation:
   ```text
   off_0 + k <= len(s_0)   // checked via find_counterexample(Le, off_var, off_c + k, s_var, s_c)
   ```
   *(Covers fixed-width field extraction at variable offsets such as `slice_bytes(pkt, off, 8)`.)*
3. **Case 3 — Symbolic Sum/Difference Provenance (`LinDef` Alias Reduction)**:
   `ProcVerifyWalker` maintains a path-scoped provenance table `lin_defs: BTreeMap<String, LinDef>` along the active guard-tree path (updating on `add_int`, `sub_int`, `copy_int`, and `mov` goals; because `LPVM_L` enforces single-assignment along every root-to-leaf path, scoping `lin_defs` alongside `ancestors` incurs zero aliasing):
   ```rust
   enum LinDef {
       Add(LpvmVal, LpvmVal),
       Sub(LpvmVal, LpvmVal),
       Copy(LpvmVal),
   }
   ```
   Resolving `Copy` chains to canonical operands, check two algebraic identities:
   - **Case 3a (Precomputed Sum `end_r == off_0 + n_0`)**: If any in-scope register `end_r` has `LinDef::Add(a, b)` matching `{a, b} == {off_0, n_0}` (either operand order), then `off_0 + n_0 == end_r` identically. Reduce `(Slice-Pre-3)` to the exact 2-variable obligation **`end_r <= len(s_0)`**:
     ```text
     let end = off + n; if end <= len_bytes(s) { slice_bytes(s, off, n) }
       ──►  end_0 <= len(s_0)   (exact!)
     ```
   - **Case 3b (Complementary Subtraction Cancellation)**:
     - If `n_0 = Reg(n_r)` resolves to `LinDef::Sub(m_val, off_arg)` with `off_arg == off_0`, then `off_0 + n_0 == off_0 + (m_val - off_0) == m_val`. Reduce `(Slice-Pre-3)` to **`m_val <= len(s_0)`**:
       ```text
       let rem = len_bytes(s) - off; slice_bytes(s, off, rem)
         ──►  plen_0 <= len(s_0)   (discharged by plen_0 == len(s_0)!)
       ```
     - Symmetrically, if `off_0 = Reg(off_r)` resolves to `LinDef::Sub(m_val, n_arg)` with `n_arg == n_0`, cancel `n_0` and reduce `(Slice-Pre-3)` to **`m_val <= len(s_0)`**.
4. **Case 4 — General Octagonal Sum Fallback (Fresh Scratch Dimension `_slice_end`)**:
   When neither operand is constant and no `LinDef` match applies (e.g., independent upper bounds `off <= 4 && n <= 8 && 12 <= len(s)`):
   - Clone `let mut probe = psi.clone();` and materialize `_slice_end = off_0 + n_0` via `probe.assign_add_vars("_slice_end", off_reg, n_reg)` (which propagates `U_off + U_n` and `L_sum..=U_sum` into `_slice_end`).
   - Conjoin negated `(Slice-Pre-3)`: `probe.add_cmp_normalized(CmpOp::Gt, Some("_slice_end"), 0, s_var.as_deref(), s_c)`.
   - If `probe.is_unsat_bounded(DEFAULT_MAX_SPLITS)` holds (`⊥`), `(Slice-Pre-3)` is **proven**.
   - Otherwise, emit **`E-VERIFY-PRECOND-UNMET`**: attempt witness extraction via `propagate_err_backward` over the negated sum cube (matching concrete violations such as `off = 0, n = 0` vs `len(s)` or `off + n > len(s)` when derivable) and surface concrete repair guidance proposing explicit sum binding `let end = off + n; if end <= len_bytes(s)` (`Case 3a`) or tighter entry bounds.

#### 3.3 Backward Refinement (`apply_prim_backward_refinement`)
In `crates/laminar-verify/src/verifier.rs`:

1. **`slice_bytes(s_0, off_0, n_0 ; out_0)` Backward Witness Transfer**:
   Let `len_out = format!("len({})", outputs[0].name)` and `(lo, hi) = err.var_bounds(&len_out)`.
   - Whenever `lo.is_some() || hi.is_some()`:
     - If `inputs[2] = LpvmVal::Reg(n_reg)`, conjoin `len(out_0) == n_reg` (`err.add_diff_eq(&len_out, n_reg, 0)`), propagating any failure interval on `len(out_0)` backward onto `n_0`.
     - If `inputs[0] = LpvmVal::Reg(s_reg)`, let `len_s0 = format!("len({})", s_reg)` and conjoin `0 <= len(s_0)` (`err.add_var_ge(&len_s0, 0)`) and `len(out_0) <= len(s_0)` (`err.add_diff_le(&len_out, &len_s0, 0)`), propagating `0 <= len(s_0) - n_0` (`n_0 <= len(s_0)`) prior to `meet(&rel)` and `forget_var`.
2. **Generalized `add_int` Backward Inequality Refinement**:
   Currently `apply_prim_backward_refinement` handles `add_int(x_0, y_0 ; z_0)` only when `lz == uz` (`err.add_sum_eq(x, y, lz)`), discarding one-sided bounds when stepping backward across `let end = off + pay_len; assert end <= 10;`. Generalize `add_int` for `(LpvmVal::Reg(x), LpvmVal::Reg(y))` to match `append_bytes`:
   ```rust
   match err.var_bounds(z) {
       (Some(l), Some(u)) if l == u => err.add_sum_eq(x, y, l),
       (Some(l), Some(u)) => {
           err.add_neg_sum_le(x, y, -l);   // x + y >= l
           err.add_sum_le(x, y, u);        // x + y <= u
       }
       (Some(l), None) => err.add_neg_sum_le(x, y, -l),
       (None, Some(u)) => err.add_sum_le(x, y, u),
       (None, None) => {}
   }
   ```
   *(Analogously for `sub_int(x, y ; z)`: `(Some(l), None)` adds `y - x <= -l`, `(None, Some(u))` adds `x - y <= u`, and `l == u` retains `add_diff_eq(x, y, l)`.)*

---

### 4. `eq_bytes` Branch Length-Equality Refinement (`OQ-006-4`)

#### 4.1 Soundness Lemma & Converse Soundness Trap
For any two immutable slices `a, b : !Bytes`:

- **Positive Direction (Sound)**: `eq_bytes(a, b) == true` (`1`) holds iff `a.as_slice() == b.as_slice()`, which mathematically implies `a.len() == b.len()`, i.e. **`len(a) == len(b)`**.
- **Negative Direction (Converse Soundness Trap — FORBIDDEN)**: `eq_bytes(a, b) == false` (`0`) holds whenever `a` and `b` differ at *any* index or differ in length—for example `eq_bytes(b"PING", b"LAM\x01") == false` even though `len(b"PING") == len(b"LAM\x01") == 4`. Therefore `eq_bytes(a, b) == false` does **not** imply `len(a) != len(b)`, and any branch refinement injecting `len(a) != len(b)` when `eq_reg == 0` is **unsound** and strictly prohibited.

#### 4.2 `EqBytesWitness` Tracking & Uniform `eq_reg == 1` Refinement
Extend `ProcVerifyWalker` (`crates/laminar-verify/src/verifier.rs`) with path-scoped `EqBytesWitness` tracking:

```rust
#[derive(Clone, Debug)]
struct EqBytesWitness {
    eq_reg: String,
    lhs: LpvmVal,
    rhs: LpvmVal,
}
```

1. **Witness Recording & Boolean Copy Propagation**:
   - Whenever `apply_goal_forward` processes `eq_bytes(lhs, rhs ; eq_out)` (`inputs.len() == 2 && outputs.len() == 1`), push `EqBytesWitness { eq_reg: outputs[0].name.clone(), lhs: inputs[0].clone(), rhs: inputs[1].clone() }`.
   - Whenever `copy_bool(src ; dst)`, `mov(src ; dst)`, or `Call { callee: "_id_Bool", inputs: [src], outputs: [dst] }` binds `dst` to `LpvmVal::Reg(src_reg)`, propagate every active `EqBytesWitness` whose `eq_reg == src_reg` as a cloned witness bound to `eq_reg = dst.name`.
2. **Guard Refinement at `LpvmEnd::SwitchCmp` (and `LpvmGoal::AssertCmp`)**:
   At `LpvmEnd::SwitchCmp` in `walk_body`, after conjoining the positive guard `op(lhs, rhs)` into `psi_pos` and the complementary guard `neg_op(lhs, rhs)` into `psi_neg`:
   For each branch state `psi_branch ∈ {&mut psi_pos, &mut psi_neg}` (and analogously after `AssertCmp` in `apply_goal_forward`):
   - Inspect every in-scope `EqBytesWitness { eq_reg, lhs, rhs }`.
   - **If and only if `psi_branch.var_bounds(&eq_reg) == (Some(1), Some(1))`**, conjoin **`len(lhs) == len(rhs)`** into `psi_branch`:
     - Both `Reg(a)` and `Reg(b)`: `psi_branch.add_diff_eq(&format!("len({a})"), &format!("len({b})"), 0)`.
     - One `Reg(a)` and one `Bytes(lit)`: `psi_branch.add_var_eq(&format!("len({a})"), lit.len() as i128)`.
     - Both `Bytes(lit1)` and `Bytes(lit2)`: if `lit1.len() != lit2.len()`, collapse `psi_branch` to `⊥` (matching `eval_prim` `false` outcome).
   - **Why `var_bounds == (Some(1), Some(1))` is Complete & Uniform**:
     - `if eq_bytes(a, b) { ... }`: `on_true` adds `eq_0 == 1`, giving `(Some(1), Some(1))` $\implies$ refines `len(a) == len(b)`. `on_false` adds `eq_0 != 1`, tightening via `≠-Tighten` against `0 <= eq_0 <= 1` (`PrimSpec` ensures) to `(Some(0), Some(0))` $\implies$ **no** length refinement.
     - `if eq_bytes(a, b) == true { ... }`: identical.
     - `if eq_bytes(a, b) == false { ... } else { ... }` and `if eq_bytes(a, b) != true { ... } else { ... }`: `on_true` gets `(Some(0), Some(0))` (no refinement); `on_false` adds `eq_0 != 0` (or `eq_0 == 1`), which `≠-Tighten` tightens against `0 <= eq_0 <= 1` to `(Some(1), Some(1))` $\implies$ automatically refines `len(a) == len(b)` on the `else` arm!
     - `LPVM_L` `switch_cmp ==(eq_0, 0)` (e.g., from a future boolean-negation operator or manual IR): `on_false` gets `(Some(1), Some(1))` via `≠-Tighten` $\implies$ refines `len(a) == len(b)` on `on_false`.
   - Because `walk_body` passes `psi_pos` into `on_true`, leaves `psi_neg` untouched when `eq_reg == 0`, and joins `out_pos.join(&out_neg)` at exit, `len(a) == len(b)` never leaks outside the equality-entailing branch.

---

## Positive Examples

### POS-01: Fixed-Header Stripping (`strip_lam_header`) with `ensures`, `assert` Erasure, and `O(1)` View Return
- **File (`strip_header.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  ensures 0 <= len(result) && len(result) <= len(pkt)
  proc strip_lam_header(pkt: !Bytes) -> !Bytes {
    if len_bytes(pkt) < 4 {
      b""
    } else {
      let hdr = slice_bytes(pkt, 0, 4);
      assert len_bytes(hdr) == 4;
      if eq_bytes(hdr, b"LAM\x01") {
        let plen = len_bytes(pkt);
        let body = slice_bytes(pkt, 4, plen - 4);
        assert len_bytes(body) == plen - 4;
        body
      } else {
        b""
      }
    }
  }
  ```
- **Stage-4 `Oct_≠` & Neededness DCE Trace**:
  1. Along the `false` branch of `len_bytes(pkt_0) < 4`, `ψ_neg` establishes `len(pkt_0) >= 4`.
  2. `slice_bytes(pkt_0, 0, 4 ; hdr_0)` passes Case 1 (`0 <= 0`, `0 <= 4`, `0 + 4 <= len(pkt_0)`), seeding `len(hdr_0) == 4`, which discharges `assert len_bytes(hdr) == 4`.
  3. Inside the `true` arm of `eq_bytes(hdr_0, b"LAM\x01")`, `plen_0 == len(pkt_0) >= 4`, `sub_int(plen_0, 4 ; rem_0)` gives `rem_0 == len(pkt_0) - 4 >= 0`. `slice_bytes(pkt_0, 4, rem_0 ; body_0)` passes Case 1 (`rem_0 + 4 <= len(pkt_0)` $\iff$ `rem_0 - len(pkt_0) <= -4`), seeding `len(body_0) == rem_0` and `0 <= len(body_0) <= len(pkt_0) - 4 <= len(pkt_0)`.
  4. Stage 4.2 erases both `assert_cmp` goals, and Stage 4.3 `DCE-PureGoal` strips the now-dead `len_bytes(hdr_0 ; ...)` and `len_bytes(body_0 ; ...)` queries.
- **CLI Run Output (`laminar run strip_header.lam --entry strip_lam_header --arg 'b"LAM\x01\xde\xad"'`, exit code `0`)**:
  ```text
  OK: strip_lam_header completed in 9 step(s)
    outputs = [b"\xde\xad"]
    live_bufs = 0, frozen_bufs = 0, freed_bufs = 0
  ```
  *(At runtime, `body` is a flat `BytesView { storage: Arc([76, 65, 77, 1, 222, 173]), offset: 4, len: 2 }` with zero byte copying.)*

### POS-02: Dynamic TLV Frame Slicer Using `LinDef` Sum Reduction (`Case 3a`) & Downstream `get_byte`
- **File (`tlv_slicer.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires 0 <= off && 1 <= pay_len
  ensures  0 <= result && result <= 255
  proc tlv_first_payload_byte(frame: !Bytes, off: Int, pay_len: Int) -> Int {
    let end = off + pay_len;
    if end <= len_bytes(frame) {
      let body = slice_bytes(frame, off, pay_len);
      assert len_bytes(body) == pay_len;
      get_byte(body, 0)
    } else {
      0
    }
  }
  ```
- **3-Variable `Slice-Bound-Check` & Transfer Trace**:
  1. `add_int(off_0, pay_len_0 ; end_0)` records `lin_defs["end_0"] = LinDef::Add(Reg("off_0"), Reg("pay_len_0"))`.
  2. Along `true` of `end_0 <= len_bytes(frame_0)`, `ψ_pos` holds `0 <= off_0`, `1 <= pay_len_0`, and `end_0 <= len(frame_0)`.
  3. At `slice_bytes(frame_0, off_0, pay_len_0 ; body_0)`, neither `off_0` nor `pay_len_0` is constant; **Case 3a** detects `end_0 := add_int(off_0, pay_len_0)` and reduces 3-variable `off_0 + pay_len_0 <= len(frame_0)` to 2-variable **`end_0 <= len(frame_0)`**, collapsing `end_0 > len(frame_0)` to `⊥`.
  4. `apply_prim_post` seeds `len(body_0) == pay_len_0`; closure with `1 <= pay_len_0` derives `1 <= len(body_0)`, discharging `assert len_bytes(body) == pay_len` and `get_byte(body, 0)` (`0 <= 0 < len(body_0)`), while `get_byte` postconditions `0 <= result <= 255` discharge `ensures`.
  *(Symmetrically, under **Case 3b**, `let rem = len_bytes(frame) - off; slice_bytes(frame, off, rem)` cancels `off + (flen - off) == flen` to `flen <= len(frame)` without requiring a separate sum variable.)*

### POS-03: `eq_bytes` Branch Refinement Discharging `get_byte(tok, 7)` with Zero `len_bytes` Calls
- **File (`auth_check.lam`)**:
  ```lam
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  ensures 0 <= result && result <= 255
  proc read_auth_suffix(tok: !Bytes) -> Int {
    if eq_bytes(tok, b"AUTH_OK!") {
      get_byte(tok, 7)
    } else {
      0
    }
  }
  ```
- **Lowered `LPVM_L` & `EqBytesWitness` Refinement Trace**:
  ```text
  ensures <=(0, out_0) ∧ <=(out_0, 255)
  read_auth_suffix(tok_0 : !Bytes ; out_0 : Int) <-
    const_bytes(b"AUTH_OK!" ; lit_0 : !Bytes),
    eq_bytes(tok_0, lit_0 ; eq_0 : Bool),
    switch_cmp ==(eq_0, true) {
      true:
        get_byte(tok_0, 7 ; out_0 : Int)
      false:
        const_int(0 ; out_0 : Int)
    }.
  ```
  1. `const_bytes` seeds `len(lit_0) == 8`.
  2. `eq_bytes(tok_0, lit_0 ; eq_0)` seeds `0 <= eq_0 <= 1` and records `EqBytesWitness { eq_reg: "eq_0", lhs: Reg("tok_0"), rhs: Reg("lit_0") }`.
  3. On `true`, `switch_cmp ==(eq_0, true)` establishes `eq_0 == 1` (`var_bounds("eq_0") == (Some(1), Some(1))`). `EqBytesWitness` fires and conjoins **`len(tok_0) == len(lit_0)`**, yielding **`len(tok_0) == 8`**.
  4. `get_byte(tok_0, 7 ; out_0)` checks `0 <= 7` and `7 < len(tok_0)` (`len(tok_0) <= 7` meets `len(tok_0) == 8` $\implies$ `⊥`), proving bounds safety **without** any `len_bytes(tok)` call.
  *(The equivalent inverted guard `if eq_bytes(tok, b"AUTH_OK!") == false { 0 } else { get_byte(tok, 7) }` also verifies identically because `≠-Tighten` tightens `eq_0 != 0 ∧ 0 <= eq_0 <= 1` to `eq_0 == 1` on `on_false`.)*

### POS-04: Zero-Copy Reactor `PacketRouter` Demultiplexing `!Bytes` over `OutShare(!Bytes)`
- **File (`packet_router.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;

  reactor FrameSplitter {
    input  frame : !Bytes;
    output hdr   : !Bytes;
    output body  : !Bytes;

    reaction demux stateless (
      triggers: (pkt : frame),
      effects:  (hdr : OutShare(!Bytes), body : OutShare(!Bytes))
    ) -> 1 {
      let total = len_bytes(pkt);
      if total < 4 {
        ()
      } else {
        let h = slice_bytes(pkt, 0, 4);
        let b = slice_bytes(pkt, 4, total - 4);
        set(~hdr, h);
        set(~body, b);
      }
    }
  }

  reactor HeaderSink {
    state auth_hits : Int = 0;
    input hdr       : !Bytes;

    reaction check_hdr priority 1 (
      state:    auth_hits : Int / Int,
      triggers: (h : hdr)
    ) -> 1 {
      if eq_bytes(h, b"LAM\x01") {
        ~auth_hits := auth_hits + 1;
      } else {
        ()
      }
    }
  }

  reactor BodySink {
    state bytes_seen : Int = 0;
    input body       : !Bytes;

    reaction ingest priority 1 (
      state:    bytes_seen : Int / Int,
      triggers: (b : body)
    ) -> 1 {
      ~bytes_seen := bytes_seen + len_bytes(b);
    }
  }

  reactor PacketRouter {
    input frame : !Bytes;
    child split = FrameSplitter;
    child audit = HeaderSink;
    child s1    = BodySink;
    child s2    = BodySink;
    connect frame -> split.frame;
    connect split.hdr -> audit.hdr;
    connect split.body -> s1.body;
    connect split.body -> s2.body;
    invariant s1.bytes_seen - s2.bytes_seen == 0;
  }
  ```
- **Verification & Zero-Copy Execution (`laminar verify packet_router.lam`, exit code `0`)**:
  - `FrameSplitter.demux` leaves `hdr` and `body` untouched (`Absent`) when `total < 4` (no `omit` on `OutShare(!Bytes)`), and on `total >= 4` emits `h` (`offset: 0, len: 4`) and `b` (`offset: 4, len: total - 4`) sharing `pkt`'s `Arc<[i64]>`.
  - `split.body` multicasts `1`-to-`2` to `s1` and `s2` via `OutShare(!Bytes)` in $O(1)$ (`BytesView::clone`), and Stage 4 proves both initiation (`0 - 0 == 0`) and consecution (`s1.bytes_seen_1 - s2.bytes_seen_1 == 0`) of `invariant s1.bytes_seen - s2.bytes_seen == 0;` across both `Absent` and `Present(b)` branches.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Off-by-One Slice Length on `slice_bytes(pkt, 4, n)` (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input (`bad_slice_len.lam`)**:
  ```lam
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires 0 <= n && 4 <= len(pkt) && n + 4 <= len(pkt) + 1
  proc slice_off_by_one(pkt: !Bytes, n: Int) -> !Bytes {
    slice_bytes(pkt, 4, n)
  }
  ```
- **Backward Failure Trace**:
  Entry `ψ_0` seeds `0 <= n_0`, `4 <= len(pkt_0)`, and `n_0 - len(pkt_0) <= -3` (from `n + 4 <= len(pkt) + 1`). Case 1 (`off = 4`) checks `(Slice-Pre-3)` `n_0 + 4 <= len(pkt_0)` (`n_0 - len(pkt_0) <= -4`). Negating `(Slice-Pre-3)` yields `n_0 - len(pkt_0) >= -3`, intersecting with `ψ_0` to `n_0 - len(pkt_0) == -3 ∧ len(pkt_0) >= 4`. Tight closure derives `n_0 >= 1`, extracting minimal-magnitude entry witness **`n_0 = 1, len(pkt_0) = 4`** (`4 + 1 = 5 > 4`).
- **Expected CLI Output (`laminar verify bad_slice_len.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] bad_slice_len.lam:4:1
    violation:  Primitive `slice_bytes(pkt_0, 4, n_0 ; out_0 : !Bytes)` violates precondition `n_0 + 4 <= len(pkt_0)` under entry witness `n_0 = 1, len(pkt_0) = 4`.
    repair:     (1) Strengthen `slice_off_by_one`'s contract with `requires n_0 + 4 <= len(pkt_0)`; OR (2) guard `slice_bytes` behind a `switch_cmp` check establishing `n_0 + 4 <= len(pkt_0)`
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```

### NEG-02: Unguarded Negative Offset or Negative Slice Length (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input A (`unguarded_offset.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires 4 <= len(pkt)
  proc slice_unguarded_offset(pkt: !Bytes, off: Int) -> !Bytes {
    if off + 4 <= len_bytes(pkt) {
      slice_bytes(pkt, off, 4)
    } else {
      b""
    }
  }
  ```
- **Backward Failure Trace A**: Inside the `true` branch, `off_0 + 4 <= len(pkt_0)` holds, so `(Slice-Pre-3)` (`Case 2`) passes, **but** `(Slice-Pre-1)` (`0 <= off_0`) negates to `off_0 <= -1`, yielding entry state `off_0 <= -1 ∧ 4 <= len(pkt_0)` with minimal witness **`off_0 = -1, len(pkt_0) = 4`**.
- **Expected CLI Output A (`laminar verify unguarded_offset.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] unguarded_offset.lam:5:1
    violation:  Primitive `slice_bytes(pkt_0, off_0, 4 ; out_0 : !Bytes)` violates precondition `0 <= off_0` under entry witness `off_0 = -1, len(pkt_0) = 4`.
    repair:     (1) Strengthen `slice_unguarded_offset`'s contract with `requires 0 <= off_0`; OR (2) guard `slice_bytes` behind a `switch_cmp` check establishing `0 <= off_0`
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```
- **Invalid Input B (`negative_slice_len.lam`)**:
  ```lam
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires 0 <= off && off <= len(pkt)
  proc slice_negative_len(pkt: !Bytes, off: Int) -> !Bytes {
    slice_bytes(pkt, off, -1)
  }
  ```
- **Expected CLI Output B (`laminar verify negative_slice_len.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] negative_slice_len.lam:4:1
    violation:  Primitive `slice_bytes(pkt_0, off_0, -1 ; out_0 : !Bytes)` violates precondition `0 <= -1` under entry witness `off_0 = 0, len(pkt_0) = 0`.
    repair:     (1) Pass a non-negative length `n >= 0` to `slice_bytes`; OR (2) guard dynamic length `n` with `if 0 <= n` before slicing
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```

### NEG-03: Unsound `eq_bytes` Converse (`len(pkt) != 4` in `else` Arm Rejected with `E-VERIFY-UNPROVEN-ASSERT`)
- **Invalid Input (`bad_eq_converse.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;

  proc reject_eq_converse(pkt: !Bytes) -> Int {
    if eq_bytes(pkt, b"LAM\x01") {
      1
    } else {
      assert len_bytes(pkt) != 4;
      0
    }
  }
  ```
- **Backward Failure Trace**: Along `on_false`, `eq_0 != 1` tightens (`≠-Tighten`) to `eq_0 == 0`. Because `var_bounds("eq_0") == (Some(0), Some(0)) != (Some(1), Some(1))`, `EqBytesWitness` refuses to inject `len(pkt_0) != 4`. Negating `assert_cmp !=(plen_0, 4)` produces `plen_0 == 4`, which meets `plen_0 == len(pkt_0)` to yield satisfiable entry witness **`len(pkt_0) = 4`** (`plen_0 = 4`, corresponding to e.g. `pkt = b"PING"`).
- **Expected CLI Output (`laminar verify bad_eq_converse.lam --diagnostics=json`, exit code `1`)**:
  ```json
  {"code":"E-VERIFY-UNPROVEN-ASSERT","location":{"file":"bad_eq_converse.lam","start_line":4,"start_col":1,"end_line":11,"end_col":2},"violation":"Compile-time assertion `assert_cmp !=(plen_0, 4)` fails for entry witness `len(pkt_0) = 4` (`plen_0 = 4`).","repair":["Strengthen `reject_eq_converse`'s `requires` contract so `plen_0 != 4` holds on entry","replace static `assert_cmp !=(plen_0, 4)` with runtime `switch_cmp !=(plen_0, 4)` handling the failing boundary"],"blind_spot":"Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers."}
  ```

### NEG-04: Linear `Buf` Passed to `slice_bytes` (`E-FLOW-TYPE-MISMATCH`) & Built-in Shadowing (`E-FFI-BUILTIN-SHADOW`)
- **Invalid Input A (`slice_linear_buf.lam`)**:
  ```lam
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  proc slice_mutable_buf(b: Buf) -> !Bytes {
    slice_bytes(b, 0, 2)
  }
  ```
- **Expected CLI Output A (`laminar check slice_linear_buf.lam`, exit code `1`)**:
  ```text
  FAIL [E-FLOW-TYPE-MISMATCH] slice_linear_buf.lam:4:15
    violation:  Expected expression of type `!Bytes`, but synthesized `Buf`.
    repair:     Freeze `b` into `!Bytes` via `freeze_buf(b)` before calling `slice_bytes`, or read elements via `get_buf(~b, idx)`
    blind_spot: Enforces linear `Buf` vs. immutable `!Bytes` type separation in Stage 2, not `Oct_≠` slice bounds (`Stage 4`).
  ```
- **Invalid Input B (Host Embedder Registering `"slice_bytes"` in `HostRegistry`)**:
  ```rust
  let mut host = HostRegistry::new();
  host.register_raw(
      ExternSig::new(
          "slice_bytes",
          vec![frozen_bytes_type(), PlainType::int(), PlainType::int()],
          vec![frozen_bytes_type()],
      ),
      HostPurity::Pure,
      |_ctx, args| Ok(vec![args[0].clone()]),
  )?;
  ```
- **Expected Diagnostic Output B (`E-FFI-BUILTIN-SHADOW`)**:
  ```text
  FAIL [E-FFI-BUILTIN-SHADOW] host_registry:slice_bytes:1:1
    violation:  `HostRegistry` cannot register `slice_bytes`: `slice_bytes` is a built-in `LPVM_L` primitive or compiler intrinsic whose `Oct_≠` transfer axioms are hardcoded in `PrimRegistry`.
    repair:     Remove `slice_bytes` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_slice_bytes`).
    blind_spot: Prevents runtime shadowing of built-in primitives; cannot audit custom host callbacks under distinct names.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-009-1 (Element-Level Constant Content on `slice_bytes` vs. Length-Only Abstraction)**:
  Continuing the design boundary of `OQ-006-1` (`specs/006-byte-literals.md`), `slice_bytes(s_0, off_0, n_0 ; out_0)` propagates exact **length** relations (`len(out_0) == n_0` and `len(out_0) + l_off <= len(s_0)`), **not** per-element content axioms (`get_byte(slice_bytes(b"ABCD", 1, 2), 0) == 66`). If constant-folding byte checks across constant sub-slices becomes necessary for protocol tag dispatch, a local constant-slice provenance pass (`(lit, off, n)`) can refine constant `get_byte` / `eq_bytes` results without allocating $O(|V|^3)$ per-element dimensions in `Oct_≠`.
- **Open Question OQ-009-2 (`BytesView` Backing `Arc<[i64]>` Retention vs. Explicit Copy Compaction)**:
  While `BytesView::subslice(off, 0)` immediately returns `BytesView::empty()` (releasing the parent `Arc<[i64]>`), any non-empty sub-slice (`n >= 1`) keeps its parent `Arc<[i64]>` allocation alive as long as the sub-slice survives—so storing a 4-byte header slice from a 64 KiB network frame in persistent reactor `state` pins all 64 KiB. Callers needing tight memory release today can copy-compact explicitly via `let b = alloc_buf(); append_bytes(~b, small_slice); freeze_buf(b)` (preserving `len(result) == len(small_slice)` statically in `Oct_≠`); adding a dedicated `compact_bytes(s: !Bytes) -> !Bytes` primitive (`ensures len(result) == len(s)`) remains a clean future extension if profiling warrants it.
- **Blind Spots**:
  1. **`laminar check` Skips Stage 4 (`Oct_≠`)**: Running `laminar check` verifies lexical syntax (`Stage 1`), `!Bytes` vs. `Buf` flow typing (`Stage 2`, catching `NEG-04`), and `LPVM_L` linearity (`Stage 5`), **but skips Stage 4 (`Oct_≠`)**, so out-of-bounds `slice_bytes` calls (`NEG-01`, `NEG-02`) and unsound `eq_bytes` converse assertions (`NEG-03`) are rejected only by `laminar verify`, `laminar emit-lpvm`, and `laminar run` (or trap dynamically at runtime with `EvalError::IndexOutOfBounds` if executed unverified).
  2. **3-Variable Relational Preconditions Without a Sum Witness (`Case 4` Boundary)**: `Oct_≠` decides 2-variable octagonal inequalities and disequalities (`specs/003-horn-verification.md`). A caller writing an unmaterialized 3-variable contract such as `requires 0 <= off && 0 <= n && ...` without binding an intermediate `let end = off + n;` (`Case 3a`) or complementary difference `let rem = len_bytes(s) - off;` (`Case 3b`) or constant/unary bounds (`Cases 1, 2, 4`) will be conservatively rejected unless a full polyhedral domain is introduced.
  3. **Mathematical `ℤ` Addition vs. Runtime `i64` Overflow on `let end = off + n;` (`OQ-003-2`)**: Consistent with `specs/003-horn-verification.md` (`OQ-003-2`), `Oct_≠` models `add_int` and `sub_int` over mathematical integers `ℤ`, whereas `exec_prim` evaluates `add_int` with `i64::checked_add` (`EvalError::ArithmeticOverflow` if `off + n > i64::MAX`) and evaluates `slice_bytes` bounds overflow-free in `u128`.
  4. **Payload Content Erasure**: Even with `eq_bytes` branch length-equality refinement, `Oct_≠` tracks structural byte lengths (`len(s)`), not cryptographic integrity, endianness, or arbitrary element predicates (`0 <= v_0 <= 255` on `get_byte`).
