# Specification 007: Capability-Safe Safe-Rust Host FFI Bindings and Bounded Physical-Action Ingress

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`), `specs/002-reactor-ownership.md` (§3.3, `OQ-002-1`), and `specs/004-surface-and-pipeline.md` (`OQ-004-3`) establish a strict soundness contract across Laminar's compiler and runtime crates (`crates/laminar-core/`, `crates/laminar-lpvm/`, `crates/laminar-flow/`, `crates/laminar-verify/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`, `crates/laminar-syntax/`, and `crates/laminar-cli/`):

1. **Zero `unsafe` Rust across the entire workspace (`DEC-007`)**: Every crate compiles under `#![forbid(unsafe_code)]` with zero external crate dependencies (`std`-only).
2. **Exact single-consumer linear resource ownership (`T02`, `T05`)**: In `LPVM_L` (`specs/001-flow-to-lpvm.md` §2), destructive in-place buffer updates (`Buf / Buf`) and handle lifecycle transitions (`Handle`, `ClosedReceipt`) are sound without reference counting or backtracking trails *only* because every live linear resource has reference count identically `1` at every execution point.
3. **Deterministic superdense concurrency (`Reactor⁰`)**: External asynchronous interrupts, network packets, timers, and storage completions enter a reactor topology exclusively through `physical action` queues (`A_P`, *Lohstroh, UC Berkeley Technical Report UCB/EECS-2020-235, 2020*), stamped with monotonic superdense logical tags `g = (t, m)` prior to reaction dispatch.

Currently, `extern proc` calls in `crates/laminar-lpvm/src/eval.rs` resolve only against built-in `LPVM_L` primitives (`crates/laminar-lpvm/src/prim.rs`), and `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`) steps pre-scripted root-port stimulus vectors without an external host `physical action` ingress API. Connecting Laminar programs to real host I/O via raw C pointers (`extern "C"`) would immediately break `#![forbid(unsafe_code)]`, allow host callbacks to alias or silently drop linear `Buf`/`Handle` capabilities, and risk silent resource leaks under physical ingress load spikes or mid-queue shutdown.

This specification discharges **`OQ-004-3`** and **`OQ-002-1`** by defining:

1. **Laminar's Safe-Rust Capability Host Boundary**: Why host embedding is a typed `#![forbid(unsafe_code)]` Rust capability boundary (`HostRegistry`, `HostCallCtx`) rather than an `unsafe` C pointer ABI, and how non-builtin `extern proc` declarations interact soundly with Stage-4 2-phase neededness DCE (`PrimEffectClass::EffectRoot` default).
2. **Pre-Execution Link Validation & Two-Layer Linear Capability Protection**: Static/bind-time signature verification (`E-FFI-UNBOUND-EXTERN`, `E-FFI-SIG-MISMATCH`, `E-FFI-BUILTIN-SHADOW`) paired with Layer-1 move-only/lens Rust capability handles (`&mut HostBuf`, `OwnedBuf`, `OwnedHandle`, `OwnedReceipt`) and Layer-2 defense-in-depth runtime verification of the **Host Call Linear Ledger Equation** (`E-FFI-LINEAR-VIOLATION`).
3. **Bounded `physical action` Surface & Static Discipline**: Extending `.lam` `ActionAttr` with contextual attribute `capacity: IntLit` (default `64`), rejecting invalid capacities (`E-REACTOR-INVALID-CAPACITY`) and intra-reaction `schedule(~p, ...)` calls on physical actions (`E-REACTOR-PHYSICAL-SCHEDULE`).
4. **Lossless `ReactorSim::try_push_physical` Backpressure, Monotonic Tag Clamping, and Shutdown Drainage**: Formalizing `PushOutcome<T>` (`Tag ⊕ T`), strict superdense monotonicity across `startup` at `(0, 0)` and out-of-order physical clocks, target validation (`E-FFI-INVALID-INGRESS`), and deterministic `shutdown` queue finalization (`OQ-002-1`).

---

## Formalism & Design

### 1. Safe-Rust Host Embedding Architecture (`DEC-007`, `T02`, `T05`)

#### 1.1 Why a Safe-Rust Capability Boundary Replaces `extern "C"` Pointers
A conventional C ABI foreign function interface (`extern "C" fn(*mut i64, usize) -> i64`) violates three foundational Laminar invariants simultaneously:

1. **Workspace `#![forbid(unsafe_code)]` (`DEC-007`)**: Dereferencing raw pointers or transmuting opaque `void*` handles requires `unsafe` blocks inside the runtime, pulling every host callback into the memory-safety trusted computing base (TCB).
2. **In-Place Linear Aliasing Hazard (`T02`)**: `LPVM_L` mutates `RtVal::Buf { id, data }` in place across zero-backtracking `switch_cmp` guard trees (`crates/laminar-lpvm/src/eval.rs`). Because `RtVal` derives `Clone` for internal interpreter manipulation of `Unrestricted` values, an unconstrained callback operating directly on `Vec<RtVal>` could clone `RtVal::Buf { id: 1, .. }` into two outputs, stash `id: 1` in host state while also returning it, or forge `RtVal::Buf { id: 999, .. }`, corrupting single-consumer linearity.
3. **Affine vs. Linear Gap in Safe Rust**: Even safe Rust types without `Clone` are *affine* rather than *strictly linear*: safe Rust permits `let _ = owned_buf;` (`std::mem::drop`), which silently discards a value without invoking an explicit `LPVM_L` destructor or recording finalization in `ExecTrace`.

Laminar resolves all three hazards inside `#![forbid(unsafe_code)]` pure-`std` Rust via a **two-layer capability architecture**:
- **Layer 1 (Typed Safe-Rust Capability Handles)**: Host embedders register closures over `&mut HostBuf<'_>`, `OwnedBuf`, `OwnedHandle`, `OwnedReceipt`, and `SharedBytes` whose `u64` tracking IDs are module-private and non-`Clone`, preventing ID forgery and aliasing by construction in Rust's type system.
- **Layer 2 (Defense-in-Depth Dynamic Ledger Audit)**: `ExecState` checks the **Host Call Linear Ledger Equation** at every foreign call return boundary, catching any silent Rust `Drop` of an unfinalized `OwnedBuf`/`OwnedHandle` (as well as any aliasing or forgery in dynamic `[RtVal]` handlers) deterministically with **`E-FFI-LINEAR-VIOLATION`**.

#### 1.2 Pipeline Seam & Stage-4 Neededness DCE Soundness (`PrimEffectClass`)
With host bindings attached, Laminar's 6-stage pipeline (`specs/004-surface-and-pipeline.md` §4, `crates/laminar-pipeline/src/pipeline.rs`) introduces an explicit **Stage 5.5 Link/Bind Verification** gate prior to execution:

```text
  [Stage 1–3: Parse, FlowCheck, ReactorVerify, LowerToLpvm]
         │  (Merged LpvmModule, Vec<ExternSig>)
         ▼
  [Stage 4:   HornVerify (Oct_≠) & 2-Phase Neededness DCE]  ◄── Extern-Effect-Default (EffectRoot)
         │  (Assertion-erased, DCE-optimized LpvmModule)
         ▼
  [Stage 5:   TranslationValidateLpvm (verify_module)]      ──► E-LPVM-*
         │  (CompiledArtifact)
         ▼
  [Stage 5.5: BindHostRegistry (validate_host_bindings)]    ──► E-FFI-{BUILTIN-SHADOW,
         │                                                             UNBOUND-EXTERN,
         │                                                             SIG-MISMATCH}
         ▼
  [Stage 6:   Eval/Run with HostCallCtx & ReactorSim]       ──► E-FFI-{LINEAR-VIOLATION,
                                                                       TYPE-MISMATCH,
                                                                       INVALID-INGRESS}
```

**Theorem (Custom `extern proc` Neededness DCE Soundness — `Extern-Effect-Default`)**:
In Stage-4 2-phase interprocedural neededness DCE (`specs/003-horn-verification.md` §3, `crates/laminar-verify/src/dce.rs`), a primitive goal `⊙(v_in* ; v_out*)` classified as `PrimEffectClass::Pure` is deleted whenever zero of its outputs are needed (`∀j. ¬needed(v_out_j)`), and a goal classified as `PrimEffectClass::PureObserver { carrier_in, carrier_out }` collapses to register coalescing `[v_out_c ↦ v_in_c]` whenever all non-carrier outputs are unneeded.

For user-declared non-builtin `extern proc` items (`!is_builtin_prim(name)` in `crates/laminar-lpvm/src/prim.rs`), inferring `PrimEffectClass::Pure` from an unrestricted signature is **unsound**:
- A `-> 1` host call such as `extern proc emit_frame(pkt: !Bytes) -> 1;` lowers to `0` outputs (`emit_frame(pkt_0 ; )`) and exists solely for its observable host I/O effect.
- A scalar-returning host call such as `extern proc send_udp(pkt: !Bytes) -> Int;` or `extern proc record_metric(x: Int) -> Bool;` lowers to `outputs = [Int]` (`!outputs.is_empty()` and zero linear inputs!), yet a caller writing `send_udp(pkt);` (`let _ = send_udp(pkt);`) leaves `outputs[0]` dead. Classifying `send_udp` as `Pure` would silently erase the network transmission during Stage-4 DCE.
- A lens-borrowing host call such as `extern proc log_and_crc(b: Buf / Buf) -> Int;` lowers to `(Buf ; Int, Buf)`. Classifying it as `PureObserver` would silently erase the host logging call whenever the caller ignores the `Int` return.

Therefore, `build_pipeline_prim_registry` (`crates/laminar-pipeline/src/bridge.rs`) enforces rule **`Extern-Effect-Default`**:
1. Every built-in `LPVM_L` primitive (`is_builtin_prim(name) == true`) retains its fixed `PrimSpec` in `PrimRegistry::with_builtins()` (`crates/laminar-verify/src/verifier.rs`).
2. Every non-builtin `extern proc` defaults to **`PrimEffectClass::EffectRoot`**, seeding virtual `eff` neededness (`has_eff = true`, `∀i. (eff -> in_i) ∈ Imp`) so reachable host calls and their argument computations are unconditionally preserved across Stage-4 DCE regardless of whether their return type is `1`, an ignored `Unrestricted` scalar, or a `Buf / Buf` lens.
3. Stage-4 DCE may elide or observer-collapse a non-builtin `extern proc` **only** when the embedder explicitly supplies an opt-in `HostPurity::Pure` or `HostPurity::PureObserver { carrier_in, carrier_out }` contract to `CompileOptions` / `PrimRegistry` (subject to well-formedness check `in_tys[carrier_in] == out_tys[carrier_out]`, `¬Unrestricted(in_tys[carrier_in])`, and `∀k ≠ carrier_out. Unrestricted(out_tys[k])`).

---

### 2. Capability-Safe `extern proc` Registration & Boundary Verification

#### 2.1 `HostRegistry` Signature Lowering & Pre-Execution Link Rules
Recall `lower_proc_signature` (`crates/laminar-core/`): a surface `extern proc` declaration
```text
extern proc f(p₁ : T₁, ..., pₖ : Tₖ) -> R;
```
erases unit (`1`) components to produce `ExternSig { name: "f", inputs: [A₁, ..., Aₘ], outputs: [B₁, ..., Bₙ] }`, where:
- `outputs` begins with `[R]` iff `R ≠ 1` (empty when `R == 1`), followed in parameter order by `[Uᵢ']` for each flow parameter `pᵢ : Uᵢ / Uᵢ'` with `Uᵢ' ≠ 1`;
- `inputs` collects `[Uᵢ]` in parameter order for each value parameter `pᵢ : Uᵢ` (`Uᵢ ≠ 1`) or flow parameter `pᵢ : Uᵢ / Uᵢ'` (`Uᵢ ≠ 1`).

```rust
/// DCE purity classification declared for a registered host callback.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum HostPurity {
    /// Observable host I/O or resource finalizer; never erased by DCE (`PrimEffectClass::EffectRoot`).
    #[default]
    EffectRoot,
    /// Deterministic pure computation (`PrimEffectClass::Pure`).
    Pure,
    /// Side-effect-free capability-threading observer (`T05`, `PrimEffectClass::PureObserver`).
    PureObserver { carrier_in: usize, carrier_out: usize },
}

/// Explicit operational failure returned by a host callback without violating linearity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostTrap {
    pub message: String,
}
```

Before executing `run_proc_with_host` or constructing `ReactorSim::with_host` (and during `HostRegistry` registration), `validate_host_bindings(artifact: &CompiledArtifact, host: &HostRegistry) -> Result<(), Vec<Diagnostic>>` checks three decidable rules:

1. **No Built-in or Intrinsic Shadowing (`E-FFI-BUILTIN-SHADOW`)**:
   For every entry `name` registered in `HostRegistry`, `¬is_builtin_prim(name)` (`crates/laminar-lpvm/src/prim.rs`) and `name ∉ {"assert_eq", "assert_ne", "assert_lt", "assert_le", "assert_gt", "assert_ge", "cons_buf", "uncons_buf"}` (`crates/laminar-pipeline/src/bridge.rs`) must hold. Built-in `LPVM_L` primitives carry axiomatized `Oct_≠` postconditions in `PrimRegistry::with_builtins()`; shadowing `len_buf` or `add_int` at runtime would invalidate Stage-4 static safety proofs.
2. **Total External Resolution (`E-FFI-UNBOUND-EXTERN`)**:
   For every `ext_sig ∈ artifact.extern_sigs` with `¬is_builtin_prim(&ext_sig.name)`, `host` must contain a binding for `ext_sig.name`. Omitting any required host callback fails **before step `0`** with **`E-FFI-UNBOUND-EXTERN`** (calling `run_proc` or `ReactorSim::new` without a `HostRegistry` validates against `HostRegistry::empty()`, rejecting unbound externs up front rather than faulting mid-execution on a late branch).
3. **Exact Erased Signature Agreement (`E-FFI-SIG-MISMATCH`)**:
   For every bound `ext_sig ∈ artifact.extern_sigs`, the registered `reg_sig = host.sig(&ext_sig.name)` must satisfy `reg_sig.inputs == ext_sig.inputs ∧ reg_sig.outputs == ext_sig.outputs`. Any input/output arity mismatch, missing residual output for a `T / T'` flow lens, or `PlainType` mismatch fails before execution with **`E-FFI-SIG-MISMATCH`**.

#### 2.2 Layer 1: Typed Safe-Rust Capability Tokens (`HostCallCtx`)
To prevent accidental ID duplication or forgery in safe Rust, Layer 1 wraps linear `RtVal` variants in capability types whose `id: u64` fields are private to the host runtime module and which **omit `Clone` and `Copy`**:

```rust
/// In-place mutable borrow token for a `Buf / Buf` flow-lens parameter (`T02`).
/// Cannot be cloned, dropped out of its slot, or assigned a different buffer `id`.
#[derive(Debug)]
pub struct HostBuf<'a> {
    id: u64,                 // private: preserved identically across the call
    data: &'a mut Vec<i64>,
}

impl<'a> HostBuf<'a> {
    pub fn len(&self) -> usize { self.data.len() }
    pub fn is_empty(&self) -> bool { self.data.is_empty() }
    pub fn as_slice(&self) -> &[i64] { self.data.as_slice() }
    pub fn as_mut_vec(&mut self) -> &mut Vec<i64> { self.data }
}

/// Move-only owned linear `Buf` token (`¬Clone`). Must either be returned as a `Buf`
/// output or finalized explicitly through [`HostCallCtx`].
#[must_use = "linear `OwnedBuf` must be returned to LPVM or finalized via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedBuf {
    id: u64,                 // private
    data: Vec<i64>,
}

/// Move-only owned linear `Handle` token (`¬Clone`).
#[must_use = "linear `OwnedHandle` must be returned to LPVM or closed via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedHandle {
    id: u64,                 // private
    label: String,
}

/// Move-only linear `ClosedReceipt` token (`¬Clone`) proving `handle_id` was closed.
#[must_use = "linear `OwnedReceipt` must be returned to LPVM or consumed via `HostCallCtx`"]
#[derive(Debug)]
pub struct OwnedReceipt {
    id: u64,                 // private
    handle_id: u64,
    label: String,
}

/// Deeply immutable unrestricted byte/word payload (`!Bytes`, `Clone` permitted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedBytes(pub Vec<i64>);
```

Every host callback executes with a scoped `&mut HostCallCtx<'_>` mediating all linear lifecycle transitions against `ExecState`:

| `HostCallCtx` Operation | Surface / `LPVM_L` Transition | Effect on `ExecState` & Call Ledger `(F_call, M_call)` |
| :--- | :--- | :--- |
| `ctx.alloc_buf(data: Vec<i64>) -> OwnedBuf` | `() -> Buf` | Mints `id = state.fresh_id()`, inserts `id` into `live_bufs` and `(Buf, id) ∈ M_call` |
| `ctx.consume_buf(b: OwnedBuf) -> Vec<i64>` | `Buf -> ...` (destructive free) | Verifies `(Buf, b.id) ∈ L_in \ F_call`, moves `b.id` to `freed_bufs`, records `(Buf, b.id) ∈ F_call` |
| `ctx.freeze_buf(b: OwnedBuf) -> SharedBytes` | `Buf -> !Bytes` | Verifies `(Buf, b.id) ∈ L_in \ F_call`, moves `b.id` to `frozen_bufs`, records `(Buf, b.id) ∈ F_call` |
| `ctx.alloc_handle(label: String) -> OwnedHandle` | `() -> Handle` | Mints `id = state.fresh_id()`, inserts `id` into `live_handles` and `(Handle, id) ∈ M_call` |
| `ctx.close_handle(h: OwnedHandle) -> OwnedReceipt` | `Handle -> ClosedReceipt` | Verifies `(Handle, h.id) ∈ L_in \ F_call`, closes `h.id` (`F_call`), mints `r_id` in `live_receipts` (`M_call`) |
| `ctx.close_handle_unit(h: OwnedHandle)` | `Handle -> 1` | Verifies `(Handle, h.id) ∈ L_in \ F_call`, moves `h.id` to `closed_handles`, records `(Handle, h.id) ∈ F_call` |
| `ctx.consume_receipt(r: OwnedReceipt) -> String` | `ClosedReceipt -> ...` | Verifies `(Receipt, r.id) ∈ L_in \ F_call`, removes `r.id` from `live_receipts`, records `(Receipt, r.id) ∈ F_call` |

Typed registration adapters on `HostRegistry` (e.g., `register_buf_lens`, `register_typed`, and arity helpers over `HostArg` / `HostRet` traits) derive `ExternSig` directly from the closure's Rust types:
- A `&mut HostBuf<'_>` argument maps to one `Buf` input and one trailing residual `Buf` output (`Buf / Buf`), extracting `(id, data)` from `RtVal::Buf` before the closure runs and re-wrapping `RtVal::Buf { id, data }` with the **identical `id`** on `Ok(...)` return.
- Value scalars (`i64` $\leftrightarrow$ `Int`, `bool` $\leftrightarrow$ `Bool`, `SharedBytes` $\leftrightarrow$ `!Bytes`, `()` $\leftrightarrow$ erased `1`) and linear tokens (`OwnedBuf`, `OwnedHandle`, `OwnedReceipt`) unmarshal and marshal automatically without exposing raw `RtVal::Buf { id, .. }` constructors.

#### 2.3 Layer 2: Defense-in-Depth Host Call Linear Ledger Equation
Because safe Rust allows `std::mem::drop(owned_buf)` inside a callback—and because `HostRegistry::register_raw` also supports dynamic `(ExternSig, FnMut(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap>)` handlers for generic tooling—`ExecState` enforces a mathematical capability conservation check around **every** host invocation `f(v₁, ..., vₘ ; w₁, ..., wₙ)`.

Define the **live capability multiset extractor** $\mathcal{L}(v)$ over `RtVal` (`ResTag ∈ {Buf, Handle, Receipt}`):
```text
L(Int(_)) = L(Bool(_)) = L(Bytes(_)) = L(Inl(None)) = L(Inr(None)) = ∅
L(Buf { id, .. })              = { (Buf, id) }
L(Handle { id, .. })           = { (Handle, id) }
L(Receipt { id, .. })          = { (Receipt, id) }      // note: `handle_id` is historical provenance, already closed
L(Pair(v₁, v₂))                = L(v₁) ⊎ L(v₂)
L(Inl(Some(v))) = L(Inr(Some(v))) = L(Shared(v)) = L(v)
L(List([v₁, ..., vₖ]))         = L(v₁) ⊎ ... ⊎ L(vₖ)
L(Zipper(z))                   = ⊎_{v ∈ elems(z)} L(v)
```
*(In any well-typed `!A` value `RtVal::Shared(v)`, `Unrestricted(A)` forces $\mathcal{L}(v) = \emptyset$; `val_matches_type` additionally rejects any `Shared` value wrapping a linear resource.)*

Let $L_{\mathrm{in}} = \biguplus_{i=1}^{m} \mathcal{L}(v_i)$ be the multiset of capabilities passed into the host call. By `ExecState`'s pre-call single-consumer invariant, every $e \in L_{\mathrm{in}}$ has multiplicity $1$ and belongs to `ExecState`'s active live ledger. Let $F_{\mathrm{call}}$ be the set of capabilities finalized via `HostCallCtx` during the call, and $M_{\mathrm{call}}$ be the set of fresh capabilities minted via `HostCallCtx` during the call ($M_{\mathrm{call}} \cap L_{\mathrm{in}} = \emptyset$).

Upon callback return:
1. **Explicit Host Trap (`Err(HostTrap { message })`)**: Execution halts cleanly with `EvalError::HostTrap { proc_name, extern_name, message }` without panicking.
2. **Output Arity & Ground-Type Check (`E-FFI-TYPE-MISMATCH`)**: For `Ok(v_out)`, verify `v_out.len() == n` and `∀j ∈ 0..n. val_matches_type(&v_out[j], &ext_sig.outputs[j])`. Any mismatch aborts with **`E-FFI-TYPE-MISMATCH`** (`EvalError::HostTypeMismatch`).
3. **Host Call Linear Ledger Equation (`E-FFI-LINEAR-VIOLATION`)**: Let $L_{\mathrm{out}} = \biguplus_{j=1}^{n} \mathcal{L}(v_{\mathrm{out}}[j])$. `ExecState` verifies three decidable conditions:
   ```text
   (Ledger-1: Scoped Finalization)    F_call ⊆ set(L_in)
   (Ledger-2: Unit Multiplicity)      ∀e ∈ L_out.  mult(e, L_out) == 1
   (Ledger-3: Exact Conservation)     set(L_out) == (set(L_in) \ F_call) ∪ M_call
   ```
   Violating any of `(Ledger-1)`–`(Ledger-3)` aborts immediately with **`E-FFI-LINEAR-VIOLATION`** (`EvalError::HostLinearityViolation`), identifying the exact offending `(ResTag, id)` and failure class:
   - $e \in F_{\mathrm{call}} \setminus \mathrm{set}(L_{\mathrm{in}})$ $\implies$ **ambient finalization** (host attempted to close a resource not passed to this call);
   - $\mathrm{mult}(e, L_{\mathrm{out}}) \ge 2$ $\implies$ **aliased linear return** (same `id` returned in multiple output slots or pair components);
   - $e \in (\mathrm{set}(L_{\mathrm{in}}) \setminus F_{\mathrm{call}}) \setminus \mathrm{set}(L_{\mathrm{out}})$ $\implies$ **leaked linear input** (e.g., safe-Rust `OwnedBuf` dropped without `ctx.consume_buf` / `ctx.freeze_buf` or return);
   - $e \in \mathrm{set}(L_{\mathrm{out}}) \cap F_{\mathrm{call}}$ $\implies$ **use-after-finalize resurrection** (finalized `id` also returned as live);
   - $e \in \mathrm{set}(L_{\mathrm{out}}) \setminus ((\mathrm{set}(L_{\mathrm{in}}) \setminus F_{\mathrm{call}}) \cup M_{\mathrm{call}})$ $\implies$ **forged or stashed capability ID** (`id` not passed in and not minted via `HostCallCtx`).

**Theorem (Preservation of Global Single-Consumer Invariant Across Host FFI)**:
If $\mathrm{Live}_{\mathrm{pre}}$ is pairwise-disjoint from `frozen_bufs`, `freed_bufs`, and `closed_handles` before `f(v_in ; v_out)` and `(Ledger-1)`–`(Ledger-3)` pass, then $\mathrm{Live}_{\mathrm{post}} = (\mathrm{Live}_{\mathrm{pre}} \setminus F_{\mathrm{call}}) \cup M_{\mathrm{call}}$ remains pairwise-disjoint from all finalized sets and every live register in the caller frame + `EventQueue` retains exact reference count `1`.

---

### 3. Surface & Static Rules for Bounded `physical action` Ingress (`Reactor⁰` Extension)

#### 3.1 Contextual `capacity` Action Attribute (`specs/004-surface-and-pipeline.md` §3.5)
In `.lam` surface syntax, `ActionAttr` is extended with a bounded queue capacity attribute:

```ebnf
ActionAttrs   ::= "[" ActionAttr ( "," ActionAttr )* ","? "]"
ActionAttr    ::= "min_delay" ":" IntLit
                | "min_spacing" ":" IntLit
                | "policy" ":" ( "Defer" | "Drop" | "Replace" )
                | "capacity" ":" IntLit
```

- **Contextual Identifier Parsing (Zero Keyword Pollution)**: Inside `[ ... ]` (`crates/laminar-syntax/src/parser.rs`), `"capacity"` is matched contextually as `TokenKind::Ident(s) if s == "capacity"` followed by `":"`. `"capacity"` is **not** added to the global `Keyword` table (`crates/laminar-syntax/src/lexer.rs`), so existing `.lam` procedures, parameters, local variables, ports, and reactor states named `capacity` remain valid identifiers everywhere. Duplicate `ActionAttr` keys within the same `[ ... ]` list fail at parse time with `E-PARSE-UNEXPECTED-TOKEN`.
- **`ActionDecl` Representation (`crates/laminar-reactor/src/model.rs`)**:
  `ActionDecl` carries `pub capacity: Option<usize>` alongside:
  ```rust
  pub const DEFAULT_PHYSICAL_CAPACITY: usize = 64;
  ```
  For any `a` with `a.origin == ActionOrigin::Physical`, its effective pending-event bound is `cap_eff(a) = a.capacity.unwrap_or(DEFAULT_PHYSICAL_CAPACITY)` (`64` pending distinct tags for `a`).

#### 3.2 Stage-2 Static Verification Rules (`crates/laminar-reactor/src/ownership.rs`)
Let `A(r) = A_L(r) ⊎ A_P(r)` partition reactor `r`'s declared actions by `ActionOrigin::Logical` vs. `ActionOrigin::Physical`. Stage 2 enforces three static judgments:

1. **Bounded Ingress Capacity Well-Formedness (`E-REACTOR-INVALID-CAPACITY`)**:
   - **Rule (`Cap-Physical-Pos`)**: If `a ∈ A_P(r)` declares `capacity: Some(k)`, then `k >= 1` must hold. Declaring `capacity: 0` on a `physical action` fails statically with **`E-REACTOR-INVALID-CAPACITY`** because a zero-capacity queue rejects every `try_push_physical` call unconditionally, rendering downstream reactions permanently unreachable.
   - **Rule (`Cap-Logical-Forbidden`)**: If `a ∈ A_L(r)` (`logical action`), then `a.capacity == None` must hold. Specifying `capacity: k` on a `logical action` fails statically with **`E-REACTOR-INVALID-CAPACITY`**: `logical action` events are scheduled synchronously inside deterministic reactions via `schedule(~a, delay, v) -> 1` (which cannot return a backpressure sum without breaking total intra-reaction flow typing) and are bounded instead by superdense tag progression, `max_tag_steps`, and `Oct_≠` ranking functions.
2. **Disjoint Logical Scheduling vs. Physical Host Ingress (`E-REACTOR-PHYSICAL-SCHEDULE`)**:
   - **Rule (`ActCap-Logical-Only`)**: For every reaction `n ∈ N(r)` and every action capability binding `(a : ActCap(T)) ∈ H(n)` (as well as every `ReactionOp::Schedule { action: a, .. }` in `n`'s body), `a ∈ A_L(r)` (`origin == ActionOrigin::Logical`) **must** hold.
   - Referencing an external `physical action p ∈ A_P(r)` in `actions: (p : ActCap(T))` or `schedule(~p, delay, v)` fails statically with **`E-REACTOR-PHYSICAL-SCHEDULE`**.
   - *Structural Consequence*: Physical actions appear in `StepTagAbi::triggered_actions` (`1 ⊕ T` inputs to `step_tag_<root>`) and **never** in `StepTagAbi::scheduled_actions` (`ActQ<T>` outputs), preventing internal reactions from bypassing `cap_eff(p)` via unbounded `ActQ<T>` lists and keeping `step_tag_<root>`'s Horn clause arity minimal.
3. **Linear Physical-Action Losslessness (`E-REACTOR-LINEAR-DROP-POLICY`)**:
   - Existing `specs/002-reactor-ownership.md` §3.3 rules apply uniformly to `p : A ∈ A_P(r)`: whenever `¬Unrestricted(A)` (e.g., `Buf`, `Handle`, `Int * Buf`), `p.policy == SpacingPolicy::Defer` and `|TriggeredReaders(p)| == 1` must hold; `policy: Drop`, `policy: Replace`, `0` readers, or `>= 2` readers fail statically with **`E-REACTOR-LINEAR-DROP-POLICY`**.

---

### 4. Runtime `ReactorSim::try_push_physical`, Monotonic Clamping, and Shutdown Drainage

#### 4.1 Lossless Backpressure Sum `PushOutcome<T>` (`Tag ⊕ T`)
Pushing an external arrival into `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`) returns a non-dropping sum outcome paired with target-validation error handling:

```rust
/// Non-dropping outcome of pushing an external payload `T` onto a bounded `physical action`
/// (`Tag ⊕ T` linear sum; `specs/002-reactor-ownership.md` §3.3 & `OQ-004-3`).
#[must_use]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PushOutcome<T> {
    /// Accepted into `EventQueue` (`Q_E`) at resolved superdense tag `g` (`inl(g)`).
    Scheduled(Tag),
    /// Pending unexecuted tags for this physical action have reached `capacity`;
    /// ownership of `returned` transfers intact back to the host caller (`inr(returned)`).
    Full { capacity: usize, returned: T },
    /// `ReactorSim` has already executed `shutdown`; ownership of `returned`
    /// transfers intact back to the host caller (`inr(returned)`).
    Closed { returned: T },
    /// `Unrestricted` physical action configured with `policy: Drop` discarded the arrival
    /// due to a `min_spacing` / same-tag collision (statically unreachable for linear
    /// payloads `¬Unrestricted(T)` by `E-REACTOR-LINEAR-DROP-POLICY`).
    Dropped { conflict_tag: Tag, returned: T },
}
```

- **Linear Sum Isomorphism (`PushOutcome<T> ≅ Tag ⊕ T`)**:
  - On `PushOutcome::Scheduled(g)`, `Q_E` assumes unique ownership of the linear payload `T` until tag `g` is popped (or drained at `shutdown`).
  - On `PushOutcome::Full { capacity, returned }` and `PushOutcome::Closed { returned }` (and `Dropped` for `Unrestricted` `Drop` actions), `Q_E` is untouched and `returned: T` hands the exact unconsumed capability (e.g. `OwnedBuf` or `OwnedHandle`) back to the host caller. Under load spikes (`pending_count(p) == cap_eff(p)`), the host driver can apply transport backpressure (pause socket reads and call `sim.step_next(&mut host)` before retrying) or explicitly finalize `returned` via `sim.free_host_buf(b)` / `sim.close_host_handle(h)`—**zero linear resources are ever silently dropped**.
- **Host Ingress Target & Capability Validation (`E-FFI-INVALID-INGRESS`)**:
  `ReactorSim::try_push_physical(action: &str, t_phys: u64, payload: RtVal) -> Result<PushOutcome<RtVal>, IngressError<RtVal>>` (plus typed wrappers accepting `OwnedBuf` / `OwnedHandle`) validates four preconditions **before** checking `Closed`/`Full` or mutating `Q_E`:
  1. `action` resolves in `verified.hierarchy` (by exact `qualified_name`, or bare `decl.name` on the root reactor instance);
  2. The resolved `ActionInstance` has `decl.origin == ActionOrigin::Physical` (pushing to a `logical action` is rejected);
  3. `val_matches_type(&payload, &act.decl.payload_ty)` holds;
  4. $\mathcal{L}(\text{payload})$ has unit multiplicity within `payload` (`mult(e, L(payload)) == 1`) and is disjoint from all live IDs currently held in `sim.state` and `sim.event_queue`.
  Violating (1)–(4) returns `Err(IngressError { code: "E-FFI-INVALID-INGRESS", kind, returned: payload })`, returning `payload` intact without mutating `Q_E` or `last_tag`.

#### 4.2 Monotonic Physical-to-Logical Tag Clamping & `startup` Origin Precedence
Physical wall-clock observations `t_phys : u64` from OS threads, NIC timestamps, or replay harnesses may arrive in bursts within the same tick (`t_phys == t_prev`), out of order due to clock skew (`t_phys < t_prev`), or at `t_phys == 0` before `startup` has executed.

Let `has_startup` be `true` iff any instantiated reactor in `verified.hierarchy` declares a `startup` trigger (either carrier-changing constructive `1 / S_r` initialization or carrier-preserving `uses_startup_trig`), and let `last_tag : Option<Tag>` be the most recently executed superdense tag in `ReactorSim`.

1. **`Tag::ORIGIN = (0, 0)` Precedence Rule**:
   Whenever `has_startup == true` and `last_tag == None`, `Tag::ORIGIN = (0, 0)` is reserved as the initial `startup` tag. Calling `sim.step_next(&mut host)` or `sim.run_until_quiescent(&mut host)` when `has_startup && last_tag.is_none()` executes `(0, 0)` (`startup = Present(())`) **first**—even if `Q_E` already holds physical events stamped at `(5, 0)` or `(0, 1)`—initializing any `1 / S_r` linear state before regular reactions run.
2. **Clamped Floor Tag `g_floor`**:
   Given physical timestamp `t_phys : u64`, `ReactorSim` computes:
   ```text
   g_floor(t_phys, last_tag, has_startup) =
     | (0, 1)                     if last_tag == None ∧ has_startup ∧ t_phys == 0
     | (t_phys, 0)                if last_tag == None ∧ ¬(has_startup ∧ t_phys == 0)
     | (t_phys, 0)                if last_tag == Some((t_prev, m_prev)) ∧ t_phys > t_prev
     | (t_prev, m_prev + 1)       if last_tag == Some((t_prev, m_prev)) ∧ t_phys <= t_prev
   ```
3. **Delay & Spacing Resolution (`g_scheduled`)**:
   Passing `stamped_tag = g_floor` and `max_pending = cap_eff(p)` to `EventQueue::try_push_physical` (`crates/laminar-reactor/src/lower.rs`):
   - **Capacity Check**: Let `pending(p) = |{ g ∈ dom(Q_E) | p ∈ dom(Q_E[g]) }|`.
     - If `sim.is_closed`, return `PushOutcome::Closed { returned: payload }`.
     - If `pending(p) >= cap_eff(p)` (unless `p.policy == Replace` on an `Unrestricted` action whose `g_last(p)` is currently pending in `Q_E` and collides with `g_base`, in which case in-place replacement does not increase `pending(p)`), return `PushOutcome::Full { capacity: cap_eff(p), returned: payload }`.
   - **Minimum Metric Delay (`d_min = p.min_delay`)**:
     ```text
     g_base = (g_floor.t + d_min, 0)    if d_min > 0
            | g_floor                   if d_min == 0
     ```
   - **Collision & Minimum Metric Spacing (`s_min = p.min_spacing`, `g_last = p.last_tag`)**:
     If `g_last == None`, accept at `g_act = g_base`. Otherwise let `viol_space = (s_min > 0 ∧ g_base.t < g_last.t + s_min)` and `viol_coll = (g_base <= g_last)`:
     - If `¬viol_space ∧ ¬viol_coll`: accept at `g_act = g_base`.
     - Else if `p.policy == Defer` (mandatory whenever `¬Unrestricted(A)`):
       ```text
       g_act = (g_last.t + s_min, 0)    if viol_space
             | (g_last.t, g_last.m + 1) if ¬viol_space ∧ viol_coll
       ```
       Insert `(g_act, p, payload)`, update `p.last_tag = Some(g_act)`, and return `PushOutcome::Scheduled(g_act)`.
     - Else if `p.policy == Drop` (`Unrestricted(A)` only): leave `Q_E` and `p.last_tag` unchanged and return `PushOutcome::Dropped { conflict_tag: g_last, returned: payload }`.
     - Else (`p.policy == Replace`, `Unrestricted(A)` only): if `p` is still queued at `g_last` (`Q_E[g_last]` contains `p`), overwrite `Q_E[g_last][p] := payload` and return `PushOutcome::Scheduled(g_last)`; otherwise (`g_last` already fired) schedule at `g_act = if viol_space { max(g_base, (g_last.t + s_min, 0)) } else { g_base }`, update `p.last_tag = Some(g_act)`, and return `PushOutcome::Scheduled(g_act)`.

**Theorem (Strict Superdense Monotonicity Guarantee)**:
For every accepted push returning `PushOutcome::Scheduled(g_act)`:
1. If `last_tag == Some(g_prev)`, then `g_floor > g_prev`, `g_base >= g_floor > g_prev`, and every branch yields `g_act > g_prev`.
2. If `last_tag == None` and `has_startup == true`, then `g_floor >= (0, 1) > (0, 0) = Tag::ORIGIN`, so executing `startup` first at `(0, 0)` sets `last_tag = Some((0, 0)) < g_act`.
Hence `ReactorSimError::NonMonotonicTag` is **unreachable** across all sequences of `try_push_physical` and `step_next`.

#### 4.3 Deterministic `shutdown` Lifecycle & Queue Drainage (`OQ-002-1` Discharged)
When a running `ReactorSim` terminates—either naturally upon queue quiescence or early at a metric stop horizon `t_stop` while future physical/logical events `(g_fut, a, v)` remain in `Q_E`—Laminar guarantees zero leaked linear resources through a two-mode deterministic shutdown protocol:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShutdownMode {
    /// Step all remaining queued events in `Q_E` to quiescence (bounded by `max_tag_steps`),
    /// then execute the terminal `shutdown` tag `g_end`.
    DrainToQuiescence,
    /// Stop stepping regular future tags immediately: execute the terminal `shutdown` tag
    /// `g_end` (running `triggers: (shutdown)` including destructive `S_r / 1` state cleanup),
    /// then drain all remaining `Q_E` entries in strict `(Tag, action_name)` order via
    /// `EventQueue::drain_for_shutdown()` and finalize every linear capability.
    ImmediateDrain,
}
```

Executing `sim.shutdown_and_finalize(mode, &mut host) -> Result<ShutdownReport, ReactorSimError>` performs four deterministic steps:
1. **Seal Ingress**: Sets `sim.is_closed = true` so all subsequent `try_push_physical` calls return `Ok(PushOutcome::Closed { returned })`.
2. **Startup / Quiescence Completion**:
   - If `has_startup && sim.last_tag.is_none()`, executes `Tag::ORIGIN = (0, 0)` first so `1 / S_r` state exists prior to `S_r / 1` teardown.
   - If `mode == ShutdownMode::DrainToQuiescence`, steps `Q_E` until `Q_E.is_empty()` (returning `ReactorSimError::TagBudgetExceeded` if `max_tag_steps` is exceeded, `T03`).
3. **Terminal `shutdown` Reaction Step**:
   If any reactor declares `triggers: (shutdown)` (mandatory whenever `¬Unrestricted(S_r)` by `E-REACTOR-LINEAR-STATE-LEAK`), computes `g_end = match sim.last_tag { None => Tag::ORIGIN, Some(g) => Tag::new(g.t, g.m + 1) }` and executes `shutdown` reactions (`shutdown = Present(())`, `S_r / 1` destructive lenses in topological/priority order), finalizing all linear persistent reactor state.
4. **Deterministic `Q_E` Finalization (`EventQueue::drain_for_shutdown`)**:
   Pops any remaining unexecuted `(tag, qualified_action, payload)` entries from `Q_E` in strict lexicographic `(Tag, String)` order (`crates/laminar-reactor/src/lower.rs`). Each linear capability `(ResTag, id) ∈ L(payload)` is finalized deterministically in `ExecState` (`Buf` $\to$ `freed_bufs`, `Handle` $\to$ `closed_handles`, `Receipt` $\to$ consumed; or invoked against an optional per-action host drop callback registered on `HostRegistry`) and recorded in `ShutdownReport { shutdown_tag, drained_events, freed_bufs, closed_handles }`. (Embedders requiring manual reclamation may alternatively call `sim.shutdown_returning_pending(&mut host)` to receive ownership of `Vec<(Tag, String, RtVal)>` directly.)

---

## Positive Examples

### POS-01: Safe-Rust `extern proc` (`Buf / Buf` Lens + `EffectRoot` Telemetry) Retained Across Stage-4 DCE
- **Source (`telemetry_host.lam`)**:
  ```lam
  extern proc crc32_buf(b: Buf / Buf) -> Int;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc emit_frame(pkt: !Bytes) -> 1;
  extern proc record_audit_seq(seq: Int) -> Int;

  proc seal_and_transmit(b: Buf, seq: Int) -> Int {
    let crc = crc32_buf(~b);
    append_int(~b, seq);
    append_int(~b, crc);
    let pkt = freeze_buf(b);
    emit_frame(pkt);
    let _ = record_audit_seq(seq);
    crc
  }
  ```
- **Lowered & Stage-4 DCE-Optimized `LPVM_L` (`laminar emit-lpvm telemetry_host.lam`)**:
  ```text
  seal_and_transmit(b_0 : Buf, seq_0 : Int ; crc_0 : Int) <-
    crc32_buf(b_0 ; crc_0 : Int, b_1 : Buf),
    append_int(b_1, seq_0 ; b_2 : Buf),
    append_int(b_2, crc_0 ; b_3 : Buf),
    freeze_buf(b_3 ; pkt_0 : !Bytes),
    emit_frame(pkt_0 ; ),
    record_audit_seq(seq_0 ; _unused_0 : Int).
  ```
- **Safe-Rust Host Registration & Boundary Audit**:
  ```rust
  let mut wire_tx: Vec<Vec<i64>> = Vec::new();
  let mut audit_log: Vec<i64> = Vec::new();
  let mut host = HostRegistry::new();

  // `Buf / Buf -> Int` lowers to `ExternSig("crc32_buf", [Buf], [Int, Buf])`.
  // `HostBuf` borrows `Vec<i64>` in place while preserving `id` (`T02`).
  host.register_buf_lens_to_int("crc32_buf", |_ctx, buf: &mut HostBuf<'_>| {
      let crc = buf.as_slice().iter().fold(0i64, |acc, &w| acc.wrapping_mul(31).wrapping_add(w));
      Ok(crc)
  })?;

  // `!Bytes -> 1` lowers to `ExternSig("emit_frame", [!Bytes], [])` (`EffectRoot`).
  host.register_shared_bytes_to_unit("emit_frame", |_ctx, pkt: SharedBytes| {
      wire_tx.push(pkt.0);
      Ok(())
  })?;

  // `Int -> Int` lowers to `ExternSig("record_audit_seq", [Int], [Int])`.
  // Because custom externs default to `HostPurity::EffectRoot`, Stage-4 DCE retains
  // `record_audit_seq` even though its `Int` output is discarded via `let _ = ...`!
  host.register_int_to_int("record_audit_seq", |_ctx, seq: i64| {
      audit_log.push(seq);
      Ok(audit_log.len() as i64)
  })?;
  ```
- **Expected Execution (`seal_and_transmit(Buf#1([10, 20]), 7)`)**:
  - `validate_host_bindings` succeeds (`crc32_buf`, `emit_frame`, and `record_audit_seq` match their erased `ExternSig`s; `append_int` and `freeze_buf` resolve as built-in `LPVM_L` primitives).
  - `crc32_buf` satisfies `(Ledger-1..3)` with `L_in = {(Buf, 1)}`, `F_call = ∅`, `M_call = ∅`, `L_out = {(Buf, 1)}` (`crc_0 = 330`).
  - `wire_tx == vec![vec![10, 20, 7, 330]]`, `audit_log == vec![7]`, return value `[RtVal::Int(330)]`, and `ExecTrace` reports `frozen_bufs = [1]`, `live_bufs = []`.

### POS-02: Bounded `physical action` NIC Ingress (`capacity: 2`, Lossless `PushOutcome::Full`, and Monotonic Clamping)
- **Source (`nic_driver.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor NicIngress {
    state total_sum : Int = 0;
    output last_mtu_ok : Bool;
    physical action rx_pkt : Buf [min_delay: 1, min_spacing: 5, policy: Defer, capacity: 2];

    reaction on_packet priority 1 (
      state:    total_sum : Int / Int,
      triggers: (pkt : rx_pkt),
      effects:  (last_mtu_ok : OutShare(Bool))
    ) -> 1 {
      let capacity = 1500;
      let n = len_buf(~pkt);
      let c = checksum_and_free(pkt);
      ~total_sum := total_sum + c;
      set(~last_mtu_ok, n <= capacity);
    }
  }
  ```
  *(Note: `let capacity = 1500;` inside `on_packet` parses cleanly as a local `Ident` because `capacity` is matched contextually inside `[ ... ]`.)*
- **Step-by-Step Host Ingress & Superdense Tag Trace**:
  1. **Push 1 (`t_phys = 10`, `b1 = sim.alloc_host_buf(vec![100, 20])` -> `Buf#1`)**:
     `last_tag == None`, `has_startup == false` $\implies$ `g_floor = (10, 0)`, `min_delay: 1` $\implies$ `g_base = (11, 0)`. `pending = 0 < 2` $\implies$ returns `Ok(PushOutcome::Scheduled(Tag::new(11, 0)))` (`pending = 1/2`, `g_last(rx_pkt) = (11, 0)`).
  2. **Push 2 (`t_phys = 12`, `b2 = sim.alloc_host_buf(vec![300])` -> `Buf#2`)**:
     `g_floor = (12, 0)`, `g_base = (13, 0)`. Because `13 < 11 + 5` violates `min_spacing: 5`, `Defer` assigns `g_act = (16, 0)` $\implies$ returns `Ok(PushOutcome::Scheduled(Tag::new(16, 0)))` (`pending = 2/2`, `g_last(rx_pkt) = (16, 0)`).
  3. **Push 3 Load Spike (`t_phys = 13`, `b3 = sim.alloc_host_buf(vec![400])` -> `Buf#3`)**:
     `pending(rx_pkt) == 2 == capacity`! `try_push_physical` does **not** drop `Buf#3`; it returns `Ok(PushOutcome::Full { capacity: 2, returned: b3 })` with `Q_E` unchanged.
  4. **Step 1 (`sim.step_next(&mut host)`)**:
     Pops and executes tag `(11, 0)`: `Buf#1` is consumed by `checksum_and_free` (`total_sum = 120`, `last_mtu_ok = Present(true)`, `last_tag = Some((11, 0))`, `pending = 1/2`).
  5. **Retry Push 3 with Skewed Clock (`t_phys = 9 <= 11`, `b3 = Buf#3`)**:
     Monotonic clamping sees `last_tag = Some((11, 0))` and `9 <= 11`, clamping `g_floor = (11, 1) > (11, 0)`. Adding `min_delay: 1` yields `g_base = (12, 0)`; `min_spacing: 5` against `g_last(rx_pkt) = (16, 0)` defers to `g_act = (21, 0) > (16, 0) > (11, 0)` $\implies$ returns `Ok(PushOutcome::Scheduled(Tag::new(21, 0)))`.
  6. **Drain Remaining Tags (`(16, 0)` and `(21, 0)`)**:
     Final state `total_sum == 820`, `freed_bufs == [1, 2, 3]`, `live_bufs == []`, `leaked == 0`.

### POS-03: Linear `Handle` Lifecycle Across `startup` at `(0, 0)` and Early `ImmediateDrain` Shutdown (`OQ-002-1`)
- **Source (`handle_drain.lam`)**:
  ```lam
  extern proc open_audit_log(chan_id: Int) -> Handle;
  extern proc archive_job_handle(log: Handle / Handle, job: Handle) -> 1;
  extern proc close_handle(h: Handle) -> 1;

  reactor AuditWorker {
    state log : Handle;
    physical action job_in : Handle [min_delay: 0, min_spacing: 10, policy: Defer, capacity: 4];

    reaction init priority 1 (
      state:    log : 1 / Handle,
      triggers: (startup)
    ) -> 1 {
      ~log := open_audit_log(1);
    }

    reaction process priority 2 (
      state:    log : Handle / Handle,
      triggers: (job : job_in)
    ) -> 1 {
      archive_job_handle(~log, job);
    }

    reaction teardown priority 3 (
      state:    log : Handle / 1,
      triggers: (shutdown)
    ) -> 1 {
      close_handle(log);
    }
  }
  ```
- **Execution & Early Shutdown Trace**:
  1. Host registers `open_audit_log` (`ctx.alloc_handle("audit:1")`) and `archive_job_handle` (borrows `log` and calls `ctx.close_handle_unit(job)`).
  2. Before stepping (`last_tag == None`, `has_startup == true`), host allocates `Handle#1` (`"job:A"`) and `Handle#2` (`"job:B"`) and pushes both at `t_phys = 0`:
     - `has_startup && last_tag == None && t_phys == 0` clamps `g_floor = (0, 1)` (preserving `(0, 0)` for `startup`!).
     - `Handle#1` schedules at `(0, 1)`; `Handle#2` defers by `min_spacing: 10` to `(10, 0)`.
  3. Host steps tags `<= (5, 0)`:
     - Tag `(0, 0)` runs `init` (`1 / Handle`), minting `Handle#3` (`"audit:1"`) into persistent state `log`.
     - Tag `(0, 1)` runs `process` (`Handle / Handle`), closing `Handle#1` (`"job:A"`) while keeping `Handle#3` live in `log`.
     - `Handle#2` (`"job:B"`) remains queued in `Q_E` at future tag `(10, 0)`.
  4. Host invokes `sim.shutdown_and_finalize(ShutdownMode::ImmediateDrain, &mut host)`:
     - Seals ingress (`is_closed = true`),
     - Executes `teardown` (`triggers: (shutdown)`, `Handle / 1`) at `g_end = (0, 2)`, closing persistent state `Handle#3`,
     - Drains `((10, 0), "job_in", Handle#2)` via `EventQueue::drain_for_shutdown()` and closes `Handle#2` deterministically.
  5. Result: `ShutdownReport` records `shutdown_tag = (0, 2)`, `drained_events = 1`, `closed_handles = [1, 2, 3]`, `live_handles = []` (`0` leaks); a subsequent post-shutdown push of `Handle#4` returns `Ok(PushOutcome::Closed { returned: Handle#4 })`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unbound Host `extern proc` (`E-FFI-UNBOUND-EXTERN`), Erased Signature Mismatch (`E-FFI-SIG-MISMATCH`), and Built-in Shadowing (`E-FFI-BUILTIN-SHADOW`)
- **Invalid Input A (Unbound Custom `extern proc` at Bind Time, `missing_host.lam`)**:
  ```lam
  extern proc tx_packet(pkt: !Bytes) -> 1;

  proc send_empty(pkt: !Bytes) -> 1 {
    tx_packet(pkt);
  }
  ```
  Invoked via `validate_host_bindings(&artifact, &HostRegistry::empty())` (or `laminar run missing_host.lam --entry send_empty`).
- **Expected Structured Diagnostic A**:
  ```text
  FAIL [E-FFI-UNBOUND-EXTERN] missing_host.lam:1:1
    violation:  External procedure `tx_packet(!Bytes ; )` is not a built-in `LPVM_L` primitive and has no bound host callback in `HostRegistry`.
    repair:     (1) Register `tx_packet` in `HostRegistry` with erased signature `(!Bytes ; )` (e.g., `host.register_shared_bytes_to_unit("tx_packet", ...)` in Rust embedding); OR (2) replace `extern proc tx_packet` with a concrete `.lam` `proc tx_packet(pkt: !Bytes) -> 1 { ... }` definition
    blind_spot: Verifies presence and erased `(inputs ; outputs)` type agreement of host bindings before step 0, not internal host callback termination.
  ```
- **Invalid Input B (Erased Lens Residual Mismatch, `bad_lens_bind.lam`)**:
  `.lam` declares `extern proc crc32_buf(b: Buf / Buf) -> Int;` (lowered `ExternSig`: `(Buf ; Int, Buf)`), while Rust host registers a consuming callback `ExternSig::new("crc32_buf", vec![Buf], vec![Int])` omitting the residual `Buf` output.
- **Expected Structured Diagnostic B**:
  ```text
  FAIL [E-FFI-SIG-MISMATCH] bad_lens_bind.lam:1:1
    violation:  Host registration for `crc32_buf` has erased signature `(Buf ; Int)`, expected `(Buf ; Int, Buf)` matching `.lam` declaration `extern proc crc32_buf(b: Buf / Buf) -> Int;`.
    repair:     (1) Register a `Buf / Buf` lens callback (`host.register_buf_lens_to_int("crc32_buf", |_ctx, b: &mut HostBuf| ...)`) returning the residual `Buf`; OR (2) change the `.lam` header to consuming `extern proc crc32_buf(b: Buf) -> Int;` if `crc32_buf` destroys `b`
    blind_spot: Checks erased ground `PlainType` inputs and outputs; relational `ensures` postconditions rely on runtime assertion wrappers or embedder proof (`OQ-007-1`).
  ```
- **Invalid Input C (Attempting to Shadow Built-in `len_buf`)**:
  Host calls `host.register_raw(ExternSig::new("len_buf", vec![Buf], vec![Int, Buf]), ...)`.
- **Expected Structured Diagnostic C**:
  ```text
  FAIL [E-FFI-BUILTIN-SHADOW] host_registry:len_buf
    violation:  `HostRegistry` cannot register `"len_buf"`: `"len_buf"` is a built-in `LPVM_L` primitive whose `Oct_≠` transfer axioms (`n_0 == len(b_0) && len(b_1) == len(b_0)`) are hardcoded in `PrimRegistry`.
    repair:     Remove `"len_buf"` from `HostRegistry` to use the verified built-in implementation, or rename the custom host procedure (e.g., `host_len_buf`).
  ```

### NEG-02: Dynamic Host Callback Dropping or Aliasing a Linear `Buf` (`E-FFI-LINEAR-VIOLATION`)
- **Invalid Input A (Silent Rust Drop of Unfinalized Linear Input)**:
  `.lam` declares `extern proc discard_badly(b: Buf) -> 1;` (`ExternSig: (Buf ; )`). A raw dynamic callback `|_ctx, _args| Ok(vec![])` drops `RtVal::Buf { id: 1, .. }` without calling `ctx.consume_buf` or `ctx.freeze_buf`.
- **Expected Runtime Boundary Diagnostic A**:
  ```text
  FAIL [E-FFI-LINEAR-VIOLATION] leaky_host.lam:4:3
    violation:  Host callback `discard_badly` violated the Host Call Linear Ledger Equation (`set(L_out) == (set(L_in) \ F_call) ∪ M_call`): input capability `(Buf, #1) ∈ L_in` was neither returned in `L_out` (`∅`) nor finalized in `F_call` (`∅`).
    repair:     (1) Finalize owned linear inputs explicitly via `ctx.consume_buf(b)` or `ctx.freeze_buf(b)` inside `discard_badly`; OR (2) change the signature to `b: Buf / Buf` and use `register_buf_lens_*` so `&mut HostBuf` threads `(Buf, #1)` automatically
    blind_spot: Enforces exact linear capability conservation across FFI boundaries; cannot prevent a host callback from copying unrestricted scalar bytes to external logs.
  ```
- **Invalid Input B (Duplicating One `Buf` ID Across Two Linear Outputs)**:
  `.lam` declares `extern proc dup_badly(b: Buf) -> Buf * Buf;` (`ExternSig: (Buf ; Buf * Buf)`). A raw dynamic callback clones `args[0]` into `Ok(vec![RtVal::Pair(Box::new(b.clone()), Box::new(b))])`.
- **Expected Runtime Boundary Diagnostic B**:
  ```text
  FAIL [E-FFI-LINEAR-VIOLATION] alias_host.lam:4:14
    violation:  Host callback `dup_badly` violated `(Ledger-2: Unit Multiplicity)`: capability `(Buf, #1)` appears 2 times in `L_out` (`Buf * Buf`), creating an illegal mutable linear alias (`T02`).
    repair:     Allocate a fresh buffer for the second component via `let b2 = ctx.alloc_buf(data_copy);` so `L_out` contains two distinct tracked IDs `{(Buf, #1), (Buf, #2)}`.
  ```

### NEG-03: Reaction Scheduling a `physical action` (`E-REACTOR-PHYSICAL-SCHEDULE`) & Host Pushing a `logical action` (`E-FFI-INVALID-INGRESS`)
- **Invalid Input A (`bad_phys_sched.lam`)**:
  ```lam
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor BadLoopback {
    physical action rx_pkt : Buf [min_delay: 1, policy: Defer, capacity: 8];

    reaction bounce stateless (
      triggers: (pkt : rx_pkt),
      actions:  (rx_pkt : ActCap(Buf))
    ) -> 1 {
      schedule(~rx_pkt, 1, pkt);
    }
  }
  ```
- **Expected CLI Output A (`laminar check bad_phys_sched.lam`, exit code `1`)**:
  ```text
  FAIL [E-REACTOR-PHYSICAL-SCHEDULE] bad_phys_sched.lam:8:16
    violation:  Reaction `BadLoopback.bounce` binds `rx_pkt : ActCap(Buf)`, but `rx_pkt` is declared as a `physical action` (`ActionOrigin::Physical`). Physical actions belong to `A_P` and may only be pushed from the host boundary via `try_push_physical` and observed in `triggers`.
    repair:     (1) Change `physical action rx_pkt` to `logical action rx_pkt : Buf [min_delay: 1, policy: Defer];` if `rx_pkt` is scheduled internally; OR (2) keep `physical action rx_pkt` for host ingress and declare a separate `logical action retry_pkt : Buf [min_delay: 1, policy: Defer];` for intra-reactor `schedule(~retry_pkt, ...)`
    blind_spot: Separates external bounded ingress (`A_P`) from internal logical scheduling (`A_L`); does not bound Zeno microstep loops on zero-delay logical actions (`T03`).
  ```
- **Invalid Input B (Host `try_push_physical` Targeting a `logical action`)**:
  Host calls `sim.try_push_physical("retry_pkt", 10, buf_val)` where `retry_pkt` is a `logical action`.
- **Expected Boundary Rejection B**:
  Returns `Err(IngressError { code: "E-FFI-INVALID-INGRESS", kind: LogicalActionNotPushable { action: "retry_pkt" }, returned: buf_val })`, returning `buf_val` unconsumed and leaving `Q_E` unmodified.

### NEG-04: Invalid Action `capacity` (`E-REACTOR-INVALID-CAPACITY`) & Lossy `Drop` Policy on Linear Physical Action (`E-REACTOR-LINEAR-DROP-POLICY`)
- **Invalid Input A (`bad_capacity.lam`)**:
  ```lam
  reactor BadQueues {
    physical action rx_zero : Int [capacity: 0];
    logical action  tick    : Int [min_delay: 1, capacity: 16];

    reaction r1 stateless (triggers: (x : rx_zero)) -> 1 {}
    reaction r2 stateless (triggers: (y : tick)) -> 1 {}
  }
  ```
- **Expected CLI Output A (`laminar check bad_capacity.lam`, exit code `1`)**:
  ```text
  FAIL [E-REACTOR-INVALID-CAPACITY] bad_capacity.lam:2:3
    violation:  Physical action `BadQueues.rx_zero` declares `capacity: 0`; bounded physical ingress queues require `capacity >= 1` so external events can be accepted.
    repair:     Set a positive capacity such as `[capacity: 64]` on `rx_zero`, or omit `capacity` to use the default (`64`)

  FAIL [E-REACTOR-INVALID-CAPACITY] bad_capacity.lam:3:3
    violation:  Logical action `BadQueues.tick` declares `capacity: 16`; `capacity` is valid only on `physical action` declarations (`logical action` queues are governed by deterministic tag progression rather than external ingress buffers).
    repair:     (1) Remove `capacity: 16` from `logical action tick`; OR (2) change `logical action tick` to `physical action tick` if driven asynchronously from the host
  ```
- **Invalid Input B (`bad_phys_drop.lam`)**:
  ```lam
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor LeakyNic {
    physical action rx_pkt : Buf [min_spacing: 5, policy: Drop, capacity: 16];

    reaction drain stateless (triggers: (pkt : rx_pkt)) -> 1 {
      let _ = checksum_and_free(pkt);
    }
  }
  ```
- **Expected CLI Output B (`laminar check bad_phys_drop.lam`, exit code `1`)**:
  ```text
  FAIL [E-REACTOR-LINEAR-DROP-POLICY] bad_phys_drop.lam:4:3
    violation:  Action `LeakyNic.rx_pkt` carries linear payload `Buf` (`¬Unrestricted(Buf)`) with spacing policy `Drop`. Policies `Drop` and `Replace` discard or overwrite events on spacing collisions, leaking linear resources.
    repair:     (1) Change `policy: Drop` to `policy: Defer` (backpressure at `capacity: 16` will still return excess `Buf` payloads losslessly via `PushOutcome::Full`); OR (2) change payload type `Buf` to an `Unrestricted` type such as `!Bytes`
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-007-1 (Dynamic Postcondition Enforcement for Trusted `extern proc` `ensures` Clauses)**:
  When a `.lam` declaration attaches `requires` and `ensures` relational contracts to an `extern proc` (e.g., `extern proc read_header_len(b: Buf / Buf) -> Int ensures 0 <= result && result <= len(post(b));`), Stage 4 (`crates/laminar-verify/`) proves the caller's `requires` obligation statically in `Oct_≠` and *assumes* the callee's `ensures` formula (`BUG-003`, `crates/laminar-pipeline/src/bridge.rs`). Because evaluating $O(k)$ concrete `RelAtom` comparisons over `i64` scalars and `.len()` container measures at the `HostCallCtx` return boundary costs nanoseconds, `eval_proc_with_host` should check resolved `ensures` atoms dynamically on every host return (aborting with `EvalError::HostContractViolation` / `E-FFI-CONTRACT-VIOLATION` if a buggy Rust callback falsifies its declared `Oct_≠` postcondition), turning trusted host axioms into runtime-monitored contracts with zero `unsafe` code.
- **Open Question OQ-007-2 (Thread-Safe OS MPSC Ingress Staging Ahead of Single-Owner `ReactorSim`)**:
  `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`) is intentionally a single-threaded deterministic state machine (`&mut self`). When OS background threads (socket readers, timer threads, or signal handlers in `std::thread`) push physical events concurrently, a thin `#![forbid(unsafe_code)]` `std::sync::mpsc::sync_channel` ingress handle (`PhysicalIngressSender<T>`) bounded by `cap_eff(p)` can stage `(t_phys, payload)` arrivals from worker threads into the `ReactorSim` driver loop without locks inside `EventQueue` and while recording deterministic replay logs of every stamped tag.
- **Open Question OQ-007-3 (Process/WASI Isolation for Non-Rust Native Code)**:
  Because `DEC-007` forbids `unsafe` across all workspace crates, linking raw C libraries (`extern "C"`) in-process is intentionally out of scope. If Laminar applications later need third-party C codecs or kernel drivers not written in safe Rust, isolating them behind a serialized capability pipe or WASI sandbox outside the Laminar workspace preserves both `#![forbid(unsafe_code)]` and `LPVM_L` linear memory safety.
- **Blind Spots**:
  1. **Host Side-Channel Copying of Unrestricted Bytes**: Layer-1 capability handles and Layer-2 ledger checks guarantee single-consumer ownership of `Buf`, `Handle`, and `ClosedReceipt` IDs, **not** information-flow confidentiality if a host callback copies integer words out of `HostBuf::as_slice()` into external global state.
  2. **Non-Termination or Blocking Inside Host Callbacks**: `LPVM_L`'s `step_budget` bounds Horn goal evaluations and recursive calls across `.lam` procedures, **not** wall-clock blocking or infinite loops inside an external Rust closure invoked for a single `extern proc` goal.
  3. **Wall-Clock Feasibility & Arrival Nondeterminism**: Monotonic tag clamping guarantees strict superdense logical ordering (`g_0 < g_1 < ...`) regardless of host clock skew, **but** determinism holds *modulo the stamped ingress trace* (`(action, g_scheduled, payload)`), and static verification does not prove physical deadline feasibility (WCET).
  4. **Explicit `HostPurity::Pure` Misclassification by Embedder**: Defaulting custom `extern proc` bindings to `HostPurity::EffectRoot` prevents silent Stage-4 DCE erasure of host I/O; however, if an embedder explicitly overrides an effectful host callback to `HostPurity::Pure`, Stage-4 DCE is permitted by specification to erase calls whose outputs are unused.
