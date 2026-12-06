# Specification 008: Runtime-Monitored Foreign Postconditions at the Safe-Rust Host Boundary

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`), `specs/004-surface-and-pipeline.md` (Blind Spot 3), and `specs/007-host-ffi.md` (`OQ-007-1`) expose an explicit verification boundary around non-builtin `extern proc` declarations:

1. **Trusted Axioms vs. Unchecked Foreign Implementations**: Following the `BUG-003` fix (`BUGS.md`, `crates/laminar-pipeline/src/bridge.rs`), `.lam` `extern proc` declarations accept relational `requires` and `ensures` contracts (`specs/003-horn-verification.md` §1.1), and Stage 4 (`Oct_≠` in `crates/laminar-verify/src/verifier.rs`) uses `PrimSpec::requires` to verify `.lam` callers statically (`E-VERIFY-PRECOND-UNMET`) while assuming `PrimSpec::ensures` axiomatically at every call return (`apply_prim_post`).
2. **Erased Safety Assertions Downstream (`LPVM_L` Stage 4.2)**: Once `Oct_≠` discharges downstream `assert_cmp` goals, array/buffer bounds (`get_buf`, `set_buf`, `get_byte`), non-zero divisors (`div_int`), and container reactor `invariant`s using an `extern proc`'s `ensures` atoms, Stage 4 **erases** `assert_cmp` to zero instructions (`specs/003-horn-verification.md` §3).
3. **Affine/Value-Space Gap at the Host Boundary**: While `specs/007-host-ffi.md`'s Layer-1 capability handles (`HostBuf`, `HostHandle`, `OwnedBuf`, `OwnedHandle`, `OwnedReceipt`) and Layer-2 `HostCallCtx::verify_ledger` check (`E-FFI-LINEAR-VIOLATION`) guarantee exact single-consumer linear resource conservation across `#![forbid(unsafe_code)]` Rust callbacks, neither Layer 1 nor Layer 2 verifies *relational integer or container-measure postconditions* (`0 <= result <= 65535`, `len(result) <= len(b) + 8`, or `len(post(b)) == len(b) + result`). A buggy Rust callback can therefore return `-1` or mutate a `Buf` inconsistently with its return length, invalidating Stage-4 `Oct_≠` assumptions and corrupting assertion-erased downstream `LPVM_L` execution.

This specification discharges **`OQ-007-1`** (`specs/007-host-ffi.md`) and **Blind Spot 3** (`specs/004-surface-and-pipeline.md`) by defining:

1. **Layer 3 of Laminar's Safe-Rust Host Boundary (Contract Monitoring with Blame Attribution)**: Adapting higher-order contract monitoring (*Findler & Felleisen, "Contracts for Higher-Order Functions", ICFP 2002*) to Laminar's first-order linear/relational Horn boundary (`ContractCheckMode`, `ContractBlame`), dynamically enforcing every non-builtin `extern proc`'s `ensures` postconditions at `invoke_host_checked` return (`E-FFI-CONTRACT-VIOLATION`) and optionally checking caller `requires` when Stage 4 static verification is bypassed (`CompileOptions::without_horn_verify()`).
2. **Zero Header-Syntax or Core-IR Changes & Canonical `in_i` / `out_j` Contract Lowering**: Preserving existing `.lam` `extern proc` `requires` / `ensures` syntax (`specs/004-surface-and-pipeline.md` §3.1, §3.3) and 2-variable `Oct_≠` `LinTerm` / `RelAtom` decidability (`crates/laminar-core/src/lpvm.rs`), persisting canonical `in_i` / `out_j` contracts in `CompiledArtifact::extern_contracts` via `resolve_contracts_for_extern` (`crates/laminar-pipeline/src/bridge.rs`), and wiring them automatically into `run_proc_with_host` and `ReactorSim`.
3. **Zero-Copy Pre-Call Snapshot (`PreCallSnapshot`)**: Capturing input scalars and container measures (`len`, `depth`) in `O(m)` time with **zero heap buffer copies** prior to moving `args` into `host.invoke`, eliminating the in-place `&mut HostBuf` mutation and `consume_buf`/`freeze_buf` erasure hazard.
4. **Exact Mathematical `ℤ` Semantics (`i128` Widening), Strict Check Precedence, and Structured Diagnostics**: Defining `i128` evaluation of `PosTerm`, `LinTerm`, and `RelAtom` to match `OctDomain` (`crates/laminar-verify/src/octagon.rs`) over mathematical `ℤ`, fixing strict boundary ordering (Input Type -> `PreCallSnapshot` -> Optional Entry `requires` -> `host.invoke` / `HostTrap` -> Output Type -> Layer-2 Ledger -> Layer-3 Postcondition), and integrating `ReactorSim` and `laminar run` exit-code-`1` diagnostics (`Text` and `JsonLines`).

---

## Formalism & Design

### 1. Three-Layer Safe-Rust Host Boundary & Blame Discipline (`#![forbid(unsafe_code)]`)

Extending `specs/007-host-ffi.md` §1.1, every non-builtin `extern proc` invocation inside `#![forbid(unsafe_code)]` Rust executes across a **three-layer capability and contract boundary**:

| Boundary Layer | Enforced Invariant | Enforcement Mechanism | Blame / Error Code |
| :--- | :--- | :--- | :--- |
| **Layer 1** (`specs/007-host-ffi.md` §2.2) | No capability ID forgery or Rust-side aliasing of `Buf` / `Handle` / `ClosedReceipt` | Non-`Clone`, private-ID safe-Rust tokens (`HostBuf`, `HostHandle`, `OwnedBuf`, `OwnedHandle`, `OwnedReceipt`) | Rust compile-time borrow/move error |
| **Layer 2** (`specs/007-host-ffi.md` §2.3) | Exact single-consumer linear ledger conservation `(Ledger-1)`–`(Ledger-3)` (catches silent `Drop`, aliased returns, resurrection, forgery) | `HostCallCtx::verify_ledger(&out_vals)` inside `invoke_host_checked` | Host callback (`E-FFI-LINEAR-VIOLATION`) |
| **Layer 3** *(This specification)* | Relational Horn contracts (`requires` preconditions & `ensures` postconditions over `in_i`, `out_j`, `len`, `depth`) | Static `Oct_≠` (Stage 4) for `.lam` callers + dynamic `O(\|\text{ensures}\|)` monitor at `invoke_host_checked` (plus optional unverified entry check) | Caller (`E-VERIFY-PRECOND-UNMET` statically or `ContractBlame::Caller`) vs. Host (`E-FFI-CONTRACT-VIOLATION` / `ContractBlame::Host`) |

#### 1.1 Blame Separation (`ContractBlame` & `ContractCheckMode`)
Following Findler & Felleisen (*ICFP* 2002), a boundary contract splits responsibility asymmetrically between the **caller** (obligation on inputs before crossing into foreign code) and the **host callee** (obligation on outputs/post-state upon returning into `.lam`):

```rust
/// Identifies which side of the safe-Rust FFI boundary falsified a relational contract
/// (Findler & Felleisen, ICFP 2002).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractBlame {
    /// Host callback returned outputs/post-measures violating an `ensures` atom.
    Host,
    /// Unverified caller supplied inputs violating a `requires` atom before host entry.
    Caller,
}

/// Runtime contract-monitoring policy for `invoke_host_checked` and `CompiledArtifact`.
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
```

- **Default Policy Selection**:
  - When `CompiledArtifact` is produced with `verify_horn == true` (`CompileOptions::new()`), its default runtime mode is `ContractCheckMode::EnsuresOnly`: verified `.lam` call sites incur **zero** runtime `requires` checks while every host return is dynamically monitored against `ensures`.
  - When `CompiledArtifact` is produced with `CompileOptions::without_horn_verify()` (`verify_horn == false`), its default runtime mode upgrades automatically to `ContractCheckMode::RequiresAndEnsures` so skipping Stage 4 never silently lets out-of-range inputs enter a foreign callback that relies on its declared `requires`.
  - Direct `laminar-lpvm` embedders bypassing `laminar-pipeline` may explicitly configure `HostRegistry::with_contract_mode(ContractCheckMode)` (defaulting to `EnsuresOnly` when contracts are attached directly, or `RequiresAndEnsures` when wrapping untrusted callers).

#### 1.2 Pipeline Integration & Interaction with Stage-4 Neededness DCE
With Layer 3 active, the pipeline of `specs/007-host-ffi.md` §1.2 carries canonicalized `extern proc` contracts seamlessly from Stage 3 into Stage 6:

```text
  [Stage 1–3: Parse, Link, FlowCheck, ReactorVerify, LowerToLpvm]
         │  (LpvmModule, Vec<ExternSig>, extern_contracts: BTreeMap<String, ProcContracts>)
         ▼
  [Stage 4:   HornVerify (Oct_≠) & 2-Phase Neededness DCE]   (when verify_horn == true)
         │    • Proves caller `requires` -> E-VERIFY-PRECOND-UNMET
         │    • Assumes `ensures` in `apply_prim_post`, erases `assert_cmp`
         ▼
  [Stage 5:   TranslationValidateLpvm (verify_module)]       ──► E-LPVM-*
         │  (CompiledArtifact { ..., extern_contracts, default_contract_mode })
         ▼
  [Stage 5.5: BindHostRegistry (validate_host_bindings)]     ──► E-FFI-{BUILTIN-SHADOW,
         │                                                              UNBOUND-EXTERN,
         │                                                              SIG-MISMATCH}
         ▼
  [Stage 6:   Eval/Run & ReactorSim with Layer 1–3 Checks]   ──► E-FFI-{TYPE-MISMATCH,
                                                                        LINEAR-VIOLATION,
                                                                        CONTRACT-VIOLATION,
                                                                        INVALID-INGRESS}
```

*(Note on `HostPurity::Pure` / `PureObserver`)*: Because non-builtin `extern proc` declarations default to `HostPurity::EffectRoot` (`Extern-Effect-Default`), reachable host calls are preserved through Stage-4 DCE and monitored at Stage 6. If an embedder explicitly opts an `extern proc` into `HostPurity::Pure` or `PureObserver` and Stage 4 erases a dead call site, no runtime invocation occurs at Stage 6 for that elided site.

---

### 2. Zero Header-Syntax Changes, `CompiledArtifact::extern_contracts`, and Canonical Lowering

#### 2.1 Existing `.lam` `extern proc` Contract Surface & Canonical Register Lowering
No new keywords, contract directives, or `extern proc` header syntax are added to `.lam`. `.lam` already supports leading and trailing `requires` and `ensures` clauses on `extern proc` declarations (`crates/laminar-syntax/src/parser.rs`, `specs/004-surface-and-pipeline.md` §3.1 & §3.3), and cross-module linking already enforces positional α-equivalence across `requires` and `ensures` (`E-IMPORT-EXTERN-MISMATCH` in `crates/laminar-syntax/src/loader.rs`, `specs/005-module-imports.md` §4.3).

For any plain-returning `extern proc f(p₁ : P₁, ..., pₖ : Pₖ) -> R` lowered via `lower_proc_signature` (`crates/laminar-core/src/lpvm.rs`) to `(inputs: [A₀, ..., A_{m-1}], outputs: [B₀, ..., B_{n-1}])`, `resolve_contracts_for_extern` (`crates/laminar-pipeline/src/bridge.rs`) maps every surface contract identifier onto canonical positional IR register names `in_0, ..., in_{m-1}` and `out_0, ..., out_{n-1}`:

1. **Input Parameters (`in_0 .. in_{m-1}`)**:
   Iterating `p₁, ..., pₖ` in parameter order, each parameter `pᵢ` whose `as_flow().before` is not unit-erased (`!A.is_unit_erased()`) allocates `in_{c}` (`c` starting from `0`), binding both `pᵢ` and `{pᵢ}_0` to `"in_{c}"`.
2. **Return Output (`out_0`)**:
   If `!R.is_unit_erased()`, reserved surface keyword `"result"` binds unconditionally to `"out_0"` (`out_cursor = 1`), and internal IR fallback aliases (`"ret"`, `"out"`, `"out_0"`) bind via `or_insert` *after* declared parameter names so an `extern proc` parameter literally named `out` or `ret` is never shadowed; otherwise `R == 1` is erased and `out_cursor = 0`. *(Returned-lens `extern proc` headers `-> A / B` are already rejected statically with `E-PIPELINE-LENS-EXTERN-UNSUPPORTED` in `crates/laminar-pipeline/src/pipeline.rs`.)*
3. **Flow-Lens Residual Outputs (`out_{out_cursor} .. out_{n-1}`)**:
   Iterating `p₁, ..., pₖ` in parameter order, each flow-lens parameter `pᵢ : Uᵢ / Uᵢ'` with `!Uᵢ'.is_unit_erased()` binds `post(pᵢ)` (lowered by `crates/laminar-syntax/src/parser.rs` to `"{pᵢ}_out"`), `"{pᵢ}_out_0"`, and `"{pᵢ}_1"` to `"out_{out_cursor}"` (`out_cursor += 1`).

*(Canonical Style Note)*: Because `crates/laminar-syntax/src/loader.rs` (`alpha_normalize_atoms`) normalizes `{p.name}` and `{p.name}_out` (`post(p)`) across multi-file declarations, `.lam` `extern proc` contracts canonically write `p`, `result`, and `post(p)` rather than internal SSA suffixes `p_1`.

#### 2.2 Preserving Exact Two-Variable `Oct_≠` `LinTerm` Invariants
In `crates/laminar-core/src/lpvm.rs`, every `RelAtom { op, lhs: LinTerm, rhs: LinTerm }` is constructed over `LinTerm ∈ { Base(PosTerm), VarOffset { reg, offset: i64 }, MeasureOffset { measure, reg, offset: i64 } }`. Keeping `LinTerm` strictly unary-plus-constant guarantees by syntax that **every** `RelAtom` across `requires`, `ensures`, and reactor `invariant` normalizes via `OctDomain::normalize_lin_term` (`crates/laminar-verify/src/octagon.rs`) into a 2-variable difference constraint `(±v₁ - v₂ ⊘ k)` decidable in `Oct_≠` with zero polyhedral blowup:
- Scalar range postconditions: `0 <= result && result <= 65535` (`Const(0) <= Var(out_0) && Var(out_0) <= Const(65535)`).
- Consuming/freezing container postconditions: `1 <= len(result) && len(result) <= len(b) + 8` (`Measure(len, out_0) <= MeasureOffset(len, in_0, 8)`).
- In-place `Buf / Buf` flow-lens growth postconditions: exact constant growth `len(post(b)) == len(b) + 4` (`Measure(len, out_1) == MeasureOffset(len, in_0, 4)`) or bounded variable-length growth `len(b) + 1 <= len(post(b)) && len(post(b)) <= len(b) + 10` (`POS-02`, `NEG-02`). *(Three-variable symbolic sums such as `len(post(b)) == len(b) + result` remain intentionally outside 2-variable `RelAtom`; see `OQ-008-4`.)*

#### 2.3 Wiring `CompiledArtifact`, `HostRegistry`, and Runtime Entry Points
1. **`CompiledArtifact` (`crates/laminar-pipeline/src/pipeline.rs`)**:
   Add two fields populated unconditionally during Stage 3 (`compile_and_verify`), even when `opts.verify_horn == false`:
   ```rust
   pub extern_contracts: BTreeMap<String, ProcContracts>,
   pub verify_horn: bool,
   ```
   - For every non-builtin `ext ∈ unit.flow.externs` (`!is_builtin_prim(&ext.name) && !is_intrinsic_flow_extern(ext)`) that has a non-empty entry in `unit.proc_contracts` (either `requires` or `ensures`), Stage 3 runs `resolve_contracts_for_extern` and stores the canonical `in_i` / `out_j` `ProcContracts` into `extern_contracts`.
   - **Static Well-Formedness Validation (`Stage 3`)**: Prior to Stage 4/5, `compile_and_verify` verifies that every `extern proc` contract term references valid positional registers (`in_i` with `i < m` in `requires`; `in_i` or `out_j` with `i < m`, `j < n` in `ensures`; `Requires` referencing any `out_j` is rejected statically with a structured contract diagnostic), that bare `Var("in_i"|"out_j")` refers to `Int` or `Bool`, and that `Measure("len", ...)` / `Measure("depth", ...)` targets a resource/shared-bytes type carrying that measure (`Buf`, `!Bytes`, `List(...)` for `len`; `Zip*` for `depth`).
2. **`HostRegistry` & Evaluators (`crates/laminar-lpvm/src/host.rs` & `crates/laminar-lpvm/src/eval.rs`)**:
   - `HostRegistry` gains:
     - `pub fn attach_contracts(&mut self, contracts: &BTreeMap<String, ProcContracts>)` (attaching canonical `in_i` / `out_j` contracts directly onto the registry for raw `eval_proc_with_host` embedders without changing any `register_*` closure signature);
     - `pub fn with_contract_mode(mut self, mode: ContractCheckMode) -> Self` and `pub fn set_contract_mode(&mut self, mode: ContractCheckMode)`.
   - `crates/laminar-lpvm/src/eval.rs` provides `eval_proc_with_host_contracts` and `eval_proc_in_state_with_contracts` taking `(contracts: &BTreeMap<String, ProcContracts>, mode: ContractCheckMode)` while preserving existing `eval_proc_with_host` / `eval_proc_in_state` signatures (which read contracts attached via `host.attach_contracts(...)`, if any).
   - `crates/laminar-pipeline/src/runtime.rs` wires `&artifact.extern_contracts` and `if artifact.verify_horn { EnsuresOnly } else { RequiresAndEnsures }` automatically into:
     - `run_proc_with_host` (plus `run_proc_with_host_mode` for explicit `ContractCheckMode` override), and
     - `ReactorSim` (`step_next`, `run_until_quiescent`, `run_timed_with_host`, `shutdown_and_finalize`, and `run_lifecycle_reaction` for `startup`/`shutdown` reactions).

---

### 3. Zero-Copy Pre-Call Measure & Scalar Snapshot (`PreCallSnapshot`)

#### 3.1 The In-Place Mutation and Consumption Hazard
In `invoke_host_checked` (`crates/laminar-lpvm/src/host.rs`), `args: Vec<RtVal>` is moved **by value** into `host.invoke(extern_name, &mut ctx, args)`. Inside the host callback:
- For a `Buf / Buf` flow lens (`&mut HostBuf<'_>`), `host.invoke` mutates `data: Vec<i64>` in place while keeping the same `id` (`T02`). Upon return, `out_vals[k]` holds the **post-call** buffer length, while the pre-call length of `in_i` has been overwritten.
- For an owned linear input (`Buf -> !Bytes` or `Buf -> Int`), `host.invoke` consumes `OwnedBuf` via `ctx.freeze_buf(b)` or `ctx.consume_buf(b)`, destroying `args[i]` entirely before return.

Consequently, a postcondition referencing input scalars (`result >= x`) or pre-call measures (`len(result) <= len(b) + 8`, `len(post(b)) == len(b) + result`) **cannot** inspect `args` after `host.invoke` returns, yet **must never** clone `Vec<i64>` heap payloads (`DEC-007` zero-copy discipline).

#### 3.2 `PreCallSnapshot` Structure and `O(m)` Zero-Clone Extraction
Define a shared value-inspection helper and snapshot record in `crates/laminar-lpvm/src/host.rs`:

```rust
/// Extracted scalar value and structural measures of a single `RtVal` (`O(1)` for scalars,
/// `Buf`, `!Bytes`, and `List`; `O(depth)` for `ZipVal`; zero heap buffer clones).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ValMeasures {
    /// `Int(n)` -> `Some(n)`, `Bool(b)` -> `Some(i64::from(b))`, else `None`.
    pub scalar: Option<i64>,
    /// `Buf { data, .. }`, `Shared(Bytes(data))`, `Bytes(data)`, or `List(xs)` length.
    pub len: Option<i64>,
    /// `Zipper(z)` inductive focus depth (`0` at `ZipVal::Here`, `1 + depth(rest)` at `Next`).
    pub depth: Option<i64>,
}

/// Pre-call input snapshot captured immediately before moving `args` into `host.invoke`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PreCallSnapshot {
    pub args: Vec<ValMeasures>,
}
```

Given any `&RtVal`:

```text
extract_val_measures(v : &RtVal) -> ValMeasures:
  Int(n)                         => { scalar: Some(n),          len: None,                      depth: None }
  Bool(b)                        => { scalar: Some(i64::from(b)), len: None,                    depth: None }
  Buf { data, .. }               => { scalar: None,             len: Some(len_i64(data.len())), depth: None }
  Bytes(data)                    => { scalar: None,             len: Some(len_i64(data.len())), depth: None }
  Shared(inner) if inner is Bytes(data)
                                 => { scalar: None,             len: Some(len_i64(data.len())), depth: None }
  List(xs)                       => { scalar: None,             len: Some(len_i64(xs.len())),   depth: None }
  Zipper(z)                      => { scalar: None,             len: None,                      depth: Some(zip_depth(z)) }
  Pair | Inl | Inr | Handle | Receipt | other Shared
                                 => { scalar: None,             len: None,                      depth: None }
```

where `len_i64(n: usize) = i64::try_from(n).unwrap_or(i64::MAX)` (exact for all `Vec`s allocatable on 64-bit Rust since `isize::MAX == i64::MAX as isize`) and:
```text
zip_depth(ZipVal::Here { .. })         = 0
zip_depth(ZipVal::Next { rest, .. })   = 1 + zip_depth(rest)
```
- **Complexity & Allocation Proof**: `PreCallSnapshot::capture(args)` performs **zero** clones of `Vec<i64>`, `String`, or `RtVal` elements, allocating only a flat `Vec<ValMeasures>` of length `m` (`24..32` bytes per input argument, or stack-only `Small` array for typical small arities), and executes in `O(m)` time (plus `O(depth)` when a `ZipVal` input appears).

---

### 4. Exact Mathematical `ℤ` Semantics (`i128` Widening), Failure Precedence, and CLI / `ReactorSim` Integration

#### 4.1 Total `i128` Contract Evaluation (`⟦·⟧`)
In Stage 4 (`crates/laminar-verify/src/octagon.rs`), `OctDomain` represents all difference-bound matrix entries and offsets in `i128` so arithmetic over mathematical integers `ℤ` never wraps at `i64` boundaries (`i64::MAX + 1`). To keep Stage-6 monitoring 100% sound and consistent with Stage-4 `Oct_≠` proofs without integer overflow panics or wrap-around aliasing, Stage 6 evaluates `PosTerm`, `LinTerm`, and `RelAtom` in **`i128`**:

For `(pre: &PreCallSnapshot, out_vals: &[RtVal])`:
1. **Register Lookup Helper (`lookup_measures(reg)`)**:
   - If `reg == "in_{i}"` and `i < pre.args.len()`: return `pre.args[i]`.
   - If `reg == "out_{j}"` and `j < out_vals.len()`: return `extract_val_measures(&out_vals[j])`.
   - Else return `Err(EvalError::TypeMismatch { .. })` *(unreachable for Stage-3 validated contracts)*.
2. **Term Evaluation (`⟦·⟧ -> Result<i128, EvalError>`)**:
   ```text
   ⟦PosTerm::Const(c)⟧                    = Ok(i128::from(c))
   ⟦PosTerm::Var(r)⟧                      = lookup_measures(r)?.scalar.map(i128::from)
   ⟦PosTerm::Measure { measure: "len",   reg }⟧ = lookup_measures(reg)?.len.map(i128::from)
   ⟦PosTerm::Measure { measure: "depth", reg }⟧ = lookup_measures(reg)?.depth.map(i128::from)

   ⟦LinTerm::Base(p)⟧                     = ⟦p⟧
   ⟦LinTerm::VarOffset { reg, offset }⟧   = ⟦PosTerm::Var(reg)⟧ + i128::from(offset)
   ⟦LinTerm::MeasureOffset { measure, reg, offset }⟧
                                          = ⟦PosTerm::Measure { measure, reg }⟧ + i128::from(offset)
   ```
   Notice that because each scalar/measure base and `offset` derive from `i64` values (`[-2^63, 2^63 - 1]`), every sum `i128::from(base) + i128::from(offset)` lies strictly within `[-2^64, 2^64 - 2] ⊂ [i128::MIN, i128::MAX]` and can **never** overflow or wrap.
3. **Comparison (`⟦RelAtom { op, lhs, rhs }⟧`)**:
   Compute `l = ⟦lhs⟧? : i128`, `r = ⟦rhs⟧? : i128`, and apply `eval_cmp_i128(op, l, r)` (`==`, `!=`, `<`, `<=`, `>`, `>=` over `i128`), which agrees identically with `OctDomain`'s `ℤ` semantics.

#### 4.2 Strict 7-Step Boundary Check Ordering in `invoke_host_checked`
Every non-builtin `extern proc` invocation in `invoke_host_checked` (`crates/laminar-lpvm/src/host.rs`) executes the following deterministic sequence:

1. **Step 1 — Input Arity & Ground Type Validation**:
   Verify `args.len() == sig.inputs.len()` (`EvalError::ArityMismatch`) and `∀i ∈ 0..m. val_matches_type(&args[i], &sig.inputs[i])` (`EvalError::HostTypeMismatch`).
2. **Step 2 — Pre-Call Measure & Capability Snapshot**:
   Capture `pre_snap = PreCallSnapshot::capture(&args)` (`0` clones) and compute `in_set = set(L_in)` for `HostCallCtx`.
3. **Step 3 — Entry Precondition Check (Only when `mode == ContractCheckMode::RequiresAndEnsures`)**:
   For each `req ∈ contracts.requires` in declaration order, evaluate `⟦req⟧(&pre_snap, &[])`:
   - If `false`, abort **before** invoking `host.invoke` with:
     ```rust
     EvalError::HostContractViolation {
         proc_name,
         extern_name,
         blame: ContractBlame::Caller,
         atom: req.clone(),
         lhs_val: l,
         rhs_val: r,
         witness: pre_snap.format_witness(),
     }
     ```
4. **Step 4 — Safe-Rust Host Callback Invocation (`host.invoke`)**:
   Move `args` into `(entry.handler)(&mut ctx, args)`. On `Err(HostTrap { message })`, abort immediately with `EvalError::HostTrap`.
5. **Step 5 — Output Arity & Ground Type Validation (`E-FFI-TYPE-MISMATCH`)**:
   Verify `out_vals.len() == sig.outputs.len()` and `∀j ∈ 0..n. val_matches_type(&out_vals[j], &sig.outputs[j])`; any failure aborts with `EvalError::HostTypeMismatch`.
6. **Step 6 — Layer-2 Host Call Linear Ledger Audit (`E-FFI-LINEAR-VIOLATION`)**:
   Execute `ctx.verify_ledger(&out_vals)`. Any `(Ledger-1)`–`(Ledger-3)` violation aborts with `EvalError::HostLinearityViolation`.
   *Precedence Invariant (Layer 2 before Layer 3)*: If a callback both leaks/aliases/forges a linear `Buf`/`Handle` *and* returns an out-of-contract scalar, Step 6 **must** fire `E-FFI-LINEAR-VIOLATION` before Step 7 inspects `out_vals`, because forged or aliased resources compromise single-consumer memory soundness and invalidate container measures.
7. **Step 7 — Layer-3 Postcondition Monitor (`E-FFI-CONTRACT-VIOLATION`)**:
   When `mode != ContractCheckMode::Disabled`, for each `ens ∈ contracts.ensures` in declaration order, evaluate `⟦ens⟧(&pre_snap, &out_vals)`:
   - On the first falsified `ens` (`false`), construct `witness` (recording every `in_i` scalar/measure and every `out_j` scalar/measure referenced or captured, in deterministic index order) and abort **before** binding `out_vals` into `frame.slots` with:
     ```rust
     EvalError::HostContractViolation {
         proc_name,
         extern_name,
         blame: ContractBlame::Host,
         atom: ens.clone(),
         lhs_val: l,
         rhs_val: r,
         witness,
     }
     ```

**Theorem (Monitored Host Boundary Soundness)**:
Suppose program `P` passes Stage 4 (`Oct_≠` verification + assertion erasure) and Stage 5 (`laminar_lpvm::verify_module`), and runs with `ContractCheckMode::EnsuresOnly` (or `RequiresAndEnsures`). Whenever every executed non-builtin `extern proc` call returns cleanly from Steps 1–7, its concrete runtime input/output scalars and measures (`in_i`, `out_j`, `len`, `depth`) satisfy every `ens ∈ contracts.ensures` in `ℤ`. Consequently, no downstream erased `assert_cmp`, `div_int`, `get_buf`, `set_buf`, `get_byte`, `unpack_cons`, or reactor `invariant` proof can ever be falsified by an invalid foreign return value without first trapping deterministically with `E-FFI-CONTRACT-VIOLATION`.

#### 4.3 Structured Diagnostics (`E-FFI-CONTRACT-VIOLATION`), `ReactorSim`, and `laminar run`
- **New Diagnostic Constant & `EvalError` Variant (`crates/laminar-lpvm/src/host.rs` & `crates/laminar-lpvm/src/eval.rs`)**:
  - `pub const E_FFI_CONTRACT_VIOLATION: &str = "E-FFI-CONTRACT-VIOLATION";`
  - `EvalError::HostContractViolation { proc_name, extern_name, blame, atom, lhs_val, rhs_val, witness }`
  - `EvalError::to_ffi_diagnostic(&self, span: Span) -> Option<Diagnostic>` renders:
    - When `blame == ContractBlame::Host`:
      - `location`: declaration span of `extern proc <extern_name>` (via `artifact.extern_spans.get(extern_name)`, falling back to `Span::synthetic`)
      - `violation`: names `extern_name`, calling procedure `proc_name`, the falsified canonical `RelAtom` (`atom`), observed `(lhs_val, rhs_val)` in `ℤ`, and concrete boundary `witness` values;
      - `repair`: two concrete actionable alternatives:
        1. Fix the registered Rust host callback for `extern_name` so its return values / buffer mutations satisfy `atom`;
        2. OR weaken/correct the `ensures` clause on `extern proc <extern_name>` in `.lam` and re-run `laminar verify` to re-check all callers under the weaker postcondition;
      - `blind_spot`: states that Layer-3 monitors verify `Oct_≠` integer and structural-measure (`len`, `depth`) contracts upon callback return, not functional payload semantics (e.g. CRC correctness) or external OS side effects committed before return.
    - When `blame == ContractBlame::Caller`:
      - `location`: calling procedure `proc_name` span (or `extern_name` span if invoked directly at top level);
      - `violation`: states that unverified caller `proc_name` violated `requires` clause `atom` before invoking `extern_name` (`lhs_val` vs. `rhs_val`, witness);
      - `repair`: (1) Compile and verify with `laminar verify` (`CompileOptions::new()`) so Stage 4 `Oct_≠` checks preconditions statically; OR (2) guard the call in `proc_name` (or fix the top-level arguments) to satisfy `atom`.
- **`ReactorSim` Propagation (`crates/laminar-pipeline/src/runtime.rs`)**:
  Inside `ReactorSim::execute_single_tag_inner`, `execute_shutdown_tag`, and `run_lifecycle_reaction`, `eval_proc_in_state_with_contracts` returns `Err(EvalError::HostContractViolation { .. })` directly as `Err(ReactorSimError::Eval { tag, source: EvalError::HostContractViolation { .. } })` **before** updating `self.state_slots`, `self.last_tag`, or `enqueue_scheduled_lists`, halting the simulation atomically at the offending superdense tag `tag`.
- **`laminar run` CLI Behavior (`crates/laminar-cli/src/lib.rs`)**:
  Whenever `run_proc_with_host` or `ReactorSim` returns an `EvalError` where `err.to_ffi_diagnostic(span)` returns `Some(diag)` (covering `E-FFI-TYPE-MISMATCH`, `E-FFI-LINEAR-VIOLATION`, and `E-FFI-CONTRACT-VIOLATION`), `laminar run` renders `diag` on `stdout` using `--diagnostics=text` or `--diagnostics=json` (`Diagnostic::format_block()` / `Diagnostic::to_json_line()` in `crates/laminar-core/src/diag.rs`) and exits with **exit code `1`** (consistent with `E-FFI-UNBOUND-EXTERN`), reserving exit code `2` strictly for CLI flag errors, missing files, and invalid UTF-8.

---

## Positive Examples

### POS-01: Bounded Scalar Decoder `read_u16_be` — Static `assert` Erasure + Runtime `ensures` Verification
- **Source (`decode_u16.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;

  extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
    requires 0 <= off && off + 2 <= len(pkt)
    ensures  0 <= result && result <= 65535;

  requires 0 <= off && off + 2 <= len(pkt)
  ensures  0 <= result && result <= 65535
  proc parse_port(pkt: !Bytes, off: Int) -> Int {
    let port = read_u16_be(pkt, off);
    assert 0 <= port;
    assert port <= 65535;
    port
  }
  ```
- **Compilation & Canonical Lowering (`Stage 3` & `Stage 4`)**:
  - `CompiledArtifact::extern_contracts["read_u16_be"]` stores:
    - `requires`: `[<=(0, in_1), <=(in_1 + 2, len(in_0))]`
    - `ensures`: `[<=(0, out_0), <=(out_0, 65535)]`
  - Stage 4 `Oct_≠` discharges `read_u16_be`'s `requires` from `parse_port`'s precondition, assumes `0 <= port_0 <= 65535`, discharges and erases `assert 0 <= port` and `assert port <= 65535`, and proves `parse_port`'s own `ensures`.
  - Final Stage-5 `LPVM_L`:
    ```text
    requires <=(0, off_0) ∧ <=(off_0 + 2, len(pkt_0))
    ensures  <=(0, out_0) ∧ <=(out_0, 65535)
    parse_port(pkt_0 : !Bytes, off_0 : Int ; out_0 : Int) <-
      read_u16_be(pkt_0, off_0 ; out_0 : Int).
    ```
- **Host Registration & Execution (`pkt = b"\x01\xbb"`, `off = 0`)**:
  - Safe-Rust host callback (`ExternSig::new("read_u16_be", vec![frozen_bytes_type(), PlainType::int()], vec![PlainType::int()])`) reads `(bytes[off] << 8) | bytes[off + 1]` and returns `Ok(vec![RtVal::Int(443)])`.
  - Under `ContractCheckMode::EnsuresOnly`:
    - Steps 1–2: types match; `PreCallSnapshot` records `in_0.len = Some(2), in_1.scalar = Some(0)`.
    - Step 3: skipped (`verify_horn == true` proved `requires` statically).
    - Steps 4–6: returns `[Int(443)]`, types match, `L_in = L_out = ∅`.
    - Step 7: `0 <= 443` (`true`) and `443 <= 65535` (`true`).
  - Result: `Ok(([RtVal::Int(443)], trace))` with exit code `0`.

### POS-02: In-Place `Buf / Buf` Payload Framer `append_varint` with Pre/Post `PreCallSnapshot` Measure Verification
- **Source (`varint_framer.lam`)**:
  ```lam
  extern proc append_varint(b: Buf / Buf, x: Int) -> Int
    requires 0 <= x
    ensures  1 <= result && result <= 10
          && len(b) + 1 <= len(post(b)) && len(post(b)) <= len(b) + 10;

  extern proc freeze_buf(b: Buf) -> !Bytes;

  requires 0 <= x
  ensures  len(result) >= len(b) + 1 && len(result) <= len(b) + 10
  proc frame_with_varint(b: Buf, x: Int) -> !Bytes {
    let written = append_varint(~b, x);
    assert 1 <= written;
    assert written <= 10;
    freeze_buf(b)
  }
  ```
- **Canonical Lowering & Stage-4 Projection**:
  - `ExternSig` is `(Buf, Int ; Int, Buf)` (`out_0` = returned `Int`, `out_1` = residual `Buf` from `post(b)`).
  - `CompiledArtifact::extern_contracts["append_varint"]` stores pure 2-variable `Oct_≠` atoms:
    - `requires`: `[<=(0, in_1)]`
    - `ensures`: `[<=(1, out_0), <=(out_0, 10), <=(len(in_0) + 1, len(out_1)), <=(len(out_1), len(in_0) + 10)]`
  - Stage 4 conjoins `1 <= written_0 <= 10` and `len(b_0) + 1 <= len(b_1) <= len(b_0) + 10` directly in `OctDomain`, erasing both `assert`s and proving `frame_with_varint`'s `ensures`.
- **Zero-Copy Execution (`b = RtVal::buf(1, vec![0xAA, 0xBB, 0xCC])`, `x = 300`)**:
  1. **Step 2 (`PreCallSnapshot`)**: Records `in_0 = { scalar: None, len: Some(3), depth: None }`, `in_1 = { scalar: Some(300), len: None, depth: None }` without cloning `vec![0xAA, 0xBB, 0xCC]`.
  2. **Step 4 (`&mut HostBuf<'_>`)**: Callback LEB128-encodes `300` (`[0xAC, 0x02]`) directly into `hb.as_mut_vec()`, mutating `Buf#1` in place to `[0xAA, 0xBB, 0xCC, 0xAC, 0x02]` (`len = 5`, `id = 1` preserved) and returning `2`.
  3. **Step 6 (Layer 2)**: `L_in = {(Buf, 1)}`, `F_call = ∅`, `M_call = ∅`, `L_out = {(Buf, 1)}` passes.
  4. **Step 7 (Layer 3)**: Evaluates `ensures` in `i128`:
     - `1 <= 2` (`true`), `2 <= 10` (`true`),
     - `⟦len(in_0) + 1⟧ = 3 + 1 = 4 <= 5 = ⟦len(out_1)⟧` (`true`) and `5 <= 3 + 10 = 13` (`true`).
  5. `freeze_buf` freezes `Buf#1` into `!Bytes` of length `5`; `trace.frozen_bufs == [1]`, `trace.live_bufs == []`.

### POS-03: Consuming/Freezing Foreign Adapter `compress_and_freeze` (`Buf -> !Bytes`)
- **Source (`compress_frame.lam`)**:
  ```lam
  extern proc compress_and_freeze(b: Buf) -> !Bytes
    requires 1 <= len(b)
    ensures  1 <= len(result) && len(result) <= len(b) + 8;

  requires 1 <= len(b)
  ensures  1 <= len(result) && len(result) <= len(b) + 8
  proc compress_packet(b: Buf) -> !Bytes {
    compress_and_freeze(b)
  }
  ```
- **Safe-Rust Callback & Boundary Verification (`b = RtVal::buf(1, vec![10, 10, 10, 10])`)**:
  - Host callback receives `OwnedBuf` (`id = 1`, `len = 4`), calls `let raw = ctx.consume_buf(b);` (or `ctx.freeze_buf` when preserving unmodified bytes), run-length compresses into `SharedBytes(vec![4, 10])` (`len = 2`), and returns `Ok(vec![sb.into_rtval()])`.
  - Even though `Buf#1` was consumed inside `host.invoke` and no longer exists on return, `PreCallSnapshot` preserved `in_0.len = Some(4)`.
  - Layer 2 verifies `L_in = {(Buf, 1)}`, `F_call = {(Buf, 1)}`, `M_call = ∅`, `L_out = ∅` (`(Ledger-1..3)` pass).
  - Layer 3 extracts `out_0.len = Some(2)` from `RtVal::Shared(Bytes(..))` and evaluates `1 <= 2` (`true`) and `2 <= 4 + 8` (`2 <= 12`, `true`).
  - Result: `Ok(([RtVal::shared_bytes(vec![4, 10])], trace))` with `trace.freed_bufs == [1]` (`0` leaked buffers).

### POS-04: Multi-Tag `ReactorSim` Physical Ingress + Contracted `extern proc` Proving Reactor `invariant`
- **Source (`telemetry_meter.lam`)**:
  ```lam
  extern proc decode_delta(b: Buf) -> Int
    ensures 0 <= result && result <= 1500;

  reactor IngressMeter {
    state  total_bytes : Int = 0;
    output pkt_bytes   : Int;
    physical action rx_pkt : Buf [min_delay: 1, min_spacing: 2, policy: Defer, capacity: 4];

    reaction on_packet priority 1 (
      state:    total_bytes : Int / Int,
      triggers: (pkt : rx_pkt),
      effects:  (pkt_bytes : OutShare(Int))
    ) -> 1 {
      let n = decode_delta(pkt);
      ~total_bytes := total_bytes + n;
      set(~pkt_bytes, n);
    }
  }

  reactor LastReading {
    state last_len : Int = 0;
    input pkt_bytes : Int;

    reaction update priority 1 (
      state:    last_len : Int / Int,
      triggers: (n : pkt_bytes)
    ) -> 1 {
      ~last_len := n;
    }
  }

  reactor MeterNode {
    child meter = IngressMeter;
    child last  = LastReading;
    connect meter.pkt_bytes -> last.pkt_bytes;
    invariant meter.total_bytes >= last.last_len && last.last_len >= 0;
  }
  ```
- **Static + Dynamic End-to-End Trace**:
  1. **Stage 4 (`Oct_≠`)**: Initiation at `(0, 0)` verifies `0 >= 0 && 0 >= 0`. On `step_tag_MeterNode`, `decode_delta(pkt ; n_0)` contributes `0 <= n_0 && n_0 <= 1500`. Under `meter_total_bytes_0 >= last_last_len_0 >= 0`, `assign_add_vars` derives `meter_total_bytes_1 >= n_0 == last_last_len_1 >= 0`, proving `MeterNode`'s inductive invariant (`0` diagnostics).
  2. **Stage 6 (`ReactorSim`)**:
     - Host registers `decode_delta` via `host.register_owned_buf_to_int` (calling `ctx.consume_buf(b).len() as i64`, clamping within `0..=1500`).
     - Host pushes `b1` (`len = 40`, `t_phys = 0` -> scheduled `(1, 0)`) and `b2` (`len = 25`, `t_phys = 1` -> deferred by `min_spacing: 2` to `(3, 0)`).
     - `sim.run_until_quiescent(&mut host)` checks `0 <= 40 <= 1500` at tag `(1, 0)` (`total_bytes = 40, last_len = 40`) and `0 <= 25 <= 1500` at tag `(3, 0)` (`total_bytes = 65, last_len = 25`), preserving `65 >= 25 >= 0` with `freed_bufs == [1, 2]` and `live_bufs == []`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Buggy Host Scalar Return Falsifying `0 <= result` (`E-FFI-CONTRACT-VIOLATION` in `Text` & `JsonLines`)
- **Source (`bad_scalar_return.lam`)**:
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
- **Faulty Host Callback**: Returns `Ok(vec![RtVal::Int(-1)])` on input `(b"\x01\xbb", 0)`.
- **Boundary Detection (`Step 7`)**:
  `verify_extern_ensures` evaluates `atom = <=(0, out_0)` with `lhs_val = 0`, `rhs_val = -1` (`0 <= -1` is `false`), returning `EvalError::HostContractViolation { proc_name: "decode_port", extern_name: "read_u16_be", blame: ContractBlame::Host, atom: <=(0, out_0), lhs_val: 0, rhs_val: -1, witness: [("len(in_0)", 2), ("in_1", 0), ("out_0", -1)] }` before `port_0` can reach the rest of `decode_port`.
- **Expected CLI Output (`--diagnostics=text`, exit code `1`)**:
  ```text
  FAIL [E-FFI-CONTRACT-VIOLATION] bad_scalar_return.lam:1:1
    violation:  Host callback `read_u16_be` invoked from `decode_port` falsified postcondition `0 <= out_0` (`0 <= -1` is false; witness: `len(in_0) = 2, in_1 = 0, out_0 = -1`).
    repair:     (1) Fix the registered Rust host callback for `read_u16_be` so its return value satisfies `0 <= out_0`; OR (2) weaken or correct `ensures` on `extern proc read_u16_be` in `bad_scalar_return.lam` and re-run `laminar verify`
    blind_spot: Monitors `Oct_≠` scalar/measure postconditions upon callback return; does not verify bit-level functional correctness or undo external OS side effects committed before return.
  ```
- **Expected CLI Output (`--diagnostics=json`, exit code `1`, single-line JSONL on `stdout`)**:
  ```json
  {"code":"E-FFI-CONTRACT-VIOLATION","location":{"file":"bad_scalar_return.lam","start_line":1,"start_col":1,"end_line":3,"end_col":43},"violation":"Host callback `read_u16_be` invoked from `decode_port` falsified postcondition `0 <= out_0` (`0 <= -1` is false; witness: `len(in_0) = 2, in_1 = 0, out_0 = -1`).","repair":["Fix the registered Rust host callback for `read_u16_be` so its return value satisfies `0 <= out_0`","weaken or correct `ensures` on `extern proc read_u16_be` in `bad_scalar_return.lam` and re-run `laminar verify`"],"blind_spot":"Monitors `Oct_≠` scalar/measure postconditions upon callback return; does not verify bit-level functional correctness or undo external OS side effects committed before return."}
  ```

### NEG-02: Buggy `Buf / Buf` Lens Callback Violating `len(post(b)) == len(b) + 4` via `PreCallSnapshot`
- **Source (`bad_lens_growth.lam`)**:
  ```lam
  extern proc append_u32_be(b: Buf / Buf, x: Int) -> Int
    requires 0 <= x
    ensures  result == 4 && len(post(b)) == len(b) + 4;

  requires 0 <= x
  proc encode_into(b: Buf, x: Int) -> Buf {
    let _ = append_u32_be(~b, x);
    b
  }
  ```
- **Faulty Host Callback**: Called with `Buf#1` of initial length `3` (`vec![1, 2, 3]`) and `x = 300`. The buggy Rust `&mut HostBuf<'_>` closure pushes only `2` words onto `hb.as_mut_vec()` (growing `Buf#1` in place to length `5`), while still returning `Ok(4)`!
- **Boundary Detection (`Step 2` + `Step 7`)**:
  1. `PreCallSnapshot` captured `in_0.len = Some(3)` and `in_1.scalar = Some(300)` **before** `&mut HostBuf<'_>` mutated `Buf#1`.
  2. Layer 2 passes (`L_in = L_out = {(Buf, 1)}`).
  3. Step 7 checks `out_0 == 4` (`4 == 4`, `true`), and then `len(out_1) == len(in_0) + 4`:
     `lhs_val = 5` (`len(out_1)`), `rhs_val = 3 + 4 = 7` (`5 == 7` is `false`).
- **Expected Diagnostic (`E-FFI-CONTRACT-VIOLATION`, exit code `1`)**:
  ```text
  FAIL [E-FFI-CONTRACT-VIOLATION] bad_lens_growth.lam:1:1
    violation:  Host callback `append_u32_be` invoked from `encode_into` falsified postcondition `len(out_1) == len(in_0) + 4` (`5 == 7` is false; witness: `len(in_0) = 3, in_1 = 300, out_0 = 4, len(out_1) = 5`).
    repair:     (1) Fix `append_u32_be` in `HostRegistry` so `&mut HostBuf` appends all `4` elements (`len(out_1) == 7`); OR (2) update the `ensures` clause on `extern proc append_u32_be` to reflect actual buffer growth and re-run `laminar verify`
    blind_spot: Monitors `Oct_≠` scalar/measure postconditions upon callback return; does not verify bit-level functional correctness or undo external OS side effects committed before return.
  ```

### NEG-03: Precedence Proof — Linear Leak + Invalid Postcondition Fires `E-FFI-LINEAR-VIOLATION` First
- **Source (`drop_and_bad_score.lam`)**:
  ```lam
  extern proc buggy_consume_and_score(b: Buf) -> Int
    ensures 1 <= result;

  proc run_buggy(b: Buf) -> Int {
    buggy_consume_and_score(b)
  }
  ```
- **Faulty Raw Host Callback**: Drops `args[0]` (`RtVal::Buf { id: 1, data: vec![7] }`) without calling `ctx.consume_buf` or `ctx.freeze_buf`, **and** returns `Ok(vec![RtVal::Int(-5)])` (which also violates `ensures 1 <= out_0`).
- **Deterministic Precedence Outcome**:
  Steps 1–5 succeed (`out_vals` has arity `1` and type `Int`). Step 6 (`Layer 2`) executes **before** Step 7 (`Layer 3`) and detects `(Buf, #1) ∈ (set(L_in) \ F_call) \ set(L_out)`. Execution aborts immediately with **`EvalError::HostLinearityViolation`** (`E-FFI-LINEAR-VIOLATION`), **not** `E-FFI-CONTRACT-VIOLATION`:
  ```text
  FAIL [E-FFI-LINEAR-VIOLATION] drop_and_bad_score.lam:1:1
    violation:  Host callback `buggy_consume_and_score` violated the Host Call Linear Ledger Equation (`set(L_out) == (set(L_in) \ F_call) ∪ M_call`): input capability `(Buf, #1) ∈ L_in` was neither returned in `L_out` nor finalized in `F_call`.
    repair:     (1) Finalize owned linear inputs explicitly via `HostCallCtx` (e.g., `ctx.consume_buf(b)`, `ctx.freeze_buf(b)`, or `ctx.close_handle(h)`) inside `buggy_consume_and_score`; OR (2) change the signature to a `Buf / Buf` flow lens so `&mut HostBuf` threads `(Buf, #1)` automatically
    blind_spot: Enforces exact linear capability conservation across FFI boundaries; cannot prevent a host callback from copying unrestricted scalar bytes to external logs.
  ```

### NEG-04: Unverified `without_horn_verify()` Caller Violating `requires` vs. Static Stage-4 Rejection
- **Source (`unverified_caller.lam`)**:
  ```lam
  extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
    requires 0 <= off && off + 2 <= len(pkt)
    ensures  0 <= result && result <= 65535;

  proc unsafe_read_tail(pkt: !Bytes) -> Int {
    read_u16_be(pkt, 10)
  }
  ```
- **Case A — Verified Pipeline (`laminar verify unverified_caller.lam`, `CompileOptions::new()`, exit code `1`)**:
  Stage 4 `Oct_≠` catches the unverified precondition statically **before execution** with zero runtime overhead:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] unverified_caller.lam:5:1
    violation:  Primitive `read_u16_be(pkt_0, 10 ; out_0 : Int)` violates precondition `12 <= len(pkt_0)` under entry witness `len(pkt_0) = 0`.
    repair:     (1) Strengthen `unsafe_read_tail`'s contract with `requires 12 <= len(pkt_0)`; OR (2) guard `read_u16_be` behind a `switch_cmp` check establishing `12 <= len(pkt_0)`
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```
- **Case B — Unverified Direct Embedding (`CompileOptions::without_horn_verify()` with `ContractCheckMode::RequiresAndEnsures`)**:
  Caller compiles with `verify_horn = false` and runs `unsafe_read_tail(b"HI")` (`len(in_0) = 2`, `in_1 = 10`). At Step 3 (before `host.invoke` runs), the monitor evaluates `in_1 + 2 <= len(in_0)` -> `12 <= 2` (`false`) and aborts cleanly with caller blame (`ContractBlame::Caller`, `E-FFI-CONTRACT-VIOLATION`), preventing the host callback from reading out of bounds or committing side effects:
  ```text
  FAIL [E-FFI-CONTRACT-VIOLATION] unverified_caller.lam:5:1
    violation:  Unverified caller `unsafe_read_tail` violated precondition `in_1 + 2 <= len(in_0)` before calling `read_u16_be` (`12 <= 2` is false; witness: `len(in_0) = 2, in_1 = 10`).
    repair:     (1) Compile and verify with `laminar verify` (`CompileOptions::new()`) so Stage 4 proves preconditions statically; OR (2) guard the call in `unsafe_read_tail` to ensure `in_1 + 2 <= len(in_0)` before invoking `read_u16_be`
    blind_spot: Dynamic entry precondition checks guard unverified execution paths when Stage 4 is disabled, but catch violations only on executed traces rather than all paths.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-008-1 (Functional Correctness Outside `Oct_≠` Relational Arithmetic)**:
  Layer-3 monitors evaluate `RelAtom` formulas over `ℤ` scalars and structural container measures (`len`, `depth`), guaranteeing invariants such as `0 <= result <= 65535` and `len(post(b)) == len(b) + 4`. Semantic properties over byte contents—such as big-endian byte-order decoding (`(pkt[off] << 8) | pkt[off + 1]`), CRC-32 polynomial arithmetic, or sorting permutations—cannot be expressed in `RelAtom`. Whether to support optional pure Rust debug-only predicate hooks on `HostRegistry` (disabled in verified release mode) remains open.
- **Open Question OQ-008-4 (Three-Variable Symbolic Additive Postconditions `len(post(b)) == len(b) + result`)**:
  Because `LinTerm` (`crates/laminar-core/src/lpvm.rs`) restricts each side of a `RelAtom` to at most one symbolic dimension plus an `i64` constant so every contract atom remains decidable in 2-variable `Oct_≠`, dynamic 3-variable growth equations such as `len(post(b)) == len(b) + result` must currently be stated as 2-variable interval/offset bounds (`1 <= result && result <= 10 && len(b) + 1 <= len(post(b)) && len(post(b)) <= len(b) + 10`) or via zero-initialized output buffers (`requires len(b) == 0`, `ensures len(post(b)) == result`). Extending procedure/extern `ensures` summaries with dedicated 3-variable `assign_add_vars` transfer atoms without breaking general `RelAtom` decidability is deferred to a future specification.
- **Open Question OQ-008-2 (Nested Product/List Container Measures in `PreCallSnapshot`)**:
  `ValMeasures` currently tracks top-level `len` on `Buf`, `!Bytes`, and `List(...)`, and `depth` on `Zip*`. Should `.lam` later support nested measure projections in contracts (e.g., `len(fst(pair))` on `Buf * Buf`), `PreCallSnapshot` and `PosTerm::Measure` will need structured path accessors mirroring `Oct_≠` dimensions.
- **Open Question OQ-008-3 (Compensating Rollback for Committed Host OS Side Effects)**:
  When an `EffectRoot` callback performs external I/O (such as writing to a socket or database) *before* returning an `ensures`-violating value, Step 7 (`E-FFI-CONTRACT-VIOLATION`) halts `ExecState` and `ReactorSim` atomically before Laminar state updates or downstream assertions see corrupted values, **but** cannot undo already-emitted external OS side effects. Staging host effects behind a two-phase commit buffer or transactional `HostCallCtx` rollback hook is left to future runtime hardening.
- **Blind Spots**:
  1. **Post-Return Timing on `EffectRoot` Callbacks**: Because `ensures` checks run upon callback return (`Step 7`), any external OS side effect performed inside `host.invoke` prior to returning persists even if `E-FFI-CONTRACT-VIOLATION` aborts execution.
  2. **Stage-4 Elided Opt-In `HostPurity::Pure` / `PureObserver` Calls**: When an embedder overrides `Extern-Effect-Default` (`HostPurity::EffectRoot`) with `HostPurity::Pure` or `PureObserver` and Stage-4 DCE deletes an unused call, no runtime `host.invoke` executes for that elided call site, so no runtime contract check runs there.
  3. **Explicit `ContractCheckMode::Disabled` & Skipped `requires` in Unverified Mode**: Disabling Layer-3 checks via `ContractCheckMode::Disabled`, or configuring `EnsuresOnly` alongside `CompileOptions::without_horn_verify()`, leaves `extern proc` contracts unmonitored at runtime.
  4. **Host Closure Termination and Unrestricted Value Exfiltration**: Layer-3 monitors check finite integer/measure relations upon return; they do not enforce wall-clock termination bounds inside a single `host.invoke` call or prevent host closures from copying `!Bytes` or scalar data into external host state (`specs/007-host-ffi.md` Blind Spots 1 & 2).
