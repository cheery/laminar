# Specification 001: Core `λ_F` to Typed LPVM Lowering & Residual Defunctionalization

## Purpose

`CHARTER.md` identifies the boundary between **Flow Typing (`λ_F`)** *(Wilshaw & Hutton, POPL 2027)* and **LPVM / LP Form** *(Gange, Navas, Schachte, Søndergaard & Stuckey, TPLP 2015)* as Laminar's central architectural risk:

1. Standard `λ_F` compiles terms to higher-order linear lenses `(Γ₁°, Γ₂°) ⇸ (A°, B°)` in Linear Haskell, allocating `B° ⊸ Γ₂°` residual closures and suffering ~5x administrative context-tuple packing/unpacking bloat.
2. Standard LPVM threads a single monolithic state token `st` across effectful calls (serializing independent mutations) and leaves uniqueness/linearity typing outside the core IR.

This specification defines Laminar's core typed calculus **`λ_F⁰`**, its target typed Horn-clause IR **`LPVM_L`**, the **Linear Single-Consumer Invariant**, bidirectional elaboration rules, zero-tuple context framing, and **first-order residual lowering** (static split lenses for local borrows + defunctionalized algebraic zippers for dynamic/recursive lenses). Every rule here is self-contained and designed so worked positive and negative examples become direct unit tests during compiler scaffolding.

---

## Formalism & Design

### 1. Core Source Calculus (`λ_F⁰`)

#### 1.1 Types and the `Unrestricted` Modality
```text
Scalar ::= 1 | Int | Bool
Plain  A, B, C ::= Scalar | 0 | R | A ⊗ B | A ⊕ B | !A | Fn(Param*, Ret)
Flow   F       ::= A / B
Param  P       ::= A          // sugar for value flow A / 1
                 | A / A'     // mutating or non-destructive lens parameter
Ret    T       ::= A | A / B
```
- `R` ranges over opaque linear resource types (e.g., `Buf`, `Handle`).
- Flow slashes `A / B` are restricted strictly to procedure parameter slots `Param`, return slots `Ret`, and local lens judgments—**never** nested inside `⊗`, `⊕`, `!`, or `R` (`docs/foundations.md`).
- **Multi-parameter uncurrying (`T01`)**: Because linear lenses do not curry, procedures take flat parameter lists `Fn((P₁, ..., Pₖ), T)`, which denote single-domain `λ_F` functions over `(A₁ ⊗ ... ⊗ Aₖ) / (A₁' ⊗ ... ⊗ Aₖ') ⊸ T` where each value parameter `Aᵢ` has trivial residual `Aᵢ' = 1` (via the canonical `λ_F` isomorphism `A ≃ A / 1`).
- **Decidable `Unrestricted(A)` predicate**:
  - `Unrestricted(1)`, `Unrestricted(Int)`, `Unrestricted(Bool)`, and `Unrestricted(!A)` hold unconditionally.
  - `Unrestricted(A ⊗ B) ⟺ Unrestricted(A) ∧ Unrestricted(B)`.
  - `Unrestricted(A ⊕ B) ⟺ Unrestricted(A) ∧ Unrestricted(B)`.
  - `Unrestricted(0)` holds vacuously; `Unrestricted(R)` is **false**; `Unrestricted(Fn(...))` is **false** unless explicitly wrapped in `!Fn(...)` (permitted only when all captured variables satisfy `Unrestricted`).
  - Values of `Unrestricted(A)` admit silent contraction (multiple LPVM register reads) and silent weakening (zero-op drop at scope/branch exit). Values with `¬Unrestricted(A)` obey strict linearity.

#### 1.2 Stateful Contexts & Lock Tracking
During bidirectional checking, each in-scope variable `x` has one of three compile-time states in context `Γ`:
```text
Entry ::= x : A          // live plain type A
        | x†(span)       // dead (consumed at `span`)
        | x🔒(span, A)   // locked by an enclosing active flow borrow `~u` at `span`
```
- `x🔒(span, A)` refines `λ_F`'s disjoint context split `Γ₁, Γ₃`: instead of hiding `Γ₁` from scope during `let p = ~u in s` or `case ~u`, variables in `dom(Γ₁) = fv(u)` remain visible as `x🔒(span, A)` while checking `s`, turning cryptic "unbound variable" errors into exact `E-FLOW-LOCKED-BY-LENS` repair diagnostics.
- **Scope exit invariant**: Exiting `let x = ... in body` or a procedure body requires `x` (and all non-output locals) to be `x†`, after auto-dropping any live `y : A` with `Unrestricted(A)`.

#### 1.3 Bidirectional Elaboration Judgments
Top-level procedures declare explicit parameter and return types. Intra-procedural checking uses two mutually recursive judgments without global Hindley–Milner unification:
1. **Linear synthesis/checking**: `Γ₁ ⊢ t ⇔ A ⊣ Γ₂`
   - `x` (`Flow-Var`): If `x : A ∈ Γ` and `¬Unrestricted(A)`, transitions `x ↦ x†(here)`. If `Unrestricted(A)`, leaves `x : A` live.
   - `u := t` (`Assign`): Synthesizes `Γ₁ ⊢ t ⇒ B ⊣ Γ₂`, then checks `Γ₂ ⊢ u ⇐ (?A / B) ⊣ Γ₃` (synthesizing old focus `A` while pushing replacement type `B` into `u`), yielding `A` (`1` when resurrecting `x†`).
   - `f(arg₁, ..., argₖ)`: Splits arguments into sequential value expressions vs. disjoint concurrent lens borrows; if two `~uᵢ, ~uⱼ` (`i ≠ j`) share any variable `z` where `¬Unrestricted` or either borrow mutates `z`, fails with `E-FLOW-BORROW-CONFLICT`.
2. **Lens checking/synthesis**: `Γ₁ ⊢ u ⇐ A / B ⊣ Γ₂` (known output type `B` pushed from consumer)
   - `~x` (`FVar-Live`): Requires `x : A ∈ Γ`; transitions `x ↦ x : B`.
   - `~x` (`FVar-Dead`): Requires `x† ∈ Γ` and `A = 1`; resurrects `x ↦ x : B`.
   - `lens (x : B) <- t₁ in t₂` (`Lens`): Synthesizes `Γ₁ ⊢ t₁ ⇒ A ⊣ Γ₂`, then checks `Γ₂, x : B ⊢ t₂ ⇐ 1 ⊣ Γ₃, x†`.
   - `let (x, y) = ~u in s` (`~⊗-E`) and `case ~u of inl(x) -> s₁ | inr(y) -> s₂` (`~⊕-E`): Locks `fv(u)` as `🔒` in `Γ` while checking body/branches, requires identical post-contexts across branches, and unlocks `fv(u)` with updated output types upon reconstructing `(x', y')` or `inl(x')`/`inr(y')`.

---

### 2. Target IR: Typed Deterministic LPVM (`LPVM_L`)

#### 2.1 Grammar & Factored Guard Trees
Every `LPVM_L` procedure has typed input and output parameter lists (`1`-typed registers are erased completely):
```text
Proc   ::= name(v_in₁ : A₁, ..., v_inₘ : Aₘ ; v_out₁ : B₁, ..., v_outₙ : Bₙ) <- Body
Body   ::= Goal* End
End    ::= ε                                             // leaf: outputs bound
         | switch_cmp ⊘(x : Scalar, y : Scalar) {        // complementary guard fork
             true:  Body_pos                             // guard  ⊘(x, y ; )
             false: Body_neg                             // guard ¬⊘(x, y ; )
           }
Goal   ::= ⊙(Val* ; VarTyped*)                           // pure/linear primitive op
         | name(Val* ; VarTyped*)                        // procedure call
```
Expanding `switch_cmp` along root-to-leaf paths recovers exact Gange et al. (2015) Horn clauses with **complementary binary guards** `⊘(x, y ; )` and `¬⊘(x, y ; )`, guaranteeing **strict determinism and zero backtracking** (`T02`).

#### 2.2 The Linear Single-Consumer Invariant (`LPVM_L` Well-Formedness)
Every `LPVM_L` procedure must satisfy three local mechanical checks:
1. **Plain Ground Types Only**: Every register `v : A` has a plain erased type `A` (zero `B / C` flow types).
2. **Clause-Local Single Assignment**: Along every root-to-leaf path, each register `v` is defined at most once (head input or single goal output) and used only after definition.
3. **Exact Single Consumption of Linear Registers**: For every defined register `v : A` with `¬Unrestricted(A)` on a root-to-leaf path `π`, the total count of occurrences of `v` as a goal input plus head output along `π` is **exactly `1`**.
   - **Sum inspection without double-use**: To branch on a linear sum `v₀ : A ⊕ B` (`¬Unrestricted(A ⊕ B)`), `LPVM_L` uses the capability-threading primitive `inspect_tag(v₀ : A ⊕ B ; tag : Int, v₁ : A ⊕ B)` followed by `switch_cmp ==(tag, 0)`: `true` runs `unpack_inl(v₁ ; x₀ : A)` and `false` runs `unpack_inr(v₁ ; y₀ : B)`. Every linear register (`v₀`, `v₁`, `x₀`, `y₀`) has syntactic use-count `1` on every path.

**Soundness Consequence**: Because `switch_cmp` never backtracks and every linear register `v : A` (`¬Unrestricted(A)`) has exactly one consumer on the taken path, the consumer holds the unique runtime reference to `v` and may mutate or deallocate its storage in place without reference counting, write barriers, or trailing.

---

### 3. Lowering `λ_F⁰` to `LPVM_L`

#### 3.1 Compile-Time Context Framing (Eliminating the 5x Tuple Bloat)
A source typing context `Γ` is **never** packed into a runtime tuple during intra-procedural lowering. Instead, the lowerer maintains a compile-time register map `ρ : VarName ⇀ LPVMReg`:
- Live `x : A` (`A ≠ 1`) maps to `ρ[x] = vₖ : A°`.
- Dead `x†` and unit-typed `x : 1` are absent from `ρ` (zero registers).
- Untouched variables in `Γ` remain in `ρ` across subexpressions with **zero emitted instructions**.
- At `case` joins (`Body_pos` vs. `Body_neg`), only variables `z` that are modified (`ρ_pos[z] ≠ ρ_entry[z]` or `ρ_neg[z] ≠ ρ_entry[z]`) or branch results exit through a join continuation procedure `join_k(changed_in... ; changed_out...)`; untouched outer registers stay framed in the caller, and LPVM's 2-phase Boolean neededness pass strips any transitively unused parameters.

#### 3.2 Two-Tier Lens Lowering (Zero Heap Closures for Static Lenses, Zipper ADTs for Dynamic Lenses)

1. **Tier 1 — Static Split Form (All local/inlined lenses: `~x`, field/tuple lenses, `~Let`, `~⊗-E`, `~⊕-E`, `lens x <- t₁ in t₂`)**:
   A static lens `Γ₁ ⊢ u ⇐ A / B ⊣ Γ₂` lowers at compile time to a **Split Lens Descriptor**:
   `SplitLens(emit_get -> (v_focus : A°, v_res* : R*), emit_put(v_new : B°, v_res*) -> ρ_out)`
   - **Variable `~x`**: `emit_get` returns `(ρ[x], [])` (`0` goals); `emit_put(v_new, [])` sets `ρ[x] := v_new` (`0` goals).
   - **Assignment `u := t`**: Emits `t -> v_b`, runs `u.emit_get -> (v_old, v_res*)`, runs `u.emit_put(v_b, v_res*)`, and yields `v_old`.
   - **Flow call `f(..., ~u, ...)`**: Runs `u.emit_get -> (v_a, v_res*)`, emits `f(..., v_a, ... ; ..., v_b, ...)`, and runs `u.emit_put(v_b, v_res*)`.

2. **Tier 2 — Defunctionalized Algebraic Zippers (Recursive lens-returning procedures `g : S/S' -> A/A'`, closures, and `unlens`)**:
   When a procedure returns a lens `A / A'` across an un-inlined or recursive boundary (or reifies a lens via `unlens` / `λ`):
   - Each closure or suspended residual site `ℓ` with live owned/residual captures `R_ℓ` generates a constructor `Zip_ℓ(R_ℓ)` of a **first-order linear sum type `Res_g`** (`¬Unrestricted(Res_g)` whenever any capture is linear).
   - `g` compiles to two first-order `LPVM_L` procedures:
     1. `g_get(s_in : S°, ... ; a_focus : A°, k_res : Res_g)`
     2. `g_put(k_res : Res_g, a_new : A'° ; s_out : S'°)`
   - Because `λ_F` closures and residuals own their captured resources (`Γ₂ ↦ Γ₂†`), `k_res : Res_g` has zero exterior lifetime pointers and obeys the exact same **Linear Single-Consumer Invariant** (`g_put` consumes `k_res` once), keeping the entire program inside **first-order deterministic Horn clauses**.

---

## Positive Examples

### POS-01: Sequential Linear Borrow + Consumption (`Zero-Tuple Lowering`)
- **Source (`λ_F⁰`)**:
  ```text
  extern proc append_int(b: Buf/Buf, x: Int) -> 1
  extern proc freeze_buf(b: Buf) -> !Bytes

  proc build_packet(b: Buf, x: Int) -> !Bytes {
    let _ = append_int(~b, x);
    let _ = append_int(~b, x + 1);
    freeze_buf(b)
  }
  ```
- **Context Trace**:
  `b:Buf, x:Int` ⟶(`append_int`) `b:Buf, x:Int` ⟶(`x + 1`, `Unrestricted(Int)`) `b:Buf, x:Int` ⟶(`append_int`) `b:Buf, x:Int` ⟶(`freeze_buf`) `b†, x:Int` ⟶(auto-drop `x:Int`) `b†, x†`.
- **Lowered `LPVM_L`**:
  ```text
  build_packet(b_0 : Buf, x_0 : Int ; out_0 : !Bytes) <-
    append_int(b_0, x_0 ; b_1 : Buf),
    add_int(x_0, 1 ; t_0 : Int),
    append_int(b_1, t_0 ; b_2 : Buf),
    freeze_buf(b_2 ; out_0 : !Bytes).
  ```
  *(Every linear register `b_0`, `b_1`, `b_2` has exact use-count `1`; unit `1` erases to `0` registers; `x_0 : Int` is read twice cleanly because `Unrestricted(Int)` holds.)*

### POS-02: Typestate-Changing Lens + Dead-Variable Resurrection (`Assign`)
- **Source (`λ_F⁰`)**:
  ```text
  // Swaps an OpenHandle for a ClosedReceipt via explicit `lens`, then resurrects `h`
  proc rotate(h: OpenHandle, fresh: OpenHandle) -> ClosedReceipt {
    let receipt = close_handle(h);     // h becomes h†
    let _ = (~h := fresh);             // FVar-Dead (~h : 1/OpenHandle), h resurrected as OpenHandle
    close_handle(h)                    // consumes resurrected h; receipt dropped only if Unrestricted
  }
  ```
  *(Assuming `Unrestricted(ClosedReceipt)`; otherwise returning `(receipt, close_handle(h)) : ClosedReceipt ⊗ ClosedReceipt` preserves both.)*
- **With Linear `ClosedReceipt` (`¬Unrestricted(ClosedReceipt)`)**:
  ```text
  proc rotate_both(h: OpenHandle, fresh: OpenHandle) -> ClosedReceipt ⊗ ClosedReceipt {
    let r1 = close_handle(h);          // h ↦ h†
    let _ = (~h := fresh);             // fresh ↦ fresh†, h† ↦ h : OpenHandle
    let r2 = close_handle(h);          // h ↦ h†
    (r1, r2)
  }
  ```
- **Lowered `LPVM_L`**:
  ```text
  rotate_both(h_0 : OpenHandle, fresh_0 : OpenHandle ; out_0 : ClosedReceipt ⊗ ClosedReceipt) <-
    close_handle(h_0 ; r1_0 : ClosedReceipt),
    close_handle(fresh_0 ; r2_0 : ClosedReceipt),
    pack_pair(r1_0, r2_0 ; out_0 : ClosedReceipt ⊗ ClosedReceipt).
  ```
  *(Notice that resurrecting `~h := fresh` updates compile-time `ρ[h] := fresh_0` in zero instructions!)*

### POS-03: Flow Pattern-Matching on a Linear Sum (`~⊕-E` with Complementary Guards)
- **Source (`λ_F⁰`)**:
  ```text
  // Mutates whichever branch of `Buf ⊕ Buf` is active while keeping an outer `log: Buf` framed out
  proc pad_either(either: (Buf ⊕ Buf)/(Buf ⊕ Buf), log: Buf/Buf) -> 1 {
    let _ = append_int(~log, 0);
    case ~either of
      | inl(left)  -> append_int(~left, 1)
      | inr(right) -> append_int(~right, 2)
  }
  ```
- **Lowered `LPVM_L`**:
  ```text
  pad_either(e_0 : Buf ⊕ Buf, log_0 : Buf ; e_out : Buf ⊕ Buf, log_1 : Buf) <-
    append_int(log_0, 0 ; log_1 : Buf),
    inspect_tag(e_0 ; tag_0 : Int, e_1 : Buf ⊕ Buf),
    switch_cmp ==(tag_0, 0) {
      true:
        unpack_inl(e_1 ; left_0 : Buf),
        append_int(left_0, 1 ; left_1 : Buf),
        pack_inl(left_1 ; e_out : Buf ⊕ Buf)
      false:
        unpack_inr(e_1 ; right_0 : Buf),
        append_int(right_0, 2 ; right_1 : Buf),
        pack_inr(right_1 ; e_out : Buf ⊕ Buf)
    }.
  ```
  *(`log_1` is framed outside `switch_cmp`; `e_0`, `e_1`, `left_0`, `left_1`, `right_0`, `right_1` each have syntactic use-count `1` along every root-to-leaf path.)*

### POS-04: Recursive Lens Lowered via Tier-2 Defunctionalized Linear Zipper
- **Source (`λ_F⁰`)**: Focusing on element `i` of a linear list `List(Buf)` via recursive `nth_buf(xs: List(Buf)/List(Buf), i: Int) -> Buf/Buf`.
- **Lowered `LPVM_L` Pair (`nth_buf_get` + `nth_buf_put`)**:
  - Generated linear zipper ADT: `ZipNth = ZHere(List(Buf)) | ZNext(Buf, ZipNth)` (`¬Unrestricted(ZipNth)`).
  - `nth_buf_get(xs_0 : List(Buf), i_0 : Int ; focus : Buf, z_out : ZipNth)` unpacks `Cons(h_0, t_0)`: on `==(i_0, 0)` outputs `(h_0, ZHere(t_0))`; on `!=(i_0, 0)` recurses `nth_buf_get(t_0, i_1 ; focus, z_sub)` and outputs `(focus, ZNext(h_0, z_sub))`.
  - `nth_buf_put(z_in : ZipNth, focus_new : Buf ; xs_out : List(Buf))` consumes `z_in` once to rebuild `Cons(focus_new, t_0)` or recurse up `ZNext`, remaining 100% first-order Horn clauses.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Simultaneous Aliased Mutable/Linear Flow Borrows (`E-FLOW-BORROW-CONFLICT`)
- **Invalid Input**:
  ```text
  extern proc merge_into(dst: Buf/Buf, src: Buf/Buf) -> 1
  proc self_merge(b: Buf/Buf) -> 1 {
    merge_into(~b, ~b)
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-FLOW-BORROW-CONFLICT] self_merge.lam:3:18
    violation: Variable `b` (`Buf`) is borrowed simultaneously in argument 1 (`~b` at 3:14) and argument 2 (`~b` at 3:18) of `merge_into`. Disjoint context splitting forbids overlapping flow lenses.
    repair:    (1) Pass two distinct `Buf` values; OR (2) explicitly clone the source payload before calling `merge_into(~b, ~b_copy)`.
  ```

### NEG-02: Accessing a Variable Locked by an Enclosing Flow Match (`E-FLOW-LOCKED-BY-LENS`)
- **Invalid Input**:
  ```text
  proc read_while_borrowed(p: (Buf ⊗ Int)/(Buf ⊗ Int)) -> 1 {
    let (b, n) = ~p in {
      let _ = inspect_pair(~p);   // illegal: `p` is locked until `(b, n)` reconstructs `p`
      append_int(~b, n)
    }
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-FLOW-LOCKED-BY-LENS] locked.lam:3:26
    violation: Variable `p` is locked (`p🔒` by `let (b, n) = ~p` at 2:16) until the borrow block exits and reconstructs `Buf ⊗ Int`.
    repair:    (1) Operate directly on the unpacked bindings `~b` and `n` inside the block; OR (2) move `inspect_pair(~p)` before `let (b, n) = ~p` (or after the block closes).
  ```

### NEG-03: Asymmetric Branch Consumption at `case` Join (`E-FLOW-BRANCH-MISMATCH`)
- **Invalid Input**:
  ```text
  proc conditional_close(flag: Bool, h: Handle) -> Int {
    if flag then { let _ = close_handle(h); 1 } else { 0 }
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-FLOW-BRANCH-MISMATCH] branch.lam:2:3
    violation: Linear variable `h` has state `h†` (consumed at 2:26) in `then` branch, but remains live (`h : Handle`) in `else` branch. All branches must converge to identical live/dead context states.
    repair:    (1) Consume `h` in the `else` branch (e.g., `close_handle(h)`); (2) use a non-destructive lens `~h` in the `then` branch and return `h` live; OR (3) return a sum `1 ⊕ Handle` encoding conditional ownership.
  ```

### NEG-04: Capturing a Non-Destructive Flow Borrow Inside a Closure (`E-FLOW-CLOSURE-BORROW`, `T01`)
- **Invalid Input**:
  ```text
  proc defer_write(b: Buf/Buf) -> Fn(Int, 1) {
    fn(x: Int) -> 1 { append_int(~b, x) }
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-FLOW-CLOSURE-BORROW] closure.lam:2:32
    violation: Closure `fn(x: Int)` attempts to capture flow parameter `b` (`Buf/Buf`), but `λ_F` closures take full linear ownership of captures (`Γ₂ ↦ Γ₂†`) and cannot hold suspended borrows across return boundaries.
    repair:    (1) Change `defer_write` to consume owned `b : Buf` and return the updated `Buf` from the closure (`Fn(Int, Buf)`); OR (2) apply the operation immediately inside `defer_write` without escaping a closure.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-001-1 (Read-Only Shared Views vs. Exclusive Threading)**: Pure `λ_F` threads read-only linear queries (`len : Buf/Buf -> Int`) sequentially (`b_0 -> b_1`), preventing two pure queries `len(~b) + cap(~b)` from running as one unsequenced expression unless `let`-sequenced or unless we add a local read-only view optimization for pure LPVM predicates (`b_out == b_in` identity witness). **Default safe stance**: keep pure `λ_F` sequential threading at the type level first, and evaluate automatic left-to-right `~x` sequencing sugar only after the core checker passes all negative aliasing tests.
- **Open Question OQ-001-2 (Partial Recursive Lenses & Total Verification)**: In `POS-04`, `nth_buf` on an empty list `Nil` requires either returning a fallible sum/option lens (impossible as `(A ⊕ 1)/(A' ⊕ 1)` without handling the empty case) or a static bounds precondition `0 <= i < len(xs)` discharged by LPVM's backward relational verifier. Connects directly to backward safety verification.
- **Blind Spot**: The **Linear Single-Consumer Invariant** in `LPVM_L` guarantees absence of aliasing, use-after-free, and leaked linear resources on **all terminating paths**, and enables zero-backtracking in-place mutation, **but does not by itself prove termination** of recursive `LPVM_L` procedures (an infinite tail-recursive loop never reaches the consumer of a live linear variable, echoing Wilshaw & Hutton's Remark 4.4 on `0` inhabitation under general recursion). Termination/totality obligations for verified reactions must be checked separately.
