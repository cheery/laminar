# Specification 003: Backward Horn Safety Verification & Linearity-Preserving Neededness DCE on `LPVM_L`

## Purpose

`CHARTER.md` establishes two foundational promises for Laminar's compiler backend:

1. **Zero translation gap between compilation and verification**: Safety obligations, termination variants, and relational invariants are checked directly on the same deterministic Horn-clause IR (`LPVM_L`, defined in `specs/001-flow-to-lpvm.md`) that feeds optimization and code generation—following Gange, Navas, Schachte, Søndergaard & Stuckey (*TPLP*, 2015) rather than exporting side-channel verification conditions to a disconnected SSA-to-SMT pipeline.
2. **Zero runtime overhead for static proofs and context framing**: Lowering Flow Typing (`λ_F⁰`, *Wilshaw & Hutton, POPL 2027*) into `LPVM_L` relies on relational backward verification to discharge partial operations such as recursive linear lenses (`OQ-001-2` in `specs/001-flow-to-lpvm.md`) and on LPVM's 2-phase relational Boolean neededness analysis to strip unused context parameters and ghost bounds checks without violating `LPVM_L`'s **Linear Single-Consumer Invariant** (`T02`, `T05`).

This specification formalizes:
- Procedure contracts (`requires`, `ensures`, `decreases`), pure logical measures (`μ(v)`), and compile-time `assert_cmp` obligations in `LPVM_L`.
- Bidirectional safety and termination verification over factored complementary guard trees using tight integer Octagons with disequalities (`Oct_≠`), eliminating SSA's Static Single Information (`σ`-node) splitting.
- **Stage-ordered assertion erasure + 2-phase linearity-preserving neededness DCE**, proving **zero-cost verified linear bounds checking** (`pure_observer` collapse) and framed linear passthrough stripping while preserving `effect_root` resource finalizers.
- Deterministic counterexample witness extraction and structured repair diagnostics (`E-VERIFY-*`, conforming to `specs/000-spec-standard.md`).

---

## Formalism & Design

### 1. Contracts, Logical Measures, and Compile-Time Obligations in `LPVM_L`

#### 1.1 Grammar Extension
`LPVM_L` (`specs/001-flow-to-lpvm.md`, Section 2.1) is extended with declarative procedure contracts and zero-output compile-time assertion goals:

```text
Proc       ::= Contract*
               name(v_in₁ : A₁, ..., v_inₘ : Aₘ ; v_out₁ : B₁, ..., v_outₙ : Bₙ) <- Body

Contract   ::= requires  RelFormula          // Precondition over v_in* and μ(v_in*) (default: true)
             | ensures   RelFormula          // Postcondition over v_in*, v_out*, μ(...) (default: true)
             | decreases VarExpr             // Non-negative Int variant for recursive SCCs

Body       ::= Goal* End
End        ::= ε                             // Leaf: all v_out* bound
             | switch_cmp ⊘(x : Scalar, y : Scalar) {
                 true:  Body_pos             // Guard  ⊘(x, y)
                 false: Body_neg             // Guard ¬⊘(x, y)
               }

Goal       ::= ⊙(Val* ; VarTyped*)           // Typed primitive operation
             | name(Val* ; VarTyped*)        // Procedure call
             | assert_cmp ⊘(x : Scalar, y : Scalar)  // Compile-time proof obligation (0 outputs)

⊘          ::= == | != | < | <= | > | >=
RelFormula ::= true | false | Atom | RelFormula ∧ RelFormula
Atom       ::= ⊘(LinTerm, LinTerm)
PosTerm    ::= c | v | μ(v)
LinTerm    ::= PosTerm | v + c | μ(v) + c
VarExpr    ::= LinTerm | PosTerm - PosTerm   // Supports countdown `i_0` and count-up `len(b_0) - i_0`
```

Negation `¬⊘` on binary scalar comparisons is involutive and exact: `¬(==) = (!=)`, `¬(!=) = (==)`, `¬(<) = (>=)`, `¬(<=) = (>)`, `¬(>) = (<=)`, and `¬(>=) = (<)`.

#### 1.2 Pure Logical Measures vs. Capability-Threading Runtime Observers (`T05`)
To reason about linear resources (`¬Unrestricted(R)`) without violating syntactic single consumption:
1. **Logical Measures (`μ(v) : Int`) in Contracts**: Every linear container or zipper type declares pure mathematical measures—such as `len(b)` on `Buf`, `len(xs)` on `List(A)`, and `depth(z)` on `ZipNth`—equipped with non-negativity axioms `μ(v) >= 0` (and `0 <= b <= 1` for `b : Bool`). Mentioning `μ(v_in)` or `μ(v_out)` in `requires`, `ensures`, or `decreases` is purely declarative and consumes **zero** runtime capabilities.
2. **Capability-Threading Observer Primitives in `Body` (`T05`)**: Executable goals never inspect a linear register `b_0` via a 0-output side query that would double-use `b_0`. Instead, observer primitives thread linear ownership explicitly:
   - `len_buf(b_0 : Buf ; n_0 : Int, b_1 : Buf)` consumes `b_0` once, defines `n_0 : Int` (`Unrestricted(Int)`) and `b_1 : Buf`, carries relational postcondition `n_0 == len(b_0) ∧ len(b_1) == len(b_0) ∧ len(b_0) >= 0`, and is classified `pure_observer(b_0 -> b_1)`.
   - `len_list(xs_0 : List(A) ; n_0 : Int, xs_1 : List(A))` behaves identically with `n_0 == len(xs_0) ∧ len(xs_1) == len(xs_0) ∧ len(xs_0) >= 0` and `pure_observer(xs_0 -> xs_1)`.
3. **Compile-Time Semantics of `assert_cmp`**:
   `assert_cmp ⊘(x, y)` is a **static proof obligation**, never a runtime trap or backtracking guard (`T02`). Its inputs `x, y : Scalar` satisfy `Unrestricted(Scalar)`, leaving linear use-counts unchanged. Every `assert_cmp` must be discharged statically during Stage 1 verification and is **erased to zero instructions** in Stage 2; any unproven `assert_cmp` aborts compilation with `E-VERIFY-UNPROVEN-ASSERT`.

#### 1.3 Built-in Primitive Relational Signatures & Effect Classes
Every `LPVM_L` primitive `⊙` declares `(requires_⊙, ensures_⊙, Class_⊙)` where `Class_⊙ ∈ { pure, pure_observer(in_c -> out_c), effect_root }`:

| Primitive `⊙(In* ; Out*)` | `requires_⊙` | `ensures_⊙` | `Class_⊙` |
| :--- | :--- | :--- | :--- |
| `const_int(c ; y : Int)` | `true` | `y == c` | `pure` |
| `const_bool(b ; y : Bool)` | `true` | `y == b` (`0` or `1`) | `pure` |
| `add_int(x, y ; z : Int)` | `true` | `z == x + y` | `pure` |
| `sub_int(x, y ; z : Int)` | `true` | `z == x - y` | `pure` |
| `div_int(x, d ; q : Int)` | `d != 0` | `(d == 1 -> q == x) ∧ (d == -1 -> q == -x) ∧ (x >= 0 ∧ d >= 1 -> 0 <= q <= x)` | `pure` |
| `len_buf(b_0 ; n_0, b_1)` | `true` | `n_0 == len(b_0) ∧ len(b_1) == len(b_0)` | `pure_observer(b_0 -> b_1)` |
| `get_buf(b_0, i_0 ; v_0, b_1)` | `0 <= i_0 ∧ i_0 < len(b_0)` | `len(b_1) == len(b_0)` | `pure_observer(b_0 -> b_1)` |
| `set_buf(b_0, i_0, v_0 ; b_1)` | `0 <= i_0 ∧ i_0 < len(b_0)` | `len(b_1) == len(b_0)` | `pure` |
| `append_int(b_0, x_0 ; b_1)` | `true` | `len(b_1) == len(b_0) + 1` | `pure` |
| `unpack_cons(xs_0 ; h_0, t_0)` | `1 <= len(xs_0)` | `len(xs_0) == len(t_0) + 1 ∧ len(t_0) >= 0` | `pure` |
| `pack_zhere(t_0 ; z_0)` | `true` | `depth(z_0) == 0` | `pure` |
| `pack_znext(h_0, z_0 ; z_1)` | `true` | `depth(z_1) == depth(z_0) + 1` | `pure` |
| `close_handle(h_0 ; )` | `true` | `true` | `effect_root` |

---

### 2. Bidirectional Horn Safety Verification over Factored Guard Trees

#### 2.1 Declarative Weakest Precondition (`WP`) Semantics
For a loop-free factored guard tree `Body` inside procedure `p` and postcondition formula `φ`, `WP(Body, φ)` denotes the weakest condition under which `Body` violates no safety or termination obligation and establishes `φ` at every leaf `ε`:

```text
WP(ε, φ) :=
  φ

WP(assert_cmp ⊘(x, y); Rest, φ) :=
  ⊘(x, y) ∧ WP(Rest, φ)

WP(switch_cmp ⊘(x, y) { true: B_pos, false: B_neg }, φ) :=
  (⊘(x, y) → WP(B_pos, φ)) ∧ (¬⊘(x, y) → WP(B_neg, φ))

WP(⊙(a* ; r*); Rest, φ) :=
  requires_⊙(a*) ∧ ∀r*, μ(r*). (ensures_⊙(a*, r*) → WP(Rest, φ))

WP(q(a* ; r*); Rest, φ) :=
  requires_q(a*) ∧ TermObl_p→q(a*) ∧ ∀r*, μ(r*). (ensures_q(a*, r*) → WP(Rest, φ))
```

where the modular termination obligation `TermObl_p→q(a*)` is:
- `true` if `q` does not belong to `p`'s recursive strongly connected component (SCC) in the call graph;
- `0 <= E_p(v_in*) ∧ 0 <= E_q(a*) ∧ E_q(a*) < E_p(v_in*)` if `p` and `q` share a recursive SCC with declared integer variant `decreases E` (for difference variants `E = X - Y`, strict decrease `X' - Y' < X - Y` decomposes into two 2-variable Octagon cubes `(X' - X <= 0 ∧ Y - Y' <= -1) ∨ (X' - X <= -1 ∧ Y - Y' <= 0)`).

**Why `LPVM_L` Needs Zero SSI `σ`-Nodes**: In SSA-based verifiers, refining variable `x` along true/false branches requires inserting Static Single Information split functions `(x_t, x_f) = σ(x)` at every conditional branch so flow-insensitive variable tables can attach distinct intervals to `x_t` and `x_f`. In `LPVM_L`, every `switch_cmp ⊘(x, y)` scopes complementary guards `⊘(x, y)` and `¬⊘(x, y)` directly over `B_pos` and `B_neg`, and relational equalities (`n_0 == len(b_0)`) refine all equal measures simultaneously in place.

#### 2.2 Relational Abstract Domain `Oct_≠` (Tight Integer Octagons + Disequalities)
Directly computing `WP` purely backward in a convex abstract domain fails because `(⊘(x, y) → P)` is a non-convex disjunction `¬⊘(x, y) ∨ P`, whereas its negation `¬WP` (the **failing state set**, Gange et al., *TPLP* 2015, Sec. 4) distributes cleanly across guard forks:

```text
¬WP(switch_cmp ⊘(x, y) { true: B_pos, false: B_neg }, φ)
  ≡ (⊘(x, y) ∧ ¬WP(B_pos, φ)) ∨ (¬⊘(x, y) ∧ ¬WP(B_neg, φ))
```

Each scalar register `v` and tracked resource measure `μ(r)` is assigned a dimension in `V`. An abstract state in `Oct_≠` is either `⊥` or a pair `(M, Δ)`:
1. **`M` (Tightly Closed Integer Octagon / DBM, Miné, *HOSC* 2006)**: A difference-bound matrix over signed variables `{ +u, -u | u ∈ V }` encoding conjunctions of unit-coefficient two-variable inequalities `±u ± w <= c` (`c ∈ ℤ ∪ {+∞}`). Closure runs Floyd–Warshall shortest paths followed by **tight integer closure** (`M[u, -u] := 2 * ⌊M[u, -u] / 2⌋` and `M[i, j] := min(M[i, j], (M[i, -i] + M[-j, j]) / 2)`). `M = ⊥` iff `M[i, i] < 0` for some `i`.
   - For 3-variable `add_int(x, y ; z)` (`z = x + y`) when neither `x` nor `y` has a singleton interval `[c, c]`, `M` projects `z` using the current tight unary bounds `L_x <= x <= U_x` and `L_y <= y <= U_y` into octagonal differences `L_y <= z - x <= U_y` and `L_x <= z - y <= U_x` (recovering the exact equality `z - x == c` whenever `L_y == U_y == c`, such as `const_int(c ; y)`).
2. **`Δ` (Finite Disequality Set `{ u_1 != w_1 + c_1, ... }`) + Rule `≠-Tighten`**:
   Over `ℤ`, a disequality `u - w != c` interacts with tight DBM bounds `L <= u - w <= U` read from `M`:
   - If `L == c ∧ U == c`: `(M, Δ)` reduces immediately to **`⊥`**.
   - If `L == c`: `u - w >= c` ∧ `u - w != c` over `ℤ` entails `u - w >= c + 1` (`w - u <= -(c + 1)`); strengthen `M`, delete the disequality from `Δ`, and re-run tight closure to fixpoint.
   - Symmetrically, if `U == c`: strengthen `M` with `u - w <= c - 1`, delete from `Δ`, and re-close.

#### 2.3 Two-Sweep Bidirectional Verification & Witness Extraction
For each procedure `p`:
1. **Forward Invariant Sweep**: Initialize `ψ_0 = ⟦requires_p⟧ ⊓ MeasureAxioms(v_in*)` in `Oct_≠`. Propagate `ψ` top-down through each `Goal` (`ψ' = post♯(g, ψ)`) and split at `switch_cmp ⊘(x, y)` into `ψ_pos = ψ ⊓ ⟦⊘(x, y)⟧` and `ψ_neg = ψ ⊓ ⟦¬⊘(x, y)⟧` (pruning any branch where `ψ == ⊥`). For unannotated non-recursive helper procedures, summaries are inferred bottom-up; for unannotated recursive SCCs, Kleene iteration with Octagon widening `∇` computes a sound postcondition over-approximation.
2. **Backward Failure-Cube Sweep**: Every safety/postcondition/termination check at site `ℓ` is decomposed into atomic obligations `ω₁ ∧ ... ∧ ωₖ` (where `¬ωᵢ` is either a single integer inequality, e.g., `¬(i_0 < n_0) ≡ (n_0 - i_0 <= 0)`, an equality `¬(d_0 != 0) ≡ (d_0 == 0)`, or a 2-branch split `¬(x == y) ≡ (x - y <= -1) ∨ (y - x <= -1)`).
   - Seed `err_ℓ = ψ_ℓ ⊓ ⟦¬ωᵢ⟧` in `Oct_≠`.
   - Walk backward from `ℓ` to procedure entry along `ℓ`'s ancestor path `g_1, ..., g_m`, applying existential pre-image `err_{t-1} = pre∃♯(g_t, err_t) ⊓ ψ_{t-1}` (eliminating `g_t`'s output dimensions after conjoining `ensures_{g_t}`).
   - If `err_0 == ⊥`, atomic obligation `ωᵢ` is **proven**.
3. **Deterministic Minimal-Magnitude Witness Extraction**:
   If `err_0 = (M_0, Δ_0) ≠ ⊥` reaches entry (splitting residual `u - w != c ∈ Δ_0` into `(u - w <= c - 1) ∨ (w - u <= -(c + 1))` up to budget `K_split = 16` to eliminate `ℤ`-pigeonhole false alarms):
   - If every split reduces to `⊥`, `ωᵢ` is **proven**.
   - Otherwise, on the first consistent tightly closed `M_0 ≠ ⊥`, instantiate dimensions `d_1, ..., d_k` (`v_in*` and `μ(v_in*)`) greedily in parameter order: compute tight bounds `[L_r, U_r]` conditioned on `σ(d_1..d_{r-1})` and pick `0` if `L_r <= 0 <= U_r`, `L_r` if `L_r > 0`, else `U_r` (`U_r < 0`). By Miné's tight-closure theorem, this assignment is guaranteed valid in `ℤ` without backtracking and yields a minimal concrete counterexample (`d_0 = 0`, `i_0 = -1`, etc.).

---

### 3. Assertion Erasure & Linearity-Preserving Two-Phase Neededness DCE

Verification and dead-code/parameter elimination execute in a strict **3-stage pipeline**:
- **Stage 1**: Bidirectional Horn safety & termination verification (Section 2). Halts on any `E-VERIFY-*` failure.
- **Stage 2**: Verified assertion erasure — delete all `assert_cmp ⊘(x, y)` goals (`0` outputs, `Unrestricted` inputs).
- **Stage 3**: Two-phase interprocedural neededness & carrier-identity elimination (extending Gange et al., *TPLP* 2015, Sec. 5 to linear resources).

#### 3.1 Phase 1 — Bottom-Up Relational Summary Domain (`eff`, Implications, and Carrier Identity)
Because `LPVM_L` replaces Gange et al.'s monolithic state token `st_in -> st_out` with disjoint linear capabilities that may terminate in 0-output finalizers (`close_handle(h_0 ; )`), Phase 1 introduces a virtual pseudo-output **`eff`** representing observable side effects and resource finalization. For each procedure `p(in_1..in_m ; out_1..out_n)`, Phase 1 computes a triple `(has_eff_p, Imp_p, Id_p)` in bottom-up SCC topological order:
1. **`has_eff_p ∈ Bool`** (least fixpoint, starting `false`): `true` iff `p` transitively invokes an `effect_root` primitive.
2. **`Imp_p ⊆ ({eff, out_1, ..., out_n} × {in_1, ..., in_m})`** (least fixpoint in the finite monotonic lattice of 2-literal Horn implications):
   - `(out_j → in_i) ∈ Imp_p`: if caller needs `out_j`, `p` needs `in_i`.
   - `(eff → in_i) ∈ Imp_p`: if `p` executes for its effects (`has_eff_p`), `p` unconditionally needs `in_i` (including inputs feeding `effect_root` goals **and** guard scalars `x, y` of any `switch_cmp` controlling an effectful subtree!).
3. **`Id_p ⊆ ({out_1, ..., out_n} × {in_1, ..., in_m})`** (greatest fixpoint `ν` on recursive SCCs):
   `(out_j ≡_id in_i) ∈ Id_p` iff `A_i = B_j` and along every root-to-leaf path in `p`, `v_out_j` is bound exclusively to `v_in_i` (directly or through `pure_observer` / `Id_q` carrier chains whose other outputs are unneeded in `p`) and `(eff → in_i) ∉ Imp_p` and `∀k ≠ j. (out_k → in_i) ∉ Imp_p`.

#### 3.2 Phase 2 — Top-Down Backward Marking, `pure_observer` Collapse, and Signature Stripping
Seed exported entry procedures with all outputs and `eff` needed (`need = 1`). Walking SCCs top-down and sweeping each `Body` **right-to-left** with live neededness set `N` (seeded from kept head outputs of `p` plus `eff`):
1. **Rule `DCE-EffectRoot`**: At `⊙(a* ; )` with `Class_⊙ = effect_root`, retain the goal and add `vars(a*)` to `N`.
2. **Rule `DCE-PureObserver` (Zero-Cost Verified Linear Bounds Checking)**:
   At `⊙(a* ; r*)` with `Class_⊙ = pure_observer(v_in_c -> v_out_c)` (such as `len_buf(b_0 ; n_0, b_1)`):
   - If **every** non-carrier output `r_k ≠ v_out_c` satisfies `r_k ∉ N`: delete `⊙(a* ; r*)` completely, rewrite `[v_out_c ↦ v_in_c]` across the already-swept suffix and head outputs of `Body` (allowing a head output of an exported procedure to coalesce directly onto `v_in_c` with zero goals), and if `v_out_c ∈ N`, transfer neededness `N := (N \ {v_out_c}) ∪ {v_in_c}`.
   - Otherwise (`∃r_k ≠ v_out_c. r_k ∈ N`), retain `⊙(a* ; r*)` and add `vars(a*)` to `N`.
3. **Rule `DCE-PureGoal`**: At `⊙(a* ; r*)` with `Class_⊙ = pure`, if `r* ∩ N = ∅`, delete the goal (`Unrestricted` dead computation); otherwise retain it and add `vars(a*)` to `N`.
4. **Rule `DCE-CarrierId` (Framed Linear Passthrough Stripping)**:
   At call `q(a_1..a_m ; r_1..r_n)`: for every `(out_j ≡_id in_i) ∈ Id_q`, substitute `[r_j ↦ a_i]` in the caller suffix and mark output `j` unneeded at this call site (`r_j ∉ N`). After intersecting across all reachable call sites of internal procedure `q`:
   - Strip `(in_i, out_j)` pairs in `Id_q`.
   - Strip any output `out_k` with `Unrestricted(B_k)` that is never in `N` across callers, and strip any input `in_l` with `Unrestricted(A_l)` not implied by any kept output or `eff` in `Imp_q`.
   - Delete a call `q(...)` altogether iff `¬has_eff_q` and zero kept outputs of `q` are in `N`.
5. **Rule `DCE-LinGuard` (Linearity Safety Guardrail)**:
   Standalone dropping of any linear input or output (`¬Unrestricted(T)`) outside a matched `(in_i, out_j) ∈ Id_q` or `pure_observer(v_in_c -> v_out_c)` carrier rewrite is statically forbidden.

**Theorem (Preservation of `LPVM_L` Linear Single-Consumer Invariant)**: If `P` satisfies exact single consumption of linear registers before Stage 2, then Stages 2 and 3 preserve exact single consumption on every root-to-leaf path: `Unrestricted` deletions touch zero linear registers, `DCE-EffectRoot` and `has_eff` retain all linear finalizers, and `DCE-PureObserver` / `DCE-CarrierId` replace `(1 use of b_0 defining b_1) + (1 downstream use of b_1)` with `(1 downstream use of b_0)` (`1 + 1 - 1 = 1`).

---

### 4. Counterexample-Guided Structured Repair Diagnostics

Every verification rejection emits the canonical `Diagnostic` record (`specs/000-spec-standard.md`) under one of four codes:

1. **`E-VERIFY-DIV-BY-ZERO`**: Unproven `d != 0` on `div_int(x, d ; q)`. Reports the minimal entry witness driving `d = 0` and proposes either wrapping in `switch_cmp !=(d, 0)` or strengthening `requires`.
2. **`E-VERIFY-UNPROVEN-ASSERT`**: Unproven `assert_cmp ⊘(x, y)`. Reports the entry/measure witness violating `⊘(x, y)` and proposes strengthening `requires`, correcting the index/offset arithmetic, or converting the static `assert_cmp` into a runtime `switch_cmp`.
3. **`E-VERIFY-PRECOND-UNMET`**: Unproven callee/primitive `requires` conjunct at call site `q(a* ; r*)` (including `get_buf`, `set_buf`, `unpack_cons`). Reports the caller entry witness, names the violated `requires` clause of `q`, and proposes guarding the call or propagating the precondition to the caller.
4. **`E-VERIFY-NONTERMINATING-RECURSION`**: Missing `decreases E` on a verified recursive SCC, or unproven `0 <= E(a*) ∧ E(a*) < E(v_in*)` at a recursive call. Reports the concrete witness alongside `(variant_curr, variant_next)` and proposes decrementing the recursive argument or switching `decreases` to a structural measure (`len(xs_0)`).

---

## Positive Examples

### POS-01: Path-Sensitive Division-by-Zero & Postcondition Discharge Across `switch_cmp`
- **Input (`LPVM_L`)**:
  ```text
  requires x_0 >= 0
  ensures  out_0 >= 0
  clamped_ratio(x_0 : Int, a_0 : Int ; out_0 : Int) <-
    add_int(a_0, 1 ; d_0 : Int),
    switch_cmp <=(d_0, 0) {
      true:
        const_int(0 ; out_0 : Int)
      false:
        div_int(x_0, d_0 ; out_0 : Int)
    }.
  ```
- **Bidirectional Verification Trace**:
  1. Forward state before `switch_cmp`: `ψ_1 = (x_0 >= 0 ∧ d_0 - a_0 == 1)`.
  2. `true` branch: `ψ_pos = ψ_1 ∧ (d_0 <= 0)`; after `const_int`, `out_0 == 0`. Negated postcondition `out_0 <= -1` meets `out_0 == 0` -> `⊥` (discharged).
  3. `false` branch: `ψ_neg = ψ_1 ∧ ¬(d_0 <= 0) = ψ_1 ∧ (d_0 >= 1)` (refined directly on `d_0` with zero SSI `σ`-nodes).
     - `div_int` safety obligation `d_0 != 0`: negated `err = (d_0 == 0)` meets `d_0 >= 1` -> `⊥` (discharged).
     - Leaf `ensures out_0 >= 0`: `div_int` under `x_0 >= 0 ∧ d_0 >= 1` ensures `0 <= out_0 <= x_0`; negated `out_0 <= -1` -> `⊥` (discharged).
- **Expected Result**: Verified cleanly; all runtime goals retained (`out_0` needed).

### POS-02: Total Verification of Recursive Linear Lens `nth_buf_get` (`OQ-001-2`)
- **Input (`LPVM_L` from `specs/001-flow-to-lpvm.md`, `POS-04`)**:
  ```text
  requires  0 <= i_0 ∧ i_0 < len(xs_0)
  ensures   depth(z_out) == i_0
  decreases i_0
  nth_buf_get(xs_0 : List(Buf), i_0 : Int ; focus : Buf, z_out : ZipNth) <-
    switch_cmp ==(i_0, 0) {
      true:
        unpack_cons(xs_0 ; focus : Buf, t_0 : List(Buf)),
        pack_zhere(t_0 ; z_out : ZipNth)
      false:
        unpack_cons(xs_0 ; h_0 : Buf, t_0 : List(Buf)),
        sub_int(i_0, 1 ; i_1 : Int),
        nth_buf_get(t_0, i_1 ; focus : Buf, z_sub : ZipNth),
        pack_znext(h_0, z_sub ; z_out : ZipNth)
    }.
  ```
- **Verification Trace**:
  1. Entry `ψ_0`: `0 <= i_0`, `i_0 - len(xs_0) <= -1`, `len(xs_0) >= 0`. Tight DBM closure derives `len(xs_0) >= 1`.
  2. `true` (`i_0 == 0`): `unpack_cons` obligation `1 <= len(xs_0)` holds (`len(xs_0) <= 0` meets `len(xs_0) >= 1` -> `⊥`); `pack_zhere` gives `depth(z_out) == 0 == i_0` (discharging `ensures`).
  3. `false` (`i_0 != 0`): Rule `≠-Tighten` combines `0 <= i_0` with `(i_0 != 0) ∈ Δ` to tighten **`i_0 >= 1`** in `M` with zero splits!
     - `unpack_cons`: `1 <= len(xs_0)` holds (`⊥`), adding `len(xs_0) - len(t_0) == 1 ∧ len(t_0) >= 0`.
     - `sub_int`: adds `i_1 - i_0 == -1`. Tight closure derives `0 <= i_1`, `i_1 - len(t_0) <= -1` (`i_1 < len(t_0)`), and `i_1 - i_0 <= -1` (`i_1 < i_0`).
     - Recursive `nth_buf_get(t_0, i_1 ; ...)`: both `requires` (`0 <= i_1 ∧ i_1 < len(t_0)`) and `decreases` (`0 <= i_1 ∧ i_1 < i_0`) reduce to `⊥`!
     - Inductive `ensures`: `depth(z_sub) == i_1` and `depth(z_out) == depth(z_sub) + 1` give `depth(z_out) == i_1 + 1 == i_0` (`⊥`).
- **Expected Result**: Discharges partiality (`OQ-001-2`), memory/index safety, and termination with zero runtime list-empty branches.

### POS-03: Zero-Cost Verified Linear Bounds Checking (`assert_cmp` Erasure + `pure_observer` Collapse)
- **Input (`LPVM_L`)**:
  ```text
  requires 1 <= len(b_0)
  ensures  len(b_out) == len(b_0)
  write_head_checked(b_0 : Buf, v_0 : Int ; b_out : Buf) <-
    len_buf(b_0 ; n_0 : Int, b_1 : Buf),
    const_int(0 ; idx_0 : Int),
    assert_cmp <(idx_0, n_0),
    set_buf(b_1, idx_0, v_0 ; b_out : Buf).
  ```
- **3-Stage Pipeline Trace**:
  1. **Stage 1 (Verify)**: `ψ` after `const_int` has `1 <= len(b_0)`, `n_0 == len(b_0)`, `len(b_1) == len(b_0)`, `idx_0 == 0`. Discharges `assert_cmp <(idx_0, n_0)` (`0 < n_0`), `set_buf` `requires 0 <= idx_0 ∧ idx_0 < len(b_1)`, and `ensures len(b_out) == len(b_0)`.
  2. **Stage 2 (Erase Assertions)**: Deletes `assert_cmp <(idx_0, n_0)`, leaving `n_0 : Int` with `0` uses.
  3. **Stage 3 (Neededness DCE)**: Seed `N = {b_out, eff}`. Sweeping `set_buf` yields `N = {b_1, idx_0, v_0, eff}`. At `len_buf(b_0 ; n_0, b_1)`, observer output `n_0 ∉ N`! Rule `DCE-PureObserver` deletes `len_buf`, substitutes `[b_1 ↦ b_0]` into `set_buf`, and updates `N = {b_0, idx_0, v_0, eff}`.
- **Optimized `LPVM_L` Output**:
  ```text
  write_head_checked(b_0 : Buf, v_0 : Int ; b_out : Buf) <-
    const_int(0 ; idx_0 : Int),
    set_buf(b_0, idx_0, v_0 ; b_out : Buf).
  ```
  *(Zero runtime `len_buf` query, zero branch instructions, and `b_0` retains exact linear use-count `1`.)*

### POS-04: Interprocedural Neededness Stripping Framed Linear Contexts While Preserving `effect_root`
- **Input (`LPVM_L` Module)**:
  ```text
  audit_close(h_0 : Handle, tag_0 : Int ; status_0 : Int) <-
    close_handle(h_0 ; ),
    add_int(tag_0, 1 ; status_0 : Int).

  branch_step(flag_0 : Bool, x_0 : Int, cfg_0 : !Bytes, z_0 : Buf, h_0 : Handle ; r_0 : Int, z_out : Buf) <-
    audit_close(h_0, x_0 ; unused_st : Int),
    switch_cmp ==(flag_0, 1) {
      true:
        add_int(x_0, 10 ; r_0 : Int),
        len_buf(z_0 ; ghost_n : Int, z_out : Buf)
      false:
        sub_int(x_0, 10 ; r_0 : Int),
        len_buf(z_0 ; ghost_m : Int, z_out : Buf)
    }.

  export_entry(flag_0 : Bool, x_0 : Int, cfg_0 : !Bytes, b_0 : Buf, h_0 : Handle ; b_2 : Buf) <-
    branch_step(flag_0, x_0, cfg_0, b_0, h_0 ; r_0 : Int, b_1 : Buf),
    append_int(b_1, r_0 ; b_2 : Buf).
  ```
- **Two-Phase Neededness Trace**:
  1. **Phase 1 Summaries**:
     - `audit_close`: `has_eff = true`, `Imp = { eff → h_0, status_0 → tag_0 }`, `Id = ∅`.
     - `branch_step`: Inside both branches, `ghost_n` and `ghost_m` are unused (`∉ N`), so `DCE-PureObserver` collapses both `len_buf` calls to `z_out = z_0`! Thus `has_eff = true`, `Imp = { eff → h_0, r_0 → flag_0, r_0 → x_0 }`, and **`Id = { (z_out ≡_id z_0) }`** (`cfg_0 : !Bytes` is implied by nothing).
  2. **Phase 2 Top-Down Specialization**:
     - In `branch_step`, `unused_st ∉ N`, but `has_eff(audit_close) = true` retains the call `audit_close`; across all call sites `status_0` is unneeded, stripping `status_0`, `add_int`, and `tag_0` from `audit_close` while **retaining `close_handle(h_0 ; )`** via `eff → h_0`!
     - In `export_entry`, Rule `DCE-CarrierId` substitutes `[b_1 ↦ b_0]` into `append_int(b_0, r_0 ; b_2)` and strips `(z_0 : Buf ; z_out : Buf)` plus unused `cfg_0 : !Bytes` (`Unrestricted(!Bytes)`) from `branch_step`.
- **Optimized `LPVM_L` Output**:
  ```text
  audit_close_dce(h_0 : Handle ; ) <-
    close_handle(h_0 ; ).

  branch_step_dce(flag_0 : Bool, x_0 : Int, h_0 : Handle ; r_0 : Int) <-
    audit_close_dce(h_0 ; ),
    switch_cmp ==(flag_0, 1) {
      true:  add_int(x_0, 10 ; r_0 : Int)
      false: sub_int(x_0, 10 ; r_0 : Int)
    }.

  export_entry(flag_0 : Bool, x_0 : Int, cfg_0 : !Bytes, b_0 : Buf, h_0 : Handle ; b_2 : Buf) <-
    branch_step_dce(flag_0, x_0, h_0 ; r_0 : Int),
    append_int(b_0, r_0 ; b_2 : Buf).
  ```
  *(Every linear capability—`h_0` finalized in `close_handle` and `b_0` mutated in `append_int`—retains exact syntactic use-count `1`.)*

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unguarded Division by Zero Across Arithmetic Offset (`E-VERIFY-DIV-BY-ZERO`)
- **Invalid Input (`LPVM_L`)**:
  ```text
  scale_offset(x_0 : Int, a_0 : Int ; q_0 : Int) <-
    add_int(a_0, 1 ; d_0 : Int),
    div_int(x_0, d_0 ; q_0 : Int).
  ```
- **Backward Failure Trace**: Negated `div_int` precondition `err_2 = (d_0 == 0)` steps backward across `add_int(a_0, 1 ; d_0)` (`d_0 - a_0 == 1`) to entry `err_0 = (a_0 == -1)`, yielding minimal witness `x_0 = 0, a_0 = -1` (`d_0 = 0`).
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-VERIFY-DIV-BY-ZERO] div_bad.lam:3:5
    violation:  Primitive `div_int(x_0, d_0 ; q_0)` requires `d_0 != 0`, but entry witness `x_0 = 0, a_0 = -1` produces `d_0 = 0` via `add_int(a_0, 1 ; d_0)`.
    repair:     (1) Guard `div_int` inside `switch_cmp !=(d_0, 0)` with an explicit zero-divisor fallback branch; OR (2) add procedure contract `requires a_0 != -1` (or `requires a_0 >= 0`).
    blind_spot: Proves divisor non-zero over mathematical integers `ℤ`; signed `MIN_INT / -1` fixed-width overflow is not checked until machine-width lowering.
  ```

### NEG-02: Off-by-One Static Assertion on Linear Buffer (`E-VERIFY-UNPROVEN-ASSERT`)
- **Invalid Input (`LPVM_L`)**:
  ```text
  requires 0 <= i_0 ∧ i_0 <= len(b_0)
  check_slot_buggy(b_0 : Buf, i_0 : Int ; b_1 : Buf) <-
    len_buf(b_0 ; n_0 : Int, b_1 : Buf),
    assert_cmp <(i_0, n_0).
  ```
- **Backward Failure Trace**: Negated assertion `i_0 >= n_0` stepped across `len_buf` (`n_0 == len(b_0) ∧ len(b_0) >= 0`) conjoined with `requires` (`0 <= i_0 <= len(b_0)`) yields `0 <= i_0 == len(b_0)`, extracting minimal witness `i_0 = 0, len(b_0) = 0` (`n_0 = 0`).
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-VERIFY-UNPROVEN-ASSERT] bounds_off_by_one.lam:4:5
    violation:  Compile-time assertion `assert_cmp <(i_0, n_0)` fails for entry witness `i_0 = 0, len(b_0) = 0` (`n_0 = 0`), permitted by weak precondition `i_0 <= len(b_0)`.
    repair:     (1) Tighten `requires` from `i_0 <= len(b_0)` to strict upper bound `0 <= i_0 ∧ i_0 < len(b_0)`; OR (2) replace `assert_cmp <(i_0, n_0)` with runtime `switch_cmp <(i_0, n_0)` handling the boundary `i_0 == n_0`.
    blind_spot: Tracks buffer length `len(b_0)` structurally; does not verify initialized payload values inside `b_0`.
  ```

### NEG-03: Unmet Callee Precondition on Recursive Linear Lens Call (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input (`LPVM_L`)**:
  ```text
  requires i_0 < len(xs_0)
  focus_missing_lower_bound(xs_0 : List(Buf), i_0 : Int ; focus : Buf, z_out : ZipNth) <-
    nth_buf_get(xs_0, i_0 ; focus : Buf, z_out : ZipNth).
  ```
- **Backward Failure Trace**: Callee `nth_buf_get` requires `0 <= i_0 ∧ i_0 < len(xs_0)`. Negating the first conjunct (`i_0 <= -1`) under caller `ψ_0 = (i_0 < len(xs_0) ∧ len(xs_0) >= 0)` yields `i_0 <= -1 ∧ len(xs_0) >= 0`, extracting minimal witness `i_0 = -1, len(xs_0) = 0`.
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] focus_bad.lam:3:5
    violation:  Call to `nth_buf_get(xs_0, i_0 ; ...)` violates callee precondition `0 <= i_0` under caller entry witness `i_0 = -1, len(xs_0) = 0`.
    repair:     (1) Strengthen caller contract to `requires 0 <= i_0 ∧ i_0 < len(xs_0)`; OR (2) guard the call with `switch_cmp <=(0, i_0)` before invoking `nth_buf_get`.
    blind_spot: Modular call checking relies on `nth_buf_get`'s declared contract rather than inlining unbounded recursive bodies.
  ```

### NEG-04: Non-Decreasing Variant in Recursive Handle Retry (`E-VERIFY-NONTERMINATING-RECURSION`)
- **Invalid Input (`LPVM_L`)**:
  ```text
  requires  0 <= retries_0
  decreases retries_0
  poll_retry_stutter(retries_0 : Int, h_0 : Handle ; h_out : Handle) <-
    switch_cmp ==(retries_0, 0) {
      true:
        touch_handle(h_0 ; h_out : Handle)
      false:
        touch_handle(h_0 ; h_1 : Handle),
        poll_retry_stutter(retries_0, h_1 ; h_out : Handle)
    }.
  ```
- **Backward Failure Trace**: On `false`, `retries_0 >= 1` (`≠-Tighten` on `0 <= retries_0 ∧ retries_0 != 0`), so recursive `requires 0 <= retries_0` holds, **but** termination obligation `retries_next < retries_curr` (`retries_0 < retries_0`) negates to `retries_0 - retries_0 >= 0`, reaching entry as `retries_0 >= 1` with minimal witness `retries_0 = 1` (`variant_curr = 1, variant_next = 1`).
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-VERIFY-NONTERMINATING-RECURSION] retry_loop.lam:9:9
    violation:  Recursive call `poll_retry_stutter(retries_0, h_1 ; h_out)` fails `decreases retries_0`: for entry witness `retries_0 = 1`, `variant_next = 1` is not strictly less than `variant_curr = 1` (starving linear consumer of `h_out : Handle`).
    repair:     (1) Decrement the counter via `sub_int(retries_0, 1 ; retries_1 : Int)` on the `false` branch and pass `retries_1` to `poll_retry_stutter`; OR (2) declare a `decreases` expression over an argument that strictly decreases on every recursive path.
    blind_spot: Proves intra-procedure termination for the recursive SCC; does not bound cross-tag reactor logical-action microstep chains (`T03`).
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-003-1 (Mandatory Contracts vs. Widened Fixpoint Inference on Recursive SCCs)**: Non-recursive compiler-generated join continuations (`join_k` in `specs/001-flow-to-lpvm.md`) require zero annotations because forward/backward `Oct_≠` propagation is exact across finite call DAGs. For recursive user procedures, Octagon Kleene iteration with widening `∇` can infer postconditions automatically when `ensures` is omitted, **but** widening can drop tight upper bounds needed by callers and cannot invent termination variants. **Default stance**: require explicit `requires` (when non-trivial) and `decreases` on recursive procedures in verified modules, while inferring contracts automatically for all non-recursive helpers.
- **Open Question OQ-003-2 (Unbounded `ℤ` vs. Fixed-Width Machine Integer Overflow)**: `Oct_≠` currently models `Int` over mathematical integers `ℤ`. Before native backend lowering, Laminar must choose between (a) emitting implicit `MIN_I64 <= res <= MAX_I64` range obligations (`E-VERIFY-INT-OVERFLOW`) on `add_int` / `sub_int` for verified fixed-width types, or (b) keeping `Int` checked/arbitrary-precision by default and exposing explicit `I64` / `WrappingI64` scalars.
- **Blind Spot**:
  1. **Non-linear arithmetic & `>= 3`-variable linear constraints**: `Oct_≠` decides unit-coefficient two-variable constraints (`±u ± w <= c`) plus disequalities. Non-linear operations (`x * y`, variable modulus `x % d`, bitwise ops) and multi-coefficient invariants (`2*x + 3*y - z <= 5`, which require full Convex Polyhedra) are soundly abstracted to interval bounds or `⊤`, which may reject valid non-linear programs (`E-VERIFY-*` false alarms) but **never** accepts an unsafe execution.
  2. **Quantified container element properties**: Logical measures (`len(b)`, `depth(z)`) verify structural bounds and zipper depths, **not** universally quantified payload invariants (`∀k. 0 <= k < len(b) -> b[k] > 0`).
  3. **Cross-tag Reactor Zeno loops (`T03`)**: Discharging `decreases` guarantees every single-tag `LPVM_L` reaction/procedure call terminates in finitely many steps, **not** that a reactor stops scheduling future zero-delay logical actions across superdense microsteps `(t, 0), (t, 1), ...`.
