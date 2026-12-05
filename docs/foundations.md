# Technical Foundations & Cross-Pillar Synthesis

This document distills the exact formalisms, invariants, and open seams of Laminar's three foundational pillars so future sessions inherit a self-contained mathematical baseline without re-deriving basic definitions.

## Bibliographic Baseline

1. **Flow Typing**: Sky Wilshaw and Graham Hutton, *"Flow Typing: A New Lens on Linearity,"* *Proceedings of the ACM on Programming Languages* (*PACMPL*), Vol. 11, No. POPL, Article 21, January 2027 (DOI: `10.1145/3871723`).
2. **LPVM / LP Form**: Graeme Gange, Jorge A. Navas, Peter Schachte, Harald Søndergaard, and Peter J. Stuckey, *"Horn Clauses as an Intermediate Representation for Program Analysis and Transformation,"* *Theory and Practice of Logic Programming* (*TPLP*), Vol. 15, Issues 4–5 (ICLP 2015), pp. 526–542, 2015.
3. **Reactor Model (Foundational Paper)**: Marten Lohstroh, Íñigo Íncer Romeo, Andrés Goens, Patricia Derler, Jeronimo Castrillon, Edward A. Lee, and Alberto Sangiovanni-Vincentelli, *"Reactors: A Deterministic Model for Composable Reactive Systems,"* in *Cyber Physical Systems. Model-Based Design* (CyPhy 2019 / WESE 2019), LNCS Vol. 11971, pp. 59–85, Springer, 2020 (DOI: `10.1007/978-3-030-41131-2_4`).
4. **Reactor Model (Extended Formalism & Lingua Franca)**: Hendrik Marten Frank Lohstroh, *"Reactors: A Deterministic Model of Concurrent Computation for Reactive Systems,"* Ph.D. Dissertation, EECS Department, UC Berkeley, Technical Report No. UCB/EECS-2020-235, December 21, 2020.

---

## Pillar 1: Flow Typing (`λ_F`)

### Core Representation
- **Heterogeneous linear lens macro** in intuitionistic linear lambda calculus `λ_L`:
  `(S, S') ⇸ (A, A') := S ⊸ (A ⊗ (A' ⊸ S'))`
  Extracts focus `A` together with a linear residual `A' ⊸ S'` that reconstructs updated `S'` once given `A'`.
- **Stateful contexts**: `Γ ::= ∅ | Γ, x : A | Γ, x†`
  - `x : A` is **live** (holds plain type `A`); `x†` is **dead** (consumed, name retained in scope to prevent capture/escape and allow rebinding/resurrection).
  - **Scope invariant**: Every judgment `Γ₁ ⊢ ... ⊣ Γ₂` has the exact same domain of variable names in `Γ₁` and `Γ₂`.
  - **Context erasure `(-)°`**: `(∅)° = 1`, `(Γ, x : A)° = Γ° ⊗ A°`, `(Γ, x†)° = Γ°`.
- **Two judgment forms**:
  - Linear term `Γ₁ ⊢ t : A ⊣ Γ₂` denotes `(Γ₁°, Γ₂°) ⇸ (A°, 1) ≃ Γ₁° ⊸ (A° ⊗ Γ₂°)`.
  - Lens term `Γ₁ ⊢ u : A/B ⊣ Γ₂` (written `~u` in meta-term positions) denotes `(Γ₁°, Γ₂°) ⇸ (A°, B°) = Γ₁° ⊸ (A° ⊗ (B° ⊸ Γ₂°))`.
  - Note: Flow types `A/B` may appear **only** as function domains/codomains (`T ⊸ T'`) and lens judgments—never nested inside `⊗, ⊕, &, !` (data structures never store borrowed references).

### Key Typing Mechanics & Subtleties
- **Variable rules**:
  - Destructive use (`Flow-Var`): `Γ, x : A ⊢ x : A ⊣ Γ, x†`
  - Non-destructive / typestate-mutating view (`FVar-Live`): `Γ, x : A ⊢ x : A/A' ⊣ Γ, x : A'`
  - Resurrection of dead variable (`FVar-Dead`): `Γ, x† ⊢ x : 1/A' ⊣ Γ, x : A'`
- **Linear swap assignment (`Assign`)**: `Γ₁ ⊢ t : B ⊣ Γ₂` and `Γ₂ ⊢ u : A/B ⊣ Γ₃` give `Γ₁ ⊢ (u := t) : A ⊣ Γ₃` (evaluates `t` first, swaps `B` into `u`, returns old `A`; if `u` is `x†`, returns `* : 1`).
- **Sequential threading vs. disjoint splitting**:
  - Application (`⊸-E`), `let x = t in s`, tensor pairing `(t₁, t₂)`, and linear `case` thread contexts strictly left-to-right (`Γ₁ → Γ₂ → Γ₃`) with **no context splitting**. Consequently, `let x = t in s` is **not** equivalent to `(λx. s) t`.
  - Closures (`⊸-I`, `/⊸-I`) and lazy additives (`&-I`) **split** the context (`Γ₁, Γ₂`): captured variables `Γ₂` are consumed inside the closure (`Γ₂†` at body exit) and marked `Γ₂†` outside. **Closures own their captures and can never hold borrows.**
  - Flow pattern-matching (`let (x, y) = ~u in s`, `case ~u of ...`) splits `Γ₁, Γ₃`: variables in `Γ₁` backing `~u` remain locked until pattern variables `x', y'` reconstruct the updated scrutinee at block exit.
- **No currying of flow functions**: `(A/A' ⊸ B/B')` cannot be curried across multiple flow arguments; multi-flow signatures bundle inputs as `(A ⊗ B)/(A' ⊗ B') ⊸ T`.
- **Existential / first-order lens decomposition (`Lens` rule)**:
  `Γ₁ ⊢ t₁ : A ⊣ Γ₂` and `Γ₂, x : A' ⊢ t₂ : 1 ⊣ Γ₃, x†` yield `Γ₁ ⊢ (lens x <- t₁ in t₂) : A/A' ⊣ Γ₃`, matching Riley's existential optic `∃R. (S ⊸ A ⊗ R) ⊗ ((A' ⊗ R) ⊸ S')` with intermediate context `Γ₂` as first-order residual `R`.
- **Open problems from Wilshaw & Hutton (2027)**:
  1. Standard Hindley–Milner inference breaks because a single variable `x` changes type across transitions (`x : A ↦ x† ↦ x : B`), leaving intermediate flow endpoints unconstrained without bidirectional/elaborated rules.
  2. Naive context-tuple translation introduces ~5x administrative redex bloat unless unchanged variables are framed out (`Lemma 5.13` Frame Rule).
  3. Read-only access (`A/A`) still requires exclusive sequential threading unless `!A` (duplicable plain data) or an IR-level read-only borrow optimization is used.

---

## Pillar 2: LPVM (`LP Form`)

### Core Representation
- **Syntax**: Programs consist of procedures (`Proc -> Clause*`), where each `Clause` has the form:
  `Name(InVar* ; OutVar*) <- Goal*`
  and each `Goal` is a primitive op `⊙(Val* ; Var*)`, binary comparison guard `⊘(Val, Val ; )`, or procedure call `Name(Val* ; Var*)`.
- **No `φ`-nodes, basic blocks, jumps, or `return`**: Loops are tail-recursive procedures; joins are multiple clauses/callers targeting a shared head; multi-output signatures (`Var* ; Var*`) avoid tuple boxing.
- **Strict determinism (zero backtracking)**:
  Every guard `⊘(x, y ; )` in a clause is paired with a sibling clause sharing the exact prefix and beginning the suffix with the complementary guard `¬⊘(x, y ; )` (stored internally as a **factored guard tree**). Exactly one path succeeds per input; execution never backtracks.
- **Single-modedness & clause-local SSA**:
  Variables are free before their single definition (head input or goal output) and ground thereafter—no unification or pointer dereferencing.

### Analysis & Optimization Power
- **Bidirectional Horn semantics**: Logically, a clause body is an unordered conjunction `g₁ ∧ ... ∧ gₙ` under standard `T_P` least-fixpoint semantics. Forward abstract interpretation gains path sensitivity from explicit guards; backward verification walks goals right-to-left to discharge safety obligations without SSI `σ`-nodes; relational domains (e.g., Octagons) project cleanly at call boundaries.
- **Two-phase relational neededness DCE**:
  1. Bottom-up SCC fixpoint computes Boolean implication summaries (`out_j → in_i`: "if `out_j` is needed on exit, `in_i` is needed on entry").
  2. Top-down backward sweep eliminates dead goals and **strips unneeded input/output parameters across procedure signatures** (automatically recovering pure predicates when threaded state is unused).
- **Bottleneck in Gange et al. (2015)**: All heap and I/O mutations thread a single monolithic state variable `st -> st'`, artificially serializing independent stateful computations.

---

## Pillar 3: The Reactor Model

### Core Representation & Determinism
- **Superdense logical time**: Tags `g = (t, m) ∈ T × N` (`t` integer metric time, `m` causal microstep index) ordered lexicographically.
- **Reactor tuple**: `r = (I, O, A, S, N, M, R, P, {•, ⋄})` with pairwise-disjoint state `S(r)` across reactor instances, ephemeral ports `I, O` (reset to absent `ε` each tag), logical/physical actions `A`, reactions `N` totally ordered within each reactor by priority `P(n) ∈ Z⁺` (or `*` if stateless), mutations `M` (`P(m) ∈ Z⁻`), child reactors `R`, and startup/shutdown triggers `{•, ⋄}`.
- **Lexical causality contract**: Each reaction `n = (D, T, B, D^∨, H, Δ, B_Δ)` explicitly declares readable sources `D`, triggers `T`, writable port effects `D^∨`, and schedulable future actions `H`.
- **Static precedence DAG `γ_N(r)` & causality interfaces `δ_r`**:
  Edges combine port writer-to-reader chains, intra-reactor priorities `P(n') < P(n)`, and mutation-before-child ordering. Any cycle in `γ_N(r)` is an algebraic causality loop and is **statically rejected**. Logical actions always incur a minimum delay of at least `(0, 1)` microstep, breaking instantaneous feedback cycles.
- **Banach fixed-point determinism**: Over the generalized ultrametric on tag prefixes, acyclicity of `γ_N(r)` makes `K`-step composition strictly contracting, guaranteeing a **unique fixed point**: observable port signals are identical across any worker-thread count or parallel schedule.

### Ownership & Verification Gaps in Existing Reactor Compilers
- **Black-box reaction bodies**: Lingua Franca splices unparsed target-language code `{= ... =}`, relying on host-language discipline to prevent escaped state pointers or hidden global state.
- **Port fan-out hazard**: When an output port feeds multiple concurrent downstream reactions, mutation by one reader would race. Existing runtimes fall back to runtime reference counting (`reactor-c`) or runtime copy-on-write smart pointers (`reactor-cpp`), eliding copies only when 1-to-1 topology allows `unique_ptr` transfer.
- **Stuttering Zeno loops**: Infinite microstep chains `(t, 0), (t, 1), (t, 2), ...` via zero-delay logical actions are Turing-undecidable in general and require explicit boundedness/termination obligations when proving liveness.

---

## The Three Design Seams for Laminar

1. **Seam A — Lowering `λ_F` into LPVM (`card:C-001`)**:
   - Map live context `Γ°` directly to LPVM unboxed `(InVar* ; OutVar*)` lists; dead `x†` erases to zero registers.
   - Replace LPVM's monolithic `st` with disjoint linear values/capabilities so independent stateful goals form parallelizable Horn conjunctions.
   - Lower general lenses `u : A/B` via existential decomposition (`Lens` rule) into first-order extract/reconstruct LPVM goals rather than heap-allocated `B ⊸ Γ₂` closures, relying on LPVM's zero-backtracking guard trees to justify in-place destructive updates and LPVM neededness analysis to eliminate framed untouched context variables.
2. **Seam B — Typing Reactors with `λ_F` (`card:C-002`)**:
   - Give every reaction body a first-class Laminar Flow Type over its declared reactor state (`s : S/S'`), read-only/sharable inputs (`!A` or borrowed `A/A` within the tag), 1-to-1 linear move ports (`A`, consumed on `set` so `v ↦ v†`), and action payloads.
   - Reject fan-out of non-`!` linear port types statically with a structured repair diagnostic suggesting either explicit linear cloning, `1-to-1` topology, or `!A` promotion.
3. **Seam C — Whole-Step Horn Verification**:
   - Because `γ_N(r)` is a static DAG and reactor states `S(rᵢ)` are disjoint, compose all reactions at tag `g = (t, m)` into a composite deterministic Horn clause `Step(States_in, Events_in ; States_out, Actions_out)` amenable to relational inductive invariant checking.
