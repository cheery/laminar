# Laminar Charter

**Laminar** is an experimental programming language designed from first principles to be **written by AI agents, proven by machine, and audited by humans**.

## Why Laminar Exists

Mainstream programming languages (Python, Rust, C++) optimize for human typing ergonomics and human working memory. When autonomous or semi-autonomous AI agents write software in those languages, three structural failure modes dominate:

1. **Unchecked "almost-right" logic**: Traditional compilers separate compilation IR (SSA) from verification IR (Horn clauses / SMT), leaving semantic bugs to incomplete unit tests.
2. **Resource and aliasing syntax friction**: Rust eliminates aliasing bugs, but explicit lifetime parameters, reborrows, and borrow-checker puzzles consume disproportionate LLM context and token budgets; garbage collection sacrifices deterministic resource control.
3. **Nondeterministic concurrency**: Threads, locks, async/await races, and actor message-arrival nondeterminism produce Heisenbugs that unit tests cannot reliably reproduce, breaking automated agent feedback loops.

Laminar asks: **What does a programming language look like when invalid states are largely unrepresentable, execution is deterministic by construction, compilation and verification share one intermediate representation, and compiler errors are structured repair instructions for an agent?**

## The Three Technical Pillars

1. **Flow Typing** *(Wilshaw & Hutton, POPL 2027)*
   Models non-destructive and typestate-updating variable usage as **heterogeneous linear lenses over stateful typing contexts** (`Γ₁ ⊢ t : A ⊣ Γ₂` and `Γ₁ ⊢ u : A/B ⊣ Γ₂`). This solves the classic "threading problem" of linear types—yielding static linear memory and resource safety without Rust-style lifetime annotations. Context state stays strictly local and sequential, matching how language models reason locally.
2. **LPVM / Logic Programming Form** *(Gange, Navas, Schachte, Søndergaard & Stuckey, TPLP 2015)*
   Replaces SSA with **deterministic, single-moded, strongly-moded Horn clauses** (`Name(Var* ; Var*)`) over factored complementary guard trees. Because compilation, optimization, relational abstract interpretation, and backward safety verification operate on the exact same Horn representation, the compiler can verify and optimize agent-generated logic directly without an external translation gap.
3. **The Reactor Model** *(Lohstroh et al., LNCS 2020; Lohstroh, UC Berkeley UCB/EECS-2020-235, 2020)*
   Provides **deterministic concurrency over superdense logical time** `g = (t, m)` with explicit lexical causality signatures on reactions. Identical inputs produce identical observable signal traces regardless of worker-thread count or scheduling interleavings, turning concurrent execution into a reproducible, Lean-like continuous verification loop.

## The Central Architectural Question

How do **linear lambda-calculus Flow Typing (`λ_F`)**, **Horn-clause LPVM**, and **Reactors** meet cleanly at the IR boundary?

- LPVM as originally published threads a single monolithic state token `st` through effectful calls, serializing stateful operations, while leaving uniqueness and type systems outside the core paper.
- Flow Typing compiles `λ_F` via higher-order linear lens residuals (`B ⊸ Γ₂`) into Linear Haskell, incurring administrative context-tuple bloat (~5x) before simplification.
- Existing Reactor implementations (such as Lingua Franca) embed opaque target-language reaction bodies and rely on runtime reference counting or copy-on-write smart pointers for port fan-out.

Laminar's core technical opportunity is unifying all three: lowering `λ_F` stateful contexts directly onto LPVM's unboxed multi-input/multi-output parameter lists (`Var* ; Var*`), defunctionalizing lens residuals into backtracking-free first-order Horn goals, and statically typing reactor state (`S/S'`) and port ownership transfers so whole tag steps `(t, m)` become verifiable deterministic Horn derivations. See `docs/foundations.md` for the detailed mathematical synthesis.

## Operating Invariants

- **English-only repository**: All tracked documentation, specifications, diagnostics, and code are written in English.
- **Academic citations, never local paper paths**: Reference literature by author, title, venue, and year—never by local PDF paths.
- **Spec and counterexamples before code**: Non-trivial typing, IR, and concurrency rules are specified first in `specs/` with both positive and negative worked examples that graduate directly into automated tests.
- **No memory-only rules**: Every structural rule has a sub-second mechanical gate in `scripts/gate.py` reading only repository files, paired with an explicit `does_not_see` blind-spot declaration.
