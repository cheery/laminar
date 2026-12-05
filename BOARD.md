# Work Board

Single-piece flow per worktree (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on`; run `./gate --ready` to see all unblocked cards eligible for parallel execution in isolated branches/worktrees.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card at session start)._

## Ready

### C-002: Specify Reactor causality, state lenses, and port ownership rules

- **depends_on**: C-001
- **because**: Laminar eliminates opaque host-language reaction bodies and runtime refcounting by typing reaction state (`S/S'`), 1-to-1 linear move ports, and sharable `!A` multicast ports statically in `λ_F⁰`; this contract depends only on `specs/001-flow-to-lpvm.md` and can proceed in parallel with `C-003` and `C-004`.
- **postcondition**: Specification `002` in `specs/` formalizes reaction causality signatures, static precedence DAG (`γ_N`) cycle diagnostics, state lens threading, port fan-out vs. linear move rules, and whole-tag Horn composition with positive/negative examples.
- **verify**: `./gate && ./gate --self-test`

### C-003: Select compiler host toolchain and scaffold shared IR + diagnostic kernel

- **depends_on**: C-001
- **because**: Defining thin, shared data structures for spans, structured diagnostics (`specs/000-spec-standard.md`), and core `λ_F⁰` / `LPVM_L` AST types (`specs/001-flow-to-lpvm.md`) unlocks four independent compiler subsystems (`C-005`–`C-008`) to be implemented in parallel without merge conflicts.
- **postcondition**: Host language choice recorded in `DECISIONS.md`, workspace builds and runs tests in `< 1s`, shared diagnostic and core AST/IR definitions compile cleanly, and `AGENTS.md` commands are updated.
- **verify**: `./gate && ./gate --self-test`

### C-004: Specify backward Horn safety verification and neededness DCE on `LPVM_L`

- **depends_on**: C-001
- **because**: `CHARTER.md` requires compilation and static verification to share `LPVM_L` without a separate translation layer, and `specs/001-flow-to-lpvm.md` (`OQ-001-2`) relies on relational Horn obligations and Gange et al.'s 2-phase Boolean neededness pass; specifying these rules depends only on `C-001` and runs in parallel with `C-002` and `C-003`.
- **postcondition**: Specification `003` in `specs/` defines `LPVM_L` safety obligations, right-to-left guard-tree verification, 2-phase relational Boolean neededness parameter stripping, and counterexample repair diagnostics with positive/negative examples.
- **verify**: `./gate && ./gate --self-test`

### C-005: Implement `LPVM_L` kernel, determinism & linearity verifier, and evaluator

- **depends_on**: C-001, C-003
- **because**: `LPVM_L` well-formedness (single assignment, complementary guard exhaustiveness `T02`, and exact single consumption of linear registers) plus an executable `LPVM_L` interpreter allow backend passes to be tested independently of surface syntax and Flow elaboration.
- **postcondition**: Standalone `lpvm` module/crate verifies all `LPVM_L` structural/linearity invariants and executes positive/negative IR fixtures from `specs/001-flow-to-lpvm.md` in `< 1s`.
- **verify**: `./gate && ./gate --self-test`

### C-006: Implement `λ_F⁰` bidirectional Flow Typechecker and `LPVM_L` lowerer

- **depends_on**: C-001, C-003
- **because**: Converts `specs/001-flow-to-lpvm.md` (`POS-01`–`POS-04` and `NEG-01`–`NEG-04`) into an executable bidirectional checker and two-tier lens lowerer (static split lenses + defunctionalized zippers) emitting structured repair diagnostics.
- **postcondition**: Standalone `flow` module/crate passes automated tests for every positive derivation and negative repair diagnostic in `specs/001-flow-to-lpvm.md`.
- **verify**: `./gate && ./gate --self-test`

### C-007: Implement 2-phase neededness DCE and backward safety verifier on `LPVM_L`

- **depends_on**: C-003, C-004
- **because**: Mechanizes dead-context-parameter elimination and backward Horn safety checking directly over `LPVM_L` guard trees in an isolated analysis module/crate, independent of `C-006` and `C-008`.
- **postcondition**: Standalone `verify` module/crate passes all positive proof/DCE fixtures and negative counterexample-diagnostic fixtures from `C-004`.
- **verify**: `./gate && ./gate --self-test`

### C-008: Implement Reactor causality DAG (`γ_N`) analyzer and port ownership checker

- **depends_on**: C-002, C-003
- **because**: Mechanizes static causality loop rejection, topological level/chain-ID assignment, and linear-vs-`!A` port fan-out checking from `C-002` in an isolated `reactor` module/crate.
- **postcondition**: Standalone `reactor` module/crate passes all positive topology/ownership fixtures and negative cycle/fan-out repair-diagnostic fixtures from `C-002`.
- **verify**: `./gate && ./gate --self-test`

## Done

- `C-001`: Specify core `λ_F` to Typed LPVM lowering and residual defunctionalization in `specs/001-flow-to-lpvm.md` (`2026-12-05`).
- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).
