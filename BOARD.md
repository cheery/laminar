# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-005: Implement `LPVM_L` kernel, determinism & linearity verifier, and evaluator

- **depends_on**: C-001, C-003
- **owns**: crates/laminar-lpvm/
- **because**: `LPVM_L` well-formedness (single assignment, complementary guard exhaustiveness `T02`, and exact single consumption of linear registers `T05`) plus an executable `LPVM_L` interpreter allow backend passes to be tested independently of surface syntax and Flow elaboration.
- **postcondition**: Standalone `laminar-lpvm` crate verifies all `LPVM_L` structural and linearity invariants and executes positive/negative IR fixtures from `specs/001-flow-to-lpvm.md` in `< 1s`.
- **verify**: `./gate && cargo test --offline -p laminar-lpvm`

### C-006: Implement `λ_F⁰` bidirectional Flow Typechecker and `LPVM_L` lowerer

- **depends_on**: C-001, C-003
- **owns**: crates/laminar-flow/
- **because**: Converts `specs/001-flow-to-lpvm.md` (`POS-01`–`POS-04` and `NEG-01`–`NEG-04`) into an executable bidirectional checker and two-tier lens lowerer (static split lenses + defunctionalized zippers) emitting structured repair diagnostics.
- **postcondition**: Standalone `laminar-flow` crate passes automated tests for every positive derivation and negative repair diagnostic in `specs/001-flow-to-lpvm.md`.
- **verify**: `./gate && cargo test --offline -p laminar-flow`

### C-007: Implement `Oct_≠` Horn safety verifier and 2-phase neededness DCE on `LPVM_L`

- **depends_on**: C-003, C-004
- **owns**: crates/laminar-verify/
- **because**: Mechanizes tight integer Octagon + disequality (`Oct_≠`) backward verification, deterministic witness extraction, assertion erasure, and linearity-preserving 2-phase neededness DCE (`pure_observer` collapse + `effect_root` preservation) from `specs/003-horn-verification.md`.
- **postcondition**: Standalone `laminar-verify` crate passes all positive proof/DCE fixtures (`POS-01`–`POS-04`) and negative counterexample-diagnostic fixtures (`NEG-01`–`NEG-04`) from `specs/003-horn-verification.md`.
- **verify**: `./gate && cargo test --offline -p laminar-verify`

### C-008: Implement Reactor causality DAG (`γ_N`) analyzer and port ownership checker

- **depends_on**: C-002, C-003
- **owns**: crates/laminar-reactor/
- **because**: Mechanizes static causality loop rejection, Kahn level `l(n)` + 64-bit chain-ID `i_anc(n)` synthesis, topology-aware port/action ownership checking (`OutLin` vs. `OutShare`, `Defer`-only linear actions), and whole-tag `step_tag` lowering from `specs/002-reactor-ownership.md`.
- **postcondition**: Standalone `laminar-reactor` crate passes all positive topology/lowering fixtures (`POS-01`–`POS-04`) and negative repair-diagnostic fixtures (`NEG-01`–`NEG-05`) from `specs/002-reactor-ownership.md`.
- **verify**: `./gate && cargo test --offline -p laminar-reactor`

### C-009: Specify and implement surface parser and end-to-end CLI pipeline

- **depends_on**: C-005, C-006, C-007, C-008
- **owns**: specs/004-surface-and-pipeline.md, crates/laminar-cli/
- **because**: Once the four core compiler crates pass all spec fixtures independently, an end-to-end pipeline connecting concrete `.lam` source parsing -> `laminar-reactor` / `laminar-flow` -> `laminar-verify` -> `laminar-lpvm` execution closes the continuous agent verification loop.
- **postcondition**: Specification `004` in `specs/` and `laminar-cli` crate compile, verify, and execute multi-reactor Laminar programs end-to-end with `--diagnostics=json` and text repair output in `< 1s`.
- **verify**: `./gate && cargo test --offline`

## Done

- `C-004`: Specify backward Horn safety verification (`Oct_≠`) and linearity-preserving 2-phase neededness DCE in `specs/003-horn-verification.md` (`2026-12-05`).
- `C-003`: Select Rust (`std`-only) toolchain and scaffold `crates/laminar-core` shared types, diagnostics, and `LPVM_L` IR (`2026-12-05`).
- `C-002`: Specify Reactor causality, state lenses (`OutLin` / `OutShare`), and static port ownership in `specs/002-reactor-ownership.md` (`2026-12-05`).
- `C-001`: Specify core `λ_F` to Typed LPVM lowering and residual defunctionalization in `specs/001-flow-to-lpvm.md` (`2026-12-05`).
- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).
