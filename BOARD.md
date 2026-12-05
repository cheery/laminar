# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-011: Implement `.lam` lexer and `LL(1)` recursive-descent parser (`laminar-syntax`)

- **depends_on**: C-009
- **owns**: crates/laminar-syntax/
- **because**: Translates `.lam` source files with exact 1-based UTF-8 `Span` coordinates into `laminar-flow` and `laminar-reactor` ASTs per `specs/004-surface-and-pipeline.md`, emitting structured parse-repair diagnostics (`E-PARSE-MISSING-TILDE`, `E-PARSE-CURRIED-FN`, `E-PARSE-UNEXPECTED-TOKEN`) on syntax errors.
- **postcondition**: Standalone `laminar-syntax` crate parses all positive `.lam` surface programs (`POS-01`–`POS-04`) from `specs/004-surface-and-pipeline.md` and emits structured repair diagnostics on negative syntax fixtures (`NEG-01`).
- **verify**: `./gate && cargo test --offline -p laminar-syntax`

### C-012: Implement `laminar` CLI binary (`check`, `verify`, `emit-lpvm`, `run`)

- **depends_on**: C-009, C-010, C-011
- **owns**: crates/laminar-cli/
- **because**: Connects `laminar-syntax` and `crates/laminar-pipeline/` into a single sub-second command-line executable supporting `--diagnostics=text|json` for closed-loop AI agent coding and human auditing (`specs/004-surface-and-pipeline.md`).
- **postcondition**: `laminar-cli` binary runs end-to-end `.lam` fixture suites (`POS-01`–`POS-04` and `NEG-01`–`NEG-04`) in `< 1s` with deterministic exit codes (`0`, `1`, `2`) and RFC 8259 JSON-Lines repair output.
- **verify**: `./gate && cargo test --offline`

## Done

- `C-010`: Implement `crates/laminar-pipeline/` cross-crate Flow + Reactor -> `Oct_≠` verify & DCE -> `LPVM_L` translation validation -> multi-tag execution engine (`7/7` end-to-end tests, `2026-12-05`).
- `C-009`: Specify `.lam` `LL(1)` surface grammar, 6-stage translation-validated pipeline, and CLI protocol in `specs/004-surface-and-pipeline.md` (`2026-12-05`).
- `C-008`: Implement `crates/laminar-reactor/` causality DAG (`γ_N`), 64-bit chain masks, port/action ownership checker, and `step_tag` lowerer (`20/20` tests, `2026-12-05`).
- `C-007`: Implement `crates/laminar-verify/` tight integer `Oct_≠` Horn verifier, witness extractor, and 2-phase neededness DCE (`22/22` tests, `2026-12-05`).
- `C-006`: Implement `crates/laminar-flow/` bidirectional `λ_F⁰` typechecker and two-tier split-lens/zipper `LPVM_L` lowerer (`15/15` tests, `2026-12-05`).
- `C-005`: Implement `crates/laminar-lpvm/` well-formedness & linear single-consumer verifier and zero-copy evaluator (`12/12` tests, `2026-12-05`).
- `C-004`: Specify backward Horn safety verification (`Oct_≠`) and linearity-preserving 2-phase neededness DCE in `specs/003-horn-verification.md` (`2026-12-05`).
- `C-003`: Select Rust (`std`-only) toolchain and scaffold `crates/laminar-core` shared types, diagnostics, and `LPVM_L` IR (`2026-12-05`).
- `C-002`: Specify Reactor causality, state lenses (`OutLin` / `OutShare`), and static port ownership in `specs/002-reactor-ownership.md` (`2026-12-05`).
- `C-001`: Specify core `λ_F` to Typed LPVM lowering and residual defunctionalization in `specs/001-flow-to-lpvm.md` (`2026-12-05`).
- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).
