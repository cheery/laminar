# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-009: Specify `.lam` surface syntax and agent-repair CLI protocol

- **depends_on**: C-005, C-006, C-007, C-008
- **owns**: specs/004-surface-and-pipeline.md
- **because**: All four core semantic engines (`laminar-lpvm`, `laminar-flow`, `laminar-verify`, `laminar-reactor`) now pass 84 automated tests over typed ASTs; specifying a minimal, unambiguous, LLM-ergonomic `.lam` concrete syntax and CLI contract (`check`, `verify`, `run`, `--diagnostics=json`) before writing a parser avoids syntax churn.
- **postcondition**: Specification `004` in `specs/` defines the complete `.lam` lexical/concrete grammar (`proc`, `reactor`, `~` flow lenses, contracts), deterministic span mapping, and positive/negative end-to-end surface examples.
- **verify**: `./gate && ./gate --self-test`

### C-010: Implement cross-crate AST-to-execution pipeline (`laminar-pipeline`)

- **depends_on**: C-005, C-006, C-007, C-008
- **owns**: crates/laminar-pipeline/
- **because**: Even before surface parsing (`C-011`), connecting `laminar-flow` and `laminar-reactor` outputs directly through `laminar-verify` (`Oct_≠` verification + 2-phase neededness DCE) into `laminar-lpvm` (`verify_module` + `eval_proc` multi-tag execution) proves the entire 4-stage compiler/verifier/runtime loop end-to-end in Rust.
- **postcondition**: Standalone `laminar-pipeline` crate compiles, verifies, optimizes, and executes multi-step Flow + Reactor programs end-to-end (including proving cross-reactor conservation `POS-04` and zero-cost bounds-checked linear pipelines) in `< 1s`.
- **verify**: `./gate && cargo test --offline -p laminar-pipeline`

### C-011: Implement `.lam` lexer and recursive-descent parser (`laminar-syntax`)

- **depends_on**: C-009
- **owns**: crates/laminar-syntax/
- **because**: Translates `.lam` source files with exact `Span` coordinates into `laminar-flow` and `laminar-reactor` ASTs per `C-009`, emitting structured parse-repair diagnostics on syntax errors.
- **postcondition**: Standalone `laminar-syntax` crate parses all positive `.lam` surface programs from `C-009` and emits structured repair diagnostics on negative syntax fixtures.
- **verify**: `./gate && cargo test --offline -p laminar-syntax`

### C-012: Implement `laminar` CLI binary (`check`, `verify`, `run`, `--diagnostics=json`)

- **depends_on**: C-009, C-010, C-011
- **owns**: crates/laminar-cli/
- **because**: Combines `laminar-syntax` and `laminar-pipeline` into a single sub-second command-line executable ready for human audit and closed-loop AI agent coding.
- **postcondition**: `laminar-cli` binary runs end-to-end `.lam` fixture suites in `< 1s` with both human/LLM text blocks and RFC 8259 JSON-Lines repair output.
- **verify**: `./gate && cargo test --offline`

## Done

- `C-008`: Implement `crates/laminar-reactor/` causality DAG (`γ_N`), 64-bit chain masks, port/action ownership checker, and `step_tag` lowerer (`20/20` tests, `2026-12-05`).
- `C-007`: Implement `crates/laminar-verify/` tight integer `Oct_≠` Horn verifier, witness extractor, and 2-phase neededness DCE (`21/21` tests, `2026-12-05`).
- `C-006`: Implement `crates/laminar-flow/` bidirectional `λ_F⁰` typechecker and two-tier split-lens/zipper `LPVM_L` lowerer (`15/15` tests, `2026-12-05`).
- `C-005`: Implement `crates/laminar-lpvm/` well-formedness & linear single-consumer verifier and zero-copy evaluator (`12/12` tests, `2026-12-05`).
- `C-004`: Specify backward Horn safety verification (`Oct_≠`) and linearity-preserving 2-phase neededness DCE in `specs/003-horn-verification.md` (`2026-12-05`).
- `C-003`: Select Rust (`std`-only) toolchain and scaffold `crates/laminar-core` shared types, diagnostics, and `LPVM_L` IR (`2026-12-05`).
- `C-002`: Specify Reactor causality, state lenses (`OutLin` / `OutShare`), and static port ownership in `specs/002-reactor-ownership.md` (`2026-12-05`).
- `C-001`: Specify core `λ_F` to Typed LPVM lowering and residual defunctionalization in `specs/001-flow-to-lpvm.md` (`2026-12-05`).
- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).
