# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-013: Specify multi-file `.lam` module imports and acyclic package graphs (`OQ-004-1`)

- **depends_on**: C-011, C-012
- **owns**: specs/005-module-imports.md
- **because**: Extends self-contained `.lam` v0 files to explicit DAG module imports (`import "path.lam" exposing (...);`) while preserving `O(|decl|)` modular header lookup without ambient namespaces (`OQ-004-1`).
- **postcondition**: Complete `005` specification with cycle-detection rules, span resolution across files, and worked positive/negative repair diagnostics.
- **verify**: `./gate`

### C-014: Specify immutable byte-slice literals (`b"..." : !Bytes`) with static `Oct_≠` `len` axioms (`OQ-004-2`)

- **depends_on**: C-011, C-012
- **owns**: specs/006-byte-literals.md
- **because**: Enables zero-copy protocol framing and header parsing with compile-time `len(lit) == k` measure axioms in `Oct_≠` (`OQ-004-2`).
- **postcondition**: Complete `006` specification covering lexical escaping, `!Bytes` typing, `Oct_≠` length seeding, and worked positive/negative repair diagnostics.
- **verify**: `./gate`

### C-015: Specify capability-safe host FFI bindings and bounded `physical action` ingress (`OQ-004-3`)

- **depends_on**: C-010, C-012
- **owns**: specs/007-host-ffi.md
- **because**: Connects `extern proc` declarations and linear `physical action` queues (`try_push_physical`) to host Rust callbacks without violating `Buf / Buf` single-consumer linearity (`OQ-004-3`).
- **postcondition**: Complete `007` specification defining the safe Rust host registration contract, backpressure return semantics, and worked positive/negative repair diagnostics.
- **verify**: `./gate`

## Done

- `C-012`: Implement `crates/laminar-cli/` `laminar` executable (`check`, `verify`, `emit-lpvm`, `run`) with `--diagnostics=text|json` and deterministic exit codes `0`/`1`/`2` (`4/4` unit + binary e2e tests, `2026-12-05`).
- `C-011`: Implement `crates/laminar-syntax/` UTF-8 `.lam` lexer, `LL(1)` recursive-descent parser, and Flow/Reactor/Invariant elaborator (`8/8` tests, `2026-12-05`).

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
