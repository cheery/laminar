# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-016: Implement `b"..." : !Bytes` IR, `λ_F⁰` `T-Bytes` typing, and `Oct_≠` length axioms

- **depends_on**: C-014
- **owns**: crates/laminar-core/, crates/laminar-flow/, crates/laminar-verify/
- **because**: Mechanizes `LpvmVal::Bytes`, `const_bytes` lowering, `!Bytes` length seeding (`len(s_0) == k`), and 3-measure `append_bytes` projection (`specs/006-byte-literals.md` §2–§4).
- **postcondition**: `laminar-core`, `laminar-flow`, and `laminar-verify` pass all `006` positive/negative typing, `Oct_≠` bounds, and `DCE-PureGoal` collapse tests.
- **verify**: `cargo test --offline -p laminar-core -p laminar-flow -p laminar-verify`

### C-017: Implement bounded `physical action` `capacity` and static `A_P` scheduling rules

- **depends_on**: C-015
- **owns**: crates/laminar-reactor/
- **because**: Enforces `capacity >= 1` on `physical action`s (`E-REACTOR-INVALID-CAPACITY`), forbids internal `schedule(~p, ...)` on `A_P` (`E-REACTOR-PHYSICAL-SCHEDULE`), and refines `EventQueue::try_push_physical` policies (`specs/007-host-ffi.md` §3–§4).
- **postcondition**: `laminar-reactor` passes all `007` static ownership/capacity rejections and bounded `EventQueue` physical ingress unit tests.
- **verify**: `cargo test --offline -p laminar-reactor`

### C-018: Implement `laminar-lpvm` `!Bytes` builtins, capability-safe `HostRegistry`, and linear ledger checks

- **depends_on**: C-015, C-016
- **owns**: crates/laminar-lpvm/
- **because**: Adds `const_bytes`/`len_bytes`/`get_byte`/`eq_bytes`/`append_bytes` (`specs/006-byte-literals.md` §3) plus `HostCallCtx` capability handles (`HostBuf`, `OwnedBuf`, `OwnedHandle`) and Layer-2 `E-FFI-LINEAR-VIOLATION` boundary verification (`specs/007-host-ffi.md` §2).
- **postcondition**: `laminar-lpvm` verifies and evaluates all new `!Bytes` primitives and catches dropped, aliased, or forged linear capabilities across host calls.
- **verify**: `cargo test --offline -p laminar-lpvm`

### C-019: Implement `laminar-pipeline` host link validation, `ReactorSim::try_push_physical`, and fix `BUG-005`

- **depends_on**: C-016, C-017, C-018
- **owns**: crates/laminar-pipeline/
- **because**: Connects `Extern-Effect-Default` (`BUG-005`), `validate_host_bindings` (`E-FFI-*`), lossless `PushOutcome<T>` backpressure, `g_floor` monotonic tag clamping, and `ShutdownMode` drainage (`OQ-002-1`) end to end (`specs/006-byte-literals.md` & `specs/007-host-ffi.md`).
- **postcondition**: `laminar-pipeline` passes `POS-01`–`POS-03` and `NEG-01`–`NEG-03` from `specs/007-host-ffi.md` and closes `BUG-005` with a regression test.
- **verify**: `cargo test --offline -p laminar-pipeline`

### C-020: Implement `laminar-syntax` multi-file DAG loader (`G_mod`), `b"..."` lexer, and `capacity` parser

- **depends_on**: C-013, C-019
- **owns**: crates/laminar-syntax/
- **because**: Extends `.lam` Stage 1 with `import "..." exposing (...);` 3-color DFS loading and `slug(stem)__name` linking (`specs/005-module-imports.md`), `ByteLit` escapes (`E-LEX-*`, `specs/006-byte-literals.md` §1), and contextual `ActionAttr` `capacity` (`specs/007-host-ffi.md` §3.1).
- **postcondition**: `laminar-syntax` passes all `POS-*` and `NEG-*` surface tests across `specs/005-module-imports.md`, `specs/006-byte-literals.md`, and `specs/007-host-ffi.md`.
- **verify**: `cargo test --offline -p laminar-syntax`

### C-021: Implement `laminar-cli` `--package-root` multi-file driver and `--arg b"..."` byte-slice I/O

- **depends_on**: C-013, C-014, C-015, C-020
- **owns**: crates/laminar-cli/
- **because**: Exposes `--package-root <dir>` confinement (`specs/005-module-imports.md` §2.1), `--arg 'b"..."'` literal decoding/formatting (`specs/006-byte-literals.md` §3.2), and `E-FFI-UNBOUND-EXTERN` CLI reporting (`specs/007-host-ffi.md` `NEG-01`) in the `laminar` executable.
- **postcondition**: `laminar-cli` passes end-to-end binary and library tests for multi-file packages, byte-literal CLI runs, and host-unbound rejections with deterministic exit codes `0`/`1`/`2`.
- **verify**: `cargo test --offline -p laminar-cli`

## Done

- `C-015`: Specify capability-safe safe-Rust host FFI bindings (`HostRegistry`, `HostCallCtx`, `Extern-Effect-Default`) and bounded `physical action` ingress (`PushOutcome`, `ShutdownMode`) in `specs/007-host-ffi.md` (`2026-12-06`).
- `C-014`: Specify immutable byte-slice literals (`b"..." : !Bytes`), companion `!Bytes` primitives, and static `Oct_≠` `len` seeding in `specs/006-byte-literals.md` (`2026-12-06`).
- `C-013`: Specify multi-file `.lam` module imports (`import "..." exposing (...);`), `package_root`-confined 3-color DFS DAGs (`G_mod`), and prefix-free symbol linking in `specs/005-module-imports.md` (`2026-12-06`).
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
