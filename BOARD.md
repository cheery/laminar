# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on` and declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects); run `./gate --ready` to inspect the conflict-free parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-025: Implement `BytesView` zero-copy `slice_bytes` and Layer-3 `HostCallCtx` `ensures` contract monitors (`E-FFI-CONTRACT-VIOLATION`) in `crates/laminar-lpvm/`

- **depends_on**: C-022, C-023
- **owns**: crates/laminar-lpvm/
- **because**: Enforces `specs/008-host-contract-monitors.md` foreign `RelAtom` postconditions over zero-copy `PreCallSnapshot` and `specs/009-bytes-slicing.md` `O(1)` `Arc<[i64]>` range views without `unsafe`.
- **postcondition**: `slice_bytes`, `BytesView`, and `HostRegistry` / `invoke_host_checked` `E-FFI-CONTRACT-VIOLATION` unit tests pass in `crates/laminar-lpvm/` with zero clippy warnings.
- **verify**: `cargo test --offline -p laminar-lpvm && ./gate`

### C-026: Implement `slice_bytes` 3-measure `Oct_≠` bounds, `eq_bytes` guard length refinement, and Zeno variant checking (`E-VERIFY-ZENO-MICROSTEP`) in `crates/laminar-verify/`

- **depends_on**: C-023, C-024
- **owns**: crates/laminar-verify/
- **because**: Mechanizes `specs/009-bytes-slicing.md` (`Slice-Bound-Check`, `EqBytesWitness`) and `specs/010-reactor-zeno-bounds.md` (`Zeno-Bounded`, `Zeno-Strict`, `Zeno-NonIncrease`) in `Oct_≠`.
- **postcondition**: Positive and negative `Oct_≠` unit tests for `slice_bytes`, `eq_bytes` refinement, and Zeno variant obligations pass in `crates/laminar-verify/`.
- **verify**: `cargo test --offline -p laminar-verify && ./gate`

### C-027: Implement zero-delay logical action graph (`G_0`) SCC analysis and `ReactorDecl::decreases` metadata in `crates/laminar-reactor/`

- **depends_on**: C-024
- **owns**: crates/laminar-reactor/
- **because**: Identifies cyclic zero-delay, zero-spacing `logical action` SCCs and lowers pure-microstep verification metadata per `specs/010-reactor-zeno-bounds.md`.
- **postcondition**: Acyclic fast-path (`min_delay >= 1`, `min_spacing >= 1`, DAG `G_0`) and cyclic `G_0` SCC unit tests pass in `crates/laminar-reactor/`.
- **verify**: `cargo test --offline -p laminar-reactor && ./gate`

### C-028: Wire `CompiledArtifact` foreign contract monitors (fixing `BUG-006`), `slice_bytes`, and `_zeno_step_<root>` verification across `crates/laminar-pipeline/`

- **depends_on**: C-025, C-026, C-027
- **owns**: crates/laminar-pipeline/
- **because**: Connects `laminar-lpvm`, `laminar-verify`, and `laminar-reactor` Horizon-3 features end-to-end through `compile_and_verify`, `run_proc_with_host`, and `ReactorSim`, while fixing `BUG-006` parameter shadowing in `resolve_contracts_for_proc`.
- **postcondition**: End-to-end pipeline tests for `E-FFI-CONTRACT-VIOLATION`, `BUG-006`, `slice_bytes` + `eq_bytes`, and Zeno microstep bounds pass in `crates/laminar-pipeline/`.
- **verify**: `cargo test --offline -p laminar-pipeline && ./gate`

### C-029: Implement `.lam` `reactor` `decreases` syntax/elaboration, CLI Horizon-3 diagnostics, and `T03` graduation across `crates/laminar-syntax/` and `crates/laminar-cli/`

- **depends_on**: C-028
- **owns**: crates/laminar-syntax/, crates/laminar-cli/
- **because**: Exposes `specs/008-host-contract-monitors.md`, `specs/009-bytes-slicing.md`, and `specs/010-reactor-zeno-bounds.md` in `.lam` surface syntax and `laminar` CLI (`POS-04` `RetryWorker` Zeno proof) so `T03` graduates into executable compiler checks (`DEC-002`).
- **postcondition**: Surface/CLI e2e suites pass for all `008`–`010` positive and negative cases across the workspace.
- **verify**: `cargo test --offline && ./gate`

## Done

- `C-024`: Specify cross-tag reactor ranking invariants (`decreases` on `Reactor⁰` state), zero-delay `G_0` cycle analysis, and `E-VERIFY-ZENO-MICROSTEP` in `specs/010-reactor-zeno-bounds.md` (`2026-12-06`).
- `C-023`: Specify `O(1)` zero-copy `!Bytes` sub-slicing (`slice_bytes`, `BytesView`) and `eq_bytes` branch length refinement in `specs/009-bytes-slicing.md` (`2026-12-06`).
- `C-022`: Specify Layer-3 runtime-monitored `extern proc` `ensures` contracts (`PreCallSnapshot`, `E-FFI-CONTRACT-VIOLATION`) in `specs/008-host-contract-monitors.md` (`2026-12-06`).
- `C-021`: Implement `crates/laminar-cli/` `--package-root <dir>` multi-file driver, `--arg 'b"..."'` literal I/O, and Stage-5.5 `E-FFI-UNBOUND-EXTERN` CLI checks (`5/5` unit + binary e2e tests, `2026-12-06`).
- `C-020`: Implement `crates/laminar-syntax/` 3-color DFS multi-file `.lam` loader (`G_mod`, `E-IMPORT-*`, `slug(stem)__name` linker), `b"..."` lexer (`E-LEX-*`), and contextual `ActionAttr` `capacity` parser (`16/16` tests, `2026-12-06`).
- `C-019`: Implement `crates/laminar-pipeline/` `Extern-Effect-Default` (fixing `BUG-005`), `validate_host_bindings`, `ReactorSim::try_push_physical`, `_lifecycle_{startup,shutdown}_*` synthesis, and `ShutdownMode` drainage (`15/15` tests, `2026-12-06`).
- `C-018`: Implement `crates/laminar-lpvm/` `!Bytes` builtins (`const_bytes`, `len_bytes`, `get_byte`, `eq_bytes`, `append_bytes`), capability-safe `HostRegistry` & `HostCallCtx`, and Layer-2 `E-FFI-LINEAR-VIOLATION` checks (`16/16` tests, `2026-12-06`).
- `C-017`: Implement `crates/laminar-reactor/` bounded `physical action` `capacity` (`DEFAULT_PHYSICAL_CAPACITY`), `E-REACTOR-INVALID-CAPACITY`, `E-REACTOR-PHYSICAL-SCHEDULE`, `PushOutcome`, and `clamp_physical_floor` (`25/25` tests, `2026-12-06`).
- `C-016`: Implement `LpvmVal::Bytes`, `λ_F⁰` `T-Bytes` typing & `const_bytes` lowering, and `Oct_≠` `!Bytes` length seeding + 3-measure `append_bytes` projection across `laminar-{core,flow,verify}` (`60/60` tests, `2026-12-06`).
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
