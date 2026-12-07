# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on`, declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects), and classify expected cognitive complexity via `effort: light | standard | deep | spike` (`DEC-008`); run `./gate --ready` to inspect the tier-grouped parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-038: Implement multi-worker `std::thread::scope` reactor scheduler over 64-bit `γ_N` chain masks
- **depends_on**: `C-035`
- **owns**: `crates/laminar-lpvm/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`
- **effort**: `standard`
- **because**: Realizing `C-035` delivers true multi-core deterministic execution of causally independent `γ_N(r)` reactions without `unsafe` Rust or lock-based data races (`docs/roadmap.md` Bridge 1).
- **postcondition**: `crates/laminar-lpvm/`, `crates/laminar-reactor/`, and `crates/laminar-pipeline/` implement the `C-035` `std::thread::scope` multi-worker tag scheduler over 64-bit `γ_N` chain masks (`M_pending & i_anc == 0`), update `HostRegistry`/`ExecState` for thread-safe parallel reaction execution, and pass automated `1`-vs-`2`/`4`/`8`-worker trace-equivalence tests.
- **verify**: `cargo test --offline -p laminar-lpvm && cargo test --offline -p laminar-reactor && cargo test --offline -p laminar-pipeline`

### C-039: Implement tag-epoch `!Bytes` slab reclamation in `crates/laminar-codegen/`
- **depends_on**: `C-036`
- **owns**: `crates/laminar-codegen/`
- **effort**: `standard`
- **because**: Implementing `C-036` discharges `OQ-012-2` so native C99 reactor daemons emitting dynamic `freeze_buf` payloads execute indefinitely with strictly bounded heap usage and zero linear-type refcounting (`docs/roadmap.md` Bridge 2).
- **postcondition**: `crates/laminar-codegen/` emits `C-036` tag-epoch `!Bytes` slab reclamation (`lam_rt_epoch_reclaim`) retaining persistent `state` and queued `Q_E` payloads while freeing unreachable ephemeral slabs each tag, locked by multi-thousand-step `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` bounded-memory oracle tests.
- **verify**: `cargo test --offline -p laminar-codegen`

### C-040: Wire `laminar run --threads <N>` and C99 epoch-reclamation CLI e2e checks
- **depends_on**: `C-037`, `C-038`, `C-039`
- **owns**: `crates/laminar-cli/src/`, `crates/laminar-cli/tests/cli_e2e.rs`
- **effort**: `light`
- **because**: Exposing multi-worker reactor scheduling (`C-038`) and verifying bounded-memory C99 reactor execution (`C-039`) alongside the checked-in `examples` corpus (`C-037`) completes Horizon 5 end-to-end in the `laminar` CLI.
- **postcondition**: `laminar run` supports `--threads <N>` with deterministic exit code `2` on invalid thread counts and identical stdout across `1`, `2`, and `4` workers, and `crates/laminar-cli/tests/cli_e2e.rs` locks both multi-threaded `laminar run` equivalence and multi-thousand-step C99 epoch-reclamation bounded-heap execution.
- **verify**: `cargo test --offline && ./gate && ./gate --self-test`

## Done

- `C-037`: Create curated runnable `.lam` `examples/` gallery (`examples/buf_frame_codec.lam`, `examples/zip_list_lens.lam`, `examples/bytes_router/` multi-file package, `examples/zeno_retry_reactor.lam`, `examples/strict_i64_kernel.lam`, `examples/README.md`) and automated CLI/`cc -std=c99 -Wall -Wextra -Werror -pedantic` differential test suite in `crates/laminar-cli/tests/examples_gallery.rs` (`6/6` gallery tests, `2026-12-07`).
- `C-036`: Specify tag-epoch `!Bytes` slab reclamation (`lam_rt_epoch_reclaim`), persistent `state` / queued `Q_E` payload retention, bounded long-running heap counters, and `OQ-009-2` compaction interaction for C99 reactors in `specs/014-c99-epoch-reclamation.md` (`2026-12-07`).
- `C-035`: Specify multi-worker parallel `std::thread::scope` `ReactorSim` tag execution over 64-bit `γ_N` chain masks (`M_pending & i_anc == 0`), `HostRegistry` `Send + Sync` purity rules, `--threads <N>` CLI semantics, and Banach `1`-vs-`N` trace determinism in `specs/013-parallel-reactor-scheduler.md` (`2026-12-07`).
- `C-034`: Wire `laminar emit-c` (`Library`, `ProcEntry`, `ReactorSteps`) and `--strict-i64` into `crates/laminar-cli/` with `cc -std=c99 -Wall -Wextra -Werror -pedantic` differential execution tests (`6/6` unit + `2/2` binary e2e tests, `2026-12-06`).
- `C-033`: Implement pure-`std` ISO C99 backend (`crates/laminar-codegen/`) with zero-GC in-place `lam_buf_t`, `lam_bytes_t`, `while (1)` self-TCO, `OverflowSafeSet` fast/checked `i64` ops, standalone `main()` harnesses, and `cc -std=c99 -Werror -pedantic -O2` differential oracle tests (`5/5` unit + `12/12` oracle tests, `2026-12-06`).
- `C-032`: Implement Stage-4 `Oct_≠` fixed-width `i64` overflow verification (`OverflowPolicy`, `E-VERIFY-INT-OVERFLOW`, post-DCE `OverflowSafeSet`, `CompileOptions::with_strict_i64()`) across `crates/laminar-verify/` and `crates/laminar-pipeline/` (`40/40` verify + `21/21` pipeline tests, `2026-12-06`).
- `C-031`: Specify zero-GC, in-place ISO C99 backend lowering (`laminar-codegen`, `OverflowSafeSet`, `laminar emit-c`, `E-CODEGEN-*`) in `specs/012-c99-codegen.md` (`2026-12-06`).
- `C-030`: Specify Stage-4 `Oct_≠` fixed-width `i64` overflow verification (`OverflowPolicy`, `E-VERIFY-INT-OVERFLOW`, post-DCE `OverflowSafeSet`) in `specs/011-fixed-width-overflow.md` (`2026-12-06`).
- `C-029`: Implement `.lam` `reactor` `decreases` syntax/elaboration, CLI Horizon-3 diagnostics (`E-FFI-CONTRACT-VIOLATION`, `E-VERIFY-ZENO-MICROSTEP`), and `T03` graduation across `crates/laminar-syntax/` and `crates/laminar-cli/` (`18/18` syntax + `6/6` CLI tests, `2026-12-06`).
- `C-028`: Wire `CompiledArtifact` foreign contract monitors (fixing `BUG-006`), `slice_bytes`, and `_zeno_step_<root>` verification across `crates/laminar-pipeline/` (`19/19` tests, `2026-12-06`).
- `C-027`: Implement `crates/laminar-reactor/` zero-delay logical action graph (`G_0`) Tarjan SCC analysis, lowest-governing-ancestor `ReactorDecl::decreases` resolution, and forward-closed sink cones `C*` (`30/30` tests, `2026-12-06`).
- `C-026`: Implement `crates/laminar-verify/` 4-case `slice_bytes` `Oct_≠` bounds (`LinDef`), asymmetric `eq_bytes` branch length refinement (`EqBytesWitness`), and Zeno variant verifier (`E-VERIFY-ZENO-MICROSTEP`, `34/34` tests, `2026-12-06`).
- `C-025`: Implement `crates/laminar-lpvm/` `O(1)` `Arc<[i64]>` `BytesView` (`slice_bytes`) and Layer-3 `PreCallSnapshot` / `i128` host `ensures` contract monitors (`E-FFI-CONTRACT-VIOLATION`, `19/19` tests, `2026-12-06`).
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
