# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on`, declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects), and classify expected cognitive complexity via `effort: light | standard | deep | spike` (`DEC-008`); run `./gate --ready` to inspect the tier-grouped parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-041: Specify surface named `struct` & `enum` ADTs elaborated onto unboxed `Tensor`/`Sum`
- **depends_on**: `C-040`
- **owns**: `specs/015-surface-adts.md`
- **effort**: `deep`
- **because**: Domain records and tagged protocol variants currently desugar manually into anonymous binary tuples (`A * B`) and sums (`A + B`); specifying named `struct`/`enum` syntax, linearity/unrestrictedness rules, exhaustive `match` lowering, and module-import/linking elaboration directly onto existing `LPVM_L` `Tensor`/`Sum` representations ensures zero kernel growth (`DEC-004`, `docs/roadmap.md` Bridge 4).
- **postcondition**: Specification 015 conforms to `G06` (all 5 canonical sections), formalizing `LL(1)` `struct`/`enum` declarations, construction, field/destructuring access, exhaustive `match` lowering onto unboxed `Tensor`/`Sum` (`specs/012-c99-codegen.md` §2.2), linear vs `!`-unrestricted ADT rules, module-import visibility (`specs/005-module-imports.md`), zero changes to `crates/laminar-lpvm/` and `crates/laminar-verify/`, and worked `POS-01`..`04` & `NEG-01`..`04` repair diagnostics.
- **verify**: `./gate && ./gate --self-test`

### C-042: Specify explicit wrapping `i64` ops, `.lam` `compact_bytes` builtin, and mutual-TCO SCC trampolines
- **depends_on**: `C-040`
- **owns**: `specs/016-wrapping-compact-tco.md`
- **effort**: `deep`
- **because**: Cryptographic/hashing kernels lack intentional two's-complement wrapping arithmetic (`OQ-011-1`), `.lam` programs lack a first-class `compact_bytes` builtin for detaching retained sub-slices (`OQ-014-1` / `OQ-009-2`), and mutually tail-recursive SCCs consume `O(depth)` C stack frames (`OQ-012-1`); locking all three semantics and diagnostic contracts in one specification before parallel implementation prevents cross-crate drift (`DEC-004`, `docs/roadmap.md` Bridges 2 & 4).
- **postcondition**: Specification 016 conforms to `G06` (all 5 canonical sections), formalizing pure builtins `wrapping_{add,sub,mul}_i64` (`ensures MIN_I64 <= out <= MAX_I64`, branch-free `uint64_t` C99 lowering, `--strict-i64` compatibility), `compact_bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`, `E-FFI-BUILTIN-SHADOW`, `BytesView::from_vec`, C99 `lam_bytes_compact`), mutual-TCO SCC detection and tagged `switch` trampoline emission (`O(1)` C stack depth), and worked `POS-01`..`04` & `NEG-01`..`04` repair diagnostics.
- **verify**: `./gate && ./gate --self-test`

### C-043: Build closed-loop agent repair benchmark corpus and automated diagnostic/gold-repair harness
- **depends_on**: `C-040`
- **owns**: `benchmarks/`, `crates/laminar-cli/tests/repair_benchmarks.rs`
- **effort**: `light`
- **because**: `CHARTER.md` hypothesizes that structured `FAIL [E-*]` repair blocks accelerate autonomous agent convergence, yet the repository has no reproducible broken-vs-gold `.lam` repair corpus or automated harness verifying diagnostic codes, structured JSONL repair blocks, and clean compilation of every gold repair (`docs/roadmap.md` Bridge 3).
- **postcondition**: A curated corpus under `benchmarks` covers representative faulty `.lam` programs paired with deterministic gold repairs spanning `E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, and `E-CODEGEN-*`, and an automated harness in `crates/laminar-cli/` verifies that every faulty case emits the expected structured repair block (`text` and `--diagnostics=json`) and every gold repair passes `check`/`verify` (and `emit-c` where applicable).
- **verify**: `cargo test --offline -p laminar-cli --test repair_benchmarks && ./gate`

### C-044: Implement named `struct`/`enum` parser, type/linearity elaboration, and exhaustive `match` lowering in `crates/laminar-syntax/`
- **depends_on**: `C-041`
- **owns**: `crates/laminar-syntax/`
- **effort**: `standard`
- **because**: Realizing `C-041` brings ergonomic named records, tagged algebraic enums, and exhaustive `match` pattern matching to `.lam` while keeping `crates/laminar-lpvm/` and `crates/laminar-verify/` untouched (`docs/roadmap.md` Bridge 4).
- **postcondition**: `crates/laminar-syntax/` parses, type/linearity-elaborates, and links named `struct` and `enum` definitions (including multi-file imports) and exhaustive `match` expressions directly onto `Tensor`/`Sum` IR per `C-041`, emitting exact structured diagnostics for unknown types/fields/variants, non-exhaustive matches, and linear ADT misuse, with full unit and elaboration tests passing.
- **verify**: `cargo test --offline -p laminar-syntax`

### C-045: Implement `wrapping_{add,sub,mul}_i64` and `compact_bytes` pure builtins across `laminar-{lpvm,verify,pipeline}`
- **depends_on**: `C-042`
- **owns**: `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/`
- **effort**: `standard`
- **because**: Implementing the interpreter, `Oct_≠` verification, and pipeline builtin contracts from `C-042` unlocks intentional two's-complement wrapping arithmetic (`OQ-011-1`) and first-class `!Bytes` slice compaction (`OQ-014-1` / `OQ-009-2`) across verified `.lam` programs (`docs/roadmap.md` Bridges 2 & 4).
- **postcondition**: `crates/laminar-lpvm/`, `crates/laminar-verify/`, and `crates/laminar-pipeline/` implement pure builtins `wrapping_add_i64`, `wrapping_sub_i64`, `wrapping_mul_i64` (exact two's-complement `i64` semantics + `Oct_≠` `[MIN_I64, MAX_I64]` bounds safe under `--strict-i64`) and `compact_bytes` (`BytesView::from_vec` detaching backing slabs + `Oct_≠` `len(out) == len(in)`), enforcing `E-FFI-BUILTIN-SHADOW` with full unit and pipeline tests.
- **verify**: `cargo test --offline -p laminar-lpvm && cargo test --offline -p laminar-verify && cargo test --offline -p laminar-pipeline`

### C-046: Implement C99 `uint64_t` wrapping `i64` ops, `compact_bytes`, and mutual-TCO SCC trampolines in `crates/laminar-codegen/`
- **depends_on**: `C-042`
- **owns**: `crates/laminar-codegen/`
- **effort**: `standard`
- **because**: Implementing the C99 lowering half of `C-042` discharges `OQ-011-1`, `OQ-014-1`, and `OQ-012-1` in native binaries with zero C undefined behavior and `O(1)` C stack depth for mutually tail-recursive state machines (`docs/roadmap.md` Bridges 2 & 4).
- **postcondition**: `crates/laminar-codegen/` lowers `wrapping_{add,sub,mul}_i64` to branch-free `uint64_t` arithmetic, lowers `compact_bytes` directly to `lam_bytes_compact`, fuses mutually tail-recursive multi-procedure SCCs into tagged `switch` trampolines achieving `O(1)` C stack depth, and locks all three features with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential oracle tests.
- **verify**: `cargo test --offline -p laminar-codegen`

### C-047: Add Horizon-6 `.lam` showcase examples and CLI/C99 differential e2e checks
- **depends_on**: `C-043`, `C-044`, `C-045`, `C-046`
- **owns**: `examples/`, `crates/laminar-cli/src/`, `crates/laminar-cli/tests/cli_e2e.rs`, `crates/laminar-cli/tests/examples_gallery.rs`
- **effort**: `light`
- **because**: Integrating Horizon 6's named `struct`/`enum` ADTs (`C-044`), wrapping `i64` hashing and `compact_bytes` builtins (`C-045`), and mutual-TCO C99 trampolines (`C-046`) alongside the closed-loop repair corpus (`C-043`) into `examples/` and CLI/C99 e2e tests closes Horizon 6 end to end.
- **postcondition**: `examples/` includes runnable Horizon-6 `.lam` showcase programs (named `struct`/`enum` protocol ADTs, wrapping `i64` hash kernels, `compact_bytes` bounded-heap header caching, and deep mutual-TCO state machines) verified identically across `laminar run` and `laminar emit-c --strict-i64` (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`) in `crates/laminar-cli/tests/examples_gallery.rs` and `crates/laminar-cli/tests/cli_e2e.rs`.
- **verify**: `cargo test --offline && ./gate && ./gate --self-test`

## Done

- `C-040`: Wire `laminar run --threads <N>` (`1..=256`, deterministic exit code `2` on invalid values/subcommands, Stage-5.5 parallel host diagnostics, `1/2/4`-worker byte-identical stdout) and multi-thousand-step `laminar emit-c --strict-i64` bounded-heap `LAMINAR_TRACE_EPOCHS` e2e checks into `crates/laminar-cli/src/lib.rs` and `crates/laminar-cli/tests/cli_e2e.rs` (`7/7` unit + `4/4` binary e2e + `6/6` gallery; `216/216` workspace tests, `2026-12-07`).

- `C-039`: Implement tag-epoch `!Bytes` slab reclamation (`lam_rt_epoch_reclaim`, `lam_mark_<slug>`, `lam_bytes_compact`, `LAMINAR_TRACE_EPOCHS`, `lam_rt_step_depth` re-entrancy trap, zero GC/refcounting on linear types) in `crates/laminar-codegen/` with multi-thousand-step `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` bounded-memory oracle tests (`7/7` unit + `19/19` oracle tests, `2026-12-07`).
- `C-038`: Implement `#![forbid(unsafe_code)]` multi-worker `std::thread::scope` reactor scheduler over stratified 64-bit `γ_N` chain masks (`StratifiedPendingMasks`, `ParallelHostView: Send + Sync`, `ParallelTagPlan`, `E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`, `E-SCHED-INVALID-THREADS`, deterministic `earliest_fault_rank`) across `crates/laminar-lpvm/`, `crates/laminar-reactor/`, and `crates/laminar-pipeline/` (`20/20` lpvm + `32/32` reactor + `29/29` pipeline tests, `2026-12-07`).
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
