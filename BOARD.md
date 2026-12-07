# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on`, declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects), and classify expected cognitive complexity via `effort: light | standard | deep | spike` (`DEC-008`); run `./gate --ready` to inspect the tier-grouped parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-048: Specify POSIX/C99 `pthread` parallel reactor worker pool and deterministic slab free-list recycling
- **depends_on**: `C-047`
- **owns**: `specs/017-c99-parallel-and-slab-pools.md`
- **effort**: `deep`
- **because**: Native ISO C99 reactors currently execute single-threaded and return reclaimed `!Bytes` slabs directly to libc `free()`; specifying how `specs/013-parallel-reactor-scheduler.md`'s stratified 64-bit `i_anc` mask scheduler maps onto POSIX/C99 `pthread` worker pools (`OQ-013-3`) with thread-local frozen slab lists (`OQ-014-2`) and deterministic fixed-size slab free-list recycling (`OQ-014-3`) locks concurrency, epoch-reclamation, and CLI contracts before codegen work (`DEC-004`, `docs/roadmap.md` Bridges 1 & 2).
- **postcondition**: Specification 017 conforms to `G06` (all 5 canonical sections), formalizing (1) POSIX/C99 `pthread` multi-worker reactor lowering over stratified 64-bit `γ_N` chain masks (`M_pending(< L) & anc_mask_strict == 0`, quiescent-barrier splicing of thread-local frozen slab lists into `lam_rt_frozen_head`, deterministic lowest-`topo_rank` fault selection, and `emit-c --threads <N>` semantics), (2) opt-in deterministic fixed-size slab free-list recycling (`--slab-pool`) beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` preserving `lam_rt_epoch_stats_t` and zero GC/refcounting on linear types, and (3) worked `POS-01`..`04` & `NEG-01`..`04` repair diagnostics.
- **verify**: `./gate && ./gate --self-test`

### C-049: Specify pure bitwise/shift/rotate `i64` builtins, monitored C99 FFI wrappers, and OS host drivers
- **depends_on**: `C-047`
- **owns**: `specs/018-bitwise-and-monitored-c99-ffi.md`
- **effort**: `deep`
- **because**: Cryptographic and wire-protocol kernels need pure UB-free bitwise, shift, and rotate `i64` primitives (`OQ-016-1`), raw C99 foreign functions behind `lam_ext_*` lack optional Layer-2/Layer-3 runtime contract monitors (`OQ-012-3`), and real systems reactors require reusable monotonic clock, timer, and loopback-socket host drivers across Rust `HostRegistry` and C99 headers (`DEC-004`, `docs/roadmap.md` Bridge 4).
- **postcondition**: Specification 018 conforms to `G06` (all 5 canonical sections), formalizing (1) pure bitwise/shift/rotate `i64` builtins (`bitand_i64`, `bitor_i64`, `bitxor_i64`, `shl_i64`, `lshr_i64`, `rotr_i64`, and any companion unary/rotate ops) with masked shift counts (`shift & 63`) eliminating ISO C99 §6.5.7¶3 UB, `Oct_≠` singleton folding + `[MIN_I64, MAX_I64]` `--strict-i64` safety, and `E-FFI-BUILTIN-SHADOW`, (2) optional Layer-2/Layer-3 C99 contract wrappers (`lam_monitored_ext_*`, `--monitored-ffi`) enforcing linear ledger and `PreCallSnapshot` `ensures` blame attribution around `lam_ext_*`, (3) pure-`std` Rust `HostRegistry` and C99 clock/timer/loopback-socket driver contracts with `HostPurity` thread-safety rules, and (4) worked `POS-01`..`04` & `NEG-01`..`04` repair diagnostics.
- **verify**: `./gate && ./gate --self-test`

### C-050: Specify Stage-1 monomorphized generic `struct`/`enum` ADTs and linear-enum dead payload preservation
- **depends_on**: `C-047`
- **owns**: `specs/019-generic-adts.md`
- **effort**: `deep`
- **because**: Horizon-6 named ADTs (`specs/015-surface-adts.md`) are monomorphic, forcing boilerplate duplication for generic containers (`Pair(A, B)`, `Option(T)`, `Result(T, E)`) (`OQ-015-1`), while `crates/laminar-verify/src/dce.rs:1435` currently drops `UnpackInl`/`UnpackInr` on linear sums when an unrestricted payload is unused, triggering spurious Stage-5 `E-LPVM-LINEAR-DROP` (`OQ-015-5`); specifying both together preserves zero kernel growth for generic ADTs while formalizing the exact DCE preservation invariant (`DEC-004`, `docs/roadmap.md` Bridge 4).
- **postcondition**: Specification 019 conforms to `G06` (all 5 canonical sections), formalizing (1) Stage-1 parametric `struct`/`enum` syntax, type-argument instantiation, linearity/`!`-peeling propagation over type parameters, recursive/infinite instantiation rejection (`E-ADT-*`), module-import linking, and deterministic monomorphization directly onto monomorphic unboxed `Tensor`/`Sum` in `crates/laminar-syntax/` with zero changes to `crates/laminar-lpvm/` or `crates/laminar-verify/`, (2) the exact Stage-4 DCE preservation rule retaining `UnpackInl`/`UnpackInr` whenever `sum_in` has linear `PlainType` (`OQ-015-5`, tracked as `BUG-012`), and (3) worked `POS-01`..`04` & `NEG-01`..`04` repair diagnostics.
- **verify**: `./gate && ./gate --self-test`

### C-051: Implement Stage-1 monomorphized generic/parametric `struct`/`enum` ADTs in `crates/laminar-syntax/`
- **depends_on**: `C-050`
- **owns**: `crates/laminar-syntax/`
- **effort**: `standard`
- **because**: Realizing `C-050` brings reusable generic `struct` and `enum` containers to `.lam` via deterministic Stage-1 monomorphization while keeping `crates/laminar-lpvm/` and `crates/laminar-verify/` completely untouched (`OQ-015-1`, `docs/roadmap.md` Bridge 4).
- **postcondition**: `crates/laminar-syntax/` lexes, parses, links across modules, linearity-checks, and monomorphizes parametric `struct`/`enum` declarations and instantiations (including exhaustive `match`, `!`-peeling, and infinite-instantiation/arity `E-ADT-*` diagnostics) directly onto existing `Tensor`/`Sum` IR per `C-050`, passing all `C-050` `POS`/`NEG` unit and integration tests with zero kernel edits and zero clippy warnings.
- **verify**: `cargo test --offline -p laminar-syntax`

### C-052: Fix `OQ-015-5` (`BUG-012`), implement pure bitwise/shift/rotate builtins, and add OS `HostRegistry` drivers
- **depends_on**: `C-049`, `C-050`
- **owns**: `BUGS.md`, `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/`
- **effort**: `standard`
- **because**: Owned `match` arms discarding an unused unrestricted payload of a linear enum currently fail Stage-5 linearity due to `crates/laminar-verify/src/dce.rs:1435` (`OQ-015-5`), cryptographic/protocol workloads need pure bitwise/shift/rotate `i64` builtins (`OQ-016-1`), and systems reactors need reusable `#![forbid(unsafe_code)]` pure-`std` clock, timer, and loopback-socket `HostRegistry` drivers per `C-049` and `C-050`.
- **postcondition**: `BUG-012` is registered in `BUGS.md` before fixing (`DEC-005`) and closed with a regression test proving linear-sum `UnpackInl`/`UnpackInr` preservation in `crates/laminar-verify/src/dce.rs`; pure bitwise/shift/rotate `i64` builtins (`OQ-016-1`, `E-FFI-BUILTIN-SHADOW`, `Oct_≠` singleton folding + `[MIN_I64, MAX_I64]` `--strict-i64` safety) and reusable pure-`std` monotonic clock, timer, and loopback-socket `HostRegistry` drivers pass all `C-049`/`C-050` unit and pipeline tests with zero clippy warnings.
- **verify**: `cargo test --offline -p laminar-lpvm && cargo test --offline -p laminar-verify && cargo test --offline -p laminar-pipeline`

### C-053: Implement C99 `pthread` parallel reactor worker pool and deterministic slab free-list recycling
- **depends_on**: `C-048`
- **owns**: `crates/laminar-codegen/`
- **effort**: `deep`
- **because**: Realizing `C-048` ports Laminar's stratified 64-bit `i_anc` parallel reactor scheduler (`OQ-013-3`) onto POSIX/C99 `pthread` worker pools with thread-local frozen slab lists (`OQ-014-2`) and layers deterministic fixed-size slab free-list recycling (`OQ-014-3`) beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` for multi-core, jitter-free native daemons (`docs/roadmap.md` Bridges 1 & 2).
- **postcondition**: `crates/laminar-codegen/` emits strictly conforming POSIX/C99 `pthread` parallel reactor worker pools over 64-bit `γ_N` chain masks with quiescent-barrier thread-local slab splicing and opt-in fixed-size slab free-list recycling per `C-048`, verified with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 -pthread` differential oracle tests proving `1`-vs-`N` byte-identical outputs, bounded `O(1)` live slabs, and zero post-warmup allocator churn with zero clippy warnings.
- **verify**: `cargo test --offline -p laminar-codegen`

### C-054: Implement UB-free C99 bitwise/shift/rotate lowering, `lam_monitored_ext_*` wrappers, and OS driver headers
- **depends_on**: `C-049`, `C-053`
- **owns**: `crates/laminar-codegen/`
- **effort**: `standard`
- **because**: Sequencing the second focused `crates/laminar-codegen/` pass after `C-053` avoids write conflicts while realizing `C-049`'s UB-free `uint64_t` bitwise/shift/rotate lowering (`OQ-016-1`), optional Layer-2/Layer-3 `lam_monitored_ext_*` C99 contract wrappers (`OQ-012-3`), and C99 clock/timer/socket driver headers (`docs/roadmap.md` Bridge 4).
- **postcondition**: `crates/laminar-codegen/` lowers pure bitwise/shift/rotate builtins to UB-free `uint64_t` C99 expressions with masked shift counts (`shift & 63`), generates optional `lam_monitored_ext_*` Layer-2/Layer-3 C99 contract wrappers checking linear ledger and `PreCallSnapshot` `ensures` blame attribution, and emits reusable C99 clock/timer/loopback-socket driver headers per `C-049`, verified with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential and negative contract-violation oracle tests with zero clippy warnings.
- **verify**: `cargo test --offline -p laminar-codegen`

### C-055: Wire Horizon-7 CLI flags, showcase examples, repair benchmarks, and full CLI/C99 differential e2e checks
- **depends_on**: `C-051`, `C-052`, `C-054`
- **owns**: `examples/`, `benchmarks/`, `crates/laminar-cli/src/`, `crates/laminar-cli/tests/cli_e2e.rs`, `crates/laminar-cli/tests/examples_gallery.rs`, `crates/laminar-cli/tests/repair_benchmarks.rs`
- **effort**: `light`
- **because**: Closing Horizon 7 exposes `emit-c --threads <N>`, `--slab-pool`, and `--monitored-ffi` in `laminar-cli`, expands `examples/` and `benchmarks/` with Horizon-7 generic-ADT, bitwise-crypto, parallel/pooled-C99, and monitored-FFI workloads, and locks full CLI/C99 differential equivalence across the workspace.
- **postcondition**: `crates/laminar-cli/` supports `emit-c --threads <N>`, `--slab-pool`, and `--monitored-ffi` with deterministic exit codes and structured text/JSON diagnostics; `examples/` and `benchmarks/` include Horizon-7 showcase programs and broken/gold repair cases; and `crates/laminar-cli/tests/cli_e2e.rs`, `crates/laminar-cli/tests/examples_gallery.rs`, and `crates/laminar-cli/tests/repair_benchmarks.rs` pass end-to-end differential checks alongside the full workspace test and gate suites.
- **verify**: `cargo test --offline && ./gate && ./gate --self-test`

## Done

- `C-047`: Add Horizon-6 runnable `.lam` showcase examples (`examples/protocol_adts.lam`, `examples/wrapping_hash_kernel.lam`, `examples/compact_header_cache.lam`, `examples/mutual_tco_fsm.lam`, `examples/README.md`) and CLI/C99 `--strict-i64` differential e2e checks (`10/10` gallery + `6/6` `cli_e2e` + `6/6` `repair_benchmarks` + `7/7` CLI unit; `255/255` workspace tests, `2026-12-07`).
- `C-044`: Implement Stage-1 named `struct`/`enum` lexer, `LL(1)` parser (`allow_struct_lit`, `~u.field`, `..`), multi-file `TopDeclKind::{Struct, Enum}` linking, nominal type/linearity elaboration (`!`-peeling, `G_adt` DFS, unit-safe `Tensor`/right-associated `Sum`, all 15 `E-ADT-*` codes), `eval_const_state_init`, and exhaustive `match` lowering in `crates/laminar-syntax/` (`18/18` unit + `13/13` `adt_surface` integration tests, `2026-12-07`).
- `C-046`: Implement branch-free `uint64_t` C99 lowering for `wrapping_{add,sub,mul}_i64`, direct `lam_bytes_compact` lowering for `compact_bytes`, and Tarjan SCC tagged `switch` mutual-TCO trampolines (`O(1)` C stack depth, coexisting with self-TCO `while (1)`) in `crates/laminar-codegen/` with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` oracle tests (`10/10` unit + `24/24` oracle tests, `2026-12-07`).
- `C-045`: Implement pure builtins `wrapping_{add,sub,mul}_i64` (exact two's-complement `i64` semantics, `Oct_≠` singleton folding + `[MIN_I64, MAX_I64]` bounds safe under `--strict-i64`) and `compact_bytes` (`BytesView::compact` slab detachment + `Oct_≠` forward/backward `len` transfer, `E-FFI-BUILTIN-SHADOW`) across `crates/laminar-{lpvm,verify,pipeline}/` (`21/21` lpvm + `42/42` verify + `30/30` pipeline tests, `2026-12-07`).
- `C-041`: Specify Stage-1 surface named `struct`/`enum` ADTs, `LL(1)` syntax, linear vs unrestricted `!`-peeling rules, exhaustive `match` lowering onto unboxed `Tensor`/`Sum` with zero kernel growth, module visibility, and 15 `E-ADT-*` diagnostics in `specs/015-surface-adts.md` (`2026-12-07`).
- `C-042`: Specify pure builtins `wrapping_{add,sub,mul}_i64` (`uint64_t` branch-free C99 lowering, `--strict-i64` safe), `compact_bytes(s: !Bytes) -> !Bytes` (`BytesView::compact`, `lam_bytes_compact`, `E-FFI-BUILTIN-SHADOW`), and mutual-TCO Tarjan SCC tagged `switch` trampolines (`O(1)` C stack depth) in `specs/016-wrapping-compact-tco.md` (`2026-12-07`).
- `C-043`: Build closed-loop agent repair benchmark corpus (`benchmarks/`, 15 broken/gold `.lam` pairs spanning `E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, and `E-CODEGEN-*`) and automated text/JSONL diagnostic & C99/1-2-4-thread gold-repair harness in `crates/laminar-cli/tests/repair_benchmarks.rs` (`6/6` benchmark tests; `222/222` workspace tests, `2026-12-07`).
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
- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).

_Archived Horizon-1 completed cards `C-001`–`C-012` (core compiler, `specs/` `001`–`004`, `2026-12-05`; preserved in git history) to keep `## Done` within `G04`'s 50-entry rolling cap while retaining `C-000` and all `JOURNAL.md`-cited cards._
