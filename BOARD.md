# Work Board

Single-piece flow per worker (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`). Cards form an explicit DAG via `depends_on`, declare disjoint write footprints via `owns` (mirroring Reactor `D^∨` effects), and classify expected cognitive complexity via `effort: light | standard | deep | spike` (`DEC-008`); run `./gate --ready` to inspect the tier-grouped parallel frontier.

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — run `./gate --ready` and pull an unblocked card, or dispatch the disjoint ready frontier in parallel)._

## Ready

### C-030: Specify fixed-width `i64` arithmetic overflow verification and static guard elision (`OQ-003-2`)
- **depends_on**: C-029
- **owns**: specs/011-fixed-width-overflow.md
- **effort**: deep
- **because**: Lowering `LPVM_L` `Int` scalars to machine `int64_t` in C99 makes signed overflow (`+`, `-`, `*`, unary `-`) and `INT64_MIN / -1` (`div_int`, `mod_int`) undefined behavior unless bounded statically or trapped deterministically (`OQ-003-2` in `specs/003-horn-verification.md` and `specs/009-bytes-slicing.md`).
- **postcondition**: Author the 5-section specification at the owned `specs/` path defining (1) `OverflowPolicy` (`AllowMathematical` default preserving existing mathematical-`ℤ` contracts vs. `StrictI64` / `--strict-i64` emitting `E-VERIFY-INT-OVERFLOW` with minimal `Oct_≠` boundary witnesses), (2) backward/forward `i64` range obligations on `add_int`, `sub_int`, `mul_int`, `neg_int`, `div_int`, and `mod_int` (including `!(lhs == i64::MIN && rhs == -1)`), and (3) post-DCE `OverflowSafeSet` goal coordinates on `VerifyReport` / `CompiledArtifact` so C99 codegen elides runtime overflow guards on `Oct_≠`-proven operations, with worked `POS-01`–`POS-04` and `NEG-01`–`NEG-04` examples.
- **verify**: `./gate && ./gate --self-test`

### C-031: Specify zero-GC, in-place ISO C99 backend lowering from verified `LPVM_L`
- **depends_on**: C-029
- **owns**: specs/012-c99-codegen.md
- **effort**: deep
- **because**: Laminar currently executes verified Stage-5 `LPVM_L` only via the `crates/laminar-lpvm/` tree-walking interpreter; compiling verified `LPVM_L` to standalone, UB-free ISO C99 (`-std=c99 -Wall -Wextra -Werror`) demonstrates end-to-end zero-GC, zero-refcount native code generation over linear capabilities.
- **postcondition**: Author the 5-section specification at the owned `specs/` path defining (1) C99 representations for scalars, unboxed tuples/sums, destructive in-place `lam_buf_t` (`T02` zero-backtracking linear mutation without refcounting), zero-copy `lam_bytes_t` slice views, `List(Buf)` / `Zip(A)` cells, and `Handle`/`Receipt` tokens, (2) multi-output procedure ABIs, factored `switch_cmp` guard-tree emission, self-tail-call loop lowering, and `OverflowSafeSet`-guided fast-path (`uint64_t` wrap-cast) vs. deterministic checked (`lam_*_i64_checked`) arithmetic, and (3) `extern proc` C99 prototypes, optional standalone `main()` entry/reactor harnesses, and `E-CODEGEN-*` diagnostics with worked `POS-01`–`POS-04` and `NEG-01`–`NEG-04` examples.
- **verify**: `./gate && ./gate --self-test`

### C-032: Implement Stage-4 `Oct_≠` `i64` overflow verification (`E-VERIFY-INT-OVERFLOW`) and `OverflowSafeSet` elision metadata
- **depends_on**: C-030, C-031
- **owns**: crates/laminar-verify/, crates/laminar-pipeline/
- **effort**: deep
- **because**: `laminar-codegen` and `laminar verify --strict-i64` require Stage 4 (`crates/laminar-verify/`) and `CompiledArtifact` (`crates/laminar-pipeline/`) to prove fixed-width `i64` bounds and record statically overflow-free arithmetic goals without regressing default mathematical-`ℤ` verification.
- **postcondition**: Implement `OverflowPolicy` (`AllowMathematical` default, `StrictI64` opt-in via `CompileOptions::with_strict_i64()`), `E-VERIFY-INT-OVERFLOW` with minimal boundary counterexamples (`i64::MAX`, `i64::MIN`, `lhs = i64::MIN, rhs = -1`), and post-DCE `OverflowSafeSet` goal coordinates exposed on `VerifyReport` and `CompiledArtifact`, passing all `C-030` `POS`/`NEG` unit tests alongside all existing workspace tests with zero clippy warnings.
- **verify**: `./gate && cargo test --offline -p laminar-verify -p laminar-pipeline && cargo clippy --offline -p laminar-verify -p laminar-pipeline --tests -- -D warnings`

### C-033: Implement pure-`std` ISO C99 backend (`laminar-codegen`) with `cc -std=c99 -Werror` differential oracle tests
- **depends_on**: C-030, C-031
- **owns**: crates/laminar-codegen/
- **effort**: standard
- **because**: Emitting strictly conforming ISO C99 in an isolated sibling crate depending on `crates/laminar-core/` keeps Wave 13 race-free against `C-032` (`DEC-007`) while mechanically proving C99 compilation and execution equivalence against `crates/laminar-lpvm/`.
- **postcondition**: Scaffold `#![forbid(unsafe_code)]` crate `laminar-codegen` implementing C99 module emission (in-place linear `Buf` mutation, `BytesView` sub-slicing, unboxed multi-output C99 structs, self-tail-call loops, `OverflowSafeSet` fast-path vs. checked `i64` helpers, standalone `main()` harnesses, and `E-CODEGEN-*` diagnostics) and verify every `C-031` `POS`/`NEG` fixture by compiling emitted C99 with `cc -std=c99 -Wall -Wextra -Werror` and asserting identical outputs and zero leaks against `crates/laminar-lpvm/`.
- **verify**: `./gate && cargo test --offline -p laminar-codegen && cargo clippy --offline -p laminar-codegen --tests -- -D warnings`

### C-034: Wire `laminar emit-c` and `--strict-i64` into `crates/laminar-cli/` with end-to-end C99 execution tests
- **depends_on**: C-032, C-033
- **owns**: crates/laminar-cli/
- **effort**: light
- **because**: Agents and human auditors need deterministic CLI subcommands (`laminar emit-c <file.lam> [--entry <proc> | --reactor <Name>] [--strict-i64]` and `laminar verify --strict-i64`) to inspect, verify, and compile standalone C99 artifacts from `.lam` packages.
- **postcondition**: Add `emit-c` and `--strict-i64` flag handling (`--package-root`, `--diagnostics=text|json`, exit codes `0`/`1`/`2`) in `crates/laminar-cli/` and lock end-to-end `.lam -> emit-c -> cc -std=c99 -Werror -> binary` differential equivalence (covering linear `Buf` lenses, `!Bytes` `PacketRouter`, Zeno-bounded `RetryWorker`, and `E-VERIFY-INT-OVERFLOW` JSON/text diagnostics) in `crates/laminar-cli/tests/cli_e2e.rs`.
- **verify**: `./gate && cargo test --offline && cargo clippy --offline --workspace --tests -- -D warnings`

## Done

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
