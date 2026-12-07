# From Research Compiler to Usable Systems Language

This roadmap bridges Laminar's completed foundational research compiler (**Horizons 1–6**, `C-000`–`C-047`) to a practical, multi-core, bounded-memory systems language fulfilling `CHARTER.md` and `docs/foundations.md`.

---

## Where Laminar Stands Today (Horizons 1–6 Complete)

Across **9 pure-`std`, `#![forbid(unsafe_code)]` Rust crates** (`crates/laminar-core/`, `crates/laminar-lpvm/`, `crates/laminar-flow/`, `crates/laminar-verify/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`, `crates/laminar-codegen/`, `crates/laminar-syntax/`, `crates/laminar-cli/`) with zero external dependencies and **255/255 passing workspace tests** (`< 1s` offline), Laminar proves all three pillars, executes deterministic multi-core reactors, checks named algebraic data types with zero kernel growth, and compiles verified `.lam` programs directly to bounded-memory, `O(1)`-stack native ISO C99:

| Horizon | Cards & Specs | Verified Capabilities Delivered |
| :--- | :--- | :--- |
| **Horizon 1 — Core Compiler** | `C-000`–`C-012`, `specs/000-spec-standard.md`–`specs/004-surface-and-pipeline.md` | Bidirectional `λ_F⁰` flow typing (`Γ₁ ⊢ t : A ⊣ Γ₂`, `Γ₁ ⊢ u : A/B ⊣ Γ₂`), two-tier split-lens & recursive `Zip(A)` zipper defunctionalization, zero-backtracking `LPVM_L` (`T02`, `T05`), tight integer `Oct_≠` backward Horn verification (`T06` `≠-Tighten` + bounded residual splitting) & 2-phase neededness DCE, `Reactor⁰` causality DAG `γ_N(r)` with 64-bit `i_anc` masks & `OutLin`/`OutShare` ownership, `.lam` `LL(1)` frontend, and `laminar` CLI (`check`, `verify`, `emit-lpvm`, `run`). |
| **Horizon 2 — Modularity & Host FFI** | `C-013`–`C-021`, `specs/005-module-imports.md`–`specs/007-host-ffi.md` | Package-confined multi-file `.lam` module DAGs (`G_mod`, prefix-free `slug(stem)__name` linking), immutable byte-slice literals (`b"..." : !Bytes`) with static `Oct_≠` length seeding, bounded `physical action` ingress (`capacity`, `ShutdownMode`), safe-Rust `HostRegistry` & `HostCallCtx` capability tokens, and Layer-2 Host Call Linear Ledger verification (`E-FFI-LINEAR-VIOLATION`). |
| **Horizon 3 — Runtime Monitors, Zero-Copy Slicing & Zeno Bounds** | `C-022`–`C-029`, `specs/008-host-contract-monitors.md`–`specs/010-reactor-zeno-bounds.md` | Layer-3 `O(m)` zero-clone `PreCallSnapshot` + `i128` host `ensures` contract monitors (`E-FFI-CONTRACT-VIOLATION`), `O(1)` `Arc<[i64]>` `BytesView` sub-slicing (`slice_bytes`) with 4-case `Oct_≠` bounds & asymmetric `eq_bytes` branch length refinement, and zero-delay `G_0` Tarjan SCC Zeno microstep ranking verification (`decreases` on `Reactor⁰` state, `E-VERIFY-ZENO-MICROSTEP`). |
| **Horizon 4 — Fixed-Width Overflow & Native ISO C99** | `C-030`–`C-034`, `specs/011-fixed-width-overflow.md`–`specs/012-c99-codegen.md` | Stage-4 `OverflowPolicy::{AllowMathematical, StrictI64}` (`--strict-i64`, `E-VERIFY-INT-OVERFLOW`, deterministic `E-VERIFY-DIV-BY-ZERO` precedence), post-DCE `OverflowSafeSet` (`BTreeSet<GoalCoord>`), and pure-`std` ISO C99 backend (`laminar-codegen` / `laminar emit-c`) emitting zero-GC, zero-refcount in-place `lam_buf_t`/`List`/`Zip`, `O(1)`-stack `while (1)` self-TCO, branch-free proven `i64` fast paths with CERT-C UB-free `lam_*_i64_checked` fallbacks, and `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential equivalence against `laminar run`. |
| **Horizon 5 — Multi-Core Reactors, Bounded C99 Epochs & Examples Gallery** | `C-035`–`C-040`, `specs/013-parallel-reactor-scheduler.md`–`specs/014-c99-epoch-reclamation.md` | `#![forbid(unsafe_code)]` multi-worker `std::thread::scope` reactor execution over stratified 64-bit `γ_N` chain masks (`StratifiedPendingMasks`, `ParallelHostView: Send + Sync`, `E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`, `E-SCHED-INVALID-THREADS`, deterministic `earliest_fault_rank`, `laminar run --threads <N>`), deterministic C99 tag-epoch `!Bytes` slab reclamation (`lam_rt_epoch_reclaim`, `lam_mark_<slug>`, `lam_bytes_compact`, `lam_rt_step_depth` re-entrancy trap, `LAMINAR_TRACE_EPOCHS`, zero GC/refcounting on linear types), and curated runnable `examples/` gallery locked by CLI/C99 differential tests. |
| **Horizon 6 — Surface ADTs, Wrapping/Compaction, Mutual-TCO & Repair Benchmarks** | `C-041`–`C-047`, `specs/015-surface-adts.md`–`specs/016-wrapping-compact-tco.md` | Stage-1 named `struct`/`enum` ADTs & exhaustive `match` (`15` `E-ADT-*` codes, `!`-peeling, multi-file linking) elaborated onto unboxed `Tensor`/`Sum` with zero kernel growth, pure builtins `wrapping_{add,sub,mul}_i64` (`uint64_t` branch-free C99, `--strict-i64` safe) and `compact_bytes` (`BytesView::compact`, `lam_bytes_compact`, `E-FFI-BUILTIN-SHADOW`), Tarjan SCC mutual-TCO tagged `switch` trampolines (`O(1)` C stack depth), closed-loop `benchmarks/` repair corpus (`15` broken/gold pairs), and expanded `10`-example CLI/C99 `--strict-i64` differential gallery. |

Every architectural seam in `docs/foundations.md` (Seam A: `λ_F⁰ → LPVM_L`, Seam B: `Reactor⁰` static port ownership, Seam C: whole-step Horn verification) is now executable end-to-end with named surface ADTs, multi-core deterministic reactor scheduling, bounded-heap C99 epoch reclamation, `O(1)`-stack mutual-TCO trampolines, zero GC or refcounting on linear capabilities, and zero `unsafe` Rust.

---

## The Four Engineering Bridges to a Usable Systems Language

Closing the gap between a verified research compiler and a dependable systems toolchain rests on four focused engineering bridges. Bridges 1–4's Horizon 5–6 targets are **Complete (`C-035`–`C-047`)**; native POSIX/C99 `pthread` parallel reactor worker pools, deterministic fixed-size slab free-list recycling, pure bitwise/shift/rotate `i64` builtins, monitored C99 FFI contract wrappers (`lam_monitored_ext_*`), reusable OS clock/timer/socket host drivers, and Stage-1 monomorphized generic ADTs anchor **Horizon 7 (`C-048`–`C-055`)**.

### Bridge 1 — True Multi-Core Parallel Reactor Execution (Horizon 5 Complete: `C-035`, `C-038`, `C-040`; Horizon 7: `C-048`, `C-053`, `C-055`)

- **Horizon 5 — Complete (`C-035`, `C-038`, `C-040`)**: Specified (`specs/013-parallel-reactor-scheduler.md`) and implemented a pure-`std` `#![forbid(unsafe_code)]` `std::thread::scope` multi-worker tag scheduler dispatching causally ready reactions whenever `(M_pending(< l(n)) & anc_mask_strict(n)) == 0`, with `ParallelHostView: Send + Sync`, Stage-5.5 `E-FFI-NOT-THREAD-SAFE` / `E-FFI-PARALLEL-EFFECT-RACE` checks, deterministic `earliest_fault_rank`, and `laminar run --threads <N>` locked by `1`-vs-`2`/`4`/`8`-worker byte-identical trace tests.
- **Horizon 7 target (`C-048`, `C-053`, `C-055`)**: Mirror the exact same stratified 64-bit `i_anc` mask scheduler onto POSIX/C99 `pthread` worker thread pools inside `crates/laminar-codegen/` with thread-local frozen slab lists spliced at quiescent tag barriers (`OQ-013-3`, `OQ-014-2`), exposed via `laminar emit-c --threads <N>`.

### Bridge 2 — Bounded Heap Memory for Long-Running Native Daemons (Horizons 5–6 Complete: `C-036`, `C-039`, `C-040`, `C-042`, `C-045`–`C-047`; Horizon 7: `C-048`, `C-053`, `C-055`)

- **Horizon 5 — Complete (`C-036`, `C-039`, `C-040`)**: Specified (`specs/014-c99-epoch-reclamation.md`) and implemented deterministic **tag-epoch `!Bytes` slab reclamation** (`lam_rt_epoch_reclaim`) in `crates/laminar-codegen/`, discharging `OQ-012-2` with zero GC and zero refcounting on linear types, retaining slabs reachable from persistent reactor `state` and queued `Q_E` payloads, and proving `O(1)` live slabs over multi-thousand-step `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` runs via `LAMINAR_TRACE_EPOCHS` alongside `lam_bytes_compact` (`OQ-009-2`).
- **Horizon 6 — Complete (`C-042`, `C-045`, `C-046`, `C-047`)**: Promoted `compact_bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`, `E-FFI-BUILTIN-SHADOW`, `BytesView::compact`, C99 `lam_bytes_compact`) to a first-class pure `.lam` builtin (`specs/016-wrapping-compact-tco.md`, discharging `OQ-014-1` / `OQ-009-2`).
- **Horizon 7 target (`C-048`, `C-053`, `C-055`)**: Layer deterministic fixed-size slab free-list recycling (`--slab-pool`) beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` for zero post-boot allocator jitter on hard real-time embedded targets (`OQ-014-3`), paired with thread-local epoch lists for multi-core C99 reactors (`OQ-014-2`).

### Bridge 3 — Checked-In `examples/` Corpus & Closed-Loop Agent Repair Benchmarks (Horizons 5–6 Complete: `C-037`, `C-040`, `C-043`, `C-047`; Horizon 7: `C-055`)

- **Horizon 5 — Complete (`C-037`, `C-040`)**: Checked in the curated runnable single- and multi-file `.lam` showcase gallery under `examples/` (linear `Buf` framing, `Zip` list lenses, zero-copy `!Bytes` multicast routers, Zeno-bounded retry reactors, and `--strict-i64` arithmetic kernels), locked against bit-rot by automated CLI + `cc -std=c99 -Wall -Wextra -Werror -pedantic` differential tests (`crates/laminar-cli/tests/examples_gallery.rs`).
- **Horizon 6 — Complete (`C-043`, `C-047`)**: Built the reproducible closed-loop agent repair benchmark corpus under `benchmarks/` (`15` broken/gold `.lam` pairs spanning `E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, and `E-CODEGEN-*`) with automated text/JSONL diagnostic & C99/1-2-4-thread gold-repair verification (`crates/laminar-cli/tests/repair_benchmarks.rs`), and expanded `examples/` to `10` differential showcase programs covering Horizon-6 ADTs, wrapping hashes, compaction, and mutual-TCO FSMs.
- **Horizon 7 target (`C-055`)**: Expand `examples/` and `benchmarks/` with Horizon-7 generic-ADT, bitwise-crypto, parallel/pooled-C99, and monitored-FFI workloads locked by full CLI/C99/pthread differential e2e checks.

### Bridge 4 — Surface `struct`/`enum` Algebraic Data Types, Systems Primitives & Native OS I/O (Horizon 6 Complete: `C-041`, `C-042`, `C-044`–`C-047`; Horizon 7: `C-049`–`C-052`, `C-054`, `C-055`)

- **Horizon 6 — Complete (`C-041`, `C-042`, `C-044`–`C-047`)**:
  1. **Named `struct` & `enum` ADTs with zero kernel growth (`C-041`, `C-044`, `C-047`)**: Specified (`specs/015-surface-adts.md`) and implemented named records, tagged algebraic enums, and exhaustive `match` expressions in `crates/laminar-syntax/` elaborated directly onto existing unboxed `LPVM_L` `Tensor` and 4-case unit-erased `Sum` representations (`specs/012-c99-codegen.md` §2.2), preserving an unchanged `crates/laminar-lpvm/` and `crates/laminar-verify/` verification kernel.
  2. **Explicit wrapping `i64` ops (`OQ-011-1`) & `.lam` `compact_bytes` builtin (`OQ-014-1` / `OQ-009-2`) (`C-042`, `C-045`, `C-046`, `C-047`)**: Specified (`specs/016-wrapping-compact-tco.md`) and shipped opt-in `wrapping_add_i64` / `wrapping_sub_i64` / `wrapping_mul_i64` pure primitives (`ensures MIN_I64 <= out <= MAX_I64`, branch-free `uint64_t` lowering in C99) and `compact_bytes` (`ensures len(result) == len(s)`, `E-FFI-BUILTIN-SHADOW`, `BytesView::compact`, `lam_bytes_compact`) without diluting `--strict-i64` totality guarantees.
  3. **Mutual tail-call SCC trampolines (`OQ-012-1`) (`C-042`, `C-046`, `C-047`)**: Fused mutually tail-recursive multi-procedure SCCs in `crates/laminar-codegen/` into Tarjan SCC tagged `switch` trampolines for `O(1)` C stack depth on embedded targets.
- **Horizon 7 targets (`C-049`–`C-052`, `C-054`, `C-055`)**:
  1. **Pure bitwise/shift/rotate `i64` builtins, monitored C99 FFI (`OQ-012-3`) & OS host drivers (`C-049`, `C-052`, `C-054`, `C-055`)**: Add pure UB-free bitwise, masked-shift, and rotate `i64` builtins (`OQ-016-1`), optional generated Layer-2/Layer-3 C99 contract wrappers (`lam_monitored_ext_*`, `--monitored-ffi`) bringing `PreCallSnapshot` blame attribution to raw C foreign code, and reusable pure-`std` Rust `HostRegistry` + C99 headers for monotonic clock, timer, and loopback-socket drivers.
  2. **Stage-1 monomorphized generic/parametric `struct`/`enum` ADTs (`OQ-015-1`) & linear-enum DCE preservation (`OQ-015-5`) (`C-050`, `C-051`, `C-052`, `C-055`)**: Extend `crates/laminar-syntax/` with monomorphized parametric `struct`/`enum` declarations (`Pair(A, B)`, `Option(T)`, `Result(T, E)`) keeping `crates/laminar-lpvm/` and `crates/laminar-verify/` kernel-invariant, and fix `crates/laminar-verify/src/dce.rs:1435` (`BUG-012`) to retain `UnpackInl`/`UnpackInr` whenever `sum_in` is linear.

---

## Horizon-7 Execution DAG (`C-048`–`C-055`, Waves 21–24)

```text
Wave 21 (Ready Frontier — 3-way disjoint specs, depends_on: C-047)
  ├── C-048 [deep]     specs/017-c99-parallel-and-slab-pools.md   (Bridge 1/2 pthread pool & slab free-list spec)
  ├── C-049 [deep]     specs/018-bitwise-and-monitored-c99-ffi.md (Bridge 4 bitwise, monitored FFI & OS driver spec)
  └── C-050 [deep]     specs/019-generic-adts.md                  (Bridge 4 generic ADTs & OQ-015-5 DCE spec)
         │                 │                                    │
Wave 22  ▼                 ├──────────────────┐                 ├──────────────────┐
  ├── C-053 [deep]         │                  │                 │                  ▼
  │    laminar-codegen     │                  │                 │            C-051 [standard]
  │    (pthread pool &     │                  ▼                 ▼             laminar-syntax
  │     slab free-list)    │           C-052 [standard]                       (monomorphized
  │         │              │            BUGS.md + laminar-{lpvm,verify,        generic ADTs)
  │         │              │            pipeline} (BUG-012, bitwise &               │
  │         │              │            OS HostRegistry drivers)                    │
  │         │              │                  │                                     │
Wave 23     ▼              ▼                  │                                     │
  └── C-054 [standard] laminar-codegen        │                                     │
       (C99 bitwise, lam_monitored_ext_* &    │                                     │
        OS driver headers)                    │                                     │
            │                                 │                                     │
Wave 24     └─────────────────────────────────┴─────────────────────────────────────┘
                                              ▼
      C-055 [light]    examples/ + benchmarks/ + laminar-cli (Horizon-7 CLI flags, showcase & differential e2e)
```

---

## Autonomous Swarm Cadence (`DEC-008`)

Horizons 2–6 validated a disciplined, high-throughput multi-agent swarm cadence that scales parallel delivery without sacrificing formal rigor (`DEC-007`, `DEC-008`, `T04`):

1. **Active Worker Ceiling (`<= 4` `Gemini 4 Neon` workers)**: Run at most **3 disjoint-`owns` author workers** concurrently alongside **1 independent peer `verifier`** auditing specifications, `Oct_≠` / linearity invariants, and generated C99 artifacts before wave-barrier merge.
2. **Cognitive `effort` Tiering & Andon Escalation (`DEC-008`)**: Route formal proofs and kernel seams (`specs/`, `crates/laminar-verify/`, `crates/laminar-lpvm/src/verify.rs`, `crates/laminar-pipeline/src/bridge.rs`) to compact `deep` cards, bounded crate passes to `standard`, mechanical CLI/gallery work to `light`, and unknown-tail probes to `spike`. If a `light` or `standard` worker encounters a cross-crate invariant failure, it pulls the Andon cord—registering `BUG-NNN` in `BUGS.md` with a minimal reproducer for a focused `deep` fix.
3. **Disjoint Footprints & Isolated Build Directories**: Gate `G04` enforces pairwise-disjoint `- **owns**:` sets across simultaneously ready cards while keeping control-plane updates (`BOARD.md`, `DECISIONS.md`, `AGENTS.md`, `JOURNAL.md`) at the wave barrier. Parallel Rust workers run `cargo test --offline --locked --target-dir <isolated-dir>` to avoid build-cache lock contention.
4. **Operational Quota Reserve (`~30%` 5-hour buffer)**: Reserve roughly `30%` of the 5-hour model quota window as headroom for independent peer verification, wave-barrier cross-crate bridging, and unplanned Andon fault fixes rather than running saturated at `100%`.
