# From Research Compiler to Usable Systems Language

This roadmap bridges Laminar's completed foundational research compiler (**Horizons 1–5**, `C-000`–`C-040`) to a practical, multi-core, bounded-memory systems language fulfilling `CHARTER.md` and `docs/foundations.md`.

---

## Where Laminar Stands Today (Horizons 1–5 Complete)

Across **9 pure-`std`, `#![forbid(unsafe_code)]` Rust crates** (`crates/laminar-core/`, `crates/laminar-lpvm/`, `crates/laminar-flow/`, `crates/laminar-verify/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`, `crates/laminar-codegen/`, `crates/laminar-syntax/`, `crates/laminar-cli/`) with zero external dependencies and **216/216 passing workspace tests** (`< 1s` offline), Laminar proves all three pillars, executes deterministic multi-core reactors, and compiles verified `.lam` programs directly to bounded-memory native ISO C99:

| Horizon | Cards & Specs | Verified Capabilities Delivered |
| :--- | :--- | :--- |
| **Horizon 1 — Core Compiler** | `C-000`–`C-012`, `specs/000-spec-standard.md`–`specs/004-surface-and-pipeline.md` | Bidirectional `λ_F⁰` flow typing (`Γ₁ ⊢ t : A ⊣ Γ₂`, `Γ₁ ⊢ u : A/B ⊣ Γ₂`), two-tier split-lens & recursive `Zip(A)` zipper defunctionalization, zero-backtracking `LPVM_L` (`T02`, `T05`), tight integer `Oct_≠` backward Horn verification (`T06` `≠-Tighten` + bounded residual splitting) & 2-phase neededness DCE, `Reactor⁰` causality DAG `γ_N(r)` with 64-bit `i_anc` masks & `OutLin`/`OutShare` ownership, `.lam` `LL(1)` frontend, and `laminar` CLI (`check`, `verify`, `emit-lpvm`, `run`). |
| **Horizon 2 — Modularity & Host FFI** | `C-013`–`C-021`, `specs/005-module-imports.md`–`specs/007-host-ffi.md` | Package-confined multi-file `.lam` module DAGs (`G_mod`, prefix-free `slug(stem)__name` linking), immutable byte-slice literals (`b"..." : !Bytes`) with static `Oct_≠` length seeding, bounded `physical action` ingress (`capacity`, `ShutdownMode`), safe-Rust `HostRegistry` & `HostCallCtx` capability tokens, and Layer-2 Host Call Linear Ledger verification (`E-FFI-LINEAR-VIOLATION`). |
| **Horizon 3 — Runtime Monitors, Zero-Copy Slicing & Zeno Bounds** | `C-022`–`C-029`, `specs/008-host-contract-monitors.md`–`specs/010-reactor-zeno-bounds.md` | Layer-3 `O(m)` zero-clone `PreCallSnapshot` + `i128` host `ensures` contract monitors (`E-FFI-CONTRACT-VIOLATION`), `O(1)` `Arc<[i64]>` `BytesView` sub-slicing (`slice_bytes`) with 4-case `Oct_≠` bounds & asymmetric `eq_bytes` branch length refinement, and zero-delay `G_0` Tarjan SCC Zeno microstep ranking verification (`decreases` on `Reactor⁰` state, `E-VERIFY-ZENO-MICROSTEP`). |
| **Horizon 4 — Fixed-Width Overflow & Native ISO C99** | `C-030`–`C-034`, `specs/011-fixed-width-overflow.md`–`specs/012-c99-codegen.md` | Stage-4 `OverflowPolicy::{AllowMathematical, StrictI64}` (`--strict-i64`, `E-VERIFY-INT-OVERFLOW`, deterministic `E-VERIFY-DIV-BY-ZERO` precedence), post-DCE `OverflowSafeSet` (`BTreeSet<GoalCoord>`), and pure-`std` ISO C99 backend (`laminar-codegen` / `laminar emit-c`) emitting zero-GC, zero-refcount in-place `lam_buf_t`/`List`/`Zip`, `O(1)`-stack `while (1)` self-TCO, branch-free proven `i64` fast paths with CERT-C UB-free `lam_*_i64_checked` fallbacks, and `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential equivalence against `laminar run`. |
| **Horizon 5 — Multi-Core Reactors, Bounded C99 Epochs & Examples Gallery** | `C-035`–`C-040`, `specs/013-parallel-reactor-scheduler.md`–`specs/014-c99-epoch-reclamation.md` | `#![forbid(unsafe_code)]` multi-worker `std::thread::scope` reactor execution over stratified 64-bit `γ_N` chain masks (`StratifiedPendingMasks`, `ParallelHostView: Send + Sync`, `E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`, `E-SCHED-INVALID-THREADS`, deterministic `earliest_fault_rank`, `laminar run --threads <N>`), deterministic C99 tag-epoch `!Bytes` slab reclamation (`lam_rt_epoch_reclaim`, `lam_mark_<slug>`, `lam_bytes_compact`, `lam_rt_step_depth` re-entrancy trap, `LAMINAR_TRACE_EPOCHS`, zero GC/refcounting on linear types), and curated runnable `examples/` gallery locked by CLI/C99 differential tests. |

Every architectural seam in `docs/foundations.md` (Seam A: `λ_F⁰ → LPVM_L`, Seam B: `Reactor⁰` static port ownership, Seam C: whole-step Horn verification) is now executable end-to-end with multi-core deterministic reactor scheduling, bounded-heap C99 epoch reclamation, zero GC or refcounting on linear capabilities, and zero `unsafe` Rust.

---

## The Four Engineering Bridges to a Usable Systems Language

Closing the gap between a verified research compiler and a dependable systems toolchain rests on four focused engineering bridges. Bridges 1–3's Horizon-5 targets are **Complete (`C-035`–`C-040`)**; Bridge 3's closed-loop agent repair benchmark alongside Bridge 4's surface ADTs, wrapping `i64` ops, `.lam` `compact_bytes`, and mutual-TCO trampolines anchor **Horizon 6 (`C-041`–`C-047`)**, while native OS I/O adapters, parallel C99 worker pools, and deterministic slab pools define **Horizon 7+**.

### Bridge 1 — True Multi-Core Parallel Reactor Execution (Horizon 5 Complete: `C-035`, `C-038`, `C-040`)

- **Horizon 5 — Complete (`C-035`, `C-038`, `C-040`)**: Specified (`specs/013-parallel-reactor-scheduler.md`) and implemented a pure-`std` `#![forbid(unsafe_code)]` `std::thread::scope` multi-worker tag scheduler dispatching causally ready reactions whenever `(M_pending(< l(n)) & anc_mask_strict(n)) == 0`, with `ParallelHostView: Send + Sync`, Stage-5.5 `E-FFI-NOT-THREAD-SAFE` / `E-FFI-PARALLEL-EFFECT-RACE` checks, deterministic `earliest_fault_rank`, and `laminar run --threads <N>` locked by `1`-vs-`2`/`4`/`8`-worker byte-identical trace tests.
- **Horizon 7+ follow-on**: Mirror the exact same stratified 64-bit `i_anc` mask scheduler onto POSIX/C99 worker thread pools inside `crates/laminar-codegen/` with thread-local frozen slab lists spliced at quiescent tag barriers (`OQ-013-3`, `OQ-014-2`).

### Bridge 2 — Bounded Heap Memory for Long-Running Native Daemons (Horizon 5 Complete: `C-036`, `C-039`, `C-040`; Horizon 6: `C-042`, `C-045`–`C-047`)

- **Horizon 5 — Complete (`C-036`, `C-039`, `C-040`)**: Specified (`specs/014-c99-epoch-reclamation.md`) and implemented deterministic **tag-epoch `!Bytes` slab reclamation** (`lam_rt_epoch_reclaim`) in `crates/laminar-codegen/`, discharging `OQ-012-2` with zero GC and zero refcounting on linear types, retaining slabs reachable from persistent reactor `state` and queued `Q_E` payloads, and proving `O(1)` live slabs over multi-thousand-step `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` runs via `LAMINAR_TRACE_EPOCHS` alongside `lam_bytes_compact` (`OQ-009-2`).
- **Horizon 6 completion (`C-042`, `C-045`, `C-046`, `C-047`)**: Promote `compact_bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`, `E-FFI-BUILTIN-SHADOW`, `BytesView::from_vec`, C99 `lam_bytes_compact`) from the Horizon-5 `detach_slice` idiom to a first-class pure `.lam` builtin (`OQ-014-1` / `OQ-009-2`).
- **Horizon 7+ follow-on**: Layer a deterministic fixed-size slab free-list beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` for zero post-boot allocator jitter on hard real-time embedded targets (`OQ-014-3`), paired with thread-local epoch lists for multi-core C99 reactors (`OQ-014-2`).

### Bridge 3 — Checked-In `examples/` Corpus & Closed-Loop Agent Repair Benchmarks (Horizon 5 Complete: `C-037`, `C-040`; Horizon 6: `C-043`, `C-047`)

- **Horizon 5 — Complete (`C-037`, `C-040`)**: Checked in the curated runnable single- and multi-file `.lam` showcase gallery under `examples/` (linear `Buf` framing, `Zip` list lenses, zero-copy `!Bytes` multicast routers, Zeno-bounded retry reactors, and `--strict-i64` arithmetic kernels), locked against bit-rot by automated CLI + `cc -std=c99 -Wall -Wextra -Werror -pedantic` differential tests (`crates/laminar-cli/tests/examples_gallery.rs`).
- **Horizon 6 target (`C-043`, `C-047`)**: Build a reproducible closed-loop agent repair benchmark corpus (`benchmarks`) and automated diagnostic/gold-repair harness (`crates/laminar-cli/`) measuring structured repair-block fidelity and convergence across `E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, and `E-CODEGEN-*`.

### Bridge 4 — Surface `struct`/`enum` Algebraic Data Types, Systems Primitives & Native OS I/O (Horizon 6: `C-041`, `C-042`, `C-044`–`C-047`; Horizon 7+)

- **Horizon 6 targets (`C-041`, `C-042`, `C-044`–`C-047`)**:
  1. **Named `struct` & `enum` ADTs with zero kernel growth (`C-041`, `C-044`, `C-047`)**: Elaborate named records, tagged algebraic enums, and exhaustive `match` expressions in `crates/laminar-syntax/` directly onto existing unboxed `LPVM_L` `Tensor` and 4-case unit-erased `Sum` representations (`specs/012-c99-codegen.md` §2.2), preserving an unchanged `crates/laminar-lpvm/` and `crates/laminar-verify/` verification kernel.
  2. **Explicit wrapping `i64` ops (`OQ-011-1`) & `.lam` `compact_bytes` builtin (`OQ-014-1` / `OQ-009-2`) (`C-042`, `C-045`, `C-046`, `C-047`)**: Add opt-in `wrapping_add_i64` / `wrapping_sub_i64` / `wrapping_mul_i64` pure primitives (`ensures MIN_I64 <= out <= MAX_I64`, branch-free `uint64_t` lowering in C99) and `compact_bytes` (`ensures len(result) == len(s)`, `E-FFI-BUILTIN-SHADOW`, `BytesView::from_vec`, `lam_bytes_compact`) without diluting `--strict-i64` totality guarantees.
  3. **Mutual tail-call SCC trampolines (`OQ-012-1`) (`C-042`, `C-046`, `C-047`)**: Fuse mutually tail-recursive multi-procedure SCCs in `crates/laminar-codegen/` into tagged `switch` trampolines for `O(1)` C stack depth on embedded targets.
- **Horizon 7+ follow-ons**:
  1. **Native OS socket/timer adapters & monitored C99 FFI (`OQ-012-3`)**: Ship reusable socket, monotonic clock, and timer `HostRegistry` + C99 `lam_ext_*` drivers, paired with optional generated Layer-2/Layer-3 C99 contract wrappers (`lam_monitored_ext_*`) bringing `PreCallSnapshot` blame attribution to raw C foreign code.
  2. **POSIX/C99 parallel reactor worker pool (`OQ-013-3`, `OQ-014-2`)**: Port the stratified 64-bit `i_anc` mask scheduler onto POSIX/C99 worker threads inside `crates/laminar-codegen/` with thread-local frozen slab lists.
  3. **Deterministic slab pool recycling (`OQ-014-3`)**: Add fixed-size slab free-list recycling beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` for hard real-time embedded daemons.

---

## Horizon-6 Execution DAG (`C-041`–`C-047`, Waves 18–20)

```text
Wave 18 (Ready Frontier — 3-way disjoint owns, depends_on: C-040)
  ├── C-041 [deep]     specs/015-surface-adts.md                  (Bridge 4 ADT spec)
  ├── C-042 [deep]     specs/016-wrapping-compact-tco.md          (Bridge 2/4 wrapping, compact_bytes & TCO spec)
  └── C-043 [light]    benchmarks/ + repair_benchmarks.rs         (Bridge 3 closed-loop repair corpus & harness)
         │                 │                                    │
Wave 19  ▼                 ├──────────────────┐                 │
  ├── C-044 [standard]     │                  │                 │
  │    laminar-syntax      │                  │                 │
  │    (struct/enum/match) ▼                  ▼                 │
  ├── C-045 [standard] laminar-{lpvm,verify,pipeline}           │
  │                    (wrapping_*_i64 & compact_bytes)         │
  └── C-046 [standard]                        laminar-codegen   │
         │                 │                  (uint64 wrapping, │
         │                 │                   compact_bytes &  │
         │                 │                   mutual-TCO SCC)  │
         │                 │                  │                 │
Wave 20  └─────────────────┴──────────────────┴─────────────────┘
                                    ▼
      C-047 [light]    examples/ + laminar-cli (Horizon-6 showcase & CLI/C99 e2e)
```

---

## Autonomous Swarm Cadence (`DEC-008`)

Horizons 2–5 validated a disciplined, high-throughput multi-agent swarm cadence that scales parallel delivery without sacrificing formal rigor (`DEC-007`, `DEC-008`, `T04`):

1. **Active Worker Ceiling (`<= 4` `Gemini 4 Neon` workers)**: Run at most **3 disjoint-`owns` author workers** concurrently alongside **1 independent peer `verifier`** auditing specifications, `Oct_≠` / linearity invariants, and generated C99 artifacts before wave-barrier merge.
2. **Cognitive `effort` Tiering & Andon Escalation (`DEC-008`)**: Route formal proofs and kernel seams (`specs/`, `crates/laminar-verify/`, `crates/laminar-lpvm/src/verify.rs`, `crates/laminar-pipeline/src/bridge.rs`) to compact `deep` cards, bounded crate passes to `standard`, mechanical CLI/gallery work to `light`, and unknown-tail probes to `spike`. If a `light` or `standard` worker encounters a cross-crate invariant failure, it pulls the Andon cord—registering `BUG-NNN` in `BUGS.md` with a minimal reproducer for a focused `deep` fix.
3. **Disjoint Footprints & Isolated Build Directories**: Gate `G04` enforces pairwise-disjoint `- **owns**:` sets across simultaneously ready cards while keeping control-plane updates (`BOARD.md`, `DECISIONS.md`, `AGENTS.md`, `JOURNAL.md`) at the wave barrier. Parallel Rust workers run `cargo test --offline --locked --target-dir <isolated-dir>` to avoid build-cache lock contention.
4. **Operational Quota Reserve (`~30%` 5-hour buffer)**: Reserve roughly `30%` of the 5-hour model quota window as headroom for independent peer verification, wave-barrier cross-crate bridging, and unplanned Andon fault fixes rather than running saturated at `100%`.
