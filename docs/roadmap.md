# From Research Compiler to Usable Systems Language

This roadmap bridges Laminar's completed foundational research compiler (**Horizons 1–4**, `C-000`–`C-034`) to a practical, multi-core, bounded-memory systems language fulfilling `CHARTER.md` and `docs/foundations.md`.

---

## Where Laminar Stands Today (Horizons 1–4 Complete)

Across **9 pure-`std`, `#![forbid(unsafe_code)]` Rust crates** (`crates/laminar-core/`, `crates/laminar-lpvm/`, `crates/laminar-flow/`, `crates/laminar-verify/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`, `crates/laminar-codegen/`, `crates/laminar-syntax/`, `crates/laminar-cli/`) with zero external dependencies and **187/187 passing workspace tests** (`< 1s` offline), Laminar proves all three pillars and compiles verified `.lam` programs directly to native ISO C99:

| Horizon | Cards & Specs | Verified Capabilities Delivered |
| :--- | :--- | :--- |
| **Horizon 1 — Core Compiler** | `C-000`–`C-012`, `specs/000-spec-standard.md`–`specs/004-surface-and-pipeline.md` | Bidirectional `λ_F⁰` flow typing (`Γ₁ ⊢ t : A ⊣ Γ₂`, `Γ₁ ⊢ u : A/B ⊣ Γ₂`), two-tier split-lens & recursive `Zip(A)` zipper defunctionalization, zero-backtracking `LPVM_L` (`T02`, `T05`), tight integer `Oct_≠` backward Horn verification (`T06` `≠-Tighten` + bounded residual splitting) & 2-phase neededness DCE, `Reactor⁰` causality DAG `γ_N(r)` with 64-bit `i_anc` masks & `OutLin`/`OutShare` ownership, `.lam` `LL(1)` frontend, and `laminar` CLI (`check`, `verify`, `emit-lpvm`, `run`). |
| **Horizon 2 — Modularity & Host FFI** | `C-013`–`C-021`, `specs/005-module-imports.md`–`specs/007-host-ffi.md` | Package-confined multi-file `.lam` module DAGs (`G_mod`, prefix-free `slug(stem)__name` linking), immutable byte-slice literals (`b"..." : !Bytes`) with static `Oct_≠` length seeding, bounded `physical action` ingress (`capacity`, `ShutdownMode`), safe-Rust `HostRegistry` & `HostCallCtx` capability tokens, and Layer-2 Host Call Linear Ledger verification (`E-FFI-LINEAR-VIOLATION`). |
| **Horizon 3 — Runtime Monitors, Zero-Copy Slicing & Zeno Bounds** | `C-022`–`C-029`, `specs/008-host-contract-monitors.md`–`specs/010-reactor-zeno-bounds.md` | Layer-3 `O(m)` zero-clone `PreCallSnapshot` + `i128` host `ensures` contract monitors (`E-FFI-CONTRACT-VIOLATION`), `O(1)` `Arc<[i64]>` `BytesView` sub-slicing (`slice_bytes`) with 4-case `Oct_≠` bounds & asymmetric `eq_bytes` branch length refinement, and zero-delay `G_0` Tarjan SCC Zeno microstep ranking verification (`decreases` on `Reactor⁰` state, `E-VERIFY-ZENO-MICROSTEP`). |
| **Horizon 4 — Fixed-Width Overflow & Native ISO C99** | `C-030`–`C-034`, `specs/011-fixed-width-overflow.md`–`specs/012-c99-codegen.md` | Stage-4 `OverflowPolicy::{AllowMathematical, StrictI64}` (`--strict-i64`, `E-VERIFY-INT-OVERFLOW`, deterministic `E-VERIFY-DIV-BY-ZERO` precedence), post-DCE `OverflowSafeSet` (`BTreeSet<GoalCoord>`), and pure-`std` ISO C99 backend (`laminar-codegen` / `laminar emit-c`) emitting zero-GC, zero-refcount in-place `lam_buf_t`/`List`/`Zip`, `O(1)`-stack `while (1)` self-TCO, branch-free proven `i64` fast paths with CERT-C UB-free `lam_*_i64_checked` fallbacks, and `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential equivalence against `laminar run`. |

Every architectural seam in `docs/foundations.md` (Seam A: `λ_F⁰ → LPVM_L`, Seam B: `Reactor⁰` static port ownership, Seam C: whole-step Horn verification) is now executable end-to-end with zero GC, zero reference counting on linear capabilities, and zero `unsafe` Rust.

---

## The Four Engineering Bridges to a Usable Systems Language

Closing the gap between a verified research compiler and a dependable systems toolchain requires four focused engineering bridges. Bridges 1–3 anchor **Horizon 5** (`C-035`–`C-040` on `BOARD.md`); Bridge 4 and empirical agent benchmarking define **Horizon 6+**.

### Bridge 1 — True Multi-Core Parallel Reactor Execution (Horizon 5: `C-035`, `C-038`, `C-040`)

- **Current gap**: `crates/laminar-reactor/` already verifies acyclicity of `γ_N(r)`, enforces disjoint reactor state `S(r)` and writable effects `D^∨(n)`, and precomputes Kahn levels `l(n)` plus 64-bit ancestor chain masks `i_anc(n)` (`specs/002-reactor-ownership.md` §4.2). Yet `ReactorSim` (`crates/laminar-pipeline/`) still runs `step_tag_<root>` on a single thread.
- **Horizon 5 target**:
  1. Specify (`C-035`) and implement (`C-038`) a pure-`std` `std::thread::scope` multi-worker tag scheduler dispatching causally ready reactions whenever `(M_pending & i_anc(n)) == 0`—avoiding coarse global level barriers while remaining 100% `#![forbid(unsafe_code)]`.
  2. Define explicit `HostRegistry` thread-safety rules (`Send + Sync` callbacks and deterministic concurrency boundaries for foreign `extern proc` calls inside parallel reactions).
  3. Expose `laminar run --threads <N>` (`C-040`) and lock Banach fixed-point determinism empirically with automated `1`-vs-`2`/`4`/`8`-worker trace-identity tests across stateful, `stateless`, and multicast topologies.
- **Horizon 6+ follow-on**: Mirror the exact same 64-bit `i_anc` mask scheduler onto POSIX/C99 worker thread pools inside `crates/laminar-codegen/` for multi-core native binaries.

### Bridge 2 — Bounded Heap Memory for Long-Running Native Daemons (Horizon 5: `C-036`, `C-039`, `C-040`; `OQ-012-2` & `OQ-009-2`)

- **Current gap**: In `crates/laminar-codegen/`, linear types (`Buf`, `List`, `Zip`, `Handle`) already mutate in place (`T02`) and `free()` immediately upon consumption with zero GC and zero refcounting. However, non-empty dynamic `freeze_buf(b) : !Bytes` slabs currently link onto `lam_rt_frozen_head` until process teardown (`specs/012-c99-codegen.md` `OQ-012-2`), causing monotonic memory growth in long-running native reactor daemons that construct ephemeral `!Bytes` frames each tag. Additionally, retaining a tiny sub-slice (`slice_bytes`) from a large frame pins its full parent backing buffer (`specs/009-bytes-slicing.md` `OQ-009-2`).
- **Horizon 5 target**:
  1. Specify (`C-036`) and implement (`C-039`) deterministic **tag-epoch `!Bytes` slab reclamation** (`lam_rt_epoch_reclaim`) for C99 reactor loops: stamp dynamically frozen slabs per tag epoch, retain slabs reachable from persistent reactor `state` slots and pending `Q_E` action queues at tag boundaries, and reclaim unreachable ephemeral slabs immediately at tag end—with **zero GC and zero reference counting on all linear types**.
  2. Expose bounded-memory runtime trace counters and lock multi-thousand-step `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` bounded-heap oracle tests (`C-039`) plus CLI e2e checks (`C-040`).
  3. Account for explicit `compact_bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`, discharging `OQ-009-2`) so persistent state holding small slices from large network frames can detach parent slabs cleanly without weakening `Oct_≠` length proofs.

### Bridge 3 — Checked-In `examples` Corpus & Closed-Loop Agent Repair Benchmarks (Horizon 5–6: `C-037`, `C-040` + Horizon 6)

- **Current gap**: Representative multi-module codecs, recursive zippers, packet routers, and Zeno-bounded reactors currently live only as inline Rust string literals inside unit/e2e tests. The repository lacks both a browsable, self-verifying `examples` gallery and empirical benchmarks testing `CHARTER.md`'s core hypothesis that structured repair diagnostics accelerate autonomous AI agent convergence.
- **Horizon 5 target (`C-037`, `C-040`)**: Check in a curated gallery of runnable single- and multi-file `.lam` programs under `examples` (linear `Buf` framing, `Zip` list lenses, zero-copy `!Bytes` multicast routers, Zeno-bounded retry reactors, and `--strict-i64` arithmetic kernels), locked against bit-rot by an automated CLI + `cc -std=c99 -Werror -pedantic` differential test suite.
- **Horizon 6 target**: Build a reproducible closed-loop agent synthesis and repair benchmark measuring first-pass verification rates and iterations-to-green across `E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, and `E-CODEGEN-*` structured repair blocks.

### Bridge 4 — Surface `struct`/`enum` Algebraic Data Types & Native OS I/O Adapters (Horizon 6+)

- **Current gap**: Domain records and tagged protocol variants currently desugar manually into anonymous binary tuples (`A * B`) and sums (`A + B`), cryptographic/hashing workloads lack intentional wrapping arithmetic (`OQ-011-1`), mutual tail-recursive SCCs consume C stack frames (`OQ-012-1`), and real daemons need standard socket/timer I/O drivers (`OQ-012-3`).
- **Horizon 6+ target**:
  1. **Named `struct` & `enum` ADTs with zero kernel growth**: Elaborate named records and tagged algebraic enums in `crates/laminar-syntax/` directly onto existing unboxed `LPVM_L` `Tensor` and 4-case unit-erased `Sum` representations (`specs/012-c99-codegen.md` §2.2), preserving an unchanged `crates/laminar-lpvm/` and `crates/laminar-verify/` verification kernel.
  2. **Explicit wrapping & fixed-width scalars (`OQ-011-1`)**: Add opt-in `wrapping_add_i64` / `wrapping_mul_i64` pure primitives (`ensures MIN_I64 <= out <= MAX_I64`, branch-free `uint64_t` lowering in C99) alongside fixed-width byte/word helpers without diluting `--strict-i64` totality guarantees.
  3. **Mutual tail-call SCC trampolines (`OQ-012-1`)**: Fuse mutually tail-recursive multi-procedure SCCs in `crates/laminar-codegen/` into tagged `switch` loops for `O(1)` stack depth on embedded targets.
  4. **Native OS socket/timer adapters & monitored C99 FFI (`OQ-012-3`)**: Ship reusable socket, monotonic clock, and timer `HostRegistry` + C99 `lam_ext_*` drivers, paired with optional generated Layer-2/Layer-3 C99 contract wrappers (`lam_monitored_ext_*`) bringing `PreCallSnapshot` blame attribution to raw C foreign code.

---

## Horizon-5 Execution DAG (`C-035`–`C-040`)

```text
Wave 15 (Ready Frontier — 3-way disjoint owns, depends_on: C-034)
  ├── C-035 [deep]     specs/013-parallel-reactor-scheduler.md   (Bridge 1 spec)
  ├── C-036 [deep]     specs/014-c99-epoch-reclamation.md        (Bridge 2 spec)
  └── C-037 [light]    examples/ + examples_gallery.rs           (Bridge 3 corpus)
         │                 │                   │
Wave 16  ▼                 ▼                   │
  ├── C-038 [standard] laminar-{lpvm,reactor,pipeline} (parallel sim)
  └── C-039 [standard] laminar-codegen                 (C99 epoch reclaim)
         │                 │                   │
Wave 17  └─────────────────┴───────────────────┘
                           ▼
      C-040 [light]    laminar-cli (--threads <N> & C99 epoch e2e)
```

---

## Autonomous Swarm Cadence (`DEC-008`)

Horizons 2–4 validated a disciplined, high-throughput multi-agent swarm cadence that scales parallel delivery without sacrificing formal rigor (`DEC-007`, `DEC-008`, `T04`):

1. **Active Worker Ceiling (`<= 4` `Gemini 4 Neon` workers)**: Run at most **3 disjoint-`owns` author workers** concurrently alongside **1 independent peer `verifier`** auditing specifications, `Oct_≠` / linearity invariants, and generated C99 artifacts before wave-barrier merge.
2. **Cognitive `effort` Tiering & Andon Escalation (`DEC-008`)**: Route formal proofs and kernel seams (`specs/`, `crates/laminar-verify/`, `crates/laminar-lpvm/src/verify.rs`, `crates/laminar-pipeline/src/bridge.rs`) to compact `deep` cards, bounded crate passes to `standard`, mechanical CLI/gallery work to `light`, and unknown-tail probes to `spike`. If a `light` or `standard` worker encounters a cross-crate invariant failure, it pulls the Andon cord—registering `BUG-NNN` in `BUGS.md` with a minimal reproducer for a focused `deep` fix.
3. **Disjoint Footprints & Isolated Build Directories**: Gate `G04` enforces pairwise-disjoint `- **owns**:` sets across simultaneously ready cards while keeping control-plane updates (`BOARD.md`, `DECISIONS.md`, `AGENTS.md`, `JOURNAL.md`) at the wave barrier. Parallel Rust workers run `cargo test --offline --locked --target-dir <isolated-dir>` to avoid build-cache lock contention.
4. **Operational Quota Reserve (`~30%` 5-hour buffer)**: Reserve roughly `30%` of the 5-hour model quota window as headroom for independent peer verification, wave-barrier cross-crate bridging, and unplanned Andon fault fixes rather than running saturated at `100%`.
