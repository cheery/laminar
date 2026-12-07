# Specification 017: POSIX/C99 `pthread` Parallel Reactor Worker Pool and Deterministic Slab Free-List Recycling

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`, `DEC-008`), `docs/roadmap.md` (Bridges 1 & 2), `specs/012-c99-codegen.md`, `specs/013-parallel-reactor-scheduler.md` (`OQ-013-3`), and `specs/014-c99-epoch-reclamation.md` (`OQ-014-2`, `OQ-014-3`) establish both Laminar's multi-core Rust reactor scheduler and its bounded-memory ISO C99 backend (`crates/laminar-codegen/`). Through Horizon 6 (`C-000`–`C-047`), however, two native systems-deployment gaps remain open in the ISO C99 backend:

1. **Single-Threaded C99 Reactor Execution (`OQ-013-3`, `OQ-014-2`)**: While `laminar run --reactor <Name> --threads <N>` (`crates/laminar-pipeline/src/runtime.rs`) executes causally independent reactions concurrently over `StratifiedPendingMasks` (`(M_pending(< l(n)) & anc_mask_strict(n)) == 0`), `laminar emit-c --reactor <Name>` currently lowers every superdense tag exclusively to a single-threaded `step_tag_<root>` call over non-thread-safe file-scope `lam_rt_*` globals (`lam_rt_frozen_head`, `lam_rt_next_id`, `lam_rt_epoch_stats`). Mirroring the stratified 64-bit `i_anc` / `anc_mask_strict` scheduler onto a POSIX/C99 `pthread` worker pool must preserve exact `1`-vs-`N` trace determinism (including `Buf`/`Handle` IDs and `earliest_fault_rank` trap precedence), eliminate concurrent races on `lam_rt_frozen_head` via thread-local frozen slab lists spliced at quiescent tag barriers, enforce Stage-5.5 parallel host safety checks (`E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`), and emit **zero** `pthread` headers or symbols when `threads == 1`.
2. **Steady-State Libc `malloc`/`free` Allocator Churn (`OQ-014-3`)**: `lam_rt_epoch_reclaim()` (`specs/014-c99-epoch-reclamation.md`) bounds live `!Bytes` heap usage to `O(1)` slabs on long-running daemons, and linear `Buf` values free immediately upon consumption (`lam_free_buf`, `lam_checksum_and_free`). Yet every superdense tag step still returns reclaimed word slabs and `lam_frozen_node_t` metadata headers directly to libc `free()` and re-acquires them via `malloc()`/`realloc()` on the next tag. Hard-real-time and low-latency native daemons require opt-in deterministic fixed-size power-of-two slab free-list recycling (`--slab-pool`) beneath `lam_alloc_buf_*`, `lam_buf_reserve`, `lam_free_buf`, `lam_checksum_and_free`, `lam_bytes_compact`, and `lam_rt_epoch_reclaim()` that achieves **zero post-warmup `malloc`/`free` churn**, retains **zero GC and zero reference counting on linear types**, composes race-free with `--threads <N>`, and reports conservation-checked telemetry via `LAMINAR_TRACE_EPOCHS`.

This specification (card `C-048`, implemented in `C-053` for `crates/laminar-codegen/` and wired end-to-end in `C-055` for `crates/laminar-cli/`, `examples/`, and `benchmarks/`) discharges **`OQ-013-3`**, **`OQ-014-2`**, and **`OQ-014-3`** across four seams:

1. **Decoupled `CodegenOptions`, `CParallelReactorPlan`, and `laminar emit-c` CLI Contract** (`--threads <N>` in `1..=256`, `--slab-pool`, zero external crate dependencies on `crates/laminar-codegen/` per `DEC-007`, and verbatim CLI exit-code-`2` / `E-SCHED-INVALID-THREADS` parity with `laminar run --threads`).
2. **Strict ISO C99 + POSIX.1-2008 `pthread` Parallel Reactor Worker Pool** compiling cleanly under `cc -std=c99 -pthread -Wall -Wextra -Werror -pedantic -O2` (zero C11 `_Thread_local`/`<stdatomic.h>` and zero GNU `__thread` extensions), implementing persistent multi-tag worker pools, stratified `M_pending(< l(n)) & anc_mask_strict(n) == 0` dispatch with modulo-64 bucket refcounts for `W > 64`, `pthread_key_t` worker-local frozen slab lists spliced in canonical `topo_rank` order at quiescent barriers prior to `lam_rt_epoch_reclaim()`, reaction-local lane-ID canonicalization, `jmp_buf`-based deterministic `earliest_fault_rank` trap ordering, and static `E-FFI-NOT-THREAD-SAFE` / `E-FFI-PARALLEL-EFFECT-RACE` enforcement.
3. **Deterministic Fixed-Size Power-of-Two Slab Free-List Pool (`--slab-pool`)** with 11 size classes (`4..=4096` `int64_t` words = `32 B..=32 KiB`), bounded per-bucket capacity (`64` slabs/class) plus bounded `lam_frozen_node_t` metadata recycling (`256` nodes), safe `malloc`/`free` fallback for oversized slabs or full buckets, zero-lock worker-local pools with `owner_worker` quiescent-barrier return under `--threads >= 2`, strict-aliasing-free `memcpy` free-list links, `lam_rt_pool_drain()` zero-leak teardown, and `LAMINAR_TRACE_EPOCHS` pool telemetry (`pool_hits`, `pool_misses`, `pool_recycled`, `pool_cached_slabs`).
4. **Cross-Crate Ownership Matrix (`C-053` vs. `C-055`), Collision-Free Diagnostic Table, Worked `POS-01`..`POS-04` and `NEG-01`..`NEG-04` Repair Diagnostics, and `OQ-017-*` Open Questions & Blind Spots** (`DEC-004`, `G06`).

---

## Formalism & Design

### 1. Rust API Seam (`crates/laminar-codegen/src/lib.rs`) & `laminar emit-c` CLI Contract

#### 1.1 `laminar-core`-Only Public Types & `CodegenOptions` (`DEC-007`)
`crates/laminar-codegen/Cargo.toml` retains **strictly `laminar-core` in `[dependencies]`** (`#![forbid(unsafe_code)]`, `#![deny(missing_debug_implementations)]`). All parallel reactor metadata mirrors `ParallelTagPlan` (`crates/laminar-pipeline/src/bridge.rs`) using pure `laminar-core` and `std` types:

```rust
use std::collections::{BTreeMap, BTreeSet};
use laminar_core::{Diagnostic, LpvmModule, PlainType, Span};

/// Default C99 reactor worker count (single-threaded ISO C99, zero `pthread` symbols).
pub const DEFAULT_CODEGEN_THREADS: usize = 1;

/// Maximum supported C99 `pthread` reactor worker count (matches `MAX_SCHEDULER_THREADS`).
pub const MAX_CODEGEN_THREADS: usize = 256;

/// Canonical diagnostic codes reused verbatim from `laminar-pipeline` and `laminar-lpvm`
/// (zero new diagnostic code collisions).
pub const E_SCHED_INVALID_THREADS: &str = "E-SCHED-INVALID-THREADS";
pub const E_FFI_NOT_THREAD_SAFE: &str = "E-FFI-NOT-THREAD-SAFE";
pub const E_FFI_PARALLEL_EFFECT_RACE: &str = "E-FFI-PARALLEL-EFFECT-RACE";

/// Foreign C99 `extern proc` purity classification for Stage-5.5 `Parallel-Effect-Serial`
/// checks (`specs/007-host-ffi.md` §1.2 `Extern-Effect-Default` & `specs/013` §3.2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CExternPurity {
    /// Conservative default: opaque host I/O or mutable external C state.
    #[default]
    EffectRoot,
    /// Deterministic, side-effect-free foreign C function.
    Pure,
    /// Deterministic observer over a borrowed linear carrier (`Buf / Buf`).
    PureObserver,
}

/// Parallel thread-safety and purity declaration for a linked C99 `lam_ext_*` symbol.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CExternParallelAttr {
    /// `true` iff the external C99 implementation of `lam_ext_<slug>` is POSIX-thread-safe
    /// (reentrant, race-free under concurrent calls). Defaults to `false`.
    pub thread_safe: bool,
    /// Purity classification governing `Parallel-Effect-Serial`. Defaults to `EffectRoot`.
    pub purity: CExternPurity,
}

/// Trigger input source for a regular reaction in `CParallelReactorPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CParallelTriggerSource {
    Startup,
    Shutdown,
    Port {
        port_slot: usize,
        is_linear: bool,
        is_unit_erased: bool,
    },
    Action {
        action_slot: usize,
        is_linear: bool,
        is_unit_erased: bool,
    },
}

/// Writable canonical port target for a regular reaction in `CParallelReactorPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelEffectTarget {
    pub port_slot: usize,
    pub is_multi_writer_shared: bool,
    pub is_linear: bool,
}

/// Ground type of a canonical wire-aliased port slot (`0..ports.len()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelPortSpec {
    pub ty: PlainType,
}

/// Static per-reaction dispatch metadata aligned with `ReactionDispatchAbi`
/// (`crates/laminar-pipeline/src/bridge.rs`) and `ScheduledReaction`
/// (`crates/laminar-reactor/src/causality.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelReactionSpec {
    pub topo_rank: usize,
    pub reaction_id: usize,
    pub qualified_name: String,
    pub proc_name: String,
    pub level: u32,
    pub chain_id: u32,
    pub anc_mask_strict: u64,
    pub chain_mask: u64,
    pub state_slot: Option<usize>,
    pub triggers: Vec<CParallelTriggerSource>,
    pub sources: Vec<usize>,
    pub effects: Vec<CParallelEffectTarget>,
    pub scheduled_action_slots: Vec<usize>,
    pub reachable_externs: BTreeSet<String>,
}

/// Pure `laminar-core`-typed projection of `ParallelTagPlan` driving POSIX/C99
/// `pthread` multi-worker lowering in `EntryMode::ReactorSteps` (`threads >= 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParallelReactorPlan {
    pub ports: Vec<CParallelPortSpec>,
    pub root_input_port_slots: Vec<usize>,
    pub root_output_port_slots: Vec<usize>,
    pub reactions: Vec<CParallelReactionSpec>,
    pub reactions_by_level: Vec<Vec<usize>>,
    pub transitive_ancestors: Vec<BTreeSet<usize>>,
    pub num_chains: u32,
    pub max_level: u32,
}
```

Extend `ReactorHarnessSpec` and `CodegenOptions` in `crates/laminar-codegen/src/lib.rs`:

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorHarnessSpec {
    pub step_proc_name: String,
    pub state_slots: Vec<ReactorStateSlotSpec>,
    pub constructive_startups: Vec<LifecycleCallSpec>,
    pub destructive_shutdowns: Vec<LifecycleCallSpec>,
    pub uses_startup_trig: bool,
    pub uses_shutdown_trig: bool,
    pub triggered_actions: Vec<ReactorActionSpec>,
    pub scheduled_actions: Vec<ReactorActionSpec>,
    pub root_inputs: Vec<ReactorPortSpec>,
    pub root_outputs: Vec<ReactorPortSpec>,
    /// Populated when emitting a multi-worker `pthread` reactor (`threads >= 2`);
    /// ignored and may be `None` when `threads == 1`.
    pub parallel_plan: Option<CParallelReactorPlan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenOptions {
    pub overflow_safe: OverflowSafeSet,
    pub entry_mode: EntryMode,
    /// Worker thread count for `EntryMode::ReactorSteps` (`1..=256`; default `1`).
    /// `threads == 1` emits pure ISO C99 with zero `pthread` headers or symbols.
    pub threads: usize,
    /// Opt-in deterministic fixed-size power-of-two slab free-list recycling (`OQ-014-3`).
    /// Defaults to `false`.
    pub slab_pool: bool,
    /// Optional thread-safety and purity declarations for non-builtin `extern proc`s
    /// audited when `threads >= 2` (omitted externs default to `thread_safe = false`,
    /// `purity = CExternPurity::EffectRoot`).
    pub extern_parallel_attrs: BTreeMap<String, CExternParallelAttr>,
}

impl Default for CodegenOptions {
    fn default() -> Self {
        Self {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            threads: DEFAULT_CODEGEN_THREADS,
            slab_pool: false,
            extern_parallel_attrs: BTreeMap::new(),
        }
    }
}
```

Builder helpers on `CodegenOptions`:
- `CodegenOptions::new() -> Self` (delegates to `Self::default()`)
- `pub fn with_overflow_safe(mut self, overflow_safe: OverflowSafeSet) -> Self`
- `pub fn with_entry_mode(mut self, entry_mode: EntryMode) -> Self`
- `pub const fn with_threads(mut self, threads: usize) -> Self`
- `pub const fn with_slab_pool(mut self, slab_pool: bool) -> Self`
- `pub fn with_extern_parallel_attr(mut self, name: impl Into<String>, attr: CExternParallelAttr) -> Self`

**Critical `Default` Invariant**: `CodegenOptions` **must** implement `Default` manually (never `#[derive(Default)]`), because `usize::default() == 0` would violate `1 <= threads <= 256` and trigger `E-SCHED-INVALID-THREADS` on `CodegenOptions::default()`.

#### 1.2 Dual-Module Seam & `OverflowSafeSet` Soundness for `threads >= 2`
Recall `crates/laminar-pipeline/src/pipeline.rs` and `prepare_verified_reactor_lpvm_with_parallel_snapshot` (`crates/laminar-pipeline/src/bridge.rs`):
- When `threads == 1`, `laminar-cli` passes `&artifact.lpvm` (inlined post-DCE `step_tag_<root>`) and `opts.overflow_safe = artifact.overflow_safe` to `emit_c_module`.
- When `threads >= 2`, `artifact.lpvm` has pruned individual `react_<name>` procedures during `specialize_reactor_step_tag`, whereas `artifact.parallel_plan.lpvm` explicitly omits `step_tag_*` / `join_*` and retains every Stage-6 translation-validated `react_<name>`, Flow helper, and `_lifecycle_{startup,shutdown}_*` procedure with proven `AssertCmp` goals already erased (`specs/013-parallel-reactor-scheduler.md` §1.1). Consequently, `validate_reactor_harness` (`crates/laminar-codegen/src/harness.rs`) does **not** require `harness.step_proc_name` to exist in `module` when `opts.threads >= 2`; instead it validates `harness.parallel_plan` and every `CParallelReactionSpec::proc_name` (plus lifecycle procedures) directly against `module.procs` (§2.6).
- **Soundness Rule (`Parallel-OverflowSafe-Reset`)**: Because `artifact.overflow_safe` records post-DCE `GoalCoord = (proc_name, switch_branch_path, goal_index)` coordinates on `artifact.lpvm` (after Phase-2 dead-goal stripping), applying those indices blindly to pre-DCE `parallel_plan.lpvm` could misalign `goal_index` on a Flow helper and falsely elide an unproven overflow guard. Therefore, when `threads >= 2`, `laminar-cli` passes `&parallel_plan.lpvm` together with **`OverflowSafeSet::new()`** (empty set). Every integer arithmetic op in `parallel_plan.lpvm` emits the CERT-C UB-free `lam_*_i64_checked` helper, which:
  - Under `--strict-i64`: never traps (Stage-5 `Oct_≠` has already statically proved totality on `step_tag_<root>` + Flow helpers);
  - Under default `AllowMathematical`: traps identically to `--threads 1` and `laminar run` on any runtime overflow (`OQ-017-1` tracks a dedicated `parallel_overflow_safe` pass).

#### 1.3 `laminar emit-c` CLI Contract (`C-055`, `crates/laminar-cli/src/lib.rs`)
Extend `laminar emit-c`:

```text
laminar emit-c <file.lam> [--package-root <dir>]
                          [--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <M>] [--threads <N>]]
                          [--slab-pool]
                          [--strict-i64]
                          [--diagnostics=text|json]
```

| Invocation / Flag Case | CLI Behavior | Exit Code | Stream |
| :--- | :--- | :---: | :--- |
| `--threads` omitted or `--threads 1` / `--threads=1` | Single-threaded pure ISO C99 (`opts.threads = 1`, zero `<pthread.h>` or `pthread_*` symbols). | `0` / `1` | `stdout` |
| `--reactor <Name> --threads N` (`2 <= N <= 256`) | Validates parallel host attrs (projecting `HostRegistry::is_sync` & `HostRegistry::purity` in `run_cli_with_host`; empty conservative default in `run_cli_with_fs`), builds `CParallelReactorPlan`, emits POSIX/C99 `pthread` worker pool from `parallel_plan.lpvm`. | `0` / `1` | `stdout` |
| `--threads 0` / `--threads=0` / `> 256` / non-integer | `CLI ERROR: invalid --threads <raw> (expected positive integer in 1..=256)` (verbatim match with `laminar run --threads`). | `2` | `stderr` |
| `--threads` missing value or `--threads=` | `CLI ERROR: missing thread count after --threads` (verbatim match with `laminar run --threads`). | `2` | `stderr` |
| `emit-c --entry <proc> --threads <N>` | `CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>` | `2` | `stderr` |
| `emit-c <file.lam> --threads <N>` (Library mode) | `CLI ERROR: --threads is only valid with --reactor <Name>, not library mode` | `2` | `stderr` |
| `--threads <N>` on `check` / `verify` / `emit-lpvm` | `CLI ERROR: unknown option \`--threads\` for \`laminar <subcmd>\`` | `2` | `stderr` |
| `emit-c ... --slab-pool` (Library, `ProcEntry`, or `ReactorSteps`, any valid `--threads`) | Sets `opts.slab_pool = true`; emits fixed-size slab free-list pool beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` and pool telemetry in `LAMINAR_TRACE_EPOCHS`. | `0` / `1` | `stdout` |
| `--slab-pool` on `check` / `verify` / `emit-lpvm` / `run` | `CLI ERROR: --slab-pool is only valid with laminar emit-c` | `2` | `stderr` |
| Static `E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`, `E-SCHED-INVALID-THREADS`, `E-CODEGEN-*` | Structured `Diagnostic` rendered in `--diagnostics=text\|json`. | `1` | `stdout` |

---

### 2. POSIX/C99 `pthread` Parallel Reactor Worker Pool (`OQ-013-3`, `OQ-014-2`)

#### 2.1 Zero-Overhead Single-Thread Isolation & Portable POSIX.1-2008 Conformance
Every translation unit emitted by `crates/laminar-codegen/` obeys two strict compilation invariants:

1. **Zero-`pthread` Single-Thread Invariant (`opts.threads == 1`)**:
   - Emits **zero** `_POSIX_C_SOURCE` macros, **zero** `#include <pthread.h>`, **zero** `#include <setjmp.h>`, **zero** `pthread_*` identifiers, and **zero** TLS lookups.
   - Compiles cleanly with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` **without** `-pthread`.
2. **Strict POSIX.1-2008 + ISO C99 Conformance (`opts.threads >= 2`)**:
   - Compiles cleanly with `cc -std=c99 -pthread -Wall -Wextra -Werror -pedantic -O2` on Linux (glibc/musl), macOS, and BSD with **zero** compiler extensions:
     - **Forbidden**: C11 `_Thread_local`, C11 `<stdatomic.h>`, C11 `<threads.h>`, GNU `__thread`, GNU statement expressions, or `void *` / function-pointer casts (ISO C99 §6.3.2.3).
     - **Header Preamble** (emitted at line 1 before all `#include`s when `opts.threads >= 2` and `effective_workers >= 2`):
       ```c
       #if !defined(_POSIX_C_SOURCE) || (_POSIX_C_SOURCE < 200809L)
       #undef _POSIX_C_SOURCE
       #define _POSIX_C_SOURCE 200809L
       #endif
       #include <inttypes.h>
       #include <setjmp.h>
       #include <stdbool.h>
       #include <stddef.h>
       #include <stdint.h>
       #include <stdio.h>
       #include <stdlib.h>
       #include <string.h>
       #include <pthread.h>
       ```
     - **Effective Worker Count (Dilworth Bound)**:
       ```text
       effective_workers = min(opts.threads, max(1, plan.num_chains), max(1, plan.reactions.len()))
       ```
       - When `effective_workers <= 1` (e.g., `K == 0` or single-chain `W == 1` reactor invoked with `--threads 4`), validation still enforces `1 <= opts.threads <= 256` and Stage-5.5 parallel host checks (§2.6), while codegen spawns `0` worker threads (omitting `<pthread.h>` and `<setjmp.h>`) and executes `plan.reactions[0..K]` directly in canonical `topo_rank` order on the coordinator thread against `parallel_plan.lpvm` (checking each reaction's `all_absent` fast path and calling `lam_p_react_<name>` sequentially with zero `step_tag_<root>` dependency, zero `pthread` overhead, and direct sequential `lam_rt_next_id` minting; compiles cleanly both with and without `-pthread`).
       - When `effective_workers >= 2`, codegen emits the persistent POSIX `pthread` worker pool (§2.2–§2.5).

#### 2.2 Per-Worker TLS Context (`pthread_key_t`), Frozen Slab Lists (`OQ-014-2`), and Lane IDs
To keep every `lam_p_<slug>` procedure signature unchanged across `threads == 1` and `threads >= 2` while avoiding global locks on the reaction hot path, each worker thread registers its `lam_worker_ctx_t *` in a process-wide POSIX TLS key `static pthread_key_t lam_rt_tls_key`:

```c
typedef struct {
    int32_t worker_id;               /* 0..effective_workers-1 */
    bool active;                     /* true strictly while inside `lam_exec_reaction_in_worker` */
    jmp_buf trap_jmp;                /* ISO C99 §7.13 trap capture for deterministic `earliest_fault_rank` */
    bool trapped;
    char trap_msg[512];

    /* Disjoint reaction-local capability ID lane (`specs/013` §4.1):
     *   tmp_id(rid, seq) = (UINT64_C(1) << 63) | ((uint64_t)rid << 32) | (uint64_t)seq
     */
    uint64_t lane_rid;
    uint32_t lane_seq;
    uint64_t *minted_ids;            /* dynamic log of tmp_ids minted during current reaction */
    size_t minted_len;
    size_t minted_cap;

    /* Per-reaction frozen `!Bytes` slab list (`OQ-014-2`), moved into `outcomes[rank]` on completion */
    lam_frozen_node_t *frozen_head;
    lam_frozen_node_t *frozen_tail;
    size_t frozen_count;
    size_t frozen_words;
    size_t frozen_bytes;
    size_t frozen_bufs_delta;

    /* Per-reaction buf/handle deltas committed at quiescent barrier */
    int64_t live_bufs_delta;
    size_t freed_bufs_delta;
    int64_t live_handles_delta;
    size_t closed_handles_delta;

    /* Embedded worker-local slab pool (present iff `--slab-pool` is enabled; §3.4) */
    /* lam_slab_pool_t pool; */
} lam_worker_ctx_t;

static pthread_key_t lam_rt_tls_key;
static bool lam_rt_tls_ready = false;

static inline lam_worker_ctx_t *lam_rt_current_worker(void) {
    if (!lam_rt_tls_ready) {
        return NULL;
    }
    return (lam_worker_ctx_t *)pthread_getspecific(lam_rt_tls_key);
}
```

**Worker-Local Primitive Routing (`prelude.rs` when `effective_workers >= 2`)**:
1. **`lam_rt_mint_id()`**: If `ctx = lam_rt_current_worker()` is non-`NULL` and `ctx->active`:
   - Check `ctx->lane_rid < (UINT64_C(1) << 31)` and `ctx->lane_seq < UINT32_MAX` (else trap OOM/lane overflow).
   - Compute `uint64_t id = (UINT64_C(1) << 63) | (ctx->lane_rid << 32) | (uint64_t)ctx->lane_seq++;`.
   - Append `id` to `ctx->minted_ids` (doubling capacity via `realloc` as needed) and return `id`.
   - Else (coordinator thread): return `lam_rt_next_id++`.
2. **`lam_freeze_buf(b)` (both `b.len <= 0` and `b.len > 0`) & `lam_bytes_compact(s)` (newly allocated slab)**:
   - In **`lam_freeze_buf(b)`**, check `ctx = lam_rt_current_worker()` **before** touching any counters or branching on `b.len <= 0`:
     - If `ctx != NULL && ctx->active`:
       - Unconditionally update `ctx->live_bufs_delta -= 1; ctx->frozen_bufs_delta += 1;` (**zero writes to global `lam_rt_live_bufs` or `lam_rt_frozen_bufs` even when `b.len <= 0`!**).
       - If `b.len <= 0`: release `b.data` via `lam_pool_free_words(&ctx->pool, b.data, (size_t)b.cap)` (when `--slab-pool` is enabled) or `free(b.data)` (otherwise) and return `lam_bytes_empty()`.
       - If `b.len > 0`: allocate `lam_frozen_node_t *node` from `ctx->pool` (or `malloc`), stamp `node->owner_worker = ctx->worker_id`, prepend `node` to `ctx->frozen_head` (setting `ctx->frozen_tail = node` if previously `NULL`), and update `ctx->frozen_count += 1; ctx->frozen_words += word_len; ctx->frozen_bytes += alloc_bytes;` (**zero reads or writes to global `lam_rt_frozen_head` or `lam_rt_epoch_stats`!**).
     - Else (coordinator thread): update global `lam_rt_live_bufs` / `lam_rt_frozen_bufs`, recycle/free empty `b.data` on `b.len <= 0`, or link non-empty `node` (`owner_worker = -1`) onto global `lam_rt_frozen_head` and `lam_rt_epoch_stats` identically to `specs/014-c99-epoch-reclamation.md`.
   - In **`lam_bytes_compact(s)`** (when allocating a new compacted slab):
     - If `ctx != NULL && ctx->active`: allocate `copy` and `node` from `ctx->pool` (or `malloc`), stamp `node->owner_worker = ctx->worker_id`, prepend `node` to `ctx->frozen_head` / `ctx->frozen_tail`, and update `ctx->frozen_count += 1; ctx->frozen_words += word_len; ctx->frozen_bytes += alloc_bytes;` (leaving `ctx->frozen_bufs_delta` unchanged).
     - Else (coordinator thread): link `node` (`owner_worker = -1`) onto global `lam_rt_frozen_head` and update `lam_rt_epoch_stats`.
3. **`lam_alloc_buf_*`, `lam_free_buf`, `lam_checksum_and_free`, `lam_close_handle_*`**:
   - If `ctx != NULL && ctx->active`: adjust `ctx->live_bufs_delta`, `ctx->freed_bufs_delta`, `ctx->live_handles_delta`, `ctx->closed_handles_delta` with zero global writes.
   - Else: update global `lam_rt_live_bufs`, `lam_rt_freed_bufs`, `lam_rt_live_handles`, `lam_rt_closed_handles`.
4. **Re-Entrancy Safety (`lam_rt_step_depth`)**:
   - The coordinator increments `lam_rt_step_depth = 1` **before** unlocking `disp->mu` and broadcasting `tag_gen` to wake workers, and decrements `lam_rt_step_depth = 0` **after** all workers reach the quiescent tag barrier (happens-before established by POSIX mutex/condvar synchronization, IEEE Std 1003.1 §4.12).
   - While workers run, `lam_rt_step_depth` is strictly read-only (`== 1`). Any foreign C `lam_ext_*` callback attempting to invoke `lam_rt_epoch_begin()`, `lam_rt_mark_bytes()`, or `lam_rt_epoch_reclaim()` from a worker thread observes `lam_rt_step_depth > 0` and triggers `lam_trap_epoch_reentrant()`, which is captured cleanly via `ctx->trap_jmp` (§2.4).

#### 2.3 Stratified 64-Bit `i_anc` / `anc_mask_strict` C99 Scheduler & Persistent Pool Protocol
Emit the static topology tables and runtime dispatch state mirroring `StratifiedPendingMasks` (`crates/laminar-reactor/src/causality.rs`) and `TagDispatchState` (`crates/laminar-pipeline/src/runtime.rs`):

```c
#define LAM_NUM_REACTIONS   <K>U
#define LAM_NUM_LEVELS      <max_level + 1>U
#define LAM_NUM_WORKERS     <effective_workers>U

typedef enum {
    LAM_SLOT_PENDING = 0,
    LAM_SLOT_QUEUED = 1,
    LAM_SLOT_DISPATCHED = 2,
    LAM_SLOT_COMPLETED = 3,
    LAM_SLOT_SKIPPED = 4,
    LAM_SLOT_FAULTED = 5
} lam_slot_status_t;

typedef struct {
    uint32_t level;
    uint32_t chain_id;
    uint64_t anc_mask_strict;
    uint64_t reaction_id;
} lam_rx_meta_t;

static const lam_rx_meta_t lam_rx_meta[LAM_NUM_REACTIONS] = { /* sorted by topo_rank 0..K-1 */ };
/* CSR level-to-ranks table for O(1) level scan on bit clear (zero empty arrays): */
static const size_t lam_level_offsets[LAM_NUM_LEVELS + 1] = { ... };
static const size_t lam_level_ranks[LAM_NUM_REACTIONS] = { ... };
```

**Per-Tag Stratified Mask State (Arbitrary `N > 64`, `W > 64`)**:
Inside `lam_tag_dispatch_t` (protected by `pthread_mutex_t mu` and signaled via `pthread_cond_t cv_workers` / `pthread_cond_t cv_done`):
- `uint32_t pending_counts[LAM_NUM_LEVELS][64];` (`pending_counts[l][c % 64]` = count of unfinished reactions at Kahn level `l` sharing chain bit `c % 64`).
- `uint64_t level_masks[LAM_NUM_LEVELS];` (`M_lvl[l]`: bit `b` set iff `pending_counts[l][b] > 0`).
- `uint64_t prefix_pending[LAM_NUM_LEVELS];` (`M_pending(< 0) = 0`, `M_pending(< L) = prefix_pending[L - 1] | level_masks[L - 1]`).
- `lam_slot_status_t status[LAM_NUM_REACTIONS];`
- **Deterministic Min-Rank Binary Heap (`ready_heap[LAM_NUM_REACTIONS]`, `ready_len`)**: O(log K) push/pop always selecting the smallest ready `topo_rank`, mirroring `BinaryHeap<Reverse<usize>>` in `crates/laminar-pipeline/src/runtime.rs`.
- `size_t active_workers;`
- `size_t earliest_fault_rank;` (initialized to `LAM_NUM_REACTIONS` at tag start).
- `uint64_t tag_gen;` (incremented by coordinator each tag; workers sleep when `seen_gen == disp->tag_gen && !disp->shutdown`).
- `bool tag_active;` (set `true` by coordinator before broadcasting `cv_workers`; set `false` when quiescent).
- `bool shutdown;` (set `true` after `while (lam_steps_done < steps)` exits or before fatal trap exit).
- **Per-Tag Shared Slot Structs** (typed directly from `ReactorHarnessSpec` + `CParallelReactorPlan`, zero `void *` boxing!):
  - Persistent state slots `lam_st_0 .. lam_st_{S-1}` (moved exclusively by the unique reaction with `state_slot == Some(idx)`).
  - Canonical port value slots `lam_port_0 .. lam_port_{P-1}` (each typed as `1 ⊕ T_p`; initialized to `Absent` at tag start except root inputs).
  - Triggered action slots `lam_trig_0 .. lam_trig_{A_t-1}`.
  - Scheduled action accumulator slots `lam_actq_out_0 .. lam_actq_out_{A_s-1}` (initialized to `NULL` at tag start).
  - `lam_rx_outcome_t outcomes[LAM_NUM_REACTIONS]` storing per-reaction `{ bool faulted; char trap_msg[512]; lam_frozen_node_t *frozen_head; lam_frozen_node_t *frozen_tail; size_t frozen_count; size_t frozen_words; size_t frozen_bytes; size_t frozen_bufs_delta; int64_t live_bufs_delta; size_t freed_bufs_delta; int64_t live_handles_delta; size_t closed_handles_delta; uint64_t *minted_ids; size_t minted_len; size_t minted_cap; }`.

**Stratified Bit-Clear & Non-Barrier Wakeup (`lam_sched_mark_completed`)**:
When reaction `rank` at `(l, c)` completes (or takes the `all_absent` fast path or traps):
1. `size_t b = (size_t)(c % 64U);`
2. If `disp->pending_counts[l][b] > 0`: decrement `disp->pending_counts[l][b] -= 1`.
3. **Iff** `disp->pending_counts[l][b] == 0`:
   - Clear `disp->level_masks[l] &= ~(UINT64_C(1) << b);`
   - For `L = l + 1 .. LAM_NUM_LEVELS - 1`:
     `disp->prefix_pending[L] = disp->prefix_pending[L - 1] | disp->level_masks[L - 1];`
   - For `L = l + 1 .. LAM_NUM_LEVELS - 1` and each `cand` in `lam_level_ranks[lam_level_offsets[L] .. lam_level_offsets[L + 1]]`:
     if `disp->status[cand] == LAM_SLOT_PENDING && cand < disp->earliest_fault_rank && (disp->prefix_pending[L] & lam_rx_meta[cand].anc_mask_strict) == 0`:
       set `disp->status[cand] = LAM_SLOT_QUEUED` and push `cand` into `ready_heap`.
4. **Quiescence Check**: A tag reaches quiescence iff `disp->active_workers == 0` AND no `i < disp->earliest_fault_rank` has `status[i] ∈ {LAM_SLOT_PENDING, LAM_SLOT_QUEUED}`. When quiescent, set `disp->tag_active = false`, broadcast `cv_workers`, and signal `cv_done` to wake the coordinator!

**Theorem (C99 Causality Soundness, Race-Freedom & Unconditional Deadlock-Freedom)**:
By `specs/013-parallel-reactor-scheduler.md` Theorem 2.2 and Theorem 4.2:
1. No reaction `n` is ever dispatched while any causal ancestor `a ->⁺ n` is unfinished (exact modulo-64 refcounts prevent premature bit clear when `W > 64`).
2. While any unfinished reaction remains below `earliest_fault_rank`, every unfinished reaction at minimum Kahn level `L_min` sees `M_pending(< L_min) == 0`, guaranteeing deadlock-free progress.
3. Because `Reactor⁰` ownership enforces disjoint state slots, disjoint linear trigger/effect ports, ordered `[priority]` chains for multi-writer shared ports and shared `ActQ`s, and `Parallel-Effect-Serial` for `EffectRoot` externs, every read and write to `lam_st_*`, `lam_port_*`, `lam_trig_*`, and `lam_actq_out_*` occurs strictly under happens-before causality (mutex-synchronized handoff at dequeue/commit) with **zero C99 data races** (verifiable under ThreadSanitizer `-fsanitize=thread`).

#### 2.4 Deterministic `earliest_fault_rank` Trap Ordering (`jmp_buf`) & ISO C99 §7.13 Safety
To guarantee that a faster higher-rank worker trap never preempts a slower lower-rank fault and never races `lam_rt_release_frozen()` + `exit(1)`:

1. **Isolated `setjmp` Frame (Zero `-Wclobbered` UB)**:
   Each worker invokes a dedicated non-inlined dispatch helper whose parameters `(ctx, disp, rank)` are never mutated across `setjmp`:
   ```c
   static bool lam_exec_reaction_in_worker(
       lam_worker_ctx_t *ctx,
       lam_tag_dispatch_t *disp,
       size_t rank
   ) {
       ctx->trapped = false;
       ctx->trap_msg[0] = '\0';
       ctx->lane_rid = lam_rx_meta[rank].reaction_id;
       ctx->lane_seq = 1U;
       ctx->minted_ids = NULL;
       ctx->minted_len = 0;
       ctx->minted_cap = 0;
       ctx->frozen_head = NULL;
       ctx->frozen_tail = NULL;
       ctx->frozen_count = 0;
       ctx->frozen_words = 0;
       ctx->frozen_bytes = 0;
       ctx->frozen_bufs_delta = 0;
       ctx->live_bufs_delta = 0;
       ctx->freed_bufs_delta = 0;
       ctx->live_handles_delta = 0;
       ctx->closed_handles_delta = 0;
       ctx->active = true;
       if (setjmp(ctx->trap_jmp) == 0) {
           lam_dispatch_reaction_body(disp, rank);
       }
       ctx->active = false;
       return !ctx->trapped;
   }
   ```
   - `lam_dispatch_reaction_body(disp, rank)` executes a generated `switch (rank)` that reads this reaction's exclusive inputs from `disp` (already extracted/present under causality, with zero mutex held!), calls `lam_p_react_<name>(...)`, and writes this reaction's exclusive outputs into a per-rank scratch slot `disp->rx_out_<rank>` (so the reaction's writes are strictly disjoint from `disp`'s shared ports until commit, guaranteeing zero partially-committed writes if the reaction traps!).
   - Inside every `lam_trap_*` helper (`overflow`, `div_by_zero`, `bounds`, `variant`, `empty_list`, `assert`, `oom`, `epoch_reentrant`), when `ctx = lam_rt_current_worker()` has `ctx != NULL && ctx->active`, the helper formats the verbatim `LAMINAR RUNTIME TRAP [<kind>]: ...\n` string via `snprintf(ctx->trap_msg, sizeof(ctx->trap_msg), ...)`, sets `ctx->trapped = true`, and calls `longjmp(ctx->trap_jmp, 1)`.
2. **Downward-Closed Prefix Commit & Canonical Fault Selection**:
   - On worker commit under `pthread_mutex_lock(&disp->mu)`:
     - Move `ctx`'s frozen slab list `(frozen_head, frozen_tail, frozen_count, frozen_words, frozen_bytes)` and deltas into `disp->outcomes[rank]` (even on trap, so zero frozen slabs leak!).
     - Move ownership of `ctx->minted_ids` into `disp->outcomes[rank]` (`outcomes[rank].minted_ids = ctx->minted_ids; outcomes[rank].minted_len = ctx->minted_len; outcomes[rank].minted_cap = ctx->minted_cap;`) and immediately reset `ctx->minted_ids = NULL; ctx->minted_len = 0; ctx->minted_cap = 0;` so a single worker executing multiple reactions within the same tag never aliases or overwrites an earlier reaction's mint log.
     - If `ok`: copy `disp->rx_out_<rank>` into `disp->lam_st_*`, `disp->lam_port_*`, `disp->lam_actq_out_*`; set `status[rank] = LAM_SLOT_COMPLETED`.
     - If `!ok` (trapped): copy `ctx->trap_msg` into `disp->outcomes[rank].trap_msg`; set `outcomes[rank].faulted = true`, `status[rank] = LAM_SLOT_FAULTED`, and `if (rank < disp->earliest_fault_rank) { disp->earliest_fault_rank = rank; }`.
     - Call `lam_sched_mark_completed(disp, lam_rx_meta[rank].level, lam_rx_meta[rank].chain_id)`.
   - After the coordinator wakes at the quiescent tag barrier (`lam_rt_step_depth = 0`):
     1. **Deterministic Frozen-Slab Splice (`rank = 0..K-1`)**: For every `rank` with `outcomes[rank].frozen_head != NULL`, splice `outcomes[rank].frozen_tail->next = lam_rt_frozen_head; lam_rt_frozen_head = outcomes[rank].frozen_head;` and add `frozen_count`, `frozen_words`, `frozen_bytes`, `total_slabs_alloc` to `lam_rt_epoch_stats` (updating `peak_live_*` deterministically!).
     2. **Canonical Fault Check**: If `disp->earliest_fault_rank < LAM_NUM_REACTIONS`:
        - Shut down and `pthread_join` all worker threads cleanly.
        - Free every non-`NULL` `disp->outcomes[rank].minted_ids` array (`rank = 0..K-1`) and emit `fputs(disp->outcomes[disp->earliest_fault_rank].trap_msg, stderr);`.
        - Call `lam_rt_release_frozen()` (and `lam_rt_pool_drain()` if `--slab-pool`), delete `lam_rt_tls_key`, and `exit(1)`. Do **not** invoke `lam_drop_*` on `disp->lam_st_*`, `disp->lam_port_*`, or `disp->lam_actq_out_*` on this fatal trap path: because C99 passes linear `lam_buf_t`/`lam_list_*` by value, a faulting worker reaction may already have freed or reallocated its linear argument before `longjmp(ctx->trap_jmp, 1)`, so dropping `disp`'s copies would risk double-free/UAF (matching single-threaded `prelude.rs` `lam_trap_*` and Blind Spot #3).

#### 2.5 Canonical Tag-Barrier Commit, Lane-ID Remapping, and Epoch Reclamation
When `disp->earliest_fault_rank == LAM_NUM_REACTIONS` (zero faults on tag `g`):
1. **Merge Counters & Build Deterministic `tmp_id -> canon_id` Remap Table (`rank = 0..K-1`)**:
   - Merge `frozen_bufs_delta`, `live_bufs_delta`, `freed_bufs_delta`, `live_handles_delta`, `closed_handles_delta` into global `lam_rt_*` counters.
   - For each `rank` from `0` to `K - 1`: for each `tmp_id` in `outcomes[rank].minted_ids[0..minted_len]`, record `(tmp_id, lam_rt_next_id++)` in the tag's `lam_id_remap_t` table, then immediately `free(outcomes[rank].minted_ids)` and reset `outcomes[rank].minted_ids = NULL; outcomes[rank].minted_len = 0; outcomes[rank].minted_cap = 0;` (zero per-tag mint-log leaks).
2. **Type-Directed Lane-ID Remapping (`lam_remap_ids_<slug>`)**:
   - `TypeRegistry` (`crates/laminar-codegen/src/types.rs`) emits `static inline void lam_remap_ids_<slug>(<cty> *v, const lam_id_remap_t *m)` whenever `effective_workers >= 2`:
     - Elides to `(void)v; (void)m;` whenever `!type_contains_linear_id(ty)` (`Int`, `Bool`, `!Bytes`, `Sum(BothUnit)`, and any composite over them — zero traversal overhead!).
     - Rewrites `v->id` on `lam_buf_t` / `lam_handle_t` and `(v->id, v->handle_id)` on `lam_receipt_t` via `lam_id_remap_lookup(m, id)`.
     - Walks `List`/`Zip` iteratively (`O(1)` C stack) and switches on `Sum.tag` (zero inactive-union reads).
   - Apply `lam_remap_ids_<slug>` to surviving `lam_st_*`, `lam_actq_out_*`, and `lam_last_out_*` so printed `buf#<id>[...]` outputs are **byte-for-byte identical** to `--threads 1` and `laminar run --threads N`!
3. **State, Output, `Q_E` Commit & Tag-End Epoch Reclamation (`specs/014-c99-epoch-reclamation.md` §3.3)**:
   - Update `lam_st_*`, merge `lam_startup_ov_*`, drop previous `lam_last_out_*` and store new `lam_last_out_*`, enqueue `lam_actq_out_*` via `lam_actq_enqueue_list_*`, and run the exact Spec 014 quiescent-barrier epoch sweep:
     ```c
     (void)lam_rt_epoch_begin();
     /* Root Group 1: initialized lam_st_* */
     /* Root Group 2: pending lam_actq_* */
     /* Root Group 3: retained lam_last_out_* */
     (void)lam_rt_epoch_reclaim();
     ```
   - When `--slab-pool` is enabled, `lam_rt_epoch_reclaim()` recycles reclaimed slabs back into each slab's `owner_worker` pool and executes the `O(W * 11)` quiescent pool rebalance (§3.4) before advancing to the next tag!

#### 2.6 Stage-5.5 Static Parallel Safety Checks (`E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`)
Before emitting any C99 text when `opts.threads >= 2`, `emit_c_module` runs static Stage-5.5 validation on `CParallelReactorPlan`:

1. **Thread Count Bounds (`E-SCHED-INVALID-THREADS`)**:
   - Reject `opts.threads == 0 || opts.threads > MAX_CODEGEN_THREADS` (`256`) unconditionally (even on `Library` or `ProcEntry`).
2. **EntryMode & Plan Integrity (`E-CODEGEN-UNSUPPORTED` / `E-CODEGEN-ENTRY-NOT-FOUND`)**:
   - Reject `opts.threads >= 2` on `EntryMode::Library` or `EntryMode::ProcEntry` (`E-CODEGEN-UNSUPPORTED`).
   - For `EntryMode::ReactorSteps` with `opts.threads >= 2`, `validate_reactor_harness` validates `harness.parallel_plan` **instead of** requiring `harness.step_proc_name` to exist in `module` (because `parallel_plan.lpvm` omits `step_tag_*` and `join_*`, §1.2):
     - Reject `harness.parallel_plan.is_none()` with `E-CODEGEN-UNSUPPORTED`.
     - Reject any missing `CParallelReactionSpec::proc_name` or missing lifecycle procedure (`constructive_startups` / `destructive_shutdowns`) absent from `module.procs` with `E-CODEGEN-ENTRY-NOT-FOUND`.
     - Reject any out-of-bounds `port_slot`, `state_slot`, `action_slot`, `level`, or per-reaction `LpvmProc` input/output arity mismatch with `E-CODEGEN-UNSUPPORTED`.
   - Note: for `opts.threads == 1`, `validate_reactor_harness` keeps its exact existing `step_proc_name` presence and ABI check.
3. **Rule `C99-Parallel-Host-Sync` (`E-FFI-NOT-THREAD-SAFE`)**:
   - Compute `E_reg = ⋃_{r ∈ plan.reactions} { ext ∈ r.reachable_externs | !is_codegen_builtin(ext) }` (recording the first reaching regular reaction `rx_name` in canonical `topo_rank` order).
   - For every `ext ∈ E_reg`, look up `attr = opts.extern_parallel_attrs.get(ext).copied().unwrap_or_default()`.
   - If `!attr.thread_safe`, emit **`E-FFI-NOT-THREAD-SAFE`** at `ext`'s span.
4. **Rule `C99-Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`)**:
   - For each regular reaction `r`, define `EffExt(r) = { ext ∈ r.reachable_externs | !is_codegen_builtin(ext) ∧ attr(ext).purity == CExternPurity::EffectRoot }`.
   - For every pair `0 <= i < j < plan.reactions.len()` with `EffExt(r_i) != ∅ ∧ EffExt(r_j) != ∅`:
     if `!plan.transitive_ancestors[j].contains(&i)`, emit **`E-FFI-PARALLEL-EFFECT-RACE`** naming both reactions and their offending `EffectRoot` externs.

*(Built-in primitives — including `alloc_buf`, `append_bytes`, `freeze_buf`, `slice_bytes`, `compact_bytes`, `wrapping_{add,sub,mul}_i64`, etc. — are excluded from `E_reg` and `EffExt`, so pure `.lam` parallel reactors compile and execute under `--threads <N>` with zero `extern_parallel_attrs`.)*

---

### 3. Deterministic Fixed-Size Slab Free-List Recycling (`--slab-pool`, `OQ-014-3`)

#### 3.1 Power-of-Two Size Classes, Bounded Capacities, and Strict-Aliasing-Safe Links
When `opts.slab_pool == false` (default), `prelude.rs` emits **zero** slab-pool code, types, or telemetry fields.

When `opts.slab_pool == true`, `prelude.rs` layers a bounded, fixed-size power-of-two slab free-list beneath `lam_alloc_buf_*`, `lam_buf_reserve`, `lam_free_buf`, `lam_checksum_and_free`, `lam_freeze_buf`, `lam_bytes_compact`, and `lam_rt_epoch_reclaim()`:

| Parameter | Constant | Value | Rationale |
| :--- | :--- | :---: | :--- |
| Minimum pooled slab size | `LAM_SLAB_MIN_WORDS` | `4` (`32 B`) | Matches `lam_alloc_buf_empty()` initial capacity (`4` words) and guarantees `>= sizeof(void *)` on all 32-/64-/128-bit targets |
| Maximum pooled slab size | `LAM_SLAB_MAX_WORDS` | `4096` (`32 KiB`) | Covers 1024-/1028-word frames (`cap = 2048` words, Class `9`) and 32 KiB jumbo frames without pinning unbounded memory |
| Size-class count | `LAM_SLAB_NUM_CLASSES` | `11` | Exact powers of two `4 << k` for `k ∈ 0..=10`: `4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096` words (`32 B .. 32 KiB`) |
| Per-class cache cap | `LAM_SLAB_CLASS_MAX_CACHED` | `64` slabs | Caps worst-case per-pool cached word memory strictly at `64 * (4 + 8 + ... + 4096) * 8 = 4,192,256` bytes (`~4.0 MiB`); excess slabs return directly to libc `free()` |
| Metadata node cap | `LAM_SLAB_NODE_MAX_CACHED` | `256` nodes | Pools `lam_frozen_node_t` headers intrusively via existing `node->next` (`0` extra header bytes) so `lam_freeze_buf`/`lam_bytes_compact` incur zero post-warmup `malloc`/`free` calls |

**Strict ISO C99 Free-List Representation (Zero Strict-Aliasing UB, Zero `-Wcast-align`)**:
Every free word slab `int64_t *slab` holds at least `32` bytes (`>= sizeof(void *)`). Reading/writing its intrusive singly-linked `next` pointer uses `memcpy` (ISO C99 §6.5¶6 compliant, zero strict-aliasing violations, zero alignment cast warnings, compiled to a single register `mov` under `-O2`):

```c
static inline void *lam_slab_load_next(const int64_t *slab) {
    void *next = NULL;
    memcpy(&next, slab, sizeof(next));
    return next;
}

static inline void lam_slab_store_next(int64_t *slab, void *next) {
    memcpy(slab, &next, sizeof(next));
}

typedef struct {
    void *free_heads[LAM_SLAB_NUM_CLASSES];
    size_t free_counts[LAM_SLAB_NUM_CLASSES];
    size_t cached_slabs;
    uint64_t pool_hits;
    uint64_t pool_misses;
    uint64_t pool_recycled;
    lam_frozen_node_t *node_free_head;
    size_t node_free_count;
    uint64_t node_pool_hits;
    uint64_t node_pool_misses;
} lam_slab_pool_t;

typedef struct {
    uint64_t pool_hits;
    uint64_t pool_misses;
    uint64_t pool_recycled;
    size_t pool_cached_slabs;
    uint64_t node_pool_hits;
    uint64_t node_pool_misses;
    size_t node_cached;
} lam_rt_pool_stats_t;
```

#### 3.2 Allocation, Growth, Compaction, and Reclamation Semantics (Zero GC / Refcounting on Linear Types)
1. **Size-Class Mapping**:
   - `lam_slab_class_for_words(size_t min_words) -> int`:
     - If `min_words > LAM_SLAB_MAX_WORDS`, return `-1` (oversized: bypass pool).
     - Let `cap = LAM_SLAB_MIN_WORDS`, `cls = 0`; while `cap < min_words`, `cap <<= 1; cls += 1;`; return `cls`.
   - `lam_slab_exact_class(size_t cap_words) -> int`:
     - Returns `cls ∈ 0..=10` iff `cap_words >= LAM_SLAB_MIN_WORDS && cap_words <= LAM_SLAB_MAX_WORDS && (cap_words & (cap_words - 1U)) == 0`; else `-1`.
2. **Word-Slab Allocation (`lam_pool_alloc_words(pool, min_words, &out_cap_words, op)`)**:
   - `int cls = lam_slab_class_for_words(min_words);`
   - If `cls >= 0`:
     - `*out_cap_words = (size_t)LAM_SLAB_MIN_WORDS << (unsigned)cls;`
     - If `pool->free_heads[cls] != NULL`:
       - Pop `int64_t *slab = (int64_t *)pool->free_heads[cls];`
       - `pool->free_heads[cls] = lam_slab_load_next(slab);`
       - `pool->free_counts[cls] -= 1; pool->cached_slabs -= 1; pool->pool_hits += 1;`
       - Return `slab` (**0 `malloc` calls**).
   - Else (oversized `min_words > 4096`):
     - `*out_cap_words = min_words;`
   - Miss path (bucket empty or oversized):
     - Guard `*out_cap_words > SIZE_MAX / sizeof(int64_t)` -> `lam_trap_oom(op)`.
     - `int64_t *slab = (int64_t *)malloc((*out_cap_words) * sizeof(int64_t));`
     - If `slab == NULL` -> `lam_trap_oom(op)`.
     - `pool->pool_misses += 1;` Return `slab`.
3. **Word-Slab Recycling (`lam_pool_free_words(pool, data, cap_words)`)**:
   - If `data == NULL`, return.
   - `int cls = lam_slab_exact_class(cap_words);`
   - If `cls >= 0 && pool->free_counts[cls] < LAM_SLAB_CLASS_MAX_CACHED`:
     - `lam_slab_store_next(data, pool->free_heads[cls]);`
     - `pool->free_heads[cls] = data;`
     - `pool->free_counts[cls] += 1; pool->cached_slabs += 1; pool->pool_recycled += 1;` (**0 `free` calls**).
   - Else (oversized slab or bucket full at `64`):
     - `free(data);`
4. **Metadata Node Allocation & Recycling (`lam_pool_alloc_node` / `lam_pool_free_node`)**:
   - Pop from `pool->node_free_head` on hit (`node_pool_hits += 1`), else `malloc(sizeof(lam_frozen_node_t))` (`node_pool_misses += 1`).
   - Push onto `pool->node_free_head` when `node_free_count < LAM_SLAB_NODE_MAX_CACHED`, else `free(node)`.
5. **Runtime Primitive Integration (Zero Refcounting on Linear Types)**:
   - `lam_alloc_buf_empty()` / `lam_alloc_buf_seed()` / `lam_alloc_buf_from_words()`: acquire word storage via `lam_pool_alloc_words`. `lam_buf_t` layout (`{ data, len, cap, id }`) is **unchanged** (zero refcount, zero GC header).
   - `lam_buf_reserve(b, add)`:
     - When `needed <= b->cap`: return immediately (`0` work).
     - When `needed <= LAM_SLAB_MAX_WORDS` (or `b->cap <= LAM_SLAB_MAX_WORDS`): allocate `next = lam_pool_alloc_words(pool, (size_t)needed, &new_cap, "lam_buf_reserve")`, copy `b->len` live words via `memcpy`, recycle old slab via `lam_pool_free_words(pool, b->data, (size_t)b->cap)`, and update `b->data = next; b->cap = (int64_t)new_cap`.
     - When both `b->cap > LAM_SLAB_MAX_WORDS` and `needed > LAM_SLAB_MAX_WORDS`: grow via checked libc `realloc` and increment `pool->pool_misses += 1`.
   - `lam_free_buf(b)`, `lam_checksum_and_free(b)`, and empty `lam_freeze_buf(b)` (`b.len <= 0`): immediately recycle `b.data` via `lam_pool_free_words(pool, b.data, (size_t)b.cap)` at the exact syntactic single-use consumption point (`TV-4`).
   - `lam_bytes_compact(s)`:
     - Fast-path idempotency check: if `s.offset == 0` and `(size_t)s.len <= LAM_SLAB_MAX_WORDS` with `s.slab->cap_words == lam_slab_round_words((size_t)s.len)` (or `(size_t)s.len == s.slab->cap_words` for oversized slabs), return `s` in `O(1)` (`0` copies).
     - Otherwise allocate backing slab via `lam_pool_alloc_words(pool, word_len, &cap_words, "compact_bytes")` and metadata node via `lam_pool_alloc_node(pool, "compact_bytes")`, set `node->word_len = word_len; node->cap_words = cap_words;`.
   - `lam_rt_epoch_reclaim()`:
     - For each unmarked `node`, update `lam_rt_epoch_stats` identically to `specs/014-c99-epoch-reclamation.md` (preserving `live_slabs`, `live_words`, `live_bytes`, `total_slabs_freed`, and peak counters verbatim!), then recycle `node->data` via `lam_pool_free_words(dst_pool, node->data, node->cap_words)` and `node` via `lam_pool_free_node(dst_pool, node)`.
   - **Leak-Free Teardown (`lam_rt_pool_drain()`)**:
     - Frees every cached word slab across all 11 classes and every cached `lam_frozen_node_t` in the global pool (and every worker pool when `effective_workers >= 2`), resetting `cached_slabs = 0` and `node_cached = 0`. Called right after `lam_rt_release_frozen()` at `main()` exit and on fatal traps, guaranteeing `0` leaked bytes under LeakSanitizer / Valgrind.

#### 3.3 `LAMINAR_TRACE_EPOCHS` Pool Telemetry & Conservation Laws
When `opts.slab_pool == false`, `lam_rt_maybe_trace_epochs()` is **byte-for-byte unchanged** from `specs/014-c99-epoch-reclamation.md` §4.2.

When `opts.slab_pool == true` and `LAMINAR_TRACE_EPOCHS` is set (non-empty and `!= "0"`), `lam_rt_maybe_trace_epochs()` appends the four pool telemetry counters to the exact same single `stderr` line (before `lam_rt_release_frozen()` and `lam_rt_pool_drain()`):

```text
LAMINAR EPOCH STATS: sweeps=<S> live_slabs=<L> peak_slabs=<PL> live_words=<W> peak_words=<PW> live_bytes=<B> peak_bytes=<PB> total_alloc=<TA> total_freed=<TF> pool_hits=<H> pool_misses=<M> pool_recycled=<R> pool_cached_slabs=<C>
```

**Pool Conservation & Zero-Churn Invariants** (prior to `lam_rt_pool_drain()`):
1. `pool_hits + pool_misses == total_word_allocations` (every `Buf` allocation, growth, and `compact_bytes` allocation is accounted as either a hit or a miss).
2. `pool_cached_slabs == pool_recycled - pool_hits` (every recycled slab is either subsequently popped as a hit or still cached in a bucket, since buckets never silently drop slabs without calling `free()` instead of incrementing `pool_recycled`).
3. `pool_cached_slabs <= total_pools * LAM_SLAB_NUM_CLASSES * LAM_SLAB_CLASS_MAX_CACHED` (strictly bounded memory).
4. **Zero Post-Warmup Jitter Criterion**: On any steady-state daemon whose per-tag frame sizes lie in `<= 4096` words and whose per-class burst depth stays `<= 64`, after a bounded warmup of at most `W` tags (`1` tag for single-threaded; `<= effective_workers` tags for parallel), `pool_misses` and `node_pool_misses` remain **strictly constant** across arbitrarily many subsequent tags (`Δpool_misses == 0`, `Δnode_pool_misses == 0`, proving zero steady-state libc `malloc`/`free` calls!).

#### 3.4 Race-Free Composition of `--threads <N>` + `--slab-pool`
When both `effective_workers >= 2` and `opts.slab_pool == true`:
1. **Lock-Free Worker Hot Path**: Each `lam_worker_ctx_t` embeds its own `lam_slab_pool_t pool`. Every `lam_pool_alloc_*` / `lam_pool_free_*` executed on a worker thread operates strictly on `ctx->pool` with **zero mutexes and zero atomics**.
2. **`owner_worker` Return at Quiescent Epoch Barrier**: `lam_frozen_node_t` records `int32_t owner_worker` (`0..effective_workers-1` or `-1` for coordinator). At the quiescent tag barrier (when all worker threads are parked on `cv_workers` and the coordinator holds exclusive access):
   - `lam_rt_epoch_reclaim()` returns each reclaimed slab (`node->data` and `node`) directly to `workers[node->owner_worker].pool` (falling back to `lam_rt_slab_pool` if that worker's class bucket is full, and `free()` only if both are full).
   - **Cross-Worker Linear Handoff Rebalance (`O(W * 11)`)**: If a producer on Worker `A` allocates a linear `Buf` and sends it across an `OutLin(Buf)` port to a consumer on Worker `B` that calls `lam_free_buf`, slabs could accumulate in `workers[B].pool` while draining `workers[A].pool`. Right after `lam_rt_epoch_reclaim()` at the quiescent barrier, for each class `k ∈ 0..10` (and for `node_free_head`), while any worker `u` has `free_counts[k] == 0` and either `lam_rt_slab_pool` or some worker `v` has `free_counts[k] > 1`, move one cached slab pointer from the donor to `u` (updating only `free_heads`/`free_counts`/`cached_slabs`, leaving cumulative `pool_hits`/`pool_misses`/`pool_recycled` invariant!).
3. **Aggregated Telemetry**: `lam_rt_get_pool_stats()` sums `pool_hits`, `pool_misses`, `pool_recycled`, `cached_slabs`, `node_pool_hits`, `node_pool_misses`, and `node_cached` across `lam_rt_slab_pool` and `workers[0..effective_workers-1].pool`.

---

### 4. Cross-Crate Ownership Matrix (`C-053` vs. `C-055`) & Collision-Free Diagnostics

#### 4.1 Exact Wave Ownership Matrix (`DEC-007`, `G04`)

| Card | `owns` Footprint | Exact Responsibilities | Verification Gate |
| :--- | :--- | :--- | :--- |
| **`C-048`** *(this spec)* | `specs/017-c99-parallel-and-slab-pools.md` | Formalize POSIX/C99 `pthread` pool, quiescent frozen-slab splicing, lane-ID canonicalization, `jmp_buf` `earliest_fault_rank` traps, `--slab-pool` free-lists, `CodegenOptions`/CLI contracts, and `POS`/`NEG` diagnostics. | `./gate && ./gate --self-test` |
| **`C-053`** *(Wave 22, `deep`)* | `crates/laminar-codegen/` | Add `DEFAULT_CODEGEN_THREADS`, `MAX_CODEGEN_THREADS`, `E_SCHED_INVALID_THREADS`, `E_FFI_NOT_THREAD_SAFE`, `E_FFI_PARALLEL_EFFECT_RACE`, `CExternPurity`, `CExternParallelAttr`, `CParallelReactorPlan` types, `CodegenOptions::{threads, slab_pool, extern_parallel_attrs}` (+ manual `Default` & builders), and `ReactorHarnessSpec::parallel_plan` in `crates/laminar-codegen/src/lib.rs`. Parameterize `prelude.rs` for `(parallel_workers >= 2, slab_pool)`. Add `lam_remap_ids_<slug>` in `crates/laminar-codegen/src/types.rs`. In `crates/laminar-codegen/src/harness.rs` (and optional internal helper module inside `crates/laminar-codegen/src/`), update `validate_reactor_harness` to validate `CParallelReactorPlan` (without requiring `step_proc_name`) plus Stage-5.5 parallel checks when `threads >= 2`, emit sequential `plan.reactions[0..K]` dispatch when `effective_workers <= 1`, and emit the persistent `pthread` worker pool when `effective_workers >= 2`. Add `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 [-pthread]` differential & zero-churn oracle tests in `crates/laminar-codegen/tests/codegen_oracle.rs`. **Zero** edits outside `crates/laminar-codegen/`. | `cargo test --offline -p laminar-codegen` |
| **`C-055`** *(Wave 24, `light`)* | `crates/laminar-cli/src/`, `crates/laminar-cli/tests/cli_e2e.rs`, `crates/laminar-cli/tests/examples_gallery.rs`, `crates/laminar-cli/tests/repair_benchmarks.rs`, `examples/`, `benchmarks/` | Update `crates/laminar-cli/src/lib.rs` to parse `emit-c --threads <N>` and `--slab-pool` (rejecting invalid combinations with exact exit-code-`2` messages), project `artifact.parallel_plan` + `HostRegistry` attrs into `CParallelReactorPlan` / `CodegenOptions` (passing `&parallel_plan.lpvm` with empty `OverflowSafeSet` when `threads >= 2`), and wire Horizon-7 showcase `.lam` examples, repair benchmarks, and full CLI + `cc -std=c99 -pthread` differential e2e tests. | `cargo test --offline && ./gate && ./gate --self-test` |

*(Wave-Staging Note)*: Because `C-053` adds fields to `CodegenOptions` and `ReactorHarnessSpec` strictly inside `crates/laminar-codegen/`, `C-053` verifies cleanly in isolation with `cargo test --offline -p laminar-codegen`, and `C-055` updates all `CodegenOptions` / `ReactorHarnessSpec` construction sites in `crates/laminar-cli/src/lib.rs` (using `CodegenOptions::default()` / builders or explicit fields) before full-workspace `cargo test --offline`. `crates/laminar-core/`, `crates/laminar-lpvm/`, `crates/laminar-flow/`, `crates/laminar-verify/`, `crates/laminar-reactor/`, and `crates/laminar-pipeline/` require **zero** modifications for `C-048`/`C-053`/`C-055`.

#### 4.2 Collision-Free Diagnostic & Runtime Trap Registry
Specification 017 introduces **zero new `E-*` diagnostic codes**, reusing five existing codes verbatim alongside existing Spec 012/014 C99 runtime traps:

| Code / Trap | Origin Spec | Trigger Condition in Spec 017 | Exit Code / Stream |
| :--- | :--- | :--- | :---: |
| **`E-SCHED-INVALID-THREADS`** | `specs/013-parallel-reactor-scheduler.md` §5.1 | `emit_c_module` called with `opts.threads == 0` or `opts.threads > 256` (CLI rejects invalid `--threads` with `CLI ERROR:` exit code `2` on `stderr`) | `1` (`stdout`) / `2` (`stderr` CLI) |
| **`E-FFI-NOT-THREAD-SAFE`** | `specs/013-parallel-reactor-scheduler.md` §3.2 | `opts.threads >= 2` and a non-builtin `extern proc` reachable from a regular reaction lacks `CExternParallelAttr { thread_safe: true, .. }` | `1` (`stdout`) |
| **`E-FFI-PARALLEL-EFFECT-RACE`** | `specs/013-parallel-reactor-scheduler.md` §3.2 | `opts.threads >= 2` and two causally incomparable regular reactions (`r_i ∥ r_j` in `γ_N`) both reach a non-builtin `extern proc` classified `CExternPurity::EffectRoot` | `1` (`stdout`) |
| **`E-CODEGEN-ENTRY-NOT-FOUND`** | `specs/012-c99-codegen.md` §5.4 | `opts.threads >= 2` and a `CParallelReactionSpec::proc_name` or lifecycle procedure is absent from `module.procs` (or `--reactor <Name>` does not exist in the package) | `1` (`stdout`) |
| **`E-CODEGEN-UNSUPPORTED`** | `specs/012-c99-codegen.md` §5.4 | `opts.threads >= 2` paired with `EntryMode::Library` / `EntryMode::ProcEntry`, missing `ReactorHarnessSpec::parallel_plan`, or out-of-bounds `CParallelReactorPlan` slot indices / reaction ABI mismatch | `1` (`stdout`) |
| **`LAMINAR RUNTIME TRAP [<kind>]`** | `specs/012-c99-codegen.md` §4.2 & `specs/014-c99-epoch-reclamation.md` §6 | Worker trap (`overflow`, `div_by_zero`, `bounds`, `variant`, `empty_list`, `assert`, `oom`, `epoch_reentrant`) captured via `ctx->trap_jmp` and reported deterministically for `earliest_fault_rank` at the quiescent tag barrier | `1` (`stderr`) |

---

## Positive Examples

### POS-01: Multi-Core POSIX/C99 `pthread` Diamond `!Bytes` Multicast Reactor (`Router`) with Quiescent Slab Splicing
- **Source (`multicast_router.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;

  reactor Framer {
    output frame : !Bytes;
    reaction emit stateless (
      triggers: (startup),
      effects:  (frame : OutShare(!Bytes))
    ) -> 1 {
      let b = alloc_buf(7);
      append_int(~b, 42);
      set(~frame, freeze_buf(b));
    }
  }

  reactor SlowAux {
    state ticks : Int = 0;
    output aux_out : Int;
    reaction work priority 1 (
      state:    ticks : Int / Int,
      triggers: (startup),
      effects:  (aux_out : OutShare(Int))
    ) -> 1 {
      if ticks < 1000 {
        ~ticks := ticks + 1;
        set(~aux_out, ticks);
      } else {
        set(~aux_out, ticks);
      }
    }
  }

  reactor Hasher {
    input  inp : !Bytes;
    output out : Int;
    reaction run stateless (
      triggers: (p : inp),
      effects:  (out : OutShare(Int))
    ) -> 1 {
      let n = len_bytes(p);
      if n <= 1000000 {
        set(~out, n * 10);
      } else {
        set(~out, 0);
      }
    }
  }

  reactor Metrics {
    input  inp : !Bytes;
    output out : Int;
    reaction run stateless (
      triggers: (p : inp),
      effects:  (out : OutShare(Int))
    ) -> 1 {
      let n = len_bytes(p);
      if n <= 1000000 {
        set(~out, n + 100);
      } else {
        set(~out, 0);
      }
    }
  }

  reactor Aggregator {
    state  total : Int = 0;
    input  a     : Int;
    input  b     : Int;
    output sum   : Int;
    reaction combine priority 1 (
      state:    total : Int / Int,
      triggers: (xa : a, xb : b),
      effects:  (sum : OutShare(Int))
    ) -> 1 {
      let va = case xa { inl(_) => 0, inr(v) => v };
      let vb = case xb { inl(_) => 0, inr(v) => v };
      if 0 <= total {
        if total <= 1000000 {
          if 0 <= va {
            if va <= 1000000 {
              if 0 <= vb {
                if vb <= 1000000 {
                  ~total := total + va + vb;
                  set(~sum, total);
                } else {
                  set(~sum, total);
                }
              } else {
                set(~sum, total);
              }
            } else {
              set(~sum, total);
            }
          } else {
            set(~sum, total);
          }
        } else {
          set(~sum, total);
        }
      } else {
        set(~sum, total);
      }
    }
  }

  reactor Router {
    output sum : Int;
    output aux : Int;
    child framer  = Framer;
    child slow    = SlowAux;
    child hasher  = Hasher;
    child metrics = Metrics;
    child agg     = Aggregator;
    connect framer.frame -> hasher.inp;
    connect framer.frame -> metrics.inp;
    connect hasher.out   -> agg.a;
    connect metrics.out  -> agg.b;
    connect agg.sum      -> sum;
    connect slow.aux_out -> aux;
  }
  ```
- **Compilation & Parallel Execution Trace**:
  1. `laminar emit-c multicast_router.lam --reactor Router --steps 1 --threads 4 --strict-i64` verifies `Router` under Stage-5 `Oct_≠` (`--strict-i64`), sees `E_reg = ∅` (zero custom externs), computes `W = 3` chains (`effective_workers = min(4, 3, 5) = 3`), and emits a strict POSIX.1-2008 + ISO C99 translation unit compiling cleanly under `cc -std=c99 -pthread -Wall -Wextra -Werror -pedantic -O2`.
  2. At tag `(0, 0)`: `framer.emit` (`rank 0, l = 0, c = 0`) and `slow.work` (`rank 1, l = 0, c = 1`) run concurrently on Workers 0 and 1. `framer.emit` allocates a 4-word `Buf`, freezes it onto Worker 0's `ctx->frozen_head` (1 slab, `word_len = 2, cap_words = 4, 32` bytes), and publishes the 32-byte `lam_bytes_t` value onto `disp->lam_port_frame`.
  3. As soon as `framer.emit` finishes (even while `slow.work` is still executing!), `pending_counts[0][0]` drops `1 -> 0`, `M_lvl[0]` becomes `0b010`, `prefix_pending[1] = 0b010`, and both `hasher.run` and `metrics.run` satisfy `(0b010 & 0b001) == 0`, dispatching immediately in parallel and reading `frame`'s immutable backing slab with zero locks and zero copies.
  4. At the quiescent tag barrier, the coordinator splices `outcomes[0].frozen_head` onto `lam_rt_frozen_head` (`live_slabs = 1, peak_slabs = 1, total_alloc = 1`), runs `lam_rt_epoch_reclaim()` (neither `slow.ticks`, `agg.total`, nor `sum`/`aux` contains `!Bytes`!), and immediately frees the ephemeral slab (`live_slabs = 0, total_freed = 1`).
- **Expected Output (Byte-for-Byte Identical Across `emit-c --threads 1`, `emit-c --threads 2/4`, and `laminar run --threads 1/4`)**:
  - `stdout`:
    ```text
    OK: Router completed 1 tag step(s) through (0, 0)
      state slow.ticks = 1
      state agg.total = 122
      last output aux = Present(1)
      last output sum = Present(122)
      live_bufs = 0, leaked = 0
    ```
  - `stderr` with `LAMINAR_TRACE_EPOCHS=1`:
    ```text
    LAMINAR EPOCH STATS: sweeps=1 live_slabs=0 peak_slabs=1 live_words=0 peak_words=2 live_bytes=0 peak_bytes=32 total_alloc=1 total_freed=1
    ```

### POS-02: Parallel Linear `Buf` Pipelines with Lane-ID Canonicalization & `W > 64` Modulo-64 Refcount Scaling
- **Source (`dual_linear_pipe.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor ProdA {
    output pkt : Buf;
    reaction emit stateless (
      triggers: (startup),
      effects:  (pkt : OutLin(Buf))
    ) -> 1 {
      let b = alloc_buf(10);
      append_int(~b, 1);
      send(~pkt, b);
    }
  }

  reactor ProdB {
    output pkt : Buf;
    reaction emit stateless (
      triggers: (startup),
      effects:  (pkt : OutLin(Buf))
    ) -> 1 {
      let b = alloc_buf(20);
      append_int(~b, 2);
      send(~pkt, b);
    }
  }

  reactor Cons {
    state  acc : Int = 0;
    input  pkt : Buf;
    output out : Int;
    reaction sink priority 1 (
      state:    acc : Int / Int,
      triggers: (b : pkt),
      effects:  (out : OutShare(Int))
    ) -> 1 {
      let s = checksum_and_free(b);
      if 0 <= acc {
        if acc <= 1000000 {
          if 0 <= s {
            if s <= 1000000 {
              ~acc := acc + s;
              set(~out, acc);
            } else {
              set(~out, acc);
            }
          } else {
            set(~out, acc);
          }
        } else {
          set(~out, acc);
        }
      } else {
        set(~out, acc);
      }
    }
  }

  reactor DualPipe {
    output out_a : Int;
    output out_b : Int;
    child pa = ProdA;
    child pb = ProdB;
    child ca = Cons;
    child cb = Cons;
    connect pa.pkt -> ca.pkt;
    connect pb.pkt -> cb.pkt;
    connect ca.out -> out_a;
    connect cb.out -> out_b;
  }
  ```
- **Lane-ID Canonicalization & `W > 64` Modulo-64 Trace (`--threads 2` / `--threads 4`)**:
  1. `pa.emit` (`rank 0, rid = 0, l = 0, c = 0`) and `pb.emit` (`rank 1, rid = 1, l = 0, c = 1`) run concurrently on separate `pthread` workers. Even if Worker 1 finishes `pb.emit` first, `pb.emit` mints `tmp_id(1, 1) = 0x8000_0001_0000_0001` and moves `lam_buf_t` with zero copies to `cb.sink` (`rank 3`), while `pa.emit` mints `tmp_id(0, 1) = 0x8000_0000_0000_0001` and moves it to `ca.sink` (`rank 2`).
  2. At the quiescent tag barrier, canonical `topo_rank` iteration (`0, 1, 2, 3`) assigns `remap[0x8000_0000_0000_0001] = 1` and `remap[0x8000_0001_0000_0001] = 2`. If a variant stores the unconsumed `Buf` in persistent state (e.g., `state held : Buf`), `lam_remap_ids_Buf` rewrites `lam_st_0.id = 1` and `lam_st_1.id = 2` so `buf#1[10, 1]` and `buf#2[20, 2]` print identically across `1`, `2`, and `4` threads.
  3. **Wide `W = 70 > 64` Scaling**: Extending `DualPipe` to `70` independent 2-stage pipelines (`N = 140` reactions, `W = 70` chains) initializes `pending_counts[0][0] = 2` (chains `0` and `64` both map to bit `0`). When chain `0`'s producer finishes while chain `64`'s producer is still running, `pending_counts[0][0]` decrements `2 -> 1` (`> 0`), keeping bit `0` set in `level_masks[0]` and `prefix_pending[1]` so chain `64`'s consumer cannot race prematurely; non-colliding chains `6..63` (`pending_counts[0][b] == 1`) clear immediately without waiting.
- **Expected `stdout` (`DualPipe`, identical across `--threads 1/2/4` and `laminar run`)**:
  ```text
  OK: DualPipe completed 1 tag step(s) through (0, 0)
    state ca.acc = 11
    state cb.acc = 22
    last output out_a = Present(11)
    last output out_b = Present(22)
    live_bufs = 0, leaked = 0
  ```

### POS-03: Zero Post-Warmup Allocator Churn Daemon (`FrameCounterDaemon`) with `--slab-pool`
- **Source (`frame_counter_daemon.lam`, compiled with `laminar emit-c frame_counter_daemon.lam --reactor FrameCounterDaemon --steps 10000 --slab-pool --strict-i64`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  reactor FrameCounterDaemon {
    state ticks : Int = 0;
    output last_tag_byte : Int;
    logical action tick : 1 [min_delay: 1, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      triggers: (startup),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      schedule(~tick, 0);
    }

    reaction on_tick priority 2 (
      state:    ticks : Int / Int,
      triggers: (tick),
      effects:  (last_tag_byte : OutShare(Int)),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      let b = alloc_buf(ticks);
      append_bytes(~b, b"LAM\x01");
      let pkt = freeze_buf(b);
      let hdr = slice_bytes(pkt, 1, 4);
      if eq_bytes(hdr, b"LAM\x01") {
        set(~last_tag_byte, get_byte(pkt, 0));
      } else {
        set(~last_tag_byte, 0);
      }
      if ticks < 9998 {
        ~ticks := ticks + 1;
        schedule(~tick, 0);
      } else {
        if ticks < 9999 {
          ~ticks := ticks + 1;
        } else {
          ()
        }
      }
    }
  }
  ```
- **Compilation & Slab-Pool Warmup-vs-Steady-State Trace**:
  1. Because `--threads` is omitted (`threads == 1`), `emit-c` emits **zero** `pthread` headers or symbols and compiles cleanly under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` (no `-pthread`).
  2. **Step `0` (`(0, 0)`)**: `boot` schedules `tick` (`0` word-slab allocations).
  3. **Step `1` (`(1, 0)`, warmup)**: `alloc_buf(0)` misses Class `0` (`4` words, `pool_misses = 1`); `append_bytes` grows `4 -> 8` words, missing Class `1` (`pool_misses = 2`) and immediately recycling the `4`-word slab (`pool_recycled = 1`, `pool_cached_slabs = 1`); `freeze_buf` misses `node_free_head` (`node_pool_misses = 1`); end-of-tag `lam_rt_epoch_reclaim()` recycles the `8`-word slab (`pool_recycled = 2`, `pool_cached_slabs = 2`) and the `lam_frozen_node_t` (`node_cached = 1`).
  4. **Steps `2..=9999` (`9,998` steady-state ticks)**: Every `alloc_buf` hits Class `0`, every `append_bytes` hits Class `1` and recycles Class `0`, every `freeze_buf` hits `node_free_head`, and every `lam_rt_epoch_reclaim()` recycles Class `1` and `lam_frozen_node_t` — **zero libc `malloc`/`free` calls across all `9,998` steady-state tags!**
- **Expected Output**:
  - `stdout` (byte-identical to `laminar run --reactor FrameCounterDaemon --steps 10000`):
    ```text
    OK: FrameCounterDaemon completed 10000 tag step(s) through (9999, 0)
      state ticks = 9999
      last output last_tag_byte = Present(14)
      live_bufs = 0, leaked = 0
    ```
  - `stderr` with `LAMINAR_TRACE_EPOCHS=1`:
    ```text
    LAMINAR EPOCH STATS: sweeps=10000 live_slabs=0 peak_slabs=1 live_words=0 peak_words=5 live_bytes=0 peak_bytes=64 total_alloc=9999 total_freed=9999 pool_hits=19996 pool_misses=2 pool_recycled=19998 pool_cached_slabs=2
    ```
  - Final `lam_rt_release_frozen()` + `lam_rt_pool_drain()` frees both cached word slabs and the cached `lam_frozen_node_t` (`0` leaked bytes).

### POS-04: Composed `--threads 4 --slab-pool` Multi-Core Bounded-Heap Header Caching Daemon (`ParallelHeaderCache`)
- **Source (`parallel_header_cache.lam`)**:
  ```lam
  extern proc alloc_buf() -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc compact_bytes(s: !Bytes) -> !Bytes;

  requires  0 <= blocks && blocks <= 16
  decreases blocks
  ensures   len(post(b)) >= len(b)
  proc fill_blocks(b: Buf / Buf, blocks: Int) -> 1 {
    if blocks == 0 {
      ()
    } else {
      append_bytes(~b, b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
      fill_blocks(~b, blocks - 1)
    }
  }

  reactor CacheLane {
    state  cached : Int * !Bytes;
    output hdr    : !Bytes;
    logical action tick : 1 [min_delay: 1, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    cached : 1 / (Int * !Bytes),
      triggers: (startup),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      ~cached := (0, b"");
      schedule(~tick, 0);
    }

    reaction ingest priority 2 (
      state:    cached : (Int * !Bytes) / (Int * !Bytes),
      triggers: (tick),
      effects:  (hdr : OutShare(!Bytes)),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      let (n, _prev) = cached;
      let b = alloc_buf();
      append_bytes(~b, b"LAM\x01");
      fill_blocks(~b, 16);
      let big = freeze_buf(b);
      if len_bytes(big) >= 4 {
        let h = compact_bytes(slice_bytes(big, 0, 4));
        set(~hdr, h);
        if n < 1998 {
          ~cached := (n + 1, h);
          schedule(~tick, 0);
        } else {
          if n < 1999 {
            ~cached := (n + 1, h);
          } else {
            ~cached := (n, h);
          }
        }
      } else {
        ~cached := (n, b"");
      }
    }
  }

  reactor ParallelHeaderCache {
    output hdr_a : !Bytes;
    output hdr_b : !Bytes;
    child a = CacheLane;
    child b = CacheLane;
    connect a.hdr -> hdr_a;
    connect b.hdr -> hdr_b;
  }
  ```
- **Composed Concurrency + Pool Trace (`laminar emit-c parallel_header_cache.lam --reactor ParallelHeaderCache --steps 2000 --threads 4 --slab-pool --strict-i64`, `cc -std=c99 -pthread -Wall -Wextra -Werror -pedantic -O2`)**:
  1. `a.boot` and `b.boot` are carrier-changing constructive startups (`1 / (Int * !Bytes)`, executed sequentially on the coordinator at `(0, 0)`), leaving `K = 2` regular reactions (`a.ingest` and `b.ingest` at `l = 0, c = 0` and `l = 0, c = 1`, `W = 2` independent chains), so `effective_workers = min(4, 2, 2) = 2`.
  2. Each tick, both `a.ingest` and `b.ingest` run concurrently on Workers `0` and `1`, growing `b` from Class `0` (`4` words) through Class `9` (`2048` words = `16 KiB`), freezing `big` onto each worker's lock-free `ctx->frozen_head` (`owner_worker = w`), and calling `compact_bytes` (`lam_bytes_compact`) to detach a `4`-word Class `0` header (`32` bytes).
  3. At the quiescent tag barrier, the coordinator splices both frozen lists in canonical `topo_rank` order, marks `a.cached`, `b.cached`, `hdr_a`, and `hdr_b` (retaining only the two `32`-byte headers: `live_slabs = 2, live_words = 8, live_bytes = 64`), and reclaims both `16 KiB` `big` slabs and both evicted prior headers straight back into their `owner_worker`'s `ctx->pool` (rebalancing if OS scheduling swapped workers between tags).
  4. Across `2,000` superdense tags (`3,998` `big` frames + `3,998` detached headers), `live_slabs` stays `2`, `live_bytes` stays `64`, `pool_misses` freezes strictly after warmup (`<= 2 * 11 = 22` total misses vs. `> 40,000` pool hits), and `stdout` is byte-for-byte identical to `--threads 1` and `laminar run --threads 4`:
     ```text
     OK: ParallelHeaderCache completed 2000 tag step(s) through (1999, 0)
       state a.cached = (1999, b"LAM\x01")
       state b.cached = (1999, b"LAM\x01")
       last output hdr_a = Present(b"LAM\x01")
       last output hdr_b = Present(b"LAM\x01")
       live_bufs = 0, leaked = 0
     ```

---

## Negative Examples & Repair Diagnostics

### NEG-01: Invalid `--threads` / `--slab-pool` CLI Flags & `CodegenOptions` Bounds (`E-SCHED-INVALID-THREADS`, `E-CODEGEN-UNSUPPORTED`, Exit Code `2`)
- **Invalid CLI Invocations (all exit with code `2`, empty `stdout`, single-line `CLI ERROR:` on `stderr`)**:
  1. `laminar emit-c multicast_router.lam --reactor Router --threads 0`:
     ```text
     CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)
     ```
  2. `laminar emit-c multicast_router.lam --reactor Router --threads 512`:
     ```text
     CLI ERROR: invalid --threads 512 (expected positive integer in 1..=256)
     ```
  3. `laminar emit-c math.lam --entry add_one --arg 41 --threads 2`:
     ```text
     CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>
     ```
  4. `laminar emit-c multicast_router.lam --threads 2` (Library mode without `--reactor`):
     ```text
     CLI ERROR: --threads is only valid with --reactor <Name>, not library mode
     ```
  5. `laminar run multicast_router.lam --reactor Router --slab-pool`:
     ```text
     CLI ERROR: --slab-pool is only valid with laminar emit-c
     ```
- **Invalid Rust API Invocations (`emit_c_module`, returning structured `Err(Vec<Diagnostic>)`)**:
  1. `CodegenOptions::default().with_threads(0)` (or `with_threads(300)`):
     ```text
     FAIL [E-SCHED-INVALID-THREADS] <module>:1:1
       violation:  Requested parallel worker count `0` is outside the valid range `1..=256`.
       repair:     Pass a worker thread count in `1..=256` to `CodegenOptions::with_threads(n)` (use `1` for single-threaded ISO C99 with zero `pthread` symbols).
       blind_spot: Validates worker count bounds only; does not benchmark whether `n` exceeds physical CPU core count.
     ```
  2. `CodegenOptions::default().with_threads(2).with_entry_mode(EntryMode::Library)` (or `EntryMode::ReactorSteps` with `harness.parallel_plan == None`):
     ```text
     FAIL [E-CODEGEN-UNSUPPORTED] <module>:1:1
       violation:  Multi-threaded C99 `pthread` emission (`threads = 2`) requires `EntryMode::ReactorSteps` with a populated `CParallelReactorPlan`.
       repair:     (1) Pass `--reactor <Name>` (populating `ReactorHarnessSpec::parallel_plan` from `CompiledArtifact::parallel_plan`); OR (2) emit single-threaded ISO C99 with `--threads 1`.
       blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
     ```

### NEG-02: Unaudited / Non-Thread-Safe Custom `extern proc` Under `emit-c --threads 2` (`E-FFI-NOT-THREAD-SAFE`)
- **Invalid Source (`unsafe_ffi_router.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc crc32_buf(b: Buf / Buf) -> Int
    ensures 0 <= result && len(post(b)) == len(b);
  extern proc free_buf(b: Buf) -> 1;

  reactor LeftWorker {
    output digest : Int;
    reaction run stateless (
      triggers: (startup),
      effects:  (digest : OutShare(Int))
    ) -> 1 {
      let b = alloc_buf(42);
      let c = crc32_buf(~b);
      free_buf(b);
      set(~digest, c);
    }
  }

  reactor RightWorker {
    output tag : Int;
    reaction run stateless (
      triggers: (startup),
      effects:  (tag : OutShare(Int))
    ) -> 1 {
      set(~tag, 7);
    }
  }

  reactor FfiRouter {
    output digest : Int;
    output tag    : Int;
    child left  = LeftWorker;
    child right = RightWorker;
    connect left.digest -> digest;
    connect right.tag   -> tag;
  }
  ```
- **Failure Condition**: Compiled via `laminar emit-c unsafe_ffi_router.lam --reactor FfiRouter --threads 2` without declaring `crc32_buf` thread-safe in `CodegenOptions::extern_parallel_attrs` (or a `Sync` handler in `HostRegistry`). Because `Extern-Effect-Default` conservatively sets `thread_safe = false`, Stage-5.5 rejects before emitting any C99 code.
- **Expected Structured Diagnostic (exit code `1` on `stdout`, empty `stderr`)**:
  ```text
  FAIL [E-FFI-NOT-THREAD-SAFE] unsafe_ffi_router.lam:2:1
    violation:  External procedure `crc32_buf` reachable from regular reaction `left.run` is not marked POSIX-thread-safe for `--threads 2` C99 emission, so concurrent worker threads cannot invoke `lam_ext_crc32_buf` safely.
    repair:     (1) Audit `lam_ext_crc32_buf` for POSIX thread safety and register `CExternParallelAttr { thread_safe: true, .. }` (or a `Send + Sync` handler in `HostRegistry`); OR (2) emit single-threaded ISO C99 with `--threads 1`.
    blind_spot: Enforces declared thread-safety metadata statically before emitting C99; cannot audit external C implementations of `lam_ext_*` for hidden global state or data races.
  ```

### NEG-03: Causally Incomparable `EffectRoot` Foreign C Calls Under `emit-c --threads 2` (`E-FFI-PARALLEL-EFFECT-RACE`)
- **Invalid Source (`effect_race.lam`)**:
  ```lam
  extern proc record_audit_seq(seq: Int) -> Int;

  reactor WorkerA {
    state last : Int = 0;
    reaction run priority 1 (
      state:    last : Int / Int,
      triggers: (startup)
    ) -> 1 {
      ~last := record_audit_seq(10);
    }
  }

  reactor WorkerB {
    state last : Int = 0;
    reaction run priority 1 (
      state:    last : Int / Int,
      triggers: (startup)
    ) -> 1 {
      ~last := record_audit_seq(20);
    }
  }

  reactor RacyPair {
    child a = WorkerA;
    child b = WorkerB;
  }
  ```
- **Failure Condition**: `record_audit_seq` is marked `CExternParallelAttr { thread_safe: true, purity: CExternPurity::EffectRoot }` (mutex-safe in C, yet still stateful/order-sensitive!). Because `a.run` (`topo_rank = 0, l = 0, c = 0`) and `b.run` (`topo_rank = 1, l = 0, c = 1`) are causally incomparable (`0 ∉ transitive_ancestors[1]`), concurrent execution could race `record_audit_seq(10)` vs. `record_audit_seq(20)` and diverge from `--threads 1`.
- **Expected Structured Diagnostic (exit code `1` on `stdout`, empty `stderr`)**:
  ```text
  FAIL [E-FFI-PARALLEL-EFFECT-RACE] effect_race.lam:1:1
    violation:  Causally incomparable regular reactions `a.run` (calling `EffectRoot` extern `record_audit_seq`) and `b.run` (calling `EffectRoot` extern `record_audit_seq`) can execute concurrently under `--threads 2`, risking nondeterministic host-effect ordering and `1`-vs-`N` trace divergence.
    repair:     (1) If `record_audit_seq` is deterministic and side-effect-free, classify it explicitly as `CExternPurity::Pure` or `CExternPurity::PureObserver` (`HostPurity::Pure` / `PureObserver`); (2) introduce a causal port or intra-reactor priority dependency ordering `a.run` and `b.run` in `γ_N(RacyPair)`; OR (3) emit single-threaded ISO C99 with `--threads 1`.
    blind_spot: Prevents concurrent races among `EffectRoot` externs statically; relies on embedder honesty when classifying a linked C function `lam_ext_*` as `Pure` or `PureObserver`.
  ```

### NEG-04: Deterministic Parallel Trap Ordering (`earliest_fault_rank` via `jmp_buf`) & Oversized/Full-Bucket Pool Fallback
- **Case A — Faster Higher-Rank Trap vs. Slower Lower-Rank Trap (`parallel_trap_order.lam`, default `AllowMathematical`, `--threads 2`)**:
  - `first.run` (`topo_rank = 0, l = 0, c = 0`) performs a bounded loop followed by `9223372036854775807 + 1` (checked signed `overflow`, trapping at `t = 50µs` on Worker 0).
  - `second.run` (`topo_rank = 1, l = 0, c = 1`) executes `10 / 0` immediately (checked `div_by_zero`, trapping at `t = 2µs` on Worker 1 — **before** Worker 0 finishes!).
  - **Runtime Resolution**:
    1. At `t = 2µs`, Worker 1 catches `div_by_zero` via `longjmp(ctx->trap_jmp, 1)` (printing **nothing** to `stderr`!), records `outcomes[1].faulted = true`, lowers `earliest_fault_rank = 1`, and suppresses any unstarted `rank > 1`.
    2. Because `0 < earliest_fault_rank = 1`, Worker 0 is **not** cancelled; at `t = 50µs`, Worker 0 catches `overflow` via `longjmp(ctx->trap_jmp, 1)`, records `outcomes[0].faulted = true`, and lowers `earliest_fault_rank = 0`.
    3. At the quiescent barrier, the coordinator joins workers, prints **`outcomes[0].trap_msg`** verbatim on `stderr`, releases all frozen slabs and pools (`0` leaks), and exits with code `1` — **100% identical to `--threads 1`**:
       ```text
       LAMINAR RUNTIME TRAP [overflow]: integer overflow in `add_int` inside `react_first_run`
       ```
  - **Re-Entrant Epoch Trap Inside Parallel Worker**: Similarly, if a thread-safe foreign C callback `lam_ext_bad` invokes `lam_rt_epoch_reclaim()` while running on a worker thread, `lam_rt_step_depth == 1` triggers `lam_trap_epoch_reentrant()`, which unwinds via `ctx->trap_jmp` and exits deterministically at the barrier with:
    ```text
    LAMINAR RUNTIME TRAP [epoch_reentrant]: `lam_rt_epoch_reclaim` called while a reactor step is active (depth=1); reclaim only at quiescent tag boundaries
    ```
  - **Repair**: Compile with `--strict-i64` to catch signed overflow statically via `E-VERIFY-INT-OVERFLOW` before codegen (and `E-VERIFY-DIV-BY-ZERO` for `10 / 0`), and never call `lam_rt_epoch_*` inside `lam_ext_*` callbacks.
- **Case B — Oversized Slab (`> 4096` Words) or Bucket Overflow (`> 64` Slabs/Class) Under `--slab-pool`**:
  - A daemon allocating `8192`-word (`64 KiB`) frames on every tick exceeds `LAM_SLAB_MAX_WORDS = 4096`, so `lam_slab_class_for_words(8192) == -1` falls back safely to libc `malloc`/`free` (zero trap, zero memory leak), observable in `LAMINAR_TRACE_EPOCHS=1` as monotonically growing `pool_misses` (`pool_hits = 0`, `pool_cached_slabs = 0`) instead of bounded constant `pool_misses`.
  - **Repair**: Split streaming payloads into `<= 4096`-word (`<= 32 KiB`) chunks or detach retained headers via `compact_bytes` so working sets stay within pooled classes `0..=10` and `<= 64` simultaneous cached slabs per class.

---

## Open Questions & Blind Spots

- **Open Question OQ-017-1 (Dedicated `OverflowSafeSet` on `parallel_plan.lpvm`)**:
  Under `--threads >= 2`, `Parallel-OverflowSafe-Reset` (§1.2) passes an empty `OverflowSafeSet` when emitting `parallel_plan.lpvm` so post-DCE coordinates from `step_tag_<root>` can never misalign with pre-DCE `react_*` bodies. While `lam_*_i64_checked` preserves exact semantics and `--strict-i64` totality, adding a lightweight `OverflowSafeSet` projection on `parallel_plan.lpvm` in `crates/laminar-pipeline/` (outside `C-053`/`C-055`'s `owns` footprint) would recover branch-free `uint64_t` fast paths inside parallel C99 reactions as well.
- **Open Question OQ-017-2 (Exact Predecessor-Count Fallback for Folded `W > 64` C99 Graphs)**:
  Continuing `OQ-013-3`, per-level modulo-64 bucket refcounts (`pending_counts[level][chain_id % 64]`) are unconditionally race-free and deadlock-free for any `W > 64` (`POS-02`), but unrelated chains `c₁ ≡ c₂ (mod 64)` can serialize conservatively across adjacent Kahn levels. An optional static CSR `remaining_preds[rank]` fallback when `W > 64` would recover 100% exact DAG concurrency at `O(|E_γ|)` static table cost.
- **Open Question OQ-017-3 (Configurable Slab-Pool Caps, Boot Pre-Warming, and `List`/`Zip`/`ActQ` Node Pools)**:
  Horizon 7 locks fixed power-of-two constants (`LAM_SLAB_MIN_WORDS = 4`, `LAM_SLAB_MAX_WORDS = 4096`, `LAM_SLAB_CLASS_MAX_CACHED = 64`, `LAM_SLAB_NODE_MAX_CACHED = 256`) covering linear `Buf` and `!Bytes` word slabs plus `lam_frozen_node_t` metadata headers. Hard-real-time targets with heavy dynamic `List(A)`, `Zip(A)`, or queued `lam_actq_node_*_t` churn—or tighter RAM budgets—could later add CLI-configurable pool caps, boot-time pre-warming, and typed node free-lists without changing `LAMINAR_TRACE_EPOCHS` or linear ownership semantics.
- **Open Question OQ-017-4 (Multi-Threaded `EntryMode::Library` Context Handle & Non-POSIX C11/Win32 Targets)**:
  Horizon 7 targets POSIX.1-2008 `<pthread.h>` for standalone `EntryMode::ReactorSteps --threads <N>` while keeping `EntryMode::Library` single-threaded (`threads == 1`, zero `pthread` symbols). Future embedded/Windows ports can introduce a C11 `<threads.h>` or Win32 threading shim and an explicit `lam_rt_ctx_t *` library handle for concurrent multi-instance library embeddings.
- **Blind Spots**:
  1. **External C99 `lam_ext_*` Thread-Safety & Purity Honesty**: Static `E-FFI-NOT-THREAD-SAFE` and `E-FFI-PARALLEL-EFFECT-RACE` checks validate declared `CExternParallelAttr` / `HostRegistry` metadata; `laminar-codegen` cannot inspect linked external C `.c`/`.o` implementations of `lam_ext_*` for hidden `static` globals, `errno`/locale races, or nondeterministic OS syscalls (`time`, `rand`, thread IDs).
  2. **Asynchronous Signals & Direct C Aborts Bypass `jmp_buf`**: `ctx->trap_jmp` deterministically orders all Laminar runtime traps (`lam_trap_*`), but cannot intercept `abort()`, `_exit()`, or hardware signals (`SIGSEGV`, `SIGBUS`) raised inside buggy external C `lam_ext_*` code.
  3. **Unwound Stack Temporaries on Fatal Worker Trap**: When `longjmp(ctx->trap_jmp, 1)` unwinds a faulting worker reaction right before process `exit(1)`, any intermediate `lam_frozen_node_t` slabs are cleanly spliced and freed, whereas a local `lam_buf_t` or `lam_list_*` still live solely in an unwound C stack frame is reclaimed by OS process exit rather than individual `free()` calls.
  4. **Pool Coverage Boundaries**: `--slab-pool` eliminates steady-state `malloc`/`free` churn for `Buf` and `!Bytes` slabs in `4..=4096` words (up to `64` cached per class) and `lam_frozen_node_t` headers (up to `256` cached), but oversized slabs (`> 32 KiB`), bursts exceeding `64` slabs per class, `List(A)`/`Zip(A)` cons/zipper cells, and `lam_actq_node_*_t` queue nodes still invoke libc `malloc`/`free`.
  5. **Wall-Clock Speedup & Real-Time WCET**: Stratified `pthread` execution guarantees race-freedom and `1`-vs-`N` result determinism, not wall-clock speedup on tiny sub-microsecond reactions (where `pthread_mutex`/`pthread_cond` wakeup dominates reaction work) or hardware worst-case execution time (WCET) bounds.
