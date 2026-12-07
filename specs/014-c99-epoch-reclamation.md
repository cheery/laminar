# Specification 014: Tag-Epoch `!Bytes` Slab Reclamation and Persistent Retention for C99 Reactors

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`, `DEC-008`), `docs/roadmap.md` (Bridge 2), and `specs/012-c99-codegen.md` establish Laminar's zero-GC, zero-refcount ISO C99 backend (`crates/laminar-codegen/`). Across all linear capabilities (`Buf`, `List(A)`, `Zip(A)`, `Handle`, `ClosedReceipt`), factored complementary guard trees (`T02`) and Stage-5 syntactic single-consumption (`TV-4`) already guarantee destructive in-place mutation and immediate `free()` upon consumption (`lam_free_buf`, `lam_checksum_and_free`, `unpack_cons`, `unpack_zhere`, `unpack_znext`).

However, `specs/012-c99-codegen.md` §2.3 left one critical gap for long-running native daemons (**`OQ-012-2`**):

1. **Unbounded `freeze_buf` Slab Accumulation**: Because unrestricted `!Bytes` (`PlainType::Shared(PlainType::Resource("Bytes"))`) admits silent contraction (`OutShare(!Bytes)` `1`-to-`N` multicast) and silent scope-exit weakening (`0` explicit drop goals in `LPVM_L`), every non-empty `lam_freeze_buf(b)` currently links `b.data` onto the process-global singly-linked list `lam_rt_frozen_head` until `lam_rt_release_frozen()` runs at process teardown. A native C99 reactor daemon that constructs ephemeral `!Bytes` frames each superdense tag therefore leaks memory monotonically ($O(\text{steps})$).
2. **Composite Root Retention & Sub-Slice Sharing**: Simply flushing `lam_rt_frozen_head` at every tag boundary would cause immediate use-after-free whenever a dynamic `!Bytes` slab—or a non-empty sub-slice carved by `slice_bytes` (`specs/009-bytes-slicing.md`)—persists in a reactor `state` slot (directly or nested inside `Tensor`, `Sum`, `List`, or `Zip`), sits inside a pending superdense event-queue (`Q_E`) payload, or is retained as the harness's final root output for post-loop printing. Conversely, static `const_bytes` literals (`lam_k_bytes_<id>`) and empty `NULL`-backed slices (`lam_bytes_empty()`) must **never** be passed to `free()`.
3. **Sub-Slice Parent Pinning (`OQ-009-2`) & Bounded-Memory Observability**: Retaining a tiny sub-slice of a large dynamic frame pins its parent backing slab until detached, and long-running C99 oracle tests (`C-039`, `C-040`) need deterministic live/peak slab and byte counters without disturbing `EntryMode::ReactorSteps`'s byte-for-byte `stdout` equivalence against `laminar run`.

This specification (card `C-036`, implemented in `C-039` and CLI-verified in `C-040`) discharges **`OQ-012-2`** and delineates the exact boundary with **`OQ-009-2`** across five seams:

1. **Zero-GC, Zero-Refcount Preservation on All Linear Types** (`Buf`, `List`, `Zip`, `Handle`, `ClosedReceipt`) paired with an `O(1)` slab back-pointer on `lam_bytes_t` that remains 100% ISO C99 source-compatible with existing `EntryMode::Library` callers.
2. **Deterministic Tag-Epoch `!Bytes` Slab Reclamation (`lam_rt_epoch_begin`, `lam_mark_<slug>`, `lam_rt_epoch_reclaim`)** across both `EntryMode::ReactorSteps` and `EntryMode::Library`, including structural root marking over nested `Tensor`/`Sum`/`List`/`Zip` values, pending `Q_E` queues, retained last root outputs, and sub-slices, plus an `O(1)` re-entrancy guard (`LAMINAR RUNTIME TRAP [epoch_reentrant]`).
3. **Bounded Long-Running Heap Trace Counters (`lam_rt_epoch_stats_t`, `lam_rt_get_epoch_stats`, `LAMINAR_TRACE_EPOCHS`)** preserving exact `stdout` parity while enabling multi-thousand-step bounded-memory assertions under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`.
4. **Explicit `OQ-009-2` Compaction Contract & Strict `C-039` Footprint Boundary** separating `crates/laminar-codegen/` work (`lam_bytes_compact` runtime helper + `.lam` `detach_slice` idiom) from a deferred multi-crate `compact_bytes` built-in primitive.
5. **Worked `POS-01`..`POS-04` and `NEG-01`..`NEG-04` Examples** with concrete repair diagnostics and ISO C99 safety invariants (zero UB, zero dangling pointers, zero double-free, zero diagnostic code collisions with `specs/001-flow-to-lpvm.md`–`specs/012-c99-codegen.md` or Horizon-5 parallel-scheduler diagnostics).

---

## Formalism & Design

### 1. Ownership Partition: Zero Linear GC/Refcounting vs. Tag-Epoch `!Bytes` Slabs

Laminar maintains a strict static partition between linear capabilities (`¬Unrestricted(A)`) and unrestricted byte slices (`!Bytes`) across every C99 translation unit emitted by `crates/laminar-codegen/`:

| Value Category | C99 Representation (`crates/laminar-codegen/src/`) | Allocation / Mutation | Reclamation Mechanism | Refcount / GC Header |
| :--- | :--- | :--- | :--- | :--- |
| Linear `Buf` | `lam_buf_t` (`{ int64_t *data; int64_t len; int64_t cap; uint64_t id; }`) | `lam_alloc_buf_*`, in-place `lam_buf_reserve` / `lam_set_buf` (`T02`) | Immediate `free(b.data)` on `lam_free_buf` / `lam_checksum_and_free`, or `O(1)` ownership transfer to `lam_freeze_buf` | **None (`0` bytes)** |
| Linear `List(A)` | `lam_list_<slug>_t` (`lam_list_<slug>_node_t *`) | `lam_pack_cons_<slug>` | Immediate `free(xs)` on `unpack_cons` (`O(1)`) | **None (`0` bytes)** |
| Linear `Zip(A)` | `lam_zip_<slug>_t` (`lam_zip_<slug>_node_t *`) | `lam_pack_zhere_<slug>` / `lam_pack_znext_<slug>` | Immediate `free(z)` on `unpack_zhere` / `unpack_znext` (`O(1)`) | **None (`0` bytes)** |
| Linear `Handle` / `ClosedReceipt` | `lam_handle_t` / `lam_receipt_t` | Stack/register POD value tokens | Immediate consumption (`lam_close_handle_*`) | **None (`0` bytes)** |
| `!Bytes` static literal (`const_bytes`) | `lam_bytes_t` with `.data = lam_k_bytes_<id>, .slab = NULL` | File-scope `static const int64_t[]` (`0` `malloc`s) | Static storage duration; **never `free()`d** | **None (`.slab == NULL`)** |
| `!Bytes` empty slice (`b""`, `n == 0`, empty `freeze_buf`) | `lam_bytes_empty()` (`.data = NULL, .offset = 0, .len = 0, .slab = NULL`) | `0` `malloc`s (`lam_freeze_buf` frees `b.data` immediately when `b.len == 0`) | Nothing to reclaim; **never `free()`d** | **None (`.slab == NULL`)** |
| `!Bytes` host-borrowed slice (`EntryMode::Library`) | `lam_bytes_from_static(ptr, len)` (`.slab = NULL`) | Caller-managed static/external buffer | Host-managed; **never `free()`d** by Laminar | **None (`.slab == NULL`)** |
| `!Bytes` dynamic frozen slab (`freeze_buf` with `len > 0`, `lam_bytes_compact`) | `lam_bytes_t` with `.data = node->data, .slab = node` | `O(1)` transfer of `b.data` onto `lam_rt_frozen_head` (`lam_frozen_node_t`) | Deterministic tag-boundary mark-epoch sweep (`lam_rt_epoch_reclaim`) + teardown (`lam_rt_release_frozen`) | **Zero refcounts** (`uint64_t mark_epoch` on slab header only) |

**Backwards-Compatible Rust API Seam (`DEC-007`)**: `CodegenOptions`, `EntryMode`, `CodegenExtern`, `CInitVal`, and `ReactorHarnessSpec` in `crates/laminar-codegen/src/lib.rs` retain their **exact existing public struct fields** (zero new required fields on `CodegenOptions`), because `crates/laminar-cli/src/lib.rs` constructs `CodegenOptions { overflow_safe, entry_mode }` directly. All epoch-reclamation codegen changes live strictly inside `crates/laminar-codegen/`.

---

### 2. C99 Slab Header, `lam_bytes_t` Layout, and ISO C99 Strict Conformance

#### 2.1 Type Definitions (`crates/laminar-codegen/src/prelude.rs`)
Define `lam_frozen_node_t` **before** `lam_bytes_t` so `lam_bytes_t` can embed a direct `O(1)` slab back-pointer without extra indirection, hash tables, or pointer-to-integer casts:

```c
typedef struct lam_frozen_node {
    int64_t *data;
    size_t word_len;          /* logical length in int64_t words (>= 1) */
    size_t cap_words;         /* allocated capacity in int64_t words (>= word_len) */
    uint64_t mark_epoch;      /* == lam_rt_epoch_stats.current_epoch iff rooted in active sweep */
    struct lam_frozen_node *next;
} lam_frozen_node_t;

typedef struct {
    const int64_t *data;      /* NULL (empty), lam_k_bytes_<id>, host buffer, or slab->data */
    int64_t offset;           /* slice start offset in int64_t words (>= 0) */
    int64_t len;              /* logical slice length in int64_t words (>= 0) */
    lam_frozen_node_t *slab;  /* NULL iff static / empty / host-borrowed; non-NULL iff dynamic slab */
} lam_bytes_t;
```

**Five Structural & ISO C99 Conformance Invariants**:

1. **Designated-Initializer Backwards Compatibility (ISO C99 §6.7.8¶19/¶21)**: Placing `lam_frozen_node_t *slab` as the trailing fourth field guarantees that existing `EntryMode::Library` C99 host code writing `(lam_bytes_t){ .data = raw, .offset = 0, .len = 2 }` (as in `crates/laminar-codegen/tests/codegen_oracle.rs` and `crates/laminar-cli/tests/cli_e2e.rs`) compiles with **zero warnings** under `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` and zero-initializes `.slab = NULL` automatically.
2. **Canonical Empty Representation**: `lam_bytes_empty()` always returns `(lam_bytes_t){ .data = NULL, .offset = 0, .len = 0, .slab = NULL }`. Every primitive reading `lam_bytes_t` guards `s.len > 0` before computing `&s.data[s.offset]` or calling `memcpy`/`memcmp` (preventing ISO C99 §7.21.1¶2 `NULL`-pointer UB).
3. **Static Literal Representation (`crates/laminar-codegen/src/emit.rs`)**: `BytesLiteralPool::expr_for` emits `(lam_bytes_t){ .data = lam_k_bytes_<id>, .offset = 0, .len = INT64_C(<k>), .slab = NULL }` for non-empty `b"..."` literals and `lam_bytes_empty()` for `b""`. `lam_bytes_from_static(const int64_t *data, int64_t len)` provides the same `.slab = NULL` constructor for `EntryMode::Library` host buffers.
4. **Zero-Copy `lam_freeze_buf` Transfer & Cumulative Counter Parity**:
   - `lam_freeze_buf(lam_buf_t b)` always decrements `lam_rt_live_bufs` (if `> 0`) and increments `lam_rt_frozen_bufs += 1` (preserving exact differential `frozen_bufs` parity with `crates/laminar-lpvm/` `ExecTrace::frozen_bufs`).
   - If `b.len <= 0`, `lam_freeze_buf` immediately executes `free(b.data)` and returns `lam_bytes_empty()` (`0` slabs allocated, `0` live words/bytes).
   - If `b.len > 0`, `lam_freeze_buf` allocates one `lam_frozen_node_t` (`word_len = (size_t)b.len`, `cap_words = (b.cap >= b.len) ? (size_t)b.cap : (size_t)b.len`, `mark_epoch = 0`), prepends it to `lam_rt_frozen_head`, updates `lam_rt_epoch_stats` live/peak/total counters, and returns `(lam_bytes_t){ .data = b.data, .offset = 0, .len = b.len, .slab = node }` with **zero payload word copying**.
   - Note: `cap_words * sizeof(int64_t)` cannot overflow `size_t` because `lam_alloc_buf_from_words` and `lam_buf_reserve` enforce `(uint64_t)cap <= SIZE_MAX / sizeof(int64_t)` prior to allocation.
5. **Flat `O(1)` Sub-Slice Slab Propagation (`lam_slice_bytes`)**:
   - After overflow-free bounds checks (`0 <= off`, `0 <= n`, `off <= s.len`, `n <= s.len - off`):
     - If `n == 0`, return `lam_bytes_empty()` (dropping `.slab` to `NULL` immediately so empty sub-slices pin **zero** parent heap memory, matching `BytesView::empty()` in `specs/009-bytes-slicing.md` §1.2).
     - If `n > 0`, return `(lam_bytes_t){ .data = s.data, .offset = s.offset + off, .len = n, .slab = s.slab }`.
   - Arbitrarily deep sub-slicing chains (`slice_bytes(slice_bytes(s, off1, n1), off2, n2)`) retain the exact parent `s.slab` pointer in `O(1)` time and `O(1)` space, and `lam_eq_bytes(a, b)` continues to compare logical contents (`a.len == b.len` and `memcmp` on `&data[offset]`), ignoring `.slab` so static literals and dynamic slices with equal contents compare equal.

---

### 3. Deterministic Tag-Epoch Mark-Sweep Protocol

#### 3.1 Runtime State, Re-Entrancy Guard, and Epoch Primitives (`prelude.rs`)

```c
typedef struct {
    size_t live_slabs;           /* dynamic slabs currently on `lam_rt_frozen_head` */
    size_t peak_live_slabs;      /* high-water mark of `live_slabs` */
    size_t live_words;           /* sum of `word_len` across currently live slabs */
    size_t peak_live_words;      /* high-water mark of `live_words` */
    size_t live_bytes;           /* sum of `cap_words * sizeof(int64_t)` across currently live slabs */
    size_t peak_live_bytes;      /* high-water mark of `live_bytes` */
    uint64_t total_slabs_alloc;  /* cumulative dynamic slabs created (`freeze_buf(len>0)` + `lam_bytes_compact`) */
    uint64_t total_slabs_freed;  /* cumulative slabs freed (`lam_rt_epoch_reclaim` + `lam_rt_release_frozen`) */
    uint64_t epoch_sweeps;       /* cumulative `lam_rt_epoch_reclaim` invocations */
    uint64_t current_epoch;      /* current monotonic epoch stamp */
} lam_rt_epoch_stats_t;

static size_t lam_rt_step_depth = 0;
static bool lam_rt_epoch_marking = false;
static lam_rt_epoch_stats_t lam_rt_epoch_stats = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
```

The runtime prelude exposes six `static inline` epoch operations alongside the stats-consistent `lam_rt_release_frozen()`:

```c
static inline void lam_rt_release_frozen(void) {
    lam_frozen_node_t *cur = lam_rt_frozen_head;
    while (cur != NULL) {
        lam_frozen_node_t *next = cur->next;
        size_t alloc_bytes = cur->cap_words * sizeof(int64_t);
        if (lam_rt_epoch_stats.live_slabs > 0) {
            lam_rt_epoch_stats.live_slabs -= 1;
        }
        lam_rt_epoch_stats.live_words =
            (lam_rt_epoch_stats.live_words >= cur->word_len)
                ? (lam_rt_epoch_stats.live_words - cur->word_len)
                : 0;
        lam_rt_epoch_stats.live_bytes =
            (lam_rt_epoch_stats.live_bytes >= alloc_bytes)
                ? (lam_rt_epoch_stats.live_bytes - alloc_bytes)
                : 0;
        lam_rt_epoch_stats.total_slabs_freed += 1;
        free(cur->data);
        free(cur);
        cur = next;
    }
    lam_rt_frozen_head = NULL;
    lam_rt_epoch_marking = false;
}

static inline void lam_trap_epoch_reentrant(void) {
    fprintf(
        stderr,
        "LAMINAR RUNTIME TRAP [epoch_reentrant]: `lam_rt_epoch_reclaim` called while a reactor step is active (depth=%zu); reclaim only at quiescent tag boundaries\n",
        lam_rt_step_depth
    );
    lam_rt_step_depth = 0;
    lam_rt_release_frozen();
    exit(1);
}

static inline void lam_rt_epoch_pin_begin(void) {
    lam_rt_step_depth += 1;
}

static inline void lam_rt_epoch_pin_end(void) {
    if (lam_rt_step_depth > 0) {
        lam_rt_step_depth -= 1;
    }
}

static inline uint64_t lam_rt_epoch_begin(void) {
    if (lam_rt_step_depth > 0) {
        lam_trap_epoch_reentrant();
    }
    if (lam_rt_epoch_stats.current_epoch == UINT64_MAX) {
        lam_frozen_node_t *cur = lam_rt_frozen_head;
        while (cur != NULL) {
            cur->mark_epoch = 0;
            cur = cur->next;
        }
        lam_rt_epoch_stats.current_epoch = 1;
    } else {
        lam_rt_epoch_stats.current_epoch += 1;
    }
    lam_rt_epoch_marking = true;
    return lam_rt_epoch_stats.current_epoch;
}

static inline void lam_rt_mark_bytes(lam_bytes_t s) {
    if (lam_rt_step_depth > 0) {
        lam_trap_epoch_reentrant();
    }
    if (!lam_rt_epoch_marking) {
        (void)lam_rt_epoch_begin();
    }
    if (s.slab != NULL && s.len > 0) {
        s.slab->mark_epoch = lam_rt_epoch_stats.current_epoch;
    }
}

static inline size_t lam_rt_epoch_reclaim(void) {
    if (lam_rt_step_depth > 0) {
        lam_trap_epoch_reentrant();
    }
    if (!lam_rt_epoch_marking) {
        (void)lam_rt_epoch_begin();
    }
    uint64_t epoch = lam_rt_epoch_stats.current_epoch;
    size_t freed = 0;
    lam_frozen_node_t **link = &lam_rt_frozen_head;
    while (*link != NULL) {
        lam_frozen_node_t *node = *link;
        if (node->mark_epoch == epoch) {
            link = &node->next;
        } else {
            *link = node->next;
            size_t alloc_bytes = node->cap_words * sizeof(int64_t);
            if (lam_rt_epoch_stats.live_slabs > 0) {
                lam_rt_epoch_stats.live_slabs -= 1;
            }
            lam_rt_epoch_stats.live_words =
                (lam_rt_epoch_stats.live_words >= node->word_len)
                    ? (lam_rt_epoch_stats.live_words - node->word_len)
                    : 0;
            lam_rt_epoch_stats.live_bytes =
                (lam_rt_epoch_stats.live_bytes >= alloc_bytes)
                    ? (lam_rt_epoch_stats.live_bytes - alloc_bytes)
                    : 0;
            lam_rt_epoch_stats.total_slabs_freed += 1;
            free(node->data);
            free(node);
            freed += 1;
        }
    }
    lam_rt_epoch_stats.epoch_sweeps += 1;
    lam_rt_epoch_marking = false;
    return freed;
}

static inline lam_rt_epoch_stats_t lam_rt_get_epoch_stats(void) {
    return lam_rt_epoch_stats;
}
```

**Epoch State-Machine Properties**:
- **Zero-Root Stateless Fast Call**: In `EntryMode::Library`, a stateless C driver with no surviving `!Bytes` roots may call `lam_rt_epoch_reclaim()` directly; because `lam_rt_epoch_marking == false`, it automatically advances `current_epoch` via `lam_rt_epoch_begin()` and sweeps every dynamic slab on `lam_rt_frozen_head`.
- **64-Bit Wraparound Totality**: If `current_epoch == UINT64_MAX`, `lam_rt_epoch_begin()` clears all surviving `cur->mark_epoch = 0` and resets `current_epoch = 1`, guaranteeing that no stale slab stamp can ever accidentally collide with a fresh epoch.
- **Re-Entrancy Trap (`lam_rt_step_depth > 0`)**: Any foreign C `lam_ext_*` callback attempting to invoke `lam_rt_epoch_begin()`, `lam_rt_mark_bytes()`, or `lam_rt_epoch_reclaim()` while `step_tag_<root>` or a `startup` lifecycle procedure is active (`lam_rt_step_depth > 0`) aborts deterministically via `lam_trap_epoch_reentrant()` (`exit(1)`) **before** any in-flight stack slab can be freed (`NEG-03`). Meanwhile, process-exit traps (`lam_trap_oom`, `lam_trap_overflow`, etc.) continue calling `lam_rt_release_frozen()` unconditionally right before `exit(1)`.

#### 3.2 Type-Directed Root Marking (`crates/laminar-codegen/src/types.rs`)

Add two pure helpers to `crates/laminar-codegen/src/types.rs`:

1. **Static Reachability Predicate `type_contains_bytes(ty: &PlainType) -> bool`**:
   ```text
   type_contains_bytes(Int | Bool | Buf | Handle | Receipt | Unit | Empty | Fn) = false
   type_contains_bytes(!Bytes)                                                  = true
   type_contains_bytes(Tensor(A, B))                                            = type_contains_bytes(A) ∨ type_contains_bytes(B)
   type_contains_bytes(Sum(BothUnit))                                           = false
   type_contains_bytes(Sum(LeftUnit(B)))                                        = type_contains_bytes(B)
   type_contains_bytes(Sum(RightUnit(A)))                                       = type_contains_bytes(A)
   type_contains_bytes(Sum(General(A, B)))                                      = type_contains_bytes(A) ∨ type_contains_bytes(B)
   type_contains_bytes(List(E))                                                 = type_contains_bytes(E)
   type_contains_bytes(Zip(E))                                                  = type_contains_bytes(E)
   ```
2. **Generated `static inline void lam_mark_<slug>(<cty> v)` (`TypeRegistry::emit_mark_helpers`)**:
   Emitted in topological post-order immediately after `TypeRegistry::emit_typedefs` across **all three** `EntryMode`s (`Library`, `ProcEntry`, `ReactorSteps`) so `EntryMode::Library` C hosts receive the exact same composite root markers as `EntryMode::ReactorSteps` (unused `static inline` functions trigger zero warnings under `-Wall -Wextra -Werror -pedantic`).

| `CTypeKind` | `type_contains_bytes(ty)` | Generated `lam_mark_<slug>(<cty> v)` Body | Time / C Stack |
| :--- | :--- | :--- | :--- |
| `Int`, `Bool`, `Buf`, `Handle`, `Receipt` | `false` | `(void)v;` | `O(1)` / `O(1)` |
| `Bytes` | `true` | `lam_rt_mark_bytes(v);` | `O(1)` / `O(1)` |
| `Tensor(A, B)` | `false` / `true` | If `false`: `(void)v;`. If `true`: emit `lam_mark_<A>(v.fst);` iff `contains(A)` and `lam_mark_<B>(v.snd);` iff `contains(B)`. | `O(\|v\|)` / `O(type depth)` |
| `Sum(BothUnit)` | `false` | `(void)v;` | `O(1)` / `O(1)` |
| `Sum(LeftUnit(B))` | `false` / `true` | If `false`: `(void)v;`. If `true`: `if (v.tag != INT64_C(0)) { lam_mark_<B>(v.inr); }` | `O(\|v\|)` / `O(type depth)` |
| `Sum(RightUnit(A))` | `false` / `true` | If `false`: `(void)v;`. If `true`: `if (v.tag == INT64_C(0)) { lam_mark_<A>(v.inl); }` | `O(\|v\|)` / `O(type depth)` |
| `Sum(General(A, B))` | `false` / `true` | If `false`: `(void)v;`. If `true`: branch on `v.tag == INT64_C(0)` and call `lam_mark_<A>(v.u.inl)` (if `contains(A)`) or `lam_mark_<B>(v.u.inr)` (if `contains(B)`). | `O(\|v\|)` / `O(type depth)` |
| `List(E)` | `false` / `true` | If `false`: `(void)v;` (**zero list traversal on `List(Buf)` / `List(Int)`**). If `true`: iterative `for (lam_list_<E>_t cur = v; cur != NULL; cur = cur->tail) { lam_mark_<E>(cur->head); }` | `O(len)` / **`O(1)`** |
| `Zip(E)` | `false` / `true` | If `false`: `(void)v;` (**zero zipper traversal on `Zip(Buf)`**). If `true`: iterative `lam_zip_<E>_t cur = v; while (cur != NULL) { if (cur->tag == INT64_C(0)) { lam_mark_List_<E>(cur->u.tail); break; } lam_mark_<E>(cur->u.next.head); cur = cur->u.next.rest; }` | `O(depth + len)` / **`O(1)`** |

**C99 Safety Properties of `lam_mark_<slug>`**:
- **Zero Inactive-Union Reads (ISO C99 §6.5.2.3)**: `Sum(General(A, B))` checks `v.tag == INT64_C(0)` before accessing `v.u.inl` vs. `v.u.inr`; `Sum(LeftUnit(B))` and `Sum(RightUnit(A))` guard payload access on `v.tag`.
- **Zero Linear Mutation & `O(1)` Stack Traversal**: `lam_mark_<slug>` is strictly read-only over linear containers (`List`, `Zip`, `Tensor`, `Sum`), short-circuits in `O(1)` when `!type_contains_bytes(ty)`, and uses iterative `while`/`for` loops on both `List(E)` and `Zip(E)` so deep dynamic lists/zippers never overflow the C call stack during marking.

#### 3.3 `EntryMode::ReactorSteps` Root Set $\mathcal{R}_k$ & Tag-Boundary Barrier (`crates/laminar-codegen/src/harness.rs`)

For each scheduled action queue `lam_actq_<idx>_t`, `emit_reactor_action_queues` emits a matching queue root marker:

```c
static inline void lam_actq_mark_<idx>(const lam_actq_<idx>_t *q) {
    /* Emitted as `(void)q;` when `payload_ty.is_unit_erased() || !type_contains_bytes(&payload_ty)`. */
    const lam_actq_node_<idx>_t *cur = q->head;
    while (cur != NULL) {
        lam_mark_<payload_slug>(cur->payload);
        cur = cur->next;
    }
}
```

Inside `emit_reactor_steps_main`'s superdense tag loop `while (lam_steps_done < (size_t)<steps>U)`:

1. **Step Pinning**: Wrap the `if (lam_is_origin)` constructive startup block and the `step_tag_<root>(...)` invocation inside `lam_rt_epoch_pin_begin(); ... lam_rt_epoch_pin_end();`.
2. **State, Output, and `Q_E` Commit**: Update `lam_st_<idx>`, drop previous `lam_last_out_<j>` and assign the new step's `lam_last_out_<j>`, and call `lam_actq_enqueue_list_<idx>(&lam_actq_<idx>, lam_cur_tag, lam_step_out_<out_idx>)` (which frees every `ActQ` cons cell immediately and applies `Defer` / `Drop` / `Replace` spacing rules; any replaced or dropped `!Bytes` event payload leaves `lam_actq_<idx>` and is automatically collected at step 3).
3. **Tag-End Reclamation Barrier** (immediately before `lam_last_tag = lam_cur_tag; lam_has_last_tag = true; lam_steps_done += 1;`):
   ```c
   lam_rt_epoch_begin();
   /* Root Group 1: all initialized persistent reactor state slots */
   if (lam_st_init_0) { lam_mark_<slot0_slug>(lam_st_0); }
   /* ... for each idx in 0..n_state */
   /* Root Group 2: all pending superdense Q_E action-queue payloads */
   lam_actq_mark_0(&lam_actq_0);
   /* ... for each idx in 0..n_sched */
   /* Root Group 3: retained last root outputs (live until overwritten next step or printed after loop exit) */
   lam_mark_<out0_sum_slug>(lam_last_out_0);
   /* ... for each j in 0..n_out */
   (void)lam_rt_epoch_reclaim();
   ```
   - **Why Root Group 3 (`lam_last_out_<j>`) Is Essential**: `emit_reactor_steps_main` retains `lam_last_out_<j>` across iterations so post-loop formatting (`lam_fmt_<port_slug>(lam_last_out_<j>.inr)`) prints the final executed tag's root outputs—both when `lam_steps_done == steps` and when the loop exits early on quiescence (`!lam_found_next`). Omitting `lam_last_out_<j>` would cause a use-after-free when a reactor emits an ephemeral dynamic `!Bytes` output on its final tag. Because `lam_last_out_<j>` is unconditionally overwritten on the next tag step, marking it retains at most `n_out` slabs (`O(n_out) = O(1)`), never growing with `steps`.
   - **Why `if (lam_st_init_<idx>)` Is Essential**: State slots with `constructed_at_startup == true` are declared uninitialized (`<ty_c> lam_st_<idx>;`) until their `_lifecycle_startup_*` procedure runs (`lam_st_init_<idx> = true`). Guarding every `lam_mark_<slug>(lam_st_<idx>)` with `if (lam_st_init_<idx>)` prevents reading uninitialized C99 automatic storage even if a startup path did not initialize a slot.
   - **Harness Validation Hardening (`validate_reactor_harness`)**: In addition to existing checks (`E-CODEGEN-ENTRY-NOT-FOUND`, `E-CODEGEN-UNSUPPORTED` for missing state initializers or ABI mismatch), `validate_reactor_harness` verifies that every `LifecycleCallSpec::state_slot` satisfies `slot < state_slots.len()` and every `scheduled_action_indices` entry satisfies `idx < scheduled_actions.len()`, failing statically with **`E-CODEGEN-UNSUPPORTED`** on malformed harness descriptors before emitting any `lam_mark_*` or `lam_actq_mark_*` calls.

#### 3.4 Soundness & Boundedness Theorems

- **Theorem 1 (Temporal Memory Safety — Zero Dangling Pointers & Zero Double-Free)**:
  Let $\mathcal{R}_k$ be the exact surviving root set at the end of tag $k$ (`lam_st_*` where `lam_st_init_*`, all nodes of `lam_actq_*`, and `lam_last_out_*` in `ReactorSteps`; or all host-retained `!Bytes`-bearing values in `Library`).
  1. Every node on `lam_rt_frozen_head` is inserted at most once (by `lam_freeze_buf` with `b.len > 0` or `lam_bytes_compact` with `s.len > 0`) and has `node->data != NULL` uniquely owned by `node`.
  2. Every static literal (`const_bytes`), zero-length slice (`lam_bytes_empty()`), and host-borrowed buffer has `.slab == NULL`, so it is never linked onto `lam_rt_frozen_head` and never freed.
  3. By structural induction on `PlainType`, `lam_mark_<slug>` visits every active `lam_bytes_t` leaf in $\mathcal{R}_k$ without reading uninitialized slots or inactive union members. Because `lam_slice_bytes` preserves `.slab = s.slab` for all `n > 0`, marking any non-empty sub-slice stamps its parent `lam_frozen_node_t::mark_epoch = current_epoch` idempotently in `O(1)`.
  4. `lam_rt_epoch_begin()` guarantees `current_epoch` differs from every prior slab's `mark_epoch` (including across `UINT64_MAX` wraparound). Thus `lam_rt_epoch_reclaim()` frees a slab iff no root in $\mathcal{R}_k$ reaches any non-empty view of it.
  5. `lam_rt_step_depth > 0` traps any re-entrant reclaim mid-step, protecting all live C stack registers; unlinking `*link = node->next` before `free(node->data); free(node)` prevents double-free.
- **Theorem 2 (Bounded Steady-State Heap Footprint)**:
  Let $R_k$ be the number of distinct dynamic slabs reachable from $\mathcal{R}_k$ at tag $k$, and $E_k$ the number of ephemeral dynamic slabs allocated during tag $k$. Immediately after tag $k$'s `lam_rt_epoch_reclaim()`, `live_slabs == R_k`, and across any $N$-step run ($N \to \infty$), `peak_live_slabs <= max_{0 <= k < N} (R_{k-1} + E_k)`. Whenever a daemon's persistent state, queued action depth, and per-tag frame budget are bounded ($R_k \le R_{\max}$, $E_k \le E_{\max}$), `live_slabs` and `live_bytes` remain **$O(R_{\max} + E_{\max}) = O(1)$** independent of $N$.
- **Theorem 3 (Zero GC & Zero Refcounting on Linear Types)**:
  No linear type (`Buf`, `List`, `Zip`, `Handle`, `ClosedReceipt`) carries a reference count or epoch header; `lam_mark_<slug>` performs zero writes to linear objects and elides to `(void)v;` whenever `!type_contains_bytes(ty)`.

---

### 4. Bounded Heap Trace Counters & Observability API (`LAMINAR_TRACE_EPOCHS`)

#### 4.1 Conservation Laws
At every quiescent boundary, `lam_rt_epoch_stats_t` satisfies:
```text
live_slabs        == total_slabs_alloc - total_slabs_freed
live_slabs        <= peak_live_slabs
live_words        <= peak_live_words
live_bytes        <= peak_live_bytes
live_words * 8    <= live_bytes               (since cap_words >= word_len and sizeof(int64_t) == 8)
```
After final teardown (`lam_rt_release_frozen()`), **all** live counters drop strictly to zero:
```text
live_slabs == 0  ∧  live_words == 0  ∧  live_bytes == 0  ∧  total_slabs_alloc == total_slabs_freed
```

#### 4.2 Zero-Regression `stderr` Observability for `EntryMode::ReactorSteps` & `EntryMode::ProcEntry`
To keep `stdout` **byte-for-byte identical** to `laminar run` (and `stderr` empty by default so existing differential tests in `crates/laminar-codegen/tests/codegen_oracle.rs` and `crates/laminar-cli/tests/cli_e2e.rs` pass unchanged with **zero new CLI flags**), `emit_reactor_steps_main` (and `emit_proc_entry_main`) checks ISO C99 `getenv("LAMINAR_TRACE_EPOCHS")` (`<stdlib.h>` §7.20.4.5) right **before** final teardown (`lam_rt_release_frozen()`):

```c
{
    const char *lam_trace_env = getenv("LAMINAR_TRACE_EPOCHS");
    if (lam_trace_env != NULL && lam_trace_env[0] != '\0' && strcmp(lam_trace_env, "0") != 0) {
        lam_rt_epoch_stats_t lam_st_snap = lam_rt_get_epoch_stats();
        fprintf(
            stderr,
            "LAMINAR EPOCH STATS: sweeps=%" PRIu64 " live_slabs=%zu peak_slabs=%zu live_words=%zu peak_words=%zu live_bytes=%zu peak_bytes=%zu total_alloc=%" PRIu64 " total_freed=%" PRIu64 "\n",
            lam_st_snap.epoch_sweeps,
            lam_st_snap.live_slabs,
            lam_st_snap.peak_live_slabs,
            lam_st_snap.live_words,
            lam_st_snap.peak_live_words,
            lam_st_snap.live_bytes,
            lam_st_snap.peak_live_bytes,
            lam_st_snap.total_slabs_alloc,
            lam_st_snap.total_slabs_freed
        );
    }
}
```

- When `LAMINAR_TRACE_EPOCHS` is unset, empty, or `"0"`: **zero** bytes written to `stderr`; `stdout` is unchanged.
- When `LAMINAR_TRACE_EPOCHS=1`: prints the single machine-parseable `LAMINAR EPOCH STATS: ...` line on `stderr`, enabling `C-039` and `C-040` to verify `sweeps == steps_done`, bounded `live_slabs` / `peak_slabs` / `live_bytes` / `peak_bytes`, and `total_freed` conservation across multi-thousand-step native runs.
- In `EntryMode::Library`, C host code reads `lam_rt_get_epoch_stats()` directly after any step or teardown.

---

### 5. Interaction with `OQ-009-2` (`compact_bytes`) & Strict `C-039` Crate-Footprint Boundary

As documented in `specs/009-bytes-slicing.md` `OQ-009-2`, retaining a small non-empty sub-slice (`hdr = slice_bytes(big_frame, 0, 4)`) in persistent reactor `state` marks `big_frame`'s parent `lam_frozen_node_t`, pinning its entire backing `cap_words * 8` bytes until the sub-slice is overwritten or detached.

#### 5.1 C99 Runtime Helper `lam_bytes_compact` (`prelude.rs`, In-Scope for `C-039`)
`crates/laminar-codegen/src/prelude.rs` provides a pure-C99 `static inline` compaction helper for `EntryMode::Library` embedders and future built-in lowering:

```c
static inline lam_bytes_t lam_bytes_compact(lam_bytes_t s) {
    if (s.len <= 0 || s.data == NULL) {
        return lam_bytes_empty();
    }
    if (s.slab == NULL) {
        return s; /* static literal or host-borrowed buffer: 0 dynamic bytes pinned */
    }
    if (s.offset == 0 && (size_t)s.len == s.slab->cap_words) {
        return s; /* already exact-fit dynamic slab: 0 copies */
    }
    size_t word_len = (size_t)s.len;
    if (word_len > SIZE_MAX / sizeof(int64_t)) {
        lam_trap_oom("compact_bytes");
    }
    size_t alloc_bytes = word_len * sizeof(int64_t);
    int64_t *copy = (int64_t *)malloc(alloc_bytes);
    if (copy == NULL) {
        lam_trap_oom("compact_bytes");
    }
    memcpy(copy, &s.data[s.offset], alloc_bytes);
    lam_frozen_node_t *node = (lam_frozen_node_t *)malloc(sizeof(lam_frozen_node_t));
    if (node == NULL) {
        free(copy);
        lam_trap_oom("compact_bytes");
    }
    node->data = copy;
    node->word_len = word_len;
    node->cap_words = word_len;
    node->mark_epoch = 0;
    node->next = lam_rt_frozen_head;
    lam_rt_frozen_head = node;
    lam_rt_epoch_stats.live_slabs += 1;
    if (lam_rt_epoch_stats.live_slabs > lam_rt_epoch_stats.peak_live_slabs) {
        lam_rt_epoch_stats.peak_live_slabs = lam_rt_epoch_stats.live_slabs;
    }
    lam_rt_epoch_stats.live_words += word_len;
    if (lam_rt_epoch_stats.live_words > lam_rt_epoch_stats.peak_live_words) {
        lam_rt_epoch_stats.peak_live_words = lam_rt_epoch_stats.live_words;
    }
    lam_rt_epoch_stats.live_bytes += alloc_bytes;
    if (lam_rt_epoch_stats.live_bytes > lam_rt_epoch_stats.peak_live_bytes) {
        lam_rt_epoch_stats.peak_live_bytes = lam_rt_epoch_stats.live_bytes;
    }
    lam_rt_epoch_stats.total_slabs_alloc += 1;
    return (lam_bytes_t){ .data = copy, .offset = 0, .len = s.len, .slab = node };
}
```

Note that `lam_bytes_compact` does **not** modify `lam_rt_frozen_bufs` (preserving `ExecTrace::frozen_bufs` counts).

#### 5.2 Exact Work Split: `C-039` vs. `C-040` vs. Deferred Horizon-6 `compact_bytes` Built-in

To ensure `C-039` strictly respects its `owns: crates/laminar-codegen/` footprint (`BOARD.md`, `DEC-007`, gate `G04`), compaction splits cleanly into three scopes:

| Deliverable | Card & `owns` Footprint | Exact Scope |
| :--- | :--- | :--- |
| **Tag-epoch reclamation, root markers, `LAMINAR_TRACE_EPOCHS`, & `lam_bytes_compact` helper** | **`C-039`** (`crates/laminar-codegen/`) | `prelude.rs` (`lam_frozen_node_t`, `lam_bytes_t.slab`, `lam_rt_epoch_*`, `lam_rt_epoch_stats_t`, `lam_bytes_from_static`, `lam_bytes_compact`), `types.rs` (`type_contains_bytes`, `lam_mark_<slug>`), `emit.rs` (`.slab = NULL` on static literals), `harness.rs` (`lam_actq_mark_*`, tag-end reclaim barrier, `lam_rt_epoch_pin_*`, `LAMINAR_TRACE_EPOCHS`, lifecycle index validation), and multi-thousand-step C99 oracle tests in `crates/laminar-codegen/tests/codegen_oracle.rs`. `.lam` programs compact sub-slices immediately via verified `detach_slice` (`alloc_buf` + `append_bytes` + `freeze_buf`, `POS-03`). **Zero** edits outside `crates/laminar-codegen/`. |
| **CLI end-to-end bounded-heap regression tests** | **`C-040`** (`crates/laminar-cli/src/`, `crates/laminar-cli/tests/cli_e2e.rs`) | Compile multi-thousand-step `.lam` daemons via `laminar emit-c --reactor <Name> --steps <N>` -> `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` -> assert both default `stdout` parity / empty `stderr` and `LAMINAR_TRACE_EPOCHS=1` bounded `live_slabs`/`peak_slabs`/`live_bytes`. |
| **Surface `.lam` built-in `extern proc compact_bytes(s: !Bytes) -> !Bytes`** | **Deferred Follow-On (Horizon 6, `OQ-009-2` / `OQ-014-1`)** | Spans 5 crates (`crates/laminar-lpvm/src/{prim,verify,eval}.rs` adding `"compact_bytes"` to `is_builtin_prim` with `E-FFI-BUILTIN-SHADOW` and `BytesView::from_vec(s.as_slice().to_vec())`; `crates/laminar-verify/src/verifier.rs` classifying `PrimEffectClass::Pure` with `ensures len(out_0) == len(s_0) ∧ 0 <= len(out_0)`; `crates/laminar-codegen/src/emit.rs` lowering `"compact_bytes"` directly to `lam_bytes_compact(s)`). **Explicitly out of scope for `C-039`**. |

---

### 6. Diagnostics & Runtime Trap Contract (Zero Collisions)

Specification 014 introduces **zero new CLI flags** and **zero new static `E-*` diagnostic codes**, guaranteeing zero collisions with `specs/001-flow-to-lpvm.md`–`specs/012-c99-codegen.md` or Horizon-5 parallel-scheduler diagnostics (`C-035`):

| Code / Trap | Layer | Trigger Condition | Primary Repair Guidance |
| :--- | :--- | :--- | :--- |
| **`E-CODEGEN-UNSUPPORTED`** *(existing, `specs/012-c99-codegen.md` §5.4)* | Static (`crates/laminar-codegen/`) | Shared linear `!Buf`/`!Handle`/`!List(...)` attempting to share linear capabilities; reactor state slot lacking both `initial` and `constructed_at_startup`; out-of-bounds lifecycle `state_slot` or `scheduled_action_indices` in `ReactorHarnessSpec` | Keep linear resources unshared (`Buf / Buf` lens or `freeze_buf(b) : !Bytes`); supply a constant initializer or constructive `1 / S` `startup` reaction; build `ReactorHarnessSpec` from a verified `StepTagAbi` |
| **`E-VERIFY-PRECOND-UNMET`** *(existing, `specs/003-horn-verification.md`, `specs/009-bytes-slicing.md`)* | Static (`crates/laminar-verify/`) | Unguarded `slice_bytes` call inside a `.lam` compaction/routing helper violating `0 <= off`, `0 <= n`, or `off + n <= len(s)` | Guard `slice_bytes` behind `if off + n <= len_bytes(s)` or strengthen the `requires` precondition |
| **`LAMINAR RUNTIME TRAP [epoch_reentrant]`** *(new C99 runtime trap, `exit(1)`)* | Dynamic (`prelude.rs`) | Foreign C `lam_ext_*` callback (or host code between `lam_rt_epoch_pin_begin`/`end`) invokes `lam_rt_epoch_begin`, `lam_rt_mark_bytes`, or `lam_rt_epoch_reclaim` while `lam_rt_step_depth > 0` | Remove epoch reclamation calls from `lam_ext_*` callbacks; invoke `lam_rt_epoch_begin` / `lam_mark_*` / `lam_rt_epoch_reclaim` strictly after `step_tag_<root>` returns (`lam_rt_step_depth == 0`) |

---

## Positive Examples

### POS-01: Ephemeral `freeze_buf` Daemon Over `10,000` Superdense Tags (`FrameCounterDaemon`)
- **File (`frame_counter_daemon.lam`)**:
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
- **Tag-Epoch Allocation & Reclamation Trace (`--steps 10000 --strict-i64`)**:
  1. Stage-4 `Oct_≠` proves `len(pkt) == 5` (`alloc_buf` `1` + `b"LAM\x01"` `4`), discharging `slice_bytes(pkt, 1, 4)` (`Case 1`), `get_byte(pkt, 0)`, and `ticks + 1 <= 9999 <= INT64_MAX` (`OverflowSafeSet` fast path).
  2. Step `0` (`(0, 0)`): `boot` schedules `tick` with `min_delay: 1` (`d_eff = 1 + 0 = 1`) at `(1, 0)`; `0` dynamic slabs allocated; `lam_rt_epoch_reclaim()` performs sweep `#1` (`freed = 0`).
  3. Each tick step `k ∈ 1..=9999` (`9,999` ticks): `alloc_buf(ticks)` starts with `cap = 4, len = 1`; `append_bytes(~b, b"LAM\x01")` doubles capacity to `cap = 8` (`64` bytes, `len = 5`); `freeze_buf(b)` links `1` slab (`word_len = 5, cap_words = 8, 64` bytes). Neither `lam_st_0` (`int64_t`), `lam_actq_0` (`1`), nor `lam_last_out_0` (`1 + Int`) contains `!Bytes` (`type_contains_bytes == false`, so all root markers compile to no-ops!). At tag end, `lam_rt_epoch_reclaim()` immediately frees that `1` slab.
- **Compiled Binary Output (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`, exit code `0`)**:
  - Default run (`stdout` byte-for-byte identical to `laminar run --reactor FrameCounterDaemon --steps 10000`, `stderr` empty):
    ```text
    OK: FrameCounterDaemon completed 10000 tag step(s) through (9999, 0)
      state ticks = 9999
      last output last_tag_byte = Present(14)
      live_bufs = 0, leaked = 0
    ```
    *(Note: `9998 & 0xFF == 14`, since `get_byte(pkt, 0)` reads the `ticks` value `9998` stored on the 9,999th tick at tag `(9999, 0)` before incrementing `ticks` to `9999`.)*
  - With `LAMINAR_TRACE_EPOCHS=1` (`stderr`):
    ```text
    LAMINAR EPOCH STATS: sweeps=10000 live_slabs=0 peak_slabs=1 live_words=0 peak_words=5 live_bytes=0 peak_bytes=64 total_alloc=9999 total_freed=9999
    ```
  - Under the pre-`C-039` backend (`specs/012-c99-codegen.md`), this loop retained `9,999` slabs (`639,936` bytes); under `lam_rt_epoch_reclaim`, steady-state heap stays strictly `0` slabs (`peak = 1` slab, `64` bytes).

### POS-02: Persistent Nested Composite State (`Int * (!Bytes * !Bytes)`), Queued `Q_E` `!Bytes` Payloads, Sub-Slices, and Static/Empty Views (`PipelineRelay`)
- **File (`pipeline_relay.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  reactor PipelineRelay {
    state cached : Int * (!Bytes * !Bytes);
    output out_hdr : !Bytes;
    logical action pipe : !Bytes [min_delay: 1, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    cached : 1 / (Int * (!Bytes * !Bytes)),
      triggers: (startup),
      actions:  (pipe : ActCap(!Bytes))
    ) -> 1 {
      ~cached := (0, (b"", b""));
      let b0 = alloc_buf(65);
      append_bytes(~b0, b"HDR0PAY");
      let f0 = freeze_buf(b0);
      schedule(~pipe, 0, f0);
    }

    reaction relay priority 2 (
      state:    cached : (Int * (!Bytes * !Bytes)) / (Int * (!Bytes * !Bytes)),
      triggers: (pkt : pipe),
      effects:  (out_hdr : OutShare(!Bytes)),
      actions:  (pipe : ActCap(!Bytes))
    ) -> 1 {
      let (step_cnt, _old_pair) = cached;
      if len_bytes(pkt) >= 8 {
        let hdr = slice_bytes(pkt, 0, 4);
        let tail = slice_bytes(pkt, 4, 4);
        let nil = slice_bytes(pkt, 0, 0);
        let _ = eq_bytes(nil, b"");
        set(~out_hdr, hdr);
        let e = alloc_buf(1);
        append_bytes(~e, b"TMP");
        let tmp = freeze_buf(e);
        let _ = len_bytes(tmp);
        if step_cnt < 4998 {
          ~cached := (step_cnt + 1, (hdr, tail));
          let next_b = alloc_buf(get_byte(hdr, 0));
          append_bytes(~next_b, b"HDR1PAY");
          let next_pkt = freeze_buf(next_b);
          schedule(~pipe, 0, next_pkt);
        } else {
          if step_cnt < 4999 {
            ~cached := (step_cnt + 1, (hdr, tail));
          } else {
            ~cached := (step_cnt, (hdr, tail));
          }
        }
      } else {
        ~cached := (step_cnt, (b"", b""));
      }
    }
  }
  ```
- **Generated Root Markers & Exact Multi-Step Retention Trace (`--steps 5000 --strict-i64`)**:
  1. `TypeRegistry::emit_mark_helpers` emits:
     ```c
     static inline void lam_mark_Bytes(lam_bytes_t v) {
         lam_rt_mark_bytes(v);
     }
     static inline void lam_mark_Tensor_Bytes_Bytes(lam_ty_Tensor_Bytes_Bytes_t v) {
         lam_mark_Bytes(v.fst);
         lam_mark_Bytes(v.snd);
     }
     static inline void lam_mark_Tensor_Int_Tensor_Bytes_Bytes(lam_ty_Tensor_Int_Tensor_Bytes_Bytes_t v) {
         lam_mark_Tensor_Bytes_Bytes(v.snd);
     }
     static inline void lam_mark_Sum_1_Bytes(lam_ty_Sum_1_Bytes_t v) {
         if (v.tag != INT64_C(0)) {
             lam_mark_Bytes(v.inr);
         }
     }
     ```
     and `emit_reactor_action_queues` emits `lam_actq_mark_0(&lam_actq_0)` walking `cur->payload` via `lam_mark_Bytes`.
  2. **Step `0` (`(0, 0)`)**: `boot` initializes `lam_st_0 = (0, (b"", b""))` (`.slab = NULL`, `lam_st_init_0 = true`) and enqueues `f0` (**Slab #1**: `8` words, `cap = 8`, `64` bytes) into `lam_actq_0`. End-of-tag reclaim marks Slab #1 via `lam_actq_mark_0` (`live_slabs = 1, live_bytes = 64`).
  3. **Step `1` (`(1, 0)`)**: `relay` pops Slab #1, stores two sub-slices `(hdr, tail)` sharing `.slab = Slab #1` inside `lam_st_0.snd` and `Present(hdr)` in `lam_last_out_0`, creates & drops ephemeral `tmp` (**Slab #E1**: `4` words, `cap = 4`, `32` bytes), and enqueues `next_pkt` (**Slab #2**: `8` words, `cap = 8`, `64` bytes) into `lam_actq_0`. End-of-tag reclaim stamps Slab #1 idempotently three times (`cached.snd.fst`, `cached.snd.snd`, `lam_last_out_0.inr`), stamps Slab #2 (`lam_actq_0`), and frees Slab #E1 (`live_slabs = 2, peak_slabs = 3`).
  4. **Steps `2..=4998` (steady state)**: Every step allocates `tmp` (`32` bytes) and `next_pkt` (`64` bytes) while overwriting `cached` and `lam_last_out_0`, hitting mid-step peak `4` slabs (`8 + 8 + 4 + 8 = 28` words, `224` bytes) and immediately reclaiming **both** the evicted prior state slab and the ephemeral `tmp` slab at tag end (`live_slabs = 2` [1 in `state` + 1 in `Q_E`], `live_words = 16`, `live_bytes = 128`).
  5. **Step `4999` (`(4999, 0)`, quiescent drain)**: `step_cnt == 4998` takes the `else` arm, allocating only ephemeral `tmp` (`32` bytes) without scheduling another event; end-of-tag reclaim frees both `Slab #4998` and `tmp`, leaving `live_slabs = 1` (`Slab #4999`, `8` words, `64` bytes) so post-loop `stdout` prints `state cached = (4999, (b"AHDR", b"1PAY"))` and `last output out_hdr = Present(b"AHDR")` with zero use-after-free:
     ```text
     LAMINAR EPOCH STATS: sweeps=5000 live_slabs=1 peak_slabs=4 live_words=8 peak_words=28 live_bytes=64 peak_bytes=224 total_alloc=9998 total_freed=9997
     ```
     Final `lam_rt_release_frozen()` then frees Slab #4999 (`total_freed = 9998 == total_alloc`, `live_slabs = 0`).

### POS-03: Parent-Slab Compaction (`OQ-009-2`) via Verified `detach_slice` & `lam_bytes_compact`
- **File (`header_cache.lam`)**:
  ```lam
  extern proc alloc_buf() -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires  0 <= rem
  decreases rem
  ensures   len(post(b)) >= len(b)
  proc fill_words(b: Buf / Buf, rem: Int) -> 1 {
    if rem == 0 {
      ()
    } else {
      append_int(~b, rem);
      fill_words(~b, rem - 1)
    }
  }

  ensures len(result) == len(s)
  proc detach_slice(s: !Bytes) -> !Bytes {
    let b = alloc_buf();
    append_bytes(~b, s);
    freeze_buf(b)
  }

  reactor HeaderCache {
    state cached : Int * !Bytes;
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
      actions:  (tick : ActCap(1))
    ) -> 1 {
      let (n, _prev) = cached;
      let b = alloc_buf();
      fill_words(~b, 1024);
      let big = freeze_buf(b);
      if len_bytes(big) >= 4 {
        let hdr = slice_bytes(big, 0, 4);
        let compact = detach_slice(hdr);
        if n < 998 {
          ~cached := (n + 1, compact);
          schedule(~tick, 0);
        } else {
          if n < 999 {
            ~cached := (n + 1, compact);
          } else {
            ~cached := (n, compact);
          }
        }
      } else {
        ~cached := (n, b"");
      }
    }
  }
  ```
- **Verification & Compaction Trace (`--steps 1000 --strict-i64`)**:
  1. `Oct_≠` verifies `fill_words` (`decreases rem`), discharges `slice_bytes(big, 0, 4)` inside `if len_bytes(big) >= 4`, proves `detach_slice`'s `ensures len(result) == len(s)` (`len(b_0) == 0`, `len(b_1) == len(s)`, `len(out_0) == len(s)`), and proves `n + 1 <= 999 <= INT64_MAX` (`--strict-i64`).
  2. Each tick allocates `big` (`1024` words, `cap = 1024`, `8192` bytes) and `detach_slice(hdr)` (`4` words, `cap = 4`, `32` bytes), storing the detached 4-word slab in `cached.snd` (`state cached = (999, !bytes[1024, 1023, 1022, 1021])`) and dropping `big` and `hdr`.
  3. At tag end, `lam_rt_epoch_reclaim()` retains **only** the detached `32`-byte slab and immediately frees the `8192`-byte `big` slab (and the prior tick's `32`-byte slab):
     ```text
     LAMINAR EPOCH STATS: sweeps=1000 live_slabs=1 peak_slabs=3 live_words=4 peak_words=1032 live_bytes=32 peak_bytes=8256 total_alloc=1998 total_freed=1997
     ```
     *(Without `detach_slice`, steady-state `live_bytes` remains pinned at `8192` bytes—a **256×** reduction. In `EntryMode::Library`, C host code calling `lam_bytes_compact(hdr)` achieves exact-fit compaction even for 1–3 word slices without `alloc_buf`'s 4-word minimum and returns static `.slab == NULL` or already-exact-fit slabs in `O(1)` with `0` copies.)*

### POS-04: `EntryMode::Library` C99 Host Mixing Zero-Refcount Linear `Buf` and Persistent `Tensor(Int, !Bytes)` State
- **Laminar Library (`mixed_daemon.lam`, compiled via `laminar emit-c mixed_daemon.lam --strict-i64`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc checksum_and_free(b: Buf) -> Int;

  requires 0 <= seq && seq <= 1000000
  proc step_mixed(st: Int * !Bytes, work: Buf, seq: Int) -> Int * !Bytes {
    let (acc, _prev) = st;
    let sum = checksum_and_free(work);
    let b = alloc_buf(seq);
    append_bytes(~b, b"OK!");
    let next_tag = freeze_buf(b);
    let b_tmp = alloc_buf(0);
    append_bytes(~b_tmp, b"EPHEMERAL");
    let _ephem = freeze_buf(b_tmp);
    if 0 <= acc {
      if acc <= 1000000 {
        if 0 <= sum {
          if sum <= 1000 {
            (acc + sum, next_tag)
          } else {
            (acc, next_tag)
          }
        } else {
          (acc, next_tag)
        }
      } else {
        (acc, next_tag)
      }
    } else {
      (acc, next_tag)
    }
  }
  ```
- **C99 Host Driver (`host_daemon.c`, linked with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`)**:
  ```c
  int main(void) {
      static const int64_t seed_words[2] = { 79, 75 };
      lam_ty_Tensor_Int_Bytes_t st = {
          .fst = INT64_C(0),
          .snd = lam_bytes_from_static(seed_words, INT64_C(2))
      };
      for (int64_t i = 0; i < INT64_C(10000); i++) {
          lam_buf_t work = lam_alloc_buf_seed(INT64_C(1));
          lam_rt_epoch_pin_begin();
          st = lam_p_step_mixed(st, work, i);
          lam_rt_epoch_pin_end();
          /* Linear `work` was freed immediately inside `lam_checksum_and_free` (`lam_rt_live_bufs == 0`). */
          lam_rt_epoch_begin();
          lam_mark_Tensor_Int_Bytes(st);
          (void)lam_rt_epoch_reclaim();
          lam_rt_epoch_stats_t snap = lam_rt_get_epoch_stats();
          if (lam_rt_live_bufs != 0 || snap.live_slabs != 1 || snap.peak_live_slabs > 3) {
              return 2;
          }
      }
      lam_rt_release_frozen();
      lam_rt_epoch_stats_t done = lam_rt_get_epoch_stats();
      return (st.fst == INT64_C(10000) && done.live_slabs == 0 &&
              done.total_slabs_alloc == UINT64_C(20000) &&
              done.total_slabs_freed == UINT64_C(20000)) ? 0 : 3;
  }
  ```
- **Key Properties Verified**:
  1. `lam_buf_t work` never touches `lam_rt_frozen_head` or `lam_mark_*` (`lam_mark_Buf` elides to `(void)v;`); it is freed deterministically inside `lam_checksum_and_free` with zero refcounting.
  2. `lam_mark_Tensor_Int_Bytes(st)` skips `st.fst` (`Int`) and stamps `st.snd.slab` in `O(1)`.
  3. Across `10,000` steps (`20,000` dynamic `freeze_buf` slabs), `live_slabs` stays `1`, `peak_live_slabs == 3` (previous `st.snd` + new `next_tag` + ephemeral `_ephem`), `seed_words` (`.slab == NULL`) is never freed, and final teardown reaches `live_slabs == 0 && total_slabs_alloc == total_slabs_freed == 20000`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Attempting to Share Linear `!Buf` to Opt Into `!Bytes` Epoch Reclamation (`E-CODEGEN-UNSUPPORTED`)
- **Invalid Input**: A raw `LpvmModule` or `CodegenExtern` attempts to store `PlainType::Shared(PlainType::Resource("Buf"))` (`!Buf`) in a reactor state slot or procedure parameter so mutable linear buffers could be silently contracted and swept by `lam_rt_epoch_reclaim`.
- **Expected Static Rejection (`emit_c_module`, exit code `1`)**:
  ```text
  FAIL [E-CODEGEN-UNSUPPORTED] shared_buf.lam:1:1
    violation:  Reactor `BadDaemon` state `cached` uses shared linear type `!Buf` (`!Buf`), which would require shared reference counting on a linear capability.
    repair:     (1) Keep linear `Buf` unshared via a borrow lens `Buf / Buf`; OR (2) freeze mutable `Buf` values into unrestricted `!Bytes` via `freeze_buf`
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
  ```
  *(Enforces Theorem 3 mechanically before any C99 code is emitted: linear capabilities `Buf`, `List`, `Zip`, `Handle`, and `ClosedReceipt` can never enter the `!Bytes` epoch slab list.)*

### NEG-02: Uninitialized Non-Startup Composite `!Bytes` State or Out-of-Bounds Lifecycle Slot (`E-CODEGEN-UNSUPPORTED`)
- **Invalid Input A**: A `ReactorHarnessSpec` declares `ReactorStateSlotSpec { qualified_name: "BadState.cached", ty: Tensor(!Bytes, !Bytes), initial: None, constructed_at_startup: false }`. Because `Tensor(!Bytes, !Bytes)` has no scalar default initializer and is not `constructed_at_startup`, emitting `lam_mark_Tensor_Bytes_Bytes(lam_st_0)` at tag end would dereference an uninitialized C99 `lam_frozen_node_t *` pointer (UB).
- **Expected Static Rejection A (`validate_reactor_harness`, exit code `1`)**:
  ```text
  FAIL [E-CODEGEN-UNSUPPORTED] bad_state.lam:1:1
    violation:  Reactor `BadState` state `BadState.cached` of type `!Bytes ⊗ !Bytes` has no initial value and is not constructed at `startup`.
    repair:     (1) Provide an initial literal value in `ReactorStateSlotSpec::initial`; OR (2) initialize linear state inside a constructive `1 / S` `startup` reaction
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
  ```
- **Invalid Input B**: A hand-constructed `ReactorHarnessSpec` specifies `LifecycleCallSpec { state_slot: Some(3), .. }` when `state_slots.len() == 1` (or `scheduled_action_indices: vec![2]` when `scheduled_actions.len() == 1`). `validate_reactor_harness` rejects it statically with **`E-CODEGEN-UNSUPPORTED`** rather than emitting out-of-bounds `lam_st_3` / `lam_actq_2` references or panicking.

### NEG-03: Re-Entrant `lam_rt_epoch_reclaim()` Inside a Foreign `lam_ext_*` Callback (`LAMINAR RUNTIME TRAP [epoch_reentrant]`)
- **Invalid C Host Callback Linked Against a Verified `.lam` Reactor**:
  ```c
  /* BUGGY C HOST CALLBACK called from inside `step_tag_StreamWorker`: */
  int64_t lam_ext_emit_metric(lam_bytes_t frame) {
      int64_t n = frame.len;
      /* ILLEGAL: frees slabs still referenced by active C stack registers in `step_tag_StreamWorker`! */
      (void)lam_rt_epoch_reclaim();
      return n;
  }
  ```
- **Deterministic Runtime Rejection (`exit code 1`, zero use-after-free)**:
  Because `EntryMode::ReactorSteps` executes `lam_rt_epoch_pin_begin()` before calling `lam_p_step_tag_StreamWorker`, `lam_rt_step_depth == 1` when `lam_ext_emit_metric` runs. `lam_rt_epoch_reclaim()` detects `lam_rt_step_depth > 0` **before** unlinking or freeing any slab and aborts deterministically on `stderr`:
  ```text
  LAMINAR RUNTIME TRAP [epoch_reentrant]: `lam_rt_epoch_reclaim` called while a reactor step is active (depth=1); reclaim only at quiescent tag boundaries
  ```
- **Concrete Repair**: Remove `lam_rt_epoch_reclaim()` (and `lam_rt_epoch_begin()` / `lam_rt_mark_bytes()`) from `lam_ext_emit_metric`; let the reactor harness (or the `EntryMode::Library` outer loop after `lam_rt_epoch_pin_end()`) reclaim slabs strictly at quiescent tag boundaries.

### NEG-04: Uncompacted Sub-Slice Pinning (`OQ-009-2`) & `EntryMode::Library` Omitted Root Marker Hazard
- **Case A — Uncompacted Sub-Slice Pinning in Persistent State (Detected via `LAMINAR_TRACE_EPOCHS=1`)**:
  In `HeaderCache` (`POS-03`), replacing `let compact = detach_slice(hdr);` with `let compact = hdr;` compiles and is temporally memory-safe (zero UAF), **but** `hdr.slab` points to the `1024`-word (`8192`-byte) parent slab of `big`, violating a bounded-memory assertion `live_bytes <= 256`:
  ```text
  LAMINAR EPOCH STATS: sweeps=1000 live_slabs=1 peak_slabs=2 live_words=1024 peak_words=2048 live_bytes=8192 peak_bytes=16384 total_alloc=999 total_freed=998
  ```
  - **Repair**: Detach retained sub-slices before storing them in persistent reactor `state` or long-lived `Q_E` queues via `.lam` `detach_slice(hdr)` (`alloc_buf` + `append_bytes` + `freeze_buf`, proven `len(result) == len(hdr)` in `Oct_≠`), or via `lam_bytes_compact(hdr)` in `EntryMode::Library` C host code.
  - **Related Static Verification Guard (`E-VERIFY-PRECOND-UNMET`)**: If a developer instead attempts to slice without proving bounds (e.g., `slice_bytes(big, 0, n)` without `0 <= n && n <= len(big)`), Stage-4 `Oct_≠` statically rejects the program before codegen with:
    ```text
    FAIL [E-VERIFY-PRECOND-UNMET] bad_compact.lam:4:1
      violation:  Primitive `slice_bytes(big_0, 0, n_0 ; out_0 : !Bytes)` violates precondition `n_0 <= len(big_0)` under entry witness `n_0 = 1, len(big_0) = 0`.
      repair:     (1) Strengthen the contract with `requires 0 <= n && n <= len(big)`; OR (2) guard `slice_bytes` behind `if 0 <= n && n <= len_bytes(big)`
      blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
    ```
- **Case B — `EntryMode::Library` Host Omitting `lam_mark_<slug>` Before `lam_rt_epoch_reclaim()`**:
  In `POS-04`'s `host_daemon.c`, calling `lam_rt_epoch_reclaim()` directly without first calling `lam_rt_epoch_begin(); lam_mark_Tensor_Int_Bytes(st);` treats the root set as empty (`Ø`), freeing `st.snd.slab` while `st` is still held by the C host (`live_slabs == 0` prematurely) and causing a dangling pointer if `st.snd` is read on the next iteration.
  - **Repair**: Always bracket stateful `EntryMode::Library` steps with `lam_rt_epoch_pin_begin()` / `lam_rt_epoch_pin_end()`, then run the explicit 3-step boundary sequence `lam_rt_epoch_begin(); lam_mark_<state_slug>(st); /* mark all other surviving host roots */ (void)lam_rt_epoch_reclaim();` before advancing to the next iteration.

---

## Open Questions & Blind Spots

- **Open Question OQ-014-1 (Multi-Crate `.lam` Built-in `compact_bytes`, Discharging `OQ-009-2` Ergonomically)**:
  In Horizon 5 (`C-039`), `.lam` programs can already detach small slices via the verified 3-line helper `detach_slice` (`POS-03`), while `EntryMode::Library` hosts have `lam_bytes_compact(s)` in `prelude.rs`. Promoting `extern proc compact_bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`, `PrimEffectClass::Pure`, `E-FFI-BUILTIN-SHADOW`, zero-copy fast path for static/exact-fit slices) to a first-class `.lam` built-in spans `crates/laminar-{lpvm,verify,codegen,syntax,pipeline}` and is cleanly deferred to a dedicated Horizon-6 card so `C-039` stays strictly within `owns: crates/laminar-codegen/`.
- **Open Question OQ-014-2 (Thread-Local / Sharded Epoch Slab Lists for Future Multi-Core C99 Reactors)**:
  `lam_rt_frozen_head`, `lam_rt_epoch_stats`, `lam_rt_step_depth`, and `lam_rt_epoch_marking` are non-atomic file-scope `static` variables matching Horizon 5's single-threaded ISO C99 reactor harness (`EntryMode::ReactorSteps`). When Horizon 6 mirrors the 64-bit `i_anc` parallel reactor scheduler (`docs/roadmap.md` Bridge 1 follow-on) onto POSIX/C11 worker thread pools in `crates/laminar-codegen/`, each worker thread should append to a thread-local frozen slab list spliced into `lam_rt_frozen_head` at the quiescent tag barrier before `lam_rt_epoch_reclaim()` runs.
- **Open Question OQ-014-3 (Deterministic Slab Pool / Free-List Recycling for Hard Real-Time Targets)**:
  `lam_rt_epoch_reclaim()` returns unreachable dynamic slabs directly to libc `free()`. Hard-real-time embedded targets requiring zero post-boot allocator jitter can layer a fixed-size slab free-list beneath `lam_alloc_buf_*` / `lam_rt_epoch_reclaim` without changing the epoch mark-sweep semantics or `lam_rt_epoch_stats_t` contract.
- **Blind Spots**:
  1. **Unverified C Host Code in `EntryMode::Library`**: While `EntryMode::ReactorSteps` synthesizes the complete root-marking sequence automatically from `ReactorHarnessSpec` (Theorem 1), an external C99 host linking `EntryMode::Library` code lies outside Laminar's static checker; omitting a live `!Bytes` root before `lam_rt_epoch_reclaim()`, calling `free(s.data)` directly, or forging a non-`NULL` `.slab` pointer causes C undefined behavior.
  2. **Intra-Tag Peak Memory**: Reclamation runs strictly at quiescent tag boundaries (never mid-reaction). A single tag step that allocates $K$ ephemeral `freeze_buf` slabs within one reaction temporarily peaks at $K$ live slabs (`peak_live_slabs`) until `step_tag_<root>` returns and `lam_rt_epoch_reclaim()` sweeps them.
  3. **Uncompacted Sub-Slice Parent Pinning (`OQ-009-2`)**: `lam_rt_epoch_reclaim()` intentionally retains an entire backing slab whenever any non-empty sub-slice (`len > 0`) remains reachable; preventing memory amplification requires explicit compaction (`detach_slice` / `lam_bytes_compact`) at state-storage boundaries.
  4. **Single-Threaded C99 Runtime Globals**: Current `lam_rt_*` globals are not thread-safe for concurrent C threads calling `EntryMode::Library` functions without external locking (`OQ-014-2`).
  5. **Allocator Metadata & Fragmentation Accounting**: `lam_rt_epoch_stats_t::live_bytes` tracks exact heap payload bytes (`sum(cap_words * sizeof(int64_t))`), excluding per-slab `sizeof(lam_frozen_node_t)` metadata nodes and OS/libc `malloc` allocator overhead or heap fragmentation.
