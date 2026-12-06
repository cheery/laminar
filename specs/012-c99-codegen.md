# Specification 012: Zero-GC, In-Place ISO C99 Backend Lowering from Verified `LPVM_L`

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`, `DEC-008`), `specs/001-flow-to-lpvm.md`, `specs/004-surface-and-pipeline.md`, and `specs/009-bytes-slicing.md` establish Laminar's end-to-end compilation pipeline from `.lam` source (`λ_F⁰` flow lenses and `Reactor⁰` superdense topologies) through `Oct_≠` relational Horn verification and 2-phase neededness DCE (`Stage 4`) into post-optimization translation-validated `LPVM_L` (`Stage 5`). Up through Horizon 3 (`C-000`–`C-029`), however, Stage 6 executes verified `LPVM_L` exclusively via the `crates/laminar-lpvm/` tree-walking interpreter (`eval_proc` and `ReactorSim`).

Executing `LPVM_L` only inside a Rust interpreter leaves three central systems claims unexercised on native machine code:

1. **Zero-GC, Zero-Refcount Linear Capabilities (`T02`, `T05`)**: In `specs/001-flow-to-lpvm.md` §2.2, factored `switch_cmp` complementary guard trees (`T02`, zero backtracking) and syntactic single-consumption (`TV-4`, `uses(v, π) == 1` for all `¬Unrestricted(A)`) mathematically imply that every linear `Buf`, `List(A)`, `Zip(A)`, `Handle`, and `ClosedReceipt` has unique ownership at every runtime program point. Lowering directly to strictly conforming ISO C99 (`cc -std=c99 -Wall -Wextra -Werror`) must turn `append_int`, `set_buf`, and `append_bytes` into destructive in-place mutations (`realloc` / direct array writes) and turn `free_buf`, `checksum_and_free`, `unpack_cons`, `unpack_zhere`, and `unpack_znext` into immediate `free()` calls with **zero** garbage collection, **zero** reference counts on linear types, and **zero** copy-on-write cloning.
2. **Bridging Mathematical `ℤ` Proofs to UB-Free Fixed-Width `int64_t` Arithmetic (`OQ-003-2`)**: In ISO C99 (§6.5¶5, §6.5.5¶6), signed 64-bit integer overflow on `+`, `-`, `*`, unary `-`, and `INT64_MIN / -1` (or `INT64_MIN % -1`) is undefined behavior. Paired with `specs/011-fixed-width-overflow.md` (`C-030`), C99 lowering must consume the post-DCE `OverflowSafeSet` (`BTreeSet<GoalCoord>`) so `Oct_≠`-proven arithmetic lowers to zero-branch `uint64_t` wrap-casts and direct `/` / `%` instructions, while unproven arithmetic in default `AllowMathematical` mode calls deterministic `lam_*_i64_checked` trap helpers that abort cleanly with `exit(1)` rather than triggering C99 undefined behavior.
3. **Standalone Multi-Output Procedure & Superdense Reactor Binaries**: Compiling `.lam` libraries, standalone `--entry <proc>` binaries, and `--reactor <Name> [--steps <N>]` superdense simulations to self-contained C99 enables differential execution and leak-freedom auditing against `crates/laminar-lpvm/` and `crates/laminar-cli/`.

This specification (card `C-031`) defines:

1. **Isolated Pure-`std` Backend Crate Architecture (`laminar-codegen`)** depending solely on `crates/laminar-core/` (`DEC-007`), sharing `GoalCoord = (String, Vec<bool>, usize)` seamlessly with `C-030` / `C-032`.
2. **ISO C99 Data Representations & Deterministic Memory Lifecycle** covering scalars (`int64_t`, `bool`), unboxed `A * B` tuples, 4-case unit-erased `A + B` tagged sums, destructive in-place `lam_buf_t`, leak-free zero-copy `lam_bytes_t` (`slice_bytes`, `eq_bytes`, `freeze_buf`), uniquely owned `List(A)` and `Zip(A)` heap cells, and `Handle`/`ClosedReceipt` tokens with `ExecTrace`-matching allocation/free counters.
3. **Procedure ABI, Factored Guard-Tree Lowering, and `O(1)`-Stack Self-Tail-Call Loops** (`lam_p_<slug>`, `0`/`1`/`>= 2` output conventions, lexical `if`/`else` scoping, and `while (1)` tail-call lowering).
4. **`OverflowSafeSet`-Guided Fast-Path vs. Checked `i64` Arithmetic** (`lam_{add,sub,mul,neg,div,mod}_i64_checked`).
5. **Foreign `extern proc` C99 Prototypes, Standalone `main()` Harnesses (`EntryMode`), `laminar emit-c` CLI Protocol, and `E-CODEGEN-*` Diagnostics**.

---

## Formalism & Design

### 1. Crate Architecture, Pipeline Seam, and `CodegenOptions` (`DEC-007`)

#### 1.1 Dual-Backend Stage-6 Pipeline
`laminar-codegen` consumes the **post-DCE, Stage-5 translation-validated `LpvmModule`** alongside erased external procedure signatures and Stage-4's post-DCE `OverflowSafeSet`:

```text
  [Stages 1–3: Lex/Parse, Link, FlowCheck, ReactorVerify, LowerToLpvm]
         │
         ▼
  [Stage 4:   HornVerify (Oct_≠) & 2-Phase Neededness DCE]  (C-030 / C-032)
         │    • OverflowPolicy::AllowMathematical (default) | StrictI64 (--strict-i64)
         │    • Computes post-DCE `overflow_safe: BTreeSet<GoalCoord>`
         │    • Erases proven `assert_cmp` goals and dead observers/parameters
         ▼
  [Stage 5:   TranslationValidateLpvm (laminar_lpvm::verify_module)]
         │    • Enforces TV-1..TV-4 (`uses(v, π) == 1` on all linear registers)
         ├──────────────────────────────────────┐
         ▼                                      ▼
  [Stage 6A: `crates/laminar-lpvm/`]     [Stage 6B: `laminar-codegen`]
    Tree-walking reference oracle          Pure-`std` `#![forbid(unsafe_code)]` ISO C99 emitter
    (`laminar run`)                        (`laminar emit-c` -> `cc -std=c99 -Wall -Wextra -Werror`)
```

To preserve parallel wave disjointness in Wave 13 (`C-032` editing `crates/laminar-verify/` and `crates/laminar-pipeline/` concurrently with `C-033` scaffolding `laminar-codegen`), `laminar-codegen` declares **only `laminar-core` in `[dependencies]`** (`#![forbid(unsafe_code)]`, `#![deny(missing_debug_implementations)]`), using `crates/laminar-lpvm/` in `[dev-dependencies]` as the differential execution oracle:

```text
crates/laminar-codegen/
  Cargo.toml          # [dependencies]: laminar-core only; [dev-dependencies]: laminar-lpvm
  src/
    lib.rs            # Public API (`GoalCoord`, `CodegenOptions`, `EntryMode`, `emit_c_module`)
    mangle.rs         # Injective ISO C99 §7.1.3-safe identifier & composite-type mangling
    types.rs          # Topological `PlainType` -> C99 `typedef` emitter (`Tensor`, `Sum`, `List`, `Zip`)
    prelude.rs        # Self-contained `static inline` C99 runtime helpers & checked `i64` ops
    emit.rs           # Guard-tree, `OverflowSafeSet` arithmetic, multi-output ABI & `while (1)` TCO
    harness.rs        # `EntryMode::ProcEntry` and `EntryMode::ReactorSteps` standalone `main()` drivers
```

#### 1.2 Rust API Surface & Shared `GoalCoord` Seam
Both Specification 011 (`C-030` / `C-032`) and `laminar-codegen` (`C-031` / `C-033`) use the transparent `std`-only coordinate alias:

```rust
use std::collections::BTreeSet;
use laminar_core::{Diagnostic, LpvmModule, PlainType, Span};

/// Post-DCE goal coordinate `(proc_name, switch_branch_path, goal_index)`:
/// - `proc_name`: `LpvmProc::name` in the post-DCE Stage-5 `LpvmModule`.
/// - `switch_branch_path`: root-to-block branch choices (`true` = `on_true`, `false` = `on_false`).
/// - `goal_index`: 0-based index into `LpvmBody::goals` at `switch_branch_path`.
pub type GoalCoord = (String, Vec<bool>, usize);

/// Set of post-DCE arithmetic goal coordinates statically proven free of signed `i64`
/// overflow (and division/modulo by zero) by Stage-4 `Oct_≠` verification.
pub type OverflowSafeSet = BTreeSet<GoalCoord>;

/// Diagnostic code emitted when an `LpvmModule`, `CodegenExtern`, or `EntryMode` uses
/// a type, primitive, or harness signature without a valid ISO C99 representation.
pub const E_CODEGEN_UNSUPPORTED: &str = "E-CODEGEN-UNSUPPORTED";

/// Diagnostic code emitted when `EntryMode::ProcEntry` or `EntryMode::ReactorSteps`
/// references an entry procedure or reactor absent from the module.
pub const E_CODEGEN_ENTRY_NOT_FOUND: &str = "E-CODEGEN-ENTRY-NOT-FOUND";

/// Erased plain-type foreign `extern proc` declaration lowered to a C99 `extern` prototype.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenExtern {
    pub name: String,
    pub inputs: Vec<PlainType>,
    pub outputs: Vec<PlainType>,
    pub span: Span,
}

/// Ground initial literal value for `EntryMode::ProcEntry` arguments and default reactor states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CInitVal {
    Int(i64),
    Bool(bool),
    Bytes(Vec<u8>),
    Buf(Vec<i64>),
    Pair(Box<CInitVal>, Box<CInitVal>),
    Inl(Option<Box<CInitVal>>),
    Inr(Option<Box<CInitVal>>),
    List(Vec<CInitVal>),
}

/// Action spacing collision policy mirrored from `Reactor⁰` for `EntryMode::ReactorSteps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CSpacingPolicy {
    Defer,
    Drop,
    Replace,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorStateSlotSpec {
    pub qualified_name: String,
    pub ty: PlainType,
    pub initial: Option<CInitVal>,
    pub constructed_at_startup: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorActionSpec {
    pub qualified_name: String,
    pub payload_ty: PlainType,
    pub min_delay: u64,
    pub min_spacing: u64,
    pub policy: CSpacingPolicy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorPortSpec {
    pub name: String,
    pub ty: PlainType,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LifecycleCallSpec {
    pub proc_name: String,
    pub state_slot: Option<usize>,
    pub takes_state_in: bool,
    pub produces_state_out: bool,
    pub source_port_types: Vec<PlainType>,
    pub multi_writer_effect_types: Vec<PlainType>,
    pub effect_out_types: Vec<(PlainType, Option<usize>)>,
    pub scheduled_action_indices: Vec<usize>,
}

/// Pure `laminar-core`-typed descriptor of `StepTagAbi` (`crates/laminar-pipeline/src/runtime.rs`)
/// driving standalone `EntryMode::ReactorSteps` C99 code generation.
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
}

/// Output translation-unit mode for `emit_c_module`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum EntryMode {
    /// Emit C99 runtime prelude, composite `typedef`s, `extern` prototypes, and all `LpvmProc`
    /// definitions without `main()`.
    #[default]
    Library,
    /// Emit library definitions plus standalone `int main(void)` invoking `entry(args...)`.
    ProcEntry {
        entry: String,
        args: Vec<CInitVal>,
    },
    /// Emit library definitions plus standalone superdense `int main(void)` stepping `reactor`
    /// for up to `steps` superdense tags `(t, m)` from `(0, 0)`.
    ReactorSteps {
        reactor: String,
        steps: usize,
        harness: Box<ReactorHarnessSpec>,
    },
}

/// Configuration controlling ISO C99 code generation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CodegenOptions {
    pub overflow_safe: OverflowSafeSet,
    pub entry_mode: EntryMode,
}

pub fn emit_c_module(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<String, Vec<Diagnostic>>;
```

---

### 2. C99 Data Model & Zero-GC, Zero-Refcount Memory Representation

Every emitted translation unit begins with the standard ISO C99 headers `<inttypes.h>`, `<stdbool.h>`, `<stddef.h>`, `<stdint.h>`, `<stdio.h>`, `<stdlib.h>`, and `<string.h>`, compiling cleanly under `cc -std=c99 -Wall -Wextra -Werror` (and `-pedantic`) with zero compiler extensions.

#### 2.1 Ground Type Mapping (`⟦PlainType⟧_C`)

| `PlainType` (`crates/laminar-core/src/types.rs`) | Modality | C99 Representation `⟦A⟧_C` | Heap / Ownership Discipline |
| :--- | :--- | :--- | :--- |
| `Scalar(Int)` | `Unrestricted` | `int64_t` | Unboxed register value; formatted via `PRId64` |
| `Scalar(Bool)` | `Unrestricted` | `bool` | Unboxed `0`/`1` register value (`true` / `false`) |
| `Scalar(Unit)` (`1`) | `Unrestricted` | *(erased at register/param slots)* | `0` runtime registers (`TV-1`); unit summand erased in `A + B` |
| `Tensor(A, B)` (`A * B`) | Linear iff `¬Unr(A) ∨ ¬Unr(B)` | `lam_ty_<slug>_t` (`struct { ⟦A⟧_C fst; ⟦B⟧_C snd; }`) | Unboxed stack/register value struct (`0` `malloc`s) |
| `Sum(A, B)` (`A + B`) | Linear iff `¬Unr(A) ∨ ¬Unr(B)` | `lam_ty_<slug>_t` (4-case unit-erased tagged struct) | Unboxed stack/register value struct (`0` `malloc`s) |
| `Resource("Buf")` | **Linear** (`¬Unrestricted`) | `lam_buf_t` (`{ int64_t *data; int64_t len; int64_t cap; uint64_t id; }`) | Unique ownership; in-place `realloc`/writes (`T02`); **zero refcount**; `free()` on `free_buf` / `checksum_and_free` |
| `Shared(Resource("Bytes"))` (`!Bytes`) | `Unrestricted` | `lam_bytes_t` (`{ const int64_t *data; int64_t offset; int64_t len; }`) | `O(1)` slice window over static `const int64_t[]` or frozen slab list `lam_rt_frozen_head` |
| `Shared(T)` (`Unrestricted(T)`) | `Unrestricted` | `⟦T⟧_C` | Transparently erased to `⟦T⟧_C` (`!Int` $\mapsto$ `int64_t`) |
| `Resource("List(A)")` | **Linear** (`¬Unrestricted`) | `lam_list_<slug>_t` (`lam_list_<slug>_node_t *`, `NULL` = `nil`) | Uniquely owned cons cells with cached `len`; `unpack_cons` **immediately `free()`s** cell; **zero refcount** |
| `Resource("Zip(A)" \| "ZipNth")` | **Linear** (`¬Unrestricted`) | `lam_zip_<slug>_t` (`lam_zip_<slug>_node_t *`) | Uniquely owned zipper cells; `unpack_zhere` / `unpack_znext` **immediately `free()`s** cell; **zero refcount** |
| `Resource("Handle" \| "OpenHandle")` | **Linear** (`¬Unrestricted`) | `lam_handle_t` (`{ uint64_t id; const char *label; }`) | Capability token tracked in `lam_rt_live_handles` / `lam_rt_closed_handles`; **zero refcount** |
| `Resource("ClosedReceipt")` | **Linear** (`¬Unrestricted`) | `lam_receipt_t` (`{ uint64_t id; uint64_t handle_id; const char *label; }`) | Finalization witness token minted by 1-output `close_handle` |

- **64-Bit Integer Literal Boundary Guard (`INT64_MIN`)**: In ISO C99 (§6.4.4.1), decimal `-9223372036854775808` parses as unary `-` applied to positive `9223372036854775808`, overflowing signed `int64_t` under `-Werror`. Therefore `LpvmVal::IntLit(i64::MIN)` **must** emit `INT64_MIN`, while all `n > i64::MIN` emit `INT64_C(<n>)`.
- **Topological Composite `typedef` Emission**: Composite types (`Tensor`, `Sum`, `List(A)`, `Zip(A)`) are collected across all procedure heads, local goals, and `CodegenExtern`s, deduplicated by canonical C99 type slug, and emitted in strict **post-order** (component types `⟦A⟧_C` and `⟦B⟧_C` before `lam_ty_<slug>_t`) so every struct field has a complete prior C99 definition.

#### 2.2 Four-Case Unit-Erased Tagged Sums (`A + B`, Zero Empty Structs/Unions)
ISO C99 (§6.7.2.1¶7) forbids empty `struct` and empty `union` declarations. Because `Reactor⁰` lowers unit ports (`input tick : 1`) to `1 + 1` and value ports/actions to `1 + B` (`Maybe(B)`), `PlainType::Sum(A, B)` lowers via four exact cases (`tag == 0` for `inl`, `tag == 1` for `inr`):

1. **Both Unit (`1 + 1`)**:
   ```c
   typedef struct { int64_t tag; } lam_ty_<slug>_t;
   ```
   `PackInl(None)` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(0) }`; `PackInr(None)` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(1) }`.
2. **Left Unit (`1 + B`, `B != 1`)**:
   ```c
   typedef struct { int64_t tag; <B> inr; } lam_ty_<slug>_t;
   ```
   `PackInl(None)` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(0) }`; `PackInr(Some(v))` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(1), .inr = <v> }`; `UnpackInl` $\mapsto$ `(void)r_<sum_in>;`; `UnpackInr` $\mapsto$ `<B> r_<out> = r_<sum_in>.inr;`.
3. **Right Unit (`A + 1`, `A != 1`)**:
   ```c
   typedef struct { int64_t tag; <A> inl; } lam_ty_<slug>_t;
   ```
   Symmetric to Case 2 using `.inl`.
4. **General Non-Unit (`A + B`, `A != 1 ∧ B != 1`)**:
   ```c
   typedef struct {
       int64_t tag;
       union { <A> inl; <B> inr; } u;
   } lam_ty_<slug>_t;
   ```
   `PackInl(Some(v))` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(0), .u = { .inl = <v> } }`; `PackInr(Some(v))` $\mapsto$ `(lam_ty_<slug>_t){ .tag = INT64_C(1), .u = { .inr = <v> } }`.

In all four cases, capability-threading `InspectTag { sum_in, tag_out, sum_out }` (`T05`) lowers to two zero-heap register moves:
```c
int64_t r_<tag_out> = r_<sum_in>.tag;
lam_ty_<slug>_t r_<sum_out> = r_<sum_in>;
```

#### 2.3 Destructive In-Place Linear `Buf` (`lam_buf_t`) vs. Leak-Free `!Bytes` (`lam_bytes_t`)
1. **Linear `lam_buf_t` (`¬Unrestricted(Buf)`, Zero Refcounting, `T02`)**:
   ```c
   typedef struct {
       int64_t *data;
       int64_t len;
       int64_t cap;
       uint64_t id;
   } lam_buf_t;
   ```
   - `alloc_buf( ; b)` / `alloc_buf(seed ; b)` allocates initial capacity `4` via `malloc(4 * sizeof(int64_t))` (trapping deterministically via `lam_trap_oom` on `NULL`), assigns `id = lam_rt_next_id++`, and increments `lam_rt_live_bufs += 1`.
   - `len_buf(b_0 ; n_0, b_1)` and `get_buf(b_0, idx ; v_0, b_1)` (`T05`) read `b_0.len` / `b_0.data[idx]` (bounds-checked `0 <= idx < b_0.len`) and shallow-move `r_<b_1> = r_<b_0>` (`0` allocations, `0` copies).
   - `set_buf(b_0, idx, val ; b_1)`, `append_int(b_0, x ; b_1)`, and `append_bytes(b_0, s_0 ; b_1)` **mutate `b_0.data` directly in place** (doubling `b_0.cap` via `realloc` only when `len + add > cap`, checked against `SIZE_MAX` overflow) and return the updated `lam_buf_t` preserving `b_0.id`—with **zero** defensive array cloning and **zero** reference counts. In `lam_append_bytes(b, s)`, copying MUST be guarded by `if (s.len > 0)` before indexing `&s.data[s.offset]` or calling `memcpy`, because `lam_bytes_empty()` sets `s.data = NULL` and ISO C99 (§7.21.1¶2) makes `memcpy(dst, NULL, 0)` undefined behavior.
   - `free_buf(b_0 ; )` and `checksum_and_free(b_0 ; out_0)` immediately call `free(b_0.data)`, decrement `lam_rt_live_bufs -= 1`, and increment `lam_rt_freed_bufs += 1` (`checksum_and_free` accumulates `b_0.data[0..len]` using checked signed addition, freeing `b_0.data` before exiting if addition overflows, matching `crates/laminar-lpvm/src/eval.rs`).
2. **Unrestricted `!Bytes` (`lam_bytes_t`, `O(1)` Zero-Copy Slicing & Deterministic Slab Release)**:
   ```c
   typedef struct {
       const int64_t *data;
       int64_t offset;
       int64_t len;
   } lam_bytes_t;
   ```
   - **Static Byte Literals (`const_bytes` / `LpvmVal::Bytes`)**: Empty `b""` lowers to `lam_bytes_empty()` (`{ NULL, 0, 0 }`). Non-empty `b"..."` of length `k >= 1` emits a file-scope `static const int64_t lam_k_bytes_<id>[<k>] = { ... };` and constructs `{ .data = lam_k_bytes_<id>, .offset = 0, .len = <k> }` with **zero** heap allocation.
   - **Dynamic `freeze_buf(b_0 ; s_0)`**: Consumes `b_0` (`lam_rt_live_bufs -= 1`, `lam_rt_frozen_bufs += 1`). If `b_0.len == 0`, it **immediately calls `free(b_0.data)`** and returns `lam_bytes_empty()` (`0` retained bytes, matching `BytesView::empty()` in `specs/009-bytes-slicing.md` §1.2). Otherwise (`b_0.len > 0`), it transfers ownership of `b_0.data` **in `O(1)` without copying payload words** onto an intrusive singly-linked list `lam_rt_frozen_head` (`lam_frozen_node_t { int64_t *data; struct lam_frozen_node *next; }`) and returns `{ .data = b_0.data, .offset = 0, .len = b_0.len }`.
   - **Why Unrestricted `!Bytes` Uses `lam_rt_frozen_head` (and Linear Types Never Do)**: Because `Unrestricted(!Bytes)` admits silent contraction (`OutShare(!Bytes)` `1`-to-`N` multicast) and silent scope-exit weakening in `LPVM_L` (`0` explicit drop goals), representing `lam_bytes_t` as a pure 24-byte POD value struct backed by static arrays + `lam_rt_frozen_head` makes copying and `slice_bytes` (`{ s.data, s.offset + off, n }`, or `lam_bytes_empty()` when `n == 0`) strictly `O(1)` with zero retain/release traffic, while `lam_rt_release_frozen()` deterministically `free()`s every frozen buffer at `main()` exit (or when called by a library embedder). Linear types (`Buf`, `List`, `Zip`, `Handle`, `ClosedReceipt`) **never** touch `lam_rt_frozen_head` and **never** refcount.
   - **`eq_bytes(a, b ; out)` & `get_byte(s, idx ; out)`**: `lam_eq_bytes` compares `a.len == b.len` and `(a.len == 0 || (a.data == b.data && a.offset == b.offset) || memcmp(&a.data[a.offset], &b.data[b.offset], (size_t)a.len * sizeof(int64_t)) == 0)`. `lam_get_byte` bounds-checks `0 <= idx < s.len` and returns `s.data[s.offset + idx] & INT64_C(0xFF)` (`specs/006-byte-literals.md`).

#### 2.4 Uniquely Owned `List(A)` and `Zip(A)` Cells (`O(1)` Destructive Unpack)
Because `PlainType::Resource("List(...)")` and `PlainType::Resource("Zip(...)" | "ZipNth")` satisfy `is_linear() == true` (`crates/laminar-core/src/types.rs`), Stage 5 guarantees exact single consumption (`uses == 1`) on every list and zipper register:

```c
typedef struct lam_list_<slug>_node {
    int64_t len;
    <elem_c_ty> head;
    struct lam_list_<slug>_node *tail;
} lam_list_<slug>_node_t;
typedef lam_list_<slug>_node_t *lam_list_<slug>_t;

typedef struct lam_zip_<slug>_node {
    int64_t tag; /* 0 = ZHere(tail), 1 = ZNext(head, rest) */
    union {
        lam_list_<slug>_t tail;
        struct {
            <elem_c_ty> head;
            struct lam_zip_<slug>_node *rest;
        } next;
    } u;
} lam_zip_<slug>_node_t;
typedef lam_zip_<slug>_node_t *lam_zip_<slug>_t;
```

- `pack_nil( ; xs)` binds `NULL` (`0` allocations); `len_list(xs_0 ; n_0, xs_1)` reads `(xs_0 != NULL) ? xs_0->len : INT64_C(0)` in `O(1)` and moves `xs_1 = xs_0`; `pack_cons(h, t ; xs)` allocates one node with `len = (t ? t->len : 0) + 1`.
- `unpack_cons(xs_0 ; h_0, t_0)` traps if `xs_0 == NULL`, extracts `h_0 = xs_0->head` and `t_0 = xs_0->tail`, and **immediately calls `free(xs_0)`** in `O(1)`.
- `pack_zhere` / `pack_znext` allocate one `lam_zip_<slug>_node_t`; `inspect_ztag(z_0 ; tag_0, z_1)` reads `z_0->tag` in `O(1)`; `unpack_zhere(z_0 ; t_0)` and `unpack_znext(z_0 ; h_0, z_sub)` validate `z_0->tag`, extract their payload fields, and **immediately call `free(z_0)`** in `O(1)`.

#### 2.5 Unsupported Type & Construct Rejection (`E-CODEGEN-UNSUPPORTED`)
`emit_c_module` validates all types and goals up front (collecting deterministic diagnostics before emitting code) and rejects with **`E-CODEGEN-UNSUPPORTED`**:
1. Uninhabited empty type `PlainType::Empty` (`0`), which has no non-empty ISO C99 value representation (`sizeof` empty struct is invalid ISO C99).
2. Un-defunctionalized `PlainType::Fn { .. }` appearing in `LpvmModule` or `CodegenExtern` (`λ_F⁰` closures lower to ground capture sums internal to `LpvmModule` via `canonicalize_closures_and_shared`, and cannot cross foreign C99 `extern` prototypes).
3. `PlainType::Shared(inner)` where `inner != Resource("Bytes")` and `!inner.is_unrestricted()` (e.g., `!Buf` or `!Handle`, which would require shared reference counting on a linear capability).
4. Unrecognized `PlainType::Resource(r)` (outside `"Buf"`, `"Handle"`, `"OpenHandle"`, `"ClosedReceipt"`, `"List(...)"`, `"Zip(...)"`, `"ZipNth"`) or unrecognized `LpvmGoal::PrimOp` not in built-ins or `externs`.

---

### 3. Procedure ABI, Factored Guard Trees, and `O(1)`-Stack Self-Tail-Call Loops

#### 3.1 Deterministic, Collision-Free ISO C99 Identifier Mangling
ISO C99 (§7.1.3) reserves identifiers beginning with `__` or `_[A-Z]`, and `.lam` permits variable/procedure names that coincide with C99 keywords (`double`, `restrict`, `default`, `switch`, `main`) or `<stdlib.h>`/`<string.h>` symbols (`div`, `free`, `exit`, `memcpy`). `laminar-codegen` prevents all namespace collisions by partitioning prefixes:

- **Canonical Slug Encoding (`mangle_slug(raw)`)**: If `raw` consists solely of ASCII `[A-Za-z0-9_]` and contains no `_X` escape sequence, `slug` is `raw`; otherwise `_` escapes to `_X5f` and any byte outside `[A-Za-z0-9]` encodes as `_X<hh>` (uppercase `_X` + 2 lowercase hex digits), yielding a **bijective (1-to-1)** ASCII C99 identifier suffix.
- **Namespace Partition**:
  - Defined `LpvmProc` `p`: `lam_p_<mangle_slug(p)>` (e.g., `build_packet` $\mapsto$ `lam_p_build_packet`, `codec__encode` $\mapsto$ `lam_p_codec__encode`, `_id_Int` $\mapsto$ `lam_p__id_Int`).
  - Foreign `CodegenExtern` `e`: `lam_ext_<mangle_slug(e)>` (e.g., `read_u16_be` $\mapsto$ `lam_ext_read_u16_be`).
  - Multi-output return structs (`n >= 2`): `lam_ret_<mangle_slug(p)>_t` (and `lam_ret_ext_<mangle_slug(e)>_t` for foreign externs).
  - Composite `PlainType`s: `lam_ty_<type_slug>_t`, `lam_list_<type_slug>_t`, `lam_zip_<type_slug>_t`.
  - Local/parameter `TypedReg` `v`: `r_<mangle_slug(v)>` (e.g., `b_0` $\mapsto$ `r_b_0`, `double_0` $\mapsto$ `r_double_0`).

Because every identifier begins with `lam_` or `r_`, zero generated identifiers ever start with `_` or collide with C99 keywords or libc declarations.

#### 3.2 Multi-Output Return ABI & `-Werror=unused-*` Cleanliness
For `LpvmProc` (or `CodegenExtern`) with erased inputs `[v_0 : A_0, ..., v_{m-1} : A_{m-1}]` and erased outputs `[w_0 : B_0, ..., w_{n-1} : B_{n-1}]`:

1. **Parameter List**: `(void)` when `m == 0` (mandatory prototype form in ISO C99); otherwise `(⟦A_0⟧_C r_<v_0>, ..., ⟦A_{m-1}⟧_C r_<v_{m-1}>)`.
2. **Return Convention by Output Arity `n`**:
   - **`n == 0`**: Return type `void`; leaf `LpvmEnd::Done` emits `return;`.
   - **`n == 1`**: Return type `⟦B_0⟧_C`; leaf `LpvmEnd::Done` emits `return r_<w_0>;`.
   - **`n >= 2`**: Emits `typedef struct { ⟦B_0⟧_C out_0; ...; ⟦B_{n-1}⟧_C out_{n-1}; } lam_ret_<slug>_t;` before procedure prototypes; leaf `LpvmEnd::Done` emits `return (lam_ret_<slug>_t){ .out_0 = r_<w_0>, ..., .out_{n-1} = r_<w_{n-1}> };`. Call sites unpack `_call_<k>.out_j` into each `⟦B_j⟧_C r_<out_reg_j>`.
3. **Unused Binding Suppression**: For any head input or multi-output goal binding `r_<x>` with `0` downstream reads in its lexical subtree (e.g., an unused unrestricted root parameter preserved by `public_roots` or an ignored `written` count from a `2`-output call), the emitter immediately appends `(void)r_<x>;`, guaranteeing zero `-Wunused-parameter` and `-Wunused-variable` diagnostics under `cc -std=c99 -Wall -Wextra -Werror`.

#### 3.3 Factored `switch_cmp` Guard Trees (`T02`)
Every `LpvmBody { goals, end }` is a pure tree (`LpvmEnd::SwitchCmp` occurs strictly at `end`, never mid-block). Consequently:
- Every goal in `goals` emits an initialized declaration `⟦ty⟧_C r_<out> = ...;` in the current C99 block (making `-Wuninitialized` / `-Wmaybe-uninitialized` impossible by construction).
- `LpvmEnd::SwitchCmp { op, lhs, rhs, on_true, on_false }` lowers to:
  ```c
  if (<emit_cmp(op, lhs, rhs)>) {
      <emit_body(on_true)>
  } else {
      <emit_body(on_false)>
  }
  ```
  where `Bool` operands in relational `<`, `<=`, `>`, `>=` guards cast to `(int64_t)` (`((int64_t)<lhs> <op> (int64_t)<rhs>)`) to match `eval_matching_scalars` (`crates/laminar-lpvm/src/eval.rs`) without triggering GCC `-Werror=bool-compare`. Because `TV-2` forbids redefining an ancestor register along any root-to-leaf path, sibling `{ on_true }` and `{ on_false }` blocks scope branch-local registers cleanly with zero variable shadowing.

#### 3.4 Direct Self-Tail-Call Loop Lowering (`while (1)`, `O(1)` C Stack)
A leaf `LpvmBody` in `proc_ir` (`inputs = [p_0 : A_0, ..., p_{m-1} : A_{m-1}]`, `outputs = [q_0 : B_0, ..., q_{n-1} : B_{n-1}]`) ends in a **direct self-tail-call** iff:
1. `body.end == LpvmEnd::Done`,
2. `body.goals.last()` is `LpvmGoal::Call { callee, inputs: args, outputs: call_outs }` with `callee == proc_ir.name`, and
3. `call_outs.len() == n` and `∀j ∈ 0..n. call_outs[j].name == q_j.name`.

Whenever `proc_ir.body` contains at least one direct self-tail-call leaf:
1. The procedure body wraps in `while (1) { ... }`.
2. Non-tail leaves emit `return ...;` as usual, exiting `while (1)` directly.
3. Each direct self-tail-call leaf emits `body.goals[..body.goals.len() - 1]`, evaluates all `m` call arguments into fresh temporaries `_next_0 .. _next_{m-1}` **before** mutating any parameter register `r_<p_i>` (preventing read-after-write clobbering on argument permutations such as `f(b, a)`), reassigns `r_<p_i> = _next_i`, and executes `continue;`:
   ```c
   ⟦A_0⟧_C _next_0 = <emit_val(args[0])>;
   /* ... */
   ⟦A_{m-1}⟧_C _next_{m-1} = <emit_val(args[m - 1])>;
   r_<p_0> = _next_0;
   /* ... */
   r_<p_{m-1}> = _next_{m-1};
   continue;
   ```
- **Invariance of `GoalCoord` Under TCO**: `emit_body` traverses `proc_ir.body` directly, tracking `(proc_ir.name, branch_path, goal_idx)` on the unmodified post-DCE `LpvmBody` AST; replacing the final `Call` goal at `goal_idx = k - 1` with parameter reassignment + `continue;` leaves the `GoalCoord` of every arithmetic goal (`0 <= idx < k - 1`) invariant.

---

### 4. `OverflowSafeSet` Fast-Path vs. Deterministic Checked `i64` Arithmetic

#### 4.1 Post-DCE `GoalCoord` Lookup Table
At every built-in integer arithmetic goal (`PrimOp` or non-shadowed `Call`) at coordinate `coord = (proc_ir.name.clone(), branch_path.clone(), goal_idx)`:

| `LPVM_L` Operation | Fast Path (`coord ∈ opts.overflow_safe`) | Checked Fallback (`coord ∉ opts.overflow_safe`) |
| :--- | :--- | :--- |
| `add_int(a, b ; out)` | `(int64_t)((uint64_t)<a> + (uint64_t)<b>)` | `lam_add_i64_checked(<a>, <b>, "<proc>")` |
| `sub_int(a, b ; out)` | `(int64_t)((uint64_t)<a> - (uint64_t)<b>)` | `lam_sub_i64_checked(<a>, <b>, "<proc>")` |
| `mul_int(a, b ; out)` | `(int64_t)((uint64_t)<a> * (uint64_t)<b>)` | `lam_mul_i64_checked(<a>, <b>, "<proc>")` |
| `neg_int(a ; out)` | `(int64_t)((uint64_t)0 - (uint64_t)<a>)` | `lam_neg_i64_checked(<a>, "<proc>")` |
| `div_int(a, b ; out)` | `<a> / <b>` | `lam_div_i64_checked(<a>, <b>, "<proc>")` |
| `mod_int(a, b ; out)` | `<a> % <b>` | `lam_mod_i64_checked(<a>, <b>, "<proc>")` |

- **Soundness of Two's-Complement `uint64_t` Fast-Path Casts**: In ISO C99 (§7.18.1.1), exact-width `int64_t` is guaranteed to use two's-complement representation with no padding bits (`[-2^63, 2^63 - 1]`). When `coord ∈ overflow_safe`, Stage-4 `Oct_≠` has proven that the mathematical result $r \in [-2^{63}, 2^{63}-1]$ (and for `div_int`/`mod_int`, both $b \neq 0$ and $\neg(a = -2^{63} \wedge b = -1)$). Computing `+`, `-`, `*`, and unary `-` in `uint64_t` and casting back to `int64_t` compiles to a single branch-free machine instruction (`add`, `sub`, `imul`, `neg`) while avoiding C99 §6.5¶5 signed-overflow undefined behavior even if an optimizing C compiler speculatively hoists pure arithmetic across branches.

#### 4.2 Strictly Conforming ISO C99 Checked Helpers (`lam_*_i64_checked`)
When `coord ∉ opts.overflow_safe` (e.g., unbounded `Int` parameters compiled under default `OverflowPolicy::AllowMathematical`), generated code invokes pure-C99 `static inline` helpers that test range bounds **before** executing any potentially overflowing signed operation (zero GNU `__builtin_*_overflow` extensions):

```c
static inline void lam_trap_overflow(const char *op, const char *proc) {
    fprintf(stderr, "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `%s` inside `%s`\n", op, proc);
    lam_rt_release_frozen();
    exit(1);
}

static inline void lam_trap_div_zero(const char *op, const char *proc) {
    fprintf(stderr, "LAMINAR RUNTIME TRAP [div_by_zero]: division by zero in `%s` inside `%s`\n", op, proc);
    lam_rt_release_frozen();
    exit(1);
}

static inline int64_t lam_add_i64_checked(int64_t a, int64_t b, const char *proc) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        lam_trap_overflow("add_int", proc);
    }
    return (int64_t)((uint64_t)a + (uint64_t)b);
}

static inline int64_t lam_sub_i64_checked(int64_t a, int64_t b, const char *proc) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        lam_trap_overflow("sub_int", proc);
    }
    return (int64_t)((uint64_t)a - (uint64_t)b);
}

static inline int64_t lam_mul_i64_checked(int64_t a, int64_t b, const char *proc) {
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) { lam_trap_overflow("mul_int", proc); }
        } else if (b < 0) {
            if (b < INT64_MIN / a) { lam_trap_overflow("mul_int", proc); }
        }
    } else if (a < 0) {
        if (b > 0) {
            if (a < INT64_MIN / b) { lam_trap_overflow("mul_int", proc); }
        } else if (b < 0) {
            if (a < INT64_MAX / b) { lam_trap_overflow("mul_int", proc); }
        }
    }
    return (int64_t)((uint64_t)a * (uint64_t)b);
}

static inline int64_t lam_neg_i64_checked(int64_t a, const char *proc) {
    if (a == INT64_MIN) {
        lam_trap_overflow("neg_int", proc);
    }
    return (int64_t)((uint64_t)0 - (uint64_t)a);
}

static inline int64_t lam_div_i64_checked(int64_t a, int64_t b, const char *proc) {
    if (b == 0) {
        lam_trap_div_zero("div_int", proc);
    }
    if (a == INT64_MIN && b == -1) {
        lam_trap_overflow("div_int", proc);
    }
    return a / b;
}

static inline int64_t lam_mod_i64_checked(int64_t a, int64_t b, const char *proc) {
    if (b == 0) {
        lam_trap_div_zero("mod_int", proc);
    }
    if (a == INT64_MIN && b == -1) {
        lam_trap_overflow("mod_int", proc);
    }
    return a % b;
}
```

- **UB-Freedom of Guard Subexpressions**:
  - In `lam_add_i64_checked`: for `b > 0`, `INT64_MAX - b ∈ [0, INT64_MAX - 1]`; for `b < 0` (including `b == INT64_MIN`), `INT64_MIN - b ∈ [0, INT64_MAX]`.
  - In `lam_sub_i64_checked`: for `b < 0` (including `b == INT64_MIN`), `INT64_MAX + b ∈ [-1, INT64_MAX - 1]`; for `b > 0`, `INT64_MIN + b ∈ [INT64_MIN + 1, -1]`.
  - In `lam_mul_i64_checked`: all four sign quadrants divide only by non-zero operands (`INT64_MAX / b` for `b < 0` yields `-INT64_MAX` at `b = -1` and `0` at `b = INT64_MIN`; `INT64_MIN / a` and `INT64_MIN / b` run strictly when the divisor is `>= 1`), never evaluating `INT64_MIN / -1`.
  - In `lam_div_i64_checked` and `lam_mod_i64_checked`: `b == 0` traps with `div_by_zero` **before** `a == INT64_MIN && b == -1` traps with `overflow`, matching `crates/laminar-lpvm/src/eval.rs` and Specification 011 (`C-030`) precedence.

---

### 5. Foreign `extern proc` Prototypes, Standalone `main()` Drivers, CLI `laminar emit-c`, and Diagnostics

#### 5.1 Foreign `extern proc` C99 Prototypes
Every non-builtin `CodegenExtern { name, inputs, outputs, .. }` emits a C99 external prototype using the exact same `0` / `1` / `>= 2` output ABI as defined procedures (§3.2):
```c
/* 0 outputs (`extern proc log_tag(code: Int) -> 1;`) */
extern void lam_ext_log_tag(int64_t r_in_0);

/* 1 output (`extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int;`) */
extern int64_t lam_ext_read_u16_be(lam_bytes_t r_in_0, int64_t r_in_1);

/* >= 2 outputs (`extern proc append_u16_be(b: Buf / Buf, val: Int) -> Int;`) */
typedef struct {
    int64_t out_0;
    lam_buf_t out_1;
} lam_ret_ext_append_u16_be_t;
extern lam_ret_ext_append_u16_be_t lam_ext_append_u16_be(lam_buf_t r_in_0, int64_t r_in_1);
```
Built-in primitives (`is_builtin_prim` plus `neg_int`, `mod_int`, `free_buf`) lower directly to inline C99 prelude helpers and never emit `extern` declarations.

#### 5.2 Standalone `main()` Driver Modes (`EntryMode`)
1. **`EntryMode::Library`**: Emits prelude, composite types, `extern` prototypes, forward declarations, and `LpvmProc` definitions without `main()`. C host code may invoke any `lam_p_<slug>` and call `lam_rt_release_frozen()` when reclaiming frozen `!Bytes` slabs.
2. **`EntryMode::ProcEntry { entry, args }`**:
   - Validates that `entry` exists in `module.procs` (else **`E-CODEGEN-ENTRY-NOT-FOUND`**) and that `args.len() == proc.inputs.len()` with each `CInitVal` matching `proc.inputs[i].ty` (else **`E-CODEGEN-UNSUPPORTED`**; note that capabilities without literal constructors such as `Handle`, `OpenHandle`, `ClosedReceipt`, and `Zip(A)` cannot be synthesized as standalone CLI literals and fail with **`E-CODEGEN-UNSUPPORTED`**).
   - Emits `int main(void)` that materializes `args` left-to-right (minting sequential `id = 1, 2, ...` for `CInitVal::Buf` matching `parse_rtval_lit`), calls `lam_p_<entry>`, prints deterministic output matching `format_rtval` in `crates/laminar-cli/src/lib.rs`:
     ```text
     OK: <entry>
       outputs = [<out_0>, ...]
       live_bufs = <L>, frozen_bufs = <Z>, freed_bufs = <F>
     ```
     and then deterministically frees any remaining live `Buf` / `List` / `Zip` outputs plus `lam_rt_release_frozen()` before `return 0;` so LeakSanitizer / Valgrind observes `0` leaked bytes.
3. **`EntryMode::ReactorSteps { reactor, steps, harness }`**:
   - Validates that `harness.step_proc_name` (and every `LifecycleCallSpec::proc_name`) exists in `module.procs` (else **`E-CODEGEN-ENTRY-NOT-FOUND`**).
   - Emits `int main(void)` implementing the exact superdense `(t, m)` loop of `laminar run --reactor <Name> --steps <N>` (`crates/laminar-cli/src/lib.rs` & `crates/laminar-pipeline/src/runtime.rs`):
     - Initializes persistent state variables from `harness.state_slots`, plus per-logical-action sorted superdense queues enforcing `Tag::advance` (`d == 0 => (t, m + 1)`, `d > 0 => (t + d, 0)`), `min_delay`, `min_spacing`, and `Defer` / `Drop` / `Replace` policies (`crates/laminar-reactor/src/lower.rs`).
     - When `steps > 0`, runs step `0` at `Tag::ORIGIN = (0, 0)` (executing any constructive `_lifecycle_startup_*` reactions first and passing `startup_in = Present(())` when `uses_startup_trig` and `Absent` on root input ports), reverses each returned `ActQ` list (`unpack_cons` + `free`ing every cons cell!) to restore chronological `schedule(...)` call order, enqueues scheduled future tags, and continues popping minimum `(t, m)` tags until quiescence or `steps_done == steps`.
     - Prints **byte-for-byte identical `stdout`** to `laminar run --reactor <Name> --steps <N>`:
       ```text
       OK: <reactor> completed <steps_done> tag step(s) through (<last_t>, <last_m>)
         state <qual_state> = <formatted_val>
         last output <port> = <Absent | Present(...)>
         live_bufs = <live>, leaked = <leaked_queued>
       ```
       drains and frees any remaining queued/state heap allocations and `lam_rt_release_frozen()`, and returns `0`.

#### 5.3 CLI `laminar emit-c` Subcommand & `--strict-i64` Flag
Extend `crates/laminar-cli/` (`C-034`) with `emit-c` and `--strict-i64` (also supported on `laminar verify --strict-i64` per Specification 011):

```text
laminar emit-c <file.lam> [--package-root <dir>]
                          [--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>]]
                          [--strict-i64]
                          [--diagnostics=text|json]
```

- **Pipeline Execution**: `laminar emit-c` always runs full Stage 1–5 verification and DCE (`verify_horn == true`, never emitting C99 from unverified `.lam` code), selecting `CompileOptions::with_strict_i64()` when `--strict-i64` is passed and `CompileOptions::new()` (`OverflowPolicy::AllowMathematical`) otherwise, and forwarding `artifact.overflow_safe` into `CodegenOptions::overflow_safe`.
- **Root Preservation**: When `--entry <proc>` is given, `<proc>` is resolved via `ParsedSurfaceProgram::resolve_entry_proc` and added to `unit.public_roots` prior to `compile_and_verify` so Phase-2 dead-parameter stripping preserves `<proc>`'s declared parameter ABI. If `<proc>` names a lens-returning procedure (`RetType::Flow`, which defunctionalizes into `<proc>_get` and `<proc>_put`), `emit-c` rejects `--entry <proc>` with **`E-CODEGEN-UNSUPPORTED`** (`exit code 1`).
- **Exit Codes**:
  - `0`: C99 translation unit written to `stdout` (`stderr` empty).
  - `1`: Static frontend, `Oct_≠` (`E-VERIFY-INT-OVERFLOW`, etc.), or codegen (`E-CODEGEN-UNSUPPORTED`, `E-CODEGEN-ENTRY-NOT-FOUND`) diagnostic rendered on `stdout` in `text` or `json` format (`stderr` empty).
  - `2`: CLI flag error (`--entry` combined with `--reactor`, `--steps` without `--reactor`, `--arg` without `--entry`, malformed `--arg` syntax, or missing file) written as `CLI ERROR: ...` on `stderr`.

#### 5.4 Diagnostic Specifications (`E-CODEGEN-*`)

| Code | Trigger Condition | Primary Repair Guidance | Declared Blind Spot |
| :--- | :--- | :--- | :--- |
| **`E-CODEGEN-ENTRY-NOT-FOUND`** | `EntryMode::ProcEntry` or `EntryMode::ReactorSteps` names an `<entry>` procedure or `<Name>` reactor absent from the compiled module | `(1)` Pass one of the module's declared plain procedures (listed deterministically in the repair message) to `--entry` (or declared reactors to `--reactor`); OR `(2)` omit `--entry` / `--reactor` to emit `EntryMode::Library` C99 | Checks procedure/reactor symbol presence in the Stage-5 module, not host linker symbol availability for `extern proc`s |
| **`E-CODEGEN-UNSUPPORTED`** | Empty type `0`, `PlainType::Fn` across `extern` / unlowered IR, shared linear `!R` (`R != Bytes`), unknown resource/prim, `--entry` on a returned-lens `A / B` proc, or non-constructible/mismatched `ProcEntry` parameter | `(1)` Replace unsupported boundary types (wrap returned lenses in a plain-returning `proc`, defunctionalize closures inside `.lam`, or remove uninhabited `0` parameters); OR `(2)` use `EntryMode::Library` when linking host-constructed `Handle` capabilities from C | Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*` |

---

## Positive Examples

### POS-01: In-Place Linear `Buf` Mutation, Zero-Copy `slice_bytes`, and `OverflowSafeSet` Guard Elision (`ProcEntry`)
- **File (`frame_codec.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
  extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  requires 0 <= x && x <= 254
  ensures  0 <= result && result <= 255
  proc build_and_verify_frame(x: Int) -> Int {
    let b = alloc_buf(0);
    append_bytes(~b, b"LAM\x01");
    set_buf(~b, 0, x + 1);
    let pkt = freeze_buf(b);
    let hdr = slice_bytes(pkt, 1, 4);
    if eq_bytes(hdr, b"LAM\x01") {
      get_byte(pkt, 0)
    } else {
      0
    }
  }
  ```
- **Stage-4 `OverflowSafeSet` & Stage-6B Lowering Trace**:
  1. Under `requires 0 <= x && x <= 254`, after `alloc_buf` (`goal_index = 0`), `const_bytes` (`goal_index = 1`), and `append_bytes` (`goal_index = 2`), `add_int(x_0, 1 ; t_0)` at post-DCE coordinate `("build_and_verify_frame", vec![], 3)` satisfies `1 <= t_0 <= 255 ⊂ [INT64_MIN, INT64_MAX]`, so `("build_and_verify_frame", vec![], 3) ∈ overflow_safe` (passing `--strict-i64` as well).
  2. `laminar emit-c frame_codec.lam --entry build_and_verify_frame --arg 41 --strict-i64` emits:
     ```c
     static const int64_t lam_k_bytes_0[4] = { 76, 65, 77, 1 };

     int64_t lam_p_build_and_verify_frame(int64_t r_x_0) {
         lam_buf_t r_b_0 = lam_alloc_buf_seed(INT64_C(0));
         lam_bytes_t r_lit_0 = (lam_bytes_t){ .data = lam_k_bytes_0, .offset = 0, .len = 4 };
         lam_buf_t r_b_1 = lam_append_bytes(r_b_0, r_lit_0);
         int64_t r_t_0 = (int64_t)((uint64_t)r_x_0 + (uint64_t)INT64_C(1));
         lam_buf_t r_b_2 = lam_set_buf(r_b_1, INT64_C(0), r_t_0, "build_and_verify_frame");
         lam_bytes_t r_pkt_0 = lam_freeze_buf(r_b_2);
         lam_bytes_t r_hdr_0 = lam_slice_bytes(r_pkt_0, INT64_C(1), INT64_C(4), "build_and_verify_frame");
         bool r_eq_0 = lam_eq_bytes(r_hdr_0, r_lit_0);
         if (r_eq_0 == true) {
             int64_t r_out_0 = lam_get_byte(r_pkt_0, INT64_C(0), "build_and_verify_frame");
             return r_out_0;
         } else {
             int64_t r_out_0 = INT64_C(0);
             return r_out_0;
         }
     }
     ```
  3. Notice: `r_b_0` mutates in place across `lam_append_bytes` and `lam_set_buf` (`0` defensive copies, `0` refcounts), `lam_freeze_buf` transfers `r_b_2.data` without copying, `lam_slice_bytes` creates view `{ .data = r_pkt_0.data, .offset = 1, .len = 4 }` in `O(1)`, and `r_x_0 + 1` emits zero-branch `(int64_t)((uint64_t)r_x_0 + (uint64_t)INT64_C(1))`.
- **Compiled Binary Output (`cc -std=c99 -Wall -Wextra -Werror`, exit code `0`)**:
  ```text
  OK: build_and_verify_frame
    outputs = [42]
    live_bufs = 0, frozen_bufs = 1, freed_bufs = 0
  ```

### POS-02: `while (1)` Self-Tail-Call Loop, Mixed Fast/Checked `i64` Lowering, and Multi-Output `Zip(Buf)` Cells
- **File (`tail_and_zipper.lam`)**:
  ```lam
  extern proc uncons_buf(xs: List(Buf)) -> Buf * List(Buf)
    requires 1 <= len(xs)
    ensures  len(xs) >= 1;
  extern proc cons_buf(h: Buf, t: List(Buf)) -> List(Buf);
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;

  requires  0 <= i && i <= n
  decreases n - i
  proc sum_range(i: Int, n: Int, acc: Int) -> Int {
    if i >= n {
      acc
    } else {
      sum_range(i + 1, n, acc + i)
    }
  }

  requires  0 <= i && i < len(xs)
  decreases i
  proc nth_buf(xs: List(Buf) / List(Buf), i: Int) -> Buf / Buf {
    let (h, t) = ~(lens (p: Buf * List(Buf)) <- uncons_buf(xs) {
      let (h_new, t_new) = p;
      ~xs := cons_buf(h_new, t_new)
    });
    if i == 0 { ~h } else { ~nth_buf(~t, i - 1) }
  }

  requires 0 <= i && i < len(xs)
  proc append_at(xs: List(Buf) / List(Buf), i: Int, v: Int) -> 1 {
    append_int(~nth_buf(~xs, i), v)
  }
  ```
- **Generated C99 Highlights (`laminar emit-c tail_and_zipper.lam`, exit code `0`)**:
  1. **Self-Tail-Call `while (1)` + Selective `OverflowSafeSet` Elision in `sum_range`**:
     Along `false` (`i_0 < n_0 <= INT64_MAX`), `Oct_≠` proves `1 <= i_0 + 1 <= INT64_MAX`, placing `("sum_range", vec![false], 0)` in `overflow_safe` (fast wrap-cast), whereas unbounded `acc_0 + i_0` at `("sum_range", vec![false], 1)` is **outside** `overflow_safe` and calls `lam_add_i64_checked`:
     ```c
     int64_t lam_p_sum_range(int64_t r_i_0, int64_t r_n_0, int64_t r_acc_0) {
         while (1) {
             if (r_i_0 >= r_n_0) {
                 return r_acc_0;
             } else {
                 int64_t r_i_1 = (int64_t)((uint64_t)r_i_0 + (uint64_t)INT64_C(1));
                 int64_t r_acc_1 = lam_add_i64_checked(r_acc_0, r_i_0, "sum_range");
                 int64_t _next_0 = r_i_1;
                 int64_t _next_1 = r_n_0;
                 int64_t _next_2 = r_acc_1;
                 r_i_0 = _next_0;
                 r_n_0 = _next_1;
                 r_acc_0 = _next_2;
                 continue;
             }
         }
     }
     ```
  2. **Multi-Output Struct `lam_ret_nth_buf_get_t` & Immediate `free()` on `List(Buf)` / `Zip(Buf)`**:
     `nth_buf` defunctionalizes to `nth_buf_get(xs_0, i_0 ; focus_0 : Buf, z_0 : Zip(Buf))` (`2` outputs $\mapsto$ `lam_ret_nth_buf_get_t { lam_buf_t out_0; lam_zip_Buf_t out_1; }`) and `nth_buf_put(z_0, focus_new ; xs_out : List(Buf))`. Every `unpack_cons` in `nth_buf_get` `free()`s the unlinked `lam_list_Buf_node_t` immediately, `lam_append_int` mutates `focus_0` in place, and every `unpack_zhere`/`unpack_znext` in `nth_buf_put` `free()`s the consumed `lam_zip_Buf_node_t` immediately (`0` leaked cells, `0` refcounts).

### POS-03: `EntryMode::Library` Foreign `extern proc` Prototypes (`0`, `1`, `2` Outputs) & Unit-Erased `Maybe(Int)`
- **File (`telemetry_ffi.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;

  extern proc log_tag(code: Int) -> 1;

  extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
    requires 0 <= off && off + 2 <= len(pkt)
    ensures  0 <= result && result <= 65535;

  extern proc append_u16_be(b: Buf / Buf, val: Int) -> Int
    requires 0 <= val && val <= 65535
    ensures  result == 2 && len(post(b)) == len(b) + 2;

  proc transcode_port(pkt: !Bytes, out_buf: Buf / Buf) -> Maybe(Int) {
    if len_bytes(pkt) < 2 {
      none[Int]
    } else {
      let port = read_u16_be(pkt, 0);
      log_tag(port);
      let _ = append_u16_be(~out_buf, port);
      some(port)
    }
  }
  ```
- **Emitted C99 Signatures & Body (`laminar emit-c telemetry_ffi.lam --strict-i64`, exit code `0`)**:
  ```c
  typedef struct {
      int64_t tag; /* 0 = inl (unit), 1 = inr (Int) */
      int64_t inr;
  } lam_ty_Sum_1_Int_t;

  typedef struct {
      int64_t out_0;
      lam_buf_t out_1;
  } lam_ret_ext_append_u16_be_t;

  extern void lam_ext_log_tag(int64_t r_in_0);
  extern int64_t lam_ext_read_u16_be(lam_bytes_t r_in_0, int64_t r_in_1);
  extern lam_ret_ext_append_u16_be_t lam_ext_append_u16_be(lam_buf_t r_in_0, int64_t r_in_1);

  typedef struct {
      lam_ty_Sum_1_Int_t out_0;
      lam_buf_t out_1;
  } lam_ret_transcode_port_t;

  lam_ret_transcode_port_t lam_p_transcode_port(lam_bytes_t r_pkt_0, lam_buf_t r_out_buf_0) {
      int64_t r_len_0 = r_pkt_0.len;
      if (r_len_0 < INT64_C(2)) {
          lam_ty_Sum_1_Int_t r_out_0 = (lam_ty_Sum_1_Int_t){ .tag = INT64_C(0) };
          return (lam_ret_transcode_port_t){ .out_0 = r_out_0, .out_1 = r_out_buf_0 };
      } else {
          int64_t r_port_0 = lam_ext_read_u16_be(r_pkt_0, INT64_C(0));
          lam_ext_log_tag(r_port_0);
          lam_ret_ext_append_u16_be_t _call_0 = lam_ext_append_u16_be(r_out_buf_0, r_port_0);
          int64_t r_written_0 = _call_0.out_0;
          lam_buf_t r_out_buf_1 = _call_0.out_1;
          (void)r_written_0;
          lam_ty_Sum_1_Int_t r_out_0 = (lam_ty_Sum_1_Int_t){ .tag = INT64_C(1), .inr = r_port_0 };
          return (lam_ret_transcode_port_t){ .out_0 = r_out_0, .out_1 = r_out_buf_1 };
      }
  }
  ```
  Linking `telemetry_ffi.c` with a C99 host file implementing `lam_ext_{log_tag,read_u16_be,append_u16_be}` via `cc -std=c99 -Wall -Wextra -Werror` compiles with zero warnings and decodes `b"\x01\xbb"` to `{ .tag = 1, .inr = 443 }`.

### POS-04: Standalone Superdense Reactor Driver (`EntryMode::ReactorSteps`) on Zeno-Bounded `RetryWorker`
- **File (`retry_worker.lam`, `specs/010-reactor-zeno-bounds.md`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor RetryWorker {
    decreases 3 - attempts;
    state attempts : Int = 0;
    output done    : Int;
    logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    attempts : Int / Int,
      triggers: (startup),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      let b = alloc_buf(10);
      ~attempts := 1;
      schedule(~retry, 0, b);
    }

    reaction step priority 2 (
      state:    attempts : Int / Int,
      triggers: (b : retry),
      effects:  (done : OutShare(Int)),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      append_int(~b, attempts);
      if attempts >= 3 {
        let total = checksum_and_free(b);
        set(~done, total);
      } else {
        ~attempts := attempts + 1;
        schedule(~retry, 0, b);
      }
    }
  }
  ```
- **Compilation & Execution (`laminar emit-c retry_worker.lam --reactor RetryWorker --steps 5 --strict-i64`, exit code `0`)**:
  - `attempts + 1` inside `else` (`attempts < 3`) is proven bounded (`<= 3 <= INT64_MAX`) in `overflow_safe` and lowers to `(int64_t)((uint64_t)r_attempts_1 + (uint64_t)INT64_C(1))`.
  - `step_tag_RetryWorker` takes `(int64_t r_attempts_0, lam_ty_Sum_1_1_t r_startup_in, lam_ty_Sum_1_Buf_t r_act_retry_in, lam_list_Tensor_Int_Buf_t r_actq_retry_0)` and returns `lam_ret_step_tag_RetryWorker_t` (`3` outputs).
  - Across superdense tags `(0, 0) -> (0, 1) -> (0, 2) -> (0, 3)`, `Buf#1` is allocated **once** at `(0, 0)`, mutated in place via `lam_append_int` (`[10] -> [10, 1] -> [10, 1, 2] -> [10, 1, 2, 3]`), and freed **once** at `(0, 3)` via `lam_checksum_and_free`.
  - Compiling with `cc -std=c99 -Wall -Wextra -Werror` and running the binary produces **byte-for-byte identical output** to `laminar run retry_worker.lam --reactor RetryWorker --steps 5`:
    ```text
    OK: RetryWorker completed 4 tag step(s) through (0, 3)
      state attempts = 3
      last output done = Present(16)
      live_bufs = 0, leaked = 0
    ```
  *(Likewise, compiling `packet_router.lam` from `specs/009-bytes-slicing.md` `POS-04` with `laminar emit-c` multicasts `lam_bytes_t` sub-slices across `s1` and `s2` via `24`-byte value copies with `0` heap allocations.)*

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unknown Entry Procedure or Reactor Name (`E-CODEGEN-ENTRY-NOT-FOUND`)
- **Invalid Invocation (`frame_codec.lam` from `POS-01`)**:
  ```text
  laminar emit-c frame_codec.lam --entry missing_entry --diagnostics=text
  ```
- **Expected CLI Output (`--diagnostics=text`, exit code `1`)**:
  ```text
  FAIL [E-CODEGEN-ENTRY-NOT-FOUND] frame_codec.lam:1:1
    violation:  Requested entry procedure `missing_entry` was not found in compiled module `frame_codec.lam` (available procedures: `build_and_verify_frame`).
    repair:     (1) Pass a declared plain procedure name via `--entry build_and_verify_frame`; OR (2) omit `--entry` to emit library C99 (`EntryMode::Library`)
    blind_spot: Checks procedure/reactor symbol presence in the Stage-5 module, not host linker symbol availability for `extern proc`s.
  ```
- **Expected CLI Output (`--diagnostics=json`, exit code `1`, single-line JSONL on `stdout`)**:
  ```json
  {"code":"E-CODEGEN-ENTRY-NOT-FOUND","location":{"file":"frame_codec.lam","start_line":1,"start_col":1,"end_line":1,"end_col":1},"violation":"Requested entry procedure `missing_entry` was not found in compiled module `frame_codec.lam` (available procedures: `build_and_verify_frame`).","repair":["Pass a declared plain procedure name via `--entry build_and_verify_frame`","omit `--entry` to emit library C99 (`EntryMode::Library`)"],"blind_spot":"Checks procedure/reactor symbol presence in the Stage-5 module, not host linker symbol availability for `extern proc`s."}
  ```
  *(Analogously, invoking `laminar emit-c frame_codec.lam --reactor MissingReactor` on a reactor-free module fails with `E-CODEGEN-ENTRY-NOT-FOUND` and exit code `1`.)*

### NEG-02: Uninhabited Empty Type `0` or Non-Ground `Fn(...)` / `!Buf` in C99 Lowering (`E-CODEGEN-UNSUPPORTED`)
- **Invalid Input A (`empty_param.lam` — passes `laminar verify`, rejected by `laminar emit-c`)**:
  ```lam
  proc ex_falso(impossible: 0) -> Int {
    0
  }
  ```
- **Expected CLI Output A (`laminar emit-c empty_param.lam`, exit code `1`)**:
  ```text
  FAIL [E-CODEGEN-UNSUPPORTED] empty_param.lam:1:1
    violation:  Procedure `ex_falso` uses uninhabited empty type `0` in parameter `impossible_0 : 0`, which has no valid non-empty ISO C99 value representation.
    repair:     (1) Remove unreachable procedures or parameters typed at `0` before C99 code generation; OR (2) represent fallible states explicitly via `1 + A` (`Maybe(A)`) or `Bool`
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
  ```
- **Invalid Input B (Direct `emit_c_module` Call with Unlowered `PlainType::Fn` or `Shared(Resource("Buf"))`)**:
  Passing a raw `LpvmModule` or `CodegenExtern` containing `PlainType::Fn { .. }` or `!Buf` (`PlainType::shared(PlainType::resource("Buf"))`) returns `Err(vec![Diagnostic { code: "E-CODEGEN-UNSUPPORTED", .. }])` instructing the caller to run `canonicalize_flow_lpvm` for closures or keep linear `Buf` unshared (`Buf / Buf` lens or `freeze_buf(b) : !Bytes`).

### NEG-03: Returned-Lens or Non-Constructible Capability on Standalone `--entry` (`E-CODEGEN-UNSUPPORTED`)
- **Invalid Input (`nth_lens.lam` from `specs/004-surface-and-pipeline.md` `POS-02`, invoked with `--entry nth_buf`)**:
  ```text
  laminar emit-c nth_lens.lam --entry nth_buf --arg 'list[buf[10]]' --arg 0
  ```
- **Failure Trace**: `nth_buf` has surface return type `Buf / Buf` (`RetType::Flow`), which defunctionalizes into `nth_buf_get` and `nth_buf_put` threaded by a suspended `Zip(Buf)` residual and cannot execute as a standalone single-call `main()` entry point.
- **Expected CLI Output (`exit code 1`)**:
  ```text
  FAIL [E-CODEGEN-UNSUPPORTED] nth_lens.lam:9:1
    violation:  Cannot emit standalone `main()` (`EntryMode::ProcEntry`) for `nth_buf`: `nth_buf` returns a flow lens (`Buf / Buf`) defunctionalized into `nth_buf_get` / `nth_buf_put`.
    repair:     (1) Target a plain-returning wrapper procedure (e.g., `--entry write_ninety_nine`); OR (2) omit `--entry` to emit `EntryMode::Library` C99 exposing `lam_p_nth_buf_get` and `lam_p_nth_buf_put`
    blind_spot: Validates C99 type/ABI representability of `LPVM_L` signatures, not UB inside user-supplied C implementations of `lam_ext_*`.
  ```
  *(Similarly, targeting `--entry rotate` where `proc rotate(h: Handle) -> ClosedReceipt` takes a live `Handle` capability in `EntryMode::ProcEntry` fails with `E-CODEGEN-UNSUPPORTED`, repairing via `EntryMode::Library` C host linkage.)*

### NEG-04: Unbounded `i64` Overflow Rejected Statically by `emit-c --strict-i64` (`E-VERIFY-INT-OVERFLOW`) vs. Checked Runtime Trap
- **Input (`unbounded_scale.lam`)**:
  ```lam
  requires 0 <= x && 1 <= y
  proc add_unbounded(x: Int, y: Int) -> Int {
    x + y
  }
  ```
- **Case A — Static Rejection Under `--strict-i64` (`laminar emit-c unbounded_scale.lam --strict-i64`, exit code `1`)**:
  Stage 4 runs with `OverflowPolicy::StrictI64` (`specs/011-fixed-width-overflow.md` §2.4 & §4) and rejects `add_int(x_0, y_0 ; out_0)` statically with **`E-VERIFY-INT-OVERFLOW`** on `stdout` (emitting **zero** C99 code):
  ```text
  FAIL [E-VERIFY-INT-OVERFLOW] unbounded_scale.lam:2:1
    violation:  Primitive `add_int(x_0, y_0 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `x_0 = 1, y_0 = 9223372036854775807` yields `1 + 9223372036854775807 = 9223372036854775808` (`> 9223372036854775807`).
    repair:     (1) Strengthen `add_unbounded`'s `requires` contract to bound operands within `i64` range (excluding `x_0 = 1, y_0 = 9223372036854775807`); (2) guard `add_int` behind a `switch_cmp` range check before computing the result; OR (3) compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable
    blind_spot: Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
  ```
  ```json
  {"code":"E-VERIFY-INT-OVERFLOW","location":{"file":"unbounded_scale.lam","start_line":2,"start_col":1,"end_line":4,"end_col":2},"violation":"Primitive `add_int(x_0, y_0 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `x_0 = 1, y_0 = 9223372036854775807` yields `1 + 9223372036854775807 = 9223372036854775808` (`> 9223372036854775807`).","repair":["Strengthen `add_unbounded`'s `requires` contract to bound operands within `i64` range (excluding `x_0 = 1, y_0 = 9223372036854775807`)","guard `add_int` behind a `switch_cmp` range check before computing the result","compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable"],"blind_spot":"Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds."}
  ```
- **Case B — Deterministic Checked Runtime Trap Without `--strict-i64` (`AllowMathematical` Default)**:
  Invoking `laminar emit-c unbounded_scale.lam --entry add_unbounded --arg 1 --arg 9223372036854775807` succeeds at compile time (`exit code 0`), leaving `("add_unbounded", vec![], 0) ∉ overflow_safe` and emitting:
  ```c
  int64_t lam_p_add_unbounded(int64_t r_x_0, int64_t r_y_0) {
      int64_t r_out_0 = lam_add_i64_checked(r_x_0, r_y_0, "add_unbounded");
      return r_out_0;
  }
  ```
  Compiling with `cc -std=c99 -Wall -Wextra -Werror` (`0` warnings) and running the resulting binary traps deterministically before signed overflow can occur (**exit code `1`**, zero C99 undefined behavior, matching `laminar-lpvm`'s `EvalError::ArithmeticOverflow`):
  ```text
  LAMINAR RUNTIME TRAP [overflow]: integer overflow in `add_int` inside `add_unbounded`
  ```
  *(Likewise, `lam_div_i64_checked(INT64_MIN, -1, ...)` traps with `[overflow]` and `exit(1)` rather than raising hardware `SIGFPE` or C99 UB.)*

---

## Open Questions & Blind Spots

- **Open Question OQ-012-1 (Mutual Tail-Call Trampolining Across Multi-Procedure SCCs)**:
  §3.4 lowers **direct self-tail-recursion** (`callee == proc.name`) to `while (1)` in `O(1)` C stack space without compiler extensions. Mutually tail-recursive multi-procedure SCCs (`even(n) -> odd(n - 1) -> even(n - 2)`) continue to emit standard C99 function calls (`O(depth)` C stack frames, bounded by Stage-4 `decreases` proofs). If deep mutual state-machine dispatch is needed on stack-constrained embedded targets, a future pass can fuse mutual tail-recursive SCCs into a single tagged `switch` loop over the SCC's union frame.
- **Open Question OQ-012-2 (Epoch / Arena Scoping for Long-Running `freeze_buf` Daemons)**:
  In §2.3, static `b"..."` literals and empty `!Bytes` slices allocate `0` heap bytes, while non-empty dynamic `freeze_buf(b)` calls link `b.data` into `lam_rt_frozen_head` until `lam_rt_release_frozen()` runs at teardown. For long-running embedded reactor loops that repeatedly call `freeze_buf` across millions of tags without retaining old `!Bytes` values in persistent `state`, exposing an epoch-checkpoint or explicit reference-counted slab header strictly on dynamically frozen `!Bytes` (keeping linear `lam_buf_t` 100% refcount-free) is a clean future optimization.
- **Open Question OQ-012-3 (Optional Layer-2 / Layer-3 C99 Contract Wrapper Generation on `lam_ext_*`)**:
  In `crates/laminar-lpvm/` (`specs/007-host-ffi.md` & `specs/008-host-contract-monitors.md`), `invoke_host_checked` dynamically audits foreign `extern proc` callbacks against the Linear Ledger Equation (`E-FFI-LINEAR-VIOLATION`) and `ensures` postconditions (`E-FFI-CONTRACT-VIOLATION`). Generating optional `lam_monitored_ext_<slug>` C99 wrapper shims (`PreCallSnapshot` + `__int128` or two-word relational checks around `lam_ext_<slug>`) would bring identical Layer-3 blame attribution to raw C99 foreign functions.
- **Blind Spots**:
  1. **Unverified C Host Code Behind `lam_ext_*` & Library Preconditions**: While all Laminar-generated C99 is strictly conforming and free of signed-overflow, division-by-zero, uninitialized-read, and out-of-bounds undefined behavior when entered through verified `.lam` callers, foreign C functions linked against `extern ... lam_ext_*` prototypes lie outside `#![forbid(unsafe_code)]` Rust and can corrupt memory, alias `lam_buf_t.data`, or violate declared `ensures` postconditions; symmetrically, C callers invoking exported `EntryMode::Library` procedures directly must uphold declared `requires` contracts (e.g., non-zero divisors for elided `div_int`/`mod_int` fast paths, `specs/011-fixed-width-overflow.md` Blind Spot 2).
  2. **C Call-Stack Depth on Non-Self-Tail Recursion**: `decreases` variants in Stage 4 prove finite recursion depth over `ℤ`, not that available OS/RTOS stack bytes suffice for deep non-tail recursion (such as `nth_buf_get` / `nth_buf_put` over million-element linked lists).
  3. **Default `AllowMathematical` vs. `--strict-i64` Trade-Off**: Without `--strict-i64`, `laminar emit-c` accepts unbounded `Int` arithmetic and inserts `lam_*_i64_checked` runtime traps (`exit(1)` on `i64` overflow); callers requiring static compile-time proof that no `lam_*_i64_checked` trap can ever fire must pass `--strict-i64`.
  4. **Infallible Heap Allocation Assumption (`lam_trap_oom`)**: `alloc_buf`, `lam_buf_reserve`, `freeze_buf`, `pack_cons`, and `pack_zhere`/`pack_znext` abort deterministically via `lam_trap_oom` (`exit(1)`) if C `malloc`/`realloc` returns `NULL`, rather than surfacing fallible `1 + Buf` allocation to `.lam` source.
