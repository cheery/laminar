# Specification 013: Multi-Worker Parallel Reactor Tag Scheduler over 64-Bit `γ_N` Chain Masks

## Purpose

`CHARTER.md`, `docs/foundations.md` (**Seam B** and **Seam C**), `docs/roadmap.md` (**Bridge 1**), `DECISIONS.md` (`DEC-004`, `DEC-007`), and `specs/002-reactor-ownership.md` (§4.2) establish the static foundations for deterministic, data-race-free parallel execution of `Reactor⁰` topologies:

1. **Precomputed Parallelism Metadata Already Exists**: `analyze_causality` (`crates/laminar-reactor/src/causality.rs`) already rejects instantaneous cycles in `G_dep` / `γ_N(r_root)` (`E-REACTOR-CAUSALITY-CYCLE`), enforces pairwise-disjoint reactor state `S(r₁) ∩ S(r₂) = ∅` and disjoint writable port/action footprints across concurrent reactions (`E-REACTOR-PRIORITY-CONFLICT`, `E-REACTOR-LINEAR-FANOUT`, `E-REACTOR-LINEAR-MULTIWRITER`), and computes Kahn topological levels `l(n)`, greedy directed path-cover chain IDs `c(n) ∈ {0, ..., W - 1}`, inclusive 64-bit ancestor masks `chain_mask` (`i_anc(n)`), strict ancestor masks `anc_mask_strict(n)`, and `can_run_now(pending_mask, reaction)`.
2. **Sequential Single-Thread Execution Bottleneck**: Despite this static schedule metadata, `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`) executes every superdense tag `g = (t, m)` sequentially on a single thread by invoking the fully inlined whole-tag procedure `step_tag_<root>`. Furthermore, `HostRegistry` (`crates/laminar-lpvm/src/host.rs`) stores `!Send + !Sync` `FnMut` callbacks, `ExecState` allocates sequential linear resource IDs on a single mutable counter, and `laminar run` (`crates/laminar-cli/src/lib.rs`) exposes no worker-count control.
3. **Concurrency Soundness & Determinism Hazards**: Naively spawning threads over `γ_N` introduces five subtle failure modes that must be eliminated mathematically before implementation (`DEC-004`):
   - **Global level-barrier stalls or `K_{2,2}` bitmask deadlocks** if `M_pending` mixes same-level reactions instead of strictly lower levels `< l(n)`;
   - **Premature dispatch races when `W > 64`** if modulo-64 chain collisions clear a shared bit while another chain at the same level is still unfinished;
   - **Host-effect data races & history-dependent nondeterminism** if causally incomparable reactions concurrently invoke stateful `HostPurity::EffectRoot` `extern proc` callbacks (breaking `1`-vs-`N` trace identity even under mutex synchronization);
   - **Nondeterministic linear capability IDs** if parallel workers mint `Buf` / `Handle` / `ClosedReceipt` IDs from a shared atomic counter;
   - **Nondeterministic fault/trap reporting** if a higher-rank reaction faults faster in wall-clock time than a lower-rank reaction that also faults during the same tag.

This specification (card `C-035`, unlocking implementation cards `C-038` in `crates/laminar-lpvm/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/` and `C-040` in `crates/laminar-cli/`) defines:

1. **Pure-`std`, `#![forbid(unsafe_code)]` `std::thread::scope` Multi-Worker Tag Execution** dispatching ready reactions whenever `(M_pending(< l(n)) & anc_mask_strict(n)) == 0` (matching `laminar_reactor::can_run_now` and avoiding coarse global level barriers), with exact per-level chain-bucket refcounts making arbitrary `N > 64`, `W > 64` reaction graphs 100% race-free and deadlock-free.
2. **`HostRegistry` `Send + Sync` (`ParallelHostView`) & Parallel Effect-Race Discipline**: Preserving backward compatibility for single-threaded `FnMut` callbacks (`--threads 1`) and `Extern-Effect-Default` (`specs/007-host-ffi.md` §1.2), while enforcing pre-execution `E-FFI-NOT-THREAD-SAFE` and `E-FFI-PARALLEL-EFFECT-RACE` checks alongside full Layer-1/Layer-2 (`C-018`) and Layer-3 (`C-025`, `specs/008-host-contract-monitors.md`) boundary monitoring on every worker thread.
3. **Banach Fixed-Point Confluence, Reaction-Lane ID Canonicalization, and Canonical Fault Precedence**: Formal proof sketch establishing exact `1`-vs-`N` trace determinism across persistent state, root outputs, scheduled `Q_E` actions, linear resource ledgers, and runtime errors/traps.
4. **`ReactorSim::with_threads(n)` API & `laminar run --threads <N>` CLI Semantics** (default `1`, deterministic `1`-thread fast path, exit code `2` on invalid counts including `0`, and concrete implementation contracts for `C-038` and `C-040`).

---

## Formalism & Design

### 1. Pipeline Seam, `ParallelTagPlan`, and `#![forbid(unsafe_code)]` Architecture

#### 1.1 Preserving Whole-Tag `step_tag_<root>` Alongside Per-Reaction `parallel_lpvm`
In the existing 6-stage pipeline (`crates/laminar-pipeline/src/pipeline.rs` & `crates/laminar-pipeline/src/bridge.rs`), `laminar_reactor::compile_module` emits individual first-order reaction procedures `react_<name>` alongside `step_tag_<root>` and `join_*`. Subsequently, `specialize_reactor_step_tag` (`crates/laminar-pipeline/src/bridge.rs`) unfolds `react_*` and `join_*` into `step_tag_<root>` and prunes unreferenced `react_*` procedures before Stage 5 `Oct_≠` verification (`laminar_verify`).

Running `laminar_verify` on the specialized whole-tag `step_tag_<root>` is essential for cross-reactor relational proofs (e.g., `Conservation` proving `snd.sent - rcv.rcvd == 0` and erasing assertions inside downstream reactions that depend on upstream port writes). Conversely, multi-worker parallel execution must dispatch individual `react_<name>` procedures concurrently across `std::thread::scope` workers without altering `artifact.lpvm`, `laminar emit-lpvm`, `laminar emit-c`, `verified_summary_counts`, or `--threads 1` performance.

Therefore, `compile_and_verify` (`crates/laminar-pipeline/src/pipeline.rs`) retains a dedicated, translation-validated parallel dispatch artifact on `CompiledArtifact` whenever `ProgramUnit::reactors` is `Some`:

```text
  [Stage 1–2: Flow & Reactor Frontends]
         │  • Flow `LpvmModule` (canonicalized, pre-DCE)
         │  • Reactor `LpvmModule` BEFORE `specialize_reactor_step_tag` pruning
         │      (contains `react_<name>` for every `rid ∈ regular_order`,
         │       plus `_lifecycle_{startup,shutdown}_<rid>`)
         ├──────────────────────────────────────────────────────────┐
         ▼                                                          ▼
  [Stage 3–5: Whole-Tag Path (`artifact.lpvm`)]             [Parallel Snapshot (`parallel_lpvm`)]
    • `specialize_reactor_step_tag` -> `step_tag_<root>`      • Canonicalized `react_*` + pre-DCE
    • Stage 4 `verify_module` (pre-opt)                         Flow helpers + `_lifecycle_*`
    • Stage 5 `Oct_≠` HornVerify + Zeno + DCE                 • Stage 4 `verify_module` (trusted kernel)
    • Stage 6 `verify_module` (post-opt)                      • If `opts.verify_horn`: erase proven
                                                                `LpvmGoal::AssertCmp` (already proved
                                                                on whole-tag `step_tag_<root>` + Flow
                                                                procs) and re-run Stage 6 `verify_module`!
         │                                                          │
         ▼                                                          ▼
  [Stage 5.5: Host Bind Validation]
    • `validate_host_bindings` (always: `E-FFI-{BUILTIN-SHADOW, UNBOUND-EXTERN, SIG-MISMATCH}`)
    • `validate_parallel_host_bindings` (when `threads >= 2`: `E-FFI-{NOT-THREAD-SAFE, PARALLEL-EFFECT-RACE}`)
         │
         ▼
  [Stage 6: `ReactorSim`]
    • `threads == 1`: single-threaded `step_tag_<root>` fast path (`artifact.lpvm`, `0` threads)
    • `threads >= 2`: `std::thread::scope` multi-worker tag scheduler (`parallel_lpvm`, `M_pending & anc_mask_strict == 0`)
```

**Soundness Invariants of the Dual-Module Seam**:
1. **Unchanged Single-Thread & Codegen IR**: `artifact.lpvm`, `artifact.pre_opt_lpvm`, `artifact.overflow_safe`, `laminar emit-lpvm`, `laminar emit-c`, and `verified_summary_counts` are **bit-for-bit unchanged** by `C-038`.
2. **Trusted Kernel Translation Validation (`TV-1`..`TV-4`)**: `parallel_lpvm` passes `laminar_lpvm::verify_module(&parallel_lpvm, &extern_sigs)?` in both Stage 4 and (after assertion erasure when `opts.verify_horn == true`) Stage 6, keeping `parallel_lpvm` inside the same small trusted computing base (`specs/001-flow-to-lpvm.md` §2.2).
3. **Assertion-Erasure Equivalence**: When `opts.verify_horn == true`, Stage 5 has already proven every reachable `AssertCmp` in `step_tag_<root>` (which is the exact unfolding of all `react_*` calls) and every Flow helper `proc`, so erasing `AssertCmp` in `parallel_lpvm` preserves exact semantics. When `opts.verify_horn == false` (`CompileOptions::without_horn_verify()`), `AssertCmp` goals remain intact in `parallel_lpvm` so runtime `EvalError::AssertionFailed` fires identically on `1` vs `N` threads.
4. **Pure-`std`, Zero-`unsafe` Guarantee (`DEC-007`)**: Every crate in the workspace retains `#![forbid(unsafe_code)]`, `#![deny(missing_debug_implementations)]`, and zero external dependencies. Parallelism uses exclusively `std::thread::scope`, `std::sync::{Arc, Mutex, Condvar}`, and standard collections (`Vec`, `BTreeMap`, `BTreeSet`, `BinaryHeap`).

#### 1.2 Static `ParallelTagPlan` & `ReactionDispatchAbi`
Let `regular_order: Vec<ReactionNodeId>` be the canonical deterministic topological ordering of regular reactions (`verified.schedule.topological_order` filtered by excluding carrier-changing pure `startup` `1 / S_r` and pure `shutdown` `S_r / 1` lifecycle reactions, matching `TagLowerer::new` in `crates/laminar-reactor/src/lower.rs` and `StepTagAbi::from_verified` in `crates/laminar-pipeline/src/runtime.rs`).

Each regular reaction `rid = regular_order[topo_rank]` (`topo_rank ∈ 0..K`, where `K = regular_order.len()`) compiles to a precomputed, immutable `ReactionDispatchAbi` inside `ParallelTagPlan`:

```rust
/// Trigger input source for a regular reaction in `ParallelTagPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DispatchTriggerSource {
    Startup,
    Shutdown,
    Port {
        canon_port: PortNodeId,
        is_linear: bool,
        is_unit_erased: bool,
    },
    Action {
        action_slot: usize, // index into `StepTagAbi::triggered_actions`
        is_linear: bool,
        is_unit_erased: bool,
    },
}

/// Writable canonical port target for a regular reaction in `ParallelTagPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DispatchEffectTarget {
    pub canon_port: PortNodeId,
    /// `true` iff `Unrestricted(ty)` and `total_writers(canon_port) >= 2`
    /// (requires passing the previous `1 ⊕ A` port value as an input to `react_*`).
    pub is_multi_writer_shared: bool,
    pub is_linear: bool,
}

/// Static per-reaction dispatch metadata aligned with `lower_reaction_proc`
/// (`crates/laminar-reactor/src/lower.rs`) and `ScheduledReaction`
/// (`crates/laminar-reactor/src/causality.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactionDispatchAbi {
    /// Canonical index `0..K` in `regular_order` (sorted by `(level, id)`).
    pub topo_rank: usize,
    pub reaction_id: ReactionNodeId,
    pub qualified_name: String,
    /// Exact procedure name `react_<name>` inside `ParallelTagPlan::lpvm`.
    pub proc_name: String,
    /// Kahn topological level `l(n)` (`0` when `pred_γ(n) == ∅`).
    pub level: u32,
    /// Greedy path-cover chain ID `c(n) ∈ {0, ..., W - 1}`.
    pub chain_id: u32,
    /// Strict causal ancestor bitmask `bitwise_or_{p ∈ pred_γ(n)} i_anc(p)`.
    pub anc_mask_strict: u64,
    /// Inclusive 64-bit ancestor chain bitmask `i_anc(n) = (1 << (c(n) % 64)) | anc_mask_strict`.
    pub chain_mask: u64,
    /// Stateful instance slot in `StepTagAbi::stateful_instances`, if `state_flow` reads/writes state.
    pub state_slot: Option<usize>,
    /// Ordered trigger bindings matching `react_<name>`'s parameter ABI (`|T| == 1` unwrapped vs `|T| >= 2` `1 ⊕ A`).
    pub triggers: Vec<DispatchTriggerSource>,
    /// Canonical non-triggering source ports (`Unrestricted` `1 ⊕ A`).
    pub sources: Vec<PortNodeId>,
    /// Ordered writable effect ports matching `react_<name>`'s input/output ABI.
    pub effects: Vec<DispatchEffectTarget>,
    /// Ordered `StepTagAbi::scheduled_actions` indices matching `react_<name>`'s `ActQ` parameters.
    pub scheduled_action_slots: Vec<usize>,
    /// Non-builtin `extern proc` names transitively reachable from `proc_name` in `ParallelTagPlan::lpvm`.
    pub reachable_externs: BTreeSet<String>,
}

/// Immutable, `Send + Sync` parallel execution plan stored on `CompiledArtifact`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParallelTagPlan {
    /// Stage-6 translation-validated `LPVM_L` module containing `react_*`, Flow helpers, and `_lifecycle_*`.
    pub lpvm: LpvmModule,
    /// Regular reactions in canonical `regular_order` (`topo_rank = 0..K`).
    pub reactions: Vec<ReactionDispatchAbi>,
    /// Dense map `ReactionNodeId -> Option<topo_rank>` (None for carrier-changing lifecycle reactions).
    pub rank_of_reaction: Vec<Option<usize>>,
    /// Canonical upstream port table (`PortNodeId -> PortNodeId`, `0`-instruction wire aliasing).
    pub canonical_port: Vec<PortNodeId>,
    /// Regular-reaction indices grouped by exact Kahn level `0..=max_level` (for O(1) scan on bit clear).
    pub reactions_by_level: Vec<Vec<usize>>,
    /// Transitive causal ancestors `anc_star[topo_rank]` (indices `< topo_rank`) for Stage 5.5 effect-race checks.
    pub transitive_ancestors: Vec<BTreeSet<usize>>,
    /// Number of greedy chains `W = schedule.num_chains` (Dilworth upper bound on simultaneous width).
    pub num_chains: u32,
    /// Maximum Kahn level among regular reactions (`0` if empty).
    pub max_level: u32,
}
```

*(Lifecycle Reactions `constructive_startups` and `destructive_shutdowns`)*: Constructive `1 / S_r` `startup` reactions at `Tag::ORIGIN = (0, 0)` and destructive `S_r / 1` `shutdown` reactions at `g_end` continue to run sequentially on the coordinator thread in deterministic `topological_order` (before/after the regular-reaction `std::thread::scope` phase of that tag, identically to `crates/laminar-pipeline/src/runtime.rs`).

---

### 2. Lock-Free `M_pending(< L)` & 64-Bit `i_anc` / `anc_mask_strict` Dispatch (Arbitrary `N > 64`, `W > 64`)

#### 2.1 Why Naive Global `M_pending` Deadlocks on `K_{2,2}` and Why Per-Level Prefix Masks Solve It
Recall `ScheduledReaction` in `crates/laminar-reactor/src/causality.rs`:
- `level = l(n)` where `l(n) = 0` if `pred_γ(n) = ∅`, else `1 + max_{p ∈ pred_γ(n)} l(p)`.
- `chain_id = c(n) ∈ {0, ..., W - 1}` where each chain `c` is a directed path in `γ_N` (so every pair of reactions `u, v` on the same chain `c(u) = c(v)` satisfies `l(u) ≠ l(v)`).
- `self_chain_bit(n) = 1u64 << (c(n) % 64)`.
- `anc_mask_strict(n) = bitwise_or_{p ∈ pred_γ(n)} chain_mask(p)`.
- `chain_mask(n) = i_anc(n) = self_chain_bit(n) | anc_mask_strict(n)`.
- `can_run_now(pending_mask, n) = (pending_mask & n.anc_mask_strict) == 0`.

**Hazard of Unstratified `M_pending`**: If `M_pending` were computed as the OR of `self_chain_bit(u)` over *all* unfinished reactions `u` regardless of level, then in a 2×2 complete bipartite DAG `K_{2,2}` (`A(l=0,c=0), D(l=0,c=1) -> B(l=1,c=0), C(l=1,c=1)`), once `A` and `D` complete, `B` and `C` both have `anc_mask_strict = 0b11` while `M_pending = bit(B) | bit(C) = 0b11`, deadlocking both `B` and `C` permanently!

**Stratified Strict-Lower-Level Pending Masks `M_pending(< L)`**:
Following `specs/002-reactor-ownership.md` §4.2, define for each Kahn level `k ∈ {0, ..., max_level}`:
1. **Per-Level Bucket Refcounts** `pending_counts: Vec<[u32; 64]>` (`256` bytes per level):
   $$pending\_counts[k][b] := \bigl|\{\, u \in U_{\text{unfinished}} \mid l(u) = k \land (c(u) \bmod 64) = b \,\}\bigr|.$$
2. **Per-Level Active Chain Mask** `level_masks: Vec<u64>`:
   $$M_{\text{lvl}}[k] := \bigvee_{\substack{0 \le b < 64 \\ pending\_counts[k][b] > 0}} (1\text{u64} \ll b).$$
3. **Strict-Lower-Level Prefix Pending Mask** `prefix_pending: Vec<u64>`:
   $$M_{\text{pending}}(< 0) := 0, \qquad M_{\text{pending}}(< L) := \bigvee_{k = 0}^{L - 1} M_{\text{lvl}}[k] \quad (1 \le L \le l_{\max}).$$

**Exact Readiness Predicate (`O(1)` Bitwise Check)**:
An unscheduled regular reaction `n` at Kahn level `L = l(n)` is **causally ready** to dispatch whenever:
```rust
laminar_reactor::can_run_now(prefix_pending[n.level as usize], &schedule.reactions[n.reaction_id.0])
// i.e.: (M_pending(< l(n)) & anc_mask_strict(n)) == 0
```

**Equivalence of `anc_mask_strict` and `i_anc` (`chain_mask`) for `W <= 64`, and Advantage for `W > 64`**:
- **Lemma 2.1 (`W <= 64` Exact Identity)**: When `W <= 64`, chain bits `1u64 << c(u)` are injective. If any reaction `u` with `l(u) < l(n)` shares `c(u) == c(n)`, then because chain `c(n)` is a single directed path in `γ_N`, `u` is necessarily a strict causal ancestor of `n`, so `self_chain_bit(n) = self_chain_bit(u) ⊆ anc_mask_strict(n)`. Consequently, for all `W <= 64`:
  $$(M_{\text{pending}}(< l(n)) \mathbin{\&} i_{\text{anc}}(n)) = (M_{\text{pending}}(< l(n)) \mathbin{\&} \text{anc\_mask\_strict}(n)).$$
- **Lemma 2.2 (`W > 64` Modulo-64 Soundness & Higher Concurrency)**: When `W > 64`, two distinct chains `c₁ ≠ c₂` with `c₁ ≡ c₂ (mod 64)` can occupy the same Kahn level `k`.
  - Maintaining `pending_counts[k][b]` (clearing bit `b` in `M_lvl[k]` **iff** `pending_counts[k][b]` decrements from `1` to `0`) prevents a reaction on chain `c₁` from prematurely clearing bit `b` while a reaction on chain `c₂` at the same level `k` is still executing!
  - Testing `anc_mask_strict(n)` (`can_run_now`) rather than inclusive `i_anc(n)` avoids spurious false blocking of a chain head `n` (whose `anc_mask_strict(n)` does not include `c(n) % 64`) by an unrelated lower-level chain `c' ≡ c(n) (mod 64)`, while remaining 100% sound for every causal ancestor `a ->⁺ n` (since `l(a) < l(n)` and `self_chain_bit(a) ⊆ chain_mask(a) ⊆ anc_mask_strict(n)`!).
- **Lemma 2.3 (No Global Level Barriers)**: Suppose `A` (`l = 0, c = 0`) and slow reaction `S` (`l = 0, c = 1`) run concurrently, and `B` (`l = 1, c = 0`, `pred_γ(B) = {A}`) has `anc_mask_strict(B) = 0b01`. As soon as `A` finishes, `pending_counts[0][0]` hits `0`, `M_lvl[0]` drops to `0b10` (`S` only), and `M_pending(< 1) = 0b10`. Immediately, `(0b10 & 0b01) == 0` holds and `B` dispatches on a worker thread **while `S` at level `0` is still running** (`POS-01`).

#### 2.2 Theorem (Causality Soundness & Unconditional Deadlock-Freedom for All Finite Acyclic `γ_N`)
*For every finite acyclic reaction DAG `γ_N` of arbitrary vertex count `N >= 0` and chain count `W >= 0` (including `N > 64` and `W > 64`):*
1. **Causality Soundness**: *No reaction `n` is ever dispatched while any causal ancestor `a ->⁺ n` remains unfinished.*
   - *Proof*: Suppose `a ->⁺ n` is unfinished. By Kahn level monotonicity, `l(a) < l(n)`. Let `b = (c(a) % 64) as usize`. Because `a` is unfinished at level `l(a)`, `pending_counts[l(a)][b] >= 1`, so bit `b` is `1` in `M_lvl[l(a)]` and hence `1` in `M_pending(< l(n))`. By inductive definition of `chain_mask` and `anc_mask_strict`, `1u64 << b` is set in `chain_mask(a) ⊆ anc_mask_strict(n)`. Therefore `(M_pending(< l(n)) & anc_mask_strict(n)) != 0`, so `can_run_now` returns `false`. $\blacksquare$
2. **Deadlock-Freedom**: *While the set of unfinished reactions `U` below `earliest_fault_rank` is non-empty, at least one reaction in `U` satisfies `can_run_now` and is either queued or executing.*
   - *Proof*: Let `L_min = min_{u ∈ U} l(u)` be the minimum Kahn level of any unfinished reaction in `U`. Because every causal ancestor of `u ∈ U` has strictly smaller `topo_rank` (`< earliest_fault_rank`) and strictly smaller level (`< L_min`), zero reactions at any level `k < L_min` remain unfinished. Thus `∀k < L_min. M_lvl[k] == 0`, giving `M_pending(< L_min) == 0`. Hence every unfinished `u ∈ U` with `l(u) == L_min` satisfies `(0 & anc_mask_strict(u)) == 0` and is guaranteed ready! $\blacksquare$

#### 2.3 `std::thread::scope` Multi-Worker Dispatch Protocol (`#![forbid(unsafe_code)]`)
For a tag `g = (t, m)` with `requested_threads >= 2` and `K = plan.reactions.len()`:
1. **Effective Worker Count**: Let `effective_workers = requested_threads.min(plan.num_chains.max(1) as usize).min(K.max(1))`.
   - Because `W = plan.num_chains` is a chain cover of the poset `γ_N`, by Dilworth's theorem every antichain of simultaneously runnable reactions has size `<= W`. Spawning `effective_workers` scoped OS threads avoids creating idle threads on narrow graphs while saturating full graph width.
   - If `K == 0` or `effective_workers <= 1`, the tag executes directly on the coordinator thread (after Stage-5.5 parallel host checks have already passed) with zero OS thread spawn overhead.
2. **Shared Tag State (`Mutex<TagDispatchState>` + `Condvar`)**:
   - `TagDispatchState` holds `level_masks`, `pending_counts`, `prefix_pending`, `status: Vec<SlotStatus>` (`Pending | Queued | Dispatched | Completed | Skipped | Faulted`), `ready_queue: BinaryHeap<Reverse<usize>>` (min-heap on `topo_rank`), `active_workers: usize`, `earliest_fault_rank: usize`, `port_values: Vec<Option<RtVal>>` (initialized with normalized root inputs on root input ports and `port_absent()` on 0-writer / multi-writer canonical ports), `action_trigger_values: Vec<Option<RtVal>>` (from `popped_actions`), `state_slots: Vec<Option<RtVal>>`, `actq_slots: Vec<Option<RtVal>>` (all `RtVal::List(Vec::new())`), and `outcomes: Vec<Option<ReactionExecOutcome>>`.
   - **Tag Initialization**: Populate `pending_counts` and `level_masks` for all `K` reactions; compute `prefix_pending[0..=max_level]`; push every reaction `r` with `r.level == 0` (where `prefix_pending[0] == 0`) into `ready_queue` with `status[r.topo_rank] = Queued`.
3. **Scoped Worker Loop (`std::thread::scope`)**:
   - **Dequeue**: Lock `state_mu`. While `ready_queue` is empty: if all reactions with `topo_rank < earliest_fault_rank` have reached `{Completed, Skipped, Faulted}` (and `active_workers == 0` or no further `Pending` reactions exist below `earliest_fault_rank`), unlock and exit worker; else `cv.wait`. Pop `Reverse(topo_rank)`. If `topo_rank > earliest_fault_rank`, set `status[topo_rank] = Skipped` and loop.
   - **Absent Fast-Path (Inside Short Critical Section)**: Inspect trigger slots of `r`:
     - If **all** triggers in `r.triggers` are `Absent` (`RtVal::Inl(None)`): write `port_absent()` to every single-writer effect port of `r`, leave `state_slots`, multi-writer shared ports, and `actq_slots` untouched, store `outcomes[topo_rank] = Some(ReactionExecOutcome::Skipped)`, mark `Completed`, run **Bit-Clear & Wakeup** (step 5 below), and loop without spawning an `LPVM_L` evaluation!
   - **Exclusive Input Extraction**: If at least one trigger is `Present`:
     - **Zero-copy linear moves**: `.take()` `state_slots[slot]` (if `state_slot.is_some()`), `.take()` any linear trigger port/action (`is_linear == true`, unique reader by `E-REACTOR-LINEAR-FANOUT` & `E-REACTOR-LINEAR-UNTRIGGERED`), `.take()` multi-writer shared effect inputs (unique writer at this causal point by `[priority]`), and `.take()` `actq_slots[a_slot]` (unique scheduler at this causal point by `[priority]`).
     - **Unrestricted reads**: `.clone()` `Unrestricted` triggers and `sources` (scalars, booleans, or `O(1)` `Arc`-backed `BytesView`).
     - Mark `status[topo_rank] = Dispatched`, `active_workers += 1`, collect `entry_caps` from extracted `args`, and **drop the mutex guard**.
   - **Parallel Core Execution (Lock-Free)**:
     - Create worker-local `ExecState::new_for_lane(step_budget_per_tag, r.reaction_id.0 as u64)` seeded with `entry_caps` (only capabilities passed to `r`).
     - Run `eval_proc_in_state_with_parallel_host(&plan.lpvm, &r.proc_name, args, &mut local_state, parallel_host.as_ref(), &artifact.extern_contracts, contract_mode)`.
   - **Commit Reaction & Bit-Clear Wakeup**: Re-lock `state_mu`, decrement `active_workers`:
     - On `Ok(outputs)`: write back `state_slots`, `port_values`, `actq_slots`, store `outcomes[topo_rank] = Some(ReactionExecOutcome::Ok { steps, branches, ledger_delta })`, mark `Completed`.
     - On `Err(eval_err)`: store `outcomes[topo_rank] = Some(ReactionExecOutcome::Err { error: eval_err, steps })`, mark `Faulted`, and set `earliest_fault_rank = earliest_fault_rank.min(topo_rank)`.
     - **Update Masks**: Let `l = r.level as usize`, `b = (r.chain_id % 64) as usize`. Decrement `pending_counts[l][b] -= 1`. **Iff** `pending_counts[l][b] == 0`:
       1. Clear `level_masks[l] &= !(1u64 << b)`.
       2. Recompute `prefix_pending[L]` for `L = (l + 1)..=max_level` (`prefix_pending[L] = prefix_pending[L - 1] | level_masks[L - 1]`, `O(max_level)` bitwise ORs).
       3. For each level `L = (l + 1)..=max_level` and each `rank ∈ plan.reactions_by_level[L]` with `status[rank] == Pending && rank < earliest_fault_rank`:
          if `(prefix_pending[L] & plan.reactions[rank].anc_mask_strict) == 0`, set `status[rank] = Queued` and push `Reverse(rank)` to `ready_queue`.
     - Call `cv.notify_all()`.

---

### 3. `HostRegistry` Thread-Safety (`Send + Sync`) & Parallel Effect-Race Discipline

#### 3.1 Preserving Backward Compatibility While Adding Safe `Send + Sync` Host Handlers
In `crates/laminar-lpvm/src/host.rs`, `HostRegistry` currently stores `Box<dyn FnMut(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap>>`, which allows single-threaded callers and tests to capture `!Send + !Sync` state such as `Rc<RefCell<...>>`. To keep all existing single-threaded `HostRegistry` code 100% compatible while enabling `#![forbid(unsafe_code)]` multi-worker sharing, `HostEntry` adopts a two-variant safe handler enum:

```rust
type BoxedLocalHostFn =
    Box<dyn FnMut(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap>>;

type SharedSyncHostFn =
    Arc<dyn Fn(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap> + Send + Sync>;

enum HostHandler {
    /// Single-threaded `FnMut` callback (valid on `--threads 1` only).
    Local(BoxedLocalHostFn),
    /// Thread-safe `Fn + Send + Sync` callback shareable across `std::thread::scope` workers.
    Sync(SharedSyncHostFn),
}
```

- **Thread-Safe Shared View (`ParallelHostView: Send + Sync`)**:
  ```rust
  /// Immutable, `Send + Sync` projection of [`HostRegistry`] containing only
  /// `HostHandler::Sync` entries, contracts, and `ContractCheckMode` for lock-free
  /// concurrent worker invocation inside `std::thread::scope`.
  #[derive(Clone)]
  pub struct ParallelHostView {
      entries: BTreeMap<String, SyncHostEntry>,
      contracts: BTreeMap<String, ProcContracts>,
      contract_mode: ContractCheckMode,
  }
  ```
  Because every field of `ParallelHostView` (`BTreeMap`, `String`, `ExternSig`, `HostPurity`, `Arc<dyn Fn(...) + Send + Sync>`, `ProcContracts`, `ContractCheckMode`) is `Send + Sync`, Rust automatically derives `Send + Sync` for `ParallelHostView` with **zero `unsafe` code**.

- **Unified Layer-1/2/3 Host Boundary (`C-018` & `C-025`)**:
  Inside `crates/laminar-lpvm/src/host.rs`, `invoke_host_checked` abstracts over an internal `enum HostTarget<'a> { Mut(&'a mut HostRegistry), Shared(&'a ParallelHostView) }`. Every foreign call on a parallel worker executes the **exact same 7-step check sequence** (`specs/008-host-contract-monitors.md` §4.2):
  1. Input arity & `PlainType` check (`E-FFI-TYPE-MISMATCH`);
  2. Zero-copy `PreCallSnapshot::capture(&args)` (`O(m)`, 0 heap buffer clones) + `in_set = set(L_in)`;
  3. Optional entry `requires` check when `ContractCheckMode::RequiresAndEnsures` (`ContractBlame::Caller`);
  4. `HostCallCtx::new(&mut worker_exec_state, in_set)` -> `(sync_handler)(&mut ctx, args)` (`HostTrap`);
  5. Output arity & `PlainType` check (`E-FFI-TYPE-MISMATCH`);
  6. Layer-2 Host Call Linear Ledger Equation `(Ledger-1)`–`(Ledger-3)` (`E-FFI-LINEAR-VIOLATION`);
  7. Layer-3 `i128` `ensures` monitor (`E-FFI-CONTRACT-VIOLATION`, `ContractBlame::Host`).

- **Typed Sync Registration API on `HostRegistry` (`crates/laminar-lpvm/src/host.rs`)**:
  - `register_sync_raw<F>(sig: ExternSig, purity: HostPurity, handler: F) -> Result<(), Box<Diagnostic>>` where `F: Fn(&mut HostCallCtx<'_>, Vec<RtVal>) -> Result<Vec<RtVal>, HostTrap> + Send + Sync + 'static`
  - Typed Layer-1 sync wrappers mirroring existing adapters:
    - `register_sync_buf_lens_to_int(name, purity, f)` (`&mut HostBuf<'_> -> Result<i64, HostTrap>`)
    - `register_sync_buf_lens_to_unit(name, purity, f)` (`&mut HostBuf<'_> -> Result<(), HostTrap>`)
    - `register_sync_shared_bytes_to_int(name, purity, f)` (`SharedBytes -> Result<i64, HostTrap>`)
    - `register_sync_shared_bytes_to_unit(name, f)` (`SharedBytes -> Result<(), HostTrap>`, defaults to `EffectRoot`)
    - `register_sync_int_to_int(name, purity, f)` (`i64 -> Result<i64, HostTrap>`)
    - `register_sync_int_to_unit(name, f)` (`i64 -> Result<(), HostTrap>`, defaults to `EffectRoot`)
    - `register_sync_owned_buf_to_int(name, purity, f)` (`OwnedBuf -> Result<i64, HostTrap>`)
  - Query & projection helpers:
    - `pub fn is_sync(&self, name: &str) -> bool`
    - `pub fn build_parallel_view(&self, required_externs: &BTreeSet<String>, span_of: impl Fn(&str) -> Span) -> Result<ParallelHostView, Vec<Diagnostic>>`

#### 3.2 Stage-5.5 Parallel Host Safety & Effect-Race Rules (`Extern-Effect-Default` Preserved)
Recall `Extern-Effect-Default` (`specs/007-host-ffi.md` §1.2): every non-builtin `extern proc` defaults to `HostPurity::EffectRoot` unless the embedder explicitly classifies it as `HostPurity::Pure` or `HostPurity::PureObserver { carrier_in, carrier_out }`.

When executing `ReactorSim` with `threads >= 2`, Stage 5.5 (`validate_parallel_host_bindings(artifact, host)`) enforces two decidable rules **before tag step `0`** (in addition to standard `validate_host_bindings`):

1. **Rule `Parallel-Host-Sync` (`E-FFI-NOT-THREAD-SAFE`)**:
   Let `E_reg = ⋃_{r ∈ plan.reactions} r.reachable_externs` be the set of all non-builtin `extern proc`s transitively reachable from any regular reaction in `ParallelTagPlan`. For every `ext ∈ E_reg`, `host.is_sync(ext)` **must** hold. If `ext` was registered via a single-threaded `!Sync` `HostHandler::Local` adapter (`register_*`), Stage 5.5 rejects before step `0` with **`E-FFI-NOT-THREAD-SAFE`**.
2. **Rule `Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`)**:
   For each regular reaction `r ∈ plan.reactions`, define its reachable `EffectRoot` extern set:
   $$\text{EffExt}(r) := \{ \text{ext} \in r.\text{reachable\_externs} \mid \text{host.purity}(\text{ext}) = \text{Some}(\text{HostPurity::EffectRoot}) \}.$$
   For every ordered pair of regular reactions `(r₁, r₂)` with `r₁.topo_rank < r₂.topo_rank`:
   $$\text{If } \text{EffExt}(r_1) \neq \emptyset \;\land\; \text{EffExt}(r_2) \neq \emptyset, \quad \text{then } r_1.\text{topo\_rank} \in \text{plan.transitive\_ancestors}[r_2.\text{topo\_rank}] \text{ must hold.}$$
   - **Meaning**: All regular reactions that reach any `HostPurity::EffectRoot` foreign call must lie along a **single strict causal chain** in `γ_N` (trivially satisfied when `0` or `1` reaction reaches `EffectRoot`, or when effectful reactions are causally ordered via ports or reactor priorities).
   - If any two causally incomparable reactions `r₁ ∥ r₂` both reach an `EffectRoot` extern (even different extern names, since opaque external host state/I/O may alias!), Stage 5.5 rejects before step `0` with **`E-FFI-PARALLEL-EFFECT-RACE`**, reporting both reactions and their offending `EffectRoot` externs (`NEG-02`).
   - **Pure & PureObserver Concurrency**: Reactions reaching only `HostPurity::Pure` and `HostPurity::PureObserver` `Send + Sync` externs have `EffExt(r) = ∅` and run concurrently across incomparable branches with zero serialization (`POS-03`).
   - **Host Purity Determinism Contract**: An embedder opting a `Send + Sync` callback into `HostPurity::Pure` or `HostPurity::PureObserver` asserts that its return values and `&mut HostBuf` mutations depend solely on input values (never on wall-clock time, thread IDs, shared mutable counters, or the numeric value of opaque `HostBuf::id()` / `OwnedBuf::id()` capability IDs).

---

### 4. Banach Fixed-Point Confluence, Deterministic ID Canonicalization, and Fault Precedence

#### 4.1 Reaction-Local Capability ID Lanes & Canonical Commit Remapping
In `crates/laminar-lpvm/src/eval.rs`, `ExecState` assigns monotonic `u64` IDs (`1, 2, ...`) to every newly allocated `Buf`, `Handle`, and `ClosedReceipt`. If two concurrent workers shared an `AtomicU64` counter, OS thread scheduling would permute capability IDs nondeterministically across runs.

Laminar achieves **exact bit-for-bit ID identity with sequential `regular_order` execution** using disjoint reaction-local ID lanes and a single-threaded commit remapping pass:

1. **Tag-Local Lane Encoding (`ExecState::new_for_lane`)**:
   - Canonical pre-tag IDs live in `[1, 2^62 - 1]`.
   - During tag `g`, worker-local `ExecState` for reaction `rid` (`rid.0 < 2^31`) mints fresh capabilities with tag-local temporary ID:
     $$\text{tmp\_id}(\text{rid}, k) := (1\text{u64} \ll 63) \;\big|\; ((\text{rid}.0 \text{ as u64}) \ll 32) \;\big|\; k, \qquad k = 1, 2, \dots$$
   - **Pairwise Disjointness Invariant**: For any two distinct reactions `rid₁ ≠ rid₂` and any `k₁, k₂ ∈ [1, 2^32 - 1]`, `tmp_id(rid₁, k₁) ≠ tmp_id(rid₂, k₂)`, and both are disjoint from all pre-tag canonical IDs `< 2^62`. Thus if `r₁` mints `tmp_id(r₁, 1)` and moves it across a linear `OutLin(Buf)` port to downstream `r₂` in the same tag (where `r₂` freezes or frees it), zero ID collisions can ever occur with concurrent `r₃` minting `tmp_id(r₃, 1)` (`POS-02`).
   - Each worker-local `ExecState` records its ordered mint log `minted_order: Vec<(ResTag, u64)>` plus finalized sets `(frozen_bufs, freed_bufs, closed_handles, consumed_receipts)`.
2. **Deterministic Tag-Commit Canonicalization**:
   After `std::thread::scope` joins with zero faults, the coordinator iterates `rank = 0..K` in canonical `regular_order`:
   - For each `(res_tag, tmp)` in `outcomes[rank].minted_order`: allocate `canon = sim.exec_state.fresh_id()` (identical sequential counter to `--threads 1`!) and insert `remap.insert(tmp, canon)`.
   - Apply `remap` recursively to all post-tag `state_slots`, `root_outputs`, `actq_slots`, and each reaction's finalized sets (`frozen_bufs`, `freed_bufs`, `closed_handles`, `consumed_receipts`), merging deltas into `sim.exec_state` and concatenating `BranchRecord`s in canonical `regular_order`.
   - Enqueue `actq_slots` into `sim.event_queue` via `enqueue_scheduled_lists` in canonical `StepTagAbi::scheduled_actions` order (`items.into_iter().rev()`, identical to `crates/laminar-pipeline/src/runtime.rs`).

*(Overflow Guard)*: If `K >= 2^31` or a single reaction attempts to mint `>= 2^32` capabilities within one tag, `ExecState::new_for_lane` returns `EvalError::StepBudgetExceeded` cleanly (impossible in practice given `DEFAULT_STEP_BUDGET = 10_000`).

#### 4.2 Formal Proof Sketch: Banach Fixed-Point & `1`-vs-`N` Trace Confluence
**Theorem (Single-Tag Banach Fixed-Point & Multi-Worker Trace Equivalence)**:
*Let `M` be a verified `Reactor⁰` hierarchy with acyclic `γ_N`, passing Stage 5.5 (`validate_host_bindings` and `validate_parallel_host_bindings`), where all `HostPurity::Pure` / `PureObserver` callbacks satisfy the Host Purity Determinism Contract (§3.2). Then for every initial state, stimulus sequence `(g_i, ext_inputs_i)`, physical-action arrival sequence `(a_j, t_phys_j, payload_j)`, and any worker counts `N₁, N₂ >= 1`, `ReactorSim` produces identical `(TagStepRecord.tag, TagStepRecord.state_after, TagStepRecord.root_outputs, EventQueue, canonical linear resource sets)` and identical `ReactorSimError` on fault.*

**Proof Sketch**:
1. **Contracting Tag Operator $\Phi_g$ (Banach Fixed-Point)**:
   Fix a superdense tag `g = (t, m)` and pre-tag configuration $\sigma_0 = (S_{g-}, I_g, A_g)$. Let $\mathcal{V}_g$ be the finite space of reaction output valuations assigning each `n ∈ regular_order` either $\bot$ (uncomputed) or its computed reaction output tuple `(s_out, ports_out, actqs_out, delta)`. Equip $\mathcal{V}_g$ with the ultrametric over Kahn depth $l(n) \in \{0, \dots, l_{\max}\}$:
   $$d(x, y) := \begin{cases} 0 & \text{if } x = y, \\ 2^{-\min\{ l(n) \mid x(n) \neq y(n) \}} & \text{otherwise.} \end{cases}$$
   Define $\Phi_g : \mathcal{V}_g \to \mathcal{V}_g$ so $\Phi_g(x)(n)$ evaluates reaction `n` deterministically from $\sigma_0$ and $\{ x(p) \mid p \in \text{pred}_\gamma(n) \}$. Because every predecessor `p ∈ pred_γ(n)` satisfies `l(p) < l(n)` strictly, whenever $x$ and $y$ agree on all levels $< k$ ($d(x, y) \le 2^{-k}$), $\Phi_g(x)$ and $\Phi_g(y)$ receive identical inputs at level $k$ and therefore agree on all levels $\le k$ ($d(\Phi_g(x), \Phi_g(y)) \le 2^{-(k+1)} = \frac{1}{2} d(x, y)$). Thus $\Phi_g$ is a $\frac{1}{2}$-contraction on the complete metric space $(\mathcal{V}_g, d)$, possessing a **unique** fixed point $v_g^* = \Phi_g^{l_{\max}+1}(\bot)$.
2. **Pairwise Footprint Disjointness (Mazurkiewicz Independence $n_1 \mathrel{I} n_2$)**:
   Define two distinct reactions $n_1 \neq n_2$ as **causally independent** ($n_1 \mathrel{I} n_2$) iff $n_1 \not\to^+ n_2$ and $n_2 \not\to^+ n_1$ in `γ_N`. For any $n_1 \mathrel{I} n_2$:
   - *(State)* `state_slot(n₁) ≠ state_slot(n₂)` (or both `None`): two stateful reactions in the same reactor must hold distinct `Priority::Ordered` values (`E-REACTOR-PRIORITY-CONFLICT`), inducing a `[priority]` edge in `γ_N`.
   - *(Ports)* `D^∨(n₁) ∩ D^∨(n₂) = ∅` (linear ports have `|Writers| <= 1` by `E-REACTOR-LINEAR-MULTIWRITER`; multi-writer shared ports require `[priority]` edges) and `D^∨(n₁) ∩ D(n₂) = ∅` (else an `[effect] -> [wire]* -> [trigger|source]` edge orders `n₁ -> n₂` in `γ_N`).
   - *(Action Queues)* `H(n₁) ∩ H(n₂) = ∅` (sibling reactions sharing an action cannot be `stateless` by `E-REACTOR-PRIORITY-CONFLICT`, inducing a `[priority]` edge).
   - *(Linear Capabilities)* Pre-tag linear capabilities moved into `n₁` and `n₂` are disjoint (`E-REACTOR-LINEAR-FANOUT`, disjoint state slots); freshly minted capabilities occupy disjoint lanes `tmp_id(n₁, ·) ∩ tmp_id(n₂, ·) = ∅`.
   - *(Host FFI)* By Rule `Parallel-Effect-Serial` (`E-FFI-PARALLEL-EFFECT-RACE`), at most one of `n₁, n₂` reaches any `HostPurity::EffectRoot` extern; the other calls only deterministic `Pure` / `PureObserver` callbacks, so their host evaluations commute identically.
3. **Diamond Confluence Across All Schedule Linearizations**:
   By Theorem 2.2 (Causality Soundness), every runtime execution trace of the `N`-worker scheduler induces a topological linearization $\pi_N$ of `γ_N`. Any two linearizations $\pi_1$ (`regular_order`) and $\pi_N$ of the same finite DAG differ by a finite sequence of adjacent swaps of causally independent pairs $n_1 \mathrel{I} n_2$. Because independent reactions commute on `(state_slots, port_values, actq_slots, host_effects, lane-tagged ledgers)`, $\pi_N$ computes the exact unique fixed point $v_g^*$. Finally, single-threaded commit remapping (§4.1) assigns canonical capability IDs and enqueues `Q_E` entries in identical `regular_order` / `scheduled_actions` order.
4. **Inductive Multi-Tag Equivalence**:
   Because `state_after`, `root_outputs`, `Q_E`, and canonical capability ledgers are identical after tag `g_i`, the earliest next tag `g_{i+1}` popped from `Q_E` (and all `clamp_physical_floor` decisions) are identical across all `N >= 1`. By induction over tags `g_0 < g_1 < ...`, the complete `ReactorSimTrace` is trace-identical across `1` vs `N` workers. $\blacksquare$

#### 4.3 Downward-Closed Prefix Fault Precedence (`1`-vs-`N` Error Determinism)
When one or more reactions fault during tag `g` (`EvalError::HostTrap`, `HostContractViolation`, `HostLinearityViolation`, `HostTypeMismatch`, `DivisionByZero`, `ArithmeticOverflow`, `IndexOutOfBounds`, `AssertionFailed`, `StepBudgetExceeded`, etc.):

- **Canonical Fault Rank**: Define `r* ∈ {0, ..., K - 1}` as the smallest `topo_rank` of any reaction that faults (or trips cumulative `step_budget_per_tag`) under sequential `regular_order` execution of tag `g`.
- **Parallel Cancellation Bound**: Whenever a worker records a fault at `topo_rank = f`:
  1. Update `earliest_fault_rank = min(earliest_fault_rank, f)`.
  2. **Suppress** any unstarted reaction `m` with `m.topo_rank > earliest_fault_rank` (never dispatch `m`; mark `Skipped`).
  3. **Complete** all remaining reactions `u` with `u.topo_rank < earliest_fault_rank`. Because `regular_order` is topological, `{ u | u.topo_rank < earliest_fault_rank }` is **downward-closed** in `γ_N`: every causal ancestor of `u` also has rank `< earliest_fault_rank`, so `u` never depends on any faulted reaction!
- **Proof of Exact Error Identity**: By induction on rank `< r*`, no reaction with rank `< r*` ever faults, so `earliest_fault_rank` can never fall below `r*`. Thus `r*` is never suppressed, executes on identical inputs as `--threads 1`, and records the exact error `e*` (setting `earliest_fault_rank = r*`). At tag commit, scanning `rank = 0..K` in `regular_order` with cumulative step counter `acc_steps`:
  - For each `rank`:
    - If `outcomes[rank]` is `Err { error, steps }`: if `acc_steps + steps > step_budget_per_tag` and `!matches!(error, EvalError::StepBudgetExceeded { .. })`, return `StepBudgetExceeded { budget: step_budget_per_tag }`; else return `ReactorSimError::Eval { tag, source: error }`!
    - If `outcomes[rank]` is `Ok { steps, .. }`: `acc_steps += steps`; if `acc_steps > step_budget_per_tag`, return `ReactorSimError::Eval { tag, source: EvalError::StepBudgetExceeded { budget: step_budget_per_tag } }`!
  - On any fault, `sim.last_tag`, `sim.event_queue`, and `sim.cached_state` are **not** advanced (matching `--threads 1` atomic tag failure, `NEG-04`).

*(Note on `exec_trace.steps` Across `1` vs `N`)*: Because `step_tag_<root>` (`--threads 1`) unfolds `react_*` and statically folds known sum tags (`reduce_known_sums_in_proc`), its internal interpreter goal count `exec_trace.steps` can be slightly smaller than the un-inlined per-reaction sum in `parallel_lpvm`, whereas all semantic trace components (`tag`, `state_after`, `root_outputs`, `Q_E`, `live_bufs`, `frozen_bufs`, `freed_bufs`, `live_handles`, `closed_handles`, and `laminar run` stdout) are bit-for-bit identical; see `OQ-013-2`.

---

### 5. `ReactorSim` Parallel API, `--threads <N>` CLI Semantics, and `C-038` / `C-040` Contracts

#### 5.1 Constants, Diagnostics, and Rust API Contracts (`C-038`)

| Crate / File | Additions / Updates for `C-038` |
| :--- | :--- |
| `crates/laminar-lpvm/src/host.rs` | Add `E_FFI_NOT_THREAD_SAFE = "E-FFI-NOT-THREAD-SAFE"`; upgrade `HostEntry` to `HostHandler::{Local, Sync}`; add `register_sync_raw`, typed `register_sync_*` helpers, `is_sync`, `ParallelHostView` (`Send + Sync`), and `build_parallel_view`; generalize `invoke_host_checked` over `HostTarget::{Mut, Shared}`. |
| `crates/laminar-lpvm/src/eval.rs` | Add `ExecState::new_for_lane(step_budget: usize, lane_id: u64)` + `ExecState::take_lane_delta() -> LaneLedgerDelta` + `ExecState::apply_remapped_delta(...)`; add `eval_proc_in_state_with_parallel_host(...)` taking `Option<&ParallelHostView>`; add `remap_rtval_ids(&mut RtVal, &BTreeMap<u64, u64>)`. |
| `crates/laminar-reactor/src/causality.rs` | Add helper `CausalitySchedule::transitive_ancestors(&self) -> Vec<BTreeSet<ReactionNodeId>>` (or compute in `laminar-pipeline`) and keep `can_run_now(pending_mask, reaction)` unchanged. |
| `crates/laminar-pipeline/src/bridge.rs` | Snapshot canonicalized `react_*` procedures prior to `specialize_reactor_step_tag` pruning; build `ParallelTagPlan` (including `reachable_externs` via call-graph BFS over `parallel_lpvm`) and erase proven `AssertCmp` in `parallel_lpvm` when `verify_horn == true`. |
| `crates/laminar-pipeline/src/pipeline.rs` | Add `pub parallel_plan: Option<ParallelTagPlan>` on `CompiledArtifact`; add `E_FFI_PARALLEL_EFFECT_RACE = "E-FFI-PARALLEL-EFFECT-RACE"`, `E_SCHED_INVALID_THREADS = "E-SCHED-INVALID-THREADS"`, and `validate_parallel_host_bindings(artifact: &CompiledArtifact, host: &HostRegistry) -> Result<ParallelHostView, Vec<Diagnostic>>`. |
| `crates/laminar-pipeline/src/runtime.rs` | Add `DEFAULT_SCHEDULER_THREADS: usize = 1`, `MAX_SCHEDULER_THREADS: usize = 256`; add `ReactorSim::with_threads(mut self, threads: usize) -> Result<Self, ReactorSimError>` and `ReactorSim::threads(&self) -> usize`; add `ReactorSimError::InvalidThreadCount { requested: usize, max_supported: usize }` and `ReactorSimError::ParallelHostRejected { diagnostics: Vec<Diagnostic> }`; implement `execute_regular_tag_parallel(...)` using `std::thread::scope` when `self.threads >= 2`. |

**Diagnostic Code Summary (Zero Collisions with Specifications 001–012 or Specification 014 (`C-036`))**:
- **`E-FFI-NOT-THREAD-SAFE`**: Reachable non-builtin `extern proc` bound via `!Sync` `HostHandler::Local` under `threads >= 2`.
- **`E-FFI-PARALLEL-EFFECT-RACE`**: Two causally incomparable regular reactions (`r₁ ∥ r₂` in `γ_N`) both reach a `HostPurity::EffectRoot` non-builtin `extern proc` under `threads >= 2`.
- **`E-SCHED-INVALID-THREADS`**: Structured diagnostic code for `ReactorSimError::InvalidThreadCount` when rendered via `ReactorSimError::to_diagnostic` (Rust API); CLI invalid `--threads` flags exit with code `2` on `stderr` per §5.2.

#### 5.2 `--threads <N>` CLI Semantics (`C-040`, `crates/laminar-cli/src/lib.rs`)
Extend `laminar run` in `crates/laminar-cli/src/lib.rs`:

```text
laminar run <file.lam> --reactor <Name> [--steps <M>] [--threads <N>] [--package-root <dir>] [--strict-i64] [--diagnostics=text|json]
```

| Case | CLI Behavior | Exit Code | Stream |
| :--- | :--- | :---: | :--- |
| `--threads` omitted | Defaults to `DEFAULT_SCHEDULER_THREADS = 1` (single-threaded `step_tag_<root>` fast path). | `0` / `1` | `stdout` |
| `--threads 1` or `--threads=1` | Explicit single-threaded `step_tag_<root>` fast path (`0` OS threads spawned). | `0` / `1` | `stdout` |
| `--threads N` (`2 <= N <= 256`) | Runs `validate_parallel_host_bindings`, configures `sim.with_threads(N)`, executes parallel `std::thread::scope` scheduler; emits **byte-identical** `stdout` to `--threads 1`. | `0` / `1` | `stdout` |
| `--threads 0` or `--threads=0` | `CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)` | `2` | `stderr` |
| `--threads <non-uint>` or `> 256` | `CLI ERROR: invalid --threads <raw> (expected positive integer in 1..=256)` | `2` | `stderr` |
| `--threads` missing value | `CLI ERROR: missing thread count after --threads` | `2` | `stderr` |
| `--threads <N>` with `--entry <proc>` | `CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>` | `2` | `stderr` |
| `--threads <N>` on `check`/`verify`/`emit-lpvm`/`emit-c` | `CLI ERROR: unknown option ...` (or `--threads is only valid with laminar run --reactor <Name>`) | `2` | `stderr` |
| `E-FFI-NOT-THREAD-SAFE` or `E-FFI-PARALLEL-EFFECT-RACE` under `--threads >= 2` | Renders structured `Diagnostic` (`--diagnostics=text|json`) before tag step `0`. | `1` | `stdout` |

---

## Positive Examples

### POS-01: Diamond `!Bytes` Multicast Fan-Out with Non-Barrier `M_pending(< L)` Dispatch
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
      ~ticks := ticks + 1;
      set(~aux_out, ticks);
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
      set(~out, n * 10);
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
      set(~out, n + 100);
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
      ~total := total + va + vb;
      set(~sum, total);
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
- **Static `γ_N(Router)` Schedule & Non-Barrier Bitmask Trace**:

  | `topo_rank` | Reaction | Level `l(n)` | Chain `c(n)` | `self_bit` | `anc_mask_strict` | `i_anc` (`chain_mask`) |
  | :---: | :--- | :---: | :---: | :---: | :---: | :---: |
  | `0` | `framer.emit` | `0` | `0` | `0b001` | `0b000` | `0b001` |
  | `1` | `slow.work` | `0` | `1` | `0b010` | `0b000` | `0b010` |
  | `2` | `hasher.run` | `1` | `0` | `0b001` | `0b001` | `0b001` |
  | `3` | `metrics.run` | `1` | `2` | `0b100` | `0b001` | `0b101` |
  | `4` | `agg.combine` | `2` | `0` | `0b001` | `0b101` | `0b101` |

  1. **Tag `(0, 0)` start**: `M_lvl = [0b011, 0b101, 0b001]`, `prefix_pending = [0b000, 0b011, 0b111]`. `framer.emit` (`0`) and `slow.work` (`1`) dispatch immediately on Workers 1 & 2.
  2. **`framer.emit` finishes while `slow.work` is STILL running**: `pending_counts[0][0]` drops `1 -> 0` $\implies$ `M_lvl[0] = 0b010`, `prefix_pending = [0b000, 0b010, 0b111]`.
     - For `hasher.run` (`l = 1`): `(0b010 & 0b001) == 0` $\implies$ **dispatches immediately!**
     - For `metrics.run` (`l = 1`): `(0b010 & 0b001) == 0` $\implies$ **dispatches immediately in parallel with both `hasher.run` and `slow.work` (zero global level barrier)!**
     - Both read the same `O(1)` `Arc<[i64]>` `BytesView` with zero locks and zero copies.
  3. **`hasher.run` and `metrics.run` finish**: `M_lvl[1]` drops to `0b000`, `prefix_pending[2] = 0b010 | 0b000 = 0b010`.
     - For `agg.combine` (`l = 2`): `(0b010 & 0b101) == 0` $\implies$ **dispatches even if `slow.work` is still running at `l = 0`!**
- **Expected CLI Output (Identical Across `--threads 1`, `--threads 2`, `--threads 4`, exit code `0`)**:
  ```text
  OK: Router completed 1 tag step(s) through (0, 0)
    state slow.ticks = 1
    state agg.total = 122
    last output aux = Present(1)
    last output sum = Present(122)
    live_bufs = 0, leaked = 0
  ```

### POS-02: Parallel Dual Linear `Buf` Pipelines with Deterministic Lane-ID Canonicalization
- **Scenario**: Two independent 1-to-1 linear `Buf` pipelines (`pipe_a`: `ProdA -> ConsA`, `pipe_b`: `ProdB -> ConsB`) instantiated inside `DualPipe`. At `(0, 0)`:
  - `pipe_a.prod` (`rid = 0, topo_rank = 0, l = 0, c = 0`) allocates `Buf` via `alloc_buf(10)` and sends it via `OutLin(Buf)` to `pipe_a.cons` (`rid = 2, topo_rank = 2, l = 1, c = 0`), which runs `checksum_and_free`.
  - `pipe_b.prod` (`rid = 1, topo_rank = 1, l = 0, c = 1`) concurrently allocates `Buf` via `alloc_buf(20)` and sends it via `OutLin(Buf)` to `pipe_b.cons` (`rid = 3, topo_rank = 3, l = 1, c = 1`), which runs `checksum_and_free`.
- **Lane-ID & Commit Remapping Trace (`--threads 2`, even if Worker 2 finishes `pipe_b` before Worker 1 starts `pipe_a`)**:
  1. Worker 2 runs `pipe_b.prod` (`rid = 1`): mints `tmp_id(1, 1) = 0x8000_0001_0000_0001`, moves `RtVal::Buf` with zero cloning into `port_values[pipe_b.pkt]`. Worker 2 immediately runs `pipe_b.cons` (`rid = 3`), moving `tmp_id(1, 1)` out via `.take()` and recording `freed_bufs = {0x8000_0001_0000_0001}`.
  2. Worker 1 runs `pipe_a.prod` (`rid = 0`): mints `tmp_id(0, 1) = 0x8000_0000_0000_0001`, moves into `port_values[pipe_a.pkt]`; `pipe_a.cons` (`rid = 2`) records `freed_bufs = {0x8000_0000_0000_0001}`.
  3. **Tag Commit (canonical `regular_order` `0, 1, 2, 3`)**:
     - `rank 0` (`pipe_a.prod`): `remap[0x8000_0000_0000_0001] = 1`.
     - `rank 1` (`pipe_b.prod`): `remap[0x8000_0001_0000_0001] = 2`.
     - `rank 2` & `rank 3`: apply `remap` to `freed_bufs` $\implies$ `sim.exec_state.freed_bufs == [1, 2]`, `live_bufs == []`.
- **Result**: `state_after`, `root_outputs`, and canonical `ExecTrace` IDs (`freed_bufs = [1, 2]`) are bit-for-bit identical across `1`, `2`, and `4` workers.

### POS-03: Concurrent `Send + Sync` `PureObserver` / `Pure` Foreign Callbacks Feeding a Single Chained `EffectRoot` Sink
- **Source (`parallel_host_pipeline.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc crc32_buf(b: Buf / Buf) -> Int
    ensures 0 <= result && len(post(b)) == len(b);
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc score_bytes(pkt: !Bytes) -> Int
    ensures 0 <= result;
  extern proc emit_summary(total: Int) -> 1;
  ```
  Topology: `LeftBranch` (`l = 0, c = 0`, calls `crc32_buf` + `freeze_buf`) and `RightBranch` (`l = 0, c = 1`, calls `score_bytes`) run concurrently and wire their `Int` outputs into `Sink` (`l = 1, c = 0`, calls `emit_summary`).
- **Safe-Rust `HostRegistry` Setup (`#![forbid(unsafe_code)]`)**:
  ```rust
  let emitted: Arc<Mutex<Vec<i64>>> = Arc::new(Mutex::new(Vec::new()));
  let mut host = HostRegistry::new();

  // `PureObserver` `Buf / Buf -> Int` (carrier_in = 0, carrier_out = 1): parallel-safe!
  host.register_sync_buf_lens_to_int(
      "crc32_buf",
      HostPurity::PureObserver { carrier_in: 0, carrier_out: 1 },
      |_ctx, buf: &mut HostBuf<'_>| {
          let sum: i64 = buf.as_slice().iter().map(|&w| w.abs()).sum();
          Ok(sum)
      },
  )?;

  // `Pure` `!Bytes -> Int`: parallel-safe!
  host.register_sync_shared_bytes_to_int(
      "score_bytes",
      HostPurity::Pure,
      |_ctx, pkt: SharedBytes| Ok(pkt.len() as i64 * 10),
  )?;

  // `EffectRoot` `Int -> 1`: appears ONLY in `Sink` (causal chain of length 1 -> zero races!).
  let emitted_cl = Arc::clone(&emitted);
  host.register_sync_int_to_unit("emit_summary", move |_ctx, total: i64| {
      emitted_cl.lock().expect("unpoisoned").push(total);
      Ok(())
  })?;
  ```
- **Verification & Execution (`sim.with_threads(4)?.run_timed_with_host(..., &mut host)`)**:
  1. `validate_parallel_host_bindings` verifies all 3 externs are `HostHandler::Sync` and checks `EffExt`: `EffExt(LeftBranch) = ∅`, `EffExt(RightBranch) = ∅`, `EffExt(Sink) = {"emit_summary"}` (cardinality `1` $\implies$ strictly ordered chain, passes!).
  2. `LeftBranch` and `RightBranch` execute concurrently on separate threads, each checking Layer-2 ledger conservation and Layer-3 `i128` `ensures` (`0 <= result`, `len(post(b)) == len(b)`) lock-free.
  3. `Sink` runs only after both complete, pushing the identical `total` into `emitted` on `1`, `2`, and `4` workers.

### POS-04: Wide `N > 64`, `W > 64` Reaction Graph (`W = 70`, `N = 140`) with Per-Level Modulo-64 Bucket Refcounts
- **Scenario**: A container reactor instantiates `70` independent 2-stage child pipelines `p_0` .. `p_69` (`p_k.stage0 -> p_k.stage1`, `N = 140` reactions, `max_level = 1`, `W = 70` chains `c(p_k.*) = k`).
  - Chains `c = 0` (`p_0`) and `c = 64` (`p_64`) both map to bit `b = 0` (`0 % 64 == 64 % 64 == 0`).
  - Chains `c = 1..5` and `c = 65..69` similarly collide on bits `1..5`.
- **Trace of `pending_counts` & `M_pending(< 1)` on `4` Workers**:
  1. At tag start: `pending_counts[0][0] = 2` (for `p_0.stage0` and `p_64.stage0`), `M_lvl[0] = u64::MAX`, `M_pending(< 1) = u64::MAX`. All 70 level-`0` reactions (`M_pending(< 0) == 0`) enter `ready_queue`.
  2. Suppose `p_0.stage0` completes while `p_64.stage0` is still executing on another core:
     - `pending_counts[0][0]` decrements `2 -> 1` (`> 0`), so bit `0` in `M_lvl[0]` stays `1`!
     - `p_64.stage1` (`anc_mask_strict = 1u64 << 0`) therefore **cannot** prematurely execute before `p_64.stage0` finishes (no data race!). `p_0.stage1` conservatively waits until `p_64.stage0` also finishes.
  3. Meanwhile, any non-colliding chain `p_10` (`b = 10`, `pending_counts[0][10] == 1`) clears bit `10` immediately upon `p_10.stage0` completion, dispatching `p_10.stage1` right away without waiting for other level-`0` chains!
  4. When `p_64.stage0` completes, `pending_counts[0][0]` decrements `1 -> 0`, clearing bit `0` in `M_lvl[0]` and `M_pending(< 1)`, immediately dispatching both `p_0.stage1` and `p_64.stage1`.
  5. By Theorem 2.2, zero deadlocks and zero causality violations occur for any `N, W`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Non-`Sync` (`FnMut` / `Rc<RefCell<...>>`) Host Callback Under `--threads 2` (`E-FFI-NOT-THREAD-SAFE`)
- **Invalid Setup**:
  An embedder binds `crc32_buf` using the single-threaded `FnMut` adapter `host.register_buf_lens_to_int("crc32_buf", move |_ctx, b| { ... })` (`HostHandler::Local`) and executes a reactor with `sim.with_threads(2)` or `laminar run router.lam --reactor Router --threads 2`.
- **Expected Structured Diagnostic (Stage 5.5, before step `0`, exit code `1` on `stdout`)**:
  ```text
  FAIL [E-FFI-NOT-THREAD-SAFE] router.lam:1:1
    violation:  External procedure `crc32_buf` reachable from regular reaction `left.run` is registered with a single-threaded (`!Sync` `FnMut`) handler in `HostRegistry`, which cannot be shared safely across 2 worker threads under `#![forbid(unsafe_code)]`.
    repair:     (1) Register `crc32_buf` with a `Send + Sync` `Fn` handler via `HostRegistry::register_sync_buf_lens_to_int` (or `register_sync_raw`); OR (2) run the reactor single-threaded with `--threads 1` (`ReactorSim::with_threads(1)`).
    blind_spot: Enforces Rust `Send + Sync` handler safety before step `0`; does not inspect whether a `Send + Sync` closure internally uses non-deterministic OS entropy or wall-clock time.
  ```

### NEG-02: Concurrent Unordered `EffectRoot` Host Calls Across Incomparable Reactions (`E-FFI-PARALLEL-EFFECT-RACE`)
- **Invalid Input (`effect_race.lam`)**:
  ```lam
  extern proc record_audit_seq(seq: Int) -> Int; // defaults to `HostPurity::EffectRoot`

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
  Both `a.run` (`l = 0, c = 0`) and `b.run` (`l = 0, c = 1`) are causally incomparable (`a.run ∥ b.run` in `γ_N(RacyPair)`), and `record_audit_seq` is registered with `register_sync_int_to_int` under default `HostPurity::EffectRoot` (`Extern-Effect-Default`). Running with `threads = 2` could race `audit_log.push(10)` vs `audit_log.push(20)`, producing `a.last = 2, b.last = 1` instead of `--threads 1`'s `a.last = 1, b.last = 2`.
- **Expected Structured Diagnostic (Stage 5.5, before step `0`, exit code `1` on `stdout`)**:
  ```text
  FAIL [E-FFI-PARALLEL-EFFECT-RACE] effect_race.lam:1:1
    violation:  Causally incomparable regular reactions `a.run` (calling `EffectRoot` extern `record_audit_seq`) and `b.run` (calling `EffectRoot` extern `record_audit_seq`) can execute concurrently under `--threads 2`, risking nondeterministic host-effect ordering and `1`-vs-`N` trace divergence.
    repair:     (1) If `record_audit_seq` is deterministic and side-effect-free, register it explicitly with `HostPurity::Pure` or `HostPurity::PureObserver`; (2) introduce a causal port or intra-reactor priority dependency ordering `a.run` and `b.run` in `γ_N(RacyPair)`; OR (3) execute sequentially with `--threads 1`.
    blind_spot: Prevents concurrent races among `HostPurity::EffectRoot` externs statically; relies on embedder honesty when opting a callback into `HostPurity::Pure` or `HostPurity::PureObserver`.
  ```

### NEG-03: Invalid `--threads` CLI Arguments & API Bounds (Exit Code `2` / `E-SCHED-INVALID-THREADS`)
- **Invalid CLI Invocations**:
  1. `laminar run router.lam --reactor Router --threads 0`
     - Exit code `2`, empty `stdout`, `stderr`:
       ```text
       CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)
       ```
  2. `laminar run router.lam --reactor Router --threads 512`
     - Exit code `2`, empty `stdout`, `stderr`:
       ```text
       CLI ERROR: invalid --threads 512 (expected positive integer in 1..=256)
       ```
  3. `laminar run math.lam --entry add_one --arg 41 --threads 2`
     - Exit code `2`, empty `stdout`, `stderr`:
       ```text
       CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>
       ```
- **Invalid Rust API Call (`sim.with_threads(0)`)**:
  Returns `Err(ReactorSimError::InvalidThreadCount { requested: 0, max_supported: 256 })`, whose `.to_diagnostic(span)` renders:
  ```text
  FAIL [E-SCHED-INVALID-THREADS] <reactor>:1:1
    violation:  Requested parallel worker count `0` is outside the valid range `1..=256`.
    repair:     Pass a worker thread count in `1..=256` to `ReactorSim::with_threads(n)` (use `1` for the single-threaded fast path).
    blind_spot: Validates worker count bounds only; does not benchmark whether `n` exceeds physical CPU core count.
  ```

### NEG-04: Deterministic Parallel Fault & Contract-Violation Precedence (`min_rank` vs. Faster Higher-Rank Trap)
- **Invalid Scenario (`parallel_fault_order.lam`)**:
  Two incomparable reactions `first.run` (`topo_rank = 0, l = 0, c = 0`) and `second.run` (`topo_rank = 1, l = 0, c = 1`) both execute at tag `(0, 0)`:
  - `first.run` calls `extern proc compute_nonneg(x: Int) -> Int ensures 0 <= result;` whose buggy `Pure` host implementation returns `-5` after 50µs (`E-FFI-CONTRACT-VIOLATION`, `ContractBlame::Host`).
  - `second.run` executes `10 / 0` immediately (`EvalError::DivisionByZero`, hitting its fault after 2µs on Worker 2 — **before** Worker 1 finishes `first.run`!).
- **Parallel Scheduler Resolution (`--threads 2` / `--threads 4`)**:
  1. At `t = 2µs`, Worker 2 records `outcomes[1] = Err(DivisionByZero)` and updates `earliest_fault_rank = min(MAX, 1) = 1`.
  2. Because `first.run` has `topo_rank = 0 < earliest_fault_rank = 1`, Worker 1 is **not** cancelled and completes `first.run` (while any hypothetical reaction `third.run` with `topo_rank >= 2` is suppressed).
  3. At `t = 50µs`, Worker 1 records `outcomes[0] = Err(HostContractViolation)` and lowers `earliest_fault_rank = 0`.
  4. At tag commit, scanning `0..K` selects `rank = 0` (`first.run`), leaves `sim.last_tag == None` and `sim.event_queue` unmutated, and emits the **exact same** diagnostic as `--threads 1` (exit code `1` on `stdout`):
     ```text
     FAIL [E-FFI-CONTRACT-VIOLATION] parallel_fault_order.lam:1:1
       violation:  Host callback `compute_nonneg` invoked from `react_first_run` falsified postcondition `0 <= out_0` (`0 <= -5` is false; witness: `in_0 = 1, out_0 = -5`).
       repair:     (1) Fix the registered Rust host callback for `compute_nonneg` so its return values and buffer mutations satisfy `0 <= out_0`; (2) weaken or correct `ensures` on `extern proc compute_nonneg` and re-run `laminar verify`.
       blind_spot: Monitors `Oct_≠` scalar/measure postconditions upon callback return; does not verify bit-level functional correctness or undo external OS side effects committed before return.
     ```

---

## Open Questions & Blind Spots

- **Open Question OQ-013-1 (Persistent Thread Pool Reuse Across Tags vs. Per-Tag `std::thread::scope`)**:
  Spawning OS threads inside `std::thread::scope` per tag is maximally simple, 100% `#![forbid(unsafe_code)]`, and avoids lifetime entanglement with borrowed `&'a CompiledArtifact` and `&HostRegistry` (`HostRegistry` callbacks may borrow or be passed per `step_next(&mut host)` call). However, for ultra-short microsecond tags across thousands of steps, per-tag thread creation overhead can dominate work. A future optimization (`Horizon 6+`) can keep a persistent worker pool inside `ReactorSim` scoped to a single `run_timed_with_host` / `run_until_quiescent` call (one `std::thread::scope` spanning the entire simulation run rather than one per tag!). Because `run_timed_with_host` holds `&mut HostRegistry` for the entire multi-tag run, lifting `std::thread::scope` around the multi-tag loop in `C-038` is cleanly compatible with this spec and requires zero API changes.
- **Open Question OQ-013-2 (Exact `exec_trace.steps` Parity Between Inlined `step_tag_<root>` and Per-Reaction `parallel_lpvm`)**:
  In `ReactorSim`, `step_tag_<root>` (`--threads 1`) folds known sum tags across inlined reactions, whereas `parallel_lpvm` (`--threads >= 2`) evaluates each triggered `react_*` procedure cleanly with `Absent` reactions taking a 0-step fast path. Consequently, while `state_after`, `root_outputs`, `Q_E`, linear resource IDs, and `laminar run` stdout are 100% identical across `1` vs `N` threads, the raw interpreter instruction count `TagStepRecord.exec_trace.steps` can differ slightly between `threads == 1` and `threads >= 2` (affecting only edge cases where `step_budget_per_tag` sits right on the boundary of the folding delta). If exact step-count parity is ever needed for deterministic fuel metering, `ReactorSim` can optionally route `threads == 1` through the same `ParallelTagPlan` evaluator or charge fuel solely on intra-reaction `react_*` goals.
- **Open Question OQ-013-3 (Exact Predecessor-Count Refinement for Folded `W > 64` Graphs & Native C99 Thread Pool Parity)**:
  When `W > 64`, modulo-64 chain folding with `pending_counts[level][bit]` is strictly sound and deadlock-free (§2.2), but two unrelated chains `c₁ ≡ c₂ (mod 64)` can serialize conservatively across adjacent levels (`POS-04`). Adding an optional exact `remaining_preds: Vec<u32>` fallback when `W > 64` would recover 100% exact DAG concurrency with `O(|E_γ|)` cost. Separately, porting this exact `M_pending(< L)` + `anc_mask_strict` protocol to POSIX `pthread` worker pools inside `crates/laminar-codegen/` is deferred to Horizon 6+ (`docs/roadmap.md` Bridge 1).
- **Blind Spot 1 (Embedder Honesty on `HostPurity::Pure` / `PureObserver`)**:
  Static Stage-5.5 checking (`E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`) guarantees that `!Sync` callbacks and concurrent `HostPurity::EffectRoot` calls are never raced. However, Rust's type system cannot stop a `Send + Sync` closure explicitly marked `HostPurity::Pure` from reading `std::time::Instant::now()`, `std::thread::current().id()`, an internal `AtomicU64`, or the raw numeric value of `HostBuf::id()`/`OwnedBuf::id()` and leaking that nondeterminism into `.lam` return values.
- **Blind Spot 2 (Physical-Action Arrival Timing & Wall-Clock Real-Time Deadlines)**:
  Identical to `specs/002-reactor-ownership.md` Blind Spot 2, `1`-vs-`N` trace determinism holds **modulo the stamped input & `physical action` arrival trace** `(g_phys, payload)`. Static `γ_N` chain scheduling guarantees zero data races and deterministic fixed points, not wall-clock speedup on tiny reactions (where synchronization outweighs reaction work) or hard real-time WCET deadline bounds.
- **Blind Spot 3 (Side Effects Committed Before a Parallel `HostTrap` or `E-FFI-CONTRACT-VIOLATION`)**:
  While `ReactorSim` deterministically selects the lowest `topo_rank` fault (`r*`) and withholds tag commit on `state_slots`, `event_queue`, and `last_tag`, an `EffectRoot` callback that already committed external OS I/O (e.g., sending a UDP packet or writing to a log) inside a reaction with `topo_rank < r*` (or before returning an invalid `ensures` value) cannot be rolled back by the runtime (`specs/008-host-contract-monitors.md` Blind Spot).
