# Specification 002: Reactor Causality, State Lenses, and Static Port Ownership

## Purpose

`CHARTER.md` and `docs/foundations.md` (**Seam B** and **Seam C**) identify three structural safety and verification gaps in existing implementations of the **Reactor Model** *(Lohstroh et al., LNCS Vol. 11971, 2020; Lohstroh, UC Berkeley Technical Report UCB/EECS-2020-235, 2020)*:

1. **Opaque host-language reaction bodies**: Existing reactor compilers splice unparsed target-language blocks (`{= ... =}`), relying on programmer convention to prevent escaped pointers to reactor state, hidden global aliasing, or undeclared port reads/writes that bypass the causality graph.
2. **Runtime reference counting and copy-on-write for port payloads**: Because target languages lack static topology-aware linearity, existing runtimes wrap mutable/heap port payloads in atomic reference counts or copy-on-write smart pointers to guard against concurrent fan-out mutation.
3. **Disconnected concurrency and verification models**: Reaction scheduling and intra-reaction logic live in separate formalisms, preventing whole-tag steps `(t, m)` from being verified directly as deterministic Horn clauses.

This specification defines **`Reactor⁰`**, Laminar's static-topology reactor calculus over **`λ_F⁰`** and **`LPVM_L`** (`specs/001-flow-to-lpvm.md`), uniting **Flow Typing** *(Wilshaw & Hutton, POPL 2027)*, **LPVM** *(Gange et al., TPLP 2015)*, and **Reactors** *(Lohstroh 2020)*. It formalizes Flow-Typed reaction signatures (`S / S` state lenses, `OutLin` vs. `OutShare` port capabilities, and `Defer`-only linear actions), static topology-aware ownership rules eliminating runtime reference counting, the static causality graph `γ_N(r)` with Kahn level `l(n)` and 64-bit chain-ID `i(n)` parallel schedule encoding, and whole-tag lowering into a single deterministic `LPVM_L` Horn procedure `step_tag`.

---

## Formalism & Design

### 1. Superdense Logical Time, Reactor Hierarchy, and Disjoint State

#### 1.1 Superdense Logical Time Tags
Logical time progresses over **superdense tags** `g = (t, m) ∈ Nat × Nat`, where `t` is integer metric logical time (ticks since epoch/startup) and `m` is the causal microstep index:
- **Strict lexicographic order**: `(t₁, m₁) < (t₂, m₂) ⟺ (t₁ < t₂) ∨ (t₁ = t₂ ∧ m₁ < m₂)`.
- **Tag advancement**: Scheduling an event from current tag `g = (t, m)` with non-negative metric delay `d ∈ Nat` (`d >= 0`) targets tag:
  ```text
  advance((t, m), d) = (t, m + 1)    if d == 0
                     | (t + d, 0)    if d > 0
  ```
  For every `d >= 0`, `advance((t, m), d) >= (t, m + 1) > (t, m)` holds strictly in lexicographic order: zero-delay logical actions incur an exact `(0, 1)` microstep increment, while positive metric delays advance `t` and reset `m` to `0`.

#### 1.2 Reactor Tuple and Core Grammar (`Reactor⁰`)
Semantically, each reactor definition instantiates a tuple `r = (I, O, A, S, N, M, R, P, {startup, shutdown})` equipped with internal container wiring `Conn(r)`:
- `I`, `O`: finite sets of ephemeral input and output ports `p : A_p`, where `A_p` is a plain `λ_F⁰` ground type (`Plain` in `specs/001-flow-to-lpvm.md`; zero `B / C` flow types inside port payloads). Every port resets to `Absent` (`inl(*) : 1 ⊕ A_p`) at the start of each tag `g`.
- `A = A_L ⊎ A_P`: finite disjoint sets of private **logical actions** and **physical actions** `a : (A_a, d_min, s_min, policy)` carrying plain payload type `A_a`, minimum metric delay `d_min ∈ Nat` (default `0`), minimum metric spacing `s_min ∈ Nat` (default `0`), and spacing/collision policy `policy ∈ {Defer, Drop, Replace}` (default `Defer`). Periodic timers desugar to logical actions initialized on `startup` that reschedule themselves at `d_min = period > 0`.
- `S`: private persistent reactor state of plain `λ_F⁰` type `S_r` (`S_r = 1` for stateless reactors).
- `N`: finite set of Flow-Typed reactions belonging to `r`.
- `M`: topology mutations (`M(r) = ∅` in `Reactor⁰`; reserved with priority `P(m) ∈ Z⁻` per Lohstroh 2020).
- `R` and `Conn(r)`: finite set of named child reactor instances `c ∈ R(r)` and directed connections `Conn(r) ⊆ SrcPorts(r) × DstPorts(r)` where `SrcPorts(r) = I(r) ∪ ⋃_{c ∈ R(r)} O(c)` and `DstPorts(r) = O(r) ∪ ⋃_{c ∈ R(r)} I(c)`.
- `P : N(r) → Z⁺ ∪ {*}`: intra-reactor priority assignment (`Z⁺` ordered by `<`, or `*` for unordered `stateless` reactions).
- `{startup, shutdown}`: built-in lifecycle triggers carrying unit payload `1`, firing once at initial tag `(t_0, 0)` and termination tag `(t_end, m_end)` respectively.

```text
ReactorDecl ::= reactor Name {
                  state s : S [= InitExpr];                 // optional; defaults to S = 1
                  (input  p : A;)*
                  (output q : A;)*
                  ((logical | physical) action a : A [ActionOpts];)*
                  (child c = ChildReactor;)*
                  (connect src_port -> dst_port;)*
                  (ReactionDecl)*
                }
ActionOpts  ::= min_delay: Nat, min_spacing: Nat, policy: (Defer | Drop | Replace)
```

#### 1.3 Pairwise-Disjoint State & Lifecycle Completeness
- **State Disjointness**: For any two distinct reactor instances `r₁ ≠ r₂` in the instantiated hierarchy `R*(r_root)`, private state storage is strictly disjoint (`S(r₁) ∩ S(r₂) = ∅`). Laminar has no mutable global variables; cross-reactor interaction occurs exclusively through typed ports.
- **Linear State Lifecycle Completeness**:
  1. If `S_r ≠ 1` and no pure `InitExpr : S_r` is given, `r` must declare a `startup` reaction (`P = 1`, `triggers: (startup)`) with constructive state lens `state : 1 / S_r` initializing `S_r` at `(t_0, 0)`.
  2. Regular port/action-triggered reactions `n ∈ N(r)` may fire conditionally at any tag `g`, so their state lens must preserve the carrier type `state : S_r / S_r` (typestate machines encode modes as sum variants `S_r = Idle ⊕ Active(Buf)`).
  3. If `¬Unrestricted(S_r)` (e.g., `S_r` holds `Buf` or `OpenHandle`), `r` **must** declare a `shutdown` reaction (`triggers: (shutdown)`, maximal `P(n)` in `r`) with destructive state lens `state : S_r / 1` consuming all owned linear state before termination; omitting it fails statically with **`E-REACTOR-LINEAR-STATE-LEAK`**.

---

### 2. First-Class Flow-Typed Reactions over `λ_F⁰`

#### 2.1 Lexical Causality Signature & `λ_F⁰` Parameter Elaboration
Every reaction `n ∈ N(r)` is a first-class `λ_F⁰` procedure with an explicit lexical causality contract `(D(n), T(n), D^∨(n), H(n))`:
- `T(n)` (`triggers`, `|T(n)| >= 1`): ports `p ∈ I(r) ∪ ⋃_{c ∈ R(r)} O(c)`, actions `a ∈ A(r)`, or `{startup, shutdown}` whose presence at tag `g` schedules `n` to execute.
- `Sources(n)` (`sources`): non-triggering readable ports `u ∈ (I(r) ∪ ⋃_{c ∈ R(r)} O(c)) \ T(n)`. Total readable dependencies are `D(n) = (T(n) ∩ Ports) ∪ Sources(n)`.
- `D^∨(n)` (`effects`): writable ports `q ∈ O(r) ∪ ⋃_{c ∈ R(r)} I(c)`.
- `H(n)` (`actions`): schedulable private actions `a ∈ A(r)`.

```text
ReactionDecl ::= reaction name [priority k | stateless] (
                   [state:   s : StateFlow,]
                   triggers: (t₁ : TrigParam₁, ...),
                   [sources: (u₁ : Maybe(A₁), ...),]
                   [effects: (q₁ : EffCap₁, ...),]
                   [actions: (a₁ : ActCap₁, ...)]
                 ) -> 1 { Body_λF0 }
```

Each reaction header elaborates directly into a flat uncurried `λ_F⁰` procedure signature (`specs/001-flow-to-lpvm.md` §1.1, where `Maybe(A) := 1 ⊕ A`):

| Clause | Condition on Item `x` (Payload `A`) | Elaborated `λ_F⁰` Parameter Type | Primitive Operations in `Body_λF0` |
| :--- | :--- | :--- | :--- |
| `state` | Regular / `startup` / `shutdown` | `S_r / S_r`, `1 / S_r`, or `S_r / 1` | Standard `λ_F⁰` lenses (`~s`, `s := ...`, `case ~s`) |
| `triggers` | Single trigger `\|T(n)\| == 1` | `A` (`1` for `startup`/`shutdown`) | Direct unwrapped value `x : A` (guaranteed `Present`) |
| `triggers` | Disjunctive `\|T(n)\| >= 2` | `1 ⊕ A` (`Maybe(A)`) | `case x of inl(_) -> ... \| inr(v) -> ...` |
| `sources` | Non-triggering read (`Unrestricted(A)`) | `1 ⊕ A` (`Maybe(A)`) | `case u of inl(_) -> ... \| inr(v) -> ...` |
| `effects` | Linear move port (`¬Unrestricted(A)`) | `OutLin(A) := 1 / (1 ⊕ A)` | `send(~q, v : A) -> 1`, `omit(~q) -> 1` |
| `effects` | Unrestricted port (`Unrestricted(A)`) | `OutShare(A) := (1 ⊕ A) / (1 ⊕ A)` | `set(~q, v : A) -> 1` (overwrites prior `1 ⊕ A`) |
| `actions` | Schedulable action `a : A` | `ActCap(A) := ActQ(A) / ActQ(A)` | `schedule(~a, delay : Int, v : A) -> 1` (`delay >= 0`) |

**Key Type-Theoretic Consequences**:
1. **Disjunctive Multi-Trigger Safety without `is_present` Bugs**: When `|T(n)| == 1`, the tag dispatcher already proved `t₁` is `Present`, so `Body_λF0` receives `t₁ : A` unwrapped. When `|T(n)| >= 2`, `n` fires iff `⋁_{tᵢ ∈ T(n)} present(tᵢ)`; each `tᵢ` enters with sum type `1 ⊕ Aᵢ`. If `¬Unrestricted(Aᵢ)`, then `¬Unrestricted(1 ⊕ Aᵢ)` holds (`specs/001-flow-to-lpvm.md` §1.1), forcing `Body_λF0` both to check presence via `case` and to consume `v : Aᵢ` on the `inr(v)` path.
2. **Intra-Reaction Single-Write Enforcement via Pure Flow Typing**: Because `OutLin(A)` is the flow type `1 / (1 ⊕ A)`, `send : Fn((1 / (1 ⊕ A), A), 1)` transitions `q` from pre-type `1` (`Unwritten`) to post-type `1 ⊕ A` (`Written`, lowered to `pack_inr(v ; q_out)`), while `omit : Fn(1 / (1 ⊕ A), 1)` transitions `q` from `1` to `1 ⊕ A` via `pack_inl( ; q_out)`. Calling `send(~q, ...)` twice in sequence or inside a loop fails bidirectional flow checking (`expected 1, found 1 ⊕ A`), surfaced as **`E-REACTOR-LINEAR-OVERWRITE`**!

#### 2.2 Intra-Reactor Priority `P(n)` vs. Concurrent `stateless` Reactions
Within a single reactor `r`:
- Every reaction `n` declaring `state` (or sharing writable ports/actions with a sibling reaction in `N(r)`) must carry a unique positive integer priority `P(n) ∈ Z⁺` (`n₁ ≠ n₂ ⟹ P(n₁) ≠ P(n₂)`). At any tag `g`, enabled stateful reactions of `r` execute in strictly increasing priority order `P(n₁) < P(n₂) < ... < P(n_k)`, threading `s_0 -> s_1 -> ... -> s_k` sequentially with zero state aliasing.
- A reaction `n ∈ N(r)` may declare `stateless` (`P(n) = *`) **iff**:
  1. `n` omits `state` (`1 / 1`), **and**
  2. `(D^∨(n) ∪ H(n)) ∩ (D^∨(n') ∪ H(n')) = ∅` for every other reaction `n' ≠ n` in `N(r)`.
  Violating either condition fails statically with **`E-REACTOR-PRIORITY-CONFLICT`**. Because `stateless` reactions neither touch `S_r` nor contend on any output port or action queue of `r`, multiple `stateless` reactions of the same reactor execute concurrently at tag `g`.

#### 2.3 Lexical Scope Isolation & Closure Escape Freedom
- **Undeclared Port / Action / State Rejection (`E-REACTOR-UNDECLARED-ACCESS`)**: While checking `Body_λF0` of `n ∈ N(r)`, the elaborator populates `Γ_entry(n)` strictly from `n`'s declared parameters, while keeping `(I(r) ∪ O(r) ∪ A(r) ∪ {state_r}) \ Declared(n)` in a shadow diagnostic table. Any attempt to reference an undeclared port, action, or `state` fails with **`E-REACTOR-UNDECLARED-ACCESS`**, instructing the agent which clause (`triggers`, `sources`, `effects`, `actions`, or `state`) must declare it so `γ_N(r)` stays complete.
- **No Reference / Capability Escape (`E-REACTOR-CLOSURE-ESCAPE`, `T01`)**: Because `state : S_r / S_r`, `OutLin(A)`, `OutShare(A)`, and `ActCap(A)` are `Flow` parameters (`B / B'`) rather than `Plain` types, `λ_F⁰` forbids packing them into port payloads or `S_r` (`specs/001-flow-to-lpvm.md` §1.1) and forbids capturing them inside closures (`fn(...)` requires owned `Plain` captures `Γ₂ ↦ Γ₂†`). Attempting to capture any reaction capability or state lens in a closure fails with **`E-REACTOR-CLOSURE-ESCAPE`**, guaranteeing at compile time that no reference outlives tag `g`.

---

### 3. Topology-Aware Port & Action Ownership Discipline

#### 3.1 Driver Exclusivity and Transitive Reader Resolution
Across the instantiated hierarchy `R*(r_root)`:
1. **Single-Mechanism Driver Rule (`E-REACTOR-PORT-DRIVER-CONFLICT`)**: For every port `p`, define `Writers(p)` as `{wire (u → p)}` if `(u → p) ∈ Conn` (at most one incoming wire per port), or `{n ∈ N | p ∈ D^∨(n)}` otherwise. A port `p` may **never** have both an incoming wire `(u → p) ∈ Conn` and a reaction writer `n` with `p ∈ D^∨(n)`.
2. **Transitive Reader Multiset `Readers(q)`**: For any reaction-driven port `q` (or root input `q ∈ I(r_root)`), follow maximal directed wire paths `q →* p_end` through `Conn*` to collect the multiset `Readers(q)` of all reaction port bindings `(n_r, kind ∈ {trigger, source}, p_end)` plus external root outputs `{p_end ∈ O(r_root)}`.

#### 3.2 Topology-Aware Port Ownership Rules
Every port `q : A` in `R*(r_root)` is checked statically by deciding `Unrestricted(A)` (`specs/001-flow-to-lpvm.md` §1.1):

1. **1-to-1 Linear Move Ports (`¬Unrestricted(A)`, e.g., `Buf`, `Handle`, `A ⊗ Buf`)**:
   - **Single Writer (`|Writers(q)| <= 1`)**: At most one reaction `n_w` may list `q` in `effects` (with type `OutLin(A) = 1 / (1 ⊕ A)`). If `|Writers(q)| >= 2`, reject with **`E-REACTOR-LINEAR-MULTIWRITER`** (preventing a higher-priority write at tag `g` from being overwritten and leaked by a lower-priority reaction).
   - **Exact-One Consumer (`|Readers(q)| == 1`)**: Every driven linear port (`|Writers(q)| == 1` or `q ∈ I(r_root)`) must satisfy `|Readers(q)| == 1`:
     - If `|Readers(q)| > 1` (wire fan-out or multiple reactions reading `q`), reject with **`E-REACTOR-LINEAR-FANOUT`**.
     - If `|Readers(q)| == 0` (dangling/unconnected linear output), reject with **`E-REACTOR-LINEAR-UNCONNECTED`**.
   - **Mandatory Triggering Consumer (`kind == trigger`)**: If the unique consumer in `Readers(q)` is a reaction `(n_r, kind, p_end)`, then `kind` **must** be `trigger` (`p_end ∈ T(n_r)`). Placing a linear port in `sources(n_r)` fails with **`E-REACTOR-LINEAR-UNTRIGGERED`**, because if `q` is `Present(v)` at tag `g` while `T(n_r)` is `Absent`, `n_r` does not fire and `v` would leak when ephemeral ports reset at tag end!

2. **Sharable Multicast & Optional Ports (`Unrestricted(A)`, e.g., `Int`, `Bool`, `!Bytes`, `!T`)**:
   - Permitted for arbitrary `|Readers(q)| >= 0` across both `triggers` and `sources`, and multiple prioritized writers `n₁, ..., n_m ∈ N(r)` (`P(n₁) < ... < P(n_m)`) within the same reactor via `OutShare(A) = (1 ⊕ A) / (1 ⊕ A)`.
   - Because `Unrestricted(A)` values are deeply immutable plain scalars or `!`-promoted values, `step_tag` passes the single `1 ⊕ A` register to all downstream readers with **zero copies, zero atomic reference counting, and zero copy-on-write barriers**.

#### 3.3 Action Ownership and Spacing Violation Policies
For every action `a : (A, d_min, s_min, policy) ∈ A(r)`:
1. **Ownership Transfer on `schedule`**: Calling `schedule(~a, delay, payload)` requires `delay >= 0` (`d_eff = d_min + delay`), consumes `payload : A` (`payload ↦ payload†` when `¬Unrestricted(A)`), and transfers ownership of `payload` to the runtime event queue `Q_E`.
2. **Deterministic Spacing & Collision Resolution**: Let `g_last(a)` be the largest tag scheduled or fired so far for `a`, and `g_nom = advance(g_curr, d_eff)`. When a collision/spacing violation `g_nom <= g_last(a)` or `(s_min > 0 ∧ t(g_nom) < t(g_last(a)) + s_min)` occurs:
   - `Defer`: Retains **every** scheduled event without loss—assigning `g_act = (t(g_last(a)) + s_min, 0)` when `s_min > 0` and metric spacing fails, or microstep-deferring to `g_act = (t(g_last(a)), m(g_last(a)) + 1)` on same-tag collision `g_nom <= g_last(a)`.
   - `Drop`: Discards the newly scheduled payload.
   - `Replace`: Overwrites the queued payload at `g_last(a)` (when `g_last(a) > g_curr`).
3. **Linear Action Discipline**: When `¬Unrestricted(A)`:
   - `policy` **must** be `Defer`; declaring `Drop` or `Replace` fails statically with **`E-REACTOR-LINEAR-DROP-POLICY`** because dropping or overwriting a queued event in `Q_E` leaks a live linear resource.
   - Exactly **one** reaction `n_r ∈ N(r)` may reference `a`, and `a` must appear in `triggers(n_r)` (failing with `E-REACTOR-LINEAR-FANOUT` if `> 1` readers or `E-REACTOR-LINEAR-UNTRIGGERED` if `0` triggered readers).
   - For `physical action p : A` with `¬Unrestricted(A)`, external host pushes transfer ownership via a non-dropping `try_push_phys(v : A) -> 1 ⊕ A` boundary returning `inr(v)` back to the host caller if a bounded ingress queue is full.

---

### 4. Static Causality Graph `γ_N(r)`, Interfaces `δ_r`, and Whole-Tag `LPVM_L` Lowering

#### 4.1 Instantaneous Dependency Graph `γ_N` and Causality Interfaces `δ_r`
Construct the directed dependency graph `G_dep = (V_N ∪ V_P, E_dep)` over all instantiated reactions `V_N` and ports `V_P`:
1. **`[effect]`**: `n → q` for each `n ∈ V_N` and `q ∈ D^∨(n)`.
2. **`[wire]`**: `u → v` for each `(u → v) ∈ Conn`.
3. **`[trigger]` / `[source]`**: `p → n` for each `n ∈ V_N` and `p ∈ D(n)` (both triggering and non-triggering port reads must observe finalized port values at tag `g`).
4. **`[priority]`**: `n₁ → n₂` for each reactor `r` and `n₁, n₂ ∈ N(r)` with `P(n₁), P(n₂) ∈ Z⁺` and `P(n₁) < P(n₂)`. (`stateless` reactions with `P(n) = *` contribute **no** priority edges.)
5. **Logical & Physical Actions**: `schedule(~a, ...)` adds **zero** edges in `G_dep` because `advance(g, d) >= (t, m + 1) > g`.

- **Compositional Causality Interface**: For any reactor `r`, `δ_r : I(r) → P(O(r))` maps `i ∈ I(r)` to `{o ∈ O(r) | i →* o in G_dep(r)}`, capturing direct feedthrough (including feedthrough induced by internal priority edges `n₁ → n₂`).
- **Precedence DAG `γ_N(r_root)` & Cycle Rejection**: Contracting `V_P` yields reaction graph `γ_N(r_root)`. Both `G_dep` (catching wire-only loops) and `γ_N(r_root)` **must be strict DAGs**. Any cycle fails statically with **`E-REACTOR-CAUSALITY-CYCLE`**, reporting the minimal directed cycle annotated by edge kinds (`[effect]`, `[wire]`, `[trigger]`, `[source]`, `[priority]`) alongside targeted repair actions (inserting a `(0, 1)` `logical action` microstep on feedback wires, or reordering priorities / marking `stateless` / splitting `S_r` across child reactors for priority-induced false loops).

#### 4.2 Kahn Level `l(n)` and 64-Bit Ancestor Chain-ID `i_anc(n)` Schedule
Given acyclic `γ_N`:
- **Topological Level**: `l(n) = 0` if `pred_γ(n) = ∅`, else `1 + max_{p ∈ pred_γ(n)} l(p)`. Reactions sharing `l(n₁) == l(n₂)` are causally incomparable, touch disjoint reactor state (`S(r₁) ∩ S(r₂) = ∅`), and write disjoint ports/actions, enabling lock-free data-race-free parallel execution.
- **64-Bit Ancestor Chain Mask (`Lohstroh 2020`)**: Partition `γ_N` greedily into `W` directed chains `c(n) ∈ {0, ..., W - 1}` (placing each stateful reactor's priority chain inside one chain) and compute in `O(|V_N| + |E_γ|)`:
  ```text
  i_anc(n) : uint64 = (1ULL << (c(n) mod 64)) | bitwise_or_{p ∈ pred_γ(n)} i_anc(p)
  ```
  At runtime, if `M_pending : uint64` is the bitwise OR of `(1ULL << (c(u) mod 64))` over all unfinished reactions `u` at levels `< l(n)`, then `(M_pending & i_anc(n)) == 0` proves in `O(1)` that zero causal ancestors of `n` remain unfinished, allowing workers to execute `n` immediately without global level barriers. Modulo-64 folding when `W > 64` is strictly sound (may add conservative waits, never premature execution).

#### 4.3 Whole-Tag Lowering to Deterministic `LPVM_L` (`step_tag`)
Because `γ_N` is finite and acyclic, an entire regular tag step `(t, m)` lowers to one composite `LPVM_L` Horn procedure:
```text
step_tag(s₁_0 : S₁°, ..., s_K_0 : S_K°, act₁_0 : 1 ⊕ A₁°, ..., in₁_0 : 1 ⊕ I₁°, ... ;
         s₁_f : S₁°, ..., s_K_f : S_K°, actq₁_f : ActQ(A₁°), ..., out₁_f : 1 ⊕ O₁°, ...)
```
1. **Zero-Instruction Wire Aliasing**: Every `(u → v) ∈ Conn` aliases `ρ_port[v] := ρ_port[u]` at compile time (`0` instructions).
2. **Linear-Safe Trigger Dispatch (`T05`)**:
   - **Single Trigger `T(n) = {p}` (`p : A`)**: Emits `inspect_tag(p_reg ; tag_p : Int, p_1 : 1 ⊕ A°)` followed by `switch_cmp ==(tag_p, 0)`:
     - `true` (`Absent`): emits `unpack_inl(p_1 ; )` (consuming `p_1` once!), emits `pack_inl( ; q_out : 1 ⊕ B°)` for each `OutLin(B)` effect of `n`, and passes `s_r` and shared ports/action queues unchanged to the join.
     - `false` (`Present`): emits `unpack_inr(p_1 ; v_0 : A°)` and calls `react_n(s_r_in, v_0, ... ; s_r_out, q_out, ...)`.
   - **Multi-Trigger `T(n) = {p₁, ..., p_k}` (`k >= 2`)**: Emits `inspect_tag(p_j_reg ; tag_j, p_j_1)` for each `j`, computes `or_all(tag_1, ..., tag_k ; any_t : Int)`, and branches on `switch_cmp ==(any_t, 0)`:
     - `true` (all triggers proven `Absent`): emits `unpack_inl(p_j_1 ; )` for each linear trigger `p_j` (consuming `p_j_1` once!), `pack_inl` for `OutLin` effects, and threads state unchanged.
     - `false` (`>= 1` trigger `Present`): calls `react_n(s_r_in, p_1_1, ..., p_k_1, ... ; s_r_out, ...)`.
3. **Preservation of Linear Single-Consumer & Horn Verification**: By §3.2, every linear port/action register `1 ⊕ A°` has **exact syntactic use-count `1`** along every root-to-leaf path of `step_tag`, satisfying `specs/001-flow-to-lpvm.md` §2.2 uniformly. Furthermore, reactions on disjoint reactors operate on disjoint register subsets `(s₁_0 -> s₁_f)` vs. `(s₂_0 -> s₂_f)`, forming independent Horn goal subgraphs amenable to relational inductive invariant verification (`Inv(s₁, s₂) ∧ step_tag(...) ⟹ Inv(s₁', s₂')`).

---

## Positive Examples

### POS-01: 1-to-1 Zero-Copy Linear `Buf` Pipeline Lowered to `LPVM_L`
- **Source (`Reactor⁰` over `λ_F⁰`)**:
  ```text
  extern proc alloc_buf(seed: Int) -> Buf
  extern proc append_int(b: Buf / Buf, x: Int) -> 1
  extern proc checksum_and_free(b: Buf) -> Int

  reactor Producer {
    input  seed : Int;
    output pkt  : Buf;                 // ¬Unrestricted(Buf): linear move port
    reaction emit stateless (
      triggers: (s : seed),            // |T| == 1 => unwrapped Int
      effects:  (pkt : OutLin(Buf))    // 1 / (1 ⊕ Buf)
    ) -> 1 {
      let b = alloc_buf(s);
      let _ = append_int(~b, 1);
      send(~pkt, b)                    // consumes b (b ↦ b†); pkt: 1 ↦ 1 ⊕ Buf
    }
  }

  reactor Consumer {
    state total : Int = 0;
    input pkt   : Buf;
    reaction ingest priority 1 (
      state:    total : Int / Int,
      triggers: (b : pkt)              // |T| == 1 => unwrapped Buf
    ) -> 1 {
      let sum = checksum_and_free(b);  // consumes b (b ↦ b†)
      let _ = (~total := total + sum);
      ()
    }
  }

  reactor Pipeline {
    input seed : Int;
    child prod = Producer;
    child cons = Consumer;
    connect seed -> prod.seed;
    connect prod.pkt -> cons.pkt;      // |Writers| == 1, |Readers| == 1 (trigger)
  }
  ```
- **Lowered Whole-Tag `LPVM_L` (`step_tag_pipeline`)**:
  ```text
  react_emit(s_0 : Int ; pkt_out : 1 ⊕ Buf) <-
    alloc_buf(s_0 ; b_0 : Buf),
    append_int(b_0, 1 ; b_1 : Buf),
    pack_inr(b_1 ; pkt_out : 1 ⊕ Buf).

  react_ingest(tot_0 : Int, b_in : Buf ; tot_1 : Int) <-
    checksum_and_free(b_in ; sum_0 : Int),
    add_int(tot_0, sum_0 ; tot_1 : Int).

  step_tag_pipeline(tot_0 : Int, seed_in : 1 ⊕ Int ; tot_out : Int) <-
    inspect_tag(seed_in ; tag_s : Int, seed_1 : 1 ⊕ Int),
    switch_cmp ==(tag_s, 0) {
      true:
        pack_inl( ; pkt_0 : 1 ⊕ Buf),
        join_cons(tot_0, pkt_0 ; tot_out : Int)
      false:
        unpack_inr(seed_1 ; s_val : Int),
        react_emit(s_val ; pkt_0 : 1 ⊕ Buf),
        join_cons(tot_0, pkt_0 ; tot_out : Int)
    }.

  join_cons(tot_0 : Int, pkt_0 : 1 ⊕ Buf ; tot_out : Int) <-
    inspect_tag(pkt_0 ; tag_p : Int, pkt_1 : 1 ⊕ Buf),
    switch_cmp ==(tag_p, 0) {
      true:
        unpack_inl(pkt_1 ; ),
        copy_int(tot_0 ; tot_out : Int)
      false:
        unpack_inr(pkt_1 ; b_val : Buf),
        react_ingest(tot_0, b_val ; tot_out : Int)
    }.
  ```
  *(Every linear register `b_0`, `b_1`, `pkt_0`, `pkt_1`, `b_val` has exact syntactic use-count `1` on every path—note `unpack_inl(pkt_1 ; )` on the `Absent` path consuming linear `pkt_1 : 1 ⊕ Buf`, whereas `seed_1 : 1 ⊕ Int` drops silently because `Unrestricted(1 ⊕ Int)` holds; zero copies or refcounts are emitted.)*

### POS-02: `!Bytes` Multicast Fan-Out Across Concurrent `stateless` Reactions
- **Scenario**: `Framer` freezes a linear `Buf` via `freeze_buf(b) -> !Bytes` (`Unrestricted(!Bytes)` holds) and writes `frame : !Bytes`, connected `1-to-2` to `Hasher.inp` (`stateless`) and `Metrics.inp` (`stateless`), plus a non-triggering `sources` monitor on `Audit.latest_frame`.
- **Static Schedule & Ownership Check**:
  - `|Readers(frame)| == 3` (`2` triggers + `1` non-triggering source): valid because `Unrestricted(!Bytes)` holds.
  - Precedence DAG `γ_N`: `Framer.emit -> Hasher.run` and `Framer.emit -> Metrics.run` (and `Framer.emit -> Audit.snap`).
  - Kahn levels & 64-bit chain masks:
    - `Framer.emit`: `l = 0`, chain `c = 0`, `i_anc = 0b001` (`1`).
    - `Hasher.run`: `l = 1`, chain `c = 0`, `i_anc = 0b001` (`1`).
    - `Metrics.run`: `l = 1`, chain `c = 1`, `i_anc = 0b011` (`3`).
    - `Audit.snap`: `l = 1`, chain `c = 2`, `i_anc = 0b101` (`5`).
  - Once `Framer.emit` completes, `M_pending = 0`, so `(M_pending & i_anc) == 0` holds simultaneously for `Hasher.run`, `Metrics.run`, and `Audit.snap`, which read the shared `1 ⊕ !Bytes` register in parallel without locks or refcounting.

### POS-03: Stateful Priority Threading + Logical Action Feedback Loop (`(0, 1)` Microstep)
- **Source (`Reactor⁰`)**:
  ```text
  extern proc step_attempt(b: Buf / Buf, budget: Int) -> Bool
  extern proc finalize_buf(b: Buf) -> Int

  reactor RetryWorker {
    state attempts : Int = 0;
    input  job     : Buf;
    output done    : Int;
    logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];

    reaction start priority 1 (
      state:    attempts : Int / Int,
      triggers: (b : job),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      let _ = (~attempts := attempts + 1);
      schedule(~retry, 0, b)           // advances (t, m) -> (t, m + 1); consumes b
    }

    reaction process priority 2 (
      state:    attempts : Int / Int,
      triggers: (b : retry),
      effects:  (done : OutShare(Int)),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      let _ = (~attempts := attempts + 1);
      if step_attempt(~b, attempts) then {
        let res = finalize_buf(b);     // consumes b on success
        set(~done, res)
      } else {
        schedule(~retry, 0, b)         // consumes b into Q_E at (t, m + 1) on retry
      }
    }
  }
  ```
- **Verification**:
  - `retry : Buf` has `¬Unrestricted(Buf)`, `policy: Defer`, and unique triggered reader `process` (`retry ∈ T(process)`).
  - If both `job` and `retry` are present at tag `(t, m)`, `P(start) = 1 < P(process) = 2` threads `attempts_0 -> attempts_1 -> attempts_2` deterministically, and if both call `schedule(~retry, 0, ...)`, `Defer` places `start`'s buffer at `(t, m + 1)` and microstep-defers `process`'s buffer to `(t, m + 2)` with zero payload overwrite.
  - `γ_N(RetryWorker)` has single edge `start -> process` (acyclic; `schedule(~retry, ...)` adds zero instantaneous edges).

### POS-04: Whole-Tag `LPVM_L` Composition for Relational Cross-Reactor Invariants
- **Scenario**: `Sender` (`state sent : Int = 0`, `output xfer : Int`) emits `1` token when triggered by `tick`, wired `Sender.xfer -> Receiver.xfer` where `Receiver` (`state rcvd : Int = 0`, `input xfer : Int`) adds the received amount to `rcvd`.
- **Composite `LPVM_L` Clause (`step_tag_Conservation`)**:
  ```text
  step_tag_Conservation(sent_0 : Int, rcvd_0 : Int, tick_0 : 1 ⊕ 1 ;
                        sent_1 : Int, rcvd_1 : Int) <-
    inspect_tag(tick_0 ; tag_t : Int, tick_1 : 1 ⊕ 1),
    switch_cmp ==(tag_t, 0) {
      true:
        copy_int(sent_0 ; sent_1 : Int),
        pack_inl( ; xfer_0 : 1 ⊕ Int),
        join_rcvr(rcvd_0, xfer_0 ; rcvd_1 : Int)
      false:
        add_int(sent_0, 1 ; sent_1 : Int),
        pack_inr(1 ; xfer_0 : 1 ⊕ Int),
        join_rcvr(rcvd_0, xfer_0 ; rcvd_1 : Int)
    }.

  join_rcvr(rcvd_0 : Int, xfer_0 : 1 ⊕ Int ; rcvd_1 : Int) <-
    inspect_tag(xfer_0 ; tag_x : Int, xfer_1 : 1 ⊕ Int),
    switch_cmp ==(tag_x, 0) {
      true:  copy_int(rcvd_0 ; rcvd_1 : Int)
      false: unpack_inr(xfer_1 ; v_0 : Int),
             add_int(rcvd_0, v_0 ; rcvd_1 : Int)
    }.
  ```
- **Relational Property**: Across all paths (`tag_t == 0` -> `sent_1 = sent_0, rcvd_1 = rcvd_0`; `tag_t != 0` -> `sent_1 = sent_0 + 1, rcvd_1 = rcvd_0 + 1`), backward Horn relational analysis directly proves the inductive two-reactor invariant `sent_1 - rcvd_1 == sent_0 - rcvd_0`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Linear Port Multicast Fan-Out (`E-REACTOR-LINEAR-FANOUT`)
- **Invalid Input**:
  ```text
  reactor BadBroadcast {
    child src  = Producer;             // output pkt : Buf (¬Unrestricted(Buf))
    child c1   = Consumer;             // input pkt  : Buf
    child c2   = Consumer;             // input pkt  : Buf
    connect src.pkt -> c1.pkt;
    connect src.pkt -> c2.pkt;
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-REACTOR-LINEAR-FANOUT] bad_broadcast.lam:6:3
    violation: Linear port `src.pkt` of type `Buf` (`¬Unrestricted(Buf)`) fans out to 2 downstream consumers (`c1.pkt` at 5:3, `c2.pkt` at 6:3). Linear move ports require `|Readers| == 1` to avoid aliasing or runtime reference counting.
    repair:    (1) Freeze the payload to a sharable type (`!Bytes` via `freeze_buf`) and change port types to `!Bytes`; (2) chain `src -> c1 -> c2` as a 1-to-1 linear pipeline; OR (3) declare distinct output ports `pkt1 : Buf, pkt2 : Buf` on `Producer` and explicitly clone the buffer before sending.
  ```

### NEG-02: Priority-Induced False Causality Cycle Across Peer Reactors (`E-REACTOR-CAUSALITY-CYCLE`)
- **Invalid Input**:
  ```text
  reactor Controller {
    state log_count : Int = 0;
    input  in_ack    : Int;
    input  in_sensor : Int;
    output out_cmd   : Int;
    output out_req   : Int;

    reaction handle_ack priority 1 (
      state: log_count : Int / Int, triggers: (a : in_ack), effects: (out_cmd : OutShare(Int))
    ) -> 1 { let _ = (~log_count := log_count + 1); set(~out_cmd, a) }

    reaction send_req priority 2 (
      state: log_count : Int / Int, triggers: (s : in_sensor), effects: (out_req : OutShare(Int))
    ) -> 1 { set(~out_req, s) }
  }

  reactor Plant {
    input  in_req  : Int;
    output out_ack : Int;
    reaction respond stateless (
      triggers: (r : in_req), effects: (out_ack : OutShare(Int))
    ) -> 1 { set(~out_ack, r + 1) }
  }

  reactor ClosedLoop {
    input sensor : Int;
    child ctrl  = Controller;
    child plant = Plant;
    connect sensor        -> ctrl.in_sensor;
    connect ctrl.out_req  -> plant.in_req;
    connect plant.out_ack -> ctrl.in_ack;
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-REACTOR-CAUSALITY-CYCLE] closed_loop.lam:7:3
    violation: Instantaneous causality cycle detected in `γ_N(ClosedLoop)`:
               `ctrl.handle_ack` -[priority 1 < 2]-> `ctrl.send_req` -[effect]-> `ctrl.out_req` -[wire]-> `plant.in_req` -[trigger]-> `plant.respond` -[effect]-> `plant.out_ack` -[wire]-> `ctrl.in_ack` -[trigger]-> `ctrl.handle_ack`.
               Internal priority `1 < 2` induces causality feedthrough `ctrl.out_req ∈ δ_Controller(ctrl.in_ack)`.
    repair:    (1) Reorder priorities in `Controller` so `send_req` has `priority 1` and `handle_ack` has `priority 2`; (2) remove unused `state: log_count` from `send_req` and mark `send_req` as `stateless` (`P = *`); (3) split `Controller` into two disjoint child reactors; OR (4) if true feedback is intended, break `plant.out_ack -> ctrl.in_ack` with a `logical action ack_act : Int` (`(0, 1)` microstep delay).
    blind_spot: Acyclicity of `γ_N` guarantees deterministic single-tag fixed points, not termination across infinite `(0, 1)` microstep loops (`T03`).
  ```

### NEG-03: Lossy Spacing Policy on Linear Action (`E-REACTOR-LINEAR-DROP-POLICY`)
- **Invalid Input**:
  ```text
  reactor LeakyQueue {
    logical action pending : Buf [min_delay: 0, min_spacing: 10, policy: Replace];
    // ...
  }
  ```
- **Expected Structured Diagnostic**:
  ```text
  FAIL [E-REACTOR-LINEAR-DROP-POLICY] leaky_queue.lam:2:3
    violation: Action `pending` carries linear payload `Buf` (`¬Unrestricted(Buf)`) with spacing policy `Replace`. Policies `Drop` and `Replace` discard or overwrite queued events in `Q_E` on spacing collisions, leaking linear resources.
    repair:    (1) Change `policy: Replace` to `policy: Defer` so colliding linear events are deferred to subsequent tags without loss; OR (2) change payload type `Buf` to an `Unrestricted` type such as `!Bytes`.
  ```

### NEG-04: Non-Triggering Linear `sources` Leak (`E-REACTOR-LINEAR-UNTRIGGERED`) & Double Linear Send (`E-REACTOR-LINEAR-OVERWRITE`)
- **Invalid Input A (Non-Triggering Linear Source)**:
  ```text
  reactor LeakOnIdle {
    input tick : Int;
    input pkt  : Buf;
    reaction sample stateless (
      triggers: (t : tick),
      sources:  (p : Maybe(Buf))       // illegal: if `tick` is Absent, `pkt` leaks at tag end!
    ) -> 1 {
      case p of inl(_) -> () | inr(b) -> { let _ = checksum_and_free(b); () }
    }
  }
  ```
- **Expected Structured Diagnostic A**:
  ```text
  FAIL [E-REACTOR-LINEAR-UNTRIGGERED] leak_on_idle.lam:6:15
    violation: Linear port `pkt : Buf` (`¬Unrestricted(Buf)`) is bound in non-triggering `sources` of reaction `sample`. If `pkt` is `Present` at tag `g` while `tick` is `Absent`, `sample` will not execute and the `Buf` resource will leak at tag reset.
    repair:    (1) Move `pkt` into `triggers: (t : Maybe(Int), p : Maybe(Buf))` so every arriving `Buf` triggers `sample` and is consumed; OR (2) change `pkt` to an `Unrestricted` type (`!Bytes`).
  ```
- **Invalid Input B (Intra-Reaction Linear Port Overwrite)**:
  ```text
  reactor DoubleSend {
    input  seed : Int;
    output pkt  : Buf;
    reaction dup stateless (
      triggers: (s : seed),
      effects:  (pkt : OutLin(Buf))
    ) -> 1 {
      let _ = send(~pkt, alloc_buf(s));
      send(~pkt, alloc_buf(s + 1))     // pkt already has type `1 ⊕ Buf`, not `1`!
    }
  }
  ```
- **Expected Structured Diagnostic B**:
  ```text
  FAIL [E-REACTOR-LINEAR-OVERWRITE] double_send.lam:9:5
    violation: Linear output capability `pkt` (`OutLin(Buf) = 1 / (1 ⊕ Buf)`) was already written at 8:13 (`pkt : 1 ⊕ Buf`) and cannot be written again at tag `g` without overwriting and leaking the first `Buf`.
    repair:    (1) Emit at most one `send(~pkt, ...)` per tag and buffer additional `Buf` items via a `logical action next_pkt : Buf [policy: Defer]` scheduled for `(t, m + 1)`; OR (2) declare two separate output ports `pkt1 : Buf, pkt2 : Buf`.
  ```

### NEG-05: Escaping Capability via Closure (`E-REACTOR-CLOSURE-ESCAPE`) & Undeclared Port Access (`E-REACTOR-UNDECLARED-ACCESS`)
- **Invalid Input A (Capturing Port/State Lens in Escaping Closure)**:
  ```text
  reactor EscapeAttempt {
    output out      : Int;
    output callback : Fn(Int, 1);
    reaction leak_cap stateless (
      triggers: (startup),
      effects:  (out : OutShare(Int), callback : OutLin(Fn(Int, 1)))
    ) -> 1 {
      send(~callback, fn(x: Int) -> 1 { set(~out, x) })
    }
  }
  ```
- **Expected Structured Diagnostic A**:
  ```text
  FAIL [E-REACTOR-CLOSURE-ESCAPE] escape.lam:8:21
    violation: Closure `fn(x: Int)` captures reaction effect capability `out` (`OutShare(Int)`). Reaction state lenses, port capabilities, and action handles are tag-scoped `Flow` parameters (`B / B'`) and cannot escape in closures or payloads (`T01`).
    repair:    (1) Send plain data (`Int`) over a port to `EscapeAttempt` and perform `set(~out, x)` inside a declared reaction triggered by that port; OR (2) compute the `Int` result eagerly before `set(~out, val)`.
  ```
- **Invalid Input B (Undeclared Port Access)**:
  ```text
  reactor UndeclaredWrite {
    input  inp : Int;
    output out : Int;
    reaction sneaky stateless (
      triggers: (x : inp)              // omits `effects: (out : OutShare(Int))`
    ) -> 1 {
      set(~out, x)
    }
  }
  ```
- **Expected Structured Diagnostic B**:
  ```text
  FAIL [E-REACTOR-UNDECLARED-ACCESS] undeclared.lam:7:10
    violation: Reaction `sneaky` accesses port `out` of enclosing reactor `UndeclaredWrite` without declaring `out` in `effects`, hiding causal edge `sneaky -> out` from `γ_N`.
    repair:    Add `effects: (out : OutShare(Int))` to the signature of reaction `sneaky`.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-002-1 (Shutdown Drainage of Pending Linear Events in `Q_E`)**: When a reactor program reaches `shutdown` at tag `g_stop` (via bounded execution timeout or explicit stop request), future events `(g_fut, a, payload)` with `g_fut > g_stop` and `¬Unrestricted(A)` may remain queued in `Q_E`. Two clean mechanisms preserve leak-freedom without violating `g_stop` semantics:
  1. **Action Drop Finalizers (Recommended Default)**: Require every action `a : A` with `¬Unrestricted(A)` to associate a deterministic `LPVM_L` destructor `finalize : Fn(A, 1)` (defaulting to type-directed resource close/free) invoked in strict `(tag, reactor_id)` order on remaining `Q_E` entries immediately after `shutdown` reactions complete.
  2. **Bounded Quiescence Drain**: Continue stepping logical microsteps until linear actions empty before firing `shutdown` (risks non-termination if a reaction keeps rescheduling linear events).
  Final choice deferred to `C-008` / runtime integration.
- **Open Question OQ-002-2 (Dynamic Topology Mutations `M(r)` vs. Modal Reactors)**: Lohstroh (2020) includes runtime mutations `M(r)` (`P(m) ∈ Z⁻`) that create/delete child reactors and rewire ports dynamically, requiring incremental runtime cycle detection and invalidating static single-clause `step_tag` verification. Laminar sets `M(r) = ∅` in `Reactor⁰`; if adaptive topologies are needed later, pre-verified finite **Modal Reactors** (switching among statically verified mode DAGs `γ_N^{(mode)}`) fit `LPVM_L` guard trees far cleaner than arbitrary runtime graph mutation.
- **Blind Spot 1 (Stuttering Zeno Microstep Loops, `T03`)**: Rejecting cycles in `γ_N` guarantees that every single tag `g = (t, m)` terminates in bounded DAG steps with a unique Banach fixed point, **but does not prevent stuttering Zeno loops** where zero-delay logical actions (`schedule(~a, 0, ...)`) reschedule themselves infinitely across `(t, 0), (t, 1), (t, 2), ...` so metric time `t` never advances. Discharging Zeno-freedom requires explicit well-founded ranking functions over reactor state `S_r` in the Horn verifier (`C-004` / `C-007`).
- **Blind Spot 2 (Physical-Action Arrival Nondeterminism & Wall-Clock Feasibility)**: `physical action` tags `g_phys` are stamped from external asynchronous clocks/interrupts prior to entering `Q_E`. `Reactor⁰` determinism holds **modulo the stamped input trace** (identical `(g_phys, payload)` sequences yield bit-identical state and output traces across all worker counts), and static `LPVM_L` verification does **not** prove physical worst-case execution time (WCET) or real-time deadline feasibility on target hardware.
