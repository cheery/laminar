# Specification 010: Cross-Tag Reactor Ranking Variants and Superdense Zeno Termination

## Purpose

`CHARTER.md`, `AGENTS.md` (Trap **`T03`**), `specs/002-reactor-ownership.md` (Blind Spot 1), `specs/003-horn-verification.md` (Blind Spot 3), and `specs/004-surface-and-pipeline.md` (Blind Spot 2) identify the remaining liveness boundary across Laminar's concurrency and verification pillars:

1. **Instantaneous DAG acyclicity does not bound microsteps**: `analyze_causality` (`crates/laminar-reactor/src/causality.rs`) enforces that `γ_N(r_root)` is a strict DAG, guaranteeing that every single tag `g = (t, m)` computes a deterministic fixed point. However, `logical action`s add a minimum superdense offset of `(0, 1)` microsteps (`specs/002-reactor-ownership.md` §1.1), so zero-delay cycles `(t, 0) ≺ (t, 1) ≺ (t, 2) ≺ ...` evade `E-REACTOR-CAUSALITY-CYCLE` while preventing metric time `t` from ever advancing (*Lee & Zheng, EMSOFT 2005; Lohstroh et al., ACM TECS 2021*).
2. **Procedure-level `decreases` does not span `EventQueue` dispatches**: Stage 4 `Oct_≠` (`crates/laminar-verify/src/verifier.rs`) proves termination of recursive `LPVM_L` call SCCs (`E-VERIFY-NONTERMINATING-RECURSION`), yet `step_tag_<root>` itself is non-recursive—reactions enqueue future microsteps into `actq_*` lists processed externally by `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`). Consequently, `RetryWorker` (`POS-04` in `specs/004-surface-and-pipeline.md`) previously relied on the runtime `DEFAULT_MAX_TAG_STEPS` (`1_024`) / `--steps` cutoff rather than static proof.

This specification discharges **`T03`** and Blind Spot 2 of `specs/004-surface-and-pipeline.md` (preparing `T03` to graduate from `AGENTS.md` per `DEC-002`) by defining:

1. **Superdense Zeno Characterization**: Proving why lifecycle triggers, external ports, bounded `physical action`s, `min_delay >= 1` actions, and `min_spacing >= 1` actions are already finite at any fixed timestamp $t \in \mathbb{N}$, isolating all microstep non-termination to cyclic SCCs $\mathcal{C} \subseteq A_L^{0,0}$ in the **Zero-Delay Microstep Dependency Graph $\mathcal{G}_0$**.
2. **Zero-Annotation Acyclic Fast Path**: Verifying non-cyclic reactors (`Conservation`, positive-delay timers, one-shot microsteps) with **zero** `decreases` annotations required.
3. **Reactor `decreases <VarExpr>;` Surface Grammar & Scope Rules**: Extending `.lam` reactors while reusing `Keyword::Decreases`, `VarExpr`, and `invariant`-style state resolution (`E-REACTOR-UNDECLARED-ACCESS`).
4. **Pure $\mathcal{C}^{\star}$-Microstep Specialization (`_zeno_step_<root>`) & Lexicographic Soundness Proof**: Reducing non-$\mathcal{C}^{\star}$ triggers to `Absent`, verifying `(Zeno-Bounded)`, `(Zeno-Strict)`, and `(Zeno-NonIncrease)` in `Oct_≠` (`E-VERIFY-ZENO-MICROSTEP`) with **zero runtime instructions** added to `step_tag_<root>`, and proving termination over $(\mathbb{N} \times \mathbb{N}, <_{\text{lex}})$.

---

## Formalism & Design

### 1. Superdense Zeno Characterization (`T03`)

#### 1.1 Stuttering Zeno Microstep Executions
Recall superdense logical tags $g = (t, m) \in \mathbb{N} \times \mathbb{N}$ (`crates/laminar-reactor/src/model.rs`) ordered lexicographically:
$$(t_1, m_1) \prec (t_2, m_2) \iff (t_1 < t_2) \lor (t_1 = t_2 \land m_1 < m_2).$$
At a fixed metric timestamp $t \in \mathbb{N}$, a **stuttering Zeno microstep execution** (*Lee & Zheng, EMSOFT 2005; Lohstroh et al., ACM TECS 2021*) is an infinite strictly increasing tag chain at constant $t$:
$$(t, m_0) \prec (t, m_1) \prec (t, m_2) \prec \dots, \qquad m_0 < m_1 < m_2 < \dots$$
Such a chain traps `ReactorSim` (`crates/laminar-pipeline/src/runtime.rs`) at timestamp $t$ indefinitely, starving any events scheduled at future timestamps $t' > t$ and preventing quiescence.

#### 1.2 Finiteness Lemma for Non-Zero-Delay and External Sources
Over any instantiated reactor hierarchy $R^*(r_{\text{root}})$ (`FlattenedHierarchy`, `crates/laminar-reactor/src/model.rs`), every event source outside zero-delay, zero-spacing logical actions produces at most finitely many microsteps at any fixed timestamp $t \in \mathbb{N}$:

1. **Lifecycle & Root Input Ports**:
   - `startup` executes at most once at `Tag::ORIGIN = (0, 0)`.
   - `shutdown` executes at most once at terminal tag `g_end` (`ShutdownMode`, `specs/007-host-ffi.md` §4.3).
   - External root `input` ports $p \in I(r_{\text{root}})$ enter at most once per external step at the stimulated tag and reset to `Absent` (`inl(*) : 1 ⊕ A_p`) at tag completion (`specs/002-reactor-ownership.md` §1.2); internal reactions cannot write root `input` ports (`E-REACTOR-PORT-DRIVER-CONFLICT`).
2. **Physical Actions ($p \in A_P$)**:
   - By rule `ActCap-Logical-Only` (`E-REACTOR-PHYSICAL-SCHEDULE`, `crates/laminar-reactor/src/ownership.rs` and `specs/007-host-ffi.md` §3.2), reactions cannot bind `ActCap` or call `schedule(~p, ...)` on any `physical action` $p \in A_P$.
   - External host ingress via `ReactorSim::try_push_physical` is statically bounded per physical action by `cap_eff(p) >= 1` (`DEFAULT_PHYSICAL_CAPACITY = 64` or explicit `capacity: k >= 1`, `Cap-Physical-Pos`), so at most $\sum_{p \in A_P} \text{cap}_{\text{eff}}(p)$ pending physical events exist at timestamp $t$ between external host driver calls.
3. **Positive Minimum Delay Logical Actions ($a \in A_L$ with $d_{\min}(a) \ge 1$)**:
   - In `enqueue_scheduled_lists` (`crates/laminar-pipeline/src/runtime.rs`), each scheduled delay `d` is clamped via `delay_u64 = u64::try_from(delay_i64.max(0)).unwrap_or(0)`, and `EventQueue::schedule_logical` (`crates/laminar-reactor/src/lower.rs`) computes `d_eff = d_min(a) + delay_u64` and `g_nom = current_tag.advance(d_eff)`:
     $$g_{\text{nom}} = \begin{cases} (t, m + 1) & \text{if } d_{\text{eff}} = 0, \\ (t + d_{\text{eff}}, 0) & \text{if } d_{\text{eff}} \ge 1. \end{cases}$$
   - Whenever $d_{\min}(a) \ge 1$, $d_{\text{eff}} \ge 1$ holds unconditionally, so $t(g_{\text{nom}}) = t + d_{\text{eff}} > t$. Under every policy (`Defer`, `Drop`, `Replace`), any accepted event is placed at a tag $g_{\text{act}} \succeq g_{\text{nom}}$ whose timestamp satisfies $t(g_{\text{act}}) > t$. Thus $a$ schedules **zero** same-timestamp microsteps at $t$.
4. **Lemma (Spacing Bound)**:
   *Any `logical action` $a \in A_L$ with $s_{\min}(a) \ge 1$ (under any policy `Defer`, `Drop`, or `Replace`) executes **at most once** at any fixed timestamp $t \in \mathbb{N}$.*
   - *Proof*: Let $(t, m_0)$ be the earliest microstep at timestamp $t$ for which `a` enters `EventQueue` (`last_tag = Some(g_last)` with $t(g_{\text{last}}) \ge t$). Consider any subsequent `schedule_logical(a, (t, m), d, v)` invoked during timestamp $t$ ($m \ge m_0$):
     - If $d_{\text{eff}} \ge 1$, `g_nom = (t + d_eff, 0)` has $t(g_{\text{nom}}) > t$.
     - If $d_{\text{eff}} = 0$, `g_nom = (t, m + 1)` satisfies $t(g_{\text{nom}}) = t < t(g_{\text{last}}) + s_{\min}(a)$ because $t(g_{\text{last}}) \ge t$ and $s_{\min}(a) \ge 1$, triggering `spacing_violation = true` in `EventQueue::schedule_logical` (`crates/laminar-reactor/src/lower.rs`):
       - Under `Defer`: `g_act = (g_last.t + s_min, 0)`, so $t(g_{\text{act}}) \ge t + s_{\min}(a) > t$.
       - Under `Drop`: `ScheduleOutcome::Dropped` discards the new event (zero events added at $t$).
       - Under `Replace`: either `g_last` is still pending in `Q_E` (`g_last > current_tag`, overwriting the single slot at `g_last` without adding a second microstep at $t$), or `g_last` already fired (`g_last <= current_tag`), pushing `g_act` to `(g_last.t + s_min, 0)` with $t(g_{\text{act}}) > t$.
     In all cases, at most one event for $a$ ever fires at timestamp $t$. $\blacksquare$

#### 1.3 ActCap Scope Invariant & Zeno-Source Isolation Corollary
In `.lam` (`specs/004-surface-and-pipeline.md` §3.2 & §3.5) and `Reactor⁰` (`specs/002-reactor-ownership.md` §2.3), `ActCap(T)` is valid **only** in reaction `actions` clauses (`ReactionOp::ScheduleAction`, never in `PlainType`, `ParamType`, or closures, **`E-REACTOR-CLOSURE-ESCAPE`**). Since `γ_N` is acyclic and every reaction body has finite factored guard-tree depth, each tag step `(t, m)` executes at most finitely many `schedule` goals.

**Corollary (Zero-Delay Zeno Isolation)**: Define the set of **zero-delay, zero-spacing logical actions**:
$$A_L^{0,0} := \{ a \in A_L^*(r_{\text{root}}) \mid d_{\min}(a) = 0 \land s_{\min}(a) = 0 \}.$$
An infinite stuttering microstep chain $(t, m_0) \prec (t, m_1) \prec \dots$ at fixed $t \in \mathbb{N}$ can occur **only if** infinitely many microsteps at $t$ trigger actions in $A_L^{0,0}$ via `schedule(~b, d, ...)` calls where $b \in A_L^{0,0}$ and $d \le 0$ is reachable.

---

### 2. Zero-Delay Microstep Dependency Graph $\mathcal{G}_0$ & Acyclic Fast Path

#### 2.1 Graph Construction
Over the flattened hierarchy $R^*(r_{\text{root}})$ (`FlattenedHierarchy`, `crates/laminar-reactor/src/model.rs`), construct the directed **zero-delay microstep dependency graph** $\mathcal{G}_0 = (A_L^{0,0}, E_0)$:
- **Vertices**: All logical actions $a \in A_L^{0,0}$ (`origin == Logical && min_delay == 0 && min_spacing == 0`).
- **Same-Tag Port-Trigger Reachability ($r_1 \leadsto_{\gamma_N}^* r_2$)**: Reaction $r_2$ is same-tag activatable from reaction $r_1$ iff either $r_1 = r_2$, or there exists a directed path in `G_dep` (`γ_N` port-trigger subgraph, `crates/laminar-reactor/src/causality.rs`) of alternating `[effect]` $\to$ `[wire]`* $\to$ `[trigger]` edges from $r_1$ to $r_2$. *(Note: priority-only edges `[priority]` without an enabling port chain order concurrently enabled reactions but do not independently trigger downstream reactions.)*
- **Edges ($a \to_0 b \in E_0$)**: A directed edge $a \to_0 b$ exists iff there exist reactions $r_1, r_2$ such that:
  1. $a \in T(r_1)$ ($a$ triggers $r_1$),
  2. $r_1 \leadsto_{\gamma_N}^* r_2$ (within `step_tag`), and
  3. `r_2.body` contains a reachable `ReactionOp::ScheduleAction { action: b, delay, .. }` with $b \in A_L^{0,0}$ whose delay operand `delay` (`LpvmVal`) is **not** statically a positive integer literal `LpvmVal::IntLit(c)` with $c \ge 1$.

*(Dynamic register delays `LpvmVal::Reg(d)` conservatively induce edge $a \to_0 b$ in $\mathcal{G}_0$ so Stage 4 can verify that either `V` decreases whenever `d <= 0` or `d >= 1` holds statically along that path.)*

#### 2.2 Tarjan's SCC Decomposition & Zero-Annotation Fast Path
Compute strongly connected components (SCCs) of $\mathcal{G}_0$ using Tarjan's algorithm (matching `compute_call_sccs` in `crates/laminar-verify/src/verifier.rs`):

- **Definition (Recursive SCC in $\mathcal{G}_0$)**: An SCC $\mathcal{C} \subseteq A_L^{0,0}$ is **recursive** iff $|\mathcal{C}| \ge 2$, or $|\mathcal{C}| = 1$ with self-loop $a \to_0 a \in E_0$.
- **Rule `Zeno-Acyclic-FastPath`**:
  If $\mathcal{G}_0$ contains **zero** recursive SCCs, then every chain in $A_L^{0,0}$ at a fixed timestamp $t$ has length at most $|A_L^{0,0}|$ (and bounded total events by finite `schedule` fan-out per tag). The reactor hierarchy is **statically proven Zeno-free with zero `decreases` annotations required**. All existing acyclic reactors (`Conservation`, `HeartbeatCluster`, `AuditEngine`, and positive-delay periodic timers) verify completely unchanged.
- **Rule `Zeno-Cyclic-Obligation`**:
  If $\mathcal{G}_0$ contains one or more recursive SCCs $\mathcal{C} \subseteq A_L^{0,0}$, then under `verify_horn == true` (`CompileOptions`, `crates/laminar-pipeline/src/pipeline.rs`), every recursive SCC $\mathcal{C}$ must be governed by a valid reactor `decreases V;` variant satisfying §4, otherwise Stage 4 rejects compilation with **`E-VERIFY-ZENO-MICROSTEP`**.

---

### 3. Surface Syntax & Scope Discipline (`decreases <VarExpr>;` inside `reactor`)

#### 3.1 Grammar Extension (`specs/004-surface-and-pipeline.md` §3.5)
Extend `ReactorMember` in `.lam` (`crates/laminar-syntax/src/parser.rs`) with a single optional ranking variant clause:

```ebnf
ReactorMember    ::= "state" Ident ":" PlainType ( "=" Expr )? ";"
                   | "input" Ident ":" PlainType ";"
                   | "output" Ident ":" PlainType ";"
                   | ( "logical" | "physical" ) "action" Ident ":" PlainType ActionAttrs? ";"
                   | "child" Ident "=" Ident ";"
                   | "connect" PortRef "->" PortRef ";"
                   | "invariant" RelFormula ";"
                   | ReactorDecreases
                   | ReactionDecl

ReactorDecreases ::= "decreases" VarExpr ";"
```

- **Zero New Keywords**: Reuses `Keyword::Decreases` (`crates/laminar-syntax/src/lexer.rs`) and `Parser::parse_var_expr` (`crates/laminar-syntax/src/parser.rs`) over `VarExpr` (`crates/laminar-core/src/lpvm.rs`):
  - **Countdown**: `decreases rem;`, `decreases rem + 1;` (`VarExpr::Term`).
  - **Count-up against constant bound**: `decreases 3 - attempts;` (`VarExpr::Diff(Const(3), Var("attempts"))`).
  - **Cross-state bound**: `decreases limit - worker.count;` or `decreases cfg.limit - worker.count;` (`VarExpr::Diff(Var(...), Var(...))`, spanning distinct reactor instances because `Reactor⁰` permits at most one `state` carrier per `reactor` declaration).
  - **Linear container measure**: `decreases len(queue_buf);`, `decreases depth(cursor);`, or `decreases len(buf) - idx;` (`PosTerm::Measure` over built-in structural measures `len`, `depth`).
- **Uniqueness Check (`E-PARSE-UNEXPECTED-TOKEN`)**: A `reactor` declaration may specify **at most one** `decreases` member. A second `decreases` inside the same `reactor { ... }` aborts parsing with **`E-PARSE-UNEXPECTED-TOKEN`** (matching duplicate `decreases` on `proc` in `crates/laminar-syntax/src/parser.rs`).
- **AST Representation**: `SurfaceReactorDecl` (`crates/laminar-syntax/src/surface.rs`) adds `pub decreases: Option<(VarExpr, Span)>`.

#### 3.2 Scope Resolution & Hierarchy Governance (`E-REACTOR-UNDECLARED-ACCESS`)
Every `PosTerm` inside `decreases V;` on reactor `R` resolves identically to `invariant φ;` (`elaborate_reactor_invariants` in `crates/laminar-syntax/src/elaborate.rs`):

1. **State-Only Resolution**:
   - Bare identifier `s` resolves to `R`'s own declared `state s`.
   - Qualified path `c₁....cₖ.s` traverses `children` down from `R` to descendant instance `inst` and resolves `inst.state`.
   - Referencing an unknown child, a stateless reactor (`state == None`), a non-state member (`input` port, `output` port, `action`), an unknown state name, or procedure-only `result` / `post(...)` targets emits **`E-REACTOR-UNDECLARED-ACCESS`** naming the offending path and proposing the declared `state` field.
2. **Lowest Governing Ancestor Binding**:
   For each recursive SCC $\mathcal{C} \subseteq A_L^{0,0}$ in $R^*(r_{\text{root}})$:
   - Let $\text{Owners}(\mathcal{C}) = \{ a.\text{owner} \mid a \in \mathcal{C} \}$ and let $\text{LCA}(\mathcal{C})$ be their lowest common ancestor instance in $R^*(r_{\text{root}})$ (equal to the single owning reactor instance when $\mathcal{C}$ is local to one reactor).
   - Walk the ancestor chain `[LCA(C), parent(LCA(C)), ..., root]` and bind $\mathcal{C}$ to the **deepest** (most specific) ancestor declaring `decreases V;`.
   - Thus a child component such as `RetryWorker` with `decreases 3 - attempts;` self-certifies its local cycle across any enclosing parent composition (`DualWorker`), while cross-child ping-pong cycles declare their variant on the lowest enclosing parent reactor that wires both children together.
   - If no reactor along `[LCA(C) .. root]` declares `decreases`, Stage 4 emits **`E-VERIFY-ZENO-MICROSTEP`**.

---

### 4. Pure-Microstep Specialization & Lexicographic Soundness Proof

#### 4.1 Why Unconditional Decrease on Raw `step_tag_<root>` Fails
Directly requiring $V(S_{\text{out}}) < V(S_0)$ on the full procedure `step_tag_<root>` is unsoundly restrictive for two structural reasons:

1. **Entry-Tag Initialization & State Budget Resets**: On `startup` at `(0, 0)` (e.g., `RetryWorker.boot` sets `~attempts := 1; schedule(~retry, 0, b)`) or when an external `input` port / `physical action` / `min_delay >= 1` timer arrives at `(t, 0)` (e.g., `PacketTokenizer.on_pkt` resets `~rem := 4`), a non-$\mathcal{C}$ reaction legitimately *increases* or *resets* $V(S)$.
2. **Idle Tags & Base-Case Exits**: When no $\mathcal{C}$-action fires (`tag_a == 0`), or when a cyclic reaction reaches its terminal case without scheduling a zero-delay continuation (`attempts >= 3` in `RetryWorker.step`), state remains constant ($V(S_{\text{out}}) = V(S_0)$) rather than strictly decreasing.

#### 4.2 Forward-Closed Component Cone $\mathcal{C}^{\star}$ & Pure-Microstep Specialization (`_zeno_step_<root>`)
To isolate pure same-timestamp microstep transitions while closing both downstream zero-delay action chains and shared-state interactions, define for each recursive SCC $\mathcal{C} \subseteq A_L^{0,0}$ with bound variant $V$:
- **Referenced State Carriers**: $\text{StateVars}(V) = \{ \text{inst}(q) \mid q \in \text{vars}(V) \}$.
- **Same-Tag State Mutation ($\text{Mutates}(b, V)$)**: An action $b \in A_L^{0,0}$ can same-tag-mutate $\text{StateVars}(V)$ iff there exist reactions $r_1, r_2$ with $b \in T(r_1)$, $r_1 \leadsto_{\gamma_N}^* r_2$ (including internal port chains within `step_tag`), and $r_2.\text{owner} \in \text{StateVars}(V)$ with `r_2.decl.state_flow.is_some()`.
- **Forward-Closed Component Cone $\mathcal{C}^{\star}(\mathcal{C})$**: Let $\text{Reach}_{\mathcal{G}_0}(X) \subseteq A_L^{0,0}$ denote all vertices reachable from $X$ via directed paths of length $\ge 0$ in $\mathcal{G}_0$. Define $\mathcal{C}^{\star}(\mathcal{C})$ as the least fixed point containing $\text{Reach}_{\mathcal{G}_0}(\mathcal{C})$ and closed under: whenever a recursive SCC $\mathcal{C}' \subseteq A_L^{0,0}$ has some $b \in \text{Reach}_{\mathcal{G}_0}(\mathcal{C}')$ with $\text{Mutates}(b, V)$ and $\text{StateVars}(V)$ overlaps $\mathcal{C}^{\star}$, include $\text{Reach}_{\mathcal{G}_0}(\mathcal{C}') \subseteq \mathcal{C}^{\star}(\mathcal{C})$.
  - **Sink Closure Property**: By construction, $\mathcal{C}^{\star}(\mathcal{C})$ is **forward-closed** in $\mathcal{G}_0$: for every $b \in \mathcal{C}^{\star}(\mathcal{C})$ and every edge $b \to_0 c \in E_0$, $c \in \mathcal{C}^{\star}(\mathcal{C})$. Thus no action inside $\mathcal{C}^{\star}(\mathcal{C})$ can ever schedule a zero-delay action in $A_L^{0,0} \setminus \mathcal{C}^{\star}(\mathcal{C})$ (closing indirect chains $w \to_0 h_1 \to_0 h_2$), while independent child SCCs touching disjoint states (`DualWorker`) still satisfy $\mathcal{C}^{\star}(\mathcal{C}_1) \cap \mathcal{C}^{\star}(\mathcal{C}_2) = \emptyset$ and single-SCC reactors satisfy $\mathcal{C}^{\star}(\mathcal{C}) = \mathcal{C}$!

During Stage 4 (`verify_horn == true`, `crates/laminar-pipeline/src/bridge.rs` & `crates/laminar-verify/src/verifier.rs`), construct a **verification-only** procedure `_zeno_step_<root>` per recursive SCC $\mathcal{C}$ (never emitted into the final Stage 5/6 executable `LpvmModule`, adding **0 runtime instructions** to `step_tag_<root>`):

1. **Full Inlining Before Specialization**:
   Start from the whole-tag factored guard tree of `step_tag_<root>` after unfolding all `react_*` and `join_*` procedures (`specialize_reactor_step_tag` in `crates/laminar-pipeline/src/bridge.rs`), additionally unfolding any uncontracted non-recursive `*_branch_*` helpers synthesized by `lower_non_tail_branch` (`crates/laminar-flow/src/lower.rs`) so piecewise delay assignments (`let d = if retries < 3 { 0 } else { 50 };`) retain path-exact guard correlations rather than losing precision at convex Octagon joins.
2. **Binding Non-$\mathcal{C}^{\star}$ Triggers to `Absent` + Constant Sum Folding**:
   Keep persistent state parameters `S_0` / `S_out` and triggered action parameters `{ a_in : 1 ⊕ A_a | a ∈ C* }` as head parameters. Bind every other trigger parameter (`startup_in`, `shutdown_in`, all root `input` ports, all `physical action`s, and all `logical action`s $a \notin \mathcal{C}^{\star}$) at entry to `Absent` (`PackInl { in_val: None, sum_out: ... }`), then run `reduce_known_sums_in_proc` (`crates/laminar-pipeline/src/bridge.rs`).
   - All single-trigger non-$\mathcal{C}^{\star}$ reactions (such as `boot`, `teardown`, and external port handlers) fold away completely (`inspect_tag` $\to$ `const_int(0)` $\to$ `switch_cmp ==(0, 0)` takes `true`).
   - All internal ports written solely by folded-away reactions become `PackInl(None)` transitively.
   - Disjunctive multi-trigger reactions mixing $a \in \mathcal{C}^{\star}$ and non-$\mathcal{C}^{\star}$ triggers keep only their $a$-triggered execution path with the non-$\mathcal{C}^{\star}$ summand folded to `inl(_)`.
3. **Invariant Precondition Seeding (`requires`)**:
   Attach all active reactor `invariant` clauses (`elaborate_reactor_invariants`, `crates/laminar-syntax/src/elaborate.rs`) mapped to entry state `S_0` as `requires` of `_zeno_step_<root>`. *(Soundness: `step_tag_<root>` and `(0, 0)` initiation already prove every declared `invariant` inductively across all reachable states $S_{(t,m)}$.)*
4. **Control-Flag Threading (`zeno_fired` and `zeno_cont`)**:
   Initialize two scalar flags `zeno_fired = 0` and `zeno_cont = 0` (`Int`):
   - **Action Fired Flag (`zeno_fired`)**: `zeno_fired = 1` iff $\bigvee_{a \in \mathcal{C}^{\star}} (\text{tag}_a \ne 0)$ (every leaf where `zeno_fired == 0` corresponds to an idle tag where zero $\mathcal{C}^{\star}$ events were popped and is skipped).
   - **Same-Timestamp Continuation Flag (`zeno_cont`)**: At every `schedule(~b, d, ...)` goal executed along a path where $b \in \mathcal{C}^{\star}$:
     - If `d` is `LpvmVal::IntLit(c)` with `c <= 0`: update `zeno_cont := 1` (`const_int(1)`).
     - If `d` is `LpvmVal::IntLit(c)` with `c >= 1`: leave `zeno_cont` unchanged (targets $(t + c, 0)$ with $t + c > t$).
     - If `d` is a register `LpvmVal::Reg(d_reg)`: split the factored guard tree at the `schedule` site using an involutive complementary guard:
       ```text
       switch_cmp <=(d_reg, 0) {
         true:  const_int(1 ; zeno_cont_next), <continue with zeno_cont_next>
         false: <continue with previous zeno_cont>
       }
       ```
       Because `enqueue_scheduled_lists` clamps delays via `delay_i64.max(0)`, `d_reg <= 0` schedules at `(t, m + 1)` while `d_reg >= 1` schedules at `(t + d_reg, 0)` with $t' > t$.

#### 4.3 The Three `Oct_≠` Obligations at `_zeno_step_<root>` Leaves
Let $V_0 = V(S_0)$ and $V_{\text{out}} = V(S_{\text{out}})$ be the entry and exit symbolic evaluations of `decreases V;` (`eval_var_expr_symbolic`, `crates/laminar-verify/src/verifier.rs`). At every reachable leaf `ε` of `_zeno_step_<root>` where **`zeno_fired == 1`**, `Oct_≠` verifies:

- **When `zeno_cont == 1`** (at least one $b \in \mathcal{C}^{\star}$ scheduled with `d <= 0` at timestamp $t$):
  1. **`(Zeno-Bounded)`**: `0 <= V_out`
  2. **`(Zeno-Strict)`**: `V_out < V_0` (i.e., `V_out <= V_0 - 1`)
  *(Over $\mathbb{Z}$, `(Zeno-Bounded)` and `(Zeno-Strict)` together imply `1 <= V_0`, so `0 <= V_0` holds automatically without a separate check.)*
- **When `zeno_cont == 0`** (no $b \in \mathcal{C}^{\star}$ scheduled with `d <= 0` at timestamp $t$):
  3. **`(Zeno-NonIncrease)`**: `V_out <= V_0`
  *(Crucially, `(Zeno-NonIncrease)` does **not** require `0 <= V_0`, allowing unannotated reactors such as `RetryWorker` to take a terminating exit branch `attempts_0 >= 3` where `3 - attempts_0 <= 0` without needing an extra `invariant attempts <= 3;`!)*

For single-variable expressions (`VarExpr::Term` or `VarExpr::Diff` with one `Const`, such as `3 - attempts`), `(Zeno-Strict)` and `(Zeno-NonIncrease)` reduce to single exact 2-variable `Oct_≠` inequalities (`find_counterexample`). For two-variable differences `X - Y + c` (`limit - worker.count`), `(Zeno-Strict)` reuses `check_variant_decrease` (`diff_variant_fast_proven` + `build_diff_failure_cubes` in `crates/laminar-verify/src/verifier.rs`), and `(Zeno-NonIncrease)` uses `diff_variant_fast_proven` with `rhs_bound = curr.offset - next.offset` and negated non-increase failure cubes (`vn > vc`).

Any unproven obligation extracts a minimal-magnitude `Oct_≠` state counterexample witness (`S_0` and `S_out`) and aborts Stage 4 with **`E-VERIFY-ZENO-MICROSTEP`**.

#### 4.4 Theorem (Superdense Microstep Lexicographic Termination)
*Suppose every recursive SCC $\mathcal{C} \subseteq A_L^{0,0}$ in $R^*(r_{\text{root}})$ passes `(Zeno-Bounded)`, `(Zeno-Strict)`, and `(Zeno-NonIncrease)` on `_zeno_step_<root>`. Then at every metric timestamp $t \in \mathbb{N}$, `ReactorSim` executes only finitely many superdense tags $(t, m_0) \prec (t, m_1) \prec \dots \prec (t, m_K)$ before either reaching quiescence or advancing strictly to some tag $(t', 0)$ with $t' > t$.*

- **Proof**: Fix any metric timestamp $t \in \mathbb{N}$ and suppose for contradiction an execution produces an infinite chain $(t, m_0) \prec (t, m_1) \prec \dots$ at constant $t$.
  1. Because $\mathcal{G}_0$ has finitely many actions and the SCC DAG of $\mathcal{G}_0$ is finite, at least one recursive SCC $\mathcal{C}$ fires infinitely often at $t$. Choose a topologically minimal (source-most) infinitely firing recursive SCC $\mathcal{C}$ with closure $\mathcal{C}^{\star} = \mathcal{C}^{\star}(\mathcal{C})$ and bound variant $V$.
  2. By the **Finiteness Lemma** (§1.2) and minimality of $\mathcal{C}$ in the SCC DAG, all triggers from `startup`, `shutdown`, root inputs, `physical action`s, `min_delay >= 1` actions, `min_spacing >= 1` actions, acyclic $A_L^{0,0}$ upstream of $\mathcal{C}$, and upstream recursive SCCs stop firing permanently after some finite microstep $m^*$ at timestamp $t$. Moreover, any independent recursive SCC outside $\mathcal{C}^{\star}$ touches state disjoint from $\text{StateVars}(V)$. Thus for all $i \ge m^*$, every transition firing an action in $\mathcal{C}^{\star}$ executes a concrete trace of `_zeno_step_<root>` with `zeno_fired == 1` (relative to $\text{StateVars}(V)$).
  3. Define the lexicographic well-founded measure at the entry of each $\mathcal{C}^{\star}$-firing tag $(t, m_i)$ ($i \ge m^*$):
     $$\mu(t, m_i) := \Bigl(\max\bigl(0,\, V(S_{(t, m_i)})\bigr),\;\; \bigl|Q_{\mathcal{C}^{\star}, =t}(m_i)\bigr|\Bigr) \in \mathbb{N} \times \mathbb{N},$$
     where $Q_{\mathcal{C}^{\star}, =t}(m_i)$ is the set of pending `(tag, action_name)` entries in `EventQueue::queue` with `tag.t == t` and `action_name ∈ C*` immediately *before* popping $(t, m_i)$.
  4. On each step $i \ge m^*$ where `zeno_fired == 1`, there are two exhaustive cases:
     - **Case 1 (`zeno_cont == 1`)**: By `(Zeno-Bounded)` and `(Zeno-Strict)`, $0 \le V(S_{\text{out}}) \le V(S_0) - 1$, which implies $V(S_0) \ge 1$. Hence:
       $$\max\bigl(0,\, V(S_{\text{out}})\bigr) = V(S_{\text{out}}) < V(S_0) = \max\bigl(0,\, V(S_0)\bigr),$$
       so $\mu(t, m_{i+1}) <_{\text{lex}} \mu(t, m_i)$ unconditionally—even if `schedule` with `policy: Defer` pushed two or more new events into $Q_{\mathcal{C}^{\star}, =t}$!
     - **Case 2 (`zeno_cont == 0`)**: By the **Sink Closure Property** of $\mathcal{C}^{\star}$ (§4.2), no action in $\mathcal{C}^{\star}$ has an $E_0$-edge to $A_L^{0,0} \setminus \mathcal{C}^{\star}$; thus every `schedule(~b, d, ...)` executed on this path either targets an action with $d_{\min}(b) \ge 1 \lor s_{\min}(b) \ge 1$ (bounded by §1.2) or uses $d \ge 1$ (`d_eff >= 1`), placing any new event at timestamp $t' > t$. Zero new timestamp-$t$ events enter $Q_{\mathcal{C}^{\star}, =t}$ (neither directly nor via intermediate $A_L^{0,0}$ actions), while at least one timestamp-$t$ $\mathcal{C}^{\star}$-event was popped at $(t, m_i)$ (`zeno_fired == 1`), so $|Q_{\mathcal{C}^{\star}, =t}(m_{i+1})| \le |Q_{\mathcal{C}^{\star}, =t}(m_i)| - 1$. Simultaneously, `(Zeno-NonIncrease)` guarantees $V(S_{\text{out}}) \le V(S_0)$, and since $x \mapsto \max(0, x)$ is monotonically non-decreasing on $\mathbb{Z}$, $\max(0, V(S_{\text{out}})) \le \max(0, V(S_0))$. Thus $\mu(t, m_{i+1}) <_{\text{lex}} \mu(t, m_i)$ strictly!
  5. **Why `(Zeno-NonIncrease)` is Essential**: Without `(Zeno-NonIncrease)`, a reaction scheduling $k \ge 2$ `Defer`-queued events on `V > 0` (`schedule(~w, 0); schedule(~w, 0);`) could enter a non-scheduling `else` branch (`zeno_cont == 0`) at `(t, m + 1)`, reset `~V := 1`, and trigger the already-queued `(t, m + 2)` event with restored budget—sustaining an infinite Zeno loop (`NEG-04`).
  6. Since $(\mathbb{N} \times \mathbb{N}, <_{\text{lex}})$ is well-founded, $\mu(t, m_i)$ cannot descend infinitely; therefore $\mathcal{C}^{\star}$ can fire only finitely many times at $t$, contradicting the choice of $\mathcal{C}$. $\blacksquare$

#### 4.5 Pipeline Integration, `RetryWorker` Upgrade, and `T03` Graduation
- **Diagnostic Code `E-VERIFY-ZENO-MICROSTEP`**: Added to `crates/laminar-verify/src/verifier.rs` and reported under `laminar verify`, `laminar emit-lpvm` (without skipping Stage 4), and `laminar run` (`verify_horn == true`). Meanwhile, `laminar check` (`CompileOptions::without_horn_verify()`, `verify_horn == false`) continues to run Stages 1, 2, 3, and 5 without Stage 4 `Oct_≠`.
- **Upgrading `RetryWorker` (`POS-04` in `specs/004-surface-and-pipeline.md`)**: Adding the single line `decreases 3 - attempts;` inside `reactor RetryWorker` upgrades `POS-04` from runtime-step-bounded (`--steps 5`) to statically proven Zeno-free under `laminar verify` and `laminar run`, with zero `invariant` annotations and zero runtime overhead (`POS-01`).
- **Trap Graduation (`DEC-002`)**: Once implemented and tested in `laminar-verify` and `laminar-pipeline`, Trap **`T03`** in `AGENTS.md` graduates from prose into mechanical Stage-4 verification.

---

## Positive Examples

### POS-01: Upgraded `RetryWorker` (`decreases 3 - attempts;`) with Full `Oct_≠` Derivation
- **File (`retry_worker.lam` — upgrading `POS-04` of `specs/004-surface-and-pipeline.md`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor RetryWorker {
    state attempts : Int = 0;
    output done    : Int;
    logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases 3 - attempts;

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
- **Static $\mathcal{G}_0$ & Pure-Microstep Verification Trace**:
  1. **Graph $\mathcal{G}_0$**: $A_L^{0,0} = \{\text{retry}\}$, edge `retry ->_0 retry` via `step` (`schedule(~retry, 0, b)`). Single recursive SCC $\mathcal{C} = \{\text{retry}\}$ governed by `decreases 3 - attempts;`.
  2. **Specialization (`_zeno_step_RetryWorker`)**: Binds `startup_in` (`∉ C*`) to `PackInl(None)` (`Absent`). `reduce_known_sums_in_proc` folds `boot` away completely (so `~attempts := 1` never disturbs microstep obligations).
  3. **Branch 1 (`tag_retry == 0`)**: `zeno_fired = 0` (idle tag skipped).
  4. **Branch 2 (`tag_retry != 0`, `zeno_fired = 1`)**:
     - `attempts_0 >= 3` (`true` arm): calls `checksum_and_free`, writes `done`, keeps `attempts_out == attempts_0`, `zeno_cont = 0`.
       - **`(Zeno-NonIncrease)`**: `3 - attempts_out <= 3 - attempts_0` $\iff$ `attempts_0 <= attempts_out`; negated `attempts_out <= attempts_0 - 1` meets `attempts_out == attempts_0` $\to \bot$. *(Notice: zero `invariant attempts <= 3;` is needed because `zeno_cont == 0` requires only `(Zeno-NonIncrease)`!)*
     - `attempts_0 <= 2` (`false` arm): updates `attempts_out = attempts_0 + 1`, calls `schedule(~retry, 0, b)`, setting `zeno_cont = 1`.
       - **`(Zeno-Bounded)`**: `0 <= 3 - attempts_out` $\iff$ `attempts_out <= 3`; from `attempts_0 <= 2` and `attempts_out == attempts_0 + 1`, `Oct_≠` derives `attempts_out <= 3`; negated `attempts_out >= 4` $\to \bot$.
       - **`(Zeno-Strict)`**: `3 - attempts_out < 3 - attempts_0` $\iff$ `attempts_0 < attempts_out`; negated `attempts_out <= attempts_0` meets `attempts_out == attempts_0 + 1` $\to \bot$.
- **Expected CLI Result (`laminar verify retry_worker.lam`, exit code `0`)**:
  ```text
  OK: verified retry_worker.lam (2 proc(s), 1 reactor(s))
  ```
  *(`_zeno_step_RetryWorker` is erased prior to Stage 5/6, so `step_tag_RetryWorker` executes identically to `POS-04` with zero added runtime instructions.)*

### POS-02: External-Port Reset at `(t, 0)` + Zero-Delay Microstep Drain (`PacketTokenizer`)
- **File (`packet_tokenizer.lam`)**:
  ```lam
  reactor PacketTokenizer {
    state  rem   : Int = 0;
    input  pkt   : Int;
    output token : Int;
    logical action chunk : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases rem;

    reaction on_pkt priority 1 (
      state:    rem : Int / Int,
      triggers: (p : pkt),
      actions:  (chunk : ActCap(1))
    ) -> 1 {
      ~rem := 4;
      schedule(~chunk, 0);
    }

    reaction emit_chunk priority 2 (
      state:    rem : Int / Int,
      triggers: (chunk),
      effects:  (token : OutShare(Int)),
      actions:  (chunk : ActCap(1))
    ) -> 1 {
      if rem > 0 {
        set(~token, rem);
        ~rem := rem - 1;
        if rem > 0 {
          schedule(~chunk, 0);
        }
      }
    }
  }
  ```
- **Verification Trace**:
  - `on_pkt` resets `~rem := 4` (increasing `rem`!) when root input `pkt` arrives at `(t, 0)`. Because `pkt ∉ C* = {chunk}`, binding `pkt_in = PackInl(None)` in `_zeno_step_PacketTokenizer` folds `on_pkt` away completely.
  - Inside `emit_chunk` (`zeno_fired = 1`):
    - Path `rem_0 >= 1` and `rem_1 = rem_0 - 1 >= 1`: `schedule(~chunk, 0)` sets `zeno_cont = 1`; `(Zeno-Bounded)` (`rem_out = rem_1 >= 1 >= 0`) and `(Zeno-Strict)` (`rem_out = rem_0 - 1 < rem_0`) both reduce to `⊥`.
    - Path `rem_0 >= 1` and `rem_1 = 0`: no `schedule` (`zeno_cont = 0`); `(Zeno-NonIncrease)` (`rem_0 - 1 <= rem_0`) reduces to `⊥`.
    - Path `rem_0 <= 0`: no `schedule` (`zeno_cont = 0`, `rem_out == rem_0`); `(Zeno-NonIncrease)` reduces to `⊥`.
- **Expected Result**: `laminar verify packet_tokenizer.lam` exits `0`; every arriving `pkt` at `(t, 0)` drains tokens across `(t, 1)..(t, 4)` in strictly bounded microsteps.

### POS-03: Mutual Two-Action Ping-Pong (`PingPong`) & Adaptive Dynamic Backoff (`AdaptiveBackoff`)
- **File A (`ping_pong.lam` — Mutual Cycle `ping ->_0 pong ->_0 ping`)**:
  ```lam
  reactor PingPong {
    state credits : Int = 4;
    output out_step : Int;
    logical action ping : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    logical action pong : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases credits;

    reaction boot priority 1 (
      triggers: (startup),
      actions:  (ping : ActCap(1))
    ) -> 1 {
      schedule(~ping, 0);
    }

    reaction on_ping priority 2 (
      state:    credits : Int / Int,
      triggers: (ping),
      actions:  (pong : ActCap(1))
    ) -> 1 {
      if credits > 0 {
        ~credits := credits - 1;
        schedule(~pong, 0);
      }
    }

    reaction on_pong priority 3 (
      state:    credits : Int / Int,
      triggers: (pong),
      effects:  (out_step : OutShare(Int)),
      actions:  (ping : ActCap(1))
    ) -> 1 {
      set(~out_step, credits);
      if credits > 0 {
        ~credits := credits - 1;
        schedule(~ping, 0);
      }
    }
  }
  ```
- **Verification Trace A**: $\mathcal{G}_0$ has SCC $\mathcal{C} = \{\text{ping}, \text{pong}\}$ (`ping ->_0 pong` and `pong ->_0 ping`). On every path where `ping` or `pong` (or both!) fire (`zeno_fired = 1`): if either schedules (`zeno_cont = 1`), `credits` drops by `1` or `2` while staying `>= 0` (`(Zeno-Bounded)` & `(Zeno-Strict)`); if neither schedules (`credits_0 <= 0`, `zeno_cont = 0`), `credits_out == credits_0` (`(Zeno-NonIncrease)`).
- **File B (`adaptive_backoff.lam` — Dynamic Delay Expression)**:
  ```lam
  reactor AdaptiveBackoff {
    state retries : Int = 0;
    output sent_at_retry : Int;
    logical action retry : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases 3 - retries;

    reaction boot priority 1 (
      triggers: (startup),
      actions:  (retry : ActCap(1))
    ) -> 1 {
      schedule(~retry, 0);
    }

    reaction attempt priority 2 (
      state:    retries : Int / Int,
      triggers: (retry),
      effects:  (sent_at_retry : OutShare(Int)),
      actions:  (retry : ActCap(1))
    ) -> 1 {
      set(~sent_at_retry, retries);
      let delay = if retries < 3 { 0 } else { 50 };
      if retries < 3 {
        ~retries := retries + 1;
        schedule(~retry, delay);
      } else {
        schedule(~retry, delay);
      }
    }
  }
  ```
- **Verification Trace B**: Because `delay` is a register (`LpvmVal::Reg`), $\mathcal{G}_0$ adds edge `retry ->_0 retry`. In `_zeno_step_AdaptiveBackoff`, unfolding the non-recursive `*_branch_*` helper splits on `retries_0 < 3`:
  - `true` (`retries_0 <= 2`): `delay = 0`, `switch_cmp <=(0, 0)` evaluates to `zeno_cont = 1`, `retries_out = retries_0 + 1 <= 3`, proving `(Zeno-Bounded)` and `(Zeno-Strict)`.
  - `false` (`retries_0 >= 3`): `delay = 50`, `switch_cmp <=(50, 0)` evaluates to `false` (`zeno_cont = 0`, metric advance to `(t + 50, 0)`), and `retries_out == retries_0` satisfies `(Zeno-NonIncrease)` without requiring any change to `retries`.

### POS-04: Zero-Copy Linear Container Variant `decreases len(queue_buf);` (`BatchDrainer`)
- **File (`batch_drainer.lam`)**:
  ```lam
  extern proc pack_nil() -> List(Buf);
  extern proc len_list(xs: List(Buf) / List(Buf)) -> Int;
  extern proc uncons_buf(xs: List(Buf)) -> Buf * List(Buf)
    requires 1 <= len(xs)
    ensures  len(xs) >= 1;
  extern proc cons_buf(h: Buf, t: List(Buf)) -> List(Buf);
  extern proc checksum_and_free(b: Buf) -> Int;
  extern proc free_empty_buf_list(xs: List(Buf)) -> 1
    requires len(xs) == 0;

  requires 1 <= len(xs)
  ensures  len(xs) == len(post(xs)) + 1
  proc pop_head(xs: List(Buf) / List(Buf)) -> Buf {
    let (h, t) = uncons_buf(xs);
    ~xs := t;
    h
  }

  ensures len(post(xs)) == len(xs) + 1
  proc push_head(xs: List(Buf) / List(Buf), b: Buf) -> 1 {
    ~xs := cons_buf(b, xs);
  }

  decreases len(xs)
  proc free_all_bufs(xs: List(Buf)) -> 1 {
    let n = len_list(~xs);
    if n > 0 {
      let (h, t) = uncons_buf(xs);
      let _ = checksum_and_free(h);
      free_all_bufs(t)
    } else {
      free_empty_buf_list(xs)
    }
  }

  reactor BatchDrainer {
    state queue_buf : List(Buf);
    input ingest    : Buf;
    output sum_out  : Int;
    logical action drain : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases len(queue_buf);

    reaction boot priority 1 (
      state:    queue_buf : 1 / List(Buf),
      triggers: (startup)
    ) -> 1 {
      ~queue_buf := pack_nil();
    }

    reaction on_ingest priority 2 (
      state:    queue_buf : List(Buf) / List(Buf),
      triggers: (b : ingest),
      actions:  (drain : ActCap(1))
    ) -> 1 {
      push_head(~queue_buf, b);
      schedule(~drain, 0);
    }

    reaction drain_step priority 3 (
      state:    queue_buf : List(Buf) / List(Buf),
      triggers: (drain),
      effects:  (sum_out : OutShare(Int)),
      actions:  (drain : ActCap(1))
    ) -> 1 {
      let n = len_list(~queue_buf);
      if n > 0 {
        let pkt = pop_head(~queue_buf);
        let c = checksum_and_free(pkt);
        set(~sum_out, c);
        schedule(~drain, 0);
      }
    }

    reaction teardown priority 4 (
      state:    queue_buf : List(Buf) / 1,
      triggers: (shutdown)
    ) -> 1 {
      free_all_bufs(queue_buf);
    }
  }
  ```
- **Verification Trace**:
  - `boot`, `on_ingest`, and `teardown` fold away in `_zeno_step_BatchDrainer` because `startup`, `ingest`, and `shutdown` are outside $\mathcal{C}^{\star} = \{\text{drain}\}$.
  - Inside `drain_step`: `len_list` (`PureObserver`, `T05`) threads `queue_buf_0 -> queue_buf_1` with `n_0 == len(queue_buf_0) == len(queue_buf_1) >= 0`.
  - On `n_0 > 0` (`zeno_cont = 1`): `1 <= len(queue_buf_1)` discharges `pop_head`'s `requires`, and `pop_head`'s `ensures` yields `len(queue_buf_0) == len(queue_buf_out) + 1` (`0 <= len(queue_buf_out) < len(queue_buf_0)`), proving `(Zeno-Bounded)` and `(Zeno-Strict)`.
  - On `n_0 <= 0` (`zeno_cont = 0`): `len(queue_buf_out) == len(queue_buf_0)` satisfies `(Zeno-NonIncrease)`.
  - Every `Buf` and `List(Buf)` maintains exact syntactic single-consumption (`1`) across Stage 5 `laminar_lpvm::verify_module` with zero copies.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unannotated Zero-Delay Cycle (`E-VERIFY-ZENO-MICROSTEP`)
- **Invalid Input (`retry_unannotated.lam`)**:
  Identical to `POS-01` (`RetryWorker`), omitting `decreases 3 - attempts;`.
- **Expected CLI Output (`laminar verify retry_unannotated.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-ZENO-MICROSTEP] retry_unannotated.lam:5:1
    violation:  Zero-delay microstep cycle detected in `G_0(RetryWorker)`:
                `RetryWorker.step` -> `retry` (`min_delay: 0, min_spacing: 0`) -> `RetryWorker.step`, with no governing `decreases` state ranking variant on `RetryWorker` or any ancestor reactor.
    repair:     (1) Add a non-negative ranking variant on `RetryWorker` (e.g., `decreases 3 - attempts;`); (2) set `min_delay: 1` or `min_spacing: 1` on `logical action retry` so metric time advances; OR (3) pass an explicit positive integer delay `schedule(~retry, 1, b)`
    blind_spot: Bounds zero-delay logical-action microstep chains at fixed metric timestamp `t` under `verify_horn == true`; `laminar check` skips Stage 4 `Oct_≠` verification, and metric-advancing `min_delay >= 1` loops remain unbounded without `--steps`.
  ```

### NEG-02: Forgotten State Update Failing `(Zeno-Strict)` (`E-VERIFY-ZENO-MICROSTEP`)
- **Invalid Input (`forgot_bump.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor ForgotBump {
    state attempts : Int = 0;
    output done    : Int;
    logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases 3 - attempts;

    reaction boot priority 1 (
      state:    attempts : Int / Int,
      triggers: (startup),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      ~attempts := 1;
      schedule(~retry, 0, alloc_buf(10));
    }

    reaction step priority 2 (
      state:    attempts : Int / Int,
      triggers: (b : retry),
      effects:  (done : OutShare(Int)),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      if attempts >= 3 {
        set(~done, checksum_and_free(b));
      } else {
        ~attempts := attempts;        // BUG: forgot `+ 1`!
        schedule(~retry, 0, b);
      }
    }
  }
  ```
- **Backward Failure Trace**: On the `else` branch (`attempts_0 <= 2`), `zeno_cont = 1` and `attempts_out == attempts_0`. Negated `(Zeno-Strict)` (`3 - attempts_out >= 3 - attempts_0` $\iff$ `attempts_out <= attempts_0`) reaches entry with `attempts_0 <= 2`; minimal-magnitude greedy witness picks `attempts_0 = 0` (`attempts_out = 0`, `variant_curr = 3, variant_next = 3`).
- **Expected CLI Output (`laminar verify forgot_bump.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-ZENO-MICROSTEP] forgot_bump.lam:8:3
    violation:  Zero-delay microstep transition in `ForgotBump.step` fails `(Zeno-Strict)` for `decreases 3 - attempts`: under entry state witness `attempts_0 = 0`, scheduling `retry` with delay `0` yields `attempts_out = 0` (`variant_curr = 3, variant_next = 3`, not strictly decreasing).
    repair:     (1) Update `attempts` toward the bound before rescheduling (`~attempts := attempts + 1;`); OR (2) pass a positive metric delay `>= 1` at `schedule(~retry, 1, b)` on the non-decreasing path
    blind_spot: Verifies unit-coefficient `Oct_≠` state variants at fixed metric timestamp `t`; non-linear variants and advancing-time loops (`min_delay >= 1`) are not bounded statically.
  ```

### NEG-03: Missing Lower Guard Failing `(Zeno-Bounded)` (`E-VERIFY-ZENO-MICROSTEP`)
- **Invalid Input (`unbounded_countdown.lam`)**:
  ```lam
  reactor UnboundedCountdown {
    state rem : Int = 2;
    logical action tick : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases rem;

    reaction boot priority 1 (
      triggers: (startup),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      schedule(~tick, 0);
    }

    reaction step priority 2 (
      state:    rem : Int / Int,
      triggers: (tick),
      actions:  (tick : ActCap(1))
    ) -> 1 {
      ~rem := rem - 1;                // BUG: unguarded decrement goes negative past 0!
      schedule(~tick, 0);
    }
  }
  ```
- **Backward Failure Trace**: `(Zeno-Bounded)` checks `0 <= rem_out`. Negating to `rem_out <= -1` and stepping backward across `sub_int(rem_0, 1 ; rem_out)` yields `rem_0 <= 0`, extracting minimal witness `rem_0 = 0, rem_out = -1` (`variant_curr = 0, variant_next = -1`).
- **Expected CLI Output (`laminar verify unbounded_countdown.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-ZENO-MICROSTEP] unbounded_countdown.lam:4:3
    violation:  Zero-delay microstep transition in `UnboundedCountdown.step` fails `(Zeno-Bounded)` for `decreases rem`: under entry state witness `rem_0 = 0`, scheduling `tick` with delay `0` yields `rem_out = -1 < 0` (`variant_curr = 0, variant_next = -1`).
    repair:     (1) Guard decrement and `schedule(~tick, 0)` behind `if rem > 0 { ... }`; OR (2) establish `invariant rem >= 1;` on `UnboundedCountdown` alongside a base-case exit before `rem` reaches `0`
    blind_spot: Verifies `0 <= V(S_out)` over mathematical integers `ℤ` rather than wrapped machine bit-widths.
  ```

### NEG-04: Multi-Schedule Reset Sneak Attack (`(Zeno-NonIncrease)`) & Undeclared Variant Identifier (`E-REACTOR-UNDECLARED-ACCESS`)
- **Invalid Input A (`multi_sched_reset.lam` — Why `(Zeno-NonIncrease)` Is Mandatory)**:
  ```lam
  reactor MultiSchedReset {
    state rem : Int = 1;
    logical action w : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases rem;

    reaction boot priority 1 (
      triggers: (startup),
      actions:  (w : ActCap(1))
    ) -> 1 {
      schedule(~w, 0);
    }

    reaction step priority 2 (
      state:    rem : Int / Int,
      triggers: (w),
      actions:  (w : ActCap(1))
    ) -> 1 {
      if rem > 0 {
        ~rem := rem - 1;
        schedule(~w, 0);
        schedule(~w, 0);              // Enqueues TWO `Defer` events at `(t, m + 1)` and `(t, m + 2)`!
      } else {
        ~rem := 1;                    // BUG: refuels `rem` on non-scheduling arm for queued `(t, m + 2)`!
      }
    }
  }
  ```
- **Expected CLI Output A (`laminar verify multi_sched_reset.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-ZENO-MICROSTEP] multi_sched_reset.lam:4:3
    violation:  Zero-delay microstep transition in `MultiSchedReset.step` (`else` branch) fails `(Zeno-NonIncrease)` for `decreases rem`: under entry state witness `rem_0 = 0`, executing without a zero-delay schedule yields `rem_out = 1 > 0` (`variant_curr = 0, variant_next = 1`), permitting previously queued `Defer` events at timestamp `t` to refuel an infinite Zeno loop.
    repair:     (1) Leave `rem` unchanged (or non-increasing, `rem_out <= rem_0`) on branches that do not schedule `w` with delay `0`; OR (2) guard resets exclusively behind external ports, `startup`, or `min_delay >= 1` actions
  ```
- **Invalid Input B (`bad_decreases_port.lam` — Port Referenced Instead of State)**:
  ```lam
  reactor BadVariantPort {
    state count : Int = 0;
    input pkt   : Int;
    logical action retry : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
    decreases pkt;                    // illegal: `pkt` is an `input` port, not `state`!

    reaction r priority 1 (
      state:    count : Int / Int,
      triggers: (p : pkt, x : retry),
      actions:  (retry : ActCap(1))
    ) -> 1 {
      ~count := count + 1;
      if count < 2 { schedule(~retry, 0); }
    }
  }
  ```
- **Expected CLI Output B (`laminar check bad_decreases_port.lam`, exit code `1`)**:
  ```text
  FAIL [E-REACTOR-UNDECLARED-ACCESS] bad_decreases_port.lam:5:13
    violation:  Reactor `decreases` variant on `BadVariantPort` references `pkt`, which is an `input` port rather than persistent `state`; `BadVariantPort` declares `state count : Int`.
    repair:     Replace `pkt` with a `VarExpr` over persistent state `count` (e.g., `decreases 2 - count;`)
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-010-1 (Multi-Expression Lexicographic Variant Tuples `decreases (v₁, v₂);`)**:
  Hierarchical microstep machines (such as an outer round counter `rounds` resetting an inner `List(Buf)` work queue across rounds) naturally terminate under lexicographic tuples $(\mathbb{N}^k, <_{\text{lex}})$. When inner variants are statically bounded ($0 \le v_2 \le B$), a tuple flattens to $(B + 1) \cdot v_1 + v_2$, which requires non-unit coefficients outside two-variable `Oct_≠`. Native tuple syntax `decreases (v₁, v₂);` in `VarExpr`—discharging the disjunctive obligations `(0 <= v₁' < v₁) ∨ (v₁' == v₁ ∧ 0 <= v₂' < v₂)` when `zeno_cont == 1` and `(v₁' < v₁) ∨ (v₁' == v₁ ∧ v₂' <= v₂)` when `zeno_cont == 0`—is deferred to a post-`C-024` extension.
- **Blind Spot 1 (`laminar check` Boundary)**:
  Consistent with `specs/004-surface-and-pipeline.md` (§5.1, Blind Spot 1), `laminar check` runs with `CompileOptions::without_horn_verify()` (`verify_horn == false`), checking syntax, `λ_F⁰` flow typing, `Reactor⁰` ownership/causality DAGs (`γ_N`), and Stage-5 `LPVM_L` single-consumer linearity while skipping Stage 4 (`Oct_≠`). Unannotated or invalid zero-delay cycles are therefore rejected by `laminar verify`, `laminar emit-lpvm` (without skipping Stage 4), and `laminar run`, not by `laminar check`.
- **Blind Spot 2 (Advancing-Timestamp Reactive Loops & Continuous Host Physical Ingress)**:
  Discharging `E-VERIFY-ZENO-MICROSTEP` proves that every fixed metric timestamp $t \in \mathbb{N}$ completes in finite microsteps (`T03`), **not** that execution halts globally across strictly advancing metric times $t_0 < t_1 < t_2 < \dots$. Periodic timers (`min_delay >= 1` rescheduling indefinitely) and unbounded external host `try_push_physical` bursts at advancing timestamps remain governed by simulation step budgets (`--steps <N>`, `DEFAULT_MAX_TAG_STEPS`).
- **Blind Spot 3 (`Oct_≠` Unit-Coefficient & Non-Linear Arithmetic Abstraction)**:
  As in `specs/003-horn-verification.md` (Blind Spot 1), `(Zeno-Bounded)`, `(Zeno-Strict)`, and `(Zeno-NonIncrease)` decide unit-coefficient octagonal relations (`±u ± w <= c`) plus disequalities over mathematical integers $\mathbb{Z}$. Non-linear state updates (`x * y`), weighted linear expressions (`2 * a + b`), and wrapped fixed-width integer arithmetic are conservatively over-approximated or outside `VarExpr`.
