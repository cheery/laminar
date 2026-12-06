# Architectural & Governance Decisions

Durable state-of-truth log of *why* Laminar's process and architecture are structured as they are. When a decision changes, add a new `DEC-NNN` entry and update the older entry's `status` to `superseded-by DEC-NNN`.

## DEC-001: Separate durable decisions from rolling session Kaizen

- **status**: accepted
- **context**: Multi-session repositories often combine architectural rationale ("why") and per-session retrospectives ("kaizen") in a single chronological journal. Over dozens of sessions, the journal grows beyond an agent's cold-start attention window, causing early invariants to be forgotten or accidentally reversed.
- **decision**: Store timeless architectural and governance choices in `DECISIONS.md` (`DEC-NNN` with explicit `accepted` / `superseded-by` status) and restrict `JOURNAL.md` to a newest-first rolling window (`<= 10` entries) of session handoffs and 3-question Kaizen.
- **consequences**: Cold-start sessions inspect active law in `DECISIONS.md` and immediate context at the top of `JOURNAL.md` without reading stale history; gate `G05` enforces both the rolling cap and concrete artifact links in Kaizen entries.

## DEC-002: Cap `AGENTS.md` at 65 lines and graduate traps into mechanical gates

- **status**: accepted
- **context**: Unbounded agent instruction files accumulate defensive prose after every mistake until critical rules lose salience, violating the principle that no rule resting on memory alone survives across sessions.
- **decision**: Enforce `AGENTS.md <= 65` lines and `<= 12` active traps (`TNN`) via gate `G02`. Prose traps in `AGENTS.md` hold **only** semantic or mathematical pitfalls that cannot yet be checked syntactically in `< 1s`; as soon as a trap can be mechanized, it graduates into `scripts/gate.py` (or compiler tests) and is removed from `AGENTS.md`.
- **consequences**: `AGENTS.md` stays within a single screen across the life of the project, creating continuous pressure to convert prose warnings into executable checks.

## DEC-003: Dogfood Laminar's structured repair diagnostics and blind-spot declarations in `./gate`

- **status**: accepted
- **context**: Laminar's language thesis is that compiler diagnostics should be structured repair instructions for agents and every verification metric must declare what it cannot see (preventing Goodhart's-law gaming).
- **decision**: Implement repository gates in zero-dependency Python (`scripts/gate.py`, invoked via `./gate` and `.githooks/pre-commit`) where every failure outputs a structured `violation` / `repair` / `blind_spot` block, and AST meta-gate `G06` verifies that every `gate_*` function is registered with a non-empty `does_not_see` declaration.
- **consequences**: Repository governance tests Laminar's diagnostic philosophy from day one, runs in tens of milliseconds reading only local repo files, and blocks undocumented checks mechanically.

## DEC-004: Require both positive and negative diagnostic examples in specifications before code

- **status**: accepted
- **context**: For a linear/flow typechecker, Horn-clause verifier, and causality analyzer, testing only valid programs leaves unsoundness undetected—an overly permissive checker accepts every positive test.
- **decision**: Require every specification `specs/NNN-*.md` (enforced by `G06`) to define both `## Positive Examples` (valid derivations/programs) and `## Negative Examples & Repair Diagnostics` (ill-typed, cyclic, or unsafe programs paired with the exact structured repair guidance the compiler must produce) before implementation begins.
- **consequences**: Every language feature is designed together with its rejection boundary and agent-repair UX, and both positive and negative examples translate directly into automated test suites.

## DEC-005: Enforce single-piece flow (`WIP <= 1`) across cards and faults with mandatory regression proof

- **status**: accepted
- **context**: Autonomous sessions easily fragment attention across half-finished tasks or patch bugs inline without recording root causes or regression tests.
- **decision**: Enforce `WIP <= 1` across `BOARD.md` (`## Active`) and `BUGS.md` (`status: active`) via gate `G04`. Require every card to declare `because`, `postcondition`, and an executable/falsifiable `verify` check, and forbid marking any `BUG-NNN` entry `fixed` unless `root_cause` is explained and `regression_test` points to an existing repository file.
- **consequences**: Any session resuming work faces at most one active work item with an explicit verification command, and every closed fault permanently strengthens the test suite.

## DEC-006: Model `BOARD.md` as an explicit acyclic dependency DAG for parallel worktrees

- **status**: accepted
- **context**: Treating `BOARD.md` as a purely sequential FIFO hides genuine parallelism once core IR/type specifications lock down module boundaries, yet removing `WIP <= 1` inside a single working tree invites half-finished multitasking.
- **decision**: Require every card in `BOARD.md` to declare `- **depends_on**: none | C-NNN[, C-MMM]`. Gate `G04` verifies that `depends_on` references valid card IDs, forms a **DAG** (no dependency cycles), and forbids moving a card to `## Active` before all of its dependencies appear in `## Done`. Expose `./gate --ready` to list all causally unblocked cards that may run concurrently in isolated Git branches/worktrees (each keeping `WIP = 1` locally) and merge sequentially through `./gate`.
- **consequences**: Specifications act as decoupling contracts enabling wide fan-out across independent subsystems (LPVM kernel, Flow checker, Horn verifier, Reactor causality) without sacrificing single-piece focus inside each checkout.

## DEC-007: Zero-dependency Rust multi-crate workspace and Reactor-style disjoint `owns` effects

- **status**: accepted
- **context**: Parallel agent execution changes repository pressures: monolithic single-crate layouts, shared manifest edits, external crate downloads (blocked offline), and overlapping file writes cause merge conflicts and slow compile-test loops.
- **decision**: Implement Laminar in **`std`-only Rust** (`Cargo.toml` using glob `members = ["crates/*"]`, `#![forbid(unsafe_code)]`) anchored on `crates/laminar-core/`, and require every card in `BOARD.md` to declare `- **owns**: <path-prefixes>`. Gate `G04` enforces pairwise-disjoint `owns` sets across all simultaneously unblocked ready cards (mirroring Reactor's disjoint writable effects `D^∨`), while coordinator-owned control-plane files (`BOARD.md`, `DECISIONS.md`, `AGENTS.md`, `JOURNAL.md`) update once at each wave barrier.
- **consequences**: Offline `cargo test --offline` compiles and runs in `< 0.5s`, new sibling crates drop into `crates/` without touching `Cargo.toml`, and parallel workers operate race-free inside the workspace.

## DEC-008: Partition cards by cognitive `effort` tier with `spike` probes and Andon escalation for unknown tails

- **status**: accepted
- **context**: Bundling mechanical boilerplate (2,000-line AST test fixtures, `LL(1)` parser plumbing, CLI flags) together with subtle formal reasoning (`Oct_≠` transfer functions, linear capability threading, cross-crate `bridge.rs` specialization) inside one card either burns top-tier reasoning quota on trivial token volume or causes lighter models to take unsound shortcuts (`#[allow(...)]`, `BUG-007`). Equally important, we **do not** always know how long or how hard a task will be up front: open design questions (`OQ-*`) carry genuine scope uncertainty, and seemingly `light` end-to-end `.lam` integration tests regularly uncover deep cross-crate invariant defects (`BUG-008`, `BUG-010`).
- **decision**: Require every `## Active` and `## Ready` card in `BOARD.md` (enforced by gate `G04`) to declare `- **effort**: light | standard | deep | spike`, grouped by tier in `./gate --ready`: (1) `light` covers mechanical lexer/parser/AST/CLI plumbing and `.lam` spec-to-test fixture transcription (`G04` forbids `effort: light` from owning `specs/`, `crates/laminar-verify/`, `crates/laminar-lpvm/src/verify.rs`, or `crates/laminar-pipeline/src/bridge.rs`, forcing test harnesses to unbundle from kernel seams); (2) `standard` covers bounded single-crate `std` data structures and graph passes with locked invariants; (3) `deep` covers formal `specs/NNN-*.md` proofs, `Oct_≠` / DCE rules, linear kernel verification, and `bridge.rs` lowering seams (kept `< 300` LoC by unbundling boilerplate); and (4) `spike` covers timeboxed discovery probes whenever duration or feasibility is unknown up front, producing a design note or split cards rather than bulk code. Treat `effort` strictly as an *a priori* routing estimate, never a duration guarantee: if a `light` or `standard` worker hits an unexpected cross-crate invariant failure or `BUG-NNN`, it pulls the Andon cord—leaving the minimal reproducing test, registering `BUG-NNN` in `BUGS.md` (or escalating in `BOARD.md`), and handing the isolated fault to a focused `deep` pass rather than spinning out of tier. For autonomous swarm waves (`docs/roadmap.md`), cap concurrent `Gemini 4 Neon` execution at `<= 4` active workers (`<= 3` disjoint-`owns` authors + `1` peer verifier) and preserve a `~30%` 5-hour quota reserve for verification and Andon recovery.
- **consequences**: Heavy reasoning quota concentrates on compact formal seams and isolated `< 100`-line fault reproducers, homogeneous `light` and `standard` waves fan out cheaply in parallel within the `<= 4`-worker ceiling while retaining a `~30%` quota reserve for peer verification, and unknown-tail surprises convert into clean Andon handoffs instead of runaway mixed sessions.
