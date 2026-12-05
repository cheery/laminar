# Laminar — Agent Map & Operating Protocol

AI-written, machine-proven, human-audited language uniting Flow Typing, LPVM, and Reactors.

## Map

- `CHARTER.md` — Project purpose, 3 pillars, core IR seam, and non-negotiable invariants.
- `docs/foundations.md` — Distilled formalisms, citations, and cross-pillar synthesis.
- `DECISIONS.md` — Active architectural and process decisions (`DEC-NNN`).
- `BOARD.md` — DAG Kanban (`WIP <= 1` per worktree; `depends_on` tracks parallel frontier).
- `BUGS.md` — Fault address registry (`BUG-NNN` assigned *before* fixing; proof required).
- `JOURNAL.md` — Newest-first session handoff + 3-question artifact-backed Kaizen (`<= 10`).
- `specs/` — Formal specs + positive/negative diagnostic examples (`specs/000-spec-standard.md`).
- `scripts/gate.py` & `scripts/test_gate.py` — Sub-second repository gates + gate unit tests.

## Commands

- `./gate` — Run all sub-second structural gates (`./gate --ready` lists parallelizable cards).
- `./gate --list` — Inspect every gate's rule and explicit `does_not_see` blind spot.
- `./gate --self-test` — Run positive and negative unit tests for the gate suite itself.

## Session Protocol

1. **Orient**: Read `AGENTS.md`, `BOARD.md`, `BUGS.md`, and top entry of `JOURNAL.md` (plus `docs/foundations.md` or `DECISIONS.md` as needed).
2. **Pull 1 item**: Move at most **one** `C-NNN` card to `## Active` in `BOARD.md` (or set one `BUG-NNN` to `active` in `BUGS.md`). Escalate genuine taste/scope forks under `## Escalations`.
3. **Spec before code**: Calculate non-trivial rules in `specs/NNN-*.md` with positive and negative repair-diagnostic examples before implementing; register bugs in `BUGS.md` *before* fixing.
4. **Close loop**: Run `./gate` and `./gate --self-test`, record the 3-question Kaizen in `JOURNAL.md`, graduate mechanizable traps into `scripts/gate.py`, and commit cleanly.

## Traps

- **T01**: In `λ_F`, flow functions (`A/A' ⊸ B`) do **not** curry, and `let x = t in s` (sequential context threading) is **not** `β`-equivalent to `(λx. s) t` (disjoint context split killing captures).
- **T02**: In-place linear mutation in LPVM is sound **only** because factored guard trees enforce mutually exclusive, exhaustive complementary guards (zero backtracking); never emit overlapping stateful clauses.
- **T03**: Logical actions add `>= (0, 1)` microstep delay (breaking instantaneous `γ_N` cycles), **except** stuttering Zeno microstep loops `(t, 0), (t, 1), ...`, which remain undecidable without explicit bounds.
- **T04**: Never weaken a gate or write `mistakes_and_mechanism: none` to rush a commit; every real mistake must produce a `gate:`, `trap:`, `bug:`, `card:`, `spec:`, `dec:`, or `test:` artifact.
- **T05**: Never inspect a linear sum tag via `tag_of(v ; tag)` followed by `unpack(v ; x)` (double-consuming `v`); always thread capability via `inspect_tag(v_0 ; tag, v_1)` so syntactic linear single-use holds uniformly.
