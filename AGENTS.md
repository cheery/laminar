# Laminar — Agent Map & Operating Protocol

AI-written, machine-proven, human-audited language uniting Flow Typing, LPVM, and Reactors.

## Map

- `CHARTER.md` & `docs/foundations.md` — Purpose, 3 pillars, bibliographic baseline, and IR seams.
- `DECISIONS.md` — Active architectural and governance decisions (`DEC-001`–`DEC-007`).
- `BOARD.md` — DAG Kanban (`depends_on` + disjoint `owns` footprints; `WIP <= 1` per worker).
- `BUGS.md` — Fault address registry (`BUG-NNN` assigned *before* fixing; regression test required).
- `JOURNAL.md` — Newest-first rolling handoff + 3-question artifact-backed Kaizen (`<= 10`).
- `specs/` — Formal specs (`000`–`010`) with worked positive and negative repair diagnostics.
- `crates/` — 8 pure-`std` crates (`laminar-{core,lpvm,flow,verify,reactor,pipeline,syntax,cli}`).
- `scripts/gate.py` & `scripts/test_gate.py` — Sub-second repository gates + gate unit tests.

## Commands

- `./gate` — Run sub-second repository gates (`./gate --ready` lists parallelizable cards; `--list` shows blind spots).
- `./gate --self-test` — Run positive and negative unit tests for the gate suite.
- `cargo test --offline` — Build and run all Rust workspace tests (`< 1s`, zero external dependencies).
- `cargo run --offline -p laminar-cli -- <check|verify|emit-lpvm|run> <file.lam>` — Run the `laminar` compiler CLI.

## Session Protocol

1. **Orient**: Read `AGENTS.md`, `BOARD.md` (`./gate --ready`), `BUGS.md`, and top entry of `JOURNAL.md`.
2. **Pull or fan out**: Pull 1 card (`WIP <= 1`), or dispatch `./gate --ready` cards in parallel strictly within each card's declared `owns` prefix while leaving control-plane updates to the wave barrier.
3. **Spec before code**: Calculate non-trivial rules in `specs/` with positive and negative repair diagnostics before coding; register `BUG-NNN` in `BUGS.md` *before* fixing.
4. **Close loop**: Run `./gate`, `./gate --self-test`, and `cargo test --offline`, record Kaizen in `JOURNAL.md`, and commit.

## Traps

- **T01**: In `λ_F`, flow functions (`A/A' ⊸ B`) do **not** curry, and `let x = t in s` (sequential context threading) is **not** `β`-equivalent to `(λx. s) t` (disjoint context split killing captures).
- **T02**: In-place linear mutation in LPVM is sound **only** because factored guard trees enforce mutually exclusive, exhaustive complementary guards (zero backtracking); never emit overlapping stateful clauses.
- **T03**: Logical actions add `>= (0, 1)` microstep delay (breaking instantaneous `γ_N` cycles), **except** stuttering Zeno microstep loops `(t, 0), (t, 1), ...`, which remain undecidable without explicit bounds.
- **T04**: Never weaken a gate or write `mistakes_and_mechanism: none` to rush a commit; every real mistake must produce a `gate:`, `trap:`, `bug:`, `card:`, `spec:`, `dec:`, or `test:` artifact.
- **T05**: Never inspect a linear resource via a 0-output side query (`tag_of(v ; tag)`); always thread capability (`inspect_tag(v_0 ; tag, v_1)`, `len_buf(b_0 ; n_0, b_1)`) so syntactic linear single-use holds uniformly.
- **T06**: Over integers `ℤ`, rational disequality independence fails (`0 <= x <= 1` with `x != 0, x != 1` is `⊥`); `Oct_≠` must apply endpoint `≠-Tighten` plus bounded residual splitting (`specs/003-horn-verification.md`).
