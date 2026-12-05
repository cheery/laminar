# Work Board

Single-piece flow (`WIP <= 1` across `## Active` here and `status: active` in `BUGS.md`, enforced by `G04-work-and-faults`).

## Escalations

_None currently. Record strategic design forks needing human direction here._

## Active

_Empty (WIP 0/1 — pull the top card from `## Ready` at session start)._

## Ready

### C-001: Specify core `λ_F` to LPVM lowering and residual defunctionalization

- **because**: `CHARTER.md` and `docs/foundations.md` identify the boundary between Flow Typing's heterogeneous context lenses (`λ_F`) and LPVM's deterministic multi-output Horn clauses as Laminar's primary architectural risk; coding before proving context framing and first-order residual lowering on worked examples risks baking in closure overhead or unsound state aliasing.
- **postcondition**: A new specification `001` in `specs/` defines the core `λ_F` subset, LPVM clause/guard representation, context-to-register erasure (`x†` removal + framing), existential `Lens` residual defunctionalization without heap closures, branch join convergence, and worked positive/negative diagnostic derivations.
- **verify**: `./gate && ./gate --self-test`

### C-002: Specify Reactor causality, state lenses, and port ownership rules

- **because**: Laminar eliminates opaque host-language reaction bodies and runtime refcounting by typing reaction state (`S/S'`), 1-to-1 linear move ports, and sharable `!A` multicast ports statically in `λ_F`; this contract must align cleanly with `C-001` before implementation.
- **postcondition**: A new specification `002` in `specs/` formalizes reaction causality signatures, static precedence DAG (`γ_N`) cycle diagnostics, state lens threading, port fan-out vs. linear move rules, and whole-tag Horn composition with positive/negative examples.
- **verify**: `./gate && ./gate --self-test`

### C-003: Select compiler host toolchain and scaffold executable IR + spec test runner

- **because**: Once `C-001` and `C-002` establish concrete positive and negative derivations in `specs/`, every worked example must become a sub-second automated test (`CHARTER.md`, `DEC-004`).
- **postcondition**: Host language choice recorded in `DECISIONS.md`, minimal compiler/verifier skeleton builds cleanly, positive/negative examples from `specs/` execute in `< 1s`, and `AGENTS.md` commands are updated.
- **verify**: `./gate && ./gate --self-test`

## Done (Recent)

- `C-000`: Bootstrap repository governance, foundations synthesis, and sub-second mechanical gates (`2026-12-05`).
