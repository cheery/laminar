# Specification 000: Specification & Structured Repair Diagnostic Contract

## Purpose

Laminar specifications precede implementation (`CHARTER.md`, `DEC-004`). Because Laminar is designed for AI agents to write, machines to prove, and humans to audit, every specification must simultaneously define:

1. **Mathematical & operational rules** concise enough for human audit and mechanized translation.
2. **Positive examples** demonstrating intended expressiveness and IR lowering.
3. **Negative examples with structured repair diagnostics** proving that invalid states (aliasing, dropped linear resources, non-exhaustive Horn guards, reactor causality cycles) are rejected with deterministic, machine-actionable repair steps rather than ambiguous prose errors.

This bootstrap specification defines the required structure of `specs/NNN-*.md` documents (mechanically checked by gate `G06-specs-and-blindspots`) and the canonical **Structured Repair Diagnostic** schema shared across repository gates and the future Laminar compiler.

## Formalism & Design

### 1. Required Specification Sections
Every file matching `specs/NNN-<slug>.md` must contain five top-level sections:

- `## Purpose` — Why this subsystem or calculus seam exists and which charter invariant it discharges.
- `## Formalism & Design` — Exact grammar, typing/mode/causality judgments, lowering equations, and invariants.
- `## Positive Examples` — Worked derivations or programs (`POS-01`, `POS-02`, ...) with exact expected types, LPVM clauses, or trace outputs.
- `## Negative Examples & Repair Diagnostics` — Worked counterexamples (`NEG-01`, `NEG-02`, ...) that **must** fail static checking, paired with their structured repair diagnostic.
- `## Open Questions & Blind Spots` — Explicit assumptions, undecided trade-offs (escalated to `BOARD.md` when human choice is needed), and properties the static check does **not** prove.

### 2. Canonical Structured Repair Diagnostic Schema
Both repository gates (`./gate`) and Laminar compiler passes represent errors as structured records rather than free-form paragraphs:

```text
Diagnostic {
  code:        Identifier,          // e.g. E-FLOW-DROP, E-REACTOR-CYCLE, G03-prose-references
  location:    Span,                // file:line[:col] or AST/IR node address
  violation:   String,              // Exact invariant violated (expected vs. observed state)
  repair:      List<RepairAction>,  // Concrete local edits that restore validity
  blind_spot:  Optional<String>,    // What passing this check still does NOT guarantee
}
```

A valid `repair` entry must propose **syntactically concrete transformations** (e.g., *"Pass `~h` as a flow argument of type `Handle/Handle` instead of consuming `h`, or explicitly close `h` before scope exit"*) rather than restating the error (*"linear variable not consumed"*).

## Positive Examples

### POS-01: Valid Gate Check & Spec Conformance
- **Input**: A specification `specs/000-spec-standard.md` containing all five required `## ` headings, valid repository file references (`CHARTER.md`, `BOARD.md`, `scripts/gate.py`), and registered gate checks where every `GateSpec` includes a non-empty `does_not_see` field.
- **Expected Result**: `./gate` exits with status `0` in `< 1s` and `./gate --list` prints every gate ID alongside its `does_not_see` boundary.

### POS-02: Actionable Flow-Mismatch Diagnostic Shape (Compiler Target Preview)
- **Scenario**: Function `count_lines : Handle/Handle ⊸ (Int ⊗ 1)` (written `Handle/Handle ⊸ Int` in surface `λ_F`) is called as `let n = count_lines ~h in close h`.
- **Derivation**:
  1. Entry context: `h : Handle`.
  2. `~h` applies `FVar-Live`: `h : Handle ⊢ h : Handle/Handle ⊣ h : Handle`.
  3. `close h` applies `Flow-Var`: `h : Handle ⊢ h : Handle ⊣ h†`.
  4. Scope exit context has `h†` (all linear resources consumed).
- **Expected Result**: Typechecks cleanly and lowers to `count_lines(h_0 ; n, h_1), close(h_1 ; )` in LPVM without tuple boxing or heap closures.

## Negative Examples & Repair Diagnostics

### NEG-01: Missing Blind-Spot Declaration on a Mechanical Gate
- **Input**: A developer or agent adds `def gate_new_rule(root: Path)` to `scripts/gate.py` without registering it in `GATES` with a non-empty `does_not_see` description.
- **Expected Rejection**:
  ```text
  FAIL [G06-specs-and-blindspots] scripts/gate.py
    violation: Gate function `gate_new_rule` is missing from `GATES` or lacks a >=25-char `does_not_see` blind-spot declaration.
    repair:    Register `GateSpec("GNN-name", ..., gate_new_rule, does_not_see="...")` in `GATES` inside `scripts/gate.py`.
    blind_spot: Verifies structural registration of specs and gate blind spots, not soundness of formal derivations.
  ```

### NEG-02: Consuming a Linear Handle Before Subsequent Use (Compiler Target Preview)
- **Scenario**: Agent writes `let n = count_lines_owned h in close h` where `count_lines_owned : Handle ⊸ Int` consumes `h` (`h ↦ h†`), followed by `close h`.
- **Expected Rejection**:
  ```text
  FAIL [E-FLOW-USE-AFTER-CONSUME] example.lam:2:34
    violation: Variable `h` is dead (`h†`) at `close h`; consumed earlier at `example.lam:2:27` by `count_lines_owned : Handle ⊸ Int`.
    repair:    (1) Change `count_lines_owned` signature to flow lens `Handle/Handle ⊸ Int` and pass `~h`; OR (2) remove `close h` if `count_lines_owned` already closes `h`.
  ```

## Open Questions & Blind Spots

- **Open Question OQ-000-1**: Should compiler diagnostics eventually serialize as both compact human/LLM text blocks and machine-patchable JSON-Lines (`--diagnostics=json`) for automated agent repair loops? Deferred to `C-003` when scaffolding the compiler CLI.
- **Blind Spot**: Enforcing the five-section specification template (`G06`) guarantees every spec explicitly addresses positive cases, negative repair diagnostics, and blind spots, but cannot verify mathematical completeness of inference rules until mechanized in tests (`C-003`).
