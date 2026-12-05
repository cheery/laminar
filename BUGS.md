# Fault Registry

Every defect receives a permanent `BUG-NNN` address **before** any fix is written (`DEC-005`). Gate `G04-work-and-faults` enforces `WIP <= 1` across `BOARD.md` (`## Active`) and faults with `status: active`, and blocks `status: fixed` unless `root_cause` is explained and `regression_test` references an existing repository file.

Required template for each fault under `## Faults`:

```markdown
### BUG-001: Short fault summary
- **status**: open | active | fixed
- **symptom**: Observable failure or unsound behavior
- **repro**: Minimal command or input reproducing the fault
- **root_cause**: pending (until diagnosed) or exact technical cause
- **regression_test**: pending (until fixed) or repo-relative test file path
```

## Faults

_No faults recorded yet._
