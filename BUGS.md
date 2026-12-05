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

### BUG-001: `DCE-CarrierId` ignores `pinned_heads` on asymmetric `SwitchCmp` branch joins

- **status**: fixed
- **symptom**: `debug_assert_eq!(map_t, map_f_re)` panicked at `crates/laminar-verify/src/dce.rs:1198` during `verify_and_optimize` on lowered recursive zipper (`nth_buf_get`) and stateful action-queue (`step_tag`) procedures.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `LpvmGoal::Call` applied `DCE-CarrierId` (`[out_c ↦ in_c]`) unconditionally into `head_map` even when `out_c` was a branch-divergent head output in `pinned_heads`, because `plan.stripped_id` had already stripped `out_c` globally; fixed by renaming local in-block definitions in-place (`0` goals) or emitting a 1-to-1 `_dce_id_<T>` move when `in_c` entered from outside the branch.
- **regression_test**: `crates/laminar-verify/src/lib.rs`
