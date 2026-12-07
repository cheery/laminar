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

### BUG-012: Stage-4 DCE drops `UnpackInl`/`UnpackInr` on linear sums when the unpacked payload is dead and unrestricted (`OQ-015-5`)

- **status**: fixed
- **symptom**: Owned `match` / `case` arms on a linear sum `A ⊕ B` (such as `Result(Buf, Int)` / `Buf ⊕ Int` matching `Result::Err(_) => 0`) that discard an unused unrestricted payload register fail Stage-5 translation validation (`verify_module`, `TV-4`) with spurious `E-LPVM-LINEAR-DROP` after Stage-4 `verify_and_optimize`.
- **repro**: `cargo test --offline -p laminar-verify`
- **root_cause**: `rewrite_body_backward` (`crates/laminar-verify/src/dce.rs`) retained `LpvmGoal::UnpackInl`/`UnpackInr` only when `out` was `None` or `live.contains(&o.name) || o.ty.is_linear()`, and Phase 2A `SpecializationPlan::propagate_in_body` fell through to `sim_body_needed`, ignoring whether `sum_in` itself had a linear `PlainType` (`(A ⊕ B).is_linear()` depends on both arms); deleting `unpack_inr(r_1 ; err_0 : Int)` left linear `r_1 : Buf ⊕ Int` with 0 consumers on that branch (`TV-4`). Fixed by collecting per-procedure `reg_types` (`collect_reg_types`) and enforcing `DCE-LinSumUnpack` (`keep_lin_sum_unpack`) uniformly across both Phase 2A (`propagate_in_body`) and Phase 2B (`rewrite_body_backward`), retaining `UnpackInl`/`UnpackInr` whenever `sum_in` is linear while continuing to eliminate dead unpacks on unrestricted sums.
- **regression_test**: `crates/laminar-verify/src/lib.rs`

### BUG-011: `OctDomain::tight_close_dbm` panics with `i128` addition overflow on negative cycles in large octagons

- **status**: fixed
- **symptom**: `OctDomain::tight_close_dbm` (`crates/laminar-verify/src/octagon.rs`) panics with `attempt to add with overflow` during `check_add_overflow` -> `add_neg_sum_le` -> `OctDomain::close` on large closed octagons (`>= ~33` bounded / `~64` total dimensions, such as a 4-child ADT reactor `step_tag` procedure).
- **repro**: `cargo test --offline -p laminar-verify`
- **root_cause**: `OctDomain::tight_close_dbm` (`crates/laminar-verify/src/octagon.rs`) ran all `k in 0..dim` Floyd–Warshall iterations before checking negative diagonal entries `self.m[i * dim + i] < 0` in step 2; when a large negative bound (such as `-(i64::MAX + 1) = -2^63` from `check_add_overflow` -> `add_neg_sum_le`) formed a negative cycle in an already densely coherent DBM, repeated `k` iterations exponentially doubled the negative cycle weight past `i128::MIN` and panicked on `ik + kj`; fixed by short-circuiting to `⊥` whenever any diagonal becomes `< 0` inside the `k` loop, using saturating/clamped `[-INF, INF]` arithmetic with even `INF = (i128::MAX / 4) & !1`, and auditing all remaining `i128` arithmetic sites in `crates/laminar-verify/src/octagon.rs`.
- **regression_test**: `crates/laminar-verify/src/lib.rs`

### BUG-010: `reduce_known_sums_in_proc` & `Oct_≠` lose symbolic multicast conservation across conditional `1 ⊕ A` ports

- **status**: fixed
- **symptom**: When a reaction conditionally sets an `OutShare(A)` port inside an `if` branch and multicasts a dynamic-length slice (`slice_bytes(pkt, 4, total - 4)`) to two children (`specs/009-bytes-slicing.md` `POS-04` `PacketRouter`), `step_tag_<root>` fails `s1_bytes_seen_out == s2_bytes_seen_out` with `E-VERIFY-POSTCOND-UNMET`.
- **repro**: `cargo test --offline -p laminar-syntax`
- **root_cause**: (1) `collect_sum_usage_in_body` and `reduce_sums_in_body` (`crates/laminar-pipeline/src/bridge.rs`) marked `move_val` / `_id_*` copies on `PlainType::Sum` as escaped and ran only one reduction pass; and (2) sequential `s1_1 := s1_0 + len_1`, `s2_1 := s2_0 + len_2` with unbounded symbolic `len_1 == len_2` cannot represent the 3-variable intermediate `s1_1 - s2_0 == len_1` in 2-variable `OctDomain` without propagating `LinDef::Add`/`Sub` pairwise differences (`(x1 + y1) - (x2 + y2) = (x1 - x2) + (y1 - y2)`) in `ProcVerifyWalker` (`crates/laminar-verify/src/verifier.rs`).
- **regression_test**: `crates/laminar-syntax/src/lib.rs`

### BUG-009: `elaborate_reaction` drops non-tail `__rxn_*_branch_*` helpers emitted by `laminar-flow`

- **status**: fixed
- **symptom**: Writing a non-tail `if` expression inside a `.lam` reaction body (such as `let delay = if retries < 3 { 0 } else { 50 };` in `specs/010-reactor-zeno-bounds.md` `POS-03` `AdaptiveBackoff`) fails Stage-4 translation validation with `E-LPVM-UNKNOWN-CALLEE` on `__rxn_<Reactor>_<reaction>_branch_0`.
- **repro**: `cargo test --offline -p laminar-syntax`
- **root_cause**: `elaborate_reaction` (`crates/laminar-syntax/src/elaborate.rs`) extracted only `main_proc` (`synth_name`) from `lowered_lpvm` after `laminar_flow::compile_module`, discarding auxiliary `<synth_name>_branch_<k>` procedures outlined by `lower_non_tail_branch`; fixed by unfolding `<synth_name>_branch_*` helpers into `main_proc` via `inline_nonrecursive_helpers_into`.
- **regression_test**: `crates/laminar-syntax/src/lib.rs`

### BUG-008: `instantiate_proc_summary` drops pass-through identity relations (`formal_in == formal_out`)

- **status**: fixed
- **symptom**: Calling any pass-through `LPVM_L` procedure whose formal output shares a register name with a formal input (such as `laminar-flow`'s `_id_Int(v_0 : Int ; v_0 : Int) <- .`, `_id_Bool`, or `_id_!Bytes` emitted on branch merges like `if cond { get_byte(s, 0) } else { 0 }`) loses `out == in` / `len(out) == len(in)` in `Oct_≠`, causing valid postconditions (`ensures 0 <= result && result <= 255`) to fail with `E-VERIFY-POSTCOND-UNMET`.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `instantiate_proc_summary` (`crates/laminar-verify/src/verifier.rs`) eliminated literal-bound `formal_in` variables via `forget_var(&formal.name)` before binding `formal_out` and overwrote `rename_map[&formal.name]` when `formal_in.name == formal_out.name`; fixed by staging formal inputs and outputs onto disjoint `__fin_{i}` / `__fout_{j}` variables prior to binding literals and caller registers.
- **regression_test**: `crates/laminar-verify/src/lib.rs`

### BUG-007: `check_variant_decrease` unconditioned 2-variable `Diff` cube witness & scalar `len`/`depth` witness pollution

- **status**: fixed
- **symptom**: (1) On 2-variable `VarExpr::Diff` termination variants (`decreases limit - count`) calling helpers with bounded interval deltas (e.g. `limit_0 - 1 <= limit_out <= limit_0 + 2` alongside `count_out == count_0 + 2`), minimal-magnitude witness extraction inside a wide failure cube (`limit_out - limit_0 >= 1`) picks the safe interior point `limit_out = limit_0 + 1` instead of the failing upper endpoint `limit_out = limit_0 + 2` (`vn == vc`) and silently accepts a non-decreasing variant; and (2) `collect_entry_witness_targets` appends spurious `len(x_0) = 0, depth(x_0) = 0` entries for `Int`/`Bool` scalar parameters passed to non-builtin callees.
- **repro**: `cargo test --offline -p laminar-verify`
- **root_cause**: `build_diff_failure_cubes` (`crates/laminar-verify/src/verifier.rs`) omitted necessary dual upper-bound tightening (`A >= target - ub`, `B >= target - ua`) and `eval_curr_next_in_site` extracted minimal-magnitude `next` assignments without first conditioning onto the 2-variable failure half-space `next >= vc` / `next > vc`; `collect_entry_witness_targets` iterated `proc_ir.inputs` for `len`/`depth` measures without skipping `PlainType::Scalar(_)`.
- **regression_test**: `crates/laminar-verify/src/lib.rs`

### BUG-006: `resolve_contracts_for_proc` shadows parameters named `out` or `ret` with return slot `out_0`

- **status**: fixed
- **symptom**: In `.lam` procedures or `extern proc` declarations with a parameter named `out` or `ret` (e.g. `ensures result >= ret` on `proc dec_bad(ret: Int) -> Int { ret - 1 }`), Stage-3 contract resolution rewrites `ret` (and `out`) to the return register `out_0` instead of input `ret_0`, collapsing `result >= ret` to the vacuous tautology `out_0 >= out_0` and unsoundly accepting falsified postconditions.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `resolve_contracts_for_proc` (`crates/laminar-pipeline/src/bridge.rs`) pre-populates `alias_map` with internal fallback return aliases `"out"` and `"ret"` (and stem `"out"` from `out_0`) before binding declared `FlowProcDecl::params` via `or_insert_with`, allowing non-keyword return fallbacks to shadow user parameter names (`specs/008-host-contract-monitors.md` §2.1).
- **regression_test**: `crates/laminar-pipeline/src/lib.rs`

### BUG-005: `build_pipeline_prim_registry` classifies scalar-returning custom `extern proc`s as `Pure`

- **status**: fixed
- **symptom**: Stage-4 2-phase neededness DCE silently erases calls to non-builtin `extern proc` declarations with unrestricted inputs and non-unit return types (e.g. `extern proc record_audit_seq(seq: Int) -> Int;` called as `let _ = record_audit_seq(seq);`) whenever their return register is unused.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `build_pipeline_prim_registry` (`crates/laminar-pipeline/src/bridge.rs`) assigned `PrimEffectClass::EffectRoot` only when `outs.is_empty() || consumes_linear`, defaulting all other custom foreign procedures to `PrimEffectClass::Pure` instead of `EffectRoot` (`specs/007-host-ffi.md` §1.2 `Extern-Effect-Default`); fixed by defaulting all non-builtin `extern proc` items to `EffectRoot` unless overridden via `CompileOptions::host_purities`.
- **regression_test**: `crates/laminar-pipeline/src/lib.rs`

### BUG-001: `DCE-CarrierId` ignores `pinned_heads` on asymmetric `SwitchCmp` branch joins

- **status**: fixed
- **symptom**: `debug_assert_eq!(map_t, map_f_re)` panicked at `crates/laminar-verify/src/dce.rs:1198` during `verify_and_optimize` on lowered recursive zipper (`nth_buf_get`) and stateful action-queue (`step_tag`) procedures.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `LpvmGoal::Call` applied `DCE-CarrierId` (`[out_c ↦ in_c]`) unconditionally into `head_map` even when `out_c` was a branch-divergent head output in `pinned_heads`, because `plan.stripped_id` had already stripped `out_c` globally; fixed by renaming local in-block definitions in-place (`0` goals) or emitting a 1-to-1 `_dce_id_<T>` move when `in_c` entered from outside the branch.
- **regression_test**: `crates/laminar-verify/src/lib.rs`

### BUG-002: Carrier-preserving `startup`/`shutdown` reactions omitted from `step_tag_<root>`

- **status**: fixed
- **symptom**: Carrier-preserving single-trigger `startup` reactions (`state_flow: None` or `S_r / S_r`, such as `RetryWorker.boot` in `specs/004-surface-and-pipeline.md` `POS-04`) are silently dropped from `step_tag_<root>` and never fire at `Tag::ORIGIN` `(0, 0)`.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `TagLowerer::new` (`crates/laminar-reactor/src/lower.rs`) and `StepTagAbi::from_verified` (`crates/laminar-pipeline/src/runtime.rs`) filtered out all single-trigger `Startup` and `Shutdown` reactions unconditionally instead of only carrier-changing constructive/destructive transitions (`flow.before != flow.after`).
- **regression_test**: `crates/laminar-pipeline/src/lib.rs`

### BUG-003: `ProgramUnit::proc_contracts` rejects `extern proc` contracts (`E-PIPELINE-UNKNOWN-CONTRACT-TARGET`)

- **status**: fixed
- **symptom**: Attaching `requires` / `ensures` contracts declared on an `extern proc` (e.g., `uncons_buf` in `specs/004-surface-and-pipeline.md` `POS-02` or custom foreign procedures) into `ProgramUnit::proc_contracts` fails in `attach_proc_contracts` with `E-PIPELINE-UNKNOWN-CONTRACT-TARGET`, and custom `extern proc` contracts are ignored by `build_pipeline_prim_registry`.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `attach_proc_contracts` checked `contracts_map` only against `LpvmModule::procs` (omitting `ExternProcDecl` names) and `build_pipeline_prim_registry` registered custom externs with empty `requires`/`ensures`; fixed by recognizing `ExternProcDecl` names in `attach_proc_contracts` and resolving external contracts onto `PrimSpec` in `build_pipeline_prim_registry`.
- **regression_test**: `crates/laminar-pipeline/src/lib.rs`

### BUG-004: `canonicalize_flow_lpvm` leaves `pack_clos_*`, `promote_shared`, and `unshare_clos` unlowered

- **status**: fixed
- **symptom**: Compiling `λ_F⁰` programs containing closures (`fn(...)`) or `!expr` (`PromoteShared`) through `laminar_pipeline::compile_and_verify` fails Stage-4/5 translation validation with `E-LPVM-UNKNOWN-PRIM` on `pack_clos_*`, `unpack_clos_*`, `inspect_clos_tag`, `promote_shared`, and `unshare_clos`.
- **repro**: `cargo test --offline -p laminar-pipeline`
- **root_cause**: `canonicalize_flow_lpvm` (`crates/laminar-pipeline/src/bridge.rs`) defunctionalized recursive list zippers (`Zip_*`) and scalar boolean helpers, but omitted defunctionalization of `Fn(...)` capture environments and unrestricted `!T` promotion; fixed by adding `canonicalize_closures_and_shared` lowering closure groups onto ground `PackPair`/`UnpackPair`/`PackInl`/`PackInr`/`InspectTag` representations.
- **regression_test**: `crates/laminar-pipeline/src/lib.rs`
