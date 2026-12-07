# Laminar Closed-Loop Agent Repair Benchmark Corpus

Reproducible faulty-vs-gold `.lam` repair corpus exercising Laminar's structured `FAIL [E-*]` text and RFC 8259 JSON-Lines (`--diagnostics=json`) diagnostics across all six compiler diagnostic families (`E-FLOW-*`, `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, `E-CODEGEN-*`, and `E-ADT-*`), verified automatically by `crates/laminar-cli/tests/repair_benchmarks.rs`.

## Corpus Layout

Each benchmark case lives in `benchmarks/<family>/<NN_case_name>/` and contains two self-contained programs:

- `broken.lam` — representative faulty program rejected with exit code `1` and an exact structured `FAIL [E-*]` diagnostic in both `--diagnostics=text` and `--diagnostics=json`.
- `gold.lam` — deterministic minimal repair that passes `laminar check`, `laminar verify --strict-i64`, `laminar emit-c --strict-i64` (compiled cleanly with `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`), and `laminar run` (differential stdout match against native C99 for standalone cases, and deterministic multi-thread execution for parallel reactor cases).

## Benchmark Index (21 Cases Across 6 Families)

| Family | Case | Diagnostic Code | Broken | Gold Repair | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `E-FLOW-*` | `flow/01_unconsumed_linear_buf` | `E-FLOW-UNCONSUMED-LINEAR` | [broken.lam](flow/01_unconsumed_linear_buf/broken.lam) | [gold.lam](flow/01_unconsumed_linear_buf/gold.lam) | Linear `Buf` dropped before return; gold repair consumes via `checksum_and_free(b)`. |
| `E-FLOW-*` | `flow/02_use_after_consume` | `E-FLOW-USE-AFTER-CONSUME` | [broken.lam](flow/02_use_after_consume/broken.lam) | [gold.lam](flow/02_use_after_consume/gold.lam) | Double-consume `checksum_and_free(b)` after `freeze_buf(b)`; gold repair removes the duplicate consumption. |
| `E-FLOW-*` | `flow/03_branch_linearity_mismatch` | `E-FLOW-BRANCH-MISMATCH` | [broken.lam](flow/03_branch_linearity_mismatch/broken.lam) | [gold.lam](flow/03_branch_linearity_mismatch/gold.lam) | Linear `Buf` consumed only in `then` branch; gold repair consumes symmetrically in `else`. |
| `E-REACTOR-*` | `reactor/01_causality_cycle` | `E-REACTOR-CAUSALITY-CYCLE` | [broken.lam](reactor/01_causality_cycle/broken.lam) | [gold.lam](reactor/01_causality_cycle/gold.lam) | Instantaneous combinational feedback loop; gold repair breaks cycle with `logical action` (`min_delay: 1`). |
| `E-REACTOR-*` | `reactor/02_linear_port_fanout` | `E-REACTOR-LINEAR-FANOUT` | [broken.lam](reactor/02_linear_port_fanout/broken.lam) | [gold.lam](reactor/02_linear_port_fanout/gold.lam) | Linear `OutLin(Buf)` fan-out to two consumers; gold repair freezes to `!Bytes` and uses `OutShare(!Bytes)`. |
| `E-REACTOR-*` | `reactor/03_physical_action_schedule` | `E-REACTOR-PHYSICAL-SCHEDULE` | [broken.lam](reactor/03_physical_action_schedule/broken.lam) | [gold.lam](reactor/03_physical_action_schedule/gold.lam) | Reaction schedules a host-only `physical action`; gold repair converts to `logical action`. |
| `E-VERIFY-*` | `verify/01_postcond_unmet` | `E-VERIFY-POSTCOND-UNMET` | [broken.lam](verify/01_postcond_unmet/broken.lam) | [gold.lam](verify/01_postcond_unmet/gold.lam) | `ensures 0 <= result` violated on negative inputs; gold repair clamps `x < 0` to `0`. |
| `E-VERIFY-*` | `verify/02_bytes_bounds_precond` | `E-VERIFY-PRECOND-UNMET` | [broken.lam](verify/02_bytes_bounds_precond/broken.lam) | [gold.lam](verify/02_bytes_bounds_precond/gold.lam) | Unguarded `get_byte(pkt, 3)`; gold repair guards `len_bytes(pkt) < 4`. |
| `E-VERIFY-*` | `verify/03_strict_i64_overflow` | `E-VERIFY-INT-OVERFLOW` | [broken.lam](verify/03_strict_i64_overflow/broken.lam) | [gold.lam](verify/03_strict_i64_overflow/gold.lam) | Unbounded `off + pay_len` under `--strict-i64`; gold repair bounds inputs in `requires`. |
| `E-VERIFY-*` | `verify/04_zeno_microstep_bound` | `E-VERIFY-ZENO-MICROSTEP` | [broken.lam](verify/04_zeno_microstep_bound/broken.lam) | [gold.lam](verify/04_zeno_microstep_bound/gold.lam) | Zero-delay `logical action` loop lacks ranking measure; gold repair adds `decreases 3 - attempts;`. |
| `E-VERIFY-*` | `verify/05_bitwise_unsound_order` | `E-VERIFY-UNPROVEN-ASSERT` | [broken.lam](verify/05_bitwise_unsound_order/broken.lam) | [gold.lam](verify/05_bitwise_unsound_order/gold.lam) | Unsound monotonicity assertion `bitxor_i64(x, 1) > x`; gold repair uses non-negative mask `bitand_i64(x, 255)` with `0 <= y <= 255`. |
| `E-FFI-*` | `ffi/01_unbound_extern` | `E-FFI-UNBOUND-EXTERN` | [broken.lam](ffi/01_unbound_extern/broken.lam) | [gold.lam](ffi/01_unbound_extern/gold.lam) | Unbound custom `extern proc compute_tag` on `run`; gold repair replaces with pure Laminar proc. |
| `E-FFI-*` | `ffi/02_extern_sig_mismatch` | `E-FFI-SIG-MISMATCH` | [broken.lam](ffi/02_extern_sig_mismatch/broken.lam) | [gold.lam](ffi/02_extern_sig_mismatch/gold.lam) | `extern proc score_packet` return type `Bool` mismatches host `Int`; gold repair aligns signature. |
| `E-FFI-*` | `ffi/03_parallel_effect_race` | `E-FFI-PARALLEL-EFFECT-RACE` | [broken.lam](ffi/03_parallel_effect_race/broken.lam) | [gold.lam](ffi/03_parallel_effect_race/gold.lam) | Incomparable sibling reactions call `EffectRoot` extern under `--threads 2`; gold repair chains `a.done -> b.go`. |
| `E-FFI-*` | `ffi/04_parallel_c99_not_thread_safe` | `E-FFI-NOT-THREAD-SAFE` | [broken.lam](ffi/04_parallel_c99_not_thread_safe/broken.lam) | [gold.lam](ffi/04_parallel_c99_not_thread_safe/gold.lam) | Unaudited custom `extern proc crc32_buf` under `emit-c --threads 2`; gold repair uses lock-free built-in bitwise checksum. |
| `E-FFI-*` | `ffi/05_bitwise_builtin_shadow` | `E-FFI-BUILTIN-SHADOW` | [broken.lam](ffi/05_bitwise_builtin_shadow/broken.lam) | [gold.lam](ffi/05_bitwise_builtin_shadow/gold.lam) | Custom `HostRegistry` attempts to shadow built-in `rotr_i64`; gold repair drops custom host shadow and uses verified built-in `rotr_i64`. |
| `E-CODEGEN-*` | `codegen/01_unsupported_empty_type` | `E-CODEGEN-UNSUPPORTED` | [broken.lam](codegen/01_unsupported_empty_type/broken.lam) | [gold.lam](codegen/01_unsupported_empty_type/gold.lam) | Uninhabited empty type `0` parameter cannot lower to C99; gold repair replaces with `Maybe(Int)`. |
| `E-CODEGEN-*` | `codegen/02_missing_entry_proc` | `E-CODEGEN-ENTRY-NOT-FOUND` | [broken.lam](codegen/02_missing_entry_proc/broken.lam) | [gold.lam](codegen/02_missing_entry_proc/gold.lam) | Procedure misspelled as `encode_sampl` vs `--entry encode_sample`; gold repair fixes procedure name. |
| `E-ADT-*` | `adt/01_generic_type_arity_mismatch` | `E-ADT-TYPE-ARITY-MISMATCH` | [broken.lam](adt/01_generic_type_arity_mismatch/broken.lam) | [gold.lam](adt/01_generic_type_arity_mismatch/gold.lam) | Generic `Result(T, E)` missing second type arg and constructor args; gold repair supplies `Result(Buf, Int)` with `BUG-012` owned match. |
| `E-ADT-*` | `adt/02_polymorphic_recursive_adt` | `E-ADT-RECURSIVE-TYPE` | [broken.lam](adt/02_polymorphic_recursive_adt/broken.lam) | [gold.lam](adt/02_polymorphic_recursive_adt/gold.lam) | Polymorphic-recursive `enum Nest(T)` forms cycle in `G_adt`; gold repair flattens into acyclic `NodeLayer(T)` + `Pair(T, T)`. |
| `E-ADT-*` | `adt/03_linear_generic_shared` | `E-ADT-LINEAR-SHARED` | [broken.lam](adt/03_linear_generic_shared/broken.lam) | [gold.lam](adt/03_linear_generic_shared/gold.lam) | `!` sharing applied to linear generic `Pair(Int, Buf)`; gold repair freezes `Buf` to `!Bytes` yielding unrestricted `Pair(Int, !Bytes)`. |

## Running the Automated Verification Harness

Run the full closed-loop benchmark harness offline from the repository root:

```bash
cargo test --offline -p laminar-cli --test repair_benchmarks
```

Inspect a single broken diagnostic manually in text or JSON-Lines mode:

```bash
cargo run --offline -p laminar-cli -- verify benchmarks/verify/03_strict_i64_overflow/broken.lam --strict-i64
cargo run --offline -p laminar-cli -- verify benchmarks/verify/03_strict_i64_overflow/broken.lam --strict-i64 --diagnostics=json
```
