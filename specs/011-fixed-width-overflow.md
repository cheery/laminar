# Specification 011: Fixed-Width `i64` Arithmetic Overflow Verification and Static Guard Elision

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`), `specs/003-horn-verification.md` (`OQ-003-2`), and `specs/009-bytes-slicing.md` (Blind Spot 3) identify a fundamental semantic gap between Laminar's current Stage-4 relational Horn verifier and native machine-code lowering:

1. **Mathematical `ℤ` Verification vs. Machine `int64_t` Undefined Behavior**: Stage 4 (`crates/laminar-verify/`) currently models `Int` scalars over unbounded mathematical integers `ℤ` (backed by `i128` difference-bound matrices in `crates/laminar-verify/src/octagon.rs`). Meanwhile, Stage 6 (`crates/laminar-lpvm/src/eval.rs`) traps dynamically via `i64::checked_{add,sub,mul,div}` (`EvalError::ArithmeticOverflow`), and lowering verified `LPVM_L` to ISO C99 (`laminar-codegen`, `C-031` / Specification 012) maps `Int` to two's-complement `int64_t` (`[-9223372036854775808, 9223372036854775807]`), where signed `+`, `-`, `*`, unary `-` overflow and `INT64_MIN / -1` or `INT64_MIN % -1` are **undefined behavior** (ISO/IEC 9899:1999 §6.5p5, §6.5.5p5–6).
2. **Backwards Compatibility vs. Zero-Branch Native Arithmetic**: Unconditionally flipping Stage 4 to reject every unguarded `x + 1` or unbounded counter increment (`~auth_hits := auth_hits + 1` in `specs/009-bytes-slicing.md` `POS-04`) would break existing mathematical-`ℤ` specifications (`specs/003-horn-verification.md` through `specs/010-reactor-zeno-bounds.md`). Conversely, emitting runtime overflow checks on *every* C99 arithmetic operation would forfeit Laminar's zero-overhead static verification advantage on loops, protocol slicers, and bounded numerical kernels where `Oct_≠` already proves two's-complement bounds statically.

This specification discharges **`OQ-003-2`** and `specs/009-bytes-slicing.md` Blind Spot 3 (card `C-030`) across four compiler seams:

1. **`OverflowPolicy` (`AllowMathematical` vs. `StrictI64`)**: Preserves mathematical-`ℤ` verification by default on `VerifyConfig::new()` and `CompileOptions::new()` while enabling opt-in static `i64` totality enforcement (`E-VERIFY-INT-OVERFLOW`) via `VerifyConfig::strict_i64()`, `CompileOptions::with_strict_i64()`, and CLI `--strict-i64`.
2. **Exact `Oct_≠` Fixed-Width `i64` Obligations & Failure Precedence**: Formalizes forward/backward `Oct_≠` rules and minimal boundary witness extraction across `add_int`, `sub_int`, `mul_int`, `neg_int`, `div_int`, and `mod_int`, enforcing deterministic `E-VERIFY-DIV-BY-ZERO` precedence ahead of `!(lhs == i64::MIN && rhs == -1)` overflow on `div_int` and `mod_int`.
3. **Post-DCE `OverflowSafeSet` (`BTreeSet<GoalCoord>`) Seam**: Computes statically proven overflow-free goal coordinates `(proc_name, switch_branch_path, goal_index)` on the **post-DCE Stage-5 `LpvmModule`** under *both* `AllowMathematical` and `StrictI64` policies, exposing them on `VerifyReport` and `CompiledArtifact` using pure-`std` types so `laminar-codegen` elides runtime overflow guards without depending on `laminar-verify`.
4. **Structured Counterexample Repair Diagnostics (`E-VERIFY-INT-OVERFLOW`)**: Reports concrete `i64` boundary witnesses (`9223372036854775807`, `-9223372036854775808`, `lhs = -9223372036854775808, rhs = -1`), numbered local repair options, and explicit non-linear abstraction blind spots in both text and RFC 8259 JSON-Lines (`--diagnostics=json`) formats.

---

## Formalism & Design

### 1. `OverflowPolicy`, `VerifyConfig`, `CompileOptions`, and CLI `--strict-i64`

#### 1.1 Machine-Width Constants & Policy Enumeration
Let the 64-bit signed two's-complement integer interval be:

```text
MIN_I64 := -2^63     = -9223372036854775808   (i128::from(i64::MIN))
MAX_I64 :=  2^63 - 1 =  9223372036854775807   (i128::from(i64::MAX))
I64     := [MIN_I64, MAX_I64] ⊂ ℤ
```

Because `OctDomain` (`crates/laminar-verify/src/octagon.rs`) stores all difference-bound matrix entries in `i128` with infinity sentinel `INF = i128::MAX / 4 = 2^125 - 1`, every 2-variable sum or difference of `i64` endpoints lies within `[-2^64, 2^64]`, more than `60` bits below `INF`, so unary parity tightening (`2 * ⌊c / 2⌋`) and Floyd–Warshall closure over `I64` bounds execute with **zero** internal DBM overflow.

`crates/laminar-verify/` defines and re-exports (alongside `crates/laminar-pipeline/`):

```rust
/// Policy governing Stage-4/5 `Oct_≠` fixed-width 64-bit signed integer overflow
/// verification (`specs/011-fixed-width-overflow.md` §1, discharging `OQ-003-2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OverflowPolicy {
    /// Default policy: verifies safety, contracts, and termination over mathematical
    /// integers `ℤ` without emitting `E-VERIFY-INT-OVERFLOW` rejections (keeping all
    /// `specs/003`–`specs/010` contracts green), while still computing `OverflowSafeSet`
    /// for native backend guard elision.
    #[default]
    AllowMathematical,
    /// Strict 64-bit machine-integer policy: seeds `i64` range axioms on entry scalars
    /// and structural measures and requires `Oct_≠` to discharge fixed-width `I64`
    /// bounds on every reachable arithmetic goal (`E-VERIFY-INT-OVERFLOW`).
    StrictI64,
}

/// Configuration controlling Stage-1 `Oct_≠` verification in `laminar-verify`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct VerifyConfig {
    pub overflow_policy: OverflowPolicy,
}

impl VerifyConfig {
    pub const fn new() -> Self {
        Self {
            overflow_policy: OverflowPolicy::AllowMathematical,
        }
    }

    pub const fn strict_i64() -> Self {
        Self {
            overflow_policy: OverflowPolicy::StrictI64,
        }
    }

    pub const fn with_overflow_policy(mut self, policy: OverflowPolicy) -> Self {
        self.overflow_policy = policy;
        self
    }
}
```

#### 1.2 Pipeline & CLI Flag Propagation
1. **`crates/laminar-verify/src/lib.rs`**:
   - Existing entry points (`verify_module`, `verify_module_with_registry`, `verify_and_optimize`, `verify_and_optimize_with_registry`) retain their exact signatures and delegate to `VerifyConfig::new()` (`OverflowPolicy::AllowMathematical`).
   - Config-aware entry points return `VerifyReport` (§3.2):
     - `verify_module_with_config(module: &LpvmModule, registry: &PrimRegistry, config: &VerifyConfig) -> Result<VerifyReport, Vec<Diagnostic>>`
     - `verify_and_optimize_report(module: &LpvmModule, public_roots: &[&str], config: &VerifyConfig) -> Result<(LpvmModule, VerifyReport), Vec<Diagnostic>>`
     - `verify_and_optimize_with_config(module: &LpvmModule, public_roots: &[&str], registry: &PrimRegistry, config: &VerifyConfig) -> Result<(LpvmModule, VerifyReport), Vec<Diagnostic>>`
2. **`crates/laminar-pipeline/src/pipeline.rs`**:
   - `CompileOptions` adds `pub overflow_policy: OverflowPolicy`:
     - `CompileOptions::new()` sets `verify_horn: true, overflow_policy: OverflowPolicy::AllowMathematical`.
     - `CompileOptions::without_horn_verify()` sets `verify_horn: false, overflow_policy: OverflowPolicy::AllowMathematical`.
     - `CompileOptions::with_strict_i64() -> Self` constructs `Self { verify_horn: true, overflow_policy: OverflowPolicy::StrictI64, host_purities: BTreeMap::new() }`.
     - `CompileOptions::with_overflow_policy(mut self, policy: OverflowPolicy) -> Self` updates `self.overflow_policy` for builder chaining alongside `with_host_purity` / `with_host_registry_purities`.
3. **`crates/laminar-cli/src/lib.rs` (`C-034`)**:
   - Subcommands running Stage-5 `Oct_≠` verification accept `--strict-i64`, selecting `CompileOptions::with_strict_i64()`:
     ```text
     laminar verify    <file.lam> [--package-root <dir>] [--strict-i64] [--diagnostics=text|json]
     laminar emit-lpvm <file.lam> [--package-root <dir>] [--strict-i64 | --unoptimized] [--diagnostics=text|json]
     laminar run       <file.lam> [--package-root <dir>] (--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>]) [--strict-i64] [--diagnostics=text|json]
     laminar emit-c    <file.lam> [--package-root <dir>] [--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>]] [--strict-i64] [--diagnostics=text|json]
     ```
   - Combining `--strict-i64` with `laminar emit-lpvm --unoptimized` or passing `--strict-i64` to `laminar check` (both of which disable Stage-5 `Oct_≠` verification) fails immediately with CLI exit code `2` (`CLI ERROR: ...`), preventing silent non-verification of `--strict-i64`.

---

### 2. `Oct_≠` Fixed-Width `i64` Range & Division Obligations

#### 2.1 Covered Arithmetic Primitives & Uniform `PrimOp` / `Call` Dispatch
Six scalar `Int` operations constitute the fixed-width arithmetic family `ArithOp`:

| Operation `⊙(In* ; Out)` | Arity / Types | `.lam` Surface Source | Mathematical Result (`ℤ`) | Fixed-Width `i64` Safety Obligation `Ω_i64` |
| :--- | :--- | :--- | :--- | :--- |
| `add_int(x, y ; z)` | `(Int, Int ; Int)` | `x + y` (`PrimOp`) or `extern proc add_int` | `x + y` | `MIN_I64 <= x + y ∧ x + y <= MAX_I64` |
| `sub_int(x, y ; z)` | `(Int, Int ; Int)` | `x - y`, `-y` (`0 - y`, `PrimOp`) | `x - y` | `MIN_I64 <= x - y ∧ x - y <= MAX_I64` |
| `mul_int(x, y ; z)` | `(Int, Int ; Int)` | `x * y` (`PrimOp`) or `extern proc mul_int` | `x * y` | `MIN_I64 <= x * y ∧ x * y <= MAX_I64` |
| `neg_int(x ; z)` | `(Int ; Int)` | `LPVM_L` `neg_int` or `extern proc neg_int` | `-x` | `MIN_I64 <= -x ∧ -x <= MAX_I64` (`x != MIN_I64`) |
| `div_int(x, d ; q)` | `(Int, Int ; Int)` | `x / d` (`Call`) or `PrimOp` | `trunc(x / d)` | `d != 0` **then** `¬(x == MIN_I64 ∧ d == -1)` |
| `mod_int(x, d ; r)` | `(Int, Int ; Int)` | `LPVM_L` `mod_int` or `extern proc mod_int` | `x - trunc(x / d) * d` | `d != 0` **then** `¬(x == MIN_I64 ∧ d == -1)` |

- **Uniform `LpvmGoal::PrimOp` and `LpvmGoal::Call` Recognition**:
  In `.lam`, `+`, `-`, and `*` lower to `LpvmGoal::PrimOp`, whereas `/` lowers to `LpvmGoal::Call { callee: "div_int", .. }` (`crates/laminar-syntax/src/parser.rs`), and `extern proc neg_int(x: Int) -> Int;` / `extern proc mod_int(x: Int, d: Int) -> Int;` lower to `LpvmGoal::Call`. Both `PrimRegistry::register_builtins()` (`crates/laminar-verify/src/verifier.rs`), `OverflowSafeSet` recording, and `laminar-codegen` MUST recognize all six `ArithOp` names uniformly across both `LpvmGoal::PrimOp { op, inputs, outputs }` and `LpvmGoal::Call { callee: op, inputs, outputs }` whenever `op` is not a user-defined procedure in `LpvmModule::procs` and `(inputs, outputs)` matches the canonical `Int` arity (`(1 ; 1)` for `neg_int`, `(2 ; 1)` for the remaining five, all `outputs[0].ty == PlainType::int()`).
- **`PrimRegistry` Built-in Registration**:
  Register `"mul_int"` (`(x_0, y_0 ; z_0)`), `"neg_int"` (`(x_0 ; z_0)`), and `"mod_int"` (`(x_0, d_0 ; r_0)`, `requires: [d_0 != 0]`) directly in `PrimRegistry::register_builtins()` with `PrimEffectClass::Pure`. Because `build_pipeline_prim_registry_with_purities` (`crates/laminar-pipeline/src/bridge.rs`) preserves any symbol already present in `PrimRegistry::with_builtins()`, declaring `extern proc neg_int(x: Int) -> Int;` or `extern proc mod_int(x: Int, d: Int) -> Int;` in `.lam` automatically inherits `PrimEffectClass::Pure` and exact `Oct_≠` rules rather than falling back to `Extern-Effect-Default` (`EffectRoot`).

#### 2.2 Machine-Width Entry & Measure Seeding vs. Mathematical-`ℤ` Isolation
At runtime in both `crates/laminar-lpvm/` (`RtVal::Int(i64)`) and `laminar-codegen` (`int64_t`), every procedure input `v_in : Int` and every container measure `len(r)` or `depth(r)` physically inhabits `I64`:

1. **Machine-Width Domain Seeding (`seed_reg_axioms_with_policy` when `policy == StrictI64` or during the `OverflowSafeSet` pass)**:
   - For every procedure head input `inp : Int`: seed **`MIN_I64 <= inp <= MAX_I64`**.
   - For every structural resource measure `len(r)` (`Buf`, `!Bytes`, `List(...)`) and `depth(r)` (`ZipNth`, `Zip(...)`): seed **`0 <= μ(r) <= MAX_I64`** (including `seed_atom_measure_axioms`, `seed_input_measures_from_atom`, and `seed_var_expr_measure_axioms`).
   - For every newly defined `Int` output register `def : Int` of a **non-`ArithOp`** goal (e.g., `get_buf`, external host calls, `UnpackPair`, `UnpackInl`/`UnpackInr`): seed **`MIN_I64 <= def <= MAX_I64`** (observer outputs `len_buf`, `len_list`, `len_bytes` inherit `0 <= n_0 == len(r) <= MAX_I64`; `get_byte` has `0 <= v_0 <= 255`; `inspect_tag` / `inspect_ztag` has `0 <= tag_0 <= 1`).
   - **Critical Soundness Rule (No Premature Clamping of `ArithOp` Outputs)**:
     When `apply_goal_forward` processes an `ArithOp` goal `⊙(a* ; z : Int)`, it MUST evaluate `check_goal_obligations` **before** `apply_prim_post`, and in `StrictI64` mode `apply_prim_post` MUST NOT clamp `z` to `[MIN_I64, MAX_I64]` if `⊙` failed its overflow check (preventing a prior overflowing `let y = x + 1;` from falsely proving a downstream `assert x < 9223372036854775807;`). When `⊙` *passes* its overflow check, `ψ` already entails `MIN_I64 <= z <= MAX_I64` (and for `mul_int` / `mod_int` interval abstractions, conjoining `MIN_I64 <= z <= MAX_I64` after proof is exact).
2. **Mathematical-`ℤ` Isolation under `OverflowPolicy::AllowMathematical`**:
   When `config.overflow_policy == OverflowPolicy::AllowMathematical`:
   - **Pass 1A (Contract/Safety/Termination Verification)**: Runs over unbounded mathematical `ℤ` (`inp : Int` unconstrained, `0 <= μ(r)`), identical to `specs/003-horn-verification.md` through `specs/010-reactor-zeno-bounds.md`. Any `E-VERIFY-{DIV-BY-ZERO, UNPROVEN-ASSERT, PRECOND-UNMET, POSTCOND-UNMET, NONTERMINATING-RECURSION}` failure halts immediately with `Err(diagnostics)`.
   - **Pass 1B (`OverflowSafeSet` Classification Sweep)**: Runs `ModuleVerifyCtx` under machine-width seeding with `emit_diagnostics = false`. At each reachable `ArithOp` goal `⊙(a* ; z)`:
     - If `Ω_i64` holds (`⊥`), record `(proc_name, branch_path, z.name)` in the pre-DCE safe set.
     - Regardless of whether `Ω_i64` held, conjoin `MIN_I64 <= z <= MAX_I64` after `apply_prim_post`—which is **sound** because any `ArithOp` omitted from `OverflowSafeSet` executes via a checked runtime helper (`i64::checked_*` in `laminar-lpvm` and `lam_*_i64_checked` in `laminar-codegen`) that traps and aborts before binding an out-of-range `z`!

#### 2.3 Forward & Backward `Oct_≠` Semantics for `neg_int`, `mul_int`, and `mod_int`
Define `OCT_SAFE_BOUND: i128 = (i128::MAX / 4) / 4` (`~1.06 × 10^37`, ensuring `2 * OCT_SAFE_BOUND < INF` inside `OctDomain`):

1. **`neg_int(x ; z : Int)`**:
   - **Forward (`apply_prim_post`)**: For `IntLit(c)`, `psi.add_var_eq(z, -i128::from(c))`; for `Reg(rx)`, `psi.add_sum_eq(z, rx, 0)` (`z + rx == 0`), plus `LinDef` provenance if needed.
   - **Backward (`apply_prim_backward_refinement`)**: Given `(lz, uz) = err.var_bounds(z)` on `Reg(rx)`: if `lz == uz = Some(v)`, `err.add_var_eq(rx, -v)`; else conjoin `rx <= -l` for `lz = Some(l)` and `rx >= -u` for `uz = Some(u)`.
2. **`mul_int(x, y ; z : Int)`**:
   - **Forward (`apply_prim_post`)**:
     - If `singleton_val(x, psi) == Some(0)` or `singleton_val(y, psi) == Some(0)`: `psi.add_var_eq(z, 0)`.
     - Else if `singleton_val(y, psi) == Some(1)` (resp. `x == 1`): `z == x` (`add_diff_eq` / `add_var_eq`).
     - Else if `singleton_val(y, psi) == Some(-1)` (resp. `x == -1`): `z + x == 0` (`add_sum_eq` / `add_var_eq`).
     - Else if `val_bounds(x, psi) == (Some(lx), Some(ux))` and `val_bounds(y, psi) == (Some(ly), Some(uy))`: compute the four `i128::checked_mul` corner products `{lx * ly, lx * uy, ux * ly, ux * uy}`; if all four fit in `i128`, let `p_min = min(corners)` and `p_max = max(corners)`, conjoining `psi.add_var_ge(z, p_min)` when `p_min >= -OCT_SAFE_BOUND` and `psi.add_var_le(z, p_max)` when `p_max <= OCT_SAFE_BOUND`. (When only one side is bounded, propagate sign: e.g., `lx >= 0 ∧ ly >= 0 => z >= 0`.)
   - **Backward (`apply_prim_backward_refinement`)**:
     When one operand is a non-zero constant `c` (`(Reg(rx), c)` or `(c, Reg(rx))`) and `(lz, uz) = err.var_bounds(z)`:
     - For `c > 0`: `z >= l` refines `rx >= ceil_div(l, c)` and `z <= u` refines `rx <= floor_div(u, c)` (where over `ℤ` for `c > 0`, `ceil_div(a, c) = -((-a).div_euclid(c))` and `floor_div(a, c) = a.div_euclid(c)`).
     - For `c < 0` (`a = -c > 0`): `z >= l` refines `rx <= floor_div(-l, a)` and `z <= u` refines `rx >= ceil_div(-u, a)`.
3. **`mod_int(x, d ; r : Int)`**:
   - **Forward (`apply_prim_post`)**: Let `(lx, ux) = val_bounds(x, psi)` and `(ld, ud) = val_bounds(d, psi)`:
     - If `(lx, ux) == (Some(0), Some(0))` or `(ld, ud) == (Some(1), Some(1))` or `(ld, ud) == (Some(-1), Some(-1))`: `psi.add_var_eq(r, 0)`.
     - Else if `lx.is_some_and(|l| l >= 0)` and `ld.is_some_and(|l| l >= 1)`: conjoin `0 <= r`, `r <= x` (`add_diff_le(r, x_reg, 0)` or `add_var_le`), and `r <= d - 1` (`add_diff_le(r, d_reg, -1)` for `Reg(d_reg)` or `add_var_le(r, ud - 1)` when `ud` is finite).
     - Else if `ld = Some(l_d)` and `ud = Some(u_d)` with `m = l_d.abs().max(u_d.abs()) >= 1`: conjoin `-(m - 1) <= r <= m - 1` (tightened to `0 <= r` if `lx >= Some(0)` or `r <= 0` if `ux <= Some(0)`).

#### 2.4 Per-Primitive Fixed-Width Obligation Discharge & Boundary Witness Extraction
At a reachable `ArithOp` goal (`¬psi.is_unsat_bounded(DEFAULT_MAX_SPLITS)`), `ProcVerifyWalker` evaluates `Ω_i64` in exact deterministic order (checking positive overflow before negative underflow on symmetric range checks, and checking divisor non-zero before `MIN_I64 / -1` on division/modulo):

1. **`add_int(lhs, rhs ; z)`**:
   - **`(Add-Ovf-Hi)` (`lhs + rhs <= MAX_I64`)**:
     - `(Const(a), Const(b))`: fails if `i128::from(a) + i128::from(b) > MAX_I64` (propagate `psi.clone()` backward for witness).
     - `(Reg(x), Const(c))` / `(Const(c), Reg(x))`: `find_counterexample(CmpOp::Le, Some(x), i128::from(c), None, MAX_I64, psi, ancestors)`.
     - `(Reg(x), Reg(y))`: seed `err = psi.clone(); err.add_neg_sum_le(x, y, -(MAX_I64 + 1));` (`x + y >= 9223372036854775808`) and run `propagate_err_backward(err, ancestors)`. *(Note: when `x == y`, `OctDomain::add_neg_sum_le(x, x, -9223372036854775808)` tightens `-2*x <= -9223372036854775808` via parity closure to `x >= 4611686018427387904` exactly.)*
   - **`(Add-Ovf-Lo)` (`MIN_I64 <= lhs + rhs`)**:
     - `(Const(a), Const(b))`: fails if `i128::from(a) + i128::from(b) < MIN_I64`.
     - `(Reg(x), Const(c))` / `(Const(c), Reg(x))`: `find_counterexample(CmpOp::Le, None, MIN_I64, Some(x), i128::from(c), psi, ancestors)`.
     - `(Reg(x), Reg(y))`: seed `err = psi.clone(); err.add_sum_le(x, y, MIN_I64 - 1);` (`x + y <= -9223372036854775809`) and run `propagate_err_backward(err, ancestors)`.
2. **`sub_int(lhs, rhs ; z)`**:
   - If `lhs == rhs` (`Reg(x) - Reg(x)`), `0 ∈ I64` is immediately safe.
   - **`(Sub-Ovf-Hi)` (`lhs - rhs <= MAX_I64`)**:
     - `(Const(a), Const(b))`: fails if `i128::from(a) - i128::from(b) > MAX_I64`.
     - `(Reg(x), Const(c))`: `find_counterexample(CmpOp::Le, Some(x), -i128::from(c), None, MAX_I64, psi, ancestors)`.
     - `(Const(c), Reg(y))`: `find_counterexample(CmpOp::Le, None, i128::from(c), Some(y), MAX_I64, psi, ancestors)` *(for `.lam` unary `-y` lowered to `sub_int(0, y ; z)`, this checks `0 <= y + MAX_I64`, i.e., `y >= -9223372036854775807`, extracting exact witness `y = -9223372036854775808` when unguarded!)*.
     - `(Reg(x), Reg(y))`: `find_counterexample(CmpOp::Le, Some(x), 0, Some(y), MAX_I64, psi, ancestors)` (`x - y >= MAX_I64 + 1`).
   - **`(Sub-Ovf-Lo)` (`MIN_I64 <= lhs - rhs`)**:
     - `(Const(a), Const(b))`: fails if `i128::from(a) - i128::from(b) < MIN_I64`.
     - `(Reg(x), Const(c))`: `find_counterexample(CmpOp::Le, None, MIN_I64, Some(x), -i128::from(c), psi, ancestors)`.
     - `(Const(c), Reg(y))`: `find_counterexample(CmpOp::Le, Some(y), -i128::from(c), None, -MIN_I64, psi, ancestors)`.
     - `(Reg(x), Reg(y))`: `find_counterexample(CmpOp::Le, Some(y), 0, Some(x), -MIN_I64, psi, ancestors)` (`x - y <= MIN_I64 - 1`).
3. **`neg_int(x ; z)`**:
   - **`(Neg-Ovf-Hi)` (`-x <= MAX_I64`, i.e., `x >= -MAX_I64 = MIN_I64 + 1`)**:
     - `Const(c)`: fails iff `c == i64::MIN` (`-(-9223372036854775808) = 9223372036854775808 > MAX_I64`).
     - `Reg(rx)`: `find_counterexample(CmpOp::Ge, Some(rx), 0, None, -MAX_I64, psi, ancestors)` (negation: `rx <= MIN_I64`; under `rx >= MIN_I64`, collapses to `rx == i64::MIN`).
   - **`(Neg-Ovf-Lo)` (`MIN_I64 <= -x`, i.e., `x <= -MIN_I64`)**:
     - `Reg(rx)`: `find_counterexample(CmpOp::Le, Some(rx), 0, None, -MIN_I64, psi, ancestors)` (vacuously `⊥` under `rx <= MAX_I64`).
4. **`mul_int(lhs, rhs ; z)` (3-Case Cascade)**:
   - **Case M1 (Zero Annihilation)**: If `singleton_val(lhs, psi) == Some(0)` or `singleton_val(rhs, psi) == Some(0)`, `0 ∈ I64` is **proven safe**.
   - **Case M2 (Constant / Singleton Multiplier `c != 0`)**: When `singleton_val(rhs, psi) == Some(c)` with other operand `v` (or symmetrically `singleton_val(lhs, psi) == Some(c)`):
     - If `c > 0`: `MIN_I64 <= v * c <= MAX_I64` over `ℤ` reduces **100% equivalently** to:
       1. `(Mul-Const-Hi)`: `v <= MAX_I64 / c` (truncating `i128` division = `⌊MAX_I64 / c⌋`), checked via `find_counterexample(CmpOp::Le, vv, vc, None, MAX_I64 / c, psi, ancestors)`.
       2. `(Mul-Const-Lo)`: `MIN_I64 / c <= v` (truncating `i128` division = `⌈MIN_I64 / c⌉` since `MIN_I64 < 0, c > 0`), checked via `find_counterexample(CmpOp::Ge, vv, vc, None, MIN_I64 / c, psi, ancestors)`.
     - If `c < 0` (let `a = -c > 0`): `MIN_I64 <= v * (-a) <= MAX_I64` reduces **100% equivalently** to:
       1. `(Mul-Const-Hi)`: `(-MAX_I64) / a <= v` (`⌈-MAX_I64 / a⌉`, e.g., `v >= -MAX_I64` when `c = -1`), checked via `find_counterexample(CmpOp::Ge, vv, vc, None, (-MAX_I64) / a, psi, ancestors)`.
       2. `(Mul-Const-Lo)`: `v <= (-MIN_I64) / a` (`⌊2^63 / a⌋`), checked via `find_counterexample(CmpOp::Le, vv, vc, None, (-MIN_I64) / a, psi, ancestors)`.
   - **Case M3 (Symbolic × Symbolic `Reg(x) * Reg(y)`)**:
     Let `(lx, ux) = psi.var_bounds(x)` and `(ly, uy) = psi.var_bounds(y)`.
     - If all four bounds are finite (`Some`) and all four `i128::checked_mul` corner products `{lx * ly, lx * uy, ux * ly, ux * uy}` lie within `[MIN_I64, MAX_I64]`, then by bilinearity over `[lx, ux] × [ly, uy]`, `x * y` is **proven safe**!
     - Otherwise, under `StrictI64`, probe overflowing quadrant cubes in deterministic order to extract a concrete overflowing witness:
       1. `(+ , +)` when `ux_eff >= 1 ∧ uy_eff >= 1 ∧ ux_eff * uy_eff > MAX_I64` (`ux_eff = ux.unwrap_or(MAX_I64).min(MAX_I64)`, `uy_eff = uy.unwrap_or(MAX_I64).min(MAX_I64)`): seed `err = psi.clone()` with `x >= ux_eff` and `y >= (MAX_I64 / ux_eff) + 1` (for `x == y`, `x >= isqrt(MAX_I64) + 1 = 3037000500`).
       2. `(- , -)` when `lx_eff <= -1 ∧ ly_eff <= -1 ∧ lx_eff * ly_eff > MAX_I64` (`lx_eff = lx.unwrap_or(MIN_I64).max(MIN_I64)`): seed `x <= lx_eff` and `y <= -((MAX_I64 / (-lx_eff)) + 1)` (for `x == y`, `x <= -3037000500`).
       3. `(+ , -)` when `ux_eff >= 1 ∧ ly_eff <= -1 ∧ ux_eff * ly_eff < MIN_I64`: seed `x >= ux_eff` and `y <= -(((-MIN_I64) / ux_eff) + 1)`.
       4. `(- , +)` when `lx_eff <= -1 ∧ uy_eff >= 1 ∧ lx_eff * uy_eff < MIN_I64`: seed `x <= lx_eff` and `y >= ((-MIN_I64) / (-lx_eff)) + 1`.
       Run `propagate_err_backward(err, ancestors)` on the first matching cube(s); if all four corner cubes become `⊥` under relational constraints (e.g., `x + y <= k` cutting off corners while `Oct_≠`'s rectangular hull still exceeds `I64`), fall back to `propagate_err_backward(psi.clone(), ancestors)` and report the conservative interval bound in `violation`.
5. **`div_int(lhs, rhs ; q)` and `mod_int(lhs, rhs ; r)` — Deterministic 2-Step Precedence**:
   - **Step 1 — Divisor Non-Zero (`rhs != 0` -> `E-VERIFY-DIV-BY-ZERO`, Unconditional First Priority)**:
     Under **both** `AllowMathematical` and `StrictI64`, test `find_counterexample(CmpOp::Ne, dv, dc, None, 0, psi, ancestors)` (`rhs == 0`).
     - If satisfiable: emit **`E-VERIFY-DIV-BY-ZERO`** and **return immediately** without testing Step 2 (`is_overflow_safe = false`).
   - **Step 2 — Signed `MIN_I64 / -1` & `MIN_I64 % -1` Exclusion (`¬(lhs == MIN_I64 ∧ rhs == -1)` -> `E-VERIFY-INT-OVERFLOW`)**:
     Reached **only** after `psi ⊢ rhs != 0` is proven (`Step 1` returned `None`). Seed the single conjunctive failure state:
     ```rust
     let mut err = psi.clone();
     err.add_cmp_normalized(CmpOp::Eq, lv.as_deref(), lc, None, MIN_I64);
     err.add_cmp_normalized(CmpOp::Eq, rv.as_deref(), rc, None, -1);
     ```
     and run `self.propagate_err_backward(err, ancestors)`:
     - If `None` (`⊥`): the goal is proven free of both division-by-zero and `i64::MIN / -1` (resp. `i64::MIN % -1`) overflow -> **`is_overflow_safe = true`**!
     - If `Some((witness, site_state))`: `is_overflow_safe = false`, and when `overflow_policy == OverflowPolicy::StrictI64`, emit **`E-VERIFY-INT-OVERFLOW`** with entry witness driving `lhs = -9223372036854775808, rhs = -1`!

---

### 3. Shared Backend Seam: Post-DCE `GoalCoord`, `OverflowSafeSet`, `VerifyReport`, and `CompiledArtifact`

#### 3.1 `GoalCoord` & `OverflowSafeSet` Type Definitions
To allow `laminar-codegen` (`C-031` / `C-033`) to depend solely on `laminar-core` (`DEC-007`) without importing `laminar-verify`, `GoalCoord` and `OverflowSafeSet` are pure-`std` type aliases re-exported by `laminar-verify`, `laminar-pipeline`, and `laminar-codegen`:

```rust
/// Exact structural coordinate of an `LpvmGoal` in a post-DCE `LpvmModule`:
/// `(proc_name, switch_branch_path, goal_index)`.
pub type GoalCoord = (String, Vec<bool>, usize);

/// Ordered set of post-DCE `ArithOp` goal coordinates statically proven free of
/// 64-bit signed integer overflow (`[-2^63, 2^63 - 1]`, plus `rhs != 0` and
/// `!(lhs == i64::MIN && rhs == -1)` for `div_int` and `mod_int`).
pub type OverflowSafeSet = std::collections::BTreeSet<GoalCoord>;
```

Each coordinate `(proc_name, switch_branch_path, goal_index)` addresses a unique `LpvmGoal` in `artifact.lpvm` (`LpvmModule`):
1. `proc_name: String` equals `proc.name` for a procedure `proc` in `artifact.lpvm.procs`.
2. `switch_branch_path: Vec<bool>` records the sequence of `LpvmEnd::SwitchCmp` branches taken from `&proc.body` (`vec![]`) down to the enclosing `LpvmBody`:
   - `true` steps into `on_true: Box<LpvmBody>`,
   - `false` steps into `on_false: Box<LpvmBody>`.
3. `goal_index: usize` is the 0-based index into `enclosing_body.goals[goal_index]`.

#### 3.2 Post-DCE Coordinate Projection Across Stage 2 (`erase_assertions`) & Stage 3 (`optimize_neededness`)
Stage 1 (`Oct_≠` verification) inspects the **pre-DCE** `LpvmModule` (where `assert_cmp` goals and `len_buf` / `len_list` observers are still present to establish safety bounds!), whereas `laminar-codegen` lowers the **post-DCE** `artifact.lpvm`. Two structural properties of `crates/laminar-verify/src/dce.rs` make post-DCE coordinate projection exact:

1. **Branch-Path Invariance**: `erase_assertions` deletes only `LpvmGoal::AssertCmp` goals inside `body.goals`, and `rewrite_body_backward` (`crates/laminar-verify/src/dce.rs`) collapses an `LpvmEnd::SwitchCmp` to `LpvmEnd::Done` **if and only if** both `on_true` and `on_false` reduce to zero goals (`body_t.goals.is_empty() && body_f.goals.is_empty()`). Consequently, for every `ArithOp` goal that survives DCE into `post_dce_lpvm`, its `(proc_name, switch_branch_path)` is **100% identical** before and after DCE.
2. **Output-Register Single-Assignment Identity**: Every `ArithOp` defines a single non-linear scalar output `outputs = [TypedReg { name: z, ty: Int }]`. Neither `DCE-PureObserver` nor `DCE-CarrierId` (`stripped_id` in `crates/laminar-verify/src/dce.rs`, which applies exclusively to `is_linear()` types) ever renames `z`, and `LPVM_L` single-assignment (`E-LPVM-REDEF`) guarantees that at most one goal in `body.goals` at `(proc_name, switch_branch_path)` defines `z`.
   - During Stage 1, `ProcVerifyWalker` records `(proc_name, branch_path, z.name)` for every `ArithOp` proven overflow-safe on a reachable path **and** for every `ArithOp` inside a statically unreachable subtree (`psi.is_unsat_bounded(DEFAULT_MAX_SPLITS)`, since `⊥ ⊢ Ω_i64` vacuously).
   - After `erase_assertions` and `optimize_neededness` produce `post_dce_lpvm`, projecting the pre-DCE safe set walks each `proc` and `(branch_path, body)` of `post_dce_lpvm`: for `(goal_index, goal)` in `body.goals.iter().enumerate()`, if `goal` is an `ArithOp` whose `outputs[0].name` was recorded at `(proc.name, branch_path)`, insert `(proc.name.clone(), branch_path.clone(), goal_index)` into `OverflowSafeSet`! Dead `ArithOp` goals deleted by `DCE-PureGoal` are automatically dropped, and goal indices shifted by `assert_cmp` erasure or `len_buf` collapse align to the exact surviving `goal_index`.

**Theorem (Total Guard Elision under `StrictI64`)**: Whenever `compile_and_verify(unit, &CompileOptions::with_strict_i64())` returns `Ok(artifact)`, *every* surviving `ArithOp` goal in every verified procedure of `artifact.lpvm` belongs to `artifact.overflow_safe`, so `laminar-codegen` emits **zero** `lam_*_i64_checked` runtime guard calls across the entire C99 output.

#### 3.3 `VerifyReport`, `CompiledArtifact`, and C99 Lowering Contract
`crates/laminar-verify/` exposes:

```rust
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VerifyReport {
    pub overflow_policy: OverflowPolicy,
    pub overflow_safe: OverflowSafeSet,
}
```

and `CompiledArtifact` (`crates/laminar-pipeline/src/pipeline.rs`) adds:

```rust
pub struct CompiledArtifact {
    pub lpvm: LpvmModule,
    pub pre_opt_lpvm: LpvmModule,
    pub extern_sigs: Vec<ExternSig>,
    pub extern_spans: BTreeMap<String, Span>,
    pub verified_reactors: Option<VerifiedReactorModule>,
    pub step_proc_name: Option<String>,
    pub extern_contracts: BTreeMap<String, ProcContracts>,
    pub verify_horn: bool,
    /// Active fixed-width overflow policy used during compilation.
    pub overflow_policy: OverflowPolicy,
    /// Post-DCE goal coordinates `(proc_name, switch_branch_path, goal_index)` in `self.lpvm`
    /// statically proven free of 64-bit signed overflow (`empty` when `verify_horn == false`).
    pub overflow_safe: OverflowSafeSet,
}
```

Downstream C99 lowering (`laminar-codegen`, Specification 012) consumes `overflow_safe: BTreeSet<GoalCoord>` at each `ArithOp` goal `coord = (proc_name, branch_path, goal_idx)`:
- **When `overflow_safe.contains(&coord)` (Static Fast Path)**:
  - `add_int(a, b ; z)` $\to$ `z = (int64_t)((uint64_t)a + (uint64_t)b);`
  - `sub_int(a, b ; z)` $\to$ `z = (int64_t)((uint64_t)a - (uint64_t)b);`
  - `mul_int(a, b ; z)` $\to$ `z = (int64_t)((uint64_t)a * (uint64_t)b);`
  - `neg_int(a ; z)` $\to$ `z = (int64_t)((uint64_t)0 - (uint64_t)a);`
  - `div_int(a, b ; z)` $\to$ `z = a / b;` (`b != 0` and `!(a == INT64_MIN && b == -1)` proven)
  - `mod_int(a, b ; z)` $\to$ `z = a % b;` (`b != 0` and `!(a == INT64_MIN && b == -1)` proven)
- **When `!overflow_safe.contains(&coord)` (Deterministic Checked Fallback)**:
  Emits `lam_{add,sub,mul,neg,div,mod}_i64_checked(..., "<proc>")`, which checks `i64` bounds (and `b == 0` / `a == INT64_MIN && b == -1`) prior to executing signed arithmetic, printing a deterministic fault message to `stderr`, releasing any frozen `!Bytes` slabs, and calling `exit(1)` on violation—eliminating C99 signed-overflow UB under **all** policies.

---

### 4. Structured Repair Diagnostic (`E-VERIFY-INT-OVERFLOW`)

`crates/laminar-verify/src/verifier.rs` defines `pub const ERR_INT_OVERFLOW: &str = "E-VERIFY-INT-OVERFLOW";` (re-exported at crate root). Whenever `config.overflow_policy == OverflowPolicy::StrictI64` and an `ArithOp` goal fails `Ω_i64` (at most one diagnostic per `ArithOp` goal), `ProcVerifyWalker` emits a `Diagnostic` (`specs/000-spec-standard.md`) at `proc_ir.span`:

1. **`violation` Formatting**:
   - **Range Overflow (`add_int`, `sub_int`, `mul_int`, `neg_int`)**:
     Evaluate concrete operand values `v_lhs` (and `v_rhs`) in `site_state` (conditioned on the extracted entry `witness`) and exact `i128` result `v_res`:
     - Binary (`sym ∈ {"+", "-", "*"}`, with `bound_note = "> 9223372036854775807"` when `v_res > MAX_I64` or `"< -9223372036854775808"` when `v_res < MIN_I64`):
       ```text
       Primitive `{goal}` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `{wit_str}` yields `{v_lhs} {sym} {v_rhs} = {v_res}` (`{bound_note}`).
       ```
     - Unary `neg_int`:
       ```text
       Primitive `{goal}` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `{wit_str}` yields `-({v_lhs}) = {v_res}` (`> 9223372036854775807`).
       ```
     - *(Fallback for non-linear `mul_int` interval over-approximation when relational constraints cut off corners so `v_res ∈ I64` at the sampled point while `[p_min, p_max] ⊈ I64`)*:
       ```text
       Primitive `{goal}` cannot be proven within signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): abstract product range `[{p_min}, {p_max}]` exceeds `i64` bounds (sample entry witness `{wit_str}`).
       ```
   - **Signed Division / Modulo Overflow (`div_int`, `mod_int` at `lhs == MIN_I64 && rhs == -1`, `sym ∈ {"/", "%"}`)**:
     ```text
     Primitive `{goal}` overflows signed 64-bit `Int` on `i64::MIN {sym} -1`: entry witness `{wit_str}` produces `{lhs} = -9223372036854775808, {rhs} = -1` (quotient `9223372036854775808 > 9223372036854775807`).
     ```
2. **Numbered `repair` List** (`3` actionable entries stored unnumbered in `Diagnostic::repair` and rendered by `Diagnostic::format_block` as `(1) ...; (2) ...; OR (3) ...`):
   - **Range Overflow (`add_int`, `sub_int`, `mul_int`, `neg_int`)**:
     1. ``Strengthen `{proc_name}`'s `requires` contract to bound operands within `i64` range (excluding `{wit_str}`)``
     2. ``guard `{op}` behind a `switch_cmp` range check before computing the result``
     3. ``compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable``
   - **Division / Modulo `i64::MIN` Overflow (`div_int`, `mod_int`)**:
     1. ``Guard `{op}` against `{lhs} == -9223372036854775808 && {rhs} == -1` (e.g., handle `{rhs} == -1` explicitly via `switch_cmp`)``
     2. ``strengthen `{proc_name}`'s `requires` contract with `{rhs} >= 1` or `{lhs} > -9223372036854775808```
     3. ``compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable``
3. **`blind_spot`**:
   ```text
   Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
   ```

---

## Positive Examples

### POS-01: Guarded Increment/Decrement with `assert` Erasure, `DCE-PureObserver` Collapse, and Post-DCE `GoalCoord` Shifting
- **File (`clamped_step.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;

  requires 1 <= len(b) && 0 <= delta && delta <= 100
  proc clamped_step(b: Buf / Buf, x: Int, delta: Int) -> Int {
    let n = len_buf(~b);
    assert 0 < n;
    if x <= 9223372036854775707 {
      x + delta
    } else {
      x - delta
    }
  }
  ```
- **Stage-5 `StrictI64` Verification & Post-DCE Projection Trace**:
  1. Entry `ψ_0` seeds `MIN_I64 <= x_0 <= MAX_I64`, `0 <= delta_0 <= 100`, and `1 <= len(b_0) <= MAX_I64`.
  2. `len_buf(b_0 ; n_0, b_1)` establishes `n_0 == len(b_0) >= 1`, discharging `assert_cmp <(0, n_0)`.
  3. Along `on_true` (`switch_branch_path = vec![true]`): `MIN_I64 <= x_0 <= MAX_I64 - 100` and `0 <= delta_0 <= 100`, so `MIN_I64 <= x_0 + delta_0 <= MAX_I64`. `add_int(x_0, delta_0 ; out_0)` passes `(Add-Ovf-Hi)` and `(Add-Ovf-Lo)` (`⊥`).
  4. Along `on_false` (`switch_branch_path = vec![false]`): `x_0 >= MAX_I64 - 99` and `0 <= delta_0 <= 100`, so `MAX_I64 - 199 <= x_0 - delta_0 <= MAX_I64`. `sub_int(x_0, delta_0 ; out_0)` passes `(Sub-Ovf-Hi)` and `(Sub-Ovf-Lo)` (`⊥`).
  5. Stage 2 erases `assert_cmp <(0, n_0)`, and Stage 3 `DCE-PureObserver` collapses `len_buf(b_0 ; n_0, b_1)` (`[b_1 ↦ b_0]`), yielding post-DCE `LpvmProc`:
     ```text
     requires <=(1, len(b_0)) ∧ <=(0, delta_0) ∧ <=(delta_0, 100)
     clamped_step(b_0 : Buf, x_0 : Int, delta_0 : Int ; out_0 : Int, b_0 : Buf) <-
       switch_cmp <=(x_0, 9223372036854775707) {
         true:
           add_int(x_0, delta_0 ; out_0 : Int)
         false:
           sub_int(x_0, delta_0 ; out_0 : Int)
       }.
     ```
- **Expected CLI & `OverflowSafeSet` Outcome (`laminar verify clamped_step.lam --strict-i64`, exit code `0`)**:
  - `OK: verified clamped_step.lam (1 proc(s), 0 reactor(s))`
  - Under **both** `AllowMathematical` and `StrictI64`, `artifact.overflow_safe` equals:
    ```text
    { ("clamped_step", [false], 0), ("clamped_step", [true], 0) }
    ```

### POS-02: Rule `≠-Tighten` (`T06`) Discharging `neg_int` and Guarded `div_int` / `mod_int`
- **File (`safe_neg_div_mod.lam`)**:
  ```lam
  extern proc neg_int(x: Int) -> Int;
  extern proc mod_int(x: Int, d: Int) -> Int;

  ensures 0 <= result
  proc safe_abs(x: Int) -> Int {
    if x < 0 {
      if x == -9223372036854775808 {
        9223372036854775807
      } else {
        neg_int(x)
      }
    } else {
      x
    }
  }

  proc safe_div_mod(x: Int, d: Int) -> Int * Int {
    if d == 0 {
      (0, 0)
    } else if d == -1 {
      if x == -9223372036854775808 {
        (9223372036854775807, 0)
      } else {
        (x / d, mod_int(x, d))
      }
    } else {
      (x / d, mod_int(x, d))
    }
  }
  ```
- **Verification Trace**:
  1. In `safe_abs` at `branch_path = [true, false]`: `x_0 <= -1`, `x_0 >= MIN_I64`, and `(x_0 != MIN_I64) ∈ Δ`. Rule `≠-Tighten` (`T06`) tightens `x_0 >= MIN_I64 + 1 = -9223372036854775807 = -MAX_I64`. Thus `(Neg-Ovf-Hi)` (`x_0 >= -MAX_I64`) reduces to `⊥`, and `neg_int` postcondition `out_0 + x_0 == 0` derives `1 <= out_0 <= MAX_I64`, discharging `ensures 0 <= result`.
  2. In `safe_div_mod`:
     - At `branch_path = [false, true, false]`: `d_0 == -1` (`d_0 != 0` holds) and `(x_0 != MIN_I64) ∈ Δ` (tightened to `x_0 >= MIN_I64 + 1`), so `x_0 == MIN_I64 ∧ d_0 == -1` collapses to `⊥` for both `div_int` (`goal_index = 0`) and `mod_int` (`goal_index = 1`).
     - At `branch_path = [false, false]`: `(d_0 != 0) ∈ Δ` and `(d_0 != -1) ∈ Δ`, so both Step 1 (`d_0 == 0`) and Step 2 (`x_0 == MIN_I64 ∧ d_0 == -1`) collapse immediately to `⊥` for `div_int` (`goal_index = 0`) and `mod_int` (`goal_index = 1`).
- **Expected CLI & `OverflowSafeSet` Outcome (`laminar verify safe_neg_div_mod.lam --strict-i64`, exit code `0`)**:
  - `artifact.overflow_safe` contains `("safe_abs", [true, false], 0)` plus all four `div_int` / `mod_int` coordinates `("safe_div_mod", [false, true, false], 0)`, `("safe_div_mod", [false, true, false], 1)`, `("safe_div_mod", [false, false], 0)`, and `("safe_div_mod", [false, false], 1)`.

### POS-03: Bounded Constant & Symbolic Multiplication (`mul_int`) and `!Bytes` Payload Slicing
- **File (`bounded_geometry.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;

  requires 4 <= len(pkt) && len(pkt) <= 65535
  ensures  0 <= result && result <= 524248
  proc payload_bit_len(pkt: !Bytes) -> Int {
    let body_bytes = len_bytes(pkt) - 4;
    body_bytes * 8
  }

  requires 0 <= w && w <= 4096 && 0 <= h && h <= 4096
  ensures  0 <= result && result <= 16777216
  proc tile_area(w: Int, h: Int) -> Int {
    w * h
  }
  ```
- **Verification Trace**:
  1. In `payload_bit_len`: `4 <= plen_0 <= 65535`, so `sub_int(plen_0, 4 ; body_bytes_0)` proves `0 <= body_bytes_0 <= 65531` (`∈ I64`). At `mul_int(body_bytes_0, 8 ; out_0)`, **Case M2** (`c = 8 > 0`) checks `body_bytes_0 <= 1152921504606846975` and `-1152921504606846976 <= body_bytes_0` (`⊥`), and forward post-transfer derives `0 <= out_0 <= 524248`, discharging `ensures`.
  2. In `tile_area`: at `mul_int(w_0, h_0 ; out_0)`, **Case M3** computes corner products `{0, 0, 0, 16777216} ⊂ [MIN_I64, MAX_I64]`, proving fixed-width safety and seeding `0 <= out_0 <= 16777216`.
- **Expected CLI & `OverflowSafeSet` Outcome (`laminar verify bounded_geometry.lam --strict-i64`, exit code `0`)**:
  - `artifact.overflow_safe` contains `("payload_bit_len", [], 1)`, `("payload_bit_len", [], 2)`, and `("tile_area", [], 0)`.

### POS-04: Selective Fast-Path Elision Under Default `OverflowPolicy::AllowMathematical`
- **File (`mixed_accumulator.lam`)**:
  ```lam
  proc accumulate_clamped(acc: Int, sample: Int) -> Int {
    let clamped = if sample < 0 {
      0
    } else if sample > 1000 {
      1000
    } else {
      sample
    };
    let scaled = clamped * 10;
    acc + scaled
  }
  ```
- **Verification & `OverflowSafeSet` Trace (`OverflowPolicy::AllowMathematical`)**:
  1. Pass 1A verifies `accumulate_clamped` cleanly over `ℤ` (`exit_code == 0`).
  2. Pass 1B summarizes helper `accumulate_clamped_branch_0(sample_0 ; clamped_0)` (`goal_index = 0` in `accumulate_clamped`) to `0 <= clamped_0 <= 1000`.
     - At `mul_int(clamped_0, 10 ; scaled_0)` (`("accumulate_clamped", [], 1)`): Case M2 proves `0 <= clamped_0 * 10 <= 10000 <= MAX_I64` $\implies$ **inserted into `artifact.overflow_safe`** (lowered by `laminar-codegen` to zero-branch `(int64_t)((uint64_t)r_clamped_0 * (uint64_t)INT64_C(10))`).
     - At `add_int(acc_0, scaled_0 ; out_0)` (`("accumulate_clamped", [], 2)`): `acc_0` is unconstrained across `[MIN_I64, MAX_I64]`, so `acc_0 + scaled_0` can reach `MAX_I64 + 10000` when `sample >= 1` $\implies$ **omitted from `artifact.overflow_safe`** without failing compilation (lowered by `laminar-codegen` to `lam_add_i64_checked(r_acc_0, r_scaled_0, "accumulate_clamped")`).

---

## Negative Examples & Repair Diagnostics

### NEG-01: Unguarded TLV `off + pay_len` Addition Under `--strict-i64` (`E-VERIFY-INT-OVERFLOW`, Discharging `specs/009-bytes-slicing.md` Blind Spot 3)
- **Invalid Input under `--strict-i64` (`tlv_overflow.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

  requires 0 <= off && 1 <= pay_len
  proc tlv_slice_unchecked_sum(frame: !Bytes, off: Int, pay_len: Int) -> !Bytes {
    let end = off + pay_len;
    if end <= len_bytes(frame) {
      slice_bytes(frame, off, pay_len)
    } else {
      b""
    }
  }
  ```
- **Backward Failure Trace**:
  Under default `OverflowPolicy::AllowMathematical`, `tlv_overflow.lam` verifies over `ℤ`, but at machine width `off = 1, pay_len = i64::MAX` wraps/traps at `let end = off + pay_len;` *before* reaching `end <= len_bytes(frame)`. Under `StrictI64`, entry `ψ_0` has `0 <= off_0 <= MAX_I64`, `1 <= pay_len_0 <= MAX_I64`, and `0 <= len(frame_0) <= MAX_I64` with `entry_targets = ["off_0", "pay_len_0", "len(frame_0)"]`. At `add_int(off_0, pay_len_0 ; end_0 : Int)`, `(Add-Ovf-Hi)` negates to `off_0 + pay_len_0 >= 9223372036854775808`. Combined with `pay_len_0 <= 9223372036854775807`, tight closure derives `1 <= off_0 <= 9223372036854775807`; `extract_witness_with_state` picks minimal positive **`off_0 = 1`**, conditioning `pay_len_0` to **`pay_len_0 = 9223372036854775807`**, and **`len(frame_0) = 0`** (`1 + 9223372036854775807 = 9223372036854775808 > 9223372036854775807`).
- **Expected CLI Output (`laminar verify tlv_overflow.lam --strict-i64`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-INT-OVERFLOW] tlv_overflow.lam:5:1
    violation:  Primitive `add_int(off_0, pay_len_0 ; end_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `off_0 = 1, pay_len_0 = 9223372036854775807, len(frame_0) = 0` yields `1 + 9223372036854775807 = 9223372036854775808` (`> 9223372036854775807`).
    repair:     (1) Strengthen `tlv_slice_unchecked_sum`'s `requires` contract to bound operands within `i64` range (excluding `off_0 = 1, pay_len_0 = 9223372036854775807, len(frame_0) = 0`); (2) guard `add_int` behind a `switch_cmp` range check before computing the result; OR (3) compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable
    blind_spot: Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
  ```
  *(Repairing `tlv_overflow.lam` without strengthening `requires` is immediate: rewrite the guard as subtraction `if off <= len_bytes(frame) && pay_len <= len_bytes(frame) - off { slice_bytes(frame, off, pay_len) }`, which is 100% `i64`-overflow-free!)*

### NEG-02: Unguarded Negation of `i64::MIN` (`-x` / `neg_int`) with JSON-Lines Output (`E-VERIFY-INT-OVERFLOW`)
- **Invalid Input (`naive_abs.lam`)**:
  ```lam
  extern proc neg_int(x: Int) -> Int;

  proc naive_abs(x: Int) -> Int {
    if x < 0 {
      neg_int(x)
    } else {
      x
    }
  }
  ```
- **Backward Failure Trace**:
  Along `on_true` (`x_0 < 0`), `ψ_pos` holds `-9223372036854775808 <= x_0 <= -1`. At `neg_int(x_0 ; out_0 : Int)`, `(Neg-Ovf-Hi)` (`x_0 >= -9223372036854775807`) negates to `x_0 <= -9223372036854775808`, intersecting `ψ_pos` to singleton **`x_0 = -9223372036854775808`** (`i64::MIN`). *(Writing `-x` instead of `neg_int(x)` lowers to `sub_int(0, x_0 ; out_0 : Int)` and fails `(Sub-Ovf-Hi)` at the exact same singleton witness `x_0 = -9223372036854775808`.)*
- **Expected CLI Text Output (`laminar verify naive_abs.lam --strict-i64`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-INT-OVERFLOW] naive_abs.lam:3:1
    violation:  Primitive `neg_int(x_0 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `x_0 = -9223372036854775808` yields `-(-9223372036854775808) = 9223372036854775808` (`> 9223372036854775807`).
    repair:     (1) Strengthen `naive_abs`'s `requires` contract to bound operands within `i64` range (excluding `x_0 = -9223372036854775808`); (2) guard `neg_int` behind a `switch_cmp` range check before computing the result; OR (3) compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable
    blind_spot: Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
  ```
- **Expected CLI JSONL Output (`laminar verify naive_abs.lam --strict-i64 --diagnostics=json`, exit code `1`)**:
  ```json
  {"code":"E-VERIFY-INT-OVERFLOW","location":{"file":"naive_abs.lam","start_line":3,"start_col":1,"end_line":9,"end_col":2},"violation":"Primitive `neg_int(x_0 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `x_0 = -9223372036854775808` yields `-(-9223372036854775808) = 9223372036854775808` (`> 9223372036854775807`).","repair":["Strengthen `naive_abs`'s `requires` contract to bound operands within `i64` range (excluding `x_0 = -9223372036854775808`)","guard `neg_int` behind a `switch_cmp` range check before computing the result","compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable"],"blind_spot":"Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds."}
  ```

### NEG-03: Deterministic Precedence on `div_int` / `mod_int` (`E-VERIFY-DIV-BY-ZERO` Before `E-VERIFY-INT-OVERFLOW`)
- **Invalid Input A (`div_unproven_zero.lam` — `d == 0` still reachable under `--strict-i64`)**:
  ```lam
  proc unguarded_quot(x: Int, d: Int) -> Int {
    x / d
  }
  ```
- **Expected CLI Output A (`laminar verify div_unproven_zero.lam --strict-i64`, exit code `1`)**:
  Step 1 (`d_0 != 0`) runs **first**, extracting `x_0 = 0, d_0 = 0` and emitting **`E-VERIFY-DIV-BY-ZERO`** (never emitting a redundant second diagnostic on the same `div_int` goal):
  ```text
  FAIL [E-VERIFY-DIV-BY-ZERO] div_unproven_zero.lam:1:1
    violation:  Primitive `div_int(x_0, d_0 ; out_0 : Int)` requires `d_0 != 0`, but entry witness `x_0 = 0, d_0 = 0` produces `d_0 = 0`.
    repair:     (1) Guard `div_int` inside `switch_cmp !=(d_0, 0)` with an explicit zero-divisor fallback branch; OR (2) strengthen `unguarded_quot`'s `requires` contract to exclude `x_0 = 0, d_0 = 0`
    blind_spot: Proves divisor non-zero over mathematical integers `ℤ`; signed `MIN_INT / -1` fixed-width overflow is not checked until machine-width lowering.
  ```
- **Invalid Input B (`div_min_neg_one.lam` — `d != 0` proven, `i64::MIN / -1` unguarded)**:
  ```lam
  proc div_nonzero_only(x: Int, d: Int) -> Int {
    if d != 0 {
      x / d
    } else {
      0
    }
  }
  ```
- **Backward Failure Trace B**:
  Along `on_true`, `(d_0 != 0) ∈ Δ`, so Step 1 (`d_0 == 0`) collapses to `⊥`. Step 2 conjoins `x_0 == -9223372036854775808 ∧ d_0 == -1` (consistent with `d_0 != 0`!), extracting unique entry witness **`x_0 = -9223372036854775808, d_0 = -1`**. *(Identical behavior holds when `x / d` is replaced by `mod_int(x, d)`, reporting `i64::MIN % -1`.)*
- **Expected CLI Text & JSONL Output B (`laminar verify div_min_neg_one.lam --strict-i64`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-INT-OVERFLOW] div_min_neg_one.lam:1:1
    violation:  Primitive `div_int(x_0, d_0 ; out_0 : Int)` overflows signed 64-bit `Int` on `i64::MIN / -1`: entry witness `x_0 = -9223372036854775808, d_0 = -1` produces `x_0 = -9223372036854775808, d_0 = -1` (quotient `9223372036854775808 > 9223372036854775807`).
    repair:     (1) Guard `div_int` against `x_0 == -9223372036854775808 && d_0 == -1` (e.g., handle `d_0 == -1` explicitly via `switch_cmp`); (2) strengthen `div_nonzero_only`'s `requires` contract with `d_0 >= 1` or `x_0 > -9223372036854775808`; OR (3) compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable
    blind_spot: Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
  ```
  ```json
  {"code":"E-VERIFY-INT-OVERFLOW","location":{"file":"div_min_neg_one.lam","start_line":1,"start_col":1,"end_line":7,"end_col":2},"violation":"Primitive `div_int(x_0, d_0 ; out_0 : Int)` overflows signed 64-bit `Int` on `i64::MIN / -1`: entry witness `x_0 = -9223372036854775808, d_0 = -1` produces `x_0 = -9223372036854775808, d_0 = -1` (quotient `9223372036854775808 > 9223372036854775807`).","repair":["Guard `div_int` against `x_0 == -9223372036854775808 && d_0 == -1` (e.g., handle `d_0 == -1` explicitly via `switch_cmp`)","strengthen `div_nonzero_only`'s `requires` contract with `d_0 >= 1` or `x_0 > -9223372036854775808`","compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable"],"blind_spot":"Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds."}
  ```

### NEG-04: Unbounded Page-Offset Multiplication (`mul_int`) Under `--strict-i64` (`E-VERIFY-INT-OVERFLOW`)
- **Invalid Input (`page_offset_bad.lam`)**:
  ```lam
  requires 0 <= page_idx
  proc page_byte_offset(page_idx: Int) -> Int {
    page_idx * 65536
  }
  ```
- **Backward Failure Trace**:
  Entry `ψ_0` has `0 <= page_idx_0 <= 9223372036854775807`. At `mul_int(page_idx_0, 65536 ; out_0 : Int)`, **Case M2** (`c = 65536 > 0`) checks `(Mul-Const-Hi)`: `page_idx_0 <= 9223372036854775807 / 65536 = 140737488355327`. Negating gives `page_idx_0 >= 140737488355328` (`2^47`), extracting exact boundary counterexample **`page_idx_0 = 140737488355328`**, where `140737488355328 * 65536 = 9223372036854775808 = MAX_I64 + 1`.
- **Expected CLI Output (`laminar verify page_offset_bad.lam --strict-i64`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-INT-OVERFLOW] page_offset_bad.lam:2:1
    violation:  Primitive `mul_int(page_idx_0, 65536 ; out_0 : Int)` overflows signed 64-bit `Int` (`[-9223372036854775808, 9223372036854775807]`): entry witness `page_idx_0 = 140737488355328` yields `140737488355328 * 65536 = 9223372036854775808` (`> 9223372036854775807`).
    repair:     (1) Strengthen `page_byte_offset`'s `requires` contract to bound operands within `i64` range (excluding `page_idx_0 = 140737488355328`); (2) guard `mul_int` behind a `switch_cmp` range check before computing the result; OR (3) compile under default `OverflowPolicy::AllowMathematical` (omit `--strict-i64`) if runtime checked overflow traps are acceptable
    blind_spot: Verifies two's-complement 64-bit signed range bounds (`[-2^63, 2^63 - 1]`) via `Oct_≠` octagons and interval products; non-linear `mul_int` invariants (`x * y <= k`) are soundly over-approximated and may require explicit operand bounds.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-011-1 (Explicit Two's-Complement Wrapping Primitives vs. Guarded Saturating Helpers)**:
  Hash functions, PRNGs, and ring-buffer sequence counters occasionally want intentional modular `2^64` wraparound rather than `E-VERIFY-INT-OVERFLOW` or checked runtime traps. Under this specification, `Int` arithmetic always denotes exact mathematical operations bounded to `I64` (trapping if unproven under `AllowMathematical`, or rejected statically under `StrictI64`). Introducing explicit `wrapping_add_i64` / `wrapping_mul_i64` built-ins (`PrimEffectClass::Pure`, `ensures MIN_I64 <= out <= MAX_I64` with unconstrained modular difference in `Oct_≠`, lowered directly to `(int64_t)((uint64_t)a + (uint64_t)b)` in C99) remains a clean additive extension if cryptographic or hashing workloads require modular arithmetic.
- **Open Question OQ-011-2 (`checksum_and_free` Element-Sum Overflow vs. Modular Fold)**:
  `checksum_and_free(b_0 : Buf ; sum_0 : Int)` (`crates/laminar-lpvm/src/eval.rs`) folds arbitrary buffer elements whose values are not tracked in `Oct_≠` (`specs/003-horn-verification.md` Blind Spot 2), so no static element-sum bound is derivable from `len(b_0)` alone. `checksum_and_free` is therefore excluded from `ArithOp` (`StrictI64` does not reject `checksum_and_free`) and must always use checked `i64` accumulation in C99 (`lam_add_i64_checked`) to match `laminar-lpvm` semantics.
- **Blind Spots**:
  1. **Non-Linear `mul_int` Hyperbolic Bounds**: Because `Oct_≠` tracks unit-coefficient 2-variable octagons and unary intervals rather than non-convex hyperbolic sets `{(x, y) | |x * y| <= MAX_I64}`, symbolic `w * h` guarded only by a runtime check on a non-constant divisor or a sum bound `w + h <= 5000000000` (without individual interval bounds on `w` and `h`) is conservatively excluded from `OverflowSafeSet` and rejected under `--strict-i64`, even when mathematically `<= MAX_I64`.
  2. **Unverified C99 Library Callers Violating `requires` Preconditions**: When `laminar-codegen` emits a standalone C99 library (`EntryMode::Library`) and elides runtime overflow guards for goals in `artifact.overflow_safe`, soundness of the elided `div_int` / `mod_int` fast path (`a / b`, `a % b`) relies on callers satisfying the exported Laminar procedure's declared `requires` preconditions (whereas `add_int` / `sub_int` / `mul_int` / `neg_int` fast paths use unsigned `uint64_t` casts and therefore remain free of C99 undefined behavior even on contract-violating inputs).
  3. **`laminar check` Does Not Enforce `--strict-i64`**: Consistent with `specs/009-bytes-slicing.md` Blind Spot 1, `laminar check` runs only syntax, `λ_F⁰` flow typing, reactor causality/ownership, and `LPVM_L` linearity checks (`CompileOptions::without_horn_verify()`); fixed-width `i64` overflow verification requires `laminar verify --strict-i64`, `laminar emit-c --strict-i64`, or `laminar run --strict-i64`.
