# Specification 006: Immutable Byte-Slice Literals (`b"..." : !Bytes`) & Static `Oct_≠` Length Axioms

## Purpose

`CHARTER.md` and `specs/004-surface-and-pipeline.md` (`OQ-004-2`) identify a practical expressiveness gap in `.lam` v0: while the type system, `Reactor⁰` port ownership calculus (`specs/002-reactor-ownership.md`), and `LPVM_L` runtime (`crates/laminar-lpvm/src/eval.rs`) already distinguish mutable linear buffers (`Buf`, `¬Unrestricted(Buf)`) from immutable zero-copy byte payloads (`!Bytes`, `Unrestricted(!Bytes)`), `.lam` programs could previously construct `!Bytes` only dynamically by allocating a linear `Buf`, appending integers one by one, and finalizing via `freeze_buf`.

Protocol parsers, packet framers, and deterministic reactor state machines require compile-time byte-slice constants (`b"LAM\x01"`, `b"\x89PNG\r\n\x1a\n"`, `b"PING\r\n"`) whose exact octet lengths are statically known to the relational Horn verifier (`Oct_≠` in `specs/003-horn-verification.md`) with zero heap-allocation ceremonies or runtime bounds checks.

This specification discharges `OQ-004-2` across the 6-stage pipeline:

1. **Deterministic ASCII-safe `ByteLit` lexical grammar** (`b"..."`) preserving `LL(1)` identifier lexing (`b: Buf`), disallowing line-ending-sensitive raw multiline bytes, and separating 1-based Unicode scalar `Span` coordinates from decoded octet length `k`.
2. **Bidirectional `λ_F⁰` typing (`T-Bytes`)** assigning `b"..."` the unrestricted modality `!Bytes` (`PlainType::shared(PlainType::resource("Bytes"))`) for zero-copy sharing across expressions, closures, `reactor` `state` initializers, and `OutShare(!Bytes)` multicast ports.
3. **`LPVM_L` IR lowering, runtime representation, and verified `!Bytes` primitives** (`LpvmVal::Bytes`, `const_bytes`, `len_bytes`, `get_byte`, `eq_bytes`, `append_bytes`, and `freeze_buf` measure preservation), explaining why `T05` capability threading applies exclusively to linear (`¬Unrestricted`) types.
4. **Exact `Oct_≠` length seeding (`len(s_0) == k`) and 3-measure octagonal projection** (`len(b_1) == len(b_0) + len(s_0)`), enabling zero-cost static bounds checking and `DCE-PureGoal` erasure of compile-time header length assertions.

---

## Formalism & Design

### 1. Lexical Grammar, Escape Table, and `Span` vs. Byte-Length Accounting

#### 1.1 `LL(1)` Two-Character Lexer Dispatch & EBNF
The lexical grammar of `specs/004-surface-and-pipeline.md` §2.2 is extended with `TokenKind::ByteLit(Vec<u8>)`:

```ebnf
ByteLit   ::= "b\"" ByteElem* "\""

ByteElem  ::= ByteAscii
            | "\\" ( "n" | "r" | "t" | "0" | "\\" | "\"" | "x" HexDigit HexDigit )

ByteAscii ::= [\x20-\x21\x23-\x5B\x5D-\x7E]   // printable ASCII 0x20..=0x7E except `"` (0x22) and `\` (0x5C)
HexDigit  ::= [0-9A-Fa-f]
```

- **Zero-Whitespace Prefix Invariant (`0x62 0x22`)**: Before entering generic identifier scanning in `crates/laminar-syntax/src/lexer.rs`, the lexer inspects `(cur.peek(), cur.peek_second())`:
  - If `(Some('b'), Some('"'))`, it dispatches deterministically to `lex_byte_lit`, consuming `b"` with zero backtracking.
  - For every other second character (`b: Buf`, `b,`, `b)`, `b `, `buf`, `bool_flag`, or `EOF`), `b` enters standard identifier scanning (`TokenKind::Ident("b")`), so `b` is **not** a reserved keyword and existing linear buffer parameters named `b` remain valid everywhere.
  - Uppercase `B"..."` is **not** a byte literal; it lexes `Ident("B")` followed by `"..."` so canonical `.lam` spelling remains unique.
- **Unprefixed `"..."` Reservation**: Plain double-quoted literals `"..."` without a leading `b` are reserved for module path syntax and future UTF-8 text literals rather than `!Bytes` values. Encountering an unprefixed `"..."` in `PrimaryExpr` value position fails in Stage 1 with **`E-PARSE-UNEXPECTED-TOKEN`** and repair: *"Prefix the literal with `b` to form an immutable `!Bytes` slice: `b\"...\"`"*.

#### 1.2 Exact `ByteElem` Octet Decoding Table
Each `ByteElem` appends exactly **one** unsigned octet (`u8 ∈ 0x00..=0xFF`) to the token's `Vec<u8>` payload:

| Source Form | Hex Octet | Decimal | Meaning |
| :--- | :--- | :--- | :--- |
| Printable `c ∈ 0x20..=0x7E \ {'"', '\\'}` | `0x20..=0x7E` | `32..=126` | Literal 7-bit ASCII byte `c as u8` |
| `\n` | `0x0A` | `10` | Line feed (`LF`) |
| `\r` | `0x0D` | `13` | Carriage return (`CR`) |
| `\t` | `0x09` | `9` | Horizontal tab (`HT`) |
| `\0` | `0x00` | `0` | NUL byte |
| `\\` | `0x5C` | `92` | Literal backslash (`\`) |
| `\"` | `0x22` | `34` | Literal double quote (`"`) |
| `\xHH` (`H₁, H₂ ∈ [0-9A-Fa-f]`) | `(v(H₁) << 4) \| v(H₂)` | `0..=255` | Arbitrary raw octet (`0x00..=0xFF`) |

where `v(H)` maps `'0'..='9' ↦ 0..=9`, `'A'..='F' ↦ 10..=15`, and `'a'..='f' ↦ 10..=15`.

#### 1.3 Deterministic Stage-1 Lexical Diagnostics
Malformed byte literals never recover silently or guess intended byte lengths; they emit canonical `Diagnostic` records (`specs/000-spec-standard.md`, CLI exit code `1`):

1. **`E-LEX-UNTERMINATED-BYTES`**:
   - **Trigger**: Encountering `\n` (`0x0A`), `\r` (`0x0D`), or `EOF` after opening `b"` before a closing unescaped `"`.
   - **Rationale**: Raw multiline newlines inside `b"..."` are strictly forbidden so Git or OS `LF` $\leftrightarrow$ `CRLF` line-ending normalization can never silently change wire-protocol payload lengths or invalidate `Oct_≠` `len(s_0) == k` proofs across hosts.
   - **Span & Repair**: Spans from opening `b` (`start_col`) to the line break or `EOF` column (`end_col`); proposes closing the literal with `"` on the same line and encoding line breaks explicitly via `\n` or `\r\n`.
2. **`E-LEX-NON-ASCII-BYTES`**:
   - **Trigger**: Encountering any raw Unicode scalar `ch > '\u{007F}'` or raw ASCII control character (`0x00..=0x1F` excluding `\r`/`\n`, plus `0x7F` `DEL`, including raw literal tab `0x09`) inside `b"..."`.
   - **Rationale**: Keeps byte-count auditing visually 1-to-1 in pure ASCII without hidden UTF-8 multi-byte expansions or invisible control octets.
   - **Span & Repair**: Spans the offending `char` `[col, col + 1)` inside the literal (meanwhile scanning to the closing `"` or line end so cascading false tokens are suppressed); proposes explicit `\xHH` escapes for UTF-8 bytes (e.g., `\xc3\xa9` for `U+00E9`) or `\t`, `\0`, `\x7f` for control characters.
3. **`E-LEX-INVALID-BYTE-ESCAPE`**:
   - **Trigger**: `\` followed by an unknown escape character `c ∉ {'n', 'r', 't', '0', '\\', '"', 'x'}`, or `\x` not immediately followed by two `[0-9A-Fa-f]` characters (e.g., `b"\q"`, `b"\u{00}"`, `b"\x0G"`, `b"\x4"`).
   - **Span & Repair**: Spans from `\` through the invalid character (or truncated `\x` sequence up to `"`, newline, or `EOF`); proposes replacing with `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, or two-digit hexadecimal `\xHH`.

#### 1.4 Exact `Span` Coordinates vs. Decoded Octet Length `k`
Source spans and semantic payload lengths measure distinct units and must never be conflated:
- **`Span` (`crates/laminar-core/src/span.rs`)**: Records half-open 1-based Unicode scalar (`char`) coordinates `[start_col, end_col)` on `start_line == end_line`, where `start_col` is the column of leading `b` and `end_col` is the column immediately after closing `"`.
- **Decoded Payload Length (`k = bytes.len()`)**: Counts the number of decoded `u8` octets emitted by §1.2 (`0 <= k <= end_col - start_col - 3`).
- **Worked Accounting Identity**:
  - `b""` at line `1`, column `1`: `Span` has `start_col = 1, end_col = 4` (`3` source `char`s), while `bytes = []` (`k = 0`).
  - `b"A\r\n\x00"` at line `1`, column `1`: `Span` has `start_col = 1, end_col = 13` (`end_col - start_col = 12` source `char`s: `b`, `"`, `A`, `\`, `r`, `\`, `n`, `\`, `x`, `0`, `0`, `"`), while `bytes = [65, 13, 10, 0]` (`k = 4`).

---

### 2. Bidirectional `λ_F⁰` Typing & Unrestricted `!Bytes` Semantics

#### 2.1 Surface Grammar & AST Elaboration
`PrimaryExpr` in `specs/004-surface-and-pipeline.md` §3.4 and `laminar_flow::ExprKind` (`crates/laminar-flow/src/ast.rs`) gain one value variant:

```ebnf
PrimaryExpr ::= ...
              | ByteLit                                        // ExprKind::Bytes(Vec<u8>)
```

#### 2.2 Bidirectional Flow-Typing Rule `T-Bytes`
In `λ_F⁰` (`specs/001-flow-to-lpvm.md` §1.2), `ByteLit` synthesizes `!Bytes` (`PlainType::shared(PlainType::resource("Bytes"))`, matching `laminar_lpvm::frozen_bytes_type()` in `crates/laminar-lpvm/src/prim.rs`) while threading the linear context through unchanged:

```text
────────────────────────────────────────── (T-Bytes)
  Γ₁ ⊢ b"..." : !Bytes ⊣ Γ₁
```

Because `!Bytes` is wrapped under the exponential shared modality `!`, `Unrestricted(!Bytes)` holds (`PlainType::is_linear(&!Bytes) == false`). Four immediate typing consequences follow:

1. **Zero Cleanup & Unrestricted Duplication**: Binding `let hdr = b"LAM\x01";` requires no destructor (`close_handle` / `checksum_and_free`). Referencing `hdr` zero times (`let _ = b"PING";`) or multiple times (`get_byte(hdr, 0) + get_byte(hdr, 1)`) leaves all live linear capabilities in `Γ` untouched.
2. **Shared Closure Capture & Exponential Promotion**: An expression or closure `fn(i: Int) -> Int { get_byte(hdr, i) }` capturing only `hdr : !Bytes` captures exclusively `Unrestricted` bindings, so `!fn(i: Int) -> Int { get_byte(hdr, i) }` promotes cleanly to `!Fn(Int, Int)`.
3. **Reactor State Initializers & `OutShare(!Bytes)` Zero-Copy Multicast**:
   - In `Reactor⁰` (`specs/002-reactor-ownership.md`), `state banner : !Bytes = b"IDLE";` is a valid unrestricted constant state initializer (satisfying initiation without linear ownership).
   - Output ports of type `!Bytes` use `OutShare(!Bytes)` (`set(~out, b"PING\r\n");`) and legally multicast `1`-to-`N` (`|Readers| >= 2`) across downstream child reactors with zero buffer copies, contrasting with `OutLin(Buf)` (`|Readers| == 1`).
4. **Immutability Boundary Against Linear `Buf`**:
   `!Bytes` and `Buf` are distinct ground types (`!Bytes != Buf`). Passing `~hdr` (`hdr : !Bytes`) to a `Buf / Buf` mutator such as `set_buf(~hdr, 0, 65)` or `append_int(~hdr, 1)` is rejected in Stage 2 with **`E-FLOW-TYPE-MISMATCH`** (`expected lens Buf / Buf, found !Bytes / !Bytes`), repairing cleanly by allocating a mutable linear `Buf` and copying via `append_bytes(~b, hdr)`.

---

### 3. `LPVM_L` IR Lowering, Zero-Copy Runtime Representation, and Companion `!Bytes` Primitives

#### 3.1 `LpvmVal::Bytes`, Canonical Formatting, and `const_bytes` Lowering
1. **IR Value Extension (`crates/laminar-core/src/lpvm.rs`)**:
   ```text
   LpvmVal ::= Reg(Ident) | IntLit(i64) | BoolLit(bool) | Bytes(Vec<u8>)
   ```
   `LpvmVal::Bytes(bytes)` formats deterministically in `LPVM_L` text (`laminar emit-lpvm`) as `b"..."`, encoding `0x0A` as `\n`, `0x0D` as `\r`, `0x09` as `\t`, `0x00` as `\0`, `0x5C` as `\\`, `0x22` as `\"`, printable ASCII `0x20..=0x7E \ {'"', '\\'}` literally, and all remaining octets in lowercase two-digit hexadecimal `\xhh` (`\x01`, `\x89`, `\xff`).
2. **Uniform Register Materialization (`crates/laminar-flow/src/lower.rs`)**:
   During Stage 3 (`LowerToLpvm`), `TypedExprKind::Bytes(bytes)` allocates a fresh `!Bytes` register `bytes_k : !Bytes` (using the binding name stem when inside `let hdr = b"...";`) and emits:
   ```text
   const_bytes(b"..." ; hdr_0 : !Bytes)
   ```
   returning `Operand::Val(LpvmVal::Reg("hdr_0"), !Bytes)`. Materializing every byte literal into a typed register guarantees that every downstream call (`get_byte(hdr_0, 0 ; v_0)`, `append_bytes(b_0, hdr_0 ; b_1)`) references a named register `hdr_0` whose logical measure `len(hdr_0)` is a first-class dimension in `Oct_≠`. (If hand-authored `LPVM_L` passes `LpvmVal::Bytes(lit)` directly as an operand, `laminar_lpvm::verify_module` assigns it type `!Bytes`, forbids it in scalar `switch_cmp`/`assert_cmp` guards, and `Oct_≠` substitutes `len(lit)` directly with constant `|lit|`.)

#### 3.2 Zero-Copy Runtime Representation & CLI `--arg b"..."` Protocol
1. **`LPVM_L` Interpreter Mapping (`crates/laminar-lpvm/src/eval.rs`)**:
   `const_bytes(LpvmVal::Bytes(bytes) ; out_0 : !Bytes)` binds `out_0` to:
   ```text
   RtVal::shared_bytes(bytes.iter().map(|&b| i64::from(b)).collect())
     ≡ RtVal::Shared(Box::new(RtVal::Bytes(Vec<i64>)))
   ```
   - **Unified Representation with `freeze_buf`**: Both `const_bytes` and `freeze_buf` produce `RtVal::Shared(Box::new(RtVal::Bytes(...)))` (`as_frozen_bytes()`), so procedures accepting `s : !Bytes` operate identically over compile-time literals and frozen runtime buffers.
   - **Zero Linear-Ledger Allocation**: Because `!Bytes` is `Unrestricted`, `const_bytes` allocates **no** resource ID in `ExecState` (`live_bufs`, `frozen_bufs`, and `freed_bufs` remain untouched). In native backends, `const_bytes` lowers to a static `(rodata_ptr, k)` slice header with zero heap allocation and $O(1)$ duplication.
   - **Octet Domain Bridge on `get_byte`**: Because `freeze_buf(b_0 ; s_0 : !Bytes)` may freeze a `Buf` containing arbitrary signed 64-bit words pushed via `append_int`, `get_byte(s_0, i_0 ; v_0 : Int)` evaluates `(slice[i_0 as usize] & 0xFF)` (the unsigned low octet in `0..=255`). For every byte literal (`0..=255`), `b & 0xFF == b` is an identity, while for arbitrary frozen `Buf` words it guarantees `get_byte`'s postcondition `0 <= v_0 <= 255` holds unconditionally at runtime.
2. **CLI Entry Execution (`crates/laminar-cli/src/lib.rs`)**:
   `laminar run <file.lam> --entry <proc> --arg 'b"..."'` extends `parse_rtval_lit` to decode `b"..."` arguments via §1.2 into `RtVal::shared_bytes(...)` without incrementing `next_res_id`. Conversely, `format_rtval` renders `RtVal::Shared(RtVal::Bytes(xs))` using the canonical `b"..."` escape format whenever `∀x ∈ xs. 0 <= x <= 255` (falling back to `bytes[...]` if wide `i64` words outside `0..=255` were frozen from a `Buf`).

#### 3.3 Verified `!Bytes` & Companion `Buf` Primitive Signatures
To support zero-copy header inspection and verified packet framing without `extern proc` boilerplate discrepancies, the built-in primitive set (`crates/laminar-lpvm/src/prim.rs`, `crates/laminar-lpvm/src/verify.rs`, `crates/laminar-lpvm/src/eval.rs`, and `PrimRegistry` in `crates/laminar-verify/src/verifier.rs`) is extended with:

| Surface `.lam` Signature | Erased `LPVM_L` Goal `⊙(In* ; Out*)` | `requires_⊙` | `ensures_⊙` | `Class_⊙` |
| :--- | :--- | :--- | :--- | :--- |
| *(literal `b"..."`)* | `const_bytes(lit ; s_0 : !Bytes)` | `true` | `len(s_0) == \|lit\| ∧ 0 <= len(s_0)` | `pure` |
| `len_bytes(s: !Bytes) -> Int` | `len_bytes(s_0 : !Bytes ; n_0 : Int)` | `true` | `n_0 == len(s_0) ∧ 0 <= len(s_0)` | `pure` |
| `get_byte(s: !Bytes, idx: Int) -> Int` | `get_byte(s_0 : !Bytes, i_0 : Int ; v_0 : Int)` | `0 <= i_0 ∧ i_0 < len(s_0)` | `0 <= v_0 ∧ v_0 <= 255 ∧ 0 <= len(s_0)` | `pure` |
| `eq_bytes(a: !Bytes, b: !Bytes) -> Bool` | `eq_bytes(a_0 : !Bytes, b_0 : !Bytes ; eq_0 : Bool)` | `true` | `0 <= eq_0 ∧ eq_0 <= 1 ∧ 0 <= len(a_0) ∧ 0 <= len(b_0)` | `pure` |
| `append_bytes(b: Buf / Buf, s: !Bytes) -> 1` | `append_bytes(b_0 : Buf, s_0 : !Bytes ; b_1 : Buf)` | `true` | `len(b_1) == len(b_0) + len(s_0) ∧ 0 <= len(b_0) ∧ 0 <= len(s_0)` | `pure` |
| `alloc_buf() -> Buf` | `alloc_buf( ; b_0 : Buf)` | `true` | `len(b_0) == 0` | `pure` |
| `alloc_buf(seed: Int) -> Buf` | `alloc_buf(seed_0 : Int ; b_0 : Buf)` | `true` | `len(b_0) == 1` | `pure` |
| `freeze_buf(b: Buf) -> !Bytes` | `freeze_buf(b_0 : Buf ; s_0 : !Bytes)` | `true` | `len(s_0) == len(b_0) ∧ 0 <= len(b_0)` | `effect_root` |

- **Why `len_bytes` and `get_byte` Need No Residual Output (`T05` Boundary)**:
  Trap `T05` forbids non-threading observer queries (`len_buf_bad(b_0 ; n_0)`) **only** on linear types (`¬Unrestricted(T)`), because reading `b_0 : Buf` in both an observer and a subsequent goal would violate `LPVM_L`'s syntactic single-consumer check (`TV-4`, `uses(b_0, π) == 1`). Because `Unrestricted(!Bytes)` holds, Stage 5 enforces single-assignment (`TV-2`) on `s_0 : !Bytes` without restricting its consumer count (`uses(s_0, π) ∈ ℕ`). Thus `len_bytes(s_0 ; n_0)` and `get_byte(s_0, i_0 ; v_0)` are 1-output `PrimEffectClass::Pure` operations—and when `n_0` becomes dead after Stage 4 assertion erasure, Rule `DCE-PureGoal` (`specs/003-horn-verification.md` §3.2) deletes `len_bytes` directly without carrier rewriting.
- **Why `freeze_buf` Remains `effect_root`**:
  Even though `freeze_buf(b_0 ; s_0 : !Bytes)` now carries the exact length postcondition `len(s_0) == len(b_0)`, its effect class **must** remain `PrimEffectClass::EffectRoot` (`crates/laminar-pipeline/src/bridge.rs`): if a procedure calls `let _ = freeze_buf(b);` solely to finalize `b : Buf` without reading `s_0 : !Bytes`, classifying `freeze_buf` as `pure` would allow `DCE-PureGoal` to delete the goal and leak linear `b_0` (failing Stage 5 with `E-LPVM-LINEAR-DROP`).

---

### 4. Static `Oct_≠` Length Seeding, 3-Measure Transfer, and Zero-Cost Bounds Erasure

#### 4.1 `!Bytes` Measure Axiom Seeding & Witness Tracking
In `crates/laminar-verify/src/verifier.rs`:
1. **`seed_reg_axioms`**: Whenever an entry parameter or goal output register `r` has type `!Bytes` (`PlainType::Shared(inner)` with `*inner == PlainType::Resource("Bytes")`), `Oct_≠` seeds the non-negativity axiom `0 <= len(r)`.
2. **`collect_body_measure_uses`**: Calls to `len_bytes`, `get_byte`, and `freeze_buf` register `len` on input `0`, `eq_bytes` registers `len` on inputs `0` and `1`, and `append_bytes` registers `len` on both `b_0` (input `0`) and `s_0` (input `1`), ensuring `collect_entry_witness_targets` includes `len(pkt_0)` in counterexample diagnostics whenever a proof obligation over an input `!Bytes` parameter fails.

#### 4.2 Forward & Backward `Oct_≠` Transfer Equations
Let `ψ ∈ Oct_≠` denote the forward abstract state and `err ∈ Oct_≠` denote a backward failure cube (`specs/003-horn-verification.md` §2.2–§2.3):

1. **Literal Length Seeding (`const_bytes(lit ; s_0 : !Bytes)` with `k = |lit| >= 0`)**:
   ```text
   post♯(const_bytes(lit ; s_0), ψ) :=
     (ψ \ {s_0, len(s_0)}) ⊓ ⟦ len(s_0) <= k ∧ -len(s_0) <= -k ⟧

   pre∃♯(const_bytes(lit ; s_0), err) :=
     ∃s_0, len(s_0). (err ⊓ ⟦ len(s_0) == k ⟧)
   ```
   *(Similarly, `alloc_buf( ; b_0)` seeds `len(b_0) == 0`, while `alloc_buf(seed_0 ; b_0)` seeds `len(b_0) == 1`.)*

2. **3-Measure Octagonal Projection (`append_bytes(b_0 : Buf, s_0 : !Bytes ; b_1 : Buf)`)**:
   Because `RelAtom` in `crates/laminar-core/src/lpvm.rs` encodes 2-variable unit-coefficient inequalities (`±u ± w <= c`), the 3-measure sum `len(b_1) == len(b_0) + len(s_0)` cannot be written as a single `RelAtom`. Instead, `apply_prim_post` and `apply_goal_backward_rel` apply the exact same octagonal projection used for `add_int` (`OctDomain::assign_add_vars` in `crates/laminar-verify/src/octagon.rs`):
   - **Forward (`apply_prim_post`)**: Seed `0 <= len(b_0)` and `0 <= len(s_0)` in `ψ`, read tight unary bounds `L_b <= len(b_0) <= U_b` and `L_s <= len(s_0) <= U_s`, and project onto 2-variable differences via `psi.assign_add_vars("len(b_1)", "len(b_0)", "len(s_0)")`:
     ```text
     L_s <= len(b_1) - len(b_0) <= U_s   ∧   L_b <= len(b_1) - len(s_0) <= U_b
     ```
     - **Case A (Static Literal Slice `len(s_0) == k`)**: `L_s = U_s = k`, so `Oct_≠` derives the **exact relational equality** `len(b_1) - len(b_0) == k` even when `len(b_0)` is completely symbolic!
     - **Case B (Fresh Empty Buffer `len(b_0) == 0`)**: `L_b = U_b = 0`, so `Oct_≠` derives the **exact relational equality** `len(b_1) - len(s_0) == 0` (`len(b_1) == len(s_0)`) even when `s_0 : !Bytes` is an arbitrary dynamic input!
     - **Case C (Both Known: `len(b_0) == m` and `len(s_0) == k`)**: Tight closure derives `len(b_1) == m + k`.
   - **Backward (`apply_goal_backward_rel`)**: If `err` constrains `len(b_1)` to a singleton `[c, c]`, conjoin `len(b_0) + len(s_0) == c` (`err.add_sum_eq("len(b_0)", "len(s_0)", c)`) before intersecting with the forward post-image and existentially projecting `len(b_1)`.

#### 4.3 Zero-Cost Bounds Verification & `DCE-PureGoal` Collapse
Combining `const_bytes` length seeding with Stage 4's 3-phase verification and DCE pipeline (`specs/003-horn-verification.md` §3) yields zero-overhead verified protocol checks:
1. **Constant-Index Header Reads**: For `let hdr = b"LAM\x01"; get_byte(hdr, 3)`, `const_bytes` seeds `len(hdr_0) == 4` and `const_int(3 ; i_0)` seeds `i_0 == 3`. Both preconditions of `get_byte` (`0 <= 3` and `3 < 4`) negate to `⊥` in Stage 4.1, discharging bounds safety statically with zero runtime bounds branches.
2. **Static Length Assertions Collapse to Zero Goals**:
   For `let hdr = b"LAM\x01"; assert len_bytes(hdr) == 4;`:
   - *Stage 4.1 (Verify)*: `const_bytes` gives `len(hdr_0) == 4`, `len_bytes(hdr_0 ; n_0)` gives `n_0 == len(hdr_0) == 4`, discharging `assert_cmp ==(n_0, 4)`.
   - *Stage 4.2 (Assertion Erasure)*: Deletes `assert_cmp ==(n_0, 4)`, leaving `n_0 : Int` with `0` consumers.
   - *Stage 4.3 (Neededness DCE)*: Right-to-left `DCE-PureGoal` sees `n_0 ∉ N` on `len_bytes(hdr_0 ; n_0 : Int)` (`Class = pure`) and deletes `len_bytes`; if `hdr_0` has no other needed consumers, `DCE-PureGoal` then sees `hdr_0 ∉ N` on `const_bytes(b"LAM\x01" ; hdr_0 : !Bytes)` (`Class = pure`) and deletes `const_bytes` as well—erasing the entire compile-time check to **zero runtime instructions**.

---

## Positive Examples

### POS-01: Zero-Copy 4-Byte Magic Header Parser & `DCE-PureGoal` Collapse
- **File (`magic_parser.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  ensures 0 <= result && result <= 255
  proc parse_lam_v1_flags(pkt: !Bytes) -> Int {
    let magic = b"LAM\x01";
    assert len_bytes(magic) == 4;
    if len_bytes(pkt) < 5 {
      0
    } else {
      let m0 = get_byte(magic, 0);
      let p0 = get_byte(pkt, 0);
      let ver = get_byte(pkt, 3);
      if p0 == m0 && ver == get_byte(magic, 3) {
        get_byte(pkt, 4)
      } else {
        0
      }
    }
  }
  ```
- **Stage 4 Verification & DCE Trace**:
  1. `const_bytes(b"LAM\x01" ; magic_0)` seeds `len(magic_0) == 4`; `len_bytes(magic_0 ; n_0)` derives `n_0 == 4`, discharging `assert_cmp ==(n_0, 4)`, `get_byte(magic_0, 0)` (`0 <= 0 < 4`), and `get_byte(magic_0, 3)` (`0 <= 3 < 4`).
  2. Along the `false` branch of `len_bytes(pkt_0 ; plen_0) < 5`, complementary guard `¬(plen_0 < 5) ≡ (plen_0 >= 5)` together with `plen_0 == len(pkt_0)` refines **`len(pkt_0) >= 5`** in place (zero SSI `σ`-nodes), discharging `get_byte(pkt_0, 0)`, `get_byte(pkt_0, 3)`, and `get_byte(pkt_0, 4)` (`0 <= 4 < 5 <= len(pkt_0)`), while `get_byte` postconditions `0 <= v <= 255` discharge `ensures 0 <= result && result <= 255` on every leaf.
  3. After Stage 4.2 erases `assert_cmp ==(n_0, 4)`, Stage 4.3 `DCE-PureGoal` deletes the now-unused `len_bytes(magic_0 ; n_0)` query while retaining `magic_0` for `get_byte(magic_0, 0)` and `get_byte(magic_0, 3)`.
- **CLI Invocation & Output (`laminar run magic_parser.lam --entry parse_lam_v1_flags --arg 'b"LAM\x01\x2a"'`, exit code `0`)**:
  ```text
  OK: parse_lam_v1_flags completed in 11 step(s)
    outputs = [42]
    live_bufs = 0, frozen_bufs = 0, freed_bufs = 0
  ```

### POS-02: Verified 5-Slot Packet Framer (`alloc_buf`, `append_bytes`, `append_int`, `freeze_buf`)
- **File (`frame_packet.lam`)**:
  ```lam
  extern proc alloc_buf() -> Buf;
  extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;

  requires 0 <= tag && tag <= 255
  ensures  len(result) == 5
  proc frame_v1_tag(tag: Int) -> !Bytes {
    let b = alloc_buf();
    append_bytes(~b, b"LAM\x01");
    append_int(~b, tag);
    freeze_buf(b)
  }
  ```
- **Lowered `LPVM_L` & `Oct_≠` Length Derivation (`laminar emit-lpvm frame_packet.lam`, exit code `0`)**:
  ```text
  requires <=(0, tag_0) && <=(tag_0, 255)
  ensures  ==(len(out_0), 5)
  frame_v1_tag(tag_0 : Int ; out_0 : !Bytes) <-
    alloc_buf( ; b_0 : Buf),
    const_bytes(b"LAM\x01" ; bytes_0 : !Bytes),
    append_bytes(b_0, bytes_0 ; b_1 : Buf),
    append_int(b_1, tag_0 ; b_2 : Buf),
    freeze_buf(b_2 ; out_0 : !Bytes).
  ```
  - `alloc_buf( ; b_0)` establishes `len(b_0) == 0`.
  - `const_bytes(b"LAM\x01" ; bytes_0)` establishes `len(bytes_0) == 4`.
  - `append_bytes(b_0, bytes_0 ; b_1)` runs `assign_add_vars("len(b_1)", "len(b_0)", "len(bytes_0)")`, deriving `len(b_1) == 0 + 4 == 4`.
  - `append_int(b_1, tag_0 ; b_2)` establishes `len(b_2) == len(b_1) + 1 == 5`.
  - `freeze_buf(b_2 ; out_0)` transfers `len(out_0) == len(b_2) == 5`, discharging `ensures len(result) == 5`, while Stage 5 confirms exact linear use-count `1` on `b_0`, `b_1`, and `b_2`.
- **CLI Run Output (`laminar run frame_packet.lam --entry frame_v1_tag --arg 127`, exit code `0`)**:
  ```text
  OK: frame_v1_tag completed in 5 step(s)
    outputs = [b"LAM\x01\x7f"]
    live_bufs = 0, frozen_bufs = 1, freed_bufs = 0
  ```

### POS-03: Binary Escape-Sequence Layout (`b"\x89PNG\r\n\x1a\n"`) — `Span` vs. `len == 8`
- **File (`png_sig.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  ensures result == 8
  proc verify_png_signature() -> Int {
    let sig = b"\x89PNG\r\n\x1a\n";
    let first = get_byte(sig, 0);
    let dos_eof = get_byte(sig, 6);
    assert first >= 0;
    assert dos_eof <= 255;
    len_bytes(sig)
  }
  ```
- **Lexical `Span` vs. Semantic Payload Derivation**:
  - On line `6` (`  let sig = b"\x89PNG\r\n\x1a\n";`), leading `b` begins at 1-based Unicode scalar column `start_col = 13` and closing `"` ends immediately before `;` at `end_col = 33` (`end_col - start_col = 20` source `char`s).
  - Escape decoding (§1.2) maps the `20`-char token into `k = 8` unsigned octets:
    `[0x89 (137), 0x50 (80, 'P'), 0x4E (78, 'N'), 0x47 (71, 'G'), 0x0D (13), 0x0A (10), 0x1A (26), 0x0A (10)]`.
  - `const_bytes` seeds `len(sig_0) == 8`, discharging `get_byte(sig, 0)` (`0 < 8`), `get_byte(sig, 6)` (`6 < 8`), both `assert` range obligations (`0 <= v <= 255`), and `ensures result == 8` (`n_0 == len(sig_0) == 8`). After assertion erasure, `DCE-PureGoal` strips both dead `get_byte` calls!

### POS-04: Reactor `OutShare(!Bytes)` Zero-Copy Heartbeat Multicast
- **File (`heartbeat.lam`)**:
  ```lam
  extern proc len_bytes(s: !Bytes) -> Int;

  reactor Broadcaster {
    state  banner : !Bytes = b"IDLE";
    input  tick   : 1;
    output frame  : !Bytes;

    reaction on_tick priority 1 (
      state:    banner : !Bytes / !Bytes,
      triggers: (tick),
      effects:  (frame : OutShare(!Bytes))
    ) -> 1 {
      ~banner := b"PING\r\n";
      set(~frame, banner);
    }
  }

  reactor Sink {
    state bytes_seen : Int = 0;
    input frame      : !Bytes;

    reaction ingest priority 1 (
      state:    bytes_seen : Int / Int,
      triggers: (pkt : frame)
    ) -> 1 {
      ~bytes_seen := bytes_seen + len_bytes(pkt);
    }
  }

  reactor HeartbeatCluster {
    input tick : 1;
    child src  = Broadcaster;
    child s1   = Sink;
    child s2   = Sink;
    connect tick -> src.tick;
    connect src.frame -> s1.frame;
    connect src.frame -> s2.frame;
    invariant s1.bytes_seen - s2.bytes_seen == 0;
  }
  ```
- **Verification & Multicast Semantics (`laminar verify heartbeat.lam`, exit code `0`)**:
  - Because `Unrestricted(!Bytes)` holds, `state banner : !Bytes = b"IDLE";` initializes without linear ownership, `~banner := b"PING\r\n";` drops the previous `!Bytes` handle leak-free, and `src.frame : !Bytes` fans out `1`-to-`2` (`s1.frame` and `s2.frame`) over `OutShare(!Bytes)` with zero copies and zero `live_bufs`.
  - Stage 4 verifies initiation (`0 - 0 == 0`) and consecution of `invariant s1.bytes_seen - s2.bytes_seen == 0;` because both `Sink` instances add the identical `len(pkt)` (`6` when `Present`, `0` when `Absent`) at every superdense tag `(t, m)`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Malformed Byte Literals — Non-ASCII, Bad Hex Escape, and Raw Multiline Newline (`Stage 1`)
- **Invalid Input A (`non_ascii_byte.lam`)**:
  ```lam
  proc greek_magic() -> !Bytes {
    b"λ"
  }
  ```
- **Expected CLI Output A (`laminar check non_ascii_byte.lam`, exit code `1`)**:
  ```text
  FAIL [E-LEX-NON-ASCII-BYTES] non_ascii_byte.lam:2:5
    violation:  Byte literal `b"..."` contains non-ASCII character `λ` (`U+03BB`); `ByteLit` permits only printable 7-bit ASCII (`0x20..=0x7E`) and explicit `\` byte escapes.
    repair:     (1) Encode the UTF-8 octets of `λ` explicitly using hex escapes: `b"\xce\xbb"`; OR (2) replace with 7-bit printable ASCII bytes
    blind_spot: Validates lexical byte-literal syntax and 1-to-1 octet encoding, not downstream protocol schema semantics.
  ```
- **Invalid Input B (`bad_hex_escape.lam`)**:
  ```lam
  proc bad_escape() -> !Bytes {
    b"LAM\x0G"
  }
  ```
- **Expected CLI Output B (`laminar check bad_hex_escape.lam`, exit code `1`)**:
  ```text
  FAIL [E-LEX-INVALID-BYTE-ESCAPE] bad_hex_escape.lam:2:8
    violation:  Invalid byte escape `\x0G` inside `b"..."`: `\x` requires exactly two hexadecimal digits (`[0-9A-Fa-f]`).
    repair:     (1) Replace `\x0G` with a valid two-digit hexadecimal escape `\x00`..`\xff` (e.g., `\x0f`); OR (2) escape a literal backslash as `\\x0G`
    blind_spot: Validates lexical escape well-formedness, not `Oct_≠` slice index bounds (`Stage 4`).
  ```
- **Invalid Input C (`multiline_bytes.lam`)**:
  ```lam
  proc raw_newline() -> !Bytes {
    b"HTTP/1.1
  "
  }
  ```
- **Expected CLI Output C (`laminar check multiline_bytes.lam`, exit code `1`)**:
  ```text
  FAIL [E-LEX-UNTERMINATED-BYTES] multiline_bytes.lam:2:3
    violation:  Unterminated byte literal `b"HTTP/1.1` before line break; raw newlines inside `b"..."` are forbidden so `LF`/`CRLF` normalization cannot alter wire payload lengths.
    repair:     (1) Close the literal with `"` on line 2 and encode the line break explicitly via `\n` or `\r\n` (e.g., `b"HTTP/1.1\r\n"`)
    blind_spot: Rejects raw line breaks and missing closing quotes at lex time, not protocol framing invariants.
  ```

### NEG-02: Off-by-One Constant Index on `b"LAM\x01"` (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input (`hdr_off_by_one.lam`)**:
  ```lam
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  proc read_past_magic() -> Int {
    let hdr = b"LAM\x01";
    get_byte(hdr, 4)
  }
  ```
- **Backward Failure Trace**: `const_bytes(b"LAM\x01" ; hdr_0)` seeds `len(hdr_0) == 4`. `get_byte(hdr_0, 4 ; out_0)` requires `0 <= 4 ∧ 4 < len(hdr_0)`. Negating the second conjunct (`len(hdr_0) <= 4`) meets `len(hdr_0) == 4` without reducing to `⊥` (entry witness `()`).
- **Expected CLI Output (`laminar verify hdr_off_by_one.lam`, exit code `1`)**:
  ```text
  FAIL [E-VERIFY-PRECOND-UNMET] hdr_off_by_one.lam:3:1
    violation:  Primitive `get_byte(hdr_0, 4 ; out_0 : Int)` violates precondition `4 < len(hdr_0)` under entry witness `()`.
    repair:     (1) Restrict the byte index into `0..=3` (since `len(b"LAM\x01") == 4`); OR (2) guard `get_byte` behind a `switch_cmp` check establishing `idx < len(hdr_0)`
    blind_spot: Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`.
  ```

### NEG-03: Mutating Immutable `!Bytes` via `Buf / Buf` Flow Lens (`E-FLOW-TYPE-MISMATCH`)
- **Invalid Input (`mutate_bytes.lam`)**:
  ```lam
  extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;

  proc overwrite_literal() -> !Bytes {
    let hdr = b"LAM\x01";
    set_buf(~hdr, 0, 88);
    hdr
  }
  ```
- **Expected CLI Output (`laminar check mutate_bytes.lam`, exit code `1`)**:
  ```text
  FAIL [E-FLOW-TYPE-MISMATCH] mutate_bytes.lam:5:11
    violation:  Argument 1 (`~hdr`) of `set_buf` expects flow lens `Buf / Buf`, but `hdr` has immutable unrestricted type `!Bytes` (`!Bytes / !Bytes`).
    repair:     (1) Copy `hdr` into a fresh linear `Buf` before mutating (`let b = alloc_buf(); append_bytes(~b, hdr); set_buf(~b, 0, 88); freeze_buf(b)`); OR (2) pass a mutable `Buf` variable to `set_buf`
    blind_spot: Enforces linear `Buf` vs. immutable `!Bytes` type separation in Stage 2, not `Oct_≠` index bounds (`Stage 4`).
  ```

### NEG-04: Unchecked Dynamic Slice Index Without `idx < len(pkt)` Guard (`E-VERIFY-PRECOND-UNMET`)
- **Invalid Input (`unchecked_pkt_idx.lam`)**:
  ```lam
  extern proc get_byte(s: !Bytes, idx: Int) -> Int;

  requires 0 <= idx
  proc read_dynamic_octet(pkt: !Bytes, idx: Int) -> Int {
    get_byte(pkt, idx)
  }
  ```
- **Backward Failure Trace**: Entry `ψ_0` seeds `0 <= idx_0` (from `requires`) and `0 <= len(pkt_0)` (from `seed_reg_axioms` on `!Bytes`). Negating `get_byte` precondition `idx_0 < len(pkt_0)` (`len(pkt_0) - idx_0 <= 0`) conjoined with `ψ_0` (`0 <= idx_0 ∧ 0 <= len(pkt_0)`) is satisfiable at `0 <= len(pkt_0) <= idx_0`, extracting minimal-magnitude witness **`idx_0 = 0, len(pkt_0) = 0`**.
- **Expected CLI Output (`laminar verify unchecked_pkt_idx.lam --diagnostics=json`, exit code `1`)**:
  ```json
  {"code":"E-VERIFY-PRECOND-UNMET","location":{"file":"unchecked_pkt_idx.lam","start_line":4,"start_col":1,"end_line":6,"end_col":2},"violation":"Primitive `get_byte(pkt_0, idx_0 ; out_0 : Int)` violates precondition `idx_0 < len(pkt_0)` under entry witness `idx_0 = 0, len(pkt_0) = 0`.","repair":["Strengthen `read_dynamic_octet`'s contract with `requires idx_0 < len(pkt_0)`","guard `get_byte` behind a `switch_cmp` check establishing `idx_0 < len(pkt_0)`"],"blind_spot":"Verifies structural bounds (`len`, `depth`) and octagonal arithmetic over `ℤ`."}
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-006-1 (Element-Level Constant Content Axioms vs. Length-Only `Oct_≠` Abstraction)**:
  `const_bytes(b"LAM\x01" ; s_0)` seeds exact length `len(s_0) == 4` and `get_byte` ensures `0 <= v_0 <= 255`, but `Oct_≠` intentionally does **not** allocate $k$ per-element dimensions `byte_at(s_0, 0) == 76, ..., byte_at(s_0, k - 1) == 1` (which would blow up DBM closure $O(|V|^3)$ on large protocol tables). If constant-folding `get_byte(b"LAM\x01", 0)` to `76` is needed for dependent tag dispatch, a lightweight local constant-propagation rule on `get_byte(const_bytes, IntLit(i))` can refine `v_0 == lit[i]` without adding general array-element dimensions to `Oct_≠`.
- **Open Question OQ-006-2 (UTF-8 Validated `!Str` Type vs. Raw Octet `!Bytes`)**:
  `b"..." : !Bytes` models arbitrary binary wire payloads (`0x00..=0xFF`, including invalid UTF-8 sequences such as `b"\x89PNG"` or `b"\xff\xfe"`). Keeping unprefixed `"..."` unallocated in value position preserves clean design space for a distinct UTF-8-validated text type `!Str` (`"hello, λ" : !Str`) with UTF-8 code-unit `byte_len(s)` vs. scalar invariants when human-text processing is introduced.
- **Open Question OQ-006-3 (Zero-Copy Sub-Slicing `slice_bytes(s, off, n)`)**:
  Protocol parsers that forward a payload body downstream after stripping a fixed header will benefit from a zero-copy sub-slice primitive `slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes` (`requires 0 <= off && 0 <= n && off + n <= len(s)`, `ensures len(result) == n`). Because `off + n <= len(s)` involves three dimensions, callers in `Oct_≠` express the bound via an intermediate sum `let end = off + n; if end <= len_bytes(s) { ... }`, reducing the precondition to 2-variable `end <= len(s)`.
- **Open Question OQ-006-4 (Branch Length Refinement on `eq_bytes(a, b)`)**:
  `eq_bytes(a_0, b_0 ; eq_0)` currently guarantees `0 <= eq_0 <= 1`. On the `true` branch of `if eq_bytes(a, b)` (`switch_cmp ==(eq_0, 1)`), byte-slice equality mathematically implies `len(a_0) == len(b_0)`; a targeted guard-refinement hook recording `eq_bytes` witnesses can propagate `len(a_0) == len(b_0)` onto `on_true` if needed by length-coupled parsers.
- **Blind Spots**:
  1. **Payload Content Erasure**: Static verification proves slice lengths (`len(s) == k`), buffer growth (`len(b_1) == len(b_0) + len(s_0)`), and in-bounds octet reads (`0 <= idx < len(s)`), **not** cryptographic checksums, wire endianness, or element-value equality (`get_byte(b"A", 0) == 65` is over-approximated to `0 <= result <= 255`).
  2. **`Buf` Word Width vs. `!Bytes` Octet Masking**: In the reference `LPVM_L` interpreter (`crates/laminar-lpvm/src/eval.rs`), `Buf` stores 64-bit `i64` words (`append_int`) while `get_byte` reads unsigned low octets (`word & 0xFF ∈ 0..=255`); multi-byte integer serialization (`append_u16_be`, `append_u32_be`) requires dedicated endian-explicit primitives rather than single-slot `append_int`.
  3. **`laminar check` Skips Stage 4 (`Oct_≠`)**: Running `laminar check` validates `ByteLit` lexical escapes (`Stage 1`), `!Bytes` vs. `Buf` flow typing (`Stage 2`), and `LPVM_L` type/arity well-formedness (`Stage 5`), **but** out-of-bounds `get_byte(b"LAM\x01", 4)` errors (`NEG-02`, `NEG-04`) are caught only by `laminar verify`, `laminar emit-lpvm`, and `laminar run`.
