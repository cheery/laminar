# Specification 019: Stage-1 Monomorphized Generic `struct`/`enum` ADTs & Linear-Enum Dead Payload Preservation

## Purpose

Horizon 6 (`specs/015-surface-adts.md`, `C-041` / `C-044` / `C-047`) delivered Stage-1 named monomorphic `struct` and `enum` algebraic data types elaborated onto Laminar's existing unboxed `Tensor` (`*`) and 4-case unit-erased `Sum` (`+`) IR with zero kernel growth. Two concrete engineering gaps recorded in `specs/015-surface-adts.md` remain open (`docs/roadmap.md` Bridge 4):

1. **Monomorphic Container Boilerplate (`OQ-015-1`)**: Without parametric `struct`/`enum` definitions (`Pair(A, B)`, `Option(T)`, `Result(T, E)`), systems libraries must duplicate layout-identical wrappers for every payload combination (`IntBufPair`, `HeaderResult`, `BufResult`, `OptHeader`), fracturing reuse across multi-file packages (`specs/005-module-imports.md`).
2. **Spurious Stage-5 `E-LPVM-LINEAR-DROP` on Linear-Enum Dead Unrestricted Arms (`OQ-015-5` / `BUG-012`)**: In `crates/laminar-verify/src/dce.rs:1435`, Stage-4 dead-code elimination retains `LpvmGoal::UnpackInl` / `LpvmGoal::UnpackInr` only when `out` is `None` (unit arm) or `live.contains(&o.name) || o.ty.is_linear()`, ignoring whether `sum_in` itself has a linear `PlainType`. The moment a program performs an owned `match` over a linear enum such as `Result(Buf, Int)` (`Buf ⊕ Int`) and ignores an unrestricted error code (`Result::Err(_) => 0`), Stage-4 DCE deletes `unpack_inr(r_1 ; err_0 : Int)`—eliminating the sole linear consumer of `r_1` along the `Err` branch and triggering a spurious Stage-5 `E-LPVM-LINEAR-DROP` under `laminar verify`.

This specification (card `C-050`, following `DEC-004`, `DEC-007`, and `DEC-008`) resolves both gaps cleanly while preserving Laminar's zero-GC, zero-refcount, zero-kernel-bloat architecture:

1. **Unambiguous `O(n)` Non-Backtracking Surface Grammar** for parametric `struct`/`enum` declarations and instantiations (`Pair(Int, !Bytes) { ... }`, `Result(Buf, Int)::Ok(b)`), uniform with `.lam`'s existing `List(T)` / `Zip(T)` / `Maybe(T)` `(...)` type-application convention, with zero `<` comparison ambiguity and an `O(1)` precomputed balanced-parenthesis dispatch table in `crates/laminar-syntax/src/parser.rs`.
2. **Exact Type-Parameter Validation, Arity Checking & Monomorphization Termination**: Four collision-free `E-ADT-*` diagnostics (`E-ADT-DUPLICATE-TYPE-PARAM`, `E-ADT-TYPE-ARITY-MISMATCH`, `E-ADT-UNBOUND-TYPE-PARAM`, `E-ADT-MONO-DEPTH`), template-graph acyclicity (`G_adt` rejecting direct, mutual, container, and polymorphic recursion via `E-ADT-RECURSIVE-TYPE`), and static compile-time expansion caps (`MAX_MONO_DEPTH`, `MAX_MONO_INSTANCES`, `MAX_MONO_LAYOUT_NODES`) defeating exponential acyclic DAG blowup.
3. **Deterministic Stage-1 Monomorphization with Zero Kernel Growth for Generic ADTs**: Memoized canonical `MonoKey` instantiation directly onto `specs/015-surface-adts.md`'s existing monomorphic `StructLayout`/`EnumLayout`, compositional per-instantiation `Unrestricted(ADT(T_1, ..., T_k))` and `!`-peeling, unit-erased type-argument safety (`Box(1)`, `Pair(1, Buf)`, `Option(1)`), multi-file `import "..." exposing (Result)` visibility with `slug(stem)__name` linking, and nominal `extern proc` α-equivalence—requiring **zero changes** to `crates/laminar-flow/`, `crates/laminar-reactor/`, `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/`, or `crates/laminar-codegen/` for generic ADTs (`C-051` stays strictly inside `crates/laminar-syntax/`).
4. **Exact Stage-4 DCE Linear-Sum Preservation Rule (`DCE-LinSumUnpack`, `BUG-012`)**: Formal soundness proof and Phase-2A / Phase-2B aligned retention predicate in `crates/laminar-verify/src/dce.rs` (`C-052`) retaining `UnpackInl`/`UnpackInr` whenever `sum_in` has linear `PlainType` while keeping full dead-branch elimination on unrestricted sums and zero-warning ISO C99 lowering via `crates/laminar-codegen/src/emit.rs:962-967`.
5. **Worked `POS-01`..`POS-04` and `NEG-01`..`NEG-04` Repair Diagnostics** verified against live `.lam` syntax and exact CLI text/JSON output formats.

---

## Formalism & Design

### 1. Zero-Kernel-Growth Architecture & Card Ownership Split

Generic ADT monomorphization executes entirely inside **Stage 1 (`crates/laminar-syntax/`)**, erasing every concrete instantiation onto monomorphic `Tensor`/`Sum` `PlainType`s before `ProgramUnit` leaves Stage 1. The orthogonal `OQ-015-5` (`BUG-012`) linear-sum DCE fix lives strictly inside **Stage 4 (`crates/laminar-verify/src/dce.rs`)**:

```text
  .lam UTF-8 source(s) (single file or G_mod package)
         │
         ▼
  [Stage 1a: Lex & O(n) Parse]           crates/laminar-syntax/src/{lexer,parser,surface}.rs
         │  • ZERO new keywords or lexical tokens
         │  • Parametric `struct Name(A, B) { ... }` & `enum Name(T, E) { ... }`
         │  • Multi-arg `AtomType`: `Ident(T1, ..., Tk)` (`NamedApp { name, args }`)
         │  • Precomputed `matching_rparen` table -> O(1) dispatch for `Pair(A, B) { ... }`
         │    and `Result(T, E)::Ok(v)` vs. `call(args)`
         ▼
  [Stage 1b: G_mod Visibility & Link]    crates/laminar-syntax/src/loader.rs
         │  • Generic `struct`/`enum` stay in `TopDeclKind::{Struct, Enum}` & `Exports(v)`
         │  • `ModuleResolver` threads `active_type_params` inside ADT decl bodies
         │  • Canonicalizes `canon(u, Result) = slug(stem)__Result` across modules
         │  • Nominal `extern proc` α-equivalence on instantiated generic ADTs
         ▼
  [Stage 1c: Validate, Monomorphize & Erase]   crates/laminar-syntax/src/adt.rs
         │  • Validates duplicate/reserved/unbound type params & type-arg arities
         │  • 3-color DFS on template graph `G_adt` rejects direct, mutual, container &
         │    polymorphic recursion (`E-ADT-RECURSIVE-TYPE`)
         │  • Demand-driven memoized monomorphization (`BTreeMap<MonoKey, AdtLayout>`)
         │    with static caps (`MAX_MONO_DEPTH`, `MAX_MONO_INSTANCES`, `MAX_MONO_LAYOUT_NODES`)
         │  • Reuses `specs/015` `pack_fields_ty`, `!`-peeling, `CaseSum`/`CaseSumLens`
         ▼
  [Stages 2, 3, 5, 6: 100% UNCHANGED KERNEL]
         • `crates/laminar-flow/`     (λ_F⁰ bidirectional flow check + LPVM_L lowering)
         • `crates/laminar-reactor/`  (γ_N causality, OutLin/OutShare, step_tag)
         • `crates/laminar-lpvm/`     (Stage-5 TV-1..TV-4 linear single-consumer kernel & eval)
         • `crates/laminar-codegen/`  (Unboxed C99 Tensor/4-case Sum, `(void)` unused locals)
         │
  [Stage 4: Targeted BUG-012 Fix ONLY]   crates/laminar-verify/src/dce.rs  (owned by C-052)
         • `DCE-LinSumUnpack`: retain `UnpackInl`/`UnpackInr` iff `sum_in` is linear OR `out` live
```

#### Explicit Horizon-7 Card Ownership Split (`BOARD.md`, `DEC-007`)

| Card | Effort | Owned Footprint | Responsibility |
| :--- | :--- | :--- | :--- |
| **`C-050`** | `deep` | `specs/019-generic-adts.md` | Formal specification of Stage-1 monomorphized generic ADTs (`OQ-015-1`) and Stage-4 `DCE-LinSumUnpack` (`OQ-015-5` / `BUG-012`). |
| **`C-051`** | `standard` | `crates/laminar-syntax/` | Implements Stage-1 generic ADT parser, `surface.rs` AST, `loader.rs` generic resolution & `extern proc` α-equivalence, and `adt.rs` validation/monomorphization/erasure with **zero edits** to `laminar-lpvm` or `laminar-verify`. |
| **`C-052`** | `standard` | `BUGS.md`, `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-pipeline/` | Registers `BUG-012` in `BUGS.md` before fixing (`DEC-005`), implements `DCE-LinSumUnpack` in `crates/laminar-verify/src/dce.rs` with unit & pipeline regression tests (alongside `C-049`'s bitwise builtins and OS drivers). |
| **`C-055`** | `light` | `examples/`, `benchmarks/`, `crates/laminar-cli/` | Wires end-to-end Horizon-7 generic-ADT showcase examples and CLI/C99 differential verification. |

---

### 2. Zero-Ambiguity Surface Grammar & `O(n)` Non-Backtracking Dispatch (`crates/laminar-syntax/src/parser.rs`)

#### 2.1 Lexical Stability (`crates/laminar-syntax/src/lexer.rs`)

This specification adds **zero new keywords** and **zero new lexical tokens** to `crates/laminar-syntax/src/lexer.rs`.

- All type-parameter delimiters (`(`, `,`, `)`), qualified variant paths (`::`), record braces (`{`, `}`), and rest patterns (`..`) already exist in `TokenKind` (`crates/laminar-syntax/src/lexer.rs:228-278`).
- Because `Keyword::from_ident` (`crates/laminar-syntax/src/lexer.rs:91-156`) is strictly case-sensitive, idiomatic capitalized container and variant identifiers `Pair`, `Option`, `Result`, `Ok`, `Err`, `Some`, and `None` all lex unambiguously as `TokenKind::Ident(...)`, completely disjoint from lowercase reserved keywords `result`, `some`, and `none` (and built-in `Maybe`).

#### 2.2 Parametric `struct` / `enum` Declarations & Multi-Argument `AtomType`

`StructDecl`, `EnumDecl`, and `AtomType` in `specs/015-surface-adts.md` §2.2 and `crates/laminar-syntax/src/parser.rs:391-470, 827-892` extend as follows:

```ebnf
StructDecl      ::= "struct" Ident TypeParamList? "{" FieldDeclList? "}"
EnumDecl        ::= "enum"   Ident TypeParamList? "{" VariantList? "}"

TypeParamList   ::= "(" Ident ( "," Ident )* ","? ")"          // >= 1 type parameter
TypeArgList     ::= PlainType ( "," PlainType )* ","?          // >= 1 plain type argument

AtomType        ::= "1" | "0" | "Int" | "Bool"
                  | "Maybe" "(" PlainType ")"
                  | "Fn" "(" FnParamSpec "," RetType ")"
                  | Ident ( "(" TypeArgList ")" )?             // bare type or generic/resource app
                  | "(" PlainType ")"
```

- **Why `(...)` Instead of `<...>`**: `.lam` already uses `(...)` for built-in parameterized types (`Maybe(T)`, `List(T)`, `Zip(T)`, `ZipNth(T)`, `Fn(A, B)`). Reusing `(...)` preserves syntactic uniformity and completely eliminates C++/Rust `<` comparison operator ambiguity (`Pair(Int, Int) { a: 1, b: 2 }.a < 5` requires zero turbofish `::<...>` syntax).
- **Non-Empty `TypeParamList` and `TypeArgList`**: Writing `struct EmptyParams() {}` or `Pair()` in type position fails at parse time with `E-PARSE-UNEXPECTED-TOKEN` (suggesting omitting `()` for a monomorphic ADT or supplying at least one type parameter/argument).
- **No Flow Slashes or Curried Arrows Inside `TypeArgList`**: Just as `crates/laminar-syntax/src/parser.rs:873-885` already forbids `List(Buf / Buf)`, every element of `TypeArgList` parses `PlainType` followed by an explicit check rejecting `/` (`E-PARSE-UNEXPECTED-TOKEN`, directing the author to place `/` at parameter/return boundaries `Pair(Buf, Int) / Pair(Buf, Int)`) and `->` (`E-PARSE-CURRIED-FN`, `T01`).
- **No Generic Procedures**: Procedure declarations remain monomorphic (`proc name(params) -> Ret { ... }`); generic procedures are deferred to `OQ-019-1`.

#### 2.3 Expressions, Construction, `let` Destructuring & `match` Patterns

```ebnf
// Statements (`parse_block_items` & expression-level `let ... in ...`):
Stmt            ::= "let" "(" BindIdent "," BindIdent ")" "=" ( LensRef | Expr ) StmtSep
                  | "let" Ident ( "(" TypeArgList ")" )? "{" FieldPatList? "}"
                        "=" ( LensRef | Expr ) StmtSep
                  | "let" BindIdent "=" Expr StmtSep
                  | "assert" AddExpr CmpOp AddExpr ";"
                  | "assert_cmp" CmpOp "(" Expr "," Expr ")" ";"
                  | Expr ";"?

// Primary expressions (`parse_primary_expr`):
PrimaryExpr     ::= ... existing specs/004, specs/006 & specs/015 alternatives ...
                  | MatchExpr
                  | Ident ( "(" TypeArgList ")" )? "::" Ident VariantInitSuffix?
                  | Ident ( "(" TypeArgList ")" )? "{" FieldInitList? "}"   // iff allow_struct_lit
                  | Ident "(" CallArgList? ")"                               // proc call / closure apply
                  | Ident                                                    // variable

// Match patterns (`parse_match_pat`):
MatchPat        ::= "_"
                  | Ident ( "(" TypeArgList ")" )? "::" Ident MatchPatPayload?
```

- **Explicit Type Arguments at Construction Sites**: Constructing a generic `struct` or `enum` with $k \ge 1$ type parameters **requires** explicit type arguments: `Pair(Int, !Bytes) { first: 1, second: b"ok" }`, `Option(Buf)::None`, `Result(Buf, Int)::Ok(b)`. Omitting type arguments at a construction site (`Pair { first: 1, second: 2 }` or `Result::Ok(b)` in expression position) fails cleanly in Stage 1c with **`E-ADT-TYPE-ARITY-MISMATCH`** (matching `.lam`'s explicit `none[T]` / `inl[RightType]` local bottom-up synthesis design, without Hindley–Milner unification).
- **Optional Type Arguments at Elimination Sites (`let` & `match`)**: In `let S { ... } = scrut;` and `match scrut { E::V(...) => ... }`, the scrutinee's concrete instantiated nominal type is already known. Therefore:
  - **Omitted** (`let Pair { first, second } = p;`, `Result::Ok(b) => ...`): Stage 1c inherits the scrutinee's concrete type arguments automatically (matching ergonomic monomorphic syntax!).
  - **Explicit** (`let Pair(Int, Buf) { first, second } = p;`, `Result(Buf, Int)::Ok(b) => ...`): Stage 1c validates the supplied type-argument arity (`E-ADT-TYPE-ARITY-MISMATCH`) and checks exact nominal equality against the scrutinee's instantiated type (`E-ADT-TYPE-MISMATCH`).
- **Field Projections (`.field` & `~u.field`)**: Unchanged! Because `p` already carries its concrete nominal type `Pair(Int, Buf)`, both `p.second` and `~p.second` / `~p.first` synthesize the substituted field type directly without any extra syntax.

#### 2.4 Proof of Strict `O(n)` Non-Backtracking Disjointness (`crates/laminar-syntax/src/parser.rs`)

Every extension point in `crates/laminar-syntax/src/parser.rs` decides deterministically in $O(1)$ per decision with **zero AST backtracking**:

1. **Top-Level `StructDecl` & `EnumDecl`** (`parser.rs:391-470`): After consuming `struct`/`enum` and `Ident`, `peek == "("` dispatches to `parse_type_param_list`, `peek == "{"` proceeds directly to fields/variants. Strict `LL(1)`.
2. **Type Position `AtomType`** (`parser.rs:869-891`): After consuming `Ident`, `peek == "("` dispatches to `parse_type_arg_list` (looping on `,` until `)`), otherwise bare `SurfaceType::named`. Strict `LL(1)`.
3. **`let` Struct Destructuring** (`parser.rs:1461` & `1977`): After consuming `let`:
   - `peek == "("` $\Rightarrow$ tuple destructuring `let (a, b) = ...`.
   - `peek_is_ident_or_proj() && peek_next() ∈ {"{", "("}` $\Rightarrow$ struct destructuring: parse `struct_name`, optionally parse `(TypeArgList)` if `peek == "("`, then expect `{`.
   - Otherwise $\Rightarrow$ `let x = ...`.
   Because no valid `.lam` `let` statement ever writes `let ident(expr) = ...`, `peek_next() == "("` is 100% disjoint from all other `let` forms. Strict 2-token bounded lookahead.
4. **`match` Arm Patterns** (`parser.rs:2393-2441`): After consuming `enum_name` (when `peek != "_"`), `peek == "("` parses `(TypeArgList)` before expecting `"::"`; `peek == "::"` leaves `type_args = vec![]`. Strict `LL(1)`.
5. **`PrimaryExpr` Leading `Ident "("` Disambiguation via Precomputed `matching_rparen` Table** (`parser.rs:2091-2154`):
   In `Parser::new(source, tokens)`, execute a single $O(n)$ linear pass over `tokens` using a `Vec<usize>` stack to compute `matching_rparen: Vec<Option<usize>>` mapping every `TokenKind::LParen` token index `i` to its matching `TokenKind::RParen` index `j` (`None` if unclosed). Define the $O(1)$ helper:
   ```text
   peek_after_balanced_parens(pos) :=
     matching_rparen[pos].and_then(|rp| tokens.get(rp + 1)).map(|t| &t.kind)
   ```
   After consuming `Ident(name)` in `parse_primary_expr`:
   - If `peek == "::"` $\Rightarrow$ monomorphic (or unannotated-error) enum constructor `Ident::Variant...`.
   - Else if `allow_struct_lit && peek == "{"` $\Rightarrow$ monomorphic (or unannotated-error) struct literal `Ident { ... }`.
   - Else if `peek == "("`: let `after = peek_after_balanced_parens(self.pos)`:
     - **`after == Some(ColonColon)`** $\Rightarrow$ **generic enum constructor** `Ident(TypeArgList)::Variant...` (valid regardless of `allow_struct_lit`; `VariantInitSuffix` still respects `allow_struct_lit` for struct-style variants `E(T)::V { ... }`).
     - **`allow_struct_lit && after == Some(LBrace)`** $\Rightarrow$ **generic struct literal** `Ident(TypeArgList) { FieldInitList? }`.
     - **Otherwise** $\Rightarrow$ **procedure call or closure application** `Ident(CallArgList?)`.
   - Else $\Rightarrow$ variable `SurfaceExpr::var(name)`.

   **Disjointness Proof across All Contexts**:
   - *Can a valid procedure/closure call `f(...)` ever be immediately followed by `::`?* **No.** `ColonColon` only separates an enum type from its variant name; it is never a binary or postfix expression operator.
   - *Can a valid procedure/closure call `f(...)` ever be immediately followed by `{` when `allow_struct_lit == true`?* **No.** Every construct where `{` follows an expression (`if cond { ... }`, `case scrut { ... }`, `match scrut { ... }`, `lens (v: T) <- get_expr { ... }`) parses that expression with `allow_struct_lit == false` (`parser.rs:1600-1605, 2247, 2272, 2360, 2627`), so `if is_valid(x) { ... }` always dispatches to a call! Inside blocks, non-braced expressions (including `Call`) require `;` before a subsequent `{ ... }` block (`parser.rs:1536-1555`), so `foo(x) { ... }` is never a valid call-followed-by-block.
   - *Nested calls & blocks inside arguments*: In `foo({ let a = 1; a })`, `{` occurs *inside* the balanced `(...)`, so `after` is the token *after* the outer `)`, never `{`. In `Pair(Pair(Int, Int), Fn((Int, Bool), Int)) { ... }`, `matching_rparen` jumps directly to the outermost `)` in $O(1)$ and sees `{`.
   - *Comparisons (`<`, `>`)*: In `Pair(Int, Int) { a: 1, b: 2 }.a < 5`, `after` is `{` (struct literal), `.a` parses in `parse_postfix_expr`, and `< 5` parses in `parse_cmp_expr`. In `f(x) < 5`, `after` is `<` (call). Zero ambiguity.
   - *Unclosed `(`*: `matching_rparen[pos]` is `None`, falling cleanly into call parsing which reports `E-PARSE-UNEXPECTED-TOKEN` expecting `)`.
   - *Complexity*: Because `matching_rparen` is precomputed once in $O(n)$ and queried in $O(1)$, total parse time remains strictly **$O(n)$** even on deeply nested `f(f(f(...)))`.

#### 2.5 Surface AST Extensions (`crates/laminar-syntax/src/surface.rs`)

Minimal additive fields in `crates/laminar-syntax/src/surface.rs`:

- `SurfaceTypeKind::NamedApp { name: String, args: Vec<SurfaceType> }` (generalizing `arg: Box<SurfaceType>` to `args: Vec<SurfaceType>`).
- `SurfaceStructDecl`: add `pub type_params: Vec<(String, Span)>`.
- `SurfaceEnumDecl`: add `pub type_params: Vec<(String, Span)>`.
- `SurfaceExprKind::StructLit`, `SurfaceExprKind::EnumLit`, `SurfaceExprKind::LetStruct`, and `SurfaceMatchPatKind::Variant`: add `type_args: Vec<SurfaceType>` (empty `vec![]` for monomorphic ADTs or omitted pattern annotations).

---

### 3. Type-Parameter Validation, Arity Checking & Monomorphization Termination

#### 3.1 Type-Parameter Declaration, Reservation & Scoping Rules

For every `struct S(P_1, ..., P_k) { ... }` or `enum E(P_1, ..., P_k) { ... }` ($k \ge 0$):

1. **Duplicate Type Parameters (`E-ADT-DUPLICATE-TYPE-PARAM`)**: All identifiers $P_1, \dots, P_k$ must be pairwise distinct. Any repeated parameter $P_j = P_i$ ($i < j$) emits **`E-ADT-DUPLICATE-TYPE-PARAM`** pointing to $P_j$'s span and referencing $P_i$'s first declaration span.
2. **Reserved Type-Parameter Names (`E-ADT-RESERVED-TYPE-NAME`)**: Declaring any $P_i \in \mathcal{B}_{\text{res}} = \{ \texttt{Buf}, \texttt{Bytes}, \texttt{Handle}, \texttt{OpenHandle}, \texttt{ClosedReceipt}, \texttt{List}, \texttt{Zip}, \texttt{ZipNth}, \texttt{Fn} \}$ (`specs/015-surface-adts.md` §3.1) emits **`E-ADT-RESERVED-TYPE-NAME`**. (Keywords `Int`, `Bool`, `Maybe` are rejected at parse time by `expect_ident` -> `E-PARSE-UNEXPECTED-TOKEN`.)
3. **Lexical Scope & Shadowing**: Inside the field types of `struct S(P_1, ..., P_k)` and the variant payload types of `enum E(P_1, ..., P_k)`, the set $\Theta = \{P_1, \dots, P_k\}$ is lexically bound and **shadows** any top-level declaration of the same name in `Env_top(u)`. Type parameters never leak outside their declaring `struct`/`enum`.
4. **Unbound Type Parameters (`E-ADT-UNBOUND-TYPE-PARAM`)**: Inside a parameterized ADT declaration ($k \ge 1$), any bare `SurfaceTypeKind::Named(X)` occurring in a field or variant payload type where:
   - $X \notin \Theta$,
   - $X \notin \mathcal{B}_{\text{res}}$,
   - $X \notin \text{Env}_{\text{top}}(u)$, and
   - $X$ is not exported as a `struct`/`enum` by another module in `G_mod`
   emits **`E-ADT-UNBOUND-TYPE-PARAM`** (proposing either adding `X` to the type parameter list or declaring/importing concrete type `X`).
   *(When $k = 0$, or inside `proc`/`extern proc`/`reactor`, or when $X$ is a non-ADT top-level symbol or exported by another module in `G_mod`, Stage 1 continues to emit `E-ADT-UNKNOWN-TYPE`, preserving 100% backwards compatibility with `specs/015-surface-adts.md` and `crates/laminar-syntax/tests/adt_surface.rs:707-728`.)*
5. **Strict Kind-`*` Type Parameters**: Type parameters range strictly over concrete `PlainType`s (never type constructors; higher-kinded types are deferred to `OQ-019-3`). Applying type arguments to a bound type parameter `P_i(Int)` inside a declaration body emits **`E-ADT-TYPE-ARITY-MISMATCH`**.

#### 3.2 Type-Argument Arity Checking (`E-ADT-TYPE-ARITY-MISMATCH`)

Every type reference, struct/enum constructor, and explicit pattern type-argument list validates type-constructor arity deterministically before monomorphization:

| Target Kind | Expected Arity | Applied With | Diagnostic Emitted |
| :--- | :---: | :---: | :--- |
| Declared `struct S(P_1..P_k)` / `enum E(P_1..P_k)` ($k \ge 0$) in type or constructor position | $k$ | $m \neq k$ (including $k=0, m \ge 1$ or $k \ge 1, m = 0$) | **`E-ADT-TYPE-ARITY-MISMATCH`** |
| Declared `struct S(P_1..P_k)` / `enum E(P_1..P_k)` in `let`/`match` pattern with explicit `(T_1..T_m)` | $k$ | $m \neq k$ ($m \ge 1$) | **`E-ADT-TYPE-ARITY-MISMATCH`** |
| Declared `struct S(P_1..P_k)` / `enum E(P_1..P_k)` in `let`/`match` pattern with omitted args ($m = 0$) | inferred | $0$ | Valid (inherits scrutinee type args) |
| Built-in `List`, `Zip`, `ZipNth` with `(...)` | $1$ | $m \ge 2$ (`List(Int, Bool)`) | **`E-ADT-TYPE-ARITY-MISMATCH`** |
| Built-in `Buf`, `Bytes`, `Handle`, `OpenHandle`, `ClosedReceipt` with `(...)` | $0$ | $m \ge 1$ (`Buf(Int)`) | **`E-ADT-TYPE-ARITY-MISMATCH`** |
| Bound type parameter $P_i \in \Theta$ applied to `(...)` | $0$ (kind `*`) | $m \ge 1$ (`T(Int)`) | **`E-ADT-TYPE-ARITY-MISMATCH`** |
| Undeclared/unimported name `Ghost` / `Ghost(Int)`, bare built-in `List`/`Fn`, or wrong kind (`struct` used as `enum`, `proc` used as type) | N/A | any | **`E-ADT-UNKNOWN-TYPE`** |

- **Supersession Note for `C-051`**: In Horizon 6 (`specs/015-surface-adts.md` §2.2), applying type arguments to a declared 0-parameter struct (`struct Pair { a: Int }` used as `Pair(Int)`) emitted the temporary `OQ-015-1` placeholder `E-ADT-UNKNOWN-TYPE` (`crates/laminar-syntax/tests/adt_surface.rs:712-717`). Under this specification, `Pair` is a declared 0-parameter `struct`, so `Pair(Int)` emits the exact **`E-ADT-TYPE-ARITY-MISMATCH`** (`expected 0 type arguments, found 1`); `C-051` updates that single Horizon-6 placeholder assertion in `crates/laminar-syntax/tests/adt_surface.rs` while keeping `Ghost`, bare `List`, and `S::A` on `E-ADT-UNKNOWN-TYPE`.
- **Distinct from `E-ADT-ARITY-MISMATCH`**: `E-ADT-ARITY-MISMATCH` (`specs/015-surface-adts.md` §6) remains dedicated to *value/pattern payload* count mismatches on tuple variants (`PairMsg::Two(only_one)`), whereas `E-ADT-TYPE-ARITY-MISMATCH` is dedicated to *type-argument* count mismatches (`Result(Int)`).

#### 3.3 Template Graph Acyclicity (`G_adt`), Polymorphic Recursion & Static Termination Caps

Define the directed **template dependency graph** $G_{\text{adt}} = (V_{\text{adt}}, E_{\text{adt}})$ over all canonical `struct` and `enum` declarations (both monomorphic and generic) across the linked package:

- $V_{\text{adt}}$ is the set of canonical ADT declaration names `canon(u, T)`.
- Directed edge $(A, B) \in E_{\text{adt}}$ exists iff any field type (of `struct A`) or variant payload type (of `enum A`) syntactically mentions canonical ADT constructor $B$ **anywhere** inside its `SurfaceType` AST—whether bare `B` or applied `B(τ_1, ..., τ_m)`, including inside `Tensor`, `Sum`, `Maybe`, `!`, `Fn`, `List(...)`, `Zip(...)`, `ZipNth(...)`, or nested inside another generic type's arguments `C(B(...))`. (Bound type parameters $P_i \in \Theta_A$ are not nodes in $V_{\text{adt}}$ and contribute no edges.)

Stage 1c runs deterministic 3-color DFS (`White`/`Gray`/`Black`) over $G_{\text{adt}}$ in canonical sorted declaration order before monomorphizing any instantiation. Any back-edge $(A, B)$ to a `Gray` ancestor emits **`E-ADT-RECURSIVE-TYPE`** reporting the exact cycle chain `B -> ... -> A -> B`.

**Theorem 1 (Finite Monomorphization Termination via Acyclic $G_{\text{adt}}$)**:
*If $G_{\text{adt}}$ is acyclic, then every monomorphization expansion starting from any finite closed `SurfaceType` terminates in finitely many steps. In particular, every direct, mutual, container (`List(Tree(T))`), and polymorphic-recursive (`enum Nest(T) { Leaf(T), Branch(Nest(Pair(T, T))) }`) cycle is rejected upfront by `E-ADT-RECURSIVE-TYPE`.*

*Proof*: Because $G_{\text{adt}}$ is a finite DAG, every template $A \in V_{\text{adt}}$ has a finite longest-path height $h(A) \in \mathbb{N}$ satisfying $h(A) > h(B)$ for every $(A, B) \in E_{\text{adt}}$. Associate with every closed `SurfaceType` $\tau$ the finite multiset $M(\tau) \in \mathcal{M}(\mathbb{N})$ of template heights $h(A)$ for every ADT application $A(\dots)$ appearing in $\tau$. Unfolding one top-level application $A(\tau_1, \dots, \tau_k)$ replaces one occurrence of $h(A)$ by finitely many occurrences of $h(B) < h(A)$ from $A$'s template body plus copies of subterms $\tau_i$ whose own ADT occurrences sit at strictly smaller AST depth (or, by induction on AST size of $\tau$, after bottom-up monomorphization of each $\tau_i$ first, every $\tau_i$ is already reduced to a ground `PlainType` with $M = \emptyset$, so unfolding $A(\tau_1, \dots, \tau_k)$ strictly decreases $M$ in the Dershowitz–Manna multiset ordering). Since the multiset ordering over $(\mathbb{N}, <)$ is well-founded, monomorphization terminates on all inputs. $\square$

**Guarding Against Acyclic Exponential DAG Blowup (`E-ADT-MONO-DEPTH`)**:
Although acyclic $G_{\text{adt}}$ guarantees mathematical termination, an acyclic doubling DAG such as:
```lam
struct D0(T) { a: T, b: T }
struct D1(T) { x: D0(D0(T)) }
...
struct D10(T) { x: D9(D9(T)) }
```
has zero cycles yet expands $D_{10}(\texttt{Int})$ to $2^{1024}$ tuple elements. To guarantee sub-millisecond bounded-memory compilation in `crates/laminar-syntax/`, Stage 1c enforces three deterministic compile-time bounds during monomorphization:

| Constant | Value | What It Bounds | On Exceeding |
| :--- | :---: | :--- | :--- |
| **`MAX_MONO_DEPTH`** | `32` | Maximum nested concrete type-application / monomorphization expansion depth | Halt expansion immediately; emit **`E-ADT-MONO-DEPTH`** |
| **`MAX_MONO_INSTANCES`** | `1024` | Maximum distinct concrete `MonoKey` instantiations materialized per compilation unit | Halt expansion immediately; emit **`E-ADT-MONO-DEPTH`** |
| **`MAX_MONO_LAYOUT_NODES`** | `4096` | Maximum `PlainType` AST nodes in a single monomorphized ADT's erased layout | Halt expansion immediately; emit **`E-ADT-MONO-DEPTH`** |

---

### 4. Deterministic Stage-1 Monomorphization, Compositional Linearity, `!`-Peeling & Multi-File Linking

#### 4.1 Injective Canonical Instance Key (`CanonTypeKey` / `MonoKey`)

To avoid fragile string-mangling collisions while guaranteeing deterministic `BTreeMap` ordering and exact nominal identity, Stage 1c keys every concrete ADT instantiation by an algebraic `Ord` type key:

```text
CanonTypeKey ::= Unit | Empty | Int | Bool
               | BuiltinBase(String)                        // Buf, Bytes, Handle, ...
               | BuiltinApp(String, Box<CanonTypeKey>)      // List(K), Zip(K), ZipNth(K)
               | Adt(MonoKey)                               // nominal struct/enum instance
               | Tensor(Box<CanonTypeKey>, Box<CanonTypeKey>)
               | Sum(Box<CanonTypeKey>, Box<CanonTypeKey>)
               | Shared(Box<CanonTypeKey>)                  // retained for !Bytes, !Fn, non-ADT !T
               | Fn { params: Vec<CanonParamKey>, ret: Box<CanonRetKey> }

MonoKey      ::= { canon_name: String, args: Vec<CanonTypeKey> }
```

Canonicalization invariants on `CanonTypeKey` / `MonoKey`:
1. **Monomorphic Backwards Compatibility**: A monomorphic `struct`/`enum` has `MonoKey { canon_name, args: vec![] }`.
2. **`Maybe(A)` Sugar Equivalence**: `SurfaceTypeKind::Maybe(A)` canonicalizes to `CanonTypeKey::Sum(Unit, key(A))`, matching `SurfaceType::eq_ignore_span` (`crates/laminar-syntax/src/surface.rs:149-152`) so `Pair(Maybe(Int), Int)` and `Pair(1 + Int, Int)` denote the exact same instantiation.
3. **Bottom-Up Redundant-`!` Peeling**: `CanonTypeKey` for `!A` peels redundant `!` whenever `A` (after recursive normalization) is an unrestricted ADT instance (`!Header` $\mapsto$ `Header`, `!Pair(Int, !Bytes)` $\mapsto$ `Pair(Int, !Bytes)`), so `Option(!Header)` and `Option(Header)` share the exact same canonical instantiation!
4. **Nominal Distinction**: Distinct ADT constructors with identical structural layouts remain distinct keys (`Adt("Meters", []) != Adt("Seconds", [])`), so `Pair(Meters, Int)` and `Pair(Seconds, Int)` are nominally distinct types (`E-ADT-TYPE-MISMATCH`) even though both erase to `Int ⊗ Int`.
5. **Human-Readable Display Formatting**: Diagnostics format `MonoKey` using each module's original `display_name` (stripping `slug(stem)__` prefixes), e.g., `Result(Header, Int)` rather than `types__Result(proto__Header, Int)`.

#### 4.2 Demand-Driven Monomorphization Algorithm & Per-Instantiation Linearity / `!`-Peeling

Stage 1c runs in two deterministic phases inside `crates/laminar-syntax/src/adt.rs`:

- **Phase A (Declaration Validation — Runs on ALL Templates, Used or Unused)**:
  Validate every declared `struct`/`enum` template (even if 0 concrete instantiations exist in the program): `E-ADT-RESERVED-TYPE-NAME`, `E-ADT-DUPLICATE-TYPE-PARAM`, `E-ADT-EMPTY-ENUM`, `E-ADT-DUPLICATE-FIELD`, `E-ADT-DUPLICATE-VARIANT`, `E-ADT-UNBOUND-TYPE-PARAM`, `E-ADT-UNKNOWN-TYPE`, `E-ADT-TYPE-ARITY-MISMATCH`, and `G_adt` 3-color DFS (`E-ADT-RECURSIVE-TYPE`).
- **Phase B (Demand-Driven Memoized Instantiation `ensure_mono(canon_name, arg_tys, depth, span)`)**:
  Whenever any `extern proc`, `proc`, `reactor`, expression, or pattern references concrete `canon_name(arg_1, ..., arg_k)`:
  1. Check `depth <= MAX_MONO_DEPTH` (else emit `E-ADT-MONO-DEPTH`).
  2. Recursively normalize and monomorphize each `arg_i` bottom-up (checking `!`-sharing on `arg_i` via `E-ADT-LINEAR-SHARED`, peeling redundant `!` on unrestricted ADT instances, and computing `arg_key_i = canon_key(arg_i)`).
  3. Form `key = MonoKey { canon_name, args: [arg_key_1, ..., arg_key_k] }`. If `registry.layouts.contains_key(&key)`, return `&key` immediately (`O(1)` memo hit).
  4. Check `registry.layouts.len() < MAX_MONO_INSTANCES` (else emit `E-ADT-MONO-DEPTH`).
  5. Substitute `[P_i ↦ norm(arg_i)]` simultaneously across all field types (for `struct`) or variant payload types (for `enum`), preserving the instantiation site `span` for diagnostics on substituted types.
  6. Recursively monomorphize every substituted field/variant type at `depth + 1` and run `check_shared_modality_in_type` on each substituted field/variant type (so `struct SharedWrap(T) { val: !T }` accepts `SharedWrap(Bytes)` and `SharedWrap(Header)` while rejecting `SharedWrap(Frame)` with **`E-ADT-LINEAR-SHARED`**!).
  7. Run unchanged `specs/015-surface-adts.md` §4.1 `pack_fields_ty` (erasing unit-typed fields before right-folding `Tensor`, computing `EnumLayout.suffix_tys` for right-nested `Sum`), check `plain_type_node_count(&erased_ty) <= MAX_MONO_LAYOUT_NODES` (else emit `E-ADT-MONO-DEPTH`), compute compositional `is_unrestricted` and `linear_witness`, and insert the resulting `StructLayout` / `EnumLayout` into `registry.layouts[key]`.

**Per-Instantiation Compositional Modality Equations**:
For concrete instantiation $S(\tau_1, \dots, \tau_k)$ with substituted fields $[(f_1, \sigma_1), \dots, (f_r, \sigma_r)]$ and $E(\tau_1, \dots, \tau_k)$ with substituted variant payloads $[Q_0, \dots, Q_{n-1}]$:

$$\mathrm{Unrestricted}\bigl(S(\tau_1, \dots, \tau_k)\bigr) \iff \bigwedge_{i=1}^{r} \mathrm{Unrestricted}(\sigma_i)$$

$$\mathrm{Unrestricted}\bigl(E(\tau_1, \dots, \tau_k)\bigr) \iff \bigwedge_{i=0}^{n-1} \mathrm{Unrestricted}(Q_i)$$

- **Exact Soundness Identity**: By structural induction on `pack_fields_ty` and right-nested `Sum`, $\mathrm{Unrestricted}_{\text{surf}}(A(\vec{\tau})) \iff \llbracket A(\vec{\tau}) \rrbracket.\text{is\_unrestricted}()$ holds per concrete instantiation.
- **Concrete Examples**:
  - `Pair(Int, !Bytes)` $\mapsto$ `Int ⊗ !Bytes` (`Unrestricted = true`): copyable, `!`-peelable (`!Pair(Int, !Bytes)` $\mapsto$ `Int ⊗ !Bytes`), supports owned `.first`/`.second`, `OutShare`, and constant reactor `state` initializers.
  - `Pair(Int, Buf)` $\mapsto$ `Int ⊗ Buf` (`Unrestricted = false`, witness `second: Buf`): linear; owned `p.second` is **valid** (drops only unrestricted sibling `first: Int`), owned `p.first` emits **`E-ADT-LINEAR-FIELD-DROP`** (would drop linear sibling `second: Buf`), `!Pair(Int, Buf)` emits **`E-ADT-LINEAR-SHARED`**, and borrowed `~p.first` / `~p.second` / `let Pair { first, .. } = ~p;` work in place!
  - `Box(1)` $\mapsto$ `1`, `Pair(1, Buf)` $\mapsto$ `Buf`, `Option(1)` $\mapsto$ `1 ⊕ 1` (`BothUnit`), `Option(Buf)` $\mapsto$ `1 ⊕ Buf` (`LeftUnit`), `Result(Buf, Int)` $\mapsto$ `Buf ⊕ Int` (`General`): every erased `Tensor` is unit-free (`TV-1` clean!) and every erased `Sum` maps directly onto `specs/012-c99-codegen.md` §2.2's four unit-erased C99 layouts.
- **Zero-Duplicate Downstream Lowering**: Once `key` is registered in `registry.layouts`, struct literals, enum constructors, `.field`, `~u.field`, `let S { ... } = ...`, exhaustive `match` cascades (`CaseSum`/`CaseSumLens`, `T02`, `T05`), and `eval_const_state_init` (`crates/laminar-syntax/src/elaborate.rs`) reuse `specs/015-surface-adts.md` §4–§5 verbatim!

#### 4.3 Multi-File `G_mod` Visibility, Linking & Nominal `extern proc` α-Equivalence (`crates/laminar-syntax/src/loader.rs`)

1. **Direct Exports & Prefix-Free Linking**:
   - Generic `struct`/`enum` declarations reside in `TopDeclKind::{Struct, Enum}`, `Exports(v)`, and `Env_top(u)` under their bare constructor name (e.g., `import "types.lam" exposing (Pair, Option, Result);` — no type parameters in `exposing (...)`).
   - Non-root canonicalization uses unchanged `canonical_symbol_name` (`slug(stem)__name` + `v0_reserved` disambiguation in `crates/laminar-syntax/src/loader.rs:779-803`), so sibling modules `a.lam` and `b.lam` may define private `struct Pair(A, B)` templates (`a__Pair` vs. `b__Pair`) without collision, while diamond imports (`main.lam -> {a.lam, b.lam} -> types.lam`) resolve `Result` to identical `types__Result`.
   - Zero implicit transitive re-exports (`E-IMPORT-UNKNOWN-SYMBOL`).
2. **Per-Module Type-Parameter Resolution (`ModuleResolver`)**:
   - `ExportDef` and `TopBinding` record `type_arity: Option<usize>` (`Some(type_params.len())` for `Struct`/`Enum`, `None` for `Proc`/`ExternProc`/`Reactor`) so `loader.rs` can validate generic arity immediately during resolution (or defer cleanly to Stage 1c after canonicalizing names).
   - When `ModuleResolver` resolves a `struct S(P_1, ..., P_k)` or `enum E(P_1, ..., P_k)` body, it passes `active_type_params = {P_1, ..., P_k}` into `resolve_type`:
     - `Named(name)` with `active_type_params.contains(name)` is preserved unmangled as a bound type parameter.
     - `NamedApp { name, args }` resolves every `arg` with the same `active_type_params`; if `active_type_params.contains(name)`, emits `E-ADT-TYPE-ARITY-MISMATCH`; otherwise resolves `name` against built-ins or `env_u` (`Struct`/`Enum` rewritten to `b.canonical_name`).
   - In expressions and patterns (`StructLit`, `EnumLit`, `LetStruct`, `Match`), `ModuleResolver` resolves both the ADT constructor name (`resolve_adt_name`) and every `SurfaceType` in `type_args` with empty `active_type_params`.
3. **Nominal `extern proc` α-Equivalence on Instantiated Generic ADTs (`E-IMPORT-EXTERN-MISMATCH`)**:
   - `SurfaceType::eq_ignore_span` (`crates/laminar-syntax/src/surface.rs:117-155`) compares `NamedApp { name: n1, args: a1 }` and `NamedApp { name: n2, args: a2 }` via `n1 == n2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| x.eq_ignore_span(y))`.
   - Because `loader.rs:1243-1287` resolves all `extern proc` parameter/return types to canonical ADT names *before* calling `check_extern_alpha_mismatch`:
     - Two modules importing `Result` from `types.lam` and `Header` from `proto.lam` and declaring `extern proc decode(raw: !Bytes) -> Result(Header, Int);` (with α-renamed parameter `buf: !Bytes`) both resolve to `types__Result(proto__Header, Int)` and **satisfy $D_1 \equiv_\alpha D_2$**.
     - Two modules declaring `extern proc parse(s: !Bytes) -> Result(Meters, Int);` vs. `extern proc parse(s: !Bytes) -> Result(Seconds, Int);` resolve to `types__Result(a__Meters, Int)` vs. `types__Result(b__Seconds, Int)` and **fail with `E-IMPORT-EXTERN-MISMATCH`** despite identical erased `Int ⊕ Int` layouts!

---

### 5. Linear-Enum Dead Unrestricted Payload Preservation (`OQ-015-5` / `BUG-012` in `crates/laminar-verify/src/dce.rs`)

#### 5.1 Root Cause Analysis (`crates/laminar-verify/src/dce.rs:1430-1445`)

Consider an owned `match` on any linear sum `A ⊕ B` where `A` is linear (`Buf`) and `B` is non-unit unrestricted (`Int`)—such as `Result(Buf, Int)` matching `Result::Err(_) => 0` (or Horizon-6 `RouteCmd::DropNotice(_) => 0`). Stage 3 lowers the `match` to:

```text
unwrap_or_zero(r_0 : Buf ⊕ Int ; out_0 : Int) <-
  inspect_tag(r_0 ; tag_0 : Int, r_1 : Buf ⊕ Int),
  switch_cmp ==(tag_0, 0) {
    on_true:
      unpack_inl(r_1 ; b_0 : Buf),
      checksum_and_free(b_0 ; out_0 : Int).
    on_false:
      unpack_inr(r_1 ; err_0 : Int),
      const_int(0 ; out_0 : Int).
  }
```

Inspect why `UnpackPair` (`dce.rs:1471-1486`) is sound while `UnpackInl`/`UnpackInr` (`dce.rs:1430-1445`) is unsound:

- For a product `pair_in : A ⊗ B`, `UnpackPair` exposes **both** components `left_out : A` and `right_out : B`, and $(A \otimes B).\mathrm{is\_linear}() \iff A.\mathrm{is\_linear}() \lor B.\mathrm{is\_linear}()$. Thus checking `left_out.ty.is_linear() || right_out.ty.is_linear()` is mathematically equivalent to `pair_in.ty.is_linear()`.
- For a sum `sum_in : A ⊕ B`, `UnpackInl` exposes **only** `A` and `UnpackInr` exposes **only** `B`, yet $(A \oplus B).\mathrm{is\_linear}() \iff A.\mathrm{is\_linear}() \lor B.\mathrm{is\_linear}()$ depends on **both** arms!
- In untouched `crates/laminar-verify/src/dce.rs:1434-1437`:
  ```rust
  let keep = match out {
      Some(o) => live.contains(&o.name) || o.ty.is_linear(),
      None => true,
  };
  ```
  On `on_false` above, `out = Some(err_0 : Int)` has `live.contains("err_0") == false` AND `Int.is_linear() == false`, so `keep == false`! DCE deletes `unpack_inr(r_1 ; err_0 : Int)`, leaving linear register `r_1 : Buf ⊕ Int` with **0 consumers** on path `false [!=(tag_0, 0)]`, which Stage-5 translation validation (`crates/laminar-lpvm/src/verify.rs` `TV-4`) immediately rejects with **`E-LPVM-LINEAR-DROP`**.
- Furthermore, in Phase 2A (`SpecializationPlan::propagate_in_body`, `crates/laminar-verify/src/dce.rs:1064-1081`), `UnpackInl`/`UnpackInr` falls through to `sim_body_needed` (`dce.rs:395-405`), which checks only `out.as_ref().is_some_and(|o| live.contains(&o.name))`—causing Phase 2A and Phase 2B to disagree on liveness of linear-sum unpacks whenever an entire branch has only dead outputs.

#### 5.2 Exact `DCE-LinSumUnpack` Retention Rule & Phase-2A / Phase-2B Alignment

In any well-typed SSA `LpvmProc` (verified by Stage 3 before Stage-4 DCE), every register name is defined with a unique `PlainType` either in `proc_ir.inputs` or in `goal.defined_regs()` of a goal in `proc_ir.body`. Define the $O(|P|)$ helper in `crates/laminar-verify/src/dce.rs`:

```text
collect_reg_types(proc_ir: &LpvmProc) -> BTreeMap<String, PlainType>
  insert (inp.name, inp.ty) for every inp in proc_ir.inputs
  walk proc_ir.body recursively (goals + SwitchCmp on_true/on_false):
    insert (def.name, def.ty) for every def in goal.defined_regs()
```

Using `reg_types: &BTreeMap<String, PlainType>`, define the exact **`DCE-LinSumUnpack`** retention predicate for `LpvmGoal::UnpackInl { sum_in, out }` and `LpvmGoal::UnpackInr { sum_in, out }`:

$$\mathrm{sum\_is\_linear}(s_{\text{in}}) \;\triangleq\; \mathrm{reg\_types.get}(s_{\text{in}}).\mathrm{map\_or}(\mathbf{true},\; \mathrm{PlainType::is\_linear})$$

$$\mathrm{keep}_{\text{LinSumUnpack}}(s_{\text{in}}, o, \mathrm{live}) \;\triangleq\; \mathrm{sum\_is\_linear}(s_{\text{in}}) \;\lor\; \bigl(o = \mathrm{Some}(r) \land (r.\mathrm{name} \in \mathrm{live} \lor r.\mathrm{ty}.\mathrm{is\_linear}())\bigr)$$

*(Defaulting missing entries in `reg_types` to `true` is conservative and guarantees soundness even on synthetic unit-test IR fragments.)*

Apply $\mathrm{keep}_{\text{LinSumUnpack}}$ identically in **both** Phase-2 sites of `crates/laminar-verify/src/dce.rs`:

1. **Phase 2B (`rewrite_body_backward`, `crates/laminar-verify/src/dce.rs:1430-1445`)**:
   Pass `reg_types: &BTreeMap<String, PlainType>` (collected once per procedure in `rewrite_proc`). Retain `UnpackInl`/`UnpackInr` iff `keep_lin_sum_unpack(sum_in, out, &live, reg_types)`. When retained, remove `o.name` (if `Some(o)`) from `live`, insert `sum_in` into `live`, and push `goal`.
2. **Phase 2A (`SpecializationPlan::propagate_in_body`, `crates/laminar-verify/src/dce.rs:993-1083`)**:
   Pass `reg_types: &BTreeMap<String, PlainType>` (collected once per procedure in `SpecializationPlan::solve`) and handle `LpvmGoal::UnpackInl { sum_in, out } | LpvmGoal::UnpackInr { sum_in, out }` explicitly using the exact same `keep_lin_sum_unpack(sum_in, out, &live, reg_types)` predicate (setting `retained_any = true`, removing `o.name`, and inserting `sum_in` into `live` when kept).
3. **Phase 1 (`sim_body_needed`, `crates/laminar-verify/src/dce.rs:395-405`)**:
   Remains unchanged! Phase 1 computes pure semantic dataflow implications `(imp_eff, imp_out)` for `Id_p` carrier-identity inference; `SpecializationPlan::new` (`dce.rs:852-866`) already pins every non-`Id_q` linear parameter via `DCE-LinGuard`, and `verify_carrier_on_body` (`dce.rs:689`) never forwards carrier identity across `UnpackInl`/`UnpackInr`.

#### 5.3 Formal Soundness Proof (`TV-4` Preservation & C99 `-Werror` Cleanliness)

**Theorem 2 (Linear Single-Consumption Preservation of `DCE-LinSumUnpack`)**:
*Let $P$ be any well-typed `LPVM_L` procedure passing `verify_module` (`TV-1`–`TV-4`) prior to Stage-4 DCE. Replacing lines 1430–1445 (and aligning Phase 2A `propagate_in_body`) in `crates/laminar-verify/src/dce.rs` with `DCE-LinSumUnpack` preserves `TV-1`–`TV-4` on the rewritten procedure $P'$ and preserves exact operational semantics.*

*Proof*: Consider any `UnpackInl { sum_in, out }` or `UnpackInr { sum_in, out }` on root-to-leaf path $\pi$ with $\Gamma_P(\text{sum\_in}) = A \oplus B$.
1. **Case 1: $(A \oplus B).\mathrm{is\_linear}() = \mathbf{true}$**.
   - Before DCE, `TV-4` guarantees $\mathrm{uses}(\text{sum\_in}, \pi) = 1$, consumed uniquely by this `UnpackInl`/`UnpackInr` goal on $\pi$.
   - Note that any earlier `DCE-PureObserver` or `DCE-CarrierId` substitution applied *after* this goal is visited (during the right-to-left sweep) preserves `PlainType` (`in_c.ty == out_c.ty`), so $\mathrm{sum\_is\_linear}$ is invariant under carrier coalescing.
   - `DCE-LinSumUnpack` sets $\mathrm{keep} = \mathbf{true}$ regardless of whether $o = \mathrm{None}$ or $o = \mathrm{Some}(r)$ with $r.\mathrm{name} \notin \mathrm{live}$ and $\neg r.\mathrm{ty}.\mathrm{is\_linear}()$.
   - Retaining the goal keeps $\mathrm{uses}(\text{sum\_in}, \pi) = 1$ (no `E-LPVM-LINEAR-DROP`!), inserts $\text{sum\_in}$ into `live`, forces the enclosing branch block to be non-empty (`both_empty == false` at `dce.rs:1232`), keeps the guarding `SwitchCmp` live (`tag_0` added to `merged_live`), and keeps the preceding `InspectTag` live (`dce.rs:1413`), preserving $\mathrm{uses}(r_0, \pi) = 1$ all the way back to the producer of the linear sum.
   - If $o = \mathrm{Some}(r)$ and $r.\mathrm{name} \notin \mathrm{live}$ with $\neg r.\mathrm{ty}.\mathrm{is\_linear}()$, then $\mathrm{uses}(r, \pi) = 0$ is permitted by `TV-4` (`crates/laminar-lpvm/src/verify.rs` enforces $\mathrm{uses} = 1$ strictly on linear types; unrestricted registers allow weakening). If $r.\mathrm{ty}.\mathrm{is\_linear}()$, pre-DCE `TV-4` ensures a downstream linear consumer on $\pi$, which `DCE-LinGuard` retains.
2. **Case 2: $(A \oplus B).\mathrm{is\_linear}() = \mathbf{false}$** (both $A$ and $B$ are `Unrestricted`).
   - Because $\text{sum\_in}$ is `Unrestricted`, `TV-4` permits $\mathrm{uses}(\text{sum\_in}, \pi) = 0$.
   - Whenever $o = \mathrm{None}$ or ($o = \mathrm{Some}(r) \land r.\mathrm{name} \notin \mathrm{live}$), $\mathrm{keep} = \mathbf{false}$ deletes the dead unpack goal cleanly without violating `TV-4`, allowing dead `SwitchCmp` and `InspectTag` trees on unrestricted enums/Maybes to collapse completely!
3. **ISO C99 `-Wall -Wextra -Werror -pedantic` Compatibility**:
   When `UnpackInl`/`UnpackInr` is retained with an unused unrestricted output `r_err_0`, `crates/laminar-codegen/src/emit.rs:962-967` already computes `downstream_reads` over every `goal.defined_regs()` and emits `(void)r_err_0;` whenever `!downstream_reads.contains(def.name.as_str())`. Thus retained linear-sum unpacks compile under `-std=c99 -Wall -Wextra -Werror -pedantic -O2` with **zero warnings** and **zero changes** to `crates/laminar-codegen/`. $\square$

#### 5.4 `C-052` Fault Registration & Regression Contract (`DEC-005`)

Before modifying `crates/laminar-verify/src/dce.rs`, card `C-052` must:
1. Register `### BUG-012` in `BUGS.md` with `- **status**: active` (`DEC-005`).
2. Add regression tests in `crates/laminar-verify/src/lib.rs` (and end-to-end in `crates/laminar-pipeline/src/lib.rs`) verifying:
   - Linear sum `Buf ⊕ Int` with dead `unpack_inr(r_1 ; err_0 : Int)` retains `unpack_inr`, `switch_cmp`, and `inspect_tag`, and passes Stage-5 `verify_module` (`TV-1`–`TV-4`) cleanly.
   - Multi-arm nested linear enum `1 ⊕ (Buf ⊕ Int)` (`Option`/3-variant linear enum) discarding an unrestricted sibling arm passes Stage-4 DCE + Stage-5 `verify_module`.
   - Unrestricted sum `1 ⊕ Int` / `Int ⊕ Int` with dead `unpack_inl`/`unpack_inr` still eliminates dead unpacks cleanly (no optimization regression!).
3. Update `BUG-012` in `BUGS.md` to `- **status**: fixed` with exact `root_cause` and `regression_test`.

---

### 6. Structured Diagnostic Code Table (`E-ADT-*` Delta, Zero Collisions)

This specification adds **four new collision-free `E-ADT-*` codes** alongside the fifteen existing `E-ADT-*` codes in `specs/015-surface-adts.md` §6 (`crates/laminar-syntax/src/lib.rs:84-141`). All codes are verified disjoint from every `E-{LEX,PARSE,IMPORT,FLOW,REACTOR,VERIFY,LPVM,FFI,PIPELINE,CODEGEN,SCHED}-*` code in the workspace and serialize identically via `--diagnostics=text` and `--diagnostics=json`:

| Diagnostic Code | Status | Primary `Span` Target | Invariant Violated |
| :--- | :--- | :--- | :--- |
| **`E-ADT-DUPLICATE-TYPE-PARAM`** | **New** | Second colliding type param `Ident` | Type parameter name repeated in `struct S(A, A)` or `enum E(T, U, T)`. |
| **`E-ADT-TYPE-ARITY-MISMATCH`** | **New** | Type ref / constructor / pattern `Span` | Declared `struct`/`enum` ($k \ge 0$ params) applied to $m \neq k$ type args (superseding `specs/015-surface-adts.md` §2.2's `OQ-015-1` placeholder on `Pair(Int)`), `List`/`Zip`/`ZipNth` given $m \ge 2$ args, base resource (`Buf(Int)`) given args, or kind-`*` type param applied to args (`T(Int)`). |
| **`E-ADT-UNBOUND-TYPE-PARAM`** | **New** | Unresolved type `Ident` `Span` | Bare type identifier inside a parameterized `struct`/`enum` body ($k \ge 1$) not bound in `TypeParamList`, $\mathcal{B}_{\text{res}}$, `Env_top(u)`, or `Exports(G_mod)`. |
| **`E-ADT-MONO-DEPTH`** | **New** | Triggering instantiation `Span` | Concrete monomorphization exceeds static compile-time termination cap (`MAX_MONO_DEPTH = 32`, `MAX_MONO_INSTANCES = 1024`, or `MAX_MONO_LAYOUT_NODES = 4096`). |
| **`E-ADT-RECURSIVE-TYPE`** | Extended (`specs/015-surface-adts.md`) | Cycle-closing field/variant type | Direct, mutual, container, or **polymorphic-recursive** (`Nest(T) -> Nest(Pair(T, T))`) cycle in template graph `G_adt`. |
| **`E-ADT-LINEAR-SHARED`** | Extended (`specs/015-surface-adts.md`) | `!T` / `!expr` or instantiation `Span` | Applies `!` to a linear concrete generic ADT instantiation (`!Pair(Int, Buf)`) or instantiates `!T` inside a generic body (`SharedWrap(Frame)`) with a linear ADT. |
| **`E-ADT-LINEAR-FIELD-DROP`** | Extended (`specs/015-surface-adts.md`) | Projection / `_` / `..` `Span` | Owned `.field`, `let`, or `match` wildcard drops a linear field/payload of a concrete linear instantiation (`p.first` on `p: Pair(Int, Buf)`). |
| **`E-ADT-TYPE-MISMATCH`** | Extended (`specs/015-surface-adts.md`) | Offending expr / pattern `Span` | Nominal generic mismatch (`Pair(Meters, Int)` vs. `Pair(Seconds, Int)`), mismatched explicit type args in `let`/`match` pattern vs. scrutinee, or `~u.unit_field` on `Box(1)`. |

---

## Positive Examples

### POS-01: Generic `struct Pair(A, B)` & `enum Option(T)` with Dual Linear/Unrestricted Instantiations, `!`-Peeling, Unit Erasure, and Borrow Lenses

- **File (`generic_containers.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;
  extern proc len_bytes(s: !Bytes) -> Int;

  struct Pair(A, B) {
    first: A,
    second: B,
  }

  enum Option(T) {
    None,
    Some(T),
  }

  proc append_opt_buf(opt: Option(Buf) / Option(Buf), x: Int) -> Int {
    match ~opt {
      Option::None => 0,
      Option::Some(b) => {
        append_int(~b, x);
        len_buf(~b)
      },
    }
  }

  proc exercise_generics(x: Int) -> Int {
    // 1. Linear instantiation `Pair(Int, Buf)`: borrow via `~p.second`, partial `..` borrow,
    //    then owned `.second` (valid because dropped sibling `first: Int` is `Unrestricted`!).
    let p = Pair(Int, Buf) { first: 10, second: alloc_buf(5) };
    let head = {
      let Pair { first, .. } = ~p;
      first
    };
    append_int(~p.second, x);
    let b = p.second;

    // 2. Linear `Option(Buf)` (`1 ⊕ Buf`): borrowed mutation + owned move consumption:
    let opt = Option(Buf)::Some(b);
    let n = append_opt_buf(~opt, 7);
    let sum = match opt {
      Option::None => 0,
      Option::Some(buf) => checksum_and_free(buf),
    };

    // 3. Unrestricted instantiation `Pair(Int, !Bytes)` with `!`-peeling:
    let meta = !Pair(Int, !Bytes) { first: 3, second: b"OK" };

    // 4. Unit-type instantiation `Option(1)` (`1 ⊕ 1`, zero empty C99 fields):
    let flag = Option(1)::Some(());
    let flag_score = match flag {
      Option::None => 0,
      Option::Some(_) => 1,
    };

    head + n + sum + meta.first + len_bytes(meta.second) + flag_score
  }
  ```
- **Stage-1 Monomorphized Instantiations (`MonoKey -> PlainType`)**:
  - `Pair(Int, Buf)` $\mapsto$ `Int ⊗ Buf` (Linear: `is_unrestricted() == false`).
  - `Pair(Int, !Bytes)` $\mapsto$ `Int ⊗ !Bytes` (Unrestricted: `is_unrestricted() == true`; `!Pair(Int, !Bytes)` peels `!` directly to `Int ⊗ !Bytes`).
  - `Option(Buf)` $\mapsto$ `1 ⊕ Buf` (Linear; C99 `LeftUnit` layout).
  - `Option(1)` $\mapsto$ `1 ⊕ 1` (Unrestricted; C99 `BothUnit` layout—zero illegal `1`-typed registers).
- **Expected Result**:
  - `laminar verify generic_containers.lam` exits `0` (`OK: verified generic_containers.lam (2 proc(s), 0 reactor(s))`).
  - `laminar run generic_containers.lam --entry exercise_generics --arg 20` and `laminar emit-c generic_containers.lam --entry exercise_generics --arg 20` (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`) both evaluate to `51` (`head=10 + n=3 + sum=(5+20+7=32) + meta.first=3 + len(b"OK")=2 + flag_score=1`) with `live_bufs == 0`.

### POS-02: Generic Linear `enum Result(T, E)` with Dead Unrestricted `Err(_)` Payload Preserved by `BUG-012` (`DCE-LinSumUnpack`)

- **File (`linear_result_dce.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc checksum_and_free(b: Buf) -> Int;

  enum Result(T, E) {
    Ok(T),
    Err(E),
  }

  proc unwrap_or_zero(r: Result(Buf, Int)) -> Int {
    match r {
      Result::Ok(b) => checksum_and_free(b),
      Result::Err(_) => 0,
    }
  }

  proc run_both(flag: Bool) -> Int {
    let r = if flag {
      Result(Buf, Int)::Ok(alloc_buf(42))
    } else {
      Result(Buf, Int)::Err(500)
    };
    unwrap_or_zero(r)
  }
  ```
- **Stage-4 DCE Before vs. After `BUG-012` (`DCE-LinSumUnpack`)**:
  - `Result(Buf, Int)` monomorphizes to `Buf ⊕ Int` (`is_linear() == true`).
  - Lowered `unwrap_or_zero` after Stage-4 DCE under `DCE-LinSumUnpack`:
    ```text
    unwrap_or_zero(r_0 : Buf ⊕ Int ; out_0 : Int) <-
      inspect_tag(r_0 ; tag_0 : Int, r_1 : Buf ⊕ Int),
      switch_cmp ==(tag_0, 0) {
        on_true:
          unpack_inl(r_1 ; b_0 : Buf),
          checksum_and_free(b_0 ; out_0 : Int).
        on_false:
          unpack_inr(r_1 ; err_0 : Int),
          const_int(0 ; out_0 : Int).
      }
    ```
  - On `on_false`, `err_0 : Int` is unrestricted and dead (`!live.contains("err_0")`), yet `reg_types["r_1"] = Buf ⊕ Int` is linear (`is_linear() == true`). `DCE-LinSumUnpack` retains `unpack_inr(r_1 ; err_0 : Int)`, keeping `uses(r_1, false) == 1` (`TV-4` satisfied!).
  - In ISO C99, `crates/laminar-codegen/src/emit.rs:962-967` emits `int64_t r_err_0 = r_r_1.u.inr; (void)r_err_0;`—zero warnings under `-Wall -Wextra -Werror -pedantic -O2`.
- **Expected Result**:
  - `laminar verify linear_result_dce.lam` exits `0` (`OK: verified linear_result_dce.lam (2 proc(s), 0 reactor(s))`).
  - `laminar run linear_result_dce.lam --entry run_both --arg true` evaluates to `42`; `--arg false` evaluates to `0` (both `live_bufs == 0`, identical to `laminar emit-c`).

### POS-03: Multi-File Generic ADT Package (`types.lam` + `proto.lam` -> `router.lam`) with Diamond `extern proc` α-Equivalence & `Reactor⁰` `state`/`OutLin`/`OutShare`

- **Shared Generic Library (`types.lam`)**:
  ```lam
  struct Pair(A, B) {
    first: A,
    second: B,
  }

  enum Option(T) {
    None,
    Some(T),
  }

  enum Result(T, E) {
    Ok(T),
    Err(E),
  }
  ```
- **Protocol Module (`proto.lam`)**:
  ```lam
  import "types.lam" exposing (Result);

  struct Header {
    version: Int,
    tag: !Bytes,
  }

  extern proc decode_hdr(raw: !Bytes) -> Result(Header, Int);

  proc default_hdr() -> Header {
    Header { version: 1, tag: b"INIT" }
  }
  ```
- **Entry Reactor Module (`router.lam`)**:
  ```lam
  import "types.lam" exposing (Option, Result);
  import "proto.lam" exposing (Header, default_hdr);

  // α-equivalent redeclaration (`buf` vs. `raw`), both resolving to `types__Result(proto__Header, Int)`:
  extern proc decode_hdr(buf: !Bytes) -> Result(Header, Int);

  reactor GenericRouter {
    state  last_hdr : Option(Header) = Option(Header)::None;
    input  pkt      : Result(Buf, Int);
    output fwd      : Buf;
    output audit    : Result(Header, Int);

    reaction route priority 1 (
      state:    last_hdr : Option(Header) / Option(Header),
      triggers: (r : pkt),
      effects:  (fwd : OutLin(Buf), audit : OutShare(Result(Header, Int)))
    ) -> 1 {
      match r {
        Result::Ok(b) => {
          let h = default_hdr();
          let _ = ~last_hdr := Option(Header)::Some(h);
          send(~fwd, b);
          set(~audit, Result(Header, Int)::Ok(h));
        },
        Result::Err(code) => {
          omit(~fwd);
          set(~audit, Result(Header, Int)::Err(code));
        },
      }
    }
  }
  ```
- **Stage-1 Linking & Verification**:
  - `loader.rs` builds `M_topo = ["types.lam", "proto.lam", "router.lam"]`, canonicalizing `types__Pair` (unused in `router.lam`—declaration-validated with zero materialized layouts!), `types__Option`, `types__Result`, and `proto__Header`.
  - Both `decode_hdr` declarations resolve to `extern proc decode_hdr($p_0: !Bytes) -> types__Result(proto__Header, Int)` and pass `check_extern_alpha_mismatch`.
  - `Option(Header)::None` evaluates in `eval_const_state_init` to `RtVal::Inl(None)` (`1 ⊕ (Int ⊗ !Bytes)`), matching C99 `CInitVal::Inl(None)` and `lam_mark_<slug>` tag-epoch `!Bytes` retention (`specs/014-c99-epoch-reclamation.md`).
  - `Result(Buf, Int)` is linear (`OutLin(Buf)` satisfied by `send`/`omit`), while `Result(Header, Int)` is unrestricted (`OutShare` multicast allowed!).
- **Expected Result**: `laminar verify router.lam` exits `0` (`OK: verified router.lam (3 proc(s), 1 reactor(s))`).

### POS-04: Nested Instantiations, Explicit vs. Inferred Pattern Annotations, `SharedWrap(T)` & Disambiguation Against `<` / `if`

- **File (`nested_generics.lam`)**:
  ```lam
  extern proc checksum_and_free(b: Buf) -> Int;
  extern proc len_bytes(s: !Bytes) -> Int;

  struct Pair(A, B) { first: A, second: B }
  struct SharedWrap(T) { val: !T }
  struct Tag { id: Int }
  enum Result(T, E) { Ok(T), Err(E) }

  proc is_small(x: Int) -> Bool {
    Pair(Int, Int) { first: x, second: 0 }.first < 10
  }

  proc handle_nested(res: Result(Pair(Int, Buf), !Bytes), w: SharedWrap(Tag)) -> Int {
    // `if is_small(...) { ... }` parses `is_small(...)` as a call (`allow_struct_lit = false`):
    let bonus = if is_small(w.val.id) { 1 } else { 0 };
    match res {
      Result(Pair(Int, Buf), !Bytes)::Ok(p) => {
        // Explicit generic struct destructuring pattern:
        let Pair(Int, Buf) { first, second } = p;
        first + checksum_and_free(second) + bonus
      },
      // Inferred generic enum pattern (type arguments omitted):
      Result::Err(msg) => len_bytes(msg) + bonus,
    }
  }
  ```
- **Stage-1 Verification**:
  - `Pair(Int, Int) { first: x, second: 0 }.first < 10` parses with zero `<` ambiguity via `matching_rparen`.
  - `if is_small(w.val.id) { 1 } else { 0 }` parses `is_small(...)` as `Call` because `allow_struct_lit == false` in `if` condition.
  - `SharedWrap(Tag)` substitutes `val: !Tag`, verifies `Unrestricted(Tag) == true`, and peels `!` to `Int`.
  - Both explicit `Result(Pair(Int, Buf), !Bytes)::Ok(p)` / `let Pair(Int, Buf) { ... } = p;` and inferred `Result::Err(msg)` validate cleanly against `Result(Pair(Int, Buf), !Bytes)`.
- **Expected Result**: `laminar verify nested_generics.lam` exits `0` (`OK: verified nested_generics.lam (2 proc(s), 0 reactor(s))`).

---

## Negative Examples & Repair Diagnostics

### NEG-01: Type-Argument Arity Mismatch, Duplicate Type Parameter & Unbound Type Parameter (`E-ADT-TYPE-ARITY-MISMATCH`, `E-ADT-DUPLICATE-TYPE-PARAM`, `E-ADT-UNBOUND-TYPE-PARAM`)

- **Case A — Type-Argument Arity Mismatches (`bad_arity.lam`)**:
  ```lam
  struct Point { x: Int, y: Int }
  enum Result(T, E) { Ok(T), Err(E) }

  proc bad_types(a: Result(Int), b: Point(Int)) -> Int {
    let _ = Result::Ok(1);
    0
  }
  ```
- **Expected Rejection (`laminar check bad_arity.lam`, exit code `1`, sorted deterministically)**:
  ```text
  FAIL [E-ADT-TYPE-ARITY-MISMATCH] bad_arity.lam:4:19
    violation:  Enum `Result` declares 2 type parameter(s) `(T, E)`, but 1 type argument(s) were supplied in `Result(Int)`.
    repair:     Supply exactly 2 type argument(s) to `Result` (e.g., `Result(T, E)`)
    blind_spot: Validates syntactic type-argument counts at Stage 1, not downstream flow linearity (`Stage 2`).

  FAIL [E-ADT-TYPE-ARITY-MISMATCH] bad_arity.lam:4:35
    violation:  Struct `Point` declares 0 type parameter(s), but 1 type argument(s) were supplied in `Point(Int)`.
    repair:     (1) Remove the type argument list and write monomorphic `Point`; OR (2) add 1 type parameter to `struct Point(T0) { ... }`
    blind_spot: Validates syntactic type-argument counts at Stage 1, not downstream flow linearity (`Stage 2`).

  FAIL [E-ADT-TYPE-ARITY-MISMATCH] bad_arity.lam:5:11
    violation:  Generic enum constructor `Result::Ok` requires 2 explicit type argument(s) `(T, E)` at construction sites, found 0.
    repair:     Supply explicit type arguments on the constructor: `Result(T, E)::Ok(...)`
    blind_spot: Validates syntactic type-argument counts at Stage 1, not downstream flow linearity (`Stage 2`).
  ```
- **Case B — Duplicate & Unbound Type Parameters (`bad_tparams.lam`)**:
  ```lam
  struct BadPair(A, A) {
    x: A,
    y: B,
  }
  ```
- **Expected Rejection (`laminar check bad_tparams.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-DUPLICATE-TYPE-PARAM] bad_tparams.lam:1:19
    violation:  Duplicate type parameter `A` in `struct BadPair` (first declared at `bad_tparams.lam:1:16`).
    repair:     Rename or remove the duplicate type parameter `A` in `struct BadPair(...)`
    blind_spot: Checks syntactic uniqueness of declared type parameters at Stage 1.

  FAIL [E-ADT-UNBOUND-TYPE-PARAM] bad_tparams.lam:3:6
    violation:  Unbound type parameter `B` in `struct BadPair(A, ...)` (in-scope type parameters: `A`).
    repair:     (1) Add `B` to the type parameter list `struct BadPair(A, B) { ... }`; OR (2) declare or import concrete type `B`
    blind_spot: Checks lexical type-parameter scope within a generic `struct`/`enum` declaration at Stage 1.
  ```

### NEG-02: Polymorphic Recursion Cycle (`E-ADT-RECURSIVE-TYPE`) & Acyclic Exponential Monomorphization Blowup (`E-ADT-MONO-DEPTH`)

- **Case A — Polymorphic Recursion (`poly_rec.lam`)**:
  ```lam
  struct Pair(A, B) { a: A, b: B }

  enum Nest(T) {
    Leaf(T),
    Branch(Nest(Pair(T, T))),
  }
  ```
- **Expected Rejection (`laminar check poly_rec.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-RECURSIVE-TYPE] poly_rec.lam:5:10
    violation:  Recursive ADT cycle detected: `Nest -> Nest`. Surface `struct` and `enum` templates elaborate to finite unboxed `Tensor`/`Sum` layouts and cannot form direct, mutual, container, or polymorphic-recursive cycles.
    repair:     (1) Break the cycle using Laminar's built-in uniquely-owned recursive container `List(Elem)` over a non-recursive `Elem`; OR (2) flatten bounded-depth states into non-recursive `struct`/`enum` layers
    blind_spot: Enforces finite acyclic unboxed ADT template graphs (`G_adt`) at Stage 1; recursive procedure termination over `List(A)` is checked separately via `decreases` (`Stage 4`).
  ```
- **Case B — Acyclic Exponential Doubling DAG (`mono_blowup.lam`)**:
  ```lam
  struct D0(T) { a: T, b: T }
  struct D1(T) { a: D0(T), b: D0(T) }
  struct D2(T) { a: D1(T), b: D1(T) }
  struct D3(T) { a: D2(T), b: D2(T) }
  struct D4(T) { a: D3(T), b: D3(T) }
  struct D5(T) { a: D4(T), b: D4(T) }
  struct D6(T) { a: D5(T), b: D5(T) }
  struct D7(T) { a: D6(T), b: D6(T) }
  struct D8(T) { a: D7(T), b: D7(T) }
  struct D9(T) { a: D8(T), b: D8(T) }
  struct D10(T) { a: D9(T), b: D9(T) }
  struct D11(T) { a: D10(T), b: D10(T) }
  struct D12(T) { a: D11(T), b: D11(T) }

  proc huge(x: D12(Int)) -> Int { 0 }
  ```
- **Expected Rejection (`laminar check mono_blowup.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-MONO-DEPTH] mono_blowup.lam:15:14
    violation:  Monomorphization of `D12(Int)` exceeded static Stage-1 expansion cap (`MAX_MONO_LAYOUT_NODES = 4096`; caps: depth <= 32, instances <= 1024, layout nodes <= 4096).
    repair:     (1) Reduce generic type nesting depth or fan-out in `D12(Int)`; OR (2) store repeated elements in `List(T)` / `Buf` instead of unboxed exponentially nested structs
    blind_spot: Bounds Stage-1 compile-time monomorphization growth statically, not runtime C99 stack frame size on the target ABI.
  ```

### NEG-03: Per-Instantiation Linear Violations (`E-ADT-LINEAR-SHARED`, `E-ADT-LINEAR-FIELD-DROP`) & Nominal Generic Mismatch (`E-ADT-TYPE-MISMATCH`)

- **Case A — Sharing a Linear Generic Instantiation & Dropping a Linear Sibling (`linear_generic_bad.lam`)**:
  ```lam
  struct Pair(A, B) { first: A, second: B }
  struct SharedWrap(T) { val: !T }

  proc bad_share(p: !Pair(Int, Buf), w: SharedWrap(Pair(Int, Buf))) -> Int {
    p.first
  }

  proc bad_drop(p: Pair(Int, Buf)) -> Int {
    p.first
  }
  ```
- **Expected Rejection (`laminar check linear_generic_bad.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-LINEAR-SHARED] linear_generic_bad.lam:4:19
    violation:  Cannot apply `!` sharing modality to linear ADT `Pair(Int, Buf)` (`!Pair(Int, Buf)`): `Pair(Int, Buf)` contains linear field `second: Buf` (`¬Unrestricted`), and Laminar forbids reference-counted sharing of linear capabilities.
    repair:     (1) Borrow `Pair(Int, Buf)` linearly via a flow lens `x: Pair(Int, Buf) / Pair(Int, Buf)`; OR (2) freeze linear fields (e.g., via `freeze_buf`) into an unrestricted instantiation such as `Pair(Int, !Bytes)`
    blind_spot: Checks static `Unrestricted` modality of concrete ADT instantiations; runtime freezing invariants depend on explicit `freeze_buf` contracts.

  FAIL [E-ADT-LINEAR-SHARED] linear_generic_bad.lam:4:39
    violation:  Cannot apply `!` sharing modality to linear ADT `Pair(Int, Buf)` (`!Pair(Int, Buf)`) while instantiating `SharedWrap(Pair(Int, Buf))`: `Pair(Int, Buf)` contains linear field `second: Buf` (`¬Unrestricted`), and Laminar forbids reference-counted sharing of linear capabilities.
    repair:     (1) Instantiate `SharedWrap` with an `Unrestricted` type (e.g., `SharedWrap(Pair(Int, !Bytes))`); OR (2) remove `!` from `SharedWrap`'s field `val` and borrow via flow lens
    blind_spot: Checks static `Unrestricted` modality of concrete ADT instantiations; runtime freezing invariants depend on explicit `freeze_buf` contracts.

  FAIL [E-ADT-LINEAR-FIELD-DROP] linear_generic_bad.lam:9:3
    violation:  Owned field projection `p.first` on linear struct `Pair(Int, Buf)` would silently drop linear sibling field(s): `second: Buf`.
    repair:     (1) Destructure all linear fields explicitly via `let Pair { first, second } = p;` and consume or return `second`; OR (2) change parameter `p` to a flow borrow `p: Pair(Int, Buf) / Pair(Int, Buf)` and use `let Pair { first, .. } = ~p;`
    blind_spot: Enforces structural linear field preservation at Stage 1; downstream consumption of bound linear fields is verified by `λ_F⁰` (`Stage 2`) and `LPVM_L` (`Stage 5`).
  ```
- **Case B — Nominal Distinction on Layout-Identical Generic Instantiations (`nominal_generic_mismatch.lam`, `--diagnostics=json`)**:
  ```lam
  struct Pair(A, B) { first: A, second: B }
  struct Meters  { raw: Int }
  struct Seconds { raw: Int }

  proc expect_sec(p: Pair(Seconds, Int)) -> Int { p.second }

  proc bad_call(p: Pair(Meters, Int)) -> Int {
    expect_sec(p)
  }
  ```
- **Expected Rejection (`laminar check nominal_generic_mismatch.lam --diagnostics=json`, exit code `1`)**:
  ```json
  {"code":"E-ADT-TYPE-MISMATCH","location":{"file":"nominal_generic_mismatch.lam","start_line":8,"start_col":14,"end_line":8,"end_col":15},"violation":"Argument #1 of `expect_sec` expects nominal type `Pair(Seconds, Int)`, found `Pair(Meters, Int)` (generic ADT instantiations preserve nominal argument identity).","repair":["Construct a `Pair(Seconds, Int)` explicitly","update parameter `p` of `expect_sec` to accept `Pair(Meters, Int)`"],"blind_spot":"Checks nominal surface ADT compatibility prior to `Tensor`/`Sum` erasure; flow linearity and `Oct_≠` bounds run in Stages 2–5."}
  ```

### NEG-04: Pre-Fix `BUG-012` Fault Characterization & Cross-Module Generic `extern proc` α-Equivalence Rejection (`E-IMPORT-EXTERN-MISMATCH`)

- **Case A — Pre-Fix `BUG-012` Linear-Sum DCE Failure (`linear_result_dce.lam`)**:
  On `POS-02` (`linear_result_dce.lam`, or monomorphic `enum RouteCmd { Forward(Buf), DropNotice(Int) }` matching `RouteCmd::DropNotice(_) => 0`), **before** `C-052` applies `DCE-LinSumUnpack` in `crates/laminar-verify/src/dce.rs:1435`:
  - `laminar check linear_result_dce.lam` exits `0` (Stage-2 `λ_F⁰` and Stage-3 pre-DCE `LPVM_L` are valid).
  - `laminar verify linear_result_dce.lam` **fails in Stage 5** because Stage-4 DCE deletes `unpack_inr(r_1 ; err_0 : Int)`:
    ```text
    FAIL [E-LPVM-LINEAR-DROP] linear_result_dce.lam:9:1
      violation:  Linear register `r_1` (`Buf ⊕ Int`) in procedure `unwrap_or_zero` has 0 consumer(s) along path `false [!=(tag_0, 0)]` (expected exact single consumption `uses == 1`).
      repair:     Ensure every linear register is consumed exactly once along every branch path (fixed at compiler Stage 4 by `BUG-012` / `DCE-LinSumUnpack` in `crates/laminar-verify/src/dce.rs`)
    ```
  - **After `C-052` fixes `BUG-012`**, `laminar verify linear_result_dce.lam` exits `0` while any genuine user-level linear drop continues to fail in Stage 1 (`E-ADT-LINEAR-FIELD-DROP`) / Stage 2 (`E-FLOW-UNCONSUMED-LINEAR`) / Stage 5 (`E-LPVM-LINEAR-DROP`).
- **Case B — Cross-Module Generic `extern proc` Nominal Mismatch (`types.lam`, `a.lam`, `b.lam`)**:
  - `types.lam`:
    ```lam
    enum Result(T, E) { Ok(T), Err(E) }
    ```
  - `a.lam`:
    ```lam
    import "types.lam" exposing (Result);
    struct Meters { v: Int }
    extern proc parse_val(s: !Bytes) -> Result(Meters, Int);
    ```
  - `b.lam`:
    ```lam
    import "types.lam" exposing (Result);
    import "a.lam" exposing (Meters);
    struct Seconds { v: Int }
    extern proc parse_val(s: !Bytes) -> Result(Seconds, Int);
    ```
- **Expected Rejection (`laminar check b.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-EXTERN-MISMATCH] b.lam:4:1
    violation:  External declaration `extern proc parse_val` in `b.lam` conflicts with `extern proc parse_val` in `a.lam:3:1`: expected return type `types__Result(a__Meters, Int)`, found `types__Result(Seconds, Int)`.
    repair:     (1) Import `parse_val` from a single shared header module (`import "a.lam" exposing (parse_val);`) instead of redeclaring it; OR (2) align both `extern proc parse_val` declarations to identical parameter/return types and `requires`/`ensures` contracts
    blind_spot: Verifies cross-module consistency of `extern proc` declarations within `G_mod`, not soundness of the host implementation behind the foreign symbol.
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-019-1 (Generic / Parametric Procedures & Construction-Site Type-Argument Inference)**:
  `C-050` / `C-051` monomorphize generic `struct`/`enum` *data types* while keeping `proc` declarations monomorphic and requiring explicit type arguments at generic construction sites (`Pair(Int, Buf) { ... }`, `Result(Buf, Int)::Ok(b)`). Extending Stage 1 with monomorphized generic procedures (`proc swap(A, B)(p: Pair(A, B)) -> Pair(B, A)`) and local bidirectional inference for constructors with known target types (`let p: Pair(Int, Buf) = Pair { ... };`) is a clean Horizon 8+ Stage-1 follow-on with zero kernel changes.
- **Open Question OQ-019-2 (Heap-Boxed Linear Iso-Recursive Generic ADTs `Box(T)`)**:
  Because `G_adt` forbids all recursive ADT templates (including polymorphic recursion) to preserve unboxed stack/register layouts in `LPVM_L` and ISO C99, inductive generic trees such as `enum Tree(T) { Leaf(T), Node(Box(Tree(T)), Box(Tree(T))) }` require introducing a uniquely-owned linear heap box primitive `Box(T)` across `laminar-core`, `laminar-lpvm`, `laminar-verify`, and `laminar-codegen` (with `O(1)` deterministic `free()` and zero GC). Deferred to Horizon 8+.
- **Open Question OQ-019-3 (Higher-Kinded Type Parameters & Generic Reactor Templates)**:
  All type parameters in this specification have kind `*` (`PlainType`), and `reactor` declarations remain monomorphic (though they freely hold concrete generic ADT states, ports, and actions such as `state last : Option(Header)`). Parameterized reactors (`reactor RingBuffer(T)`) and higher-kinded type constructors (`F(T)`) are deferred to Horizon 8+.
- **Open Question OQ-019-4 (Generic ADT Names in Downstream Stage-2–5 Diagnostics & CLI `--arg`)**:
  Extending `OQ-015-4`, once Stage 1c erases `Pair(Int, Buf)` to `Int ⊗ Buf` and `Result(Buf, Int)` to `Buf ⊕ Int`, downstream Stage-2–5 diagnostics and `laminar run --arg` continue to display/parse structural `Tensor`/`Sum` values (`(1, buf)`, `inl(...)`, `inr(...)`). Preserving optional `MonoKey` debug tables on `ParsedSurfaceProgram` for pretty-printed CLI output is a clean `crates/laminar-cli/` follow-on.
- **Blind Spots**:
  1. **Nominal Erasure Boundary Beyond Stage 1**: Identical to `specs/015-surface-adts.md`, Stages 2–6 never see `Pair(A, B)` or `Result(T, E)`; Stage-2 `E-FLOW-*`, Stage-4 `E-VERIFY-*`, and Stage-5 `E-LPVM-*` diagnostics report erased `PlainType`s (`Buf ⊕ Int`) alongside the original source `Span`.
  2. **Monomorphization Code-Size Multiplication Bound**: Distinct concrete instantiations (`Result(Buf, Int)`, `Result(Header, Int)`, `Result(Pair(Int, Buf), !Bytes)`) share no boxed representation and emit distinct `lam_ty_<slug>_t` C99 structs; `MAX_MONO_INSTANCES = 1024` and `MAX_MONO_LAYOUT_NODES = 4096` bound compile-time blowup statically, but do not measure final target-ABI stack frame bytes (`sizeof`).
  3. **No `Oct_≠` Relational Field Summaries Across Packed Generic ADTs**: `Oct_≠` verifies arithmetic and `len` invariants on unpacked bindings inside `match` arms and `let Pair { ... } = p;`, but does not track scalar inequalities stored *inside* an opaque `Pair(Int, Buf)` parameter across procedure call boundaries (`OQ-015-2`).
  4. **Scope of `DCE-LinSumUnpack` (`BUG-012`)**: Retaining `UnpackInl`/`UnpackInr` whenever `sum_in` is linear closes the dead-unrestricted-arm linear-drop hole on sums while relying on `crates/laminar-lpvm/src/verify.rs` (`TV-1`–`TV-4`) as the independent Stage-5 translation-validation oracle for every other DCE rewrite (`DCE-PureObserver`, `DCE-CarrierId`, `DCE-LinGuard`).
