# Specification 015: Surface Named `struct` & `enum` Algebraic Data Types Elaborated onto Unboxed `Tensor`/`Sum`

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-004`, `DEC-007`, `DEC-008`), `docs/roadmap.md` (Bridge 4), `specs/001-flow-to-lpvm.md`, `specs/004-surface-and-pipeline.md`, `specs/005-module-imports.md`, and `specs/012-c99-codegen.md` establish Laminar's three verified pillars—Flow Typing (`λ_F⁰`), zero-backtracking Typed LPVM (`LPVM_L`) with ISO C99 native codegen, and deterministic superdense Reactors (`Reactor⁰`). Through Horizon 5 (`C-000`–`C-040`), however, `.lam` programs must encode domain records and tagged protocol states manually as anonymous binary tuples (`Int * (Int * Buf)`) and nested sums (`1 + (Buf + (Int * !Bytes))`), forcing AI agents and human auditors to track positional `fst`/`snd` indices and `inl`/`inr` nesting depths by hand.

Adding algebraic data types to a linear, verified systems compiler naively creates two severe hazards:

1. **Kernel Bloat & Soundness Surface Expansion**: Introducing nominal ADT instructions into `LPVM_L`, `Oct_≠` Horn verification, or C99 codegen would enlarge the trusted single-consumer verifier (`crates/laminar-lpvm/src/verify.rs`) and duplicate layout/marking logic across `crates/laminar-verify/` and `crates/laminar-codegen/`.
2. **Grammar Ambiguity & Linear Escape Holes**: Mainstream `struct`/`enum`/`match` syntaxes introduce `if cond { ... }` vs. `Struct { ... }` parsing ambiguities, silently drop linear sibling fields during `.field` projections or `_` wildcards, permit `!`-sharing of linear capabilities (forcing hidden reference counting), or allow unboxed recursive types with infinite stack layout (`sizeof`).

This specification (card `C-041`, implemented in `C-044` strictly within `crates/laminar-syntax/` and showcased end-to-end in `C-047`) eliminates manual tuple/sum boilerplate with **zero kernel growth**:

1. **Unambiguous `LL(1)` Surface Grammar** for top-level `struct` and `enum` declarations (supporting unit, tuple, and named-field variants), construction literals, owned/borrowed field projection (`.field`, `~u.field`), owned/borrowed struct destructuring (`let S { ... } = ...`), and exhaustive owned/borrowed `match` expressions—with zero ambiguity against existing `.lam` syntax.
2. **Exact Compositional Linearity, Field-Consumption, `!`-Sharing, and Recursive-Type Rules** matching `λ_F⁰`'s `Unrestricted(A)` predicate (`crates/laminar-core/src/types.rs`), rejecting linear field drops (`E-ADT-LINEAR-FIELD-DROP`), `!`-shared linear ADTs (`E-ADT-LINEAR-SHARED`), and infinite unboxed cycles (`E-ADT-RECURSIVE-TYPE`) before IR lowering.
3. **Deterministic Stage-1 Elaboration onto Existing Unboxed `Tensor`/`Sum` IR** (`specs/012-c99-codegen.md` §2.2), lowering exhaustive `match` directly to right-nested `CaseSum`/`CaseSumLens` cascades that emit complementary `switch_cmp` guard trees (`T02`) and capability-threading `inspect_tag` (`T05`), with **zero changes** to `crates/laminar-lpvm/`, `crates/laminar-verify/`, `crates/laminar-flow/`, `crates/laminar-reactor/`, `crates/laminar-pipeline/`, or `crates/laminar-codegen/`.
4. **First-Class Multi-File Module Visibility (`specs/005-module-imports.md`) & `Reactor⁰` Interoperability**, placing `struct`/`enum` in `Exports(v)` / `Env_top(u)` with prefix-free `slug(stem)__name` canonicalization, nominal type preservation across modules, and full compatibility with reactor `state` initializers, `OutLin`/`OutShare` ports, actions, and C99 tag-epoch `!Bytes` retention (`specs/014-c99-epoch-reclamation.md`).
5. **Fifteen Collision-Free Structured `E-ADT-*` Diagnostics** paired with worked `POS-01`..`POS-04` derivations and `NEG-01`..`NEG-04` counterexamples.

---

## Formalism & Design

### 1. Zero-Kernel-Growth Architecture (`crates/laminar-syntax/` Seam)

All surface ADT parsing, module visibility, nominal typechecking, exhaustiveness/linearity analysis, and structural elaboration execute inside **Stage 1 (`crates/laminar-syntax/`)** prior to constructing `ProgramUnit`:

```text
  .lam UTF-8 source(s) (single file or G_mod package)
         │
         ▼
  [Stage 1a: Lex & LL(1) Parse]          crates/laminar-syntax/src/{lexer,parser,surface}.rs
         │  • New keywords: `struct`, `enum`, `match`; new tokens: `::`, `..`
         │  • Produces SurfaceProgram with SurfaceStructDecl, SurfaceEnumDecl,
         │    SurfaceType, SurfaceExpr, SurfaceLensExpr (preserving nominal ADT names)
         ▼
  [Stage 1b: G_mod Visibility & Link]    crates/laminar-syntax/src/loader.rs
         │  • Extends TopDeclKind with `Struct` and `Enum` in `Exports(v)` / `Env_top(u)`
         │  • Canonicalizes non-root ADTs via `slug(stem)__name` (disjoint private ADTs)
         │  • Resolves nominal ADT references per module (zero transitive re-exports)
         ▼
  [Stage 1c: ADT Graph & Elaboration]    crates/laminar-syntax/src/elaborate.rs (+ ADT pass)
         │  • Checks E-ADT-* (cycles, duplicates, nominal equality, exhaustiveness, linearity)
         │  • Erases every `struct`/`enum` onto unit-safe `Tensor` (`*`) / `Sum` (`+`)
         │  • Lowers `match` -> right-nested `CaseSum`/`CaseSumLens` (`T02`, `T05`)
         │  • Evaluates constant unrestricted ADT reactor `state` initializers -> `RtVal`
         ▼
  [Stages 2–6: 100% UNCHANGED KERNEL]
         • `crates/laminar-flow/`     (λ_F⁰ bidirectional flow check + LPVM_L lowering)
         • `crates/laminar-reactor/`  (γ_N causality, OutLin/OutShare, step_tag)
         • `crates/laminar-verify/`   (Oct_≠ Horn verification, OverflowSafeSet, 2-phase DCE)
         • `crates/laminar-lpvm/`     (Stage-5 TV-1..TV-4 linear single-consumer kernel & eval)
         • `crates/laminar-codegen/`  (Unboxed C99 Tensor/4-case Sum & tag-epoch marking)
```

Because `crates/laminar-lpvm/` and `crates/laminar-verify/` remain untouched, the **Post-Optimization Translation Validation Theorem** (`specs/004-surface-and-pipeline.md` §4) continues to independently verify exact linear single-consumption (`TV-4`, `uses(v, π) == 1`) on every lowered ADT register without trusting the Stage-1 ADT elaborator.

---

### 2. Lexical Extension & Zero-Ambiguity `LL(1)` Surface Grammar

#### 2.1 Reserved Keywords & Maximal-Munch Tokens (`crates/laminar-syntax/src/lexer.rs`)

This specification extends `specs/004-surface-and-pipeline.md` §2.2 and `specs/005-module-imports.md` §1.1 with **three case-sensitive reserved keywords** (forbidden as `Ident`):

```text
enum    match    struct
```

And **two two-character punctuation tokens** added to the maximal-munch table before single-character `:` and `.`:

| Lexeme | `TokenKind` | Role | Backwards Compatibility |
| :--- | :--- | :--- | :--- |
| `"::"` | `ColonColon` | Qualified enum variant path `EnumName::Variant` | Zero conflict (`:` only separates `name: Type` or precedes `=` in `:=`). |
| `".."` | `DotDot` | Struct/variant rest pattern `let S { f, .. } = ...` | Zero conflict (`.lam` has no float/range syntax; `"../a.lam"` lexes inside `ImportPathLit`). |

All existing `.lam` keywords, operators, Unicode synonyms (`⊗`, `⊕`, `∧`), `b"..."` byte literals (`specs/006-byte-literals.md`), and `"..."` import paths (`specs/005-module-imports.md`) remain unchanged.

#### 2.2 Top-Level `struct` & `enum` Declarations (`LL(1)`)

`TopDecl` in `specs/005-module-imports.md` §1.2 extends to:

```ebnf
Program       ::= ImportDecl* TopDecl* EOF

TopDecl       ::= StructDecl
                | EnumDecl
                | ContractClause* ( ExternDecl | ProcDecl )
                | ReactorDecl

StructDecl    ::= "struct" Ident "{" FieldDeclList? "}"
FieldDeclList ::= FieldDecl ( "," FieldDecl )* ","?
FieldDecl     ::= Ident ":" PlainType

EnumDecl      ::= "enum" Ident "{" VariantList? "}"
VariantList   ::= VariantDecl ( "," VariantDecl )* ","?
VariantDecl   ::= Ident VariantPayload?
VariantPayload::= "(" PlainTypeList? ")"              // tuple variant, e.g. Data(Int, Buf)
                | "{" FieldDeclList? "}"              // named-field variant, e.g. Fault { code: Int, msg: !Bytes }
PlainTypeList ::= PlainType ( "," PlainType )* ","?
```

- **Zero-Backtracking Top-Level Dispatch**: `FIRST(StructDecl) = {"struct"}`, `FIRST(EnumDecl) = {"enum"}`, `FIRST(ReactorDecl) = {"reactor"}`, `FIRST(ContractClause*) = {"requires", "ensures", "decreases"}`, `FIRST(ExternDecl) = {"extern"}`, `FIRST(ProcDecl) = {"proc"}`. All six alternatives have pairwise-disjoint single-token `FIRST` sets.
- **No Contract Clauses on ADTs**: Preceding `struct` or `enum` with `requires`/`ensures`/`decreases` fails at parse time with `E-PARSE-UNEXPECTED-TOKEN` (expecting `extern proc` or `proc` after contract clauses).
- **No Flow Slashes Inside ADT Fields/Variants**: Because `FieldDecl` and `PlainTypeList` parse `PlainType` (never `ParamType`), illegal nested flow types such as `struct Bad { b: Buf / Buf }` are ungrammatical by construction (`specs/004-surface-and-pipeline.md` §3.2).
- **Empty Enum & Empty Tuple Payload Rules**:
  - `enum Empty {}` parses cleanly into `SurfaceEnumDecl { variants: vec![] }` so Stage 1c emits targeted **`E-ADT-EMPTY-ENUM`** with a concrete repair rather than a generic token error.
  - Empty tuple payload `V()` and empty struct payload `V {}` normalize identically to unit payload (`1`), matching bare `V` (while preserving declared variant payload kind for `E-ADT-FIELD-MISMATCH` / `E-ADT-ARITY-MISMATCH` checking: unit `V` takes neither `(...)` nor `{...}`, tuple `V(...)` takes `(...)`, and struct-variant `V { ... }` takes `{...}`).
- **Type Reference Syntax (`AtomType`)**: No change to `AtomType` (`specs/004-surface-and-pipeline.md` §3.2)! A declared or imported `struct S` or `enum E` is referenced as bare `Ident` in `AtomType`—so `S`, `!S`, `S / S`, `Maybe(S)`, `List(S)`, `S * E`, `Fn(S, E)` all parse with zero grammar changes. Applying type-argument syntax `S(Int)` to a non-parameterized ADT name fails cleanly in Stage 1c with **`E-ADT-UNKNOWN-TYPE`** (generic/polymorphic ADTs are deferred to `OQ-015-1`).

#### 2.3 Expressions, Struct/Enum Construction, Field Access, Destructuring & `match` (`LL(1)`)

To eliminate the classic `if flag { ... }` / `match scrut { ... }` vs. `StructName { ... }` ambiguity without backtracking or lexer feedback, expression parsing is parameterized by one lexical boolean flag `allow_struct_lit ∈ {true, false}`:
- `allow_struct_lit = false` at the top level of: `if <cond> { ... }`, `case <scrut> { ... }`, `match <scrut> { ... }`, and `lens (v: T) <- <get_expr> { ... }`.
- `allow_struct_lit = true` everywhere else—including inside `(...)`, call arguments `f(...)`, struct/variant field values, `let` RHS, `:=` RHS, block items, `match`/`case` arm bodies, and reactor `state` initializers. (Writing a struct literal directly as a `match` or `if` scrutinee simply parenthesizes it: `match (Wrap { x: 1 }) { ... }`.)

```ebnf
Stmt          ::= "let" "(" BindIdent "," BindIdent ")" "=" ( LensRef | Expr ) StmtSep
                | "let" Ident "{" FieldPatList? "}" "=" ( LensRef | Expr ) StmtSep  // struct destructuring
                | "let" BindIdent "=" Expr StmtSep
                | "assert" AddExpr CmpOp AddExpr ";"
                | "assert_cmp" CmpOp "(" Expr "," Expr ")" ";"
                | Expr ";"?                                   // `;` optional after braced if/case/match

StmtSep       ::= ";" | "in"

PrefixExpr    ::= "!" PrefixExpr
                | "-" PrefixExpr
                | PostfixExpr

PostfixExpr   ::= PrimaryExpr ( "." Ident )*                  // left-associative value field access

PrimaryExpr   ::= ... existing specs/004 & specs/006 alternatives ...
                | MatchExpr
                | Ident "::" Ident VariantInitSuffix?         // enum variant constructor
                | Ident "{" FieldInitList? "}"                // struct literal (iff allow_struct_lit)
                | Ident "(" CallArgList? ")"                  // proc call or local closure apply
                | Ident                                       // variable

VariantInitSuffix ::= "(" ExprList? ")"                       // tuple variant: E::Data(1, b)
                    | "{" FieldInitList? "}"                  // struct variant (iff allow_struct_lit)

ExprList      ::= Expr ( "," Expr )* ","?

FieldInitList ::= FieldInit ( "," FieldInit )* ","?
FieldInit     ::= Ident ( ":" Expr )?                         // `x` is shorthand for `x: x`

FieldPatList  ::= ".." ","?                                   // ignore/preserve all fields
                | FieldPat ( "," FieldPat )* ( "," ".." )? ","?
FieldPat      ::= Ident ( ":" BindIdent )?                    // `x` is shorthand for `x: x`

MatchExpr     ::= "match" ( LensRef | Expr[allow_struct_lit=false] ) "{" MatchArmList "}"
MatchArmList  ::= MatchArm ( "," MatchArm )* ","?
MatchArm      ::= MatchPat "=>" Expr[allow_struct_lit=true]
MatchPat      ::= "_"
                | Ident "::" Ident MatchPatPayload?
MatchPatPayload ::= "(" BindIdentList? ")"                    // tuple variant pattern
                  | "{" FieldPatList? "}"                     // struct variant pattern
BindIdentList ::= BindIdent ( "," BindIdent )* ","?

LensRef       ::= "~" LensBase ( "." Ident )*                 // field lens projection `~f.header.version`
LensBase      ::= "fst" "(" LensRef ")"
                | "snd" "(" LensRef ")"
                | Ident "(" CallArgList? ")"
                | Ident
                | "(" LensExpr ")"
```

#### 2.4 Proof of Strict `LL(1)` / 2-Token Bounded Lookahead Disjointness

Every branch in the extended grammar is decided deterministically with `peek` (and `peek_next` only at the three already-established 2-token sites):

1. **`let` Statement Dispatch** (after consuming `let`):
   - `peek == "("` $\Rightarrow$ existing pair destructuring `let (a, b) = ...`.
   - `peek == Ident` and `peek_next == "{"` $\Rightarrow$ struct destructuring `let S { ... } = ...`.
   - Otherwise (`peek == "_"` or `peek == Ident` with `peek_next != "{"`) $\Rightarrow$ existing `let x = ...`.
   *(Identical lookahead bound to existing `()` and `fst(` checks in `crates/laminar-syntax/src/parser.rs`.)*
2. **`PrimaryExpr` Leading `Ident` Dispatch** (after consuming `Ident`):
   - `peek == "::"` $\Rightarrow$ enum variant constructor `E::V...` (after consuming `V`, dispatch on `"("`, `"{"` if `allow_struct_lit`, else unit `E::V`).
   - `peek == "{"` and `allow_struct_lit == true` $\Rightarrow$ struct literal `S { ... }`.
   - `peek == "("` $\Rightarrow$ call / closure apply `f(...)`.
   - Otherwise $\Rightarrow$ variable `Ident` (followed by optional `.field` projections in `PostfixExpr`).
3. **`if` / `case` / `match` / `lens` Header Safety**:
   - Because `allow_struct_lit == false` in `if cond { ... }`, `case scrut { ... }`, `match scrut { ... }`, and `lens (v: T) <- get_expr { ... }`, `Ident` followed by `{` terminates `PrimaryExpr` immediately as `Var(Ident)` and leaves `{` for the enclosing construct's body.
   - Because `MatchExpr` is braced (`match ... { ... }`), `parse_block_items` treats `MatchExpr` identically to `If` and `CaseSum`—allowing a subsequent statement in a block without requiring a trailing `;`.
4. **`LensRef` Field Projection vs. `Reactor⁰` Child Port Capability (`~child.port`)**:
   - `LensRef` parses `~` followed by `LensBase` and zero or more `.field` projections (`~x`, `~x.a.b`, `~fst(~p).body`, `~nth_buf(~xs, i).header`).
   - Inside a `proc`, every `.field` suffix on `LensRef` is unambiguously a struct field lens projection.
   - Inside a `reaction` body, `~c.p` occurring as the **first argument** of capability intrinsic `send(~c.p, v)`, `omit(~c.p)`, or `set(~c.p, v)` where `c` is a declared `child c = R;` of the enclosing reactor and `c.p` is a declared `effect` port resolves to `PortRef::Child { child: c, port: p }` (preserving 100% compatibility with `specs/004-surface-and-pipeline.md` §3.5 and `examples/bytes_router/`); all other `~base.field...` expressions (such as `append_int(~state_var.body, 1)` or `~state_var.magic := 9`) elaborate as struct field lenses.
5. **Missing-`~` Guard Preservation (`E-PARSE-MISSING-TILDE`)**:
   - Because `PostfixExpr` parses `s.field` as a value expression, writing `s.field := 42` without `~` hits `ColonEq` immediately after `PostfixExpr` and triggers `E-PARSE-MISSING-TILDE` proposing `~s.field := 42` automatically.

---

### 3. Type Graph Validation, Compositional Linearity, `!`-Sharing & Field-Consumption Rules

#### 3.1 Built-In Type Name Reservation & Duplicate Checking

Let $\mathcal{B}_{\text{res}}$ denote the fixed set of built-in non-keyword resource/special type names recognized by `crates/laminar-lpvm/` and `crates/laminar-codegen/`:

$$\mathcal{B}_{\text{res}} = \{ \texttt{Buf},\, \texttt{Bytes},\, \texttt{Handle},\, \texttt{OpenHandle},\, \texttt{ClosedReceipt},\, \texttt{List},\, \texttt{Zip},\, \texttt{ZipNth},\, \texttt{Fn} \}$$

- Declaring `struct T { ... }` or `enum T { ... }` with $T \in \mathcal{B}_{\text{res}}$ fails in Stage 1c with **`E-ADT-RESERVED-TYPE-NAME`**. (Keywords `Int`, `Bool`, `Maybe` are already rejected by `E-PARSE-UNEXPECTED-TOKEN`.)
- Any duplicate field name within a `struct` declaration, a struct-style `enum` variant, a struct/variant literal, or a struct/variant pattern fails with **`E-ADT-DUPLICATE-FIELD`**.
- Any duplicate variant name within an `enum` declaration fails with **`E-ADT-DUPLICATE-VARIANT`**.
- Declaring `enum E {}` with `0` variants fails with **`E-ADT-EMPTY-ENUM`**.
- Any `AtomType` identifier $T$ not in $\mathcal{B}_{\text{res}}$ must resolve to a `TopDeclKind::Struct` or `TopDeclKind::Enum` binding in the enclosing module's `Env_top(u)`, else Stage 1c emits **`E-ADT-UNKNOWN-TYPE`** (proposing an explicit `import "..." exposing (T);` when $T$ is exported by another module in `G_mod`).

#### 3.2 Acyclic Unboxed ADT Graph `G_adt` (`E-ADT-RECURSIVE-TYPE`)

Define the directed type-dependency graph $G_{\text{adt}} = (V_{\text{adt}}, E_{\text{adt}})$ over all canonical `struct` and `enum` definitions across the linked package:
- $V_{\text{adt}}$ is the set of canonical ADT names `canon(u, T)`.
- Edge $(A, B) \in E_{\text{adt}}$ exists iff any field type (of `struct A`) or variant payload type (of `enum A`) syntactically mentions canonical ADT $B$ anywhere inside its `SurfaceType` AST—including through `Tensor`, `Sum`, `Maybe`, `Shared` (`!`), `Fn`, `List(...)`, or `Zip(...)`.

Stage 1c runs a deterministic 3-color DFS (`White`/`Gray`/`Black`) over $G_{\text{adt}}$ in canonical sorted order. Any back-edge $(A, B)$ to a `Gray` ancestor emits **`E-ADT-RECURSIVE-TYPE`** reporting the exact cycle chain `B -> ... -> A -> B`.

- **Why Recursion Through `List(A)` Is Also Rejected in Stage 1**: In `LPVM_L` and ISO C99 (`crates/laminar-lpvm/src/prim.rs`, `crates/laminar-codegen/src/types.rs`), `List(T)` embeds the formatted structural expansion of `T` inside `PlainType::Resource(format!("List({T})"))` and generates a distinct `typedef struct lam_list_<slug>_node` per concrete element type. A cyclic definition `struct Tree { children: List(Tree) }` has no finite `PlainType` expansion without introducing nominal iso-recursive heap boxes into `laminar-core`/`laminar-lpvm`/`laminar-codegen` (deferred to `OQ-015-1`). Non-recursive `List(Node)` (where `Node` does not transitively mention `Node`) expands finitely and works seamlessly.
- **Topological Elaboration Order**: When $G_{\text{adt}}$ is acyclic, 3-color DFS yields a post-order sequence `T_topo` where every referenced ADT is elaborated into its `PlainType` before any ADT that embeds it.

#### 3.3 Compositional `Unrestricted(ADT)` Modality & `!`-Sharing Boundary

Extending `specs/001-flow-to-lpvm.md` §1.1 and `PlainType::is_unrestricted()` (`crates/laminar-core/src/types.rs`):

$$\mathrm{Unrestricted}(\texttt{struct } S \{ f_1 : T_1, \dots, f_k : T_k \}) \iff \bigwedge_{i=1}^{k} \mathrm{Unrestricted}(T_i)$$

$$\mathrm{Unrestricted}(\texttt{enum } E \{ V_0(P_0), \dots, V_{n-1}(P_{n-1}) \}) \iff \bigwedge_{i=0}^{n-1} \mathrm{Unrestricted}(P_i)$$

where an empty field list (`k = 0`) or unit variant payload (`P_i = 1`) satisfies `Unrestricted(1) = true`.

- **Exact Soundness Identity**: Because `PlainType::is_unrestricted()` distributes conjunctively over `Tensor` and `Sum` (`lhs.is_unrestricted() && rhs.is_unrestricted()`) and holds for `Scalar(Unit)`, the Stage-1 surface modality equals the elaborated `LPVM_L` modality by structural induction:
  $$\forall \tau \in \text{SurfaceType}.\quad \mathrm{Unrestricted}_{\text{surf}}(\tau) \iff \llbracket \tau \rrbracket.\text{is\_unrestricted}()$$
- **Rules for `!`-Promotion and Sharing (`E-ADT-LINEAR-SHARED`)**:
  1. **Unrestricted ADT (`Unrestricted(A) == true`)**: `A` already supports contraction (multiple reads), weakening (silent scope-exit drop), and `OutShare(A)` multicast in reactors without needing `!`. Writing `!A` in type position or `!expr` in expression position is permitted, and Stage-1 erasure **peels redundant `!` on unrestricted ADTs directly** (`⟦!A⟧ = ⟦A⟧` and `⟦!expr⟧ = ⟦expr⟧`, while keeping `PlainType::Shared` intact for `!Bytes`, `!Fn(...)`, and non-ADT `!T`). Because `crates/laminar-flow/src/check.rs:995` (`LetPair`) and `crates/laminar-flow/src/check.rs:1280` (`CaseSum`) require bare `PlainType::Tensor` / `PlainType::Sum` and `λ_F⁰` has no `Unshare` expression node, peeling redundant `!` at Stage 1 allows `h.ver`, `let Header { .. } = h`, and `match` on `!A` to check and lower cleanly through untouched `crates/laminar-flow/`, `crates/laminar-lpvm/`, and `crates/laminar-codegen/`.
  2. **Linear ADT (`Unrestricted(A) == false`)**: Because `A` contains at least one linear capability (`Buf`, `Handle`, `List(...)`, `Fn(...)`, or a nested linear ADT), writing `!A` in type position or promoting `!expr` where `expr : A` is **statically forbidden** with **`E-ADT-LINEAR-SHARED`**. Sharing a linear ADT would require runtime reference counting, violating Laminar's zero-GC, zero-refcount linear invariant (`specs/012-c99-codegen.md` §2.5). Repair: either borrow via flow lens `A / A` (`~a`), or explicitly freeze linear fields (e.g., `freeze_buf(b) -> !Bytes`) into an unrestricted sibling `struct`.

#### 3.4 Field Consumption & Borrow-Lens Preservation Rules

Let `struct S { f_1: T_1, ..., f_k: T_k }` and `enum E { V_0(P_0), ..., V_{n-1}(P_{n-1}) }`:

| Operation | Owned Mode (`e : S` / `e : E`) | Borrowed Lens Mode (`~u : S / S` / `~u : E / E`) |
| :--- | :--- | :--- |
| **Whole-value use** | Moves `e` (`e ↦ e†`) if `¬Unr(S)`; copies `e` if `Unr(S)`. | Locks base variable(s) of `~u` for scope of borrow; must restore exact nominal type `S` (or `E`) on exit. |
| **Field projection** (`e.f_i` vs. `~u.f_i`) | Valid **iff** $\forall j \neq i.\; \mathrm{Unrestricted}(T_j)$. Consumes `e` if `¬Unr(S)` (dropping unrestricted siblings); rejects with **`E-ADT-LINEAR-FIELD-DROP`** if any sibling $T_j$ is linear. | Always valid for any non-unit field $f_i$ (linear or unrestricted); focuses on `T_i / T_i` via `Fst`/`Snd` composition; chained `~u.f.g` supported. |
| **Field swap** (`~u.f_i := v`) | N/A (`E-PARSE-MISSING-TILDE` without `~`). | Requires nominal `typeof(v) == T_i` (else **`E-ADT-TYPE-MISMATCH`**); swaps field in place and returns displaced old value of type `T_i` (which must be consumed if `¬Unr(T_i)`). |
| **Struct destructuring** (`let S { pats } = ...`) | Consumes `e` if `¬Unr(S)`. Every linear field `f_i` **must** bind to a named identifier (discarding via `f_i: _` or omitting via `..` fails with **`E-ADT-LINEAR-FIELD-DROP`**). | Locks `~u`; binds every named field as a `LensFocus` (mutable via `~x`, must exit live at type `T_i`). Fields matched by `_` or omitted via `..` remain **untouched in place** (even if linear!) and repack automatically on block exit. |
| **`match` wildcards** (`_`, `E::V(_)`, `E::V { f, .. }`) | Valid **iff** every discarded variant payload or omitted field is `Unrestricted`; discarding any linear payload/field fails with **`E-ADT-LINEAR-FIELD-DROP`**. | Always valid! Discarded variants and `_`/`..` fields remain **untouched in place** via synthetic focus bindings and repack unchanged into `~u` at arm exit. |

- **Unit-Typed Field Lens Boundary**: Because `1`-typed fields are erased from the `Tensor` spine (§4.1), borrowing a `1`-typed field via `~u.unit_field` is rejected with **`E-ADT-TYPE-MISMATCH`** (unit fields carry zero runtime state; access them via `let S { unit_field, .. } = ~u;` or `e.unit_field` instead).

---

### 4. Deterministic Structural Elaboration & Exhaustive `match` Lowering

#### 4.1 Unit-Safe Product Packing (`pack_fields_ty`) & Type Erasure `⟦τ⟧`

`crates/laminar-flow/src/check.rs` (`ExprKind::Pair`), `crates/laminar-lpvm/src/verify.rs` (`TV-1`, `E-LPVM-UNIT-REG`), and `crates/laminar-codegen/src/types.rs` (`E-CODEGEN-UNSUPPORTED`) forbid `Scalar(Unit)` (`1`) as a component of `PlainType::Tensor(A, B)` while explicitly supporting `1` in all four cases of `PlainType::Sum(A, B)` (`specs/012-c99-codegen.md` §2.2). Therefore, product packing erases unit-typed fields deterministically before right-folding `Tensor`:

Given field list $[(f_0, T_0), \dots, (f_{k-1}, T_{k-1})]$, define the ordered live (non-unit) subsequence:

$$F_{\text{live}} = \bigl[\, (f_i,\, \llbracket T_i \rrbracket) \;\big|\; 0 \le i < k,\; \neg \llbracket T_i \rrbracket.\text{is\_unit\_erased}() \,\bigr] = \bigl[\, (g_0, U_0), \dots, (g_{m-1}, U_{m-1}) \,\bigr]$$

Then the packed product type is:

$$\mathrm{pack\_fields\_ty}(F) = \begin{cases} 1 & \text{if } m = 0 \\ U_0 & \text{if } m = 1 \\ U_0 \otimes \bigl(U_1 \otimes \dots \otimes (U_{m-2} \otimes U_{m-1})\dots\bigr) & \text{if } m \ge 2 \end{cases}$$

And the full structural type erasure $\llbracket \tau \rrbracket : \text{SurfaceType} \to \text{PlainType}$ is:

1. **Struct**: $\llbracket \texttt{struct } S \{ F \} \rrbracket = \mathrm{pack\_fields\_ty}(F)$.
   - `struct Empty {}` $\mapsto$ `1` (erased to `0` LPVM registers).
   - `struct Seq { raw: Int }` $\mapsto$ `Int` (unboxed 0-overhead newtype).
   - `struct Frame { magic: Int, ver: Int, body: Buf }` $\mapsto$ `Int ⊗ (Int ⊗ Buf)`.
2. **Enum** (`n >= 1` variants $V_0, \dots, V_{n-1}$ with payload types $P_i = \mathrm{pack\_fields\_ty}(\text{fields}(V_i))$):
   $$\llbracket \texttt{enum } E \{ V_0, \dots, V_{n-1} \} \rrbracket = \begin{cases} P_0 & \text{if } n = 1 \\ P_0 \oplus \bigl(P_1 \oplus \dots \oplus (P_{n-2} \oplus P_{n-1})\dots\bigr) & \text{if } n \ge 2 \end{cases}$$
   Define right-suffix types $\mathrm{Suffix}_E(n - 1) = P_{n-1}$ and $\mathrm{Suffix}_E(i) = P_i \oplus \mathrm{Suffix}_E(i + 1)$ for $0 \le i < n - 1$, so $\llbracket E \rrbracket = \mathrm{Suffix}_E(0)$.
3. **Homomorphic Recurrence on Compound Types**:
   - $\llbracket A \otimes B \rrbracket = \llbracket A \rrbracket \otimes \llbracket B \rrbracket$, $\llbracket A \oplus B \rrbracket = \llbracket A \rrbracket \oplus \llbracket B \rrbracket$,
   - $\llbracket !A \rrbracket = \llbracket A \rrbracket$ when $A$ (after peeling nested `!`) is an unrestricted `struct`/`enum` (and likewise $\llbracket !e \rrbracket = \llbracket e \rrbracket$ in expression position when $e$ has unrestricted ADT type, ensuring `LetPair`/`CaseSum` in untouched `crates/laminar-flow/` see bare `Tensor`/`Sum`); otherwise $\llbracket !A \rrbracket = !\llbracket A \rrbracket$ (preserving `!Bytes`, `!Fn(...)`, and non-ADT `!T`),
   - $\llbracket \texttt{List}(A) \rrbracket = \texttt{Resource}(\text{"List("} \Vert \llbracket A \rrbracket \Vert \text{")"})$, $\llbracket \texttt{Zip}(A) \rrbracket = \texttt{Resource}(\text{"Zip("} \Vert \llbracket A \rrbracket \Vert \text{")"})$,
   - $\llbracket \texttt{Fn}(\vec{P}, R) \rrbracket = \texttt{Fn}(\llbracket \vec{P} \rrbracket, \llbracket R \rrbracket)$.

**C99 Layout Invariant (`specs/012-c99-codegen.md` §2.2)**:
- Every `Tensor(A, B)` produced by $\mathrm{pack\_fields\_ty}$ satisfies $\neg A.\text{is\_unit\_erased}() \wedge \neg B.\text{is\_unit\_erased}()$, guaranteeing `validate_type` succeeds in `crates/laminar-codegen/src/types.rs` and `TV-1` succeeds in `crates/laminar-lpvm/src/verify.rs`.
- Every `Sum(P_i, Suffix_E(i+1))` maps directly onto `specs/012-c99-codegen.md` §2.2's four unit-erased layouts (`BothUnit` for `1 + 1`, `LeftUnit` for `1 + B`, `RightUnit` for `A + 1`, `General` for `A + B`) with zero empty C99 structs/unions, zero heap allocations for the ADT shell, and automatic `!Bytes` root marking via `lam_mark_<slug>` (`specs/014-c99-epoch-reclamation.md`).

#### 4.2 Elaboration Equations for Structs, Field Lenses & Enum Constructors

All synthetic temporaries minted by Stage 1c use a reserved deterministic prefix `__adt_<k>` (monotonically numbered per procedure/reaction) that cannot collide with user identifiers (or check against lexical scope).

1. **Struct / Named-Variant Construction** (`S { f_{\pi(0)}: e_0, ..., f_{\pi(k-1)}: e_{k-1} }`):
   - Validate all fields exist (`E-ADT-UNKNOWN-FIELD`), none repeat (`E-ADT-DUPLICATE-FIELD`), none are missing (`E-ADT-FIELD-MISMATCH`), and each `e_j` matches the nominal declared field type (`E-ADT-TYPE-MISMATCH`).
   - **Evaluation Order (Left-to-Right Source Order)**: Bind field expressions in written source order via sequential `ExprKind::Let` (`let __adt_f_j = e_j;`, or `let _ = e_j;` for unit-erased fields so side-effects/flow mutations on unit expressions still execute in written source order!).
   - **Packing (Canonical Declared Field Order)**: Pack the `m` live temporaries `[t_0, ..., t_{m-1}]` in **declared** `F_live` order:
     - `m == 0` $\Rightarrow$ `ExprKind::Unit` (`()`)
     - `m == 1` $\Rightarrow$ `ExprKind::Var(t_0)`
     - `m >= 2` $\Rightarrow$ right-associated `Pair(t_0, Pair(t_1, ... Pair(t_{m-2}, t_{m-1})...))`.
2. **Enum Variant Construction** (`E::V_i(...)`):
   - Elaborate the variant payload `p_expr` via step 1 (for named-field variants) or positional left-to-right tuple packing (for tuple variants, checking `E-ADT-ARITY-MISMATCH`), or `ExprKind::Unit` (for unit variants).
   - If `n == 1`: emit `p_expr` directly.
   - If `n >= 2`: wrap `p_expr` with `Inl` / `Inr`:
     ```text
     acc := if i < n - 1 { ExprKind::Inl { val: p_expr, right_ty: Suffix_E(i + 1) } }
            else         { p_expr }
     for j in (0..i).rev():
       acc := ExprKind::Inr { left_ty: P_j, val: acc }
     ```
3. **Owned Struct Destructuring** (`let S { pats } = e; body`):
   - Evaluate `let __adt_s = e;` (where `e`'s elaborated type is already bare `Tensor`/`PlainType` because Stage 1 peels redundant `!` on unrestricted ADTs per §3.3 & §4.1).
   - Unpack the `m` live fields `[g_0, ..., g_{m-1}]` from `__adt_s` using right-nested `ExprKind::LetPair` (`m - 1` unpacks when `m >= 2`; single `Let` when `m == 1`; `let _ = __adt_s;` when `m == 0`):
     - Named pattern binding `g_r: v` binds `v`.
     - Ignored binding `g_r: _` or `..`-omitted field binds `"_"` (already verified `Unrestricted(U_r)` in §3.4; `laminar-flow` also re-verifies!).
     - Unit-erased field bound to named variable `u` emits `let u = ();`.
4. **Borrowed Struct Destructuring** (`let S { pats } = ~u; body`):
   - **Multi-Field (`m >= 2`)**: Unpack the `m` live fields using `m - 1` right-nested `ExprKind::LetPairLens` nodes:
     - Named pattern binding `g_r: v` binds `v` directly as a `LensFocus`.
     - Ignored binding `g_r: _` or `..`-omitted field binds a fresh synthetic identifier `__adt_ign_<k>` (never `"_"`, because `crates/laminar-flow/src/check.rs` requires named focus bindings in `LetPairLens`) which stays untouched in `body` and repacks unchanged into `~u` on exit.
     - Any unit-erased field bound to a named variable `w` emits `let w = ();` inside `body`.
   - **Single-Field (`m == 1`, e.g., `struct Wrap { inner: Buf }`)**: Because `⟦Wrap⟧ = U_0` is not a `Tensor`:
     - If `g_0` is ignored (`_` or `..`), evaluate `body` directly (leaving `~u` untouched).
     - If `g_0` binds `v` and `~u` is a variable lens `~x`, verify `x` is not referenced free inside `body` (preserving `E-FLOW-LOCKED-BY-LENS`) and alpha-rename free occurrences of `v`/`~v` in `body` to `x`/`~x`.
     - If `g_0` binds `v` and `~u` is a compound lens (`~fst(~p)`, `~nth_buf(~xs, i)`), lift `body` into a private helper procedure `proc __adt_borrow_<k>(v: U_0 / U_0, <captured_params>) -> Ret { body }` called with `~u` so `laminar-flow` checks borrowing, locking, and residual restoration on `v` with zero extra `Tensor`/`Sum` boxing.
   - **Zero-Field (`m == 0`, e.g., `struct Empty {}`)**: Bind any named unit fields to `()` and evaluate `body` directly.
5. **Owned Field Projection** (`e.f_i`):
   - Already validated: all sibling fields $j \neq i$ are `Unrestricted` (§3.4).
   - If `f_i` is unit-erased: `let _ = e; ()`.
   - If `m == 1` (`f_i == g_0`): `e` directly.
   - If `m >= 2` and `f_i` is live field index $r \in \{0, \dots, m - 1\}$:
     Unpack right-associated spine with `LetPair`, discarding non-target components via `"_"` and returning the target binding `__adt_fld`.
6. **Borrowed Field Lens Projection** (`~u.f_i`):
   - Validated: `f_i` is a live (non-unit) field at index $r \in \{0, \dots, m - 1\}$.
   - Exact zero-allocation `LensExpr` translation:
     $$\mathcal{L}(\texttt{\~}u.\,g_r) = \begin{cases} \mathcal{L}(\texttt{\~}u) & \text{if } m = 1 \\ \texttt{Fst}(\mathcal{L}(\texttt{\~}u)) & \text{if } m \ge 2 \wedge r = 0 \\ \texttt{Fst}(\texttt{Snd}^r(\mathcal{L}(\texttt{\~}u))) & \text{if } m \ge 2 \wedge 0 < r < m - 1 \\ \texttt{Snd}^{m-1}(\mathcal{L}(\texttt{\~}u)) & \text{if } m \ge 2 \wedge r = m - 1 \end{cases}$$
   - Chained projections `~pkt.header.version` compose left-to-right: $\mathcal{L}(\texttt{\~}(\texttt{pkt.header}).\texttt{version})$.

#### 4.3 Exhaustive `match` Validation & Complementary Guard-Tree Lowering (`T02`, `T05`)

Given `match scrut { pat_0 => body_0, ..., pat_{a-1} => body_{a-1} }` (owned `scrut = e` or borrowed `scrut = ~u`):

1. **Scrutinee & Arm Validation**:
   - Synthesize scrutinee `SurfaceType` (peeling transparent `!` for owned unrestricted enums); must be `SurfaceType::Enum(canon_E)` (else **`E-ADT-TYPE-MISMATCH`**).
   - Maintain a coverage vector `covered: [Option<usize>; n]` indexed by variant order $0 \dots n-1$ and `wildcard_seen: Option<Span>`.
   - For each arm $t = 0, \dots, a - 1$ in source order:
     - If `wildcard_seen.is_some()` $\Rightarrow$ emit **`E-ADT-REDUNDANT-ARM`** (unreachable arm after `_`).
     - If `pat_t` is `_`:
       - If all $n$ variants are already covered $\Rightarrow$ emit **`E-ADT-REDUNDANT-ARM`** (unreachable wildcard; all variants of `E` already matched).
       - Set `wildcard_seen = Some(pat_t.span)`. For every uncovered variant $i$, assign arm $t$ (checking `E-ADT-LINEAR-FIELD-DROP` if owned mode and $\neg \mathrm{Unrestricted}(P_i)$!).
     - If `pat_t` is `Q::V(...)`:
       - Resolve `Q` in `Env_top(u)`: if unknown $\Rightarrow$ **`E-ADT-UNKNOWN-TYPE`**; if `canon(Q) != canon_E` $\Rightarrow$ **`E-ADT-TYPE-MISMATCH`**.
       - Look up variant `V` in `E`: if absent $\Rightarrow$ **`E-ADT-UNKNOWN-VARIANT`**.
       - If `covered[i].is_some()` $\Rightarrow$ emit **`E-ADT-REDUNDANT-ARM`** (duplicate arm for `E::V`).
       - Validate payload pattern kind/arity/fields (`E-ADT-FIELD-MISMATCH`, `E-ADT-ARITY-MISMATCH`, `E-ADT-UNKNOWN-FIELD`, `E-ADT-DUPLICATE-FIELD`) and owned linear wildcard drop (`E-ADT-LINEAR-FIELD-DROP`).
       - Set `covered[i] = Some(t)`.
   - After scanning all arms: let `missing = [V_i | covered[i].is_none()]`. If `missing` is non-empty $\Rightarrow$ emit **`E-ADT-NONEXHAUSTIVE-MATCH`** listing every missing variant in declaration order with concrete arm stubs.
   - Check nominal type agreement across all arm bodies (`E-ADT-TYPE-MISMATCH`).

2. **Lowering to `CaseSum` (Owned) / `CaseSumLens` (Borrowed)**:
   Let `arm_body(i, payload_var)` denote the elaborated body of the unique arm covering variant $V_i$, prefixed with unpacking `payload_var : P_i` into the pattern bindings of that arm (via §4.2 steps 3–4, using synthetic `__adt_ign_<k>` for `_`/`..` in borrowed mode and `"_"` in owned mode).
   - **Single-Variant Enum (`n == 1`)**:
     - Owned: `let __match_v_0 = e; arm_body(0, __match_v_0)` (no `CaseSum`, no `inspect_tag`).
     - Borrowed: borrow-unpack `~u` into `pat_0` and run `body_0`.
   - **Multi-Variant Enum (`n >= 2`)**:
     Build the right-nested cascade inductively for $k = 0, \dots, n - 2$:
     - **Owned `match e`**:
       ```text
       cascade_owned(k, scrut_expr):
         let l_var = if P_k is unit or pat_k is `_` { "_" } else { fresh("__match_v") }
         let l_br  = arm_body(k, l_var)
         if k == n - 2:
           let r_var = if P_{n-1} is unit or pat_{n-1} is `_` { "_" } else { fresh("__match_v") }
           let r_br  = arm_body(n - 1, r_var)
           CaseSum { scrutinee: scrut_expr, left_var: l_var, left_br: l_br,
                     right_var: r_var, right_br: r_br }
         else:
           let tail_var = fresh("__match_tail")
           let r_br     = cascade_owned(k + 1, Var(tail_var))
           CaseSum { scrutinee: scrut_expr, left_var: l_var, left_br: l_br,
                     right_var: tail_var, right_br: r_br }
       ```
     - **Borrowed `match ~u`**:
       Identical right-nested cascade using `ExprKind::CaseSumLens` with `LensExprKind::Var(tail_var)` on each inner step, **always using fresh named focus variables** `l_var = fresh("__match_v")` and `r_var = fresh("__match_v")` (never `"_"`, satisfying `crates/laminar-flow/src/check.rs`'s named-focus requirement even for unit variants or `_` wildcards so every untouched variant repacks intact into `~u`!).

3. **Resulting `LPVM_L` Invariants (`T02`, `T05`, Zero Kernel Changes)**:
   When `crates/laminar-flow/src/lower.rs` lowers `cascade_owned` / `cascade_lens`:
   - Every branch emits `inspect_tag(sum_k ; tag_k : Int, sum_{k+1})` (`T05` capability threading—zero 0-output side queries).
   - Every discriminator emits `switch_cmp ==(tag_k, 0)` with exact complementary `on_true` (`== 0`) and `on_false` (`!= 0`) arms (`T02` zero backtracking).
   - Every linear payload register is unpacked by `unpack_inl` / `unpack_inr` and consumed (owned) or repacked by `pack_inl` / `pack_inr` (borrowed) with exact syntactic use-count `1` (`TV-4`), independently proven by unchanged `crates/laminar-lpvm/src/verify.rs`.
   - **Pre-Existing Stage-4 DCE Boundary on Unused Non-Unit Unrestricted Variants of Linear Enums (`crates/laminar-verify/src/dce.rs:1435`)**: In untouched `crates/laminar-verify/src/dce.rs:1435`, dead-code elimination retains `UnpackInl`/`UnpackInr` only when `out` is `None` (unit variant) or `live.contains(&o.name) || o.ty.is_linear()`. Consequently, under full `laminar verify` (Stage-4 DCE enabled), if an owned `match` over a **linear** `enum` (`¬Unrestricted(E)`) has a variant with a **non-unit unrestricted payload** (`P_i != 1 ∧ Unrestricted(P_i)`, e.g., `DropNotice(Int)`) whose unpacked value is completely unused on that arm (including `_` wildcard discard), untouched `dce.rs` deletes `UnpackInr`/`UnpackInl` while `sum_in` is linear, causing Stage-5 `E-LPVM-LINEAR-DROP`. Unit variants (`P_i == 1`, `out: None`), unrestricted enums, borrowed `match ~u`, and arms that consume/read the payload verify cleanly under untouched `laminar-verify`; closing the dead non-unit unrestricted arm case requires a separate `crates/laminar-verify/src/dce.rs` fix (`sum_in` linearity check, tracked in `OQ-015-5`) outside `C-044`'s `crates/laminar-syntax/` footprint.

---

### 5. Module-Import Visibility (`specs/005-module-imports.md`), Linking & `Reactor⁰` Interoperability

#### 5.1 Unified `Env_top(u)`, Direct Exports & Prefix-Free `slug(stem)__name` Canonicalization

1. **Extended `TopDeclKind`**: `TopDeclKind` in `crates/laminar-syntax/src/surface.rs` adds `Struct` and `Enum` alongside `ExternProc`, `Proc`, and `Reactor`.
2. **Explicit `import "..." exposing (...)` Visibility**:
   - `Exports(v)` includes every `struct` and `enum` syntactically defined in `v`'s own `TopDecl*`.
   - Importing a `struct` or `enum` uses existing `import "proto.lam" exposing (Header, RouteCmd);` syntax (zero wildcard globs, zero implicit transitive re-exports: importing `Header` from `mid.lam` when `mid.lam` only imported `Header` from `base.lam` emits **`E-IMPORT-UNKNOWN-SYMBOL`** with exact direct-import repair!).
   - All five declaration kinds (`struct`, `enum`, `proc`, `extern proc`, `reactor`) inhabit one unified disjoint `Env_top(u)`: colliding names across imports or local declarations emit **`E-IMPORT-COLLISION`**.
3. **Prefix-Free Canonical ADT Names**:
   - Entry module `v_0`: `canon(v_0, T) = T`.
   - Non-root module `u != v_0`: `canon(u, T) = slug(stem)__T` (using `mangle_module_stem_slug` and `v0_reserved` disambiguation from `crates/laminar-syntax/src/loader.rs`).
   - Two sibling modules `a.lam` and `b.lam` may freely define private `struct Config { ... }` with unrelated layouts (`a__Config` vs. `b__Config`) without colliding in the linked `AdtRegistry`.
   - Diamond DAG imports (`main.lam -> {a.lam, b.lam} -> proto.lam`) resolve `Header` to identical canonical `proto__Header` across all modules, preserving cross-module nominal identity!
4. **Cross-Module `extern proc` α-Equivalence (`E-IMPORT-EXTERN-MISMATCH`)**:
   - Two modules declaring `extern proc f(...) -> ...;` with ADT parameter/return types satisfy $D_1 \equiv_\alpha D_2$ iff their resolved canonical `SurfaceType` signatures (preserving nominal `Struct(canon)` / `Enum(canon)` identity) AND normalized contracts match positionally. Distinct nominal structs with identical structural layouts (`a__Meters` vs. `b__Seconds`) do **not** spuriously merge on `extern proc`.

#### 5.2 Reactor `state`, Port, Action & Constant Initializer Interoperability

1. **Ports & Actions (`OutLin` / `OutShare` / `ActCap`)**:
   - Named ADTs work directly on `input`, `output`, `logical action`, `physical action`, and reaction `triggers`/`sources`/`effects`/`actions` clauses.
   - Because `⟦ADT⟧.is_linear() == !Unrestricted(ADT)`, `crates/laminar-reactor/` automatically enforces `OutLin` 1-to-1 move wiring and forbids `[policy: Drop]` (`E-REACTOR-LINEAR-DROP-POLICY`) on linear ADTs while permitting `OutShare` 1-to-N multicast on unrestricted ADTs!
2. **Reactor `state` Constant Initializers (`eval_const_state_init`)**:
   - Extend `eval_const_state_init` in `crates/laminar-syntax/src/elaborate.rs` to evaluate unrestricted `struct`/`enum` constant initializers (such as `state hdr : Header = Header { version: 1, tag: b"INIT" };` or `state mode : Mode = Mode::Idle;`) into canonical `RtVal` values matching `crates/laminar-lpvm/src/eval.rs:2313` (`val_matches_type`) and `crates/laminar-cli/src/lib.rs:695` (`rtval_to_cinit`):
     1. **Unit-Erased Sum Arm Normalization**: For `ExprKind::Inl { val, .. }` / `ExprKind::Inr { val, .. }` at `PlainType::Sum(l_ty, r_ty)`, whenever the injected arm type is unit-erased (`l_ty.is_unit_erased()` for `Inl`, `r_ty.is_unit_erased()` for `Inr`), validate `val` as constant unit `()` and emit **`RtVal::Inl(None)` / `RtVal::Inr(None)`** (never `RtVal::Inl(Some(Box::new(RtVal::Int(0))))`, which `val_matches_type` and `rtval_to_cinit` reject); for non-unit arms, recursively evaluate `val` to `v` and emit `RtVal::Inl(Some(Box::new(v)))` / `RtVal::Inr(Some(Box::new(v)))`.
     2. **`Let`-Lifted Constant Struct/Variant Evaluation**: Because §4.2 step 1 lowers struct and named/tuple variant literals into sequential `ExprKind::Let` temporaries before `Pair`/`Inl`/`Inr`, `eval_const_state_init` threads a lexical constant environment `env: BTreeMap<String, RtVal>` supporting `ExprKind::Let` (evaluating RHS against its synthesized/expected type, binding non-unit temporaries into `env`, and validating unit `let _ = ()`), `ExprKind::Var(name)` (looking up `env`), `ExprKind::Pair` (`RtVal::Pair`), `ExprKind::Inl`/`ExprKind::Inr`, `ExprKind::Unit`, and scalar/byte literals—or equivalently evaluates constant unrestricted ADT initializers directly in Stage 1c prior to `Let`-lifting, producing the identical `RtVal`.
   - Both `crates/laminar-lpvm/` (`RtVal`) and `crates/laminar-codegen/` (`CInitVal`, `lam_mark_<slug>` tag-epoch `!Bytes` retention in `specs/014-c99-epoch-reclamation.md`) already support arbitrary nested `Pair`/`Inl`/`Inr` state initializers with zero downstream changes.
   - Linear ADT `state` slots omit `= ...` and initialize in a `triggers: (startup)` reaction (`state: s : 1 / Frame`) and destroy in `triggers: (shutdown)` (`state: s : Frame / 1`), enforced automatically by `E-REACTOR-LINEAR-STATE-LEAK`.

---

### 6. Structured Diagnostic Code Table (`E-ADT-*`, Zero Collisions)

All fifteen Stage-1 ADT codes live under the unused `E-ADT-*` prefix (disjoint from all existing `E-{LEX,PARSE,IMPORT,FLOW,REACTOR,VERIFY,LPVM,FFI,PIPELINE,CODEGEN,SCHED}-*` codes) and serialize identically via `--diagnostics=text` and `--diagnostics=json` (`specs/004-surface-and-pipeline.md` §5.2):

| Diagnostic Code | Primary `Span` Target | Invariant Violated |
| :--- | :--- | :--- |
| **`E-ADT-RESERVED-TYPE-NAME`** | Type name in `struct`/`enum` | Declares a reserved built-in type name (`Buf`, `Bytes`, `Handle`, `OpenHandle`, `ClosedReceipt`, `List`, `Zip`, `ZipNth`, `Fn`). |
| **`E-ADT-EMPTY-ENUM`** | `enum Name {}` | `enum` declares `0` variants (uninhabited `0` unsupported in `λ_F⁰` / C99). |
| **`E-ADT-DUPLICATE-FIELD`** | Second colliding field `Ident` | Field name repeated in `struct` decl, struct variant decl, struct/variant literal, or struct/variant pattern. |
| **`E-ADT-DUPLICATE-VARIANT`** | Second colliding variant `Ident` | Variant name repeated in an `enum` declaration. |
| **`E-ADT-RECURSIVE-TYPE`** | Cycle-closing field/variant type | Direct or mutual cycle in `G_adt` (`A -> ... -> A`, including through `Tensor`, `Sum`, `Maybe`, `!`, `Fn`, `List`, or `Zip`). |
| **`E-ADT-UNKNOWN-TYPE`** | Type / path `Ident` | Undeclared or unimported ADT name in type annotation, struct literal, struct pattern, or `Enum::Variant` path (or wrong kind: `struct` used as `enum`, `proc`/`reactor` used as type). |
| **`E-ADT-UNKNOWN-FIELD`** | Field `Ident` | Field name absent from target `struct` or struct-style `enum` variant in literal, `.field`, `~u.field`, or pattern. |
| **`E-ADT-UNKNOWN-VARIANT`** | Variant `Ident` | Variant name absent from target `enum` in `E::V` constructor or `match` arm. |
| **`E-ADT-FIELD-MISMATCH`** | Literal / pattern `Span` | Missing required field(s) in literal or pattern (without `..`), or payload form mismatch (tuple vs. named-field vs. unit). |
| **`E-ADT-ARITY-MISMATCH`** | Variant constructor / pattern | Positional argument or binding count disagrees with tuple variant declaration. |
| **`E-ADT-NONEXHAUSTIVE-MATCH`** | `match` expression `Span` | One or more variants of the scrutinee `enum` are uncovered with no `_` wildcard arm. |
| **`E-ADT-REDUNDANT-ARM`** | Redundant arm pattern `Span` | Duplicate variant arm, arm appearing after `_`, or `_` after all variants are already covered. |
| **`E-ADT-LINEAR-FIELD-DROP`** | Projection / `_` / `..` `Span` | Owned `.field` drops a linear sibling field, owned `let S { f: _ }` / `..` drops a linear field, or owned `match` `_` drops a linear variant payload. |
| **`E-ADT-LINEAR-SHARED`** | `!T` type or `!expr` `Span` | Applies `!` sharing modality to a linear ADT (`¬Unrestricted(ADT)`). |
| **`E-ADT-TYPE-MISMATCH`** | Offending expr / pattern `Span` | Nominal ADT mismatch (e.g., `Meters` vs. `Seconds`), `.field` on non-struct, `~u.unit_field`, `match` on non-enum, wrong `Enum::V` in `match`, or type-changing `~s.f := v`. |

*(Linear double-use, use-after-consume, unconsumed bound linear fields, locked-borrow violations, and branch residual mismatches continue to emit their established `E-FLOW-*` diagnostics in Stage 2 and `E-LPVM-*` in Stage 5.)*

---

## Positive Examples

### POS-01: Linear `struct Frame` with In-Place Borrow Lens (`~f.body`), Partial `..` Borrow, and `freeze_buf` Sealing

- **File (`frame_adt.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;
  extern proc len_bytes(s: !Bytes) -> Int;

  struct Frame {
    magic: Int,
    version: Int,
    body: Buf,
  }

  struct SealedFrame {
    magic: Int,
    version: Int,
    payload: !Bytes,
  }

  proc bump_and_append(f: Frame / Frame, val: Int) -> Int {
    let magic = {
      let Frame { magic, .. } = ~f;
      magic
    };
    let _ = ~f.version := 2;
    append_int(~f.body, val);
    magic + len_buf(~f.body)
  }

  proc seal_frame(f: Frame) -> SealedFrame {
    let Frame { magic, version, body } = f;
    SealedFrame { magic, version, payload: freeze_buf(body) }
  }

  proc roundtrip_frame(val: Int) -> Int {
    let b = alloc_buf(10);
    let f = Frame { magic: 77, version: 1, body: b };
    let n = bump_and_append(~f, val);
    let sealed = seal_frame(f);
    n + sealed.version + len_bytes(sealed.payload)
  }
  ```
- **Stage-1 Elaborated Types & Lowering**:
  - `⟦Frame⟧ = Int ⊗ (Int ⊗ Buf)` (linear: `is_unrestricted() == false`).
  - `⟦SealedFrame⟧ = Int ⊗ (Int ⊗ !Bytes)` (unrestricted: `is_unrestricted() == true`).
  - Inside `bump_and_append`:
    - The inner block `{ let Frame { magic, .. } = ~f; magic }` elaborates to `{ let (magic, __adt_t0) = ~f; let (__adt_ign_0, __adt_ign_1) = ~__adt_t0; magic }` — locking `f` strictly inside the block, reading `magic` while keeping linear `body` untouched in place, and unlocking `f` at block exit before the subsequent field lenses run!
    - `~f.version := 2` elaborates to `~fst(~snd(~f)) := 2` (displaced `Int` discarded by `let _ = ...`).
    - `append_int(~f.body, val)` elaborates to `append_int(~snd(~snd(~f)), val)` (zero heap allocations for `Frame`; destructive in-place `lam_append_int` on `lam_buf_t` in C99).
  - Inside `roundtrip_frame`, `sealed.version` and `sealed.payload` are both valid value-level projections because `SealedFrame` is `Unrestricted` (zero sibling drops violated).
- **Expected Result**: `laminar verify frame_adt.lam` exits `0` (`OK: verified frame_adt.lam (3 proc(s), 0 reactor(s))`); `laminar run frame_adt.lam --entry roundtrip_frame --arg 99` and `laminar emit-c frame_adt.lam --entry roundtrip_frame --arg 99` (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`) both evaluate to `83` (`magic=77 + len=2 + version=2 + len_bytes=2`) with `live_bufs == 0`.

### POS-02: Multi-Variant `enum WireMsg` (Unit, Tuple, Named-Field) with Exhaustive Owned & Borrowed `match` (`T02`, `T05`)

- **File (`wire_msg.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;
  extern proc len_bytes(s: !Bytes) -> Int;

  enum WireMsg {
    Ping,
    Data(Int, Buf),
    Fault { code: Int, reason: !Bytes },
  }

  proc tag_and_measure(m: WireMsg / WireMsg) -> Int {
    match ~m {
      WireMsg::Ping => 0,
      WireMsg::Data(seq, b) => {
        append_int(~b, seq);
        len_buf(~b)
      },
      WireMsg::Fault { code, .. } => code,
    }
  }

  proc consume_msg(m: WireMsg) -> Int {
    match m {
      WireMsg::Ping => 0,
      WireMsg::Data(seq, b) => seq + checksum_and_free(b),
      WireMsg::Fault { code, reason } => code + len_bytes(reason),
    }
  }
  ```
- **Stage-1 Type & `LPVM_L` Lowering**:
  - `⟦WireMsg⟧ = 1 ⊕ ((Int ⊗ Buf) ⊕ (Int ⊗ !Bytes))` (linear due to `Data`'s `Buf`).
  - `consume_msg` elaborates to a 2-step right-nested `CaseSum`, lowering in Stage 3 to exact complementary guard trees (`T02`) and capability-threading `inspect_tag` (`T05`):
    ```text
    consume_msg(m_0 : 1 ⊕ ((Int ⊗ Buf) ⊕ (Int ⊗ !Bytes)) ; out_0 : Int) <-
      inspect_tag(m_0 ; tag_0 : Int, m_1 : 1 ⊕ ((Int ⊗ Buf) ⊕ (Int ⊗ !Bytes))),
      switch_cmp ==(tag_0, 0) {
        on_true:
          unpack_inl(m_1 ; ),
          const_int(0 ; out_0 : Int).
        on_false:
          unpack_inr(m_1 ; tail_0 : (Int ⊗ Buf) ⊕ (Int ⊗ !Bytes)),
          inspect_tag(tail_0 ; tag_1 : Int, tail_1 : (Int ⊗ Buf) ⊕ (Int ⊗ !Bytes)),
          switch_cmp ==(tag_1, 0) {
            on_true:
              unpack_inl(tail_1 ; p_0 : Int ⊗ Buf),
              unpack_pair(p_0 ; seq_0 : Int, b_0 : Buf),
              checksum_and_free(b_0 ; chk_0 : Int),
              add_int(seq_0, chk_0 ; out_0 : Int).
            on_false:
              unpack_inr(tail_1 ; p_1 : Int ⊗ !Bytes),
              unpack_pair(p_1 ; code_0 : Int, reason_0 : !Bytes),
              len_bytes(reason_0 ; n_0 : Int),
              add_int(code_0, n_0 ; out_0 : Int).
          }
      }
    ```
  - In `tag_and_measure`, `match ~m` lowers to right-nested `CaseSumLens` using synthetic named focus variables for unit `Ping` and omitted `reason` (`..`), mutating `b` in place inside `Data` and repacking `WireMsg / WireMsg` with zero copies.
  - In ISO C99 (`specs/012-c99-codegen.md` §2.2), `1 ⊕ ((Int ⊗ Buf) ⊕ (Int ⊗ !Bytes))` lowers to `LeftUnit` outer struct wrapping `General` inner tagged union—zero empty structs, zero `malloc`s.

### POS-03: Multi-File ADT Package (`proto.lam` -> `router.lam`) with `Reactor⁰` `state`, `OutLin`, and `OutShare`

- **Library Module (`proto.lam`)**:
  ```lam
  struct Header {
    version: Int,
    tag: !Bytes,
  }

  enum RouteCmd {
    Forward(Header, Buf),
    DropNotice(Int),
  }

  proc default_header() -> Header {
    Header { version: 1, tag: b"INIT" }
  }
  ```
- **Entry Module (`router.lam`)**:
  ```lam
  import "proto.lam" exposing (Header, RouteCmd, default_header);

  reactor PacketRouter {
    state  last_hdr : Header = Header { version: 1, tag: b"INIT" };
    input  cmd      : RouteCmd;
    output fwd      : Buf;
    output audit    : Header;

    reaction route priority 1 (
      state:    last_hdr : Header / Header,
      triggers: (c : cmd),
      effects:  (fwd : OutLin(Buf), audit : OutShare(Header))
    ) -> 1 {
      match c {
        RouteCmd::Forward(h, b) => {
          let _ = ~last_hdr := h;
          send(~fwd, b);
          set(~audit, h);
        },
        RouteCmd::DropNotice(code) => {
          let base = default_header();
          omit(~fwd);
          set(~audit, Header { version: code, tag: base.tag });
        },
      }
    }
  }
  ```
- **Stage-1 Linking & Reactor Execution**:
  - `loader.rs` links `M_topo = ["proto.lam", "router.lam"]`, assigning canonical ADT names `proto__Header` (`Unrestricted`, `Int ⊗ !Bytes`) and `proto__RouteCmd` (Linear, `((Int ⊗ !Bytes) ⊗ Buf) ⊕ Int`).
  - `eval_const_state_init` evaluates `Header { version: 1, tag: b"INIT" }` to `RtVal::Pair(Int(1), Bytes("INIT"))`, which maps cleanly to `CInitVal::Pair` and C99 `lam_mark_<slug>` tag-epoch retention (`specs/014-c99-epoch-reclamation.md`).
  - `Reactor⁰` enforces `OutLin(Buf)` (exactly one of `send`/`omit` per branch!) and `OutShare(Header)` multicast automatically with zero changes to `crates/laminar-reactor/`.

### POS-04: Unit `struct`, Zero-Overhead Newtypes, Single-Variant `enum`, and Unrestricted `!`-Sharing

- **File (`newtypes.lam`)**:
  ```lam
  struct Marker {}
  struct SeqNo { raw: Int }
  struct Header { ver: Int, tag: !Bytes }
  enum SingleWrap { Only(Int) }

  proc unwrap_all(m: Marker, s: SeqNo, w: SingleWrap, h: !Header) -> Int {
    let Marker {} = m;
    let x = match w {
      SingleWrap::Only(v) => v,
    };
    let h_copy = !Header { ver: h.ver, tag: h.tag };
    s.raw + x + h_copy.ver
  }
  ```
- **Stage-1 Elaboration**:
  - `⟦Marker⟧ = 1` (erased to `0` LPVM parameters via `lower_proc_signature`—`TV-1` clean!).
  - `⟦SeqNo⟧ = Int`, `⟦SingleWrap⟧ = Int` (zero tag, zero `inspect_tag`, zero boxing, while remaining nominally distinct from each other and from bare `Int`!).
  - `Header` is `Unrestricted`, so `!Header` and `!Header { ... }` are permitted; Stage 1 peels the redundant `!` directly (`⟦!Header⟧ = Int ⊗ !Bytes`, `⟦!Header { ... }⟧ = ⟦Header { ... }⟧`), so `h.ver` and `h_copy.ver` lower directly to `LetPair` on `Int ⊗ !Bytes` without `PromoteShared`.

---

## Negative Examples & Repair Diagnostics

### NEG-01: Non-Exhaustive & Redundant `match` Arms (`E-ADT-NONEXHAUSTIVE-MATCH` & `E-ADT-REDUNDANT-ARM`)

- **Case A — Missing Variant (`bad_match.lam`)**:
  ```lam
  enum WireMsg { Ping, Data(Int, Buf), Fault { code: Int, reason: !Bytes } }
  extern proc checksum_and_free(b: Buf) -> Int;

  proc bad_consume(m: WireMsg) -> Int {
    match m {
      WireMsg::Ping => 0,
      WireMsg::Data(seq, b) => seq + checksum_and_free(b),
    }
  }
  ```
- **Expected Rejection (`laminar check bad_match.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-NONEXHAUSTIVE-MATCH] bad_match.lam:5:3
    violation:  Non-exhaustive `match` on enum `WireMsg`: missing variant(s): `WireMsg::Fault`.
    repair:     (1) Add explicit arm(s) for missing variant(s): `WireMsg::Fault { code, reason } => ...`; OR (2) add a trailing wildcard arm `_ => ...` (valid only when all remaining variants are `Unrestricted`)
    blind_spot: Verifies syntactic variant coverage of `enum` patterns at Stage 1, not dynamic branch reachability (`Oct_≠`).
  ```
- **Case B — Redundant Variant / Arm After Wildcard (`dup_match.lam`)**:
  ```lam
  enum Color { Red, Green, Blue }

  proc score(c: Color) -> Int {
    match c {
      Color::Red => 1,
      _ => 0,
      Color::Blue => 2,
    }
  }
  ```
- **Expected Rejection (`laminar check dup_match.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-REDUNDANT-ARM] dup_match.lam:7:5
    violation:  Redundant `match` arm `Color::Blue`: wildcard `_` at `dup_match.lam:6:5` already covers all remaining variants of `Color`.
    repair:     (1) Remove the unreachable `Color::Blue` arm; OR (2) move `Color::Blue => ...` above the trailing wildcard `_ => ...`
    blind_spot: Detects syntactic pattern overlap and unreachable arms after `_`, not semantic dead branches guarded by `if` conditions.
  ```

### NEG-02: Linear ADT Field Drop & Illegal `!`-Sharing (`E-ADT-LINEAR-FIELD-DROP` & `E-ADT-LINEAR-SHARED`)

- **Case A — Owned `.field` Projection Dropping a Linear Sibling (`drop_field.lam`)**:
  ```lam
  struct Frame { magic: Int, body: Buf }

  proc leak_body(f: Frame) -> Int {
    f.magic
  }
  ```
- **Expected Rejection (`laminar check drop_field.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-LINEAR-FIELD-DROP] drop_field.lam:4:3
    violation:  Owned field projection `f.magic` on linear struct `Frame` would silently drop linear sibling field(s): `body: Buf`.
    repair:     (1) Destructure all linear fields explicitly via `let Frame { magic, body } = f;` and consume or return `body`; OR (2) change parameter `f` to a flow borrow `f: Frame / Frame` and use `let Frame { magic, .. } = ~f;` to read `magic` without dropping `body`
    blind_spot: Enforces structural linear field preservation at Stage 1; downstream consumption of bound linear fields is verified by `λ_F⁰` (`Stage 2`) and `LPVM_L` (`Stage 5`).
  ```
- **Case B — Applying `!` Sharing Modality to a Linear ADT (`share_linear.lam`)**:
  ```lam
  struct Frame { magic: Int, body: Buf }

  proc bad_share(f: !Frame) -> Int {
    f.magic
  }
  ```
- **Expected Rejection (`laminar check share_linear.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-LINEAR-SHARED] share_linear.lam:3:19
    violation:  Cannot apply `!` sharing modality to linear ADT `Frame` (`!Frame`): `Frame` contains linear field `body: Buf` (`¬Unrestricted`), and Laminar forbids reference-counted sharing of linear capabilities.
    repair:     (1) Borrow `Frame` linearly via a flow lens `f: Frame / Frame`; OR (2) freeze linear field `body: Buf` via `freeze_buf` into an unrestricted struct (e.g., `struct SealedFrame { magic: Int, payload: !Bytes }`)
    blind_spot: Checks static `Unrestricted` modality of ADT definitions; runtime freezing invariants depend on explicit `freeze_buf` contracts.
  ```

### NEG-03: Recursive Unboxed ADT Cycle, Unknown Field & Tuple-Variant Arity Mismatch (`E-ADT-RECURSIVE-TYPE`, `E-ADT-UNKNOWN-FIELD`, `E-ADT-ARITY-MISMATCH`)

- **Case A — Mutual Recursive ADT Cycle (`rec_adt.lam`)**:
  ```lam
  struct Node { val: Int, next: Link }
  enum Link { End, Cons(Node) }
  ```
- **Expected Rejection (`laminar check rec_adt.lam`, exit code `1`)**:
  ```text
  FAIL [E-ADT-RECURSIVE-TYPE] rec_adt.lam:2:23
    violation:  Recursive ADT cycle detected: `Node -> Link -> Node`. Surface `struct` and `enum` types elaborate to unboxed finite `Tensor`/`Sum` layouts and cannot form direct, mutual, or container cycles.
    repair:     (1) Break the cycle using Laminar's built-in uniquely-owned recursive container `List(Int)` (or `List(Elem)` over a non-recursive `Elem`); OR (2) flatten bounded-depth states into non-recursive `struct`/`enum` layers
    blind_spot: Enforces finite acyclic unboxed ADT definitions at Stage 1; recursive procedure termination over `List(A)` is checked separately via `decreases` (`Stage 4`).
  ```
- **Case B — Unknown Field & Variant Arity Mismatch (`bad_access.lam`)**:
  ```lam
  struct Point { x: Int, y: Int }
  enum PairMsg { Two(Int, Int) }

  proc wrong(p: Point, m: PairMsg) -> Int {
    let a = p.z;
    match m {
      PairMsg::Two(only_one) => a + only_one,
    }
  }
  ```
- **Expected Rejection (`laminar check bad_access.lam`, exit code `1`, sorted deterministically)**:
  ```text
  FAIL [E-ADT-UNKNOWN-FIELD] bad_access.lam:5:13
    violation:  Struct `Point` has no field named `z` (available fields: `x`, `y`).
    repair:     (1) Replace `.z` with an existing field of `Point` (`x` or `y`); OR (2) add `z: <Type>` to `struct Point`
    blind_spot: Checks field existence against the declared `struct` schema, not semantic field meaning.

  FAIL [E-ADT-ARITY-MISMATCH] bad_access.lam:7:5
    violation:  Variant `PairMsg::Two` declares 2 payload field(s), but pattern binds 1.
    repair:     Bind exactly 2 payload field(s) in `PairMsg::Two(v0, v1)` (use `_` to ignore an `Unrestricted` field)
    blind_spot: Validates tuple-variant arity at Stage 1; downstream linear consumption of each bound payload is checked in Stage 2 and Stage 5.
  ```

### NEG-04: Module Visibility Violation & Nominal Struct Distinction (`E-IMPORT-UNKNOWN-SYMBOL`, `E-ADT-TYPE-MISMATCH`)

- **Case A — Transitive Non-Re-Export of Imported `struct` (`base.lam` -> `mid.lam` -> `app.lam`)**:
  - `base.lam`: `struct Header { ver: Int }`
  - `mid.lam`: `import "base.lam" exposing (Header); proc get_ver(h: Header) -> Int { h.ver }`
  - `app.lam`: `import "mid.lam" exposing (Header, get_ver); proc main_v(h: Header) -> Int { get_ver(h) }`
- **Expected Rejection (`laminar check app.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-UNKNOWN-SYMBOL] app.lam:1:28
    violation:  Symbol `Header` is not defined in `mid.lam`'s own top-level declarations (`mid.lam` imports `Header` from `base.lam`, and `.lam` modules do not implicitly re-export imports).
    repair:     (1) Import `Header` directly from its defining module: `import "base.lam" exposing (Header);`; OR (2) define a local wrapper type in `mid.lam` if `mid.lam` intends to expose its own abstraction
    blind_spot: Checks top-level symbol existence and direct-definition ownership, not call-site type or flow-lens compatibility (`Stage 2`).
  ```
- **Case B — Nominal Distinction Between Layout-Identical Structs (`units.lam`, shown with `--diagnostics=json`)**:
  ```lam
  struct Meters  { val: Int }
  struct Seconds { val: Int }

  proc wait(t: Seconds) -> Int { t.val }

  proc bad_call(d: Meters) -> Int {
    wait(d)
  }
  ```
- **Expected Rejection (`laminar check units.lam --diagnostics=json`, exit code `1`)**:
  ```json
  {"code":"E-ADT-TYPE-MISMATCH","location":{"file":"units.lam","start_line":7,"start_col":8,"end_line":7,"end_col":9},"violation":"Argument #1 of `wait` expects nominal type `Seconds`, found `Meters` (struct/enum types are nominal and do not alias structurally).","repair":["Construct a `Seconds` value explicitly (e.g., `Seconds { val: d.val }`)","update parameter `t` of `wait` to accept `Meters`"],"blind_spot":"Checks nominal surface ADT compatibility prior to `Tensor`/`Sum` erasure; flow linearity and `Oct_≠` bounds run in Stages 2–5."}
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-015-1 (Generic / Parametric ADTs & Heap-Boxed Recursive ADTs)**:
  Horizon 6 (`C-041` / `C-044`) intentionally restricts `struct` and `enum` to monomorphic, acyclic, unboxed value types so elaboration stays strictly inside `crates/laminar-syntax/` with zero kernel changes. Parametric ADTs (`struct Pair(A, B)`, `enum Result(T, E)`) via Stage-1 monomorphization and heap-allocated linear iso-recursive ADTs (`Box(T)` / `enum Tree { Leaf(Int), Node(Box(Tree), Box(Tree)) }`) with `O(1)` destructive `free()` in C99 are clean Horizon 7+ follow-ons.
- **Open Question OQ-015-2 (Scalar ADT Field Projections Inside `requires`/`ensures`/`invariant`/`decreases` Clauses)**:
  In Horizon 6, `RelFormula` / `VarExpr` contracts (`specs/004-surface-and-pipeline.md` §3.3, `specs/010-reactor-zeno-bounds.md`) operate over flat `Int`/`!Bytes` parameter and reactor-state registers (`x`, `len(b)`, `child.state`), because `LPVM_L` `RelAtom` terms do not address fields packed inside composite `Tensor` registers (`s.field`). Enabling `requires 0 <= hdr.version` or `invariant s.count >= 0` either requires Stage-1 scalar-field flattening for `struct` parameters/states or extending `laminar-verify` with `unpack_pair` field projections (`OQ-015-2`, deferred to Horizon 7+).
- **Open Question OQ-015-3 (Nested Patterns, Or-Patterns & Match Guards)**:
  Horizon 6 `MatchPat` supports flat single-level variant patterns (`_`, `E::V`, `E::V(x, y)`, `E::V { f, g: x, .. }`), which compile deterministically to `O(n)` right-nested `CaseSum`/`CaseSumLens` nodes without decision-tree exponential blowup. Nested patterns (`E::Outer(Inner::A(x))`), `|` or-patterns, and `if` match guards are cleanly expressible via nested `match`/`if` expressions today and may be added as Stage-1 sugar in a future pass.
- **Open Question OQ-015-4 (CLI `--arg` Named ADT Literal Printing & Parsing)**:
  Because Stage 1 erases ADTs to `Tensor`/`Sum` before `ProgramUnit`, `laminar run --entry <proc> --arg ...` and `laminar emit-c` continue to format and accept canonical structural tuple/sum literals (`(1, 2)`, `inl(...)`, `inr(...)`) in Horizon 6 (`C-044`/`C-047`). Preserving optional debug metadata on `ParsedSurfaceProgram` to pretty-print and parse named `Struct { ... }` / `Enum::Variant(...)` CLI literals is a clean `crates/laminar-cli/` follow-on.
- **Open Question OQ-015-5 (Stage-4 DCE Preservation of `UnpackInl`/`UnpackInr` on Linear Sums with Dead Unrestricted Payloads)**:
  In untouched `crates/laminar-verify/src/dce.rs:1435`, `UnpackInl`/`UnpackInr` is retained only if `out` is `None` or `live.contains(&o.name) || o.ty.is_linear()`, without checking whether `sum_in` itself has linear `PlainType`. As noted in §4.3, keeping `crates/laminar-verify/` untouched in `C-044` means owned `match` arms over a linear `enum` that discard a non-unit unrestricted variant payload (`P_i != 1 ∧ Unrestricted(P_i)`) via `_` or an unused binding trigger Stage-5 `E-LPVM-LINEAR-DROP` under full `laminar verify` (`laminar check` passes). Fixing `dce.rs` to check `sum_in`'s linearity (retaining `UnpackInl`/`UnpackInr` as a linear sum destructor whenever `sum_in` is linear) is a 3-line kernel bugfix cleanly tracked outside `C-044`'s `crates/laminar-syntax/` ownership footprint.
- **Blind Spots**:
  1. **Nominal Erasure Boundary Beyond Stage 1**: Once Stage 1 elaborates `SurfaceProgram` into `ProgramUnit`, `LPVM_L` and ISO C99 see only unboxed `Tensor`/`Sum` structures (`lam_ty_<slug>_t`). Downstream `E-FLOW-*`, `E-VERIFY-*`, and `E-LPVM-*` diagnostics (for example, `E-FLOW-USE-AFTER-CONSUME` or `E-VERIFY-PRECOND-UNMET` on a field unpacked from a struct) report the elaborated structural `PlainType` (`Int ⊗ Buf`) alongside the original source `Span`, not the erased surface ADT name.
  2. **Linear-Depth `O(n)` Right-Associated Tag Chains**: Lowering an `n`-variant `enum` onto right-associated binary `Sum` creates up to `n - 1` sequential `inspect_tag` + `switch_cmp ==(tag_k, 0)` checks and nested C99 structs (`O(n)` stack size for `n`-variant unit-only enums). This is optimal for typical systems protocol enums (`n <= 16`) and keeps `laminar-lpvm`/`laminar-verify`/`laminar-codegen` untouched; flat integer-tagged `n`-way `SumN` optimization is only warranted if large (`n > 32`) bytecode-opcode enums become a bottleneck.
  3. **No `Oct_≠` Field Tracking Across Composite `PackPair`/`UnpackPair`**: While `Oct_≠` verifies all scalar arithmetic, bounds, and `len(b)` invariants inside `match` arms and after struct destructuring (`let Frame { magic, version, body } = f;`), relational inequalities stored *inside* a `Tensor` register across procedure call boundaries are not tracked by `Oct_≠`'s flat register octagon until `OQ-015-2` adds field-sensitive summaries.
  4. **Stage-1 Nominal Checker Scope vs. Stage-2 Flow Checker & Pre-Existing `dce.rs` Constraint**: Stage 1 checks nominal ADT equality, exhaustiveness, redundancy, and immediate linear-drop patterns (`E-ADT-LINEAR-FIELD-DROP`, `E-ADT-LINEAR-SHARED`), while full flow-sensitive borrow locking, consumption tracking, and branch-join checking remain the responsibility of Stage 2 (`crates/laminar-flow/`) and Stage 5 (`crates/laminar-lpvm/src/verify.rs`). Under untouched `crates/laminar-verify/src/dce.rs:1435`, owned arms discarding a non-unit unrestricted payload of a linear enum require either using the payload or fixing `OQ-015-5` in `crates/laminar-verify/`.
