# Specification 004: `.lam` Concrete Surface Syntax, End-to-End Pipeline, and Agent-Repair CLI Protocol

## Purpose

`CHARTER.md` and `DECISIONS.md` (`DEC-003`, `DEC-004`, `DEC-007`) establish Laminar's four core engines across `specs/000-spec-standard.md` through `specs/003-horn-verification.md`:

- **Bidirectional Flow Typing (`λ_F⁰`)** (`specs/001-flow-to-lpvm.md`, `crates/laminar-flow/`), replacing Rust-style lifetime annotations with sequential linear context lenses (`A / B`).
- **Static-Topology Reactors (`Reactor⁰`)** (`specs/002-reactor-ownership.md`, `crates/laminar-reactor/`), enforcing deterministic superdense concurrency `g = (t, m)`, `1`-to-`1` linear move ports (`OutLin`), and static causality schedules (`γ_N`).
- **Backward Horn Verification & Neededness DCE** (`specs/003-horn-verification.md`, `crates/laminar-verify/`), discharging integer `Oct_≠` contracts, assertions, and termination variants before erasing ghost observers (`DCE-PureObserver`).
- **Typed Deterministic LPVM (`LPVM_L`)** (`specs/001-flow-to-lpvm.md` §2, `crates/laminar-lpvm/`), verifying syntactic single-consumer linearity and executing guard trees with zero backtracking (`T02`, `T05`).

Before implementing surface parsing (`C-011`) and the command-line executable (`C-012`) atop `crates/laminar-pipeline/` (`C-010`), Laminar requires one unambiguous, LLM-ergonomic concrete source syntax (`.lam`) and a deterministic machine-patchable CLI contract (discharging `OQ-000-1` in `specs/000-spec-standard.md`). This specification defines:

1. **AI-first surface design invariants** eliminating token-wasting lifetime syntax, currying traps (`T01`), and global type-inference cascades.
2. **Exact lexical rules, 1-based UTF-8 `Span` coordinates, and an `LL(1)` recursive-descent EBNF grammar** mapping `1`-to-`1` onto `crates/laminar-flow/src/ast.rs`, `crates/laminar-core/src/lpvm.rs`, and `crates/laminar-reactor/src/model.rs`.
3. **The 6-stage compilation pipeline and post-optimization translation-validation theorem**, proving that running `laminar_lpvm::verify_module` *after* `laminar-verify` isolates linearity soundness to a tiny syntax-directed kernel.
4. **The `laminar` CLI subcommand and JSON-Lines (`--diagnostics=json`) agent-repair protocol**, paired with end-to-end positive and negative `.lam` fixture programs.

---

## Formalism & Design

### 1. AI-First Surface Language Principles

Mainstream surface syntaxes impose avoidable failure modes on autonomous code generation: context-sensitive lexing (C++/Rust turbofish and lifetime elision), implicit currying that collides with linear ownership (`T01`), and nonlocal Hindley–Milner unification errors whose spans point far from the faulty edit. Every `.lam` construct obeys four strict ergonomic invariants:

1. **Pure-ASCII Canonical Grammar with Optional Mathematical Synonyms**:
   Every valid `.lam` program can be written in 7-bit printable ASCII (`*` for `⊗` in type position, `+` for `⊕` in type position, `&&` for `∧` in contracts, `->` and `=>` for arrows) so LLM tokenizers emit code without multi-byte symbol fragmentation. To keep specifications and code interchangeable, the lexer also accepts Unicode `⊗` (`U+2297`), `⊕` (`U+2295`), and `∧` (`U+2227`) as exact token synonyms in their respective positions.
2. **Zero Lifetime Parameters & Explicit `~` Lens Sites**:
   `.lam` has **no** `'a` lifetime variables, `&mut` reborrow coercions, or variance annotations. Every flow-lens site in an expression—whether a borrowed call argument (`append_int(~b, 1)`), a lens projection (`~fst(~p)`), a dead/live variable swap (`~h := fresh`), a borrowed pair unpack (`let (a, b) = ~p;`), or a borrowed sum match (`case ~e { ... }`)—begins with the prefix sigil `~`, giving both `LL(1)` single-token dispatch for the parser and immediate visual auditability for humans.
3. **Zero Implicit Currying (`T01`) & Mandatory Modular Headers**:
   Procedures take flat parameter lists `proc f(x: A, y: B / B') -> C` and first-class closures use `Fn((P1, P2), Ret)` (or `Fn(P1, Ret)`). Writing curried arrows `A -> B -> C` fails immediately at parse time with **`E-PARSE-CURRIED-FN`**. Every top-level `extern proc`, `proc`, `reactor`, `state`, `input`, `output`, `action`, and `reaction` declares explicit types so each declaration typechecks modularly in `O(|decl|)` using only top-level headers.
4. **Zero-Backtracking `LL(1)` Recursive Descent**:
   Type grammar (`PlainType`, `ParamType`, `RetType`) and expression grammar (`Expr`, `LensRef`, `LensExpr`) occupy syntactically disjoint slots separated by explicit delimiters (`:`, `->`, `[`, `]`, `{`, `}`), requiring zero lexer feedback hacks (no `typedef`-table lexer feedback) and at most 1 token of lookahead (`peek`), except empty-tuple `()` lookahead after `(`.

---

### 2. Lexical Grammar & Deterministic `Span` Mapping

#### 2.1 Source Encoding & 1-Based `Span` Coordinates
- Input `.lam` files must be valid UTF-8 text; invalid UTF-8 byte sequences fail immediately at CLI boundary with exit code `2`.
- Line breaks normalize `\r\n` and `\n` identically: line index starts at `1` and increments by `1` after each `\n`.
- Column indices are **1-based Unicode scalar value (`char`) offsets** from the start of the current line (`col >= 1`), matching `laminar_core::Span` (`crates/laminar-core/src/span.rs`):
  - Every multi-character token or AST node records a half-open range `Span { file, start_line, start_col, end_line, end_col }` where `(start_line, start_col)` is the 1-based coordinate of its first `char` and `(end_line, end_col)` is the 1-based coordinate immediately following its last `char` (so a 5-char token `total` at line `2`, column `3` has `start_col = 3, end_col = 8`, formatting via `Display` as `file.lam:2:3`).
  - Single-point synthetic or EOF locations use `end_line == start_line` and `end_col == start_col` (`Span::point`).

#### 2.2 Whitespace, Comments, Keywords, and Literals
- **Whitespace**: ASCII space (`0x20`), horizontal tab (`\t`), carriage return (`\r`), and newline (`\n`) separate tokens and are otherwise ignored.
- **Line Comments**: `//` outside tokens discards all characters up to (not including) the next `\n` or `EOF`. Nested block comments are omitted intentionally so lexing stays stateless.
- **Reserved Keywords** (exact case-sensitive match; forbidden as `Ident`):
  ```text
  action      actions     apply       assert      assert_cmp  Bool
  case        child       connect     decreases   Defer       Drop
  effects     else        ensures     extern      false       fn
  fst         if          in          inl         input       inr
  Int         invariant   lens        let         logical     Maybe
  min_delay   min_spacing none        of          OutLin      OutShare
  output      physical    policy      post        priority    proc
  reactor     reaction    Replace     requires    result      shutdown
  snd         some        sources     startup     state       stateless
  then        triggers    true        ActCap
  ```
- **Wildcard & Identifiers**:
  - `UNDERSCORE ::= "_"` (valid only in discard bindings `let _ = ...`, `let (x, _) = ...`, and owned `case` patterns `inl(_) => ...`).
  - `Ident ::= [A-Za-z_][A-Za-z0-9_]*` excluding `"_"` and reserved keywords. (Note: resource names such as `Buf`, `Bytes`, `Handle`, `List`, measure names `len`, `depth`, and reaction operations `send`, `omit`, `set`, `schedule` lex as standard `Ident`s.)
- **Literals**:
  - `IntLit ::= "0" | [1-9][0-9]*` (unsigned decimal digits parsed into `0..=i64::MAX`; negative constants `-c` are parsed via prefix `-` so `x-1` without spaces lexes cleanly as `Ident("x")`, `"-"`, `IntLit(1)` rather than mislexing `-1`). In `PlainType` position, `IntLit(1)` denotes unit scalar `1` and `IntLit(0)` denotes empty type `0`.
  - `BoolLit ::= "true" | "false"`.
  - `UnitLit ::= "(" ")"` (two adjacent tokens `"("` and `")"`).
- **Operators & Punctuation** (maximal munch):
  - Two-character tokens: `"->"`, `"<-"`, `"=>"`, `":="`, `"=="`, `"!="`, `"<="`, `">="`, `"&&"`, `"||"`.
  - Single-character tokens: `"("`, `")"`, `"{"`, `"}"`, `"["`, `"]"`, `","`, `";"`, `":"`, `"."`, `"~"`, `"!"`, `"+"`, `"-"`, `"*"`, `"/"`, `"<"`, `">"`, `"="`, `"|"`.
  - Unicode math synonyms: `"⊗"` (synonym for `"*"` in `PlainType`), `"⊕"` (synonym for `"+"` in `PlainType`), `"∧"` (synonym for `"&&"` in `RelFormula`).

---

### 3. Concrete `.lam` EBNF Grammar & 1-to-1 AST Elaboration

#### 3.1 Compilation Unit & Top-Level Declarations
```ebnf
Program       ::= TopDecl* EOF

TopDecl       ::= ContractClause* ( ExternDecl | ProcDecl )
                | ReactorDecl

ExternDecl    ::= "extern" "proc" Ident "(" ParamList? ")" "->" RetType
                  ContractClause* ";"

ProcDecl      ::= "proc" Ident "(" ParamList? ")" "->" RetType ProcBody

ParamList     ::= ProcParam ( "," ProcParam )* ","?
ProcParam     ::= Ident ":" ParamType

ProcBody      ::= Block                     // when RetType is PlainType -> FlowBody::Plain
                | "{" LensExpr "}"          // when RetType is FlowType  -> FlowBody::Lens
```
- Top-level `ExternDecl` and `ProcDecl` items collect in source order into `laminar_flow::FlowModule`, while `ReactorDecl` items collect into `laminar_reactor::ReactorModule` (defaulting `root` to the last `ReactorDecl` in the file when `--reactor` is omitted).
- On `ExternDecl`, leading and trailing `ContractClause*` merge into a single `ProcContracts` record (`decreases` on `extern proc` is rejected with `E-PARSE-UNEXPECTED-TOKEN`).

#### 3.2 Types (`PlainType`, `FlowType`, `ParamType`, `RetType`)
```ebnf
RetType       ::= PlainType ( "/" PlainType )?
ParamType     ::= PlainType ( "/" PlainType )?
FlowType      ::= PlainType "/" PlainType

PlainType     ::= SumType
SumType       ::= TensorType ( ( "+" | "⊕" ) TensorType )*     // right-associative: PlainType::Sum
TensorType    ::= PrefixType ( ( "*" | "⊗" ) PrefixType )*     // right-associative: PlainType::Tensor
PrefixType    ::= "!" PrefixType                               // PlainType::Shared
                | AtomType

AtomType      ::= "1"                                          // PlainType::unit()
                | "0"                                          // PlainType::Empty
                | "Int"                                        // PlainType::int()
                | "Bool"                                       // PlainType::bool_ty()
                | "Maybe" "(" PlainType ")"                    // desugars to: 1 + PlainType
                | "Fn" "(" FnParamSpec "," RetType ")"         // PlainType::Fn
                | Ident ( "(" PlainType ")" )?                 // PlainType::Resource (e.g. Buf, List(Buf))
                | "(" PlainType ")"                            // parenthesized PlainType (no "/" inside!)

FnParamSpec   ::= "(" ")"                                      // 0 parameters: vec![]
                | "(" ParamType ( "," ParamType )+ ","? ")"    // >= 2 parameters
                | ParamType                                    // 1 parameter (including parenthesized PlainType)
```
- **Deterministic `FnParamSpec` Factorization**: After consuming `"Fn" "("`, if `peek == "("` and `peek_next == ")"`, consume `"(" ")"` (`0` params). If `peek == "("`, parse the inner `PlainType`: if followed inside `"("` by `"/"`, parse `"/" PlainType` so `p₁` is a `Flow` `ParamType`; if followed by `","`, parse remaining `ParamType`s until `")"` (`>= 2` params); otherwise consume `")"` and continue any outer `*`, `+`, or `/` suffix for a single `ParamType`. Zero parser backtracking is required.
- **Currying Trap Guard (`T01`)**: Immediately after parsing `RetType` or `ParamType`, if `peek == "->"`, abort with **`E-PARSE-CURRIED-FN`**.
- **Syntactic Flow-Nesting Exclusion**: Because `"(" PlainType ")"` parses `PlainType` rather than `ParamType`, illegal nested flow types such as `(Buf / Buf) * Int`, `!(Buf / Buf)`, and `List(Buf / Buf)` are ungrammatical by construction (`specs/001-flow-to-lpvm.md` §1.1).

#### 3.3 Declarative Relational Contracts (`requires`, `ensures`, `decreases`, `invariant`)
```ebnf
ContractClause ::= "requires"  RelFormula
                 | "ensures"   RelFormula
                 | "decreases" VarExpr

RelFormula     ::= "true"
                 | "false"
                 | RelAtom ( ( "&&" | "∧" ) RelAtom )*

RelAtom        ::= RelLinExpr CmpOp RelLinExpr
                 | CmpOp "(" RelLinExpr "," RelLinExpr ")"

CmpOp          ::= "==" | "!=" | "<" | "<=" | ">" | ">="

RelLinExpr     ::= PosTerm ( ( "+" | "-" ) IntLit )?
                 | QualVar "-" QualVar                         // normalized difference: x - y == c  ==>  x == y + c

VarExpr        ::= PosTerm ( ( "+" | "-" ) IntLit )?
                 | PosTerm "-" PosTerm                         // VarExpr::Diff(lhs, rhs), e.g. len(b) - i

PosTerm        ::= "-"? IntLit                                 // PosTerm::Const(c)
                 | "result"                                    // return/focus head output register
                 | "post" "(" Ident ")"                        // exit residual register of flow param
                 | Ident "(" ContractTarget ")"                // PosTerm::Measure { measure, reg }, e.g. len(b)
                 | QualVar                                     // PosTerm::Var

ContractTarget ::= "result" | "post" "(" Ident ")" | QualVar
QualVar        ::= Ident ( "." Ident )*                        // `x` in procs; `child.state` in reactor invariants
```
- **Algebraic Difference Normalization**: Writing `x - y == 0` (or `snd.sent - rcv.rcvd == 0`) in `RelAtom` normalizes directly to `RelAtom { op, lhs: Base(Var(x)), rhs: Base(Var(y)) }` (and `x - y <= c` normalizes to `VarOffset { reg: y, offset: c }`), mapping `1`-to-`1` onto `laminar_core::RelAtom` (`crates/laminar-core/src/lpvm.rs`).
- **Contract Register Binding**: During `LowerToLpvm`, parameter identifier `p` binds to its entry `LPVM_L` input register (`<p>_0`), `result` in `ensures` binds to the first head output (`outputs[0]`), and `post(p)` binds to flow parameter `p`'s residual head output (`<p>_out_0`).

#### 3.4 Value Expressions, Statement Blocks, and Flow Lenses
```ebnf
Block         ::= "{" Stmt* Expr? "}"

Stmt          ::= "let" BindIdent "=" Expr ";"                 // ExprKind::Let
                | "let" "(" BindIdent "," BindIdent ")" "=" LensRef ";"   // ExprKind::LetPairLens
                | "let" "(" BindIdent "," BindIdent ")" "=" Expr ";"      // ExprKind::LetPair
                | "assert" Expr CmpOp Expr ";"                 // desugars to __assert_<op>(lhs, rhs)
                | "assert_cmp" CmpOp "(" Expr "," Expr ")" ";" // canonical IR-mirror synonym
                | Expr ";"                                     // desugars to: let _ = Expr;

BindIdent     ::= Ident | "_"

Expr          ::= AssignExpr
AssignExpr    ::= LensRef ":=" Expr                            // ExprKind::Assign (target := value)
                | OrExpr

OrExpr        ::= AndExpr ( "||" AndExpr )*                    // BinOp::Or  (left-assoc)
AndExpr       ::= CmpExpr ( "&&" CmpExpr )*                    // BinOp::And (left-assoc)
CmpExpr       ::= AddExpr ( CmpOp AddExpr )?                   // non-associative scalar comparison
AddExpr       ::= MulExpr ( ( "+" | "-" ) MulExpr )*           // BinOp::Add | BinOp::Sub (left-assoc)
MulExpr       ::= PrefixExpr ( "*" PrefixExpr )*               // BinOp::Mul (left-assoc)

PrefixExpr    ::= "!" PrefixExpr                               // ExprKind::PromoteShared
                | "-" PrefixExpr                               // folds Int(-n), else 0 - expr
                | PrimaryExpr

PrimaryExpr   ::= "(" ")"                                      // ExprKind::Unit
                | "(" Expr ( "," Expr )+ ","? ")"              // right-folded ExprKind::Pair
                | "(" Expr ")"                                 // grouped Expr
                | IntLit                                       // ExprKind::Int
                | BoolLit                                      // ExprKind::Bool
                | IfExpr                                       // ExprKind::If
                | CaseExpr                                     // ExprKind::CaseSum | CaseSumLens
                | ClosureExpr                                  // ExprKind::Closure
                | "inl" "[" PlainType "]" "(" Expr ")"         // ExprKind::Inl { val, right_ty }
                | "inr" "[" PlainType "]" "(" Expr ")"         // ExprKind::Inr { left_ty, val }
                | "none" "[" PlainType "]"                     // sugar: inl[PlainType](())
                | "some" "(" Expr ")"                          // sugar: inr[1](Expr)
                | "apply" "(" Expr "," CallArg ")"             // explicit ExprKind::ApplyClosure
                | Ident "(" CallArgList? ")"                   // Call (or ApplyClosure if Ident is local var)
                | Ident                                        // ExprKind::Var
                | Block

IfExpr        ::= "if" Expr "then"? Block "else" ( Block | IfExpr )

CaseExpr      ::= "case" ( LensRef | Expr ) "of"? "{" CaseArms "}"
CaseArms      ::= "inl" "(" OptBind ")" "=>" Expr "," "inr" "(" OptBind ")" "=>" Expr ","?
                | "none" "=>" Expr "," "some" "(" BindIdent ")" "=>" Expr ","?
OptBind       ::= BindIdent?                                   // `inl()` desugars to `inl(_)`

ClosureExpr   ::= "fn" "(" Ident ":" ParamType ")" "->" PlainType Block

CallArgList   ::= CallArg ( "," CallArg )* ","?
CallArg       ::= LensRef                                      // CallArg::Lens (starts with "~")
                | Expr                                         // CallArg::Val

LensRef       ::= "~" LensAtom
LensAtom      ::= "fst" "(" LensRef ")"                        // LensExprKind::Fst
                | "snd" "(" LensRef ")"                        // LensExprKind::Snd
                | Ident "." Ident                              // child port capability `~child.port` in reactions
                | Ident "(" CallArgList? ")"                   // LensExprKind::CallLens
                | Ident                                        // LensExprKind::Var
                | "(" LensExpr ")"                             // parenthesized complex lens

LensExpr      ::= LensRef
                | "fst" "(" LensRef ")"
                | "snd" "(" LensRef ")"
                | "lens" "(" Ident ":" PlainType ")" "<-" Expr ( "in" Expr | Block )
                | "let" "(" Ident "," Ident ")" "=" LensRef ( ";" | "in" ) LensExpr
                | "if" Expr "then"? "{" LensExpr "}" "else" ( "{" LensExpr "}" | LensExpr )
```
- **Block Desugaring Rules**:
  1. An empty block `{}` or a block whose final item is `;`-terminated (`{ stmt₁; stmt₂; }`) appends an implicit trailing `()` (`ExprKind::Unit` at the closing `}`), so `-> 1` procedures and reactions never require boilerplate trailing `()` unless desired.
  2. An expression statement `e;` inside `{ ... }` desugars to `let _ = e;`, delegating linear-drop rejection (`E-FLOW-UNCONSUMED-LINEAR` if `¬Unrestricted(typeof(e))`) directly to `laminar_flow::check`.
- **Missing-`~` Parse Repair (`E-PARSE-MISSING-TILDE`)**:
  - If `":="` appears immediately after `OrExpr` (e.g., `total := total + 1` instead of `~total := total + 1`), the parser halts with **`E-PARSE-MISSING-TILDE`** spanning the LHS target expression.
  - If reserved lens keywords `"fst"`, `"snd"`, or `"lens"` appear in `PrimaryExpr` without a leading `"~"` (or if `"fst"`/`"snd"` receive a non-`"~"` argument), the parser halts with **`E-PARSE-MISSING-TILDE`**.
- **Lexical Call vs. Closure Resolution**: The parser maintains a lexical set of locally bound value/parameter identifiers (`ProcParam`, `let`, `case`, `fn`). For `Ident(args...)`, if `Ident` is in the local variable set and `args.len() == 1`, it constructs `ExprKind::ApplyClosure { func: Var(Ident), arg }`; otherwise it constructs `ExprKind::Call { callee: Ident, args }`.

#### 3.5 Reactor & Reaction Declarations (`Reactor⁰`)
```ebnf
ReactorDecl   ::= "reactor" Ident "{" ReactorMember* "}"

ReactorMember ::= "state" Ident ":" PlainType ( "=" Expr )? ";"
                | "input" Ident ":" PlainType ";"
                | "output" Ident ":" PlainType ";"
                | ( "logical" | "physical" ) "action" Ident ":" PlainType ActionAttrs? ";"
                | "child" Ident "=" Ident ";"
                | "connect" PortRef "->" PortRef ";"
                | "invariant" RelFormula ";"
                | ReactionDecl

PortRef       ::= Ident ( "." Ident )?                         // PortRef::Local | PortRef::Child

ActionAttrs   ::= "[" ActionAttr ( "," ActionAttr )* ","? "]"
ActionAttr    ::= "min_delay" ":" IntLit
                | "min_spacing" ":" IntLit
                | "policy" ":" ( "Defer" | "Drop" | "Replace" )

ReactionDecl  ::= "reaction" Ident ReactionPrio "(" ReactionClauses ")" "->" "1" Block
ReactionPrio  ::= "priority" IntLit                            // k >= 1 -> Priority::Ordered(k)
                | "stateless"                                  // Priority::Stateless

ReactionClauses ::= ReactionClause ( "," ReactionClause )* ","?
ReactionClause  ::= "state"    ":" Ident ":" FlowType
                  | "triggers" ":" "(" TrigBinding ( "," TrigBinding )* ","? ")"
                  | "sources"  ":" "(" SrcBinding  ( "," SrcBinding )*  ","? ")"
                  | "effects"  ":" "(" EffBinding  ( "," EffBinding )*  ","? ")"
                  | "actions"  ":" "(" ActBinding  ( "," ActBinding )*  ","? ")"

TrigBinding   ::= "startup"                                    // TriggerBinding::startup
                | "shutdown"                                   // TriggerBinding::shutdown
                | BindIdent ":" PortRef                        // Port or Action trigger binding
                | PortRef                                      // 1-typed unit port/action trigger

SrcBinding    ::= Ident ":" PortRef ( ":" "Maybe" "(" PlainType ")" )?
EffBinding    ::= PortRef ":" ( "OutLin" | "OutShare" ) "(" PlainType ")"
ActBinding    ::= Ident ":" "ActCap" "(" PlainType ")"
```
- Every `ReactorDecl` maps `1`-to-`1` onto `laminar_reactor::ReactorDecl` (`crates/laminar-reactor/src/model.rs`):
  - In `TrigBinding`, a single identifier `x : target` resolves `target` against the enclosing reactor's declared `actions` first, else `PortRef::Local(target)` (`inputs` / child ports).
  - Each `ReactionDecl` body is typechecked as a `λ_F⁰` procedure against the elaborated parameter list from `specs/002-reactor-ownership.md` §2.1 (`send(~q, v)`, `omit(~q)`, `set(~q, v)`, `schedule(~a, delay, v)`), checking undeclared reactor symbols against the shadow symbol table (`E-REACTOR-UNDECLARED-ACCESS`) and rejecting capability captures inside closures (`E-REACTOR-CLOSURE-ESCAPE`), then lowered to `ReactionBody` (`ReactionBlock` / `ReactionOp` / `ReactionEnd`).
  - Declaring `invariant φ;` on container or leaf reactor `R` generates two `Oct_≠` obligations in Stage 4: (1) **Initiation**: default initial states of `R*(R)` satisfy `φ`; and (2) **Consecution**: `step_tag_<R>` satisfies `requires φ_in` and `ensures φ_out`.

---

### 4. Six-Stage Deterministic Pipeline & Translation-Validation Kernel

All `.lam` compilation subcommands execute prefixes of one linear, side-effect-free 6-stage pipeline orchestrated in `crates/laminar-pipeline/`:

```text
  .lam UTF-8 source
         │
         ▼
  [Stage 1: Lex/Parse]                 ──► E-PARSE-{MISSING-TILDE, CURRIED-FN, UNEXPECTED-TOKEN}
         │  (FlowModule, ReactorModule?, Contracts)
         ▼
  [Stage 2: FlowCheck & ReactorVerify] ──► E-FLOW-*, E-REACTOR-*
         │  (CheckedModule, VerifiedReactorModule?)
         ▼
  [Stage 3: LowerToLpvm]               (Tier-1 split lenses, Tier-2 zippers, step_tag, AssertCmp)
         │  (Raw LpvmModule, ExternSigs)
         ▼
  [Stage 4: HornVerify & NeedednessDCE]──► E-VERIFY-{DIV-BY-ZERO, UNPROVEN-ASSERT, PRECOND-UNMET,
         │                                           POSTCOND-UNMET, NONTERMINATING-RECURSION}
         │  (Assertion-erased, DCE-optimized LpvmModule)
         ▼
  [Stage 5: TranslationValidateLpvm]   ──► E-LPVM-* (independent linear single-consumer kernel)
         │  (Validated LpvmModule)
         ▼
  [Stage 6: Eval/Run]                  (Zero-backtracking eval_proc / superdense EventQueue loop)
```

#### Theorem (Post-Optimization Translation Validation Eliminates Optimizer Trust)
In conventional compilers, memory-safety guarantees computed in the frontend (`Stage 2`) can be silently invalidated by bugs in IR lowering (`Stage 3`) or dead-code/parameter elimination (`Stage 4`, e.g., an erroneous `Id_p` fixpoint or `pure_observer` rewrite). Laminar closes this soundness gap by running `laminar_lpvm::verify_module` (`crates/laminar-lpvm/src/verify.rs`) **after** `laminar_verify::verify_and_optimize` (`Stage 5`):

1. **Disjoint Small Kernel**: `laminar_lpvm::verify_module` is a standalone syntax-directed pass over the final `LpvmModule` with zero dependency on `laminar-flow`, `laminar-reactor`, `Oct_≠` DBMs, or Boolean neededness summaries.
2. **Four Local Decidable Checks**: Along every root-to-leaf path `π` of every `LpvmProc`, Stage 5 verifies:
   - *(TV-1)* No `1`-typed unit registers (`!ty.is_unit_erased()`) and only erased ground `PlainType`s (`E-LPVM-UNIT-REG`);
   - *(TV-2)* Strict single assignment (`E-LPVM-REDEF`), def-before-use (`E-LPVM-UNBOUND-REG`, `E-LPVM-UNBOUND-OUTPUT`), and `Unrestricted` scalar guards on every `switch_cmp` (`T02`);
   - *(TV-3)* Exact arity and `PlainType` agreement on all primitive, pack/unpack/inspect, and interprocedural calls after Phase-2 parameter/output stripping (`E-LPVM-ARITY-MISMATCH`, `E-LPVM-TYPE-MISMATCH`, `E-LPVM-UNKNOWN-CALLEE`);
   - *(TV-4)* **Exact syntactic consumer count `1`** (`goal` inputs + leaf head outputs) for every defined register `v : A` with `¬Unrestricted(A)` (`E-LPVM-LINEAR-DROP`, `E-LPVM-LINEAR-DOUBLE-USE`).
3. **Runtime Soundness Corollary**: Because every `switch_cmp ⊘(x, y)` branches on involutive scalar complements (`⊘` vs. `¬⊘`) with zero backtracking (`T02`), *(TV-1)*–*(TV-4)* directly imply that at every step of `Stage 6`, every live linear resource (`Buf`, `Handle`, `List(A)`, `Zip_*`, `ActQ<*>`) has reference count **identically `1`**. Consequently, **no bug in lowering (`Stage 3`) or neededness DCE (`Stage 4`) can ever cause a runtime linear double-use, use-after-free, or leaked linear register**—any defective transformation is rejected before execution in `Stage 5`.

---

### 5. CLI Subcommands & Agent-Repair Protocol (`--diagnostics=text|json`)

#### 5.1 Command-Line Interface
```text
laminar check     <file.lam> [--diagnostics=text|json]
laminar verify    <file.lam> [--diagnostics=text|json]
laminar emit-lpvm <file.lam> [--unoptimized] [--diagnostics=text|json]
laminar run       <file.lam> (--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>])
                             [--diagnostics=text|json]
```
- **`laminar check`** *(Stages 1, 2, 3, 5)*: Runs lexing/parsing, `λ_F⁰` flow typechecking, `Reactor⁰` ownership and causality DAG analysis, `LPVM_L` lowering, and `LPVM_L` translation validation (skipping `Oct_≠` verification for rapid structural feedback). Prints `OK: checked <file.lam>` on `stdout`.
- **`laminar verify`** *(Stages 1, 2, 3, 4, 5)*: Runs the full verification, assertion-erasure, 2-phase neededness DCE, and post-DCE translation-validation pipeline. Prints `OK: verified <file.lam> (<P> proc(s), <R> reactor(s))` on `stdout`.
- **`laminar emit-lpvm`** *(Stages 1–5; omits Stage 4 iff `--unoptimized`)*: Emits the canonical deterministic `LPVM_L` module (`LpvmModule` `Display` format) to `stdout`.
- **`laminar run`** *(Stages 1–6)*: Verifies and optimizes the module first (never executing unverified code), then either:
  - `--entry <proc> [--arg <lit>]*`: Evaluates `<proc>` via `laminar_lpvm::eval_proc` (supporting scalar `Int`/`Bool` literals and `buf[...]`) and prints deterministic outputs and `ExecTrace` step summary to `stdout`.
  - `--reactor <Name> [--steps <N>]` (default `--steps 16`): Steps root reactor `<Name>` across up to `<N>` superdense tags `(t, m)` from `(0, 0)`, draining `shutdown` cleanly at completion, and prints final state bindings and tag trace to `stdout`.

#### 5.2 Exit Codes, Deterministic Ordering, and Wire Format
| Exit Code | Meaning | `stdout` | `stderr` |
| :--- | :--- | :--- | :--- |
| **`0`** | Verified (and executed, for `run`) with `0` diagnostics | Command output (`OK: ...`, `LPVM_L`, or `run` result) | Empty |
| **`1`** | Static check / verification rejected input (`>= 1` `Diagnostic`) | Sorted `Diagnostic` blocks (`text`) or JSON-Lines (`json`) | Empty |
| **`2`** | CLI flag error, missing file, I/O failure, or invalid UTF-8 | Empty | Single-line `CLI ERROR: ...` |

- **Deterministic Sorting**: Prior to serialization, diagnostics are deduplicated and sorted lexicographically by `(location.file, location.start_line, location.start_col, code)`.
- **`--diagnostics=text` (Default)**: Renders each `Diagnostic` via `Diagnostic::format_block()` (`crates/laminar-core/src/diag.rs`), separated by a blank line.
- **`--diagnostics=json` (Discharging `OQ-000-1`)**: Renders RFC 8259 **JSON-Lines (JSONL)** on `stdout`—exactly one single-line JSON object per `Diagnostic` via `Diagnostic::to_json_line()` terminated by `\n`:
  ```json
  {"code":"E-...","location":{"file":"...","start_line":1,"start_col":1,"end_line":1,"end_col":5},"violation":"...","repair":["..."],"blind_spot":"..."}
  ```
- **Parse-Repair Diagnostic Codes (`Stage 1`)**:
  1. **`E-PARSE-MISSING-TILDE`**: Missing `~` sigil on `:=` assignment target, `fst`/`snd` lens projection, or `lens` expression in value context.
  2. **`E-PARSE-CURRIED-FN`**: Curried `->` arrow inside a parameter, return, or `Fn(...)` type (`T01`).
  3. **`E-PARSE-UNEXPECTED-TOKEN`**: Any other `LL(1)` token mismatch, reporting the exact expected token class and observed token with concrete delimiter/keyword insertion repairs.

---

## Positive Examples

### POS-01: Verified Zero-Copy `Buf` Packet Builder (`requires`, `assert`, `pure_observer` Collapse)
- **File (`packet_header.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;

  requires 1 <= len(b)
  ensures  len(b) >= 1
  proc write_header_and_freeze(b: Buf, magic: Int, ver: Int) -> !Bytes {
    let n = len_buf(~b);
    assert 0 < n;
    set_buf(~b, 0, magic);
    append_int(~b, ver);
    freeze_buf(b)
  }
  ```
- **CLI Invocation & Output (`laminar emit-lpvm packet_header.lam`, exit code `0`)**:
  ```text
  requires <=(1, len(b_0))
  ensures  >=(len(b_0), 1)
  write_header_and_freeze(b_0 : Buf, magic_0 : Int, ver_0 : Int ; out_0 : !Bytes) <-
    set_buf(b_0, 0, magic_0 ; b_2 : Buf),
    append_int(b_2, ver_0 ; b_3 : Buf),
    freeze_buf(b_3 ; out_0 : !Bytes).
  ```
  *(Stage 4 proves `assert_cmp <(0, n_0)` and `set_buf` bounds `0 <= 0 < len(b_1)` from `1 <= len(b_0)`, erases `assert_cmp`, and collapses `len_buf(b_0 ; n_0, b_1)` via `DCE-PureObserver` (`[b_1 ↦ b_0]`); Stage 5 validates exact use-count `1` on `b_0`, `b_2`, and `b_3`.)*

### POS-02: Total Recursive `nth_buf` Linear List Zipper Lens (`-> Buf / Buf`, `decreases`)
- **File (`nth_lens.lam`)**:
  ```lam
  extern proc uncons_buf(xs: List(Buf)) -> Buf * List(Buf)
    requires 1 <= len(xs)
    ensures  len(xs) >= 1;
  extern proc cons_buf(h: Buf, t: List(Buf)) -> List(Buf);
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;

  requires  0 <= i && i < len(xs)
  decreases i
  proc nth_buf(xs: List(Buf) / List(Buf), i: Int) -> Buf / Buf {
    let (h, t) = ~(lens (p: Buf * List(Buf)) <- uncons_buf(xs) {
      let (h_new, t_new) = p;
      ~xs := cons_buf(h_new, t_new)
    });
    if i == 0 {
      ~h
    } else {
      ~nth_buf(~t, i - 1)
    }
  }

  requires 0 <= i && i < len(xs)
  proc write_ninety_nine(xs: List(Buf) / List(Buf), i: Int) -> 1 {
    append_int(~nth_buf(~xs, i), 99)
  }
  ```
- **CLI Invocation & Output (`laminar verify nth_lens.lam`, exit code `0`)**:
  ```text
  OK: verified nth_lens.lam (3 proc(s), 0 reactor(s))
  ```
  *(Tier-2 defunctionalization splits `nth_buf` into first-order `nth_buf_get` and `nth_buf_put` over `Zip_nth_buf`; `write_ninety_nine` lowers to `nth_buf_get(xs_0, i_0 ; focus_0, z_0), append_int(focus_0, 99 ; res_0), nth_buf_put(z_0, res_0 ; xs_1)` and passes both Stage 4 `Oct_≠` variant checking and Stage 5 linearity validation.)*

### POS-03: Two-Reactor `Conservation` System with Proven `sent - rcvd == 0` Invariant
- **File (`conservation.lam`)**:
  ```lam
  reactor Sender {
    state  sent : Int = 0;
    input  tick : 1;
    output xfer : Int;

    reaction emit priority 1 (
      state:    sent : Int / Int,
      triggers: (tick),
      effects:  (xfer : OutShare(Int))
    ) -> 1 {
      ~sent := sent + 1;
      set(~xfer, 1);
    }
  }

  reactor Receiver {
    state rcvd : Int = 0;
    input xfer : Int;

    reaction ingest priority 1 (
      state:    rcvd : Int / Int,
      triggers: (v : xfer)
    ) -> 1 {
      ~rcvd := rcvd + v;
    }
  }

  reactor Conservation {
    input tick : 1;
    child snd = Sender;
    child rcv = Receiver;
    connect tick -> snd.tick;
    connect snd.xfer -> rcv.xfer;
    invariant snd.sent - rcv.rcvd == 0;
  }
  ```
- **CLI Invocation & Output (`laminar verify conservation.lam`, exit code `0`)**:
  ```text
  OK: verified conservation.lam (3 proc(s), 3 reactor(s))
  ```
  *(Stage 3 normalizes `snd.sent - rcv.rcvd == 0` to `==(sent_0, rcvd_0)`, verifies initiation `0 == 0` at tag `(0, 0)`, and proves consecution `requires ==(sent_0, rcvd_0)` $\implies$ `ensures ==(sent_1, rcvd_1)` across both `Absent` and `Present` branches of `step_tag_Conservation` in `Oct_≠`.)*

### POS-04: `RetryWorker` Superdense `(0, 1)` Microstep Loop Execution
- **File (`retry_worker.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor RetryWorker {
    state attempts : Int = 0;
    output done    : Int;
    logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];

    reaction boot priority 1 (
      state:    attempts : Int / Int,
      triggers: (startup),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      let b = alloc_buf(10);
      ~attempts := 1;
      schedule(~retry, 0, b);
    }

    reaction step priority 2 (
      state:    attempts : Int / Int,
      triggers: (b : retry),
      effects:  (done : OutShare(Int)),
      actions:  (retry : ActCap(Buf))
    ) -> 1 {
      append_int(~b, attempts);
      if attempts >= 3 {
        let total = checksum_and_free(b);
        set(~done, total);
      } else {
        ~attempts := attempts + 1;
        schedule(~retry, 0, b);
      }
    }
  }
  ```
- **CLI Invocation & Output (`laminar run retry_worker.lam --reactor RetryWorker --steps 5`, exit code `0`)**:
  ```text
  OK: RetryWorker completed 4 tag step(s) through (0, 3)
    state attempts = 3
    last output done = Present(16)
    live_bufs = 0, leaked = 0
  ```
  *(Tag `(0, 0)` allocates `Buf[10]` and schedules `retry` for `(0, 1)`; tags `(0, 1)`, `(0, 2)`, and `(0, 3)` append `1`, `2`, `3` in place (`10 + 1 + 2 + 3 = 16`) and consume `b` cleanly at `(0, 3)` with zero copies or reference counts.)*

---

## Negative Examples & Repair Diagnostics

### NEG-01: Surface Syntax Traps — Missing `~` on Assignment (`E-PARSE-MISSING-TILDE`) & Curried Arrow (`E-PARSE-CURRIED-FN`, `T01`)
- **Invalid Input A (`missing_tilde.lam`)**:
  ```lam
  proc bump_counter(total: Int / Int, delta: Int) -> 1 {
    total := total + delta;
  }
  ```
- **Expected CLI Output A (`laminar check missing_tilde.lam`, exit code `1`)**:
  ```text
  FAIL [E-PARSE-MISSING-TILDE] missing_tilde.lam:2:3
    violation:  Lens assignment `:=` requires an explicit `~` flow-lens target, found value expression `total`.
    repair:     (1) Prefix the assignment target with `~`: `~total := total + delta;`; OR (2) use `let total = total + delta;` if binding a new local shadow variable instead of updating a lens
    blind_spot: Enforces syntactic `~` lens markers at parse time, not flow-type compatibility (`Stage 2`).
  ```
- **Invalid Input B (`curried_sig.lam`)**:
  ```lam
  proc add_curried(x: Int) -> Int -> Int {
    fn(y: Int) -> Int { x + y }
  }
  ```
- **Expected CLI Output B (`laminar check curried_sig.lam`, exit code `1`)**:
  ```text
  FAIL [E-PARSE-CURRIED-FN] curried_sig.lam:1:33
    violation:  Unexpected `->` in return type after `Int`: flow functions in Laminar do not curry (`T01`).
    repair:     (1) Uncurry into a multi-parameter procedure header `proc add_curried(x: Int, y: Int) -> Int`; OR (2) write an explicit closure return type `-> Fn(Int, Int)` (or `-> !Fn(Int, Int)` when captures are `Unrestricted`)
    blind_spot: Rejects curried `->` type syntax (`T01`), not illegal borrow captures inside closure bodies (`E-FLOW-CLOSURE-BORROW`).
  ```

### NEG-02: Simultaneous Aliased Mutable Flow Borrows (`E-FLOW-BORROW-CONFLICT`)
- **Invalid Input (`self_merge.lam`)**:
  ```lam
  extern proc merge_into(dst: Buf / Buf, src: Buf / Buf) -> 1;
  proc self_merge(b: Buf / Buf) -> 1 {
    merge_into(~b, ~b)
  }
  ```
- **Expected CLI Output (`laminar check self_merge.lam`, exit code `1`)**:
  ```text
  FAIL [E-FLOW-BORROW-CONFLICT] self_merge.lam:3:18
    violation:  Variable `b` (`Buf`) is borrowed simultaneously in argument 1 (`~b` at self_merge.lam:3:14) and argument 2 (`~b` at self_merge.lam:3:18) of `merge_into`. Disjoint context splitting forbids overlapping flow lenses.
    repair:     (1) Pass two distinct `Buf` values to `merge_into`; OR (2) explicitly clone or extract the source data before mutating `~b`
    blind_spot: Enforces single-consumer linearity and disjoint borrows along terminating paths, not recursion termination.
  ```

### NEG-03: Off-by-One Static Buffer Assertion in JSON-Lines Mode (`E-VERIFY-UNPROVEN-ASSERT`, `--diagnostics=json`)
- **Invalid Input (`bounds_off_by_one.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
  requires 0 <= i && i <= len(b)
  proc write_slot_buggy(b: Buf, i: Int, val: Int) -> Buf {
    let n = len_buf(~b);
    assert i < n;
    set_buf(~b, i, val);
    b
  }
  ```
- **Expected CLI Output (`laminar verify bounds_off_by_one.lam --diagnostics=json`, exit code `1`, single-line JSONL on `stdout`)**:
  ```json
  {"code":"E-VERIFY-UNPROVEN-ASSERT","location":{"file":"bounds_off_by_one.lam","start_line":4,"start_col":1,"end_line":9,"end_col":2},"violation":"Compile-time assertion `assert_cmp <(i_0, n_0)` fails for entry witness `i_0 = 0, val_0 = 0, len(b_0) = 0` (`n_0 = 0`).","repair":["Strengthen `write_slot_buggy`'s `requires` contract so `i_0 < n_0` holds on entry","replace static `assert_cmp <(i_0, n_0)` with runtime `switch_cmp <(i_0, n_0)` handling the failing boundary"],"blind_spot":"Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers."}
  ```

### NEG-04: Topology-Level Linear Port Multicast Fan-Out (`E-REACTOR-LINEAR-FANOUT`)
- **Invalid Input (`bad_broadcast.lam`)**:
  ```lam
  extern proc alloc_buf(seed: Int) -> Buf;
  extern proc checksum_and_free(b: Buf) -> Int;

  reactor Producer {
    input  seed : Int;
    output pkt  : Buf;
    reaction emit stateless (triggers: (s : seed), effects: (pkt : OutLin(Buf))) -> 1 {
      send(~pkt, alloc_buf(s));
    }
  }

  reactor Consumer {
    input pkt : Buf;
    reaction ingest stateless (triggers: (b : pkt)) -> 1 {
      let _ = checksum_and_free(b);
    }
  }

  reactor BadBroadcast {
    input seed : Int;
    child src = Producer;
    child c1  = Consumer;
    child c2  = Consumer;
    connect seed -> src.seed;
    connect src.pkt -> c1.pkt;
    connect src.pkt -> c2.pkt;
  }
  ```
- **Expected CLI Output (`laminar check bad_broadcast.lam`, exit code `1`)**:
  ```text
  FAIL [E-REACTOR-LINEAR-FANOUT] bad_broadcast.lam:26:3
    violation:  Linear port `src.pkt : Buf` (`¬Unrestricted(Buf)`) fans out to 2 downstream consumers (`c1.ingest` at bad_broadcast.lam:25:3, `c2.ingest` at bad_broadcast.lam:26:3). Linear move ports require `|Readers| == 1` to avoid aliasing or runtime reference counting.
    repair:     (1) Freeze the payload to a sharable type (`!Bytes` via `freeze_buf`) and change port types to `!Bytes`; (2) chain downstream reactors as a 1-to-1 linear pipeline; OR (3) declare distinct linear output ports on `Producer` and explicitly clone the payload before sending
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-004-1 (Multi-File Module Imports & Acyclic Package Graphs)**:
  `.lam` v0 compiles self-contained single-file translation units so AI agents see every signature in one context window. When multi-file projects are introduced, imports should form an explicit static DAG (`import "path.lam" exposing (foo, Bar);`) checked for cycle freedom alongside `BOARD.md` and `γ_N`, keeping modular signature lookup `O(1)` without ambient global namespaces.
- **Open Question OQ-004-2 (Byte-Slice & UTF-8 String Literals with Static Length Measures)**:
  `.lam` v0 represents buffers and immutable payloads via `Buf`, `!Bytes`, and `Int`/`Bool` scalars. Adding immutable byte-slice literals (`b"..." : !Bytes`) with automatic `Oct_≠` measure axioms `len(lit) == k` will enable zero-copy protocol header parsing without dynamic length initialization.
- **Open Question OQ-004-3 (Host FFI Bindings & Physical-Action Ingress Drivers)**:
  `extern proc` declarations and `physical action` declarations currently execute against built-in `crates/laminar-lpvm/` primitives and test harnesses. Native host integration will require a capability-safe Rust FFI registration macro enforcing that host callbacks honor `Buf / Buf` in-place linearity and push `physical action` linear payloads via the non-dropping `try_push_phys(v : A) -> 1 + A` queue contract (`specs/002-reactor-ownership.md` §3.3).
- **Blind Spots**:
  1. **`laminar check` vs. `laminar verify` Boundary**: Running `laminar check` executes Stages 1, 2, 3, and 5—proving syntax validity, flow linearity, reactor ownership/causality, and `LPVM_L` single-consumer well-formedness—**but skips Stage 4 (`Oct_≠`)**, so division-by-zero, unproven `assert`, and non-terminating recursion are caught only by `laminar verify`, `laminar emit-lpvm`, and `laminar run`.
  2. **Cross-Tag Reactor Zeno Microstep Loops (`T03`)**: Even `laminar verify` proves termination per reaction (`decreases`) and acyclicity per tag (`γ_N`), **not** boundedness of zero-delay `logical action` chains `(t, 0), (t, 1), ...` across superdense tags (`POS-04` relies on runtime `--steps <N>` or future cross-tag ranking invariants on reactor state).
  3. **Trusted `extern proc` Contracts**: Stage 4 (`Oct_≠`) and Stage 5 (`TranslationValidateLpvm`) treat `extern proc` signatures and `requires`/`ensures` clauses as trusted axioms; an inaccurate contract on a host foreign procedure is not verified against external C/Rust machine code.
