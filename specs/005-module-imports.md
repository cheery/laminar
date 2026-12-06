# Specification 005: Multi-File `.lam` Module Imports, Root-Confined Acyclic Package Graphs, and Canonical Linking

## Purpose

`CHARTER.md`, `DECISIONS.md` (`DEC-003`, `DEC-004`, `DEC-006`, `DEC-007`), and `specs/004-surface-and-pipeline.md` establish Laminar's single-file `.lam` surface syntax, 6-stage compilation pipeline (`crates/laminar-pipeline/`), and machine-patchable CLI protocol (`crates/laminar-cli/`). `.lam` v0 intentionally restricted compilation to self-contained single-file units so an AI agent could inspect every top-level signature in a single context window, deferring multi-file composition to **`OQ-004-1`** (`specs/004-surface-and-pipeline.md`).

Scaling an AI-written, machine-proven systems language across multiple files introduces four classic failure modes found in mainstream module systems:

1. **Ambient Namespaces & Wildcard Globs (`import foo::*;`, `from m import *`)**: When identifiers enter scope implicitly from sibling files in the same directory or via wildcard globs, an agent reading `encode_frame(~b, ver)` cannot locate its contract in `O(1)` without indexing the entire workspace, and adding a helper to an upstream library can silently shadow or break downstream modules.
2. **Cyclic Module Graphs**: Mutual imports across files destroy topological reasoning, obscure reactor initialization order, and force global fixed-point name resolution instead of modular pass-by-pass compilation.
3. **Implicit Transitive Re-Exports**: Allowing module `C` to import symbol `f` from `B` merely because `B` imported `f` from `A` couples downstream callers to `B`'s private implementation dependencies.
4. **Cross-Module Contract Laundering on Host Primitives**: If two files declare `extern proc set_buf(...)` with mismatched types or omitted `requires` preconditions, naive deduplication could silently drop `Oct_≠` safety obligations (`specs/003-horn-verification.md`).

This specification discharges **`OQ-004-1`** by defining Laminar's multi-file module calculus and deterministic whole-program linker:

1. **Explicit Header-Only Lexical Imports (`O(|decl|)` Context Window)**: Every cross-file reference in a `.lam` file must be listed explicitly in its leading `ImportDecl*` block (`import "path.lam" exposing (sym_1, sym_2);`), forbidding wildcard globs, directory-wide ambient scope, and mid-file imports.
2. **Package-Root Confinement & Host-Independent Cross-File `Span`s**: Relative POSIX import paths resolve strictly inside a canonical `package_root` directory (configurable via `--package-root <dir>`), normalizing every `Span.file` (`crates/laminar-core/src/span.rs`) to a portable `package_root`-relative path.
3. **3-Color DFS Acyclic Package Graph (`G_mod`) & Memoized DAG Loading**: Module dependencies form a verified static DAG (`White` / `Gray` / `Black`), rejecting cycles with exact cycle traces (`E-IMPORT-CYCLE`) and parsing diamond dependencies at most once.
4. **Zero-Overhead Canonical `ProgramUnit` Linking**: Stage-1 topological linking enforces direct-definition visibility (`E-IMPORT-UNKNOWN-SYMBOL`), single-namespace disjointness (`E-IMPORT-COLLISION`), collision-free module-prefixed symbol mangling for non-root modules, and `extern proc` α-equivalence (`E-IMPORT-EXTERN-MISMATCH`), producing a standard `ProgramUnit` (`crates/laminar-pipeline/src/pipeline.rs`) verified by unchanged `λ_F⁰`, `Reactor⁰`, `Oct_≠`, and `LPVM_L` translation-validation passes.

---

## Formalism & Design

### 1. Lexical & `LL(1)` Grammar Extension

#### 1.1 Reserved Keywords & `ImportPathLit` Token
This specification extends the lexical grammar of `specs/004-surface-and-pipeline.md` §2.2 with two case-sensitive reserved keywords (forbidden as `Ident`):

```text
exposing    import
```

To keep import paths syntactically disjoint from value-level expressions, plain double-quoted string tokens (`ImportPathLit`) are recognized by the lexer and restricted grammatically to `ImportDecl` headers:

```ebnf
ImportPathLit ::= '"' RawPathChar* '"'
RawPathChar   ::= /* any Unicode scalar value except '"', '\r', '\n', and U+0000 */
```

- **Zero Lexer Escape Rewriting**: `ImportPathLit` performs **no** backslash escape interpretation (`\n`, `\t`, `\\`). Preserving raw backslashes verbatim ensures that accidental Windows path separators (`import "net\codec.lam" exposing (x);`) parse cleanly as `ImportDecl` and trigger the targeted **`E-IMPORT-INVALID-PATH`** repair diagnostic rather than an opaque lexical escape error.
- **Unterminated & Misplaced Literals**: Reaching `\r`, `\n`, `U+0000`, or `EOF` before the closing `"`—or placing `ImportPathLit` anywhere outside `ImportDecl` (such as inside `PrimaryExpr`)—fails immediately with **`E-PARSE-UNEXPECTED-TOKEN`**.

#### 1.2 Extended Compilation-Unit EBNF (`LL(1)`)
`Program` in `specs/004-surface-and-pipeline.md` §3.1 generalizes from `TopDecl* EOF` to:

```ebnf
Program       ::= ImportDecl* TopDecl* EOF

ImportDecl    ::= "import" ImportPathLit "exposing" "(" ExposeList ")" ";"
ExposeList    ::= Ident ( "," Ident )* ","?

TopDecl       ::= ContractClause* ( ExternDecl | ProcDecl )
                | ReactorDecl
```

- **Zero-Backtracking `LL(1)` Dispatch**: At the start of `Program`, while `peek == Keyword::Import`, the parser consumes `ImportDecl` nodes; on any other token it transitions irreversibly into `TopDecl*`. Encountering `Keyword::Import` inside `TopDecl*` emits **`E-PARSE-UNEXPECTED-TOKEN`** with the concrete repair: *"Move `import \"...\" exposing (...);` to the file header above all `extern proc`, `proc`, and `reactor` declarations."*
- **Why Wildcard Globs (`exposing (*)`) and Ambient Namespaces Are Forbidden**:
  1. **`O(1)` Header-Only Provenance**: Every free top-level identifier in module `u` is bound either in `u`'s own `TopDecl*` or in **at most one** `ExposeList` entry at the top of `u`. An AI agent or human auditor resolves any callee's defining file in `O(1)` by scanning `u`'s header lines alone (`O(|ImportDecl*(u)| + |TopDecl*(u)|)`).
  2. **Upstream Addition Non-Interference**: Adding a new `proc` or `reactor` to an upstream library `lib.lam` can **never** introduce name collisions or shadow bindings in downstream modules that import `lib.lam`, because downstream `ExposeList`s enumerate imported names explicitly.
  3. **Explicit Capability Auditing**: Because even `extern proc` bindings require explicit header exposure when shared from another module, no file can invoke host capabilities without declaring or importing them in its header.

---

### 2. Package Root Confinement & Canonical Cross-File `Span` Resolution

#### 2.1 CLI `--package-root` Flag & Boundary Exit Codes
All four `laminar` subcommands (`specs/004-surface-and-pipeline.md` §5.1, `crates/laminar-cli/src/lib.rs`) accept an optional `--package-root <dir>` (or `--package-root=<dir>`) flag:

```text
laminar check     <entry.lam> [--package-root <dir>] [--diagnostics=text|json]
laminar verify    <entry.lam> [--package-root <dir>] [--diagnostics=text|json]
laminar emit-lpvm <entry.lam> [--package-root <dir>] [--unoptimized] [--diagnostics=text|json]
laminar run       <entry.lam> [--package-root <dir>]
                              (--entry <proc> [--arg <lit>]* | --reactor <Name> [--steps <N>])
                              [--diagnostics=text|json]
```

1. **Entry & Root Canonicalization (`Exit Code 2` Boundary)**:
   - On the host filesystem, `<entry.lam>` is canonicalized via `std::fs::canonicalize`. If `<entry.lam>` is missing, is a directory, cannot be read, or contains invalid UTF-8 bytes, `laminar` exits with **code `2`** (`CLI ERROR: ...` on `stderr`, empty `stdout`), preserving `specs/004-surface-and-pipeline.md` §5.2.
   - When `--package-root` is omitted, `package_root := parent(canonicalize(<entry.lam>))`.
   - When `--package-root <dir>` is supplied, `package_root := canonicalize(<dir>)`. If `<dir>` does not exist, is not a directory, or `canonicalize(<entry.lam>)` does not lie within `package_root` (`strip_prefix(&package_root)` fails), `laminar` exits with **code `2`** (`CLI ERROR: entry file ... lies outside --package-root ...`).
   - In deterministic in-memory compilation (`SourceLoader` callbacks in `crates/laminar-syntax/` and `crates/laminar-cli/`), paths normalize lexically against virtual `package_root` (defaulting to the lexical parent directory of `<entry.lam>`, or `"."` for bare filenames such as `"main.lam"`).

2. **Imported Module Failures (`Exit Code 1` Structured Diagnostics)**:
   - Once `<entry.lam>` is loaded, any malformed, escaping, or missing path inside an `ImportDecl` of any `.lam` file is a **source-level static error** reported as a structured Stage-1 `Diagnostic` at the offending `ImportPathLit` `Span` on `stdout` with **exit code `1`** (never unstructured `CLI ERROR` exit code `2`).

#### 2.2 Relative POSIX Import Path Rules & Confinement
Let `ModuleId` denote a normalized `package_root`-relative POSIX path string (e.g., `"main.lam"`, `"net/frame.lam"`, `"cmd/app.lam"`). Given importing module `u` with directory `dir(u)` (relative to `package_root`) and `ImportDecl` path string `p` at span `S_path`:

1. **Syntactic Path Well-Formedness (`ValidImportPath`)**:
   `p` must match the relative POSIX module grammar:
   ```ebnf
   ValidImportPath ::= ( RelDir "/" )* ModIdent ".lam"
   RelDir          ::= "." | ".." | ModIdent
   ModIdent        ::= [A-Za-z][A-Za-z0-9_-]*
   ```
   Concretely, `p` is rejected with **`E-IMPORT-INVALID-PATH`** at `S_path` if any of the following fail:
   - `p` is empty, starts with `'/'` (absolute path), or begins with a drive prefix (`[A-Za-z]:`);
   - `p` contains `'\\'` (`0x5C`), whitespace, or ASCII/Unicode control characters;
   - `p` contains empty segments (`"//"` or trailing `'/'`);
   - `p` does not end with `".lam"`, or any directory/stem segment other than `"."` and `".."` fails `ModIdent` (`[A-Za-z][A-Za-z0-9_-]*`).

2. **Lexical & Symlink Root Confinement**:
   - Starting from component stack `C = components(dir(u))`, iterate each segment `seg` of `p`:
     - `seg == "."`: keep `C` unchanged.
     - `seg == ".."`: if `C` is non-empty, pop the last directory from `C`; if `C` is **empty**, `p` escapes above `package_root`—abort with **`E-IMPORT-INVALID-PATH`** at `S_path`.
     - `seg` is `ModIdent` or `<ModIdent>.lam`: push `seg` onto `C`.
   - Join `C` with `'/'` to obtain candidate `v_id : ModuleId`.
   - On the host filesystem, let `cand_fs = package_root.join(&v_id)`. If `cand_fs` does not exist or is a directory, emit **`E-IMPORT-NOT-FOUND`** at `S_path`. Otherwise compute `canon_fs = canonicalize(&cand_fs)`:
     - Verify `canon_fs.strip_prefix(&package_root)` succeeds (rejecting symlinks inside `package_root` that point outside `package_root` with **`E-IMPORT-INVALID-PATH`** at `S_path`), and normalize `v_id` to `canon_fs.strip_prefix(&package_root)` in POSIX `'/'` form so hard/symbolic aliases within `package_root` share a single canonical `ModuleId`.
     - If `cand_fs` contains invalid UTF-8 bytes, emit **`E-IMPORT-INVALID-PATH`** at `S_path`.

#### 2.3 Host-Independent `Span.file` Invariant
Every token, AST node, contract, and lowered `LpvmProc` originating in module `u` sets `Span.file = u.id` (`ModuleId` relative to `package_root`). Consequently:
- Compiling `/tmp/ci-9812/ws/cmd/app.lam --package-root /tmp/ci-9812/ws` and `/home/dev/ws/cmd/app.lam --package-root /home/dev/ws` produces **byte-for-byte identical** `Span` locations (`"cmd/app.lam:3:1"`, `"pkg/codec.lam:6:1"`), `OK: verified cmd/app.lam ...` summaries, and lexicographically sorted `(location.file, start_line, start_col, code)` diagnostics.
- Single-file invocations `laminar verify packet_header.lam` (or `laminar verify /tmp/sandbox/packet_header.lam` without `--package-root`) assign `v_0.id = "packet_header.lam"`, preserving 100% backward compatibility with `specs/004-surface-and-pipeline.md`.

---

### 3. Acyclic Package Graph (`G_mod`) & 3-Color DFS Topological Order

#### 3.1 Formal Package Graph `G_mod`
Given entry module `v_0`, the package dependency graph is the directed graph `G_mod = (V, E)` where:
- `V` is the set of canonical `ModuleId`s reachable from `v_0`.
- Each `ImportDecl` `import p_i exposing (...);` ($i = 1, \dots, m$) in module `u \in V` resolving to target `v_i` induces directed edge `(u, v_i) \in E` annotated with `S_path,i` (the `Span` of `p_i`). Outgoing edges from `u` are ordered deterministically by source line/column order $i = 1, \dots, m$.

#### 3.2 Deterministic 3-Color DFS & Memoized DAG Loading
Stage 1 constructs `G_mod` and a unique post-order topological sequence `M_topo = [m_1, ..., m_k]` (`m_k = v_0`) using a 3-color depth-first search (`color : ModuleId -> {White, Gray, Black}`) and active call stack `Stack : List<(ModuleId, Span)>`:

```text
VISIT(u):
  color[u] := Gray
  surface[u] := lex_and_parse(u, load_utf8(u))     // executed at most once per ModuleId!
  for each ImportDecl (p_i @ S_i) in surface[u].imports in source order:
    v := resolve_import(u, p_i, S_i, package_root) // may emit E-IMPORT-{INVALID-PATH, NOT-FOUND}
    match color.get(v, default = White):
      case White:
        Stack.push((u, S_i))
        VISIT(v)
        Stack.pop()
      case Gray:
        chain := extract_cycle_chain(Stack, target = v, current = u) // [v, ..., u, v]
        emit E-IMPORT-CYCLE at S_i with cycle `v -> ... -> u -> v`
      case Black:
        ()  // Memoized DAG hit: `v` already parsed and placed earlier in `M_topo`
  color[u] := Black
  M_topo.push(u)
```

1. **Cycle Rejection (`E-IMPORT-CYCLE`)**:
   - Any edge `u -> v` targeting a `Gray` vertex—including direct self-imports (`u -> u`, chain `u -> u`) and multi-hop cycles (`v -> ... -> u -> v`)—is rejected immediately at `S_i` with **`E-IMPORT-CYCLE`**.
   - Every repair list includes: (1) removing the cycle-closing import in `u`, and (2) extracting shared `proc` / `reactor` declarations needed by both `u` and `v` into a third leaf module imported by both.
2. **Memoized Diamond DAG Guarantee (`O(|V| + |E|)` Loader)**:
   - In any diamond dependency (`main.lam -> {producer.lam, consumer.lam} -> protocol.lam`), the first branch (`producer.lam -> protocol.lam`) transitions `"protocol.lam"` from `White` to `Gray` to `Black` and appends `"protocol.lam"` to `M_topo`. When `"consumer.lam"` subsequently imports `"protocol.lam"`, `color["protocol.lam"] == Black`, so `"protocol.lam"` is **neither re-read from disk, re-lexed, re-parsed, nor duplicated** in `M_topo`.
   - When `G_mod` is acyclic, every edge `(u, v) \in E` satisfies `index_in(M_topo, v) < index_in(M_topo, u)`, and `M_topo` ends at `m_k = v_0`.

---

### 4. Modular Visibility, Unified Per-File Namespace, and `ProgramUnit` Linking

Once `M_topo = [m_1, ..., m_k]` is loaded without parse or graph errors, Stage 1 validates symbol visibility and links `M_topo` in topological order $j = 1, \dots, k$.

#### 4.1 Direct-Definition Export Tables (`Exports(v)`) — Zero Transitive Re-Exports
For each module `v \in M_topo`, its export table `Exports(v) : Ident ⇀ ExportDef` maps **only** the top-level declarations syntactically defined in `v`'s own `TopDecl*`:

$$\mathrm{Exports}(v) = \{ d.\mathrm{name} \mapsto (\mathrm{kind}(d),\, v,\, \mathrm{canon}(v, d),\, d.\mathrm{span}) \mid d \in \mathrm{TopDecl}^*(v) \}$$

where $\mathrm{kind}(d) \in \{\mathsf{Proc}, \mathsf{ExternProc}, \mathsf{Reactor}\}$. Symbols that `v` itself brought into scope via `ImportDecl` belong to `Env_top(v) \ Exports(v)` and are **never** members of `Exports(v)`.

When module `u` declares `import p exposing (x_1, ..., x_r);` resolving `p` to `v`:
- For each `x_t` (with identifier span `S_xt`), look up `x_t` in `Exports(v)`:
  - If `x_t \in Exports(v)`, bind `x_t` into `Env_top(u)`.
  - If `x_t \notin Exports(v)`, emit **`E-IMPORT-UNKNOWN-SYMBOL`** at `S_xt` with context-aware repair actions:
    1. **Transitive Import Repair (`x_t \in Env_top(v) \ Exports(v)`)**: Let `w = Env_top(v)[x_t].origin` be the upstream module that originally defined `x_t`, and let `rel_w` be the POSIX path from `dir(u)` to `w`. Emit repair: *"Module `<v>` imports `<x_t>` from `<w>` and does not re-export it; import `<x_t>` directly via `import \"<rel_w>\" exposing (<x_t>);`."*
    2. **Undefined / Private Symbol Repair (`x_t \notin Env_top(v)`)**: List the sorted names in `Exports(v)` (e.g., *"Available top-level declarations in `<v>`: `a`, `b`, `c`; replace `<x_t>` with one of these or declare `<x_t>` in `<v>`"*).

#### 4.2 Unified Per-File Top-Level Namespace (`Env_top(u)`) & Modular Scope Isolation
Within every `.lam` file `u`, all imported bindings and local `TopDecl` definitions (`proc`, `extern proc`, `reactor`) inhabit **one unified top-level symbol table** `Env_top(u) : Ident ⇀ TopBinding`:

- **Type Constructors vs. Top-Level Value/Reactor Symbols**: Built-in and nominal `PlainType` constructors (`Int`, `Bool`, `Buf`, `Bytes`, `Handle`, `List`, `Maybe`, `Fn`) reside in the disjoint type grammar (`specs/004-surface-and-pipeline.md` §3.2) and denote identical types across all modules without requiring `exposing (...)` imports.
- **Collision Rejection (`E-IMPORT-COLLISION`)**: Inserting a binding `(x, S_new)` into `Env_top(u)` when `x` is already bound at `S_prev` fails with **`E-IMPORT-COLLISION`** at `S_new` (the colliding `Ident` span) in all import/cross-kind collision cases:
  1. Duplicate symbol in the same `ExposeList`: `import "a.lam" exposing (f, f);`
  2. Conflicting or redundant imports across `ImportDecl`s: `import "a.lam" exposing (f);` followed by `import "b.lam" exposing (f);` (including re-importing `f` from the same module).
  3. Local `TopDecl` shadowing an imported symbol: `import "a.lam" exposing (f);` followed by local `proc f(...)`, `extern proc f(...)`, or `reactor f { ... }` (as well as local cross-kind homonyms such as `proc X(...)` + `reactor X { ... }` in the same file).
  *(Note: Two duplicate local `proc` declarations or two duplicate local `reactor` declarations with no import involvement continue to emit their established `Stage 2` duplicate-declaration diagnostics when `Imports(u)` does not bind that name, preserving single-file diagnostic compatibility.)*
- **Strict Per-Module Lexical Resolution (`Resolve(u, Env_top(u))`)**:
  Before merging modules into `ProgramUnit`, every top-level reference inside `u` is resolved strictly against `Env_top(u)`:
  1. Every non-intrinsic call `ExprKind::Call { callee, .. }` (in `proc` and `reaction` bodies, after excluding local closure variables and reaction capability ops `send`/`omit`/`set`/`schedule`) and every lens call `LensExprKind::CallLens { callee, .. }` must match a `Proc` or `ExternProc` entry in `Env_top(u)`.
  2. Every child instantiation `child c = R;` inside a `ReactorDecl` in `u` must match a `Reactor` entry in `Env_top(u)` (keep child instance name `c` unchanged; rewrite `R` to `Env_top(u)[R].canonical_name`).
  - **Backward-Leakage Prevention**: If `u` references a name `sym \notin Env_top(u)` that happens to exist unmangled in root `v_0` or privately in a dependency, `Resolve(u, Env_top(u))` rejects it modularly inside `u` (proposing an explicit `import "..." exposing (sym);` header when `sym` exists in another module) rather than allowing `sym` to accidentally bind during post-merge compilation.

#### 4.3 Collision-Free Module-Prefixed Symbol Mangling & `extern proc` α-Equivalence
To allow sibling modules (`m_1, ..., m_{k-1}`) to freely define unexposed private helpers with identical local names (e.g., two modules each defining private `proc clamp(...)` or `reactor Worker`), canonical linked names `canon(u, d)` are assigned by declaration kind:

1. **Entry Module Identity (`u == v_0`)**:
   For every `proc` and `reactor` declared in `v_0`,
   $$\mathrm{canon}(v_0, \mathit{name}) = \mathit{name}$$
   Preserving exact surface names in `v_0` guarantees that `--entry <proc>`, `--reactor <Name>`, `step_tag_<Root>`, and single-file `laminar emit-lpvm` outputs remain byte-for-byte unchanged.

2. **Non-Root `proc` & `reactor` Prefix-Free Mangling (`u \in V \setminus \{v_0\}`)**:
   Let `stem = u.strip_suffix(".lam")`. Define the character encoder `slug(stem)`:
   $$\mathrm{enc}(c) = \begin{cases} c & \text{if } c \in [\text{\texttt{A-Za-z0-9}}] \\ \text{\texttt{"\_u"}} & \text{if } c = \text{\texttt{'\_'}} \\ \text{\texttt{"\_s"}} & \text{if } c = \text{\texttt{'/'}} \\ \text{\texttt{"\_d"}} & \text{if } c = \text{\texttt{'-'}} \end{cases}$$
   and set:
   $$\mathrm{base}(u, \mathit{name}) = \mathrm{slug}(\mathit{stem}) \mathbin{\Vert} \text{\texttt{"\_\_"}} \mathbin{\Vert} \mathit{name}$$
   (For example: `"codec.lam"` + `"write_magic"` $\mapsto$ `"codec__write_magic"`; `"net/codec.lam"` + `"encode"` $\mapsto$ `"net_scodec__encode"`; `"net_codec.lam"` + `"encode"` $\mapsto$ `"net_ucodec__encode"`.) If `base(u, name)` literally equals an unmangled local name in `v_0`, insert the minimal numeric disambiguator `"_<n>"` ($n = 0, 1, \dots$) immediately before `"__"` (`slug(stem) ++ "_" ++ n ++ "__" ++ name`).
   - **Injectivity & Summary-Count Invariance**: Because every `'_'` inside `slug(stem)` is followed by `'u'`, `'s'`, or `'d'` (never `'_'` and never `'0'..'9'`), the first `"__"` uniquely recovers `(u, name)` with zero collisions across arbitrary directory hierarchies. Moreover, because `ModIdent` begins with `[A-Za-z]`, `canon(u, name)` never begins with `'_'`, keeping `canon(u, name)` disjoint from compiler-internal `_`-prefixed helpers (`_clos_*`, `_id_*`, `_dce_id_*`) and preserving `verified_summary_counts` (`crates/laminar-syntax/src/lib.rs`).

3. **`extern proc` Unmangled Foreign Binding & α-Deduplication (`E-IMPORT-EXTERN-MISMATCH`)**:
   External procedures bind to host callbacks and compiler intrinsics (`len_buf`, `set_buf`, `append_int`, `freeze_buf`, `cons_buf`, `uncons_buf`) by their **unmangled** symbol name: $\mathrm{canon}(u, \text{\texttt{extern proc }} f) = f$.
   - When multiple modules in `M_topo` declare `extern proc f`, let `D_1` (at `S_1`) be the first declaration in `M_topo`. Every subsequent declaration `D_2` (at `S_2`) of `extern proc f` must satisfy **positional signature-and-contract α-equivalence** (`D_1 ≡_α D_2`):
     1. $|D_1.\mathrm{params}| = |D_2.\mathrm{params}|$,
     2. $\forall j,\; D_1.\mathrm{params}[j].\mathrm{ty} = D_2.\mathrm{params}[j].\mathrm{ty}$ and $D_1.\mathrm{ret} = D_2.\mathrm{ret}$,
     3. Under positional parameter substitution $\sigma_i : D_i.\mathrm{params}[j].\mathrm{name} \mapsto \text{\texttt{\$p}}_j$ (mapping `post(p_j) -> post($p_j)` and fixing `result`), $\sigma_1(D_1.\mathrm{requires}) = \sigma_2(D_2.\mathrm{requires})$ and $\sigma_1(D_1.\mathrm{ensures}) = \sigma_2(D_2.\mathrm{ensures})$.
   - Equivalent declarations deduplicate to `D_1` in `ProgramUnit.flow.externs`. Any arity, type, or `requires`/`ensures` mismatch fails with **`E-IMPORT-EXTERN-MISMATCH`** at `S_2` citing `S_1`, preventing cross-module contract laundering.

#### 4.4 Whole-Program Assembly (`ProgramUnit`) & 6-Stage Pipeline Seam
Stage 1 links `M_topo = [m_1, ..., m_k]` into a single `ProgramUnit` (`crates/laminar-pipeline/src/pipeline.rs`):

```text
  Entry <entry.lam> + [--package-root <dir>]
         │
         ▼
  [Stage 1a: 3-Color DFS Loader]       ──► E-PARSE-*, E-IMPORT-{INVALID-PATH, NOT-FOUND, CYCLE}
         │  (Acyclic M_topo = [m_1, ..., m_k], canonical Span.file)
         ▼
  [Stage 1b: Visibility & Linker]      ──► E-IMPORT-{UNKNOWN-SYMBOL, COLLISION, EXTERN-MISMATCH}
         │  (Unified ProgramUnit: FlowModule, proc_contracts, ReactorModule?, public_roots)
         ▼
  [Stages 2–6: Unchanged Pipeline]     ──► FlowCheck/ReactorVerify ─► LowerToLpvm ─► Oct_≠ & DCE
                                           ─► TranslationValidateLpvm ─► Eval/Run
```

- **Root `--entry` & `--reactor` Selection**:
  - For `laminar run --entry <proc>`, `<proc>` resolves in `Env_top(v_0)` to its canonical procedure name and is included in `ProgramUnit.public_roots`.
  - When `--reactor <Name>` is passed, `<Name>` resolves in `Env_top(v_0)` to a `Reactor` declaration. When `--reactor` is omitted, the root reactor defaults to the last local `ReactorDecl` in `v_0` (or `ProgramUnit.reactors = None` if `v_0` declares `0` local reactors, ensuring pure-Flow entry programs importing mixed library modules do not synthesize unrequested `step_tag_*` procedures).
- **Whole-DAG `Oct_≠` Verification + Entry-Scoped Neededness DCE**:
  - In Stage 4 (`crates/laminar-verify/`), `verify_module_with_registry` proves `Oct_≠` safety, contracts, and `decreases` termination across **all** procedures in `m_1, ..., m_k` (so even uncalled library procedures in imported files cannot hide broken assertions or contract violations).
  - For multi-file packages (`k >= 2`), `ProgramUnit.public_roots` defaults to the canonical names of `v_0`'s local `proc` declarations plus `step_tag_<canon_root>` when `reactors` is `Some` (falling back to `vec![]` only when `v_0` declares neither local `proc`s nor a root reactor). Stage-4b `optimize_neededness` thus preserves `v_0`'s public ABI while specializing interprocedural `DCE-PureObserver` / `DCE-CarrierId` calls across module boundaries and stripping unreachable private helpers from imported libraries.
  - Stage 5 (`laminar_lpvm::verify_module`) validates single-consumer linearity on the final linked and optimized `LpvmModule` without trusting the Stage-1 linker or Stage-4 optimizer.

#### 4.5 Summary of Stage-1 Module Import Diagnostics
| Diagnostic Code | Primary `Span` Target | Invariant Violated |
| :--- | :--- | :--- |
| **`E-IMPORT-INVALID-PATH`** | `ImportPathLit` (`"..."`) | Malformed non-POSIX path, missing `.lam` suffix, invalid segment identifier, or `..` / symlink escaping `package_root` |
| **`E-IMPORT-NOT-FOUND`** | `ImportPathLit` (`"..."`) | Well-formed `package_root`-confined path does not resolve to an existing `.lam` file |
| **`E-IMPORT-CYCLE`** | `ImportPathLit` (`"..."`) | Edge `u -> v` targets a `Gray` ancestor on the DFS stack (`v -> ... -> u -> v`) |
| **`E-IMPORT-UNKNOWN-SYMBOL`** | `Ident` in `ExposeList` | Symbol is not declared in target module's own `TopDecl*` (undefined or transitive-only) |
| **`E-IMPORT-COLLISION`** | Second colliding `Ident` | Duplicate identifier in `ExposeList`, conflicting `ImportDecl`s, or local `TopDecl` shadowing an import |
| **`E-IMPORT-EXTERN-MISMATCH`** | Subsequent `ExternDecl` | Two modules declare `extern proc f` with non-α-equivalent parameter/return types or `requires`/`ensures` contracts |

---

## Positive Examples

### POS-01: Multi-File Verified `Buf` Frame Codec Library + App (`requires`/`ensures` & Cross-Module `DCE-PureObserver`)
- **Library Module (`codec.lam`)**:
  ```lam
  extern proc len_buf(b: Buf / Buf) -> Int;
  extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
  extern proc append_int(b: Buf / Buf, x: Int) -> 1;
  extern proc freeze_buf(b: Buf) -> !Bytes;

  requires 1 <= len(b)
  ensures  1 <= len(post(b))
  proc write_magic(b: Buf / Buf, magic: Int) -> 1 {
    let n = len_buf(~b);
    assert 0 < n;
    set_buf(~b, 0, magic);
  }

  requires 1 <= len(b)
  ensures  len(b) >= 1
  proc seal_frame(b: Buf, ver: Int) -> !Bytes {
    append_int(~b, ver);
    freeze_buf(b)
  }
  ```
- **Entry Application (`main.lam`)**:
  ```lam
  import "codec.lam" exposing (write_magic, seal_frame);

  requires 1 <= len(pkt)
  proc build_packet(pkt: Buf, ver: Int) -> !Bytes {
    write_magic(~pkt, 77);
    seal_frame(pkt, ver)
  }
  ```
- **CLI Invocation & Output (`laminar emit-lpvm main.lam`, exit code `0`)**:
  ```text
  requires <=(1, len(b_0))
  ensures  <=(1, len(b_out_0))
  codec__write_magic(b_0 : Buf, magic_0 : Int ; b_out_0 : Buf) <-
    set_buf(b_0, 0, magic_0 ; b_out_0 : Buf).

  requires <=(1, len(b_0))
  ensures  >=(len(b_0), 1)
  codec__seal_frame(b_0 : Buf, ver_0 : Int ; out_0 : !Bytes) <-
    append_int(b_0, ver_0 ; b_1 : Buf),
    freeze_buf(b_1 ; out_0 : !Bytes).

  requires <=(1, len(pkt_0))
  build_packet(pkt_0 : Buf, ver_0 : Int ; out_0 : !Bytes) <-
    codec__write_magic(pkt_0, 77 ; pkt_1 : Buf),
    codec__seal_frame(pkt_1, ver_0 ; out_0 : !Bytes).
  ```
  *(Stage 1 links `M_topo = ["codec.lam", "main.lam"]`, mangling `codec__write_magic` and `codec__seal_frame` while preserving root `build_packet`. Stage 4 proves `build_packet` satisfies `codec__write_magic`'s `1 <= len(b)` precondition, uses `codec__write_magic`'s postcondition `1 <= len(post(b))` to discharge `codec__seal_frame`'s precondition `1 <= len(pkt_1)` across the module boundary, erases `assert 0 < n`, and collapses `len_buf(~b)` inside `codec__write_magic` via `DCE-PureObserver`.)*

### POS-02: Diamond DAG (`main.lam -> {producer.lam, consumer.lam} -> protocol.lam`) with Private Helper Isolation & Cross-Module Reactor `invariant`
- **Shared Leaf (`protocol.lam`)**:
  ```lam
  ensures result == 1
  proc step_credit() -> Int {
    1
  }
  ```
- **Left Branch (`producer.lam`)** *(defines private 1-arg `clamp`)*:
  ```lam
  import "protocol.lam" exposing (step_credit);

  proc clamp(x: Int) -> Int {
    if x < 0 { 0 } else { x }
  }

  reactor Producer {
    state  sent : Int = 0;
    input  tick : 1;
    output xfer : Int;

    reaction emit priority 1 (
      state:    sent : Int / Int,
      triggers: (tick),
      effects:  (xfer : OutShare(Int))
    ) -> 1 {
      let delta = step_credit();
      ~sent := sent + delta;
      set(~xfer, delta);
    }
  }
  ```
- **Right Branch (`consumer.lam`)** *(defines independent private 2-arg `clamp`)*:
  ```lam
  import "protocol.lam" exposing (step_credit);

  proc clamp(x: Int, hi: Int) -> Int {
    if x > hi { hi } else { x }
  }

  reactor Consumer {
    state rcvd : Int = 0;
    input xfer : Int;

    reaction ingest priority 1 (
      state:    rcvd : Int / Int,
      triggers: (v : xfer)
    ) -> 1 {
      let _ = step_credit();
      ~rcvd := rcvd + v;
    }
  }
  ```
- **Diamond Root (`main.lam`)**:
  ```lam
  import "producer.lam" exposing (Producer);
  import "consumer.lam" exposing (Consumer);

  reactor Conservation {
    input tick : 1;
    child snd = Producer;
    child rcv = Consumer;
    connect tick -> snd.tick;
    connect snd.xfer -> rcv.xfer;
    invariant snd.sent - rcv.rcvd == 0;
  }
  ```
- **CLI Invocation & Output (`laminar verify main.lam`, exit code `0`)**:
  ```text
  OK: verified main.lam (4 proc(s), 3 reactor(s))
  ```
  *(3-color DFS visits `"protocol.lam"` once (`Black` memoization hit on `"consumer.lam"`'s import), producing `M_topo = ["protocol.lam", "producer.lam", "consumer.lam", "main.lam"]`. Private `producer__clamp` (`arity 1`) and `consumer__clamp` (`arity 2`) verify without colliding in `Oct_≠` and are stripped as unreachable from `public_roots = ["step_tag_Conservation"]` during Stage-4b DCE, while `protocol__step_credit`'s postcondition `result == 1` enables `Oct_≠` to prove `snd.sent - rcv.rcvd == 0` across child reactors instantiated from separate files.)*

### POS-03: `--package-root` Subdirectory Layout (`cmd/app.lam -> ../pkg/math.lam`) & Host-Independent `Span`s
- **Workspace Layout (rooted at `"/opt/builds/job-42/ws"`)**:
  - `"/opt/builds/job-42/ws/pkg/math.lam"`:
    ```lam
    requires 0 < d
    proc safe_div(n: Int, d: Int) -> Int {
      n / d
    }
    ```
  - `"/opt/builds/job-42/ws/cmd/app.lam"`:
    ```lam
    import "../pkg/math.lam" exposing (safe_div);

    proc quarter(total: Int) -> Int {
      safe_div(total, 4)
    }
    ```
- **CLI Invocation & Output (`laminar verify /opt/builds/job-42/ws/cmd/app.lam --package-root /opt/builds/job-42/ws`, exit code `0`)**:
  ```text
  OK: verified cmd/app.lam (2 proc(s), 0 reactor(s))
  ```
  *(Relative import `"../pkg/math.lam"` from `dir("cmd/app.lam") == "cmd"` pops `"cmd"` and pushes `"pkg/math.lam"`, remaining strictly inside `package_root`. Every `Span.file` is `"cmd/app.lam"` or `"pkg/math.lam"`, independent of `"/opt/builds/job-42/ws"`, and `quarter` links cleanly to `pkg_smath__safe_div`.)*

---

## Negative Examples & Repair Diagnostics

### NEG-01: Cyclic Module Dependency (`E-IMPORT-CYCLE`)
- **Invalid Package**:
  - `ping.lam`:
    ```lam
    import "pong.lam" exposing (pong_step);

    proc ping_step(x: Int) -> Int {
      pong_step(x)
    }
    ```
  - `pong.lam`:
    ```lam
    import "ping.lam" exposing (ping_step);

    proc pong_step(x: Int) -> Int {
      ping_step(x)
    }
    ```
- **Expected CLI Output (`laminar check ping.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-CYCLE] pong.lam:1:8
    violation:  Cyclic module import detected: `ping.lam -> pong.lam -> ping.lam` (`"ping.lam"` is currently active on the import stack). Laminar package graphs must form a strict DAG (`G_mod`).
    repair:     (1) Remove `import "ping.lam" exposing (...);` from `pong.lam`; OR (2) extract shared `proc` or `reactor` declarations required by both `ping.lam` and `pong.lam` into a leaf module (e.g. `common.lam`) imported by both files
    blind_spot: Verifies module-level import acyclicity (`G_mod`), not intra-module recursive procedure termination (`Stage 4` `decreases`) or reactor port causality (`γ_N`).
  ```

### NEG-02: Transitive Non-Re-Export & Unexported Symbol (`E-IMPORT-UNKNOWN-SYMBOL`)
- **Invalid Package**:
  - `base.lam`:
    ```lam
    proc hash_word(x: Int) -> Int { x * 31 }
    ```
  - `mid.lam`:
    ```lam
    import "base.lam" exposing (hash_word);

    proc tag_word(x: Int) -> Int { hash_word(x) + 1 }
    ```
  - `top.lam` *(attempts transitive import of `hash_word` through `mid.lam`, plus misspelled `tag_wrd`)*:
    ```lam
    import "mid.lam" exposing (hash_word, tag_wrd);

    proc run_top(x: Int) -> Int { hash_word(x) + tag_wrd(x) }
    ```
- **Expected CLI Output (`laminar check top.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-UNKNOWN-SYMBOL] top.lam:1:28
    violation:  Symbol `hash_word` is not defined in `mid.lam`'s own top-level declarations (`mid.lam` imports `hash_word` from `base.lam`, and `.lam` modules do not implicitly re-export imports).
    repair:     (1) Import `hash_word` directly from its defining module: `import "base.lam" exposing (hash_word);`; OR (2) define an explicit wrapper `proc` in `mid.lam` if `mid.lam` intends to expose that operation
    blind_spot: Checks top-level symbol existence and direct-definition ownership, not call-site type or flow-lens compatibility (`Stage 2`).

  FAIL [E-IMPORT-UNKNOWN-SYMBOL] top.lam:1:39
    violation:  Module `mid.lam` declares no top-level `proc`, `extern proc`, or `reactor` named `tag_wrd` (available in `mid.lam`: `tag_word`).
    repair:     (1) Replace `tag_wrd` in `exposing (...)` with an existing declaration from `mid.lam` (`tag_word`); OR (2) declare `proc tag_wrd(...)` in `mid.lam`
    blind_spot: Checks top-level symbol existence and direct-definition ownership, not call-site type or flow-lens compatibility (`Stage 2`).
  ```

### NEG-03: Package-Root Escape (`E-IMPORT-INVALID-PATH`) & Top-Level Name Collision (`E-IMPORT-COLLISION`)
- **Invalid Input A (`escape.lam` in `"/srv/app"` without parent `--package-root`)**:
  ```lam
  import "../secrets/keys.lam" exposing (master_key);

  proc read_key() -> Int { master_key() }
  ```
- **Expected CLI Output A (`laminar check /srv/app/escape.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-INVALID-PATH] escape.lam:1:8
    violation:  Import path `"../secrets/keys.lam"` resolved from `escape.lam` escapes above `package_root`. All imported `.lam` modules must reside strictly inside `package_root`.
    repair:     (1) Move the target module inside `package_root` and update the relative POSIX import path; OR (2) pass `--package-root <ancestor_dir>` on the `laminar` CLI if both directories belong to the same multi-directory package
    blind_spot: Confines module loading to `package_root` at compile time; does not sandbox host filesystem capabilities granted via `extern proc` at runtime.
  ```
- **Invalid Input B (`collision.lam` importing `clamp` and re-declaring local `proc clamp`)**:
  ```lam
  import "math_a.lam" exposing (clamp);

  proc clamp(x: Int) -> Int {
    x
  }
  ```
- **Expected CLI Output B (`laminar check collision.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-COLLISION] collision.lam:3:6
    violation:  Local declaration `clamp` collides with imported symbol `clamp` bound earlier at `collision.lam:1:31` (from `math_a.lam`). Every `.lam` file enforces a single disjoint top-level namespace.
    repair:     (1) Rename local declaration `clamp` to a distinct identifier; OR (2) remove `clamp` from `import "math_a.lam" exposing (...);` if the local definition replaces it
    blind_spot: Enforces per-file top-level name disjointness; local `let` variables inside procedure blocks may still lexically shadow top-level procedures (`specs/004` §3.4).
  ```

### NEG-04: Cross-Module `extern proc` Contract Laundering (`E-IMPORT-EXTERN-MISMATCH`) & Multi-File `E-VERIFY-PRECOND-UNMET` Sorting
- **Invalid Package A (Contract Laundering Across `safe_io.lam` and `raw_io.lam`)**:
  - `safe_io.lam`:
    ```lam
    extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1
      requires 0 <= idx && idx < len(b);

    requires 1 <= len(b)
    proc write_zero(b: Buf / Buf) -> 1 {
      set_buf(~b, 0, 42);
    }
    ```
  - `raw_io.lam` *(omits `requires` on `set_buf`)*:
    ```lam
    extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;

    proc unchecked_write(b: Buf / Buf, idx: Int) -> 1 {
      set_buf(~b, idx, 99);
    }
    ```
  - `main.lam`:
    ```lam
    import "safe_io.lam" exposing (write_zero);
    import "raw_io.lam" exposing (unchecked_write);

    proc run_both(b: Buf / Buf) -> 1 {
      unchecked_write(~b, 5);
    }
    ```
- **Expected CLI Output A (`laminar verify main.lam`, exit code `1`)**:
  ```text
  FAIL [E-IMPORT-EXTERN-MISMATCH] raw_io.lam:1:1
    violation:  External declaration `extern proc set_buf` in `raw_io.lam` conflicts with `extern proc set_buf` in `safe_io.lam:1:1`: expected `requires` contract `0 <= $p_1 && $p_1 < len($p_0)`, found `true` (0 clauses).
    repair:     (1) Import `set_buf` from a single shared header module (`import "safe_io.lam" exposing (set_buf);`) instead of redeclaring it; OR (2) align both `extern proc set_buf` declarations to identical parameter/return types and `requires`/`ensures` contracts
    blind_spot: Verifies cross-module consistency of `extern proc` declarations within `G_mod`, not soundness of the host implementation behind the foreign symbol.
  ```
- **Invalid Package B (Cross-File `E-VERIFY-PRECOND-UNMET` + `E-VERIFY-UNPROVEN-ASSERT` Sorted Across Subdirectories in `--diagnostics=json`)**:
  - `"pkg/codec.lam"`:
    ```lam
    extern proc len_buf(b: Buf / Buf) -> Int;
    extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;

    requires 1 <= len(b)
    proc write_magic(b: Buf / Buf, magic: Int) -> 1 {
      set_buf(~b, 0, magic);
    }

    proc buggy_helper(x: Int) -> Int {
      assert 0 <= x;
      x
    }
    ```
  - `"cmd/app.lam"` *(calls `write_magic` without `1 <= len(b)`)*:
    ```lam
    import "../pkg/codec.lam" exposing (write_magic);

    proc bad_caller(b: Buf) -> Buf {
      write_magic(~b, 77);
      b
    }
    ```
- **Expected CLI Output B (`laminar verify ws/cmd/app.lam --package-root ws --diagnostics=json`, exit code `1`, sorted lexicographically `"cmd/app.lam"` before `"pkg/codec.lam"`)**:
  ```json
  {"code":"E-VERIFY-PRECOND-UNMET","location":{"file":"cmd/app.lam","start_line":3,"start_col":1,"end_line":6,"end_col":2},"violation":"Call to `pkg_scodec__write_magic(b_0, 77 ; b_1 : Buf)` violates callee precondition `1 <= len(b_0)` under caller entry witness `len(b_0) = 0`.","repair":["Strengthen `bad_caller`'s contract to imply `1 <= len(b_0)`","guard the call with `switch_cmp <=(1, len(b_0))` before invoking `pkg_scodec__write_magic`"],"blind_spot":"Modular call checking relies on declared contracts rather than inlining unbounded recursive bodies."}
  {"code":"E-VERIFY-UNPROVEN-ASSERT","location":{"file":"pkg/codec.lam","start_line":9,"start_col":1,"end_line":12,"end_col":2},"violation":"Compile-time assertion `assert_cmp <=(0, x_0)` fails for entry witness `x_0 = -1`.","repair":["Strengthen `pkg_scodec__buggy_helper`'s `requires` contract so `0 <= x_0` holds on entry","replace static `assert_cmp <=(0, x_0)` with runtime `switch_cmp <=(0, x_0)` handling the failing boundary"],"blind_spot":"Tracks structural measures (`len`, `depth`) and octagonal scalar differences; does not verify initialized payload values inside containers."}
  ```

---

## Open Questions & Blind Spots

- **Open Question OQ-005-1 (Precompiled Module Interface Summaries vs. Whole-DAG Neededness Specialization)**:
  Stages 1–3 and Stage-4a `Oct_≠` verification check each procedure modularly against declared `ProcSig` and `ProcContracts`, whereas Stage-4b `optimize_neededness` (`crates/laminar-verify/src/dce.rs`) specializes dead parameters across `M_topo`. Until package graphs exceed hundreds of files (`cargo test --offline` currently verifies full workspaces in `< 0.1s`), whole-DAG linking keeps binary/IR output maximally compact without `.lami` cache invalidation complexity; if separate compilation is later needed, caching `(Exports, ProcContracts, ProcNeedSummary)` per `ModuleId` is a pure conservative extension.
- **Open Question OQ-005-2 (Explicit Façade Re-Export Sugar `pub import` & Module Aliasing `import "..." as m`)**:
  Disallowing implicit transitive re-exports forces clean dependency hygiene (`NEG-02`), while wrapper procedures (`proc f(...) { upstream_f(...) }`) handle rare façade forwarding in v0. If large protocol packages eventually require zero-boilerplate façade modules or disambiguated homonymous imports (`m1.encode` vs. `m2.encode`), `pub import "..." exposing (...);` and `import "..." as alias;` can be added without breaking `LL(1)` parsing provided `alias.sym` is disambiguated from reactor `child.port` references.
- **Open Question OQ-005-3 (User-Defined Nominal Resource / Sum Type Declarations Across Modules)**:
  `.lam` v0 shares built-in/host `PlainType` constructors (`Int`, `Bool`, `Buf`, `Bytes`, `Handle`, `List`, `Maybe`, `Fn`) globally across `G_mod`. When user-declared algebraic or opaque capability types are introduced in a future specification, `ExposeList` and `Exports(v)` will extend naturally with a `Type` namespace tag alongside `Proc`, `ExternProc`, and `Reactor`.
- **Blind Spots**:
  1. **Filesystem Case-Sensitivity & Concurrent TOCTOU Mutation**: Canonicalizing paths under `package_root` blocks parent-traversal (`..`) and symlink escapes at load time, **but does not prevent** concurrent external modification of `.lam` files mid-compile or portability mismatches between case-insensitive filesystems (macOS/Windows) and case-sensitive filesystems (Linux) if authors mix uppercase/lowercase module filenames.
  2. **`extern proc` Host Implementation Fidelity**: `E-IMPORT-EXTERN-MISMATCH` proves that every module in `G_mod` assumes the **same** foreign signature and `requires`/`ensures` contract for `extern proc f`, **not** that the host runtime callback bound to `f` dynamically obeys that contract.
  3. **`laminar check` vs. `laminar verify` Across `G_mod`**: Running `laminar check <entry.lam>` enforces all Stage-1 (`E-IMPORT-*`), Stage-2 (`E-FLOW-*`, `E-REACTOR-*`), and Stage-5 (`E-LPVM-*`) invariants across the entire package DAG, **but skips Stage-4 `Oct_≠` verification**, so cross-module contract violations (`E-VERIFY-PRECOND-UNMET`) and reactor `invariant` obligations are checked only by `laminar verify`, `laminar emit-lpvm`, and `laminar run`.
