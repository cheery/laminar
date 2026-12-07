//! `.lam` UTF-8 lexer, zero-backtracking `LL(1)` recursive-descent parser,
//! multi-file `G_mod` package loader, Stage-1c nominal ADT elaborator, and
//! unified `ProgramUnit` elaborator (`specs/004`–`specs/007`, `specs/015`).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod adt;
pub mod elaborate;
pub mod lexer;
pub mod loader;
pub mod parser;
pub mod surface;

use laminar_core::{Diagnostic, LpvmModule};
use laminar_pipeline::{compile_and_verify, CompileOptions, CompiledArtifact, ProgramUnit};

pub use elaborate::{elaborate_surface_program, ParsedSurfaceProgram};
pub use lexer::{decode_byte_literal_str, lex, Keyword, Token, TokenKind};
pub use loader::{
    compile_package, load_and_elaborate_package, mangle_module_stem_slug, sort_diagnostics,
    FsSourceLoader, InMemoryLoader, LoadedSource, SourceLoadError, SourceLoader,
};
pub use parser::parse_surface_program;
pub use surface::{
    EffectMode, SurfaceActionCap, SurfaceActionDecl, SurfaceCallArg, SurfaceEffect,
    SurfaceEnumDecl, SurfaceExposeItem, SurfaceExpr, SurfaceExprKind, SurfaceExternProcDecl,
    SurfaceFieldDecl, SurfaceFieldInit, SurfaceFieldPat, SurfaceFlowBody, SurfaceFlowProcDecl,
    SurfaceFlowType, SurfaceImportDecl, SurfaceInvariant, SurfaceLensExpr, SurfaceLensExprKind,
    SurfaceMatchArm, SurfaceMatchPat, SurfaceMatchPatKind, SurfaceMatchPatPayload,
    SurfaceParamType, SurfacePortDecl, SurfaceProcParam, SurfaceProgram, SurfaceReactionDecl,
    SurfaceReactorDecl, SurfaceRetType, SurfaceScrutinee, SurfaceStateDecl, SurfaceStructDecl,
    SurfaceTopDeclMeta, SurfaceTrigger, SurfaceType, SurfaceTypeKind, SurfaceVariantDecl,
    SurfaceVariantInit, SurfaceVariantPayload, TopDeclKind,
};

/// Diagnostic code emitted when `~` is omitted on a lens assignment (`:=`),
/// `fst`/`snd` projection, `lens` literal, or reaction capability operation.
pub const E_PARSE_MISSING_TILDE: &str = "E-PARSE-MISSING-TILDE";

/// Diagnostic code emitted when a curried `->` arrow appears inside a parameter,
/// return, or `Fn` type (`T01`).
pub const E_PARSE_CURRIED_FN: &str = "E-PARSE-CURRIED-FN";

/// Diagnostic code emitted on any `LL(1)` lexical or syntactic token mismatch.
pub const E_PARSE_UNEXPECTED_TOKEN: &str = "E-PARSE-UNEXPECTED-TOKEN";

/// Diagnostic code emitted when a `b"..."` byte literal reaches a raw newline or EOF
/// before its closing `"` (`specs/006-byte-literals.md` §1.3).
pub const E_LEX_UNTERMINATED_BYTES: &str = "E-LEX-UNTERMINATED-BYTES";

/// Diagnostic code emitted when a `b"..."` byte literal contains a non-ASCII scalar
/// (`ch > U+007F`) or raw ASCII control character (`specs/006-byte-literals.md` §1.3).
pub const E_LEX_NON_ASCII_BYTES: &str = "E-LEX-NON-ASCII-BYTES";

/// Diagnostic code emitted when a `b"..."` byte literal contains an unknown `\` escape
/// or malformed `\xHH` sequence (`specs/006-byte-literals.md` §1.3).
pub const E_LEX_INVALID_BYTE_ESCAPE: &str = "E-LEX-INVALID-BYTE-ESCAPE";

/// Diagnostic code emitted when an `import "..."` path violates POSIX `ValidImportPath`
/// grammar or escapes `package_root` (`specs/005-module-imports.md` §2.2).
pub const E_IMPORT_INVALID_PATH: &str = "E-IMPORT-INVALID-PATH";

/// Diagnostic code emitted when a valid `package_root`-confined import path does not
/// resolve to an existing `.lam` file (`specs/005-module-imports.md` §2.2).
pub const E_IMPORT_NOT_FOUND: &str = "E-IMPORT-NOT-FOUND";

/// Diagnostic code emitted when 3-color DFS detects a cycle in `G_mod`
/// (`specs/005-module-imports.md` §3.2).
pub const E_IMPORT_CYCLE: &str = "E-IMPORT-CYCLE";

/// Diagnostic code emitted when an `exposing (...)` symbol is not defined directly in
/// the target module's own `TopDecl*` (`specs/005-module-imports.md` §4.1).
pub const E_IMPORT_UNKNOWN_SYMBOL: &str = "E-IMPORT-UNKNOWN-SYMBOL";

/// Diagnostic code emitted when top-level bindings in `Env_top(u)` collide across
/// `ExposeList`, multiple `ImportDecl`s, or local `TopDecl`s (`specs/005-module-imports.md` §4.2).
pub const E_IMPORT_COLLISION: &str = "E-IMPORT-COLLISION";

/// Diagnostic code emitted when two modules declare `extern proc f` with non-α-equivalent
/// signatures or `requires`/`ensures` contracts (`specs/005-module-imports.md` §4.3).
pub const E_IMPORT_EXTERN_MISMATCH: &str = "E-IMPORT-EXTERN-MISMATCH";

/// Diagnostic code emitted when a `struct`/`enum` declares a reserved built-in type name
/// (`Buf`, `Bytes`, `Handle`, `OpenHandle`, `ClosedReceipt`, `List`, `Zip`, `ZipNth`, `Fn`)
/// (`specs/015-surface-adts.md` §3.1 & §6).
pub const E_ADT_RESERVED_TYPE_NAME: &str = "E-ADT-RESERVED-TYPE-NAME";

/// Diagnostic code emitted when an `enum` declares `0` variants (`specs/015-surface-adts.md` §6).
pub const E_ADT_EMPTY_ENUM: &str = "E-ADT-EMPTY-ENUM";

/// Diagnostic code emitted when a field name repeats in a `struct` decl, struct variant decl,
/// struct/variant literal, or struct/variant pattern (`specs/015-surface-adts.md` §6).
pub const E_ADT_DUPLICATE_FIELD: &str = "E-ADT-DUPLICATE-FIELD";

/// Diagnostic code emitted when a variant name repeats in an `enum` decl (`specs/015-surface-adts.md` §6).
pub const E_ADT_DUPLICATE_VARIANT: &str = "E-ADT-DUPLICATE-VARIANT";

/// Diagnostic code emitted when `G_adt` contains a direct, mutual, or container ADT cycle
/// (`specs/015-surface-adts.md` §3.2 & §6).
pub const E_ADT_RECURSIVE_TYPE: &str = "E-ADT-RECURSIVE-TYPE";

/// Diagnostic code emitted on an undeclared/unimported ADT name or wrong declaration kind
/// (`specs/015-surface-adts.md` §3.1 & §6).
pub const E_ADT_UNKNOWN_TYPE: &str = "E-ADT-UNKNOWN-TYPE";

/// Diagnostic code emitted when a field name is absent from the target `struct` or struct variant
/// (`specs/015-surface-adts.md` §6).
pub const E_ADT_UNKNOWN_FIELD: &str = "E-ADT-UNKNOWN-FIELD";

/// Diagnostic code emitted when a variant name is absent from the target `enum`
/// (`specs/015-surface-adts.md` §6).
pub const E_ADT_UNKNOWN_VARIANT: &str = "E-ADT-UNKNOWN-VARIANT";

/// Diagnostic code emitted on missing required fields (without `..`) or payload form mismatch
/// (unit vs tuple vs named-field) (`specs/015-surface-adts.md` §6).
pub const E_ADT_FIELD_MISMATCH: &str = "E-ADT-FIELD-MISMATCH";

/// Diagnostic code emitted when tuple-variant constructor/pattern arity disagrees with declaration
/// (`specs/015-surface-adts.md` §6).
pub const E_ADT_ARITY_MISMATCH: &str = "E-ADT-ARITY-MISMATCH";

/// Diagnostic code emitted when a `match` expression leaves one or more `enum` variants uncovered
/// (`specs/015-surface-adts.md` §4.3 & §6).
pub const E_ADT_NONEXHAUSTIVE_MATCH: &str = "E-ADT-NONEXHAUSTIVE-MATCH";

/// Diagnostic code emitted on duplicate `match` variant arms, arms after `_`, or redundant `_`
/// (`specs/015-surface-adts.md` §4.3 & §6).
pub const E_ADT_REDUNDANT_ARM: &str = "E-ADT-REDUNDANT-ARM";

/// Diagnostic code emitted when owned `.field`, owned `let S { f: _ }` / `..`, or owned `match` `_`
/// would silently drop a linear field or variant payload (`specs/015-surface-adts.md` §3.4 & §6).
pub const E_ADT_LINEAR_FIELD_DROP: &str = "E-ADT-LINEAR-FIELD-DROP";

/// Diagnostic code emitted when `!` sharing modality is applied to a linear ADT
/// (`specs/015-surface-adts.md` §3.3 & §6).
pub const E_ADT_LINEAR_SHARED: &str = "E-ADT-LINEAR-SHARED";

/// Diagnostic code emitted on nominal ADT type mismatches, `.field` on non-struct, `~u.unit_field`,
/// `match` on non-enum, wrong `Enum::V`, or type-changing `~s.f := v` (`specs/015-surface-adts.md` §6).
pub const E_ADT_TYPE_MISMATCH: &str = "E-ADT-TYPE-MISMATCH";

/// Diagnostic code emitted when a type parameter name repeats in a generic `struct`/`enum`
/// declaration (`specs/019-generic-adts.md` §3.1 & §6).
pub const E_ADT_DUPLICATE_TYPE_PARAM: &str = "E-ADT-DUPLICATE-TYPE-PARAM";

/// Diagnostic code emitted when a declared `struct`/`enum`, built-in type, or kind-`*` type
/// parameter is applied to the wrong number of type arguments (`specs/019-generic-adts.md` §3.2 & §6).
pub const E_ADT_TYPE_ARITY_MISMATCH: &str = "E-ADT-TYPE-ARITY-MISMATCH";

/// Diagnostic code emitted when a bare type identifier inside a parameterized `struct`/`enum`
/// declaration is not bound in its type parameter list, `B_res`, `Env_top(u)`, or `Exports(G_mod)`
/// (`specs/019-generic-adts.md` §3.1 & §6).
pub const E_ADT_UNBOUND_TYPE_PARAM: &str = "E-ADT-UNBOUND-TYPE-PARAM";

/// Diagnostic code emitted when Stage-1 monomorphization exceeds static compile-time expansion
/// caps (`MAX_MONO_DEPTH`, `MAX_MONO_INSTANCES`, or `MAX_MONO_LAYOUT_NODES`)
/// (`specs/019-generic-adts.md` §3.3 & §6).
pub const E_ADT_MONO_DEPTH: &str = "E-ADT-MONO-DEPTH";

/// Lexes, parses, and elaborates a UTF-8 `.lam` source file into a
/// [`ParsedSurfaceProgram`].
pub fn parse_program(file: &str, source: &str) -> Result<ParsedSurfaceProgram, Vec<Diagnostic>> {
    let surface = parse_surface_program(file, source)?;
    if !surface.imports.is_empty() {
        let entry_id = loader::normalize_single_file_id(file);
        let single_loader = InMemoryLoader::from_files([(entry_id.clone(), source.to_string())]);
        return load_and_elaborate_package(&entry_id, &single_loader, None);
    }
    elaborate_surface_program(surface, None)
}

/// Lexes, parses, and elaborates a UTF-8 `.lam` source file directly into a
/// [`ProgramUnit`].
pub fn parse_to_unit(file: &str, source: &str) -> Result<ProgramUnit, Vec<Diagnostic>> {
    Ok(parse_program(file, source)?.unit)
}

/// Parses, elaborates, compiles, verifies (including reactor `invariant`
/// initiation when `opts.verify_horn == true`), and translation-validates a
/// UTF-8 `.lam` source string.
pub fn compile_source(
    file: &str,
    source: &str,
    opts: &CompileOptions,
    explicit_reactor: Option<&str>,
) -> Result<(ParsedSurfaceProgram, CompiledArtifact), Vec<Diagnostic>> {
    let surface = parse_surface_program(file, source)?;
    if !surface.imports.is_empty() {
        let entry_id = loader::normalize_single_file_id(file);
        let single_loader = InMemoryLoader::from_files([(entry_id.clone(), source.to_string())]);
        return compile_package(&entry_id, &single_loader, opts, explicit_reactor);
    }
    let parsed = elaborate_surface_program(surface, explicit_reactor)?;
    let artifact = compile_and_verify(&parsed.unit, opts)?;
    if opts.verify_horn && !parsed.initiation_diagnostics.is_empty() {
        return Err(parsed.initiation_diagnostics);
    }
    Ok((parsed, artifact))
}

/// Renders an [`LpvmModule`] deterministically in canonical `LPVM_L` Horn syntax.
pub fn format_lpvm_module(module: &LpvmModule) -> String {
    module
        .procs
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// Computes the canonical `(<P> proc(s), <R> reactor(s))` summary counts for
/// `laminar verify` (`specs/004-surface-and-pipeline.md` §5.1).
pub fn verified_summary_counts(
    parsed: &ParsedSurfaceProgram,
    artifact: &CompiledArtifact,
) -> (usize, usize) {
    let visible_lpvm_procs = artifact
        .lpvm
        .procs
        .iter()
        .filter(|p| !p.name.starts_with('_'))
        .count();
    let inlined_reactions = artifact
        .verified_reactors
        .as_ref()
        .map(|vr| {
            vr.hierarchy
                .reactions
                .iter()
                .filter(|r| {
                    let react_name = format!("react_{}", r.decl.name);
                    !artifact.lpvm.procs.iter().any(|p| p.name == react_name)
                })
                .count()
        })
        .unwrap_or(0);
    (visible_lpvm_procs + inlined_reactions, parsed.reactor_decl_count)
}

#[cfg(test)]
mod tests {
    use laminar_lpvm::RtVal;
    use laminar_pipeline::{
        port_present, render_diagnostics, run_proc, CompileOptions, DiagnosticFormat, ReactorSim,
        DEFAULT_STEP_BUDGET,
    };
    use laminar_reactor::Tag;

    use super::{
        compile_source, format_lpvm_module, parse_program, verified_summary_counts,
        E_PARSE_CURRIED_FN, E_PARSE_MISSING_TILDE, E_PARSE_UNEXPECTED_TOKEN,
    };

    const POS_01_SRC: &str = "\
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
";

    const POS_02_SRC: &str = "\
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
";

    const POS_03_SRC: &str = "\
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
";

    const POS_04_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

reactor RetryWorker {
  state attempts : Int = 0;
  output done    : Int;
  logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];
  decreases 3 - attempts;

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
";

    #[test]
    fn pos_01_packet_header_parses_verifies_and_erases_len_buf_and_assert() {
        let (_, artifact) =
            compile_source("packet_header.lam", POS_01_SRC, &CompileOptions::new(), None)
                .expect("POS-01 packet_header.lam must compile and verify");

        let rendered = format_lpvm_module(&artifact.lpvm);
        assert!(rendered.contains("requires <=(1, len(b_0))"));
        assert!(rendered.contains("ensures  >=(len(b_0), 1)"));
        assert!(!rendered.contains("len_buf("));
        assert!(!rendered.contains("assert_cmp"));
        assert!(rendered.contains("set_buf("));
        assert!(rendered.contains("append_int("));
        assert!(rendered.contains("freeze_buf("));

        let (outs, trace) = run_proc(
            &artifact,
            "write_header_and_freeze",
            vec![RtVal::buf(7, vec![0, 5]), RtVal::Int(42), RtVal::Int(9)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("write_header_and_freeze must execute");
        assert_eq!(outs, vec![RtVal::shared_bytes(vec![42, 5, 9])]);
        assert!(trace.live_bufs.is_empty());
        assert_eq!(trace.frozen_bufs, vec![7]);
    }

    #[test]
    fn pos_02_nth_lens_parses_defunctionalizes_and_mutates_in_place() {
        let (parsed, artifact) =
            compile_source("nth_lens.lam", POS_02_SRC, &CompileOptions::new(), None)
                .expect("POS-02 nth_lens.lam must compile and verify");
        assert_eq!(verified_summary_counts(&parsed, &artifact), (3, 0));

        let list = RtVal::List(vec![
            RtVal::buf(1, vec![10]),
            RtVal::buf(2, vec![20]),
            RtVal::buf(3, vec![30]),
        ]);
        let (outs, trace) = run_proc(
            &artifact,
            "write_ninety_nine",
            vec![list, RtVal::Int(1)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("write_ninety_nine must execute");
        assert_eq!(
            outs,
            vec![RtVal::List(vec![
                RtVal::buf(1, vec![10]),
                RtVal::buf(2, vec![20, 99]),
                RtVal::buf(3, vec![30]),
            ])]
        );
        assert_eq!(trace.live_bufs, vec![1, 2, 3]);
    }

    #[test]
    fn pos_03_conservation_proves_cross_reactor_invariant_and_catches_broken_init() {
        let (parsed, artifact) =
            compile_source("conservation.lam", POS_03_SRC, &CompileOptions::new(), None)
                .expect("POS-03 conservation.lam must prove sent - rcvd == 0");
        assert!(artifact.verified_reactors.is_some());
        assert_eq!(verified_summary_counts(&parsed, &artifact), (3, 3));

        // Non-vacuity A: breaking initiation (`state sent : Int = 1;`) fails Stage 4!
        let bad_init = POS_03_SRC.replace("state  sent : Int = 0;", "state  sent : Int = 1;");
        let init_errs = compile_source("conservation.lam", &bad_init, &CompileOptions::new(), None)
            .expect_err("broken initial state must fail invariant initiation");
        assert_eq!(init_errs[0].code, "E-VERIFY-POSTCOND-UNMET");

        // Non-vacuity B: breaking consecution (`set(~xfer, 2);`) fails Stage 4!
        let bad_step = POS_03_SRC.replace("set(~xfer, 1);", "set(~xfer, 2);");
        let step_errs = compile_source("conservation.lam", &bad_step, &CompileOptions::new(), None)
            .expect_err("broken step transition must fail invariant consecution");
        assert!(step_errs.iter().any(|d| d.code == "E-VERIFY-POSTCOND-UNMET"));
    }

    #[test]
    fn pos_04_retry_worker_parses_and_steps_superdense_microsteps_zero_leaks() {
        let (parsed, artifact) = compile_source(
            "retry_worker.lam",
            POS_04_SRC,
            &CompileOptions::new(),
            Some("RetryWorker"),
        )
        .expect("POS-04 retry_worker.lam must compile and verify");

        let init_states = parsed.initial_states_for(&artifact);
        let mut sim = ReactorSim::new(&artifact, init_states, DEFAULT_STEP_BUDGET)
            .expect("RetryWorker sim")
            .with_max_tag_steps(5);
        let trace = sim
            .run_timed(vec![(Tag::ORIGIN, vec![])])
            .expect("RetryWorker run");

        assert_eq!(trace.steps.len(), 4);
        assert_eq!(trace.steps.last().unwrap().tag, Tag::new(0, 3));
        assert_eq!(trace.final_state, vec![RtVal::Int(3)]);
        assert_eq!(
            trace.steps.last().unwrap().root_outputs,
            vec![port_present(RtVal::Int(16))]
        );
        assert!(trace.steps.last().unwrap().exec_trace.live_bufs.is_empty());
    }

    #[test]
    fn neg_01_missing_tilde_and_curried_arrow_emit_exact_spec_diagnostics() {
        // Case A: `missing_tilde.lam`
        let src_a = "\
proc bump_counter(total: Int / Int, delta: Int) -> 1 {
  total := total + delta;
}
";
        let errs_a = parse_program("missing_tilde.lam", src_a)
            .expect_err("missing ~ on := must fail");
        assert_eq!(errs_a.len(), 1);
        assert_eq!(errs_a[0].code, E_PARSE_MISSING_TILDE);
        assert_eq!(errs_a[0].location.to_string(), "missing_tilde.lam:2:3");
        let rendered_a = render_diagnostics(&errs_a, DiagnosticFormat::Text);
        assert!(rendered_a.contains("FAIL [E-PARSE-MISSING-TILDE] missing_tilde.lam:2:3"));
        assert!(rendered_a.contains("`~total := total + delta;`"));

        // Case B: `curried_sig.lam`
        let src_b = "\
proc add_curried(x: Int) -> Int -> Int {
  fn(y: Int) -> Int { x + y }
}
";
        let errs_b =
            parse_program("curried_sig.lam", src_b).expect_err("curried -> must fail");
        assert_eq!(errs_b.len(), 1);
        assert_eq!(errs_b[0].code, E_PARSE_CURRIED_FN);
        assert_eq!(errs_b[0].location.to_string(), "curried_sig.lam:1:33");
        let rendered_b = render_diagnostics(&errs_b, DiagnosticFormat::Text);
        assert!(rendered_b.contains("FAIL [E-PARSE-CURRIED-FN] curried_sig.lam:1:33"));
        assert!(rendered_b.contains("proc add_curried(x: Int, y: Int) -> Int"));
        assert!(rendered_b.contains("-> Fn(Int, Int)"));
    }

    #[test]
    fn neg_02_03_04_borrow_conflict_unproven_assert_json_and_linear_fanout() {
        // NEG-02: `self_merge.lam`
        let neg_02 = "\
extern proc merge_into(dst: Buf / Buf, src: Buf / Buf) -> 1;
proc self_merge(b: Buf / Buf) -> 1 {
  merge_into(~b, ~b)
}
";
        let errs_02 = compile_source(
            "self_merge.lam",
            neg_02,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("NEG-02 must fail");
        assert_eq!(errs_02[0].code, "E-FLOW-BORROW-CONFLICT");
        assert_eq!(errs_02[0].location.to_string(), "self_merge.lam:3:18");

        // NEG-03: `bounds_off_by_one.lam` (`--diagnostics=json`)
        let neg_03 = "\
extern proc len_buf(b: Buf / Buf) -> Int;
extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
requires 0 <= i && i <= len(b)
proc write_slot_buggy(b: Buf, i: Int, val: Int) -> Buf {
  let n = len_buf(~b);
  assert i < n;
  set_buf(~b, i, val);
  b
}
";
        let errs_03 = compile_source(
            "bounds_off_by_one.lam",
            neg_03,
            &CompileOptions::new(),
            None,
        )
        .expect_err("NEG-03 must fail in verify mode");
        assert_eq!(errs_03[0].code, "E-VERIFY-UNPROVEN-ASSERT");
        let jsonl = render_diagnostics(&errs_03, DiagnosticFormat::JsonLines);
        assert!(jsonl.starts_with(
            "{\"code\":\"E-VERIFY-UNPROVEN-ASSERT\",\"location\":{\"file\":\"bounds_off_by_one.lam\",\"start_line\":4,\"start_col\":1,\"end_line\":9,\"end_col\":2}"
        ));

        // NEG-04: `bad_broadcast.lam`
        let neg_04 = "\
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
";
        let errs_04 = compile_source(
            "bad_broadcast.lam",
            neg_04,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("NEG-04 linear multicast must fail");
        assert!(errs_04.iter().any(|d| d.code == "E-REACTOR-LINEAR-FANOUT"));
    }

    #[test]
    fn unicode_synonyms_closures_sums_and_reaction_scope_escape_work_end_to_end() {
        let src = "\
// Unicode math synonyms `⊗`, `⊕`, `∧` + closures + `Maybe` sugar:
requires 0 <= x ∧ x <= 100
ensures  0 <= x
proc apply_twice_or_default(pair: Int ⊗ Int, opt: 1 ⊕ Int) -> Int {
  let (x, _) = pair;
  let step = !(fn(v: Int) -> Int { v + 1 });
  let base = case opt {
    none => x,
    some(y) => if y >= 0 { y } else { 0 },
  };
  apply(step, step(base))
}
";
        let (_, artifact) = compile_source("unicode_clos.lam", src, &CompileOptions::new(), None)
            .expect("Unicode synonyms + promoted shared closure + Maybe case must verify");
        let (outs, _) = run_proc(
            &artifact,
            "apply_twice_or_default",
            vec![
                RtVal::Pair(Box::new(RtVal::Int(10)), Box::new(RtVal::Int(0))),
                RtVal::Inr(Some(Box::new(RtVal::Int(5)))),
            ],
            DEFAULT_STEP_BUDGET,
        )
        .expect("must execute");
        assert_eq!(outs, vec![RtVal::Int(7)]);

        // Reaction closure escape (`E-REACTOR-CLOSURE-ESCAPE`) & undeclared port (`E-REACTOR-UNDECLARED-ACCESS`):
        let bad_rxn = "\
reactor EscapeTest {
  state secret : Int = 0;
  output out : Int;
  reaction bad stateless (triggers: (startup), effects: (out : OutShare(Int))) -> 1 {
    let f = fn(x: Int) -> Int {
      set(~out, x);
      x
    };
    let _ = f(secret);
  }
}
";
        let errs =
            compile_source("escape.lam", bad_rxn, &CompileOptions::without_horn_verify(), None)
            .expect_err("closure escape + undeclared state read must fail");
        assert!(errs.iter().any(|d| d.code == "E-REACTOR-CLOSURE-ESCAPE"));
        assert!(errs.iter().any(|d| d.code == "E-REACTOR-UNDECLARED-ACCESS"));

        // Unexpected token diagnostic (`E-PARSE-UNEXPECTED-TOKEN`):
        let bad_tok = "proc broken(x: Int) -> Int { x + @ }";
        let tok_errs = parse_program("broken.lam", bad_tok).expect_err("invalid char `@`");
        assert_eq!(tok_errs[0].code, E_PARSE_UNEXPECTED_TOKEN);
    }

    #[test]
    fn fn_param_spec_factorization_crlf_spans_and_lens_missing_tilde_guards() {
        let fn_types_src = "\
extern proc invoke_all(
  f0: Fn((), Int),
  f1: Fn((Int * Bool) / Int, 1),
  f2: Fn((Buf / Buf, Int), Bool),
) -> Int;

proc test_pair_lens(p: Buf * Int / Buf * Int) -> 1 {
  {
    let (b, n) = ~p;
    ~n := n + 1;
  };
  ~snd(~p) := 42;
}
";
        let (_, artifact) = compile_source(
            "fn_types.lam",
            fn_types_src,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect("0-arg, parenthesized 1-arg, and 2-arg FnParamSpec must parse cleanly");
        assert_eq!(artifact.extern_sigs.len(), 1);
        assert_eq!(artifact.extern_sigs[0].inputs.len(), 3);

        // CRLF normalization + bare `fst(...)` without `~`:
        let crlf_src = "proc bad_fst(p: Int * Int / Int * Int) -> Int {\r\n  fst(~p)\r\n}\r\n";
        let errs_fst = parse_program("crlf.lam", crlf_src).expect_err("bare fst(~p) must fail");
        assert_eq!(errs_fst[0].code, E_PARSE_MISSING_TILDE);
        assert_eq!(errs_fst[0].location.to_string(), "crlf.lam:2:3");

        // `~fst(p)` missing inner `~`:
        let inner_fst = "proc bad_inner(p: Int * Int / Int * Int) -> 1 {\n  ~fst(p) := 1;\n}\n";
        let errs_inner =
            parse_program("inner.lam", inner_fst).expect_err("~fst(p) without inner ~ must fail");
        assert_eq!(errs_inner[0].code, E_PARSE_MISSING_TILDE);

        // `decreases` on `extern proc` rejected with `E-PARSE-UNEXPECTED-TOKEN`:
        let bad_ext = "decreases n\nextern proc loop_ext(n: Int) -> Int;\n";
        let errs_ext =
            parse_program("bad_ext.lam", bad_ext).expect_err("decreases on extern must fail");
        assert_eq!(errs_ext[0].code, E_PARSE_UNEXPECTED_TOKEN);
    }

    // =========================================================================
    // Specification 005 (`G_mod` Multi-File Imports & Canonical Linker) Tests
    // =========================================================================

    #[derive(Debug)]
    struct CountingLoader {
        inner: super::InMemoryLoader,
        counts: std::cell::RefCell< std::collections::BTreeMap<String, usize>>,
    }

    impl CountingLoader {
        fn new(inner: super::InMemoryLoader) -> Self {
            Self {
                inner,
                counts: std::cell::RefCell::new(std::collections::BTreeMap::new()),
            }
        }

        fn count_for(&self, id: &str) -> usize {
            self.counts.borrow().get(id).copied().unwrap_or(0)
        }
    }

    impl super::SourceLoader for CountingLoader {
        fn load_module(
            &self,
            normalized_rel_path: &str,
        ) -> Result<super::LoadedSource, super::SourceLoadError> {
            *self
                .counts
                .borrow_mut()
                .entry(normalized_rel_path.to_string())
                .or_default() += 1;
            self.inner.load_module(normalized_rel_path)
        }
    }

    #[test]
    fn spec_005_pos_01_multifile_buf_codec_and_dce_pure_observer() {
        let codec_src = "\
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
";
        let main_src = "\
import \"codec.lam\" exposing (write_magic, seal_frame);

requires 1 <= len(pkt)
proc build_packet(pkt: Buf, ver: Int) -> !Bytes {
  write_magic(~pkt, 77);
  seal_frame(pkt, ver)
}
";
        let loader = super::InMemoryLoader::from_files([
            ("codec.lam", codec_src),
            ("main.lam", main_src),
        ]);
        let (parsed, artifact) =
            super::compile_package("main.lam", &loader, &CompileOptions::new(), None)
                .expect("specs/005 POS-01 package must verify and link");

        assert_eq!(parsed.entry_module_id, "main.lam");
        assert_eq!(parsed.resolve_entry_proc("build_packet"), Some("build_packet"));
        assert_eq!(
            parsed.resolve_entry_proc("write_magic"),
            Some("codec__write_magic")
        );
        assert_eq!(
            parsed.resolve_entry_proc("seal_frame"),
            Some("codec__seal_frame")
        );

        let rendered = format_lpvm_module(&artifact.lpvm);
        assert!(rendered.contains("codec__write_magic("));
        assert!(rendered.contains("codec__seal_frame("));
        assert!(rendered.contains("build_packet("));
        assert!(!rendered.contains("len_buf("));
        assert!(!rendered.contains("assert_cmp"));

        let (outs, trace) = run_proc(
            &artifact,
            "build_packet",
            vec![RtVal::buf(9, vec![0, 11]), RtVal::Int(3)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("build_packet must run");
        assert_eq!(outs, vec![RtVal::shared_bytes(vec![77, 11, 3])]);
        assert!(trace.live_bufs.is_empty());
        assert_eq!(trace.frozen_bufs, vec![9]);
    }

    #[test]
    fn spec_005_pos_02_diamond_dag_memoization_private_clamp_isolation_and_invariant() {
        let protocol_src = "\
ensures result == 1
proc step_credit() -> Int {
  1
}
";
        let producer_src = "\
import \"protocol.lam\" exposing (step_credit);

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
";
        let consumer_src = "\
import \"protocol.lam\" exposing (step_credit);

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
";
        let main_src = "\
import \"producer.lam\" exposing (Producer);
import \"consumer.lam\" exposing (Consumer);

reactor Conservation {
  input tick : 1;
  child snd = Producer;
  child rcv = Consumer;
  connect tick -> snd.tick;
  connect snd.xfer -> rcv.xfer;
  invariant snd.sent - rcv.rcvd == 0;
}
";
        let counting = CountingLoader::new(super::InMemoryLoader::from_files([
            ("protocol.lam", protocol_src),
            ("producer.lam", producer_src),
            ("consumer.lam", consumer_src),
            ("main.lam", main_src),
        ]));

        let (parsed, artifact) =
            super::compile_package("main.lam", &counting, &CompileOptions::new(), None)
                .expect("specs/005 POS-02 diamond package must prove Conservation invariant");

        // `protocol.lam` must be loaded/lexed/parsed at most once across the diamond!
        assert_eq!(counting.count_for("protocol.lam"), 1);
        assert_eq!(verified_summary_counts(&parsed, &artifact), (4, 3));

        // Both private `clamp` helpers exist in `pre_opt_lpvm` with distinct mangled names
        // and are stripped by Stage-4b DCE from `artifact.lpvm`.
        assert!(artifact
            .pre_opt_lpvm
            .procs
            .iter()
            .any(|p| p.name == "producer__clamp" && p.inputs.len() == 1));
        assert!(artifact
            .pre_opt_lpvm
            .procs
            .iter()
            .any(|p| p.name == "consumer__clamp" && p.inputs.len() == 2));
        assert!(!artifact
            .lpvm
            .procs
            .iter()
            .any(|p| p.name.ends_with("__clamp")));

        // Re-rooting onto imported `Producer` via `with_root_reactor("Producer")` works cleanly:
        let rerooted = parsed
            .with_root_reactor("Producer")
            .expect("imported Producer must resolve in Env_top(v_0)");
        assert_eq!(
            rerooted.unit.reactors.as_ref().unwrap().root,
            "producer__Producer"
        );
    }

    #[test]
    fn spec_005_pos_03_fs_source_loader_package_root_subdirectories_and_spans() {
        let pid = std::process::id();
        let tmp_ws = std::env::temp_dir().join(format!("laminar_c020_pos03_{pid}"));
        let _ = std::fs::remove_dir_all(&tmp_ws);
        std::fs::create_dir_all(tmp_ws.join("pkg")).expect("mkdir pkg");
        std::fs::create_dir_all(tmp_ws.join("cmd")).expect("mkdir cmd");

        let math_src = "\
requires 0 < d
proc safe_div(n: Int, d: Int) -> Int {
  n / d
}
";
        let app_src = "\
import \"../pkg/math.lam\" exposing (safe_div);

proc quarter(total: Int) -> Int {
  safe_div(total, 4)
}
";
        let math_path = tmp_ws.join("pkg").join("math.lam");
        let app_path = tmp_ws.join("cmd").join("app.lam");
        std::fs::write(&math_path, math_src).expect("write math.lam");
        std::fs::write(&app_path, app_src).expect("write app.lam");

        let (fs_loader, entry_rel) =
            super::FsSourceLoader::for_entry(&app_path, Some(&tmp_ws))
                .expect("FsSourceLoader::for_entry must succeed");
        assert_eq!(entry_rel, "cmd/app.lam");

        let (parsed, artifact) =
            super::compile_package(&entry_rel, &fs_loader, &CompileOptions::new(), None)
                .expect("specs/005 POS-03 must compile and verify");
        assert_eq!(verified_summary_counts(&parsed, &artifact), (2, 0));

        // Host-independent `Span.file` invariant:
        for p in &artifact.lpvm.procs {
            if !p.name.starts_with('_') {
                assert!(
                    p.span.file == "cmd/app.lam" || p.span.file == "pkg/math.lam",
                    "unexpected Span.file `{}`",
                    p.span.file
                );
            }
        }
        assert!(artifact
            .lpvm
            .procs
            .iter()
            .any(|p| p.name == "pkg_smath__safe_div"));

        let (outs, _) = run_proc(&artifact, "quarter", vec![RtVal::Int(100)], DEFAULT_STEP_BUDGET)
            .expect("quarter(100) must evaluate");
        assert_eq!(outs, vec![RtVal::Int(25)]);

        // Symlink escaping `package_root` must be rejected with `E-IMPORT-INVALID-PATH`:
        #[cfg(unix)]
        {
            let outside_dir = std::env::temp_dir().join(format!("laminar_c020_outside_{pid}"));
            let _ = std::fs::remove_dir_all(&outside_dir);
            std::fs::create_dir_all(&outside_dir).expect("mkdir outside");
            let secret_file = outside_dir.join("secret.lam");
            std::fs::write(&secret_file, "proc leak() -> Int { 7 }\n").expect("write secret");
            let sym_path = tmp_ws.join("cmd").join("escaped_link.lam");
            std::os::unix::fs::symlink(&secret_file, &sym_path).expect("symlink");

            let bad_sym_app = tmp_ws.join("cmd").join("bad_sym.lam");
            std::fs::write(
                &bad_sym_app,
                "import \"escaped_link.lam\" exposing (leak);\nproc f() -> Int { leak() }\n",
            )
            .expect("write bad_sym");

            let errs = super::compile_package(
                "cmd/bad_sym.lam",
                &fs_loader,
                &CompileOptions::without_horn_verify(),
                None,
            )
            .expect_err("symlink outside package_root must fail");
            assert_eq!(errs[0].code, super::E_IMPORT_INVALID_PATH);
            let _ = std::fs::remove_dir_all(&outside_dir);
        }

        let _ = std::fs::remove_dir_all(&tmp_ws);
    }

    #[test]
    fn spec_005_neg_01_02_03_04_import_diagnostics_and_jsonl_cross_file_sorting() {
        // NEG-01: Cyclic `ping.lam -> pong.lam -> ping.lam` + self-import
        let cyc_loader = super::InMemoryLoader::from_files([
            (
                "ping.lam",
                "import \"pong.lam\" exposing (pong_step);\nproc ping_step(x: Int) -> Int { pong_step(x) }\n",
            ),
            (
                "pong.lam",
                "import \"ping.lam\" exposing (ping_step);\nproc pong_step(x: Int) -> Int { ping_step(x) }\n",
            ),
        ]);
        let cyc_errs = super::load_and_elaborate_package("ping.lam", &cyc_loader, None)
            .expect_err("cycle must fail");
        assert_eq!(cyc_errs.len(), 1);
        assert_eq!(cyc_errs[0].code, super::E_IMPORT_CYCLE);
        assert_eq!(cyc_errs[0].location.to_string(), "pong.lam:1:8");
        assert!(cyc_errs[0]
            .violation
            .contains("`ping.lam -> pong.lam -> ping.lam`"));

        let self_errs = parse_program(
            "self.lam",
            "import \"self.lam\" exposing (f);\nproc f() -> Int { 1 }\n",
        )
        .expect_err("self-import must fail");
        assert_eq!(self_errs[0].code, super::E_IMPORT_CYCLE);
        assert!(self_errs[0].violation.contains("`self.lam -> self.lam`"));

        // NEG-02: Transitive non-re-export & unknown symbol (`E-IMPORT-UNKNOWN-SYMBOL`)
        let trans_loader = super::InMemoryLoader::from_files([
            ("base.lam", "proc hash_word(x: Int) -> Int { x * 31 }\n"),
            (
                "mid.lam",
                "import \"base.lam\" exposing (hash_word);\nproc tag_word(x: Int) -> Int { hash_word(x) + 1 }\n",
            ),
            (
                "top.lam",
                "import \"mid.lam\" exposing (hash_word, tag_wrd);\nproc run_top(x: Int) -> Int { hash_word(x) + tag_wrd(x) }\n",
            ),
        ]);
        let unk_errs = super::load_and_elaborate_package("top.lam", &trans_loader, None)
            .expect_err("transitive + misspelled expose must fail");
        assert_eq!(unk_errs.len(), 2);
        assert_eq!(unk_errs[0].code, super::E_IMPORT_UNKNOWN_SYMBOL);
        assert_eq!(unk_errs[0].location.to_string(), "top.lam:1:28");
        assert!(unk_errs[0].repair[0].contains("import \"base.lam\" exposing (hash_word);"));
        assert_eq!(unk_errs[1].code, super::E_IMPORT_UNKNOWN_SYMBOL);
        assert_eq!(unk_errs[1].location.to_string(), "top.lam:1:39");
        assert!(unk_errs[1].violation.contains("`tag_word`"));

        // NEG-03 Case A: `..` escaping `package_root` + Windows backslash separator
        let esc_errs = parse_program(
            "/srv/app/escape.lam",
            "import \"../secrets/keys.lam\" exposing (master_key);\nproc read_key() -> Int { master_key() }\n",
        )
        .expect_err("escaping .. must fail");
        assert_eq!(esc_errs[0].code, super::E_IMPORT_INVALID_PATH);
        assert_eq!(esc_errs[0].location.to_string(), "escape.lam:1:8");

        let win_errs = parse_program(
            "main.lam",
            "import \"net\\codec.lam\" exposing (encode);\nproc f() -> Int { 0 }\n",
        )
        .expect_err("backslash in import path must emit E-IMPORT-INVALID-PATH");
        assert_eq!(win_errs[0].code, super::E_IMPORT_INVALID_PATH);

        // NEG-03 Case B: Local `proc clamp` colliding with imported `clamp` at `collision.lam:3:6`
        let coll_loader = super::InMemoryLoader::from_files([
            ("math_a.lam", "proc clamp(x: Int) -> Int { x }\n"),
            (
                "collision.lam",
                "import \"math_a.lam\" exposing (clamp);\n\nproc clamp(x: Int) -> Int {\n  x\n}\n",
            ),
        ]);
        let coll_errs = super::load_and_elaborate_package("collision.lam", &coll_loader, None)
            .expect_err("shadowing import must fail");
        assert_eq!(coll_errs.len(), 1);
        assert_eq!(coll_errs[0].code, super::E_IMPORT_COLLISION);
        assert_eq!(coll_errs[0].location.to_string(), "collision.lam:3:6");

        // Backward-leakage isolation: `lib.lam` cannot call unimported `root_fn` defined in `main.lam`!
        let leak_loader = super::InMemoryLoader::from_files([
            ("lib.lam", "proc bad_lib() -> Int { root_fn() }\n"),
            (
                "main.lam",
                "import \"lib.lam\" exposing (bad_lib);\nproc root_fn() -> Int { 42 }\nproc entry() -> Int { bad_lib() }\n",
            ),
        ]);
        let leak_errs = super::load_and_elaborate_package("main.lam", &leak_loader, None)
            .expect_err("backward leakage from root into lib must be rejected modularly");
        assert_eq!(leak_errs[0].code, "E-FLOW-TYPE-MISMATCH");
        assert_eq!(leak_errs[0].location.file, "lib.lam");

        // Mid-file `import` after `TopDecl` rejected with header-move repair:
        let mid_imp_errs = parse_program(
            "mid_imp.lam",
            "proc first() -> Int { 1 }\nimport \"other.lam\" exposing (x);\n",
        )
        .expect_err("mid-file import must fail");
        assert_eq!(mid_imp_errs[0].code, E_PARSE_UNEXPECTED_TOKEN);
        assert!(mid_imp_errs[0].repair[0].contains("Move `import \"...\" exposing (...);` to the file header"));

        // NEG-04 Case A: Cross-module `extern proc` contract laundering (`E-IMPORT-EXTERN-MISMATCH`)
        let launder_loader = super::InMemoryLoader::from_files([
            (
                "safe_io.lam",
                "extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1\n  requires 0 <= idx && idx < len(b);\nrequires 1 <= len(b)\nproc write_zero(b: Buf / Buf) -> 1 { set_buf(~b, 0, 42); }\n",
            ),
            (
                "raw_io.lam",
                "extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;\nproc unchecked_write(b: Buf / Buf, idx: Int) -> 1 { set_buf(~b, idx, 99); }\n",
            ),
            (
                "main.lam",
                "import \"safe_io.lam\" exposing (write_zero);\nimport \"raw_io.lam\" exposing (unchecked_write);\nproc run_both(b: Buf / Buf) -> 1 { unchecked_write(~b, 5); }\n",
            ),
        ]);
        let ext_errs = super::compile_package(
            "main.lam",
            &launder_loader,
            &CompileOptions::new(),
            None,
        )
        .expect_err("contract laundering across extern proc must fail");
        assert_eq!(ext_errs.len(), 1);
        assert_eq!(ext_errs[0].code, super::E_IMPORT_EXTERN_MISMATCH);
        assert_eq!(ext_errs[0].location.to_string(), "raw_io.lam:1:1");
        assert!(ext_errs[0]
            .violation
            .contains("expected `requires` contract `0 <= $p_1 && $p_1 < len($p_0)`, found `true` (0 clauses)"));

        // Positive α-equivalence check with renamed parameters (`buf_a, slot` vs `buf_b, pos`):
        let alpha_ok_loader = super::InMemoryLoader::from_files([
            (
                "a.lam",
                "extern proc get_buf(buf_a: Buf / Buf, slot: Int) -> Int requires 0 <= slot && slot < len(buf_a);\nproc fa(b: Buf / Buf) -> Int requires 1 <= len(b) { get_buf(~b, 0) }\n",
            ),
            (
                "b.lam",
                "import \"a.lam\" exposing (fa);\nextern proc get_buf(buf_b: Buf / Buf, pos: Int) -> Int requires 0 <= pos && pos < len(buf_b);\nproc fb(b: Buf / Buf) -> Int requires 1 <= len(b) { let _ = fa(~b); get_buf(~b, 0) }\n",
            ),
        ]);
        super::compile_package("b.lam", &alpha_ok_loader, &CompileOptions::new(), None)
            .expect("positionally alpha-equivalent extern proc declarations must deduplicate cleanly");

        // NEG-04 Case B: Cross-file verification diagnostics sorted lexicographically in JSONL
        let sort_loader = super::InMemoryLoader::from_files([
            (
                "pkg/codec.lam",
                "extern proc len_buf(b: Buf / Buf) -> Int;\nextern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;\n\nrequires 1 <= len(b)\nproc write_magic(b: Buf / Buf, magic: Int) -> 1 {\n  set_buf(~b, 0, magic);\n}\n\nproc buggy_helper(x: Int) -> Int {\n  assert 0 <= x;\n  x\n}\n",
            ),
            (
                "cmd/app.lam",
                "import \"../pkg/codec.lam\" exposing (write_magic);\n\nproc bad_caller(b: Buf) -> Buf {\n  write_magic(~b, 77);\n  b\n}\n",
            ),
        ]);
        let sort_errs =
            super::compile_package("cmd/app.lam", &sort_loader, &CompileOptions::new(), None)
                .expect_err("cross-file verification errors must be reported and sorted");
        assert_eq!(sort_errs.len(), 2);
        assert_eq!(sort_errs[0].code, "E-VERIFY-PRECOND-UNMET");
        assert_eq!(sort_errs[0].location.file, "cmd/app.lam");
        assert_eq!(sort_errs[1].code, "E-VERIFY-UNPROVEN-ASSERT");
        assert_eq!(sort_errs[1].location.file, "pkg/codec.lam");
        let jsonl = render_diagnostics(&sort_errs, DiagnosticFormat::JsonLines);
        let lines: Vec<&str> = jsonl.lines().collect();
        assert_eq!(lines.len(), 2);
        assert!(lines[0].contains("\"file\":\"cmd/app.lam\""));
        assert!(lines[1].contains("\"file\":\"pkg/codec.lam\""));
    }

    // =========================================================================
    // Specification 006 (`b"..." : !Bytes` Literals & `Oct_≠` Length Axioms) Tests
    // =========================================================================

    #[test]
    fn spec_006_pos_01_02_03_04_byte_literals_verifier_and_outshare_multicast() {
        // POS-01: `magic_parser.lam`
        let pos_01 = "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

ensures 0 <= result && result <= 255
proc parse_lam_v1_flags(pkt: !Bytes) -> Int {
  let magic = b\"LAM\\x01\";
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
";
        let (_, art_01) = compile_source("magic_parser.lam", pos_01, &CompileOptions::new(), None)
            .expect("specs/006 POS-01 must compile and verify");
        let ir_01 = format_lpvm_module(&art_01.lpvm);
        assert!(!ir_01.contains("assert_cmp"));
        assert!(!ir_01.contains("len_bytes(magic_0"));

        let arg_bytes = super::decode_byte_literal_str("b\"LAM\\x01\\x2a\"")
            .expect("decode_byte_literal_str must decode b\"LAM\\x01\\x2a\"");
        assert_eq!(arg_bytes, vec![b'L', b'A', b'M', 0x01, 0x2A]);
        let rt_pkt =
            RtVal::shared_bytes(arg_bytes.iter().map(|&b| i64::from(b)).collect::<Vec<_>>());
        let (outs_01, trace_01) = run_proc(
            &art_01,
            "parse_lam_v1_flags",
            vec![rt_pkt],
            DEFAULT_STEP_BUDGET,
        )
        .expect("parse_lam_v1_flags must execute");
        assert_eq!(outs_01, vec![RtVal::Int(42)]);
        assert!(trace_01.live_bufs.is_empty());
        assert!(trace_01.frozen_bufs.is_empty());

        // POS-02: `frame_packet.lam`
        let pos_02 = "\
extern proc alloc_buf() -> Buf;
extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;

requires 0 <= tag && tag <= 255
ensures  len(result) == 5
proc frame_v1_tag(tag: Int) -> !Bytes {
  let b = alloc_buf();
  append_bytes(~b, b\"LAM\\x01\");
  append_int(~b, tag);
  freeze_buf(b)
}
";
        let (_, art_02) = compile_source("frame_packet.lam", pos_02, &CompileOptions::new(), None)
            .expect("specs/006 POS-02 must prove len(result) == 5");
        let (outs_02, trace_02) = run_proc(
            &art_02,
            "frame_v1_tag",
            vec![RtVal::Int(127)],
            DEFAULT_STEP_BUDGET,
        )
        .expect("frame_v1_tag must execute");
        assert_eq!(outs_02, vec![RtVal::shared_bytes(vec![76, 65, 77, 1, 127])]);
        assert_eq!(trace_02.frozen_bufs.len(), 1);
        assert!(trace_02.live_bufs.is_empty());

        // POS-03: `png_sig.lam` — 20-char `Span` vs `len == 8` octets
        let pos_03 = "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

ensures result == 8
proc verify_png_signature() -> Int {
  let sig = b\"\\x89PNG\\r\\n\\x1a\\n\";
  let first = get_byte(sig, 0);
  let dos_eof = get_byte(sig, 6);
  assert first >= 0;
  assert dos_eof <= 255;
  len_bytes(sig)
}
";
        let toks_03 = super::lex("png_sig.lam", pos_03).expect("png_sig.lam must lex");
        let byte_tok = toks_03
            .iter()
            .find(|t| matches!(t.kind, super::TokenKind::ByteLit(_)))
            .expect("must contain ByteLit token");
        assert_eq!(byte_tok.span.start_line, 6);
        assert_eq!(byte_tok.span.start_col, 13);
        assert_eq!(byte_tok.span.end_col, 33);
        assert_eq!(byte_tok.span.end_col - byte_tok.span.start_col, 20);
        assert_eq!(
            byte_tok.kind,
            super::TokenKind::ByteLit(vec![0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A])
        );

        let (_, art_03) = compile_source("png_sig.lam", pos_03, &CompileOptions::new(), None)
            .expect("specs/006 POS-03 must prove result == 8");
        let ir_03 = format_lpvm_module(&art_03.lpvm);
        assert!(!ir_03.contains("get_byte("));

        // POS-04: `heartbeat.lam` — `state banner : !Bytes = b"IDLE";` + `OutShare(!Bytes)` multicast
        let pos_04 = "\
extern proc len_bytes(s: !Bytes) -> Int;

reactor Broadcaster {
  state  banner : !Bytes = b\"IDLE\";
  input  tick   : 1;
  output frame  : !Bytes;

  reaction on_tick priority 1 (
    state:    banner : !Bytes / !Bytes,
    triggers: (tick),
    effects:  (frame : OutShare(!Bytes))
  ) -> 1 {
    ~banner := b\"PING\\r\\n\";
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
";
        let (parsed_04, art_04) =
            compile_source("heartbeat.lam", pos_04, &CompileOptions::new(), None)
                .expect("specs/006 POS-04 must prove s1.bytes_seen - s2.bytes_seen == 0");
        let init_04 = parsed_04.initial_states_for(&art_04);
        assert_eq!(
            init_04,
            vec![
                RtVal::shared_bytes(vec![73, 68, 76, 69]),
                RtVal::Int(0),
                RtVal::Int(0),
            ]
        );
        let mut sim_04 =
            ReactorSim::new(&art_04, init_04, DEFAULT_STEP_BUDGET).expect("HeartbeatCluster sim");
        let trace_04 = sim_04
            .run_timed(vec![(Tag::ORIGIN, vec![port_present(RtVal::Int(0))])])
            .expect("HeartbeatCluster step");
        assert_eq!(
            trace_04.final_state,
            vec![
                RtVal::shared_bytes(vec![80, 73, 78, 71, 13, 10]),
                RtVal::Int(6),
                RtVal::Int(6),
            ]
        );

        // Non-vacuity on POS-04: breaking consecution (`+ len_bytes(pkt) + 1` on one Sink) fails!
        let bad_hb = "\
extern proc len_bytes(s: !Bytes) -> Int;
reactor Broadcaster {
  state banner : !Bytes = b\"IDLE\";
  input tick : 1;
  output frame : !Bytes;
  reaction on_tick priority 1 (state: banner : !Bytes / !Bytes, triggers: (tick), effects: (frame : OutShare(!Bytes))) -> 1 {
    ~banner := b\"PING\\r\\n\";
    set(~frame, banner);
  }
}
reactor SinkA {
  state bytes_seen : Int = 0;
  input frame : !Bytes;
  reaction ingest priority 1 (state: bytes_seen : Int / Int, triggers: (pkt : frame)) -> 1 {
    ~bytes_seen := bytes_seen + len_bytes(pkt);
  }
}
reactor SinkB {
  state bytes_seen : Int = 0;
  input frame : !Bytes;
  reaction ingest priority 1 (state: bytes_seen : Int / Int, triggers: (pkt : frame)) -> 1 {
    ~bytes_seen := bytes_seen + len_bytes(pkt) + 1;
  }
}
reactor BadHeartbeat {
  input tick : 1;
  child src = Broadcaster;
  child s1 = SinkA;
  child s2 = SinkB;
  connect tick -> src.tick;
  connect src.frame -> s1.frame;
  connect src.frame -> s2.frame;
  invariant s1.bytes_seen - s2.bytes_seen == 0;
}
";
        let hb_errs = compile_source("bad_hb.lam", bad_hb, &CompileOptions::new(), None)
            .expect_err("asymmetric Sink increment must fail Heartbeat invariant");
        assert!(hb_errs.iter().any(|d| d.code == "E-VERIFY-POSTCOND-UNMET"));
    }

    #[test]
    fn spec_005_006_edge_cases_disambiguator_mixed_lib_and_escape_matrix() {
        // 1. Numeric mangling disambiguator `lib_0__foo` when `v_0` declares local `lib__foo`:
        let disamb_loader = super::InMemoryLoader::from_files([
            ("lib.lam", "proc foo() -> Int { 7 }\n"),
            (
                "main.lam",
                "import \"lib.lam\" exposing (foo);\nproc lib__foo() -> Int { 99 }\nproc sum_both() -> Int { foo() + lib__foo() }\n",
            ),
        ]);
        let (_, disamb_art) =
            super::compile_package("main.lam", &disamb_loader, &CompileOptions::new(), None)
                .expect("v_0 local `lib__foo` must disambiguate imported `lib.lam::foo` to `lib_0__foo`");
        assert!(disamb_art
            .lpvm
            .procs
            .iter()
            .any(|p| p.name == "lib_0__foo"));
        let (outs_dis, _) =
            run_proc(&disamb_art, "sum_both", vec![], DEFAULT_STEP_BUDGET).expect("sum_both");
        assert_eq!(outs_dis, vec![RtVal::Int(106)]);

        // 2. Pure-Flow `v_0` importing from a mixed library with a `reactor` leaves `unit.reactors = None`:
        let mixed_loader = super::InMemoryLoader::from_files([
            (
                "mixed_lib.lam",
                "proc calc(x: Int) -> Int { x + 5 }\nreactor UnusedReactor { state s : Int = 0; input i : Int; reaction r priority 1 (state: s : Int / Int, triggers: (v : i)) -> 1 { ~s := s + v; } }\n",
            ),
            (
                "app.lam",
                "import \"mixed_lib.lam\" exposing (calc);\nproc run_app(x: Int) -> Int { calc(x) }\n",
            ),
        ]);
        let (mixed_parsed, mixed_art) =
            super::compile_package("app.lam", &mixed_loader, &CompileOptions::new(), None)
                .expect("pure-Flow entry importing mixed library must succeed");
        assert!(mixed_parsed.unit.reactors.is_none());
        assert!(mixed_art.verified_reactors.is_none());
        assert!(!format_lpvm_module(&mixed_art.lpvm).contains("step_tag_"));
        assert_eq!(verified_summary_counts(&mixed_parsed, &mixed_art), (2, 0));

        // 3. Duplicate `ExposeList` & cross-import `E-IMPORT-COLLISION`:
        let dup_exp_loader = super::InMemoryLoader::from_files([
            ("a.lam", "proc f() -> Int { 1 }\n"),
            ("b.lam", "proc f() -> Int { 2 }\n"),
            ("dup1.lam", "import \"a.lam\" exposing (f, f);\nproc g() -> Int { f() }\n"),
            (
                "dup2.lam",
                "import \"a.lam\" exposing (f);\nimport \"b.lam\" exposing (f);\nproc g() -> Int { f() }\n",
            ),
        ]);
        let e1 = super::load_and_elaborate_package("dup1.lam", &dup_exp_loader, None).unwrap_err();
        assert_eq!(e1[0].code, super::E_IMPORT_COLLISION);
        let e2 = super::load_and_elaborate_package("dup2.lam", &dup_exp_loader, None).unwrap_err();
        assert_eq!(e2[0].code, super::E_IMPORT_COLLISION);

        // 4. Full `ByteLit` escape matrix (`b""`, `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xAF`) + `b` as `Ident`:
        let esc_src = "\
extern proc len_bytes(b: !Bytes) -> Int;
ensures result == 7
proc check_escapes(b: Int) -> Int {
  let empty = b\"\";
  let full = b\"\\n\\r\\t\\0\\\\\\\"\\xAF\";
  assert len_bytes(empty) == 0;
  len_bytes(full) + b - b
}
";
        let (_, esc_art) = compile_source("escapes.lam", esc_src, &CompileOptions::new(), None)
            .expect("all 7 byte escapes + empty b\"\" + parameter `b` must verify");
        let (esc_outs, _) =
            run_proc(&esc_art, "check_escapes", vec![RtVal::Int(9)], DEFAULT_STEP_BUDGET)
                .expect("check_escapes must run");
        assert_eq!(esc_outs, vec![RtVal::Int(7)]);

        // Uppercase `B"..."` lexes as `Ident("B")` + `ImportPathLit`, not `ByteLit`:
        let b_upper_toks = super::lex("upper.lam", "B\"abc\"").expect("B\"abc\" lexes");
        assert_eq!(b_upper_toks[0].kind, super::TokenKind::Ident("B".to_string()));
        assert_eq!(
            b_upper_toks[1].kind,
            super::TokenKind::ImportPathLit("abc".to_string())
        );
    }

    #[test]
    fn spec_006_neg_01_02_03_04_byte_literal_lex_flow_and_verify_diagnostics() {
        // NEG-01 A: Non-ASCII `b"λ"` (`E-LEX-NON-ASCII-BYTES` at 2:5) + raw tab control char
        let neg_01a = "proc greek_magic() -> !Bytes {\n  b\"λ\"\n}\n";
        let errs_01a = parse_program("non_ascii_byte.lam", neg_01a)
            .expect_err("non-ASCII char in byte lit must fail");
        assert_eq!(errs_01a.len(), 1);
        assert_eq!(errs_01a[0].code, super::E_LEX_NON_ASCII_BYTES);
        assert_eq!(errs_01a[0].location.to_string(), "non_ascii_byte.lam:2:5");
        assert!(errs_01a[0].repair[0].contains("b\"\\xce\\xbb\""));

        let errs_ctrl =
            parse_program("ctrl.lam", "proc f() -> !Bytes { b\"a\tb\" }\n").expect_err("raw tab");
        assert_eq!(errs_ctrl[0].code, super::E_LEX_NON_ASCII_BYTES);

        // NEG-01 B: Invalid hex escape `b"LAM\x0G"` (`E-LEX-INVALID-BYTE-ESCAPE` at 2:8) + `\q` + `\x4`
        let neg_01b = "proc bad_escape() -> !Bytes {\n  b\"LAM\\x0G\"\n}\n";
        let errs_01b = parse_program("bad_hex_escape.lam", neg_01b)
            .expect_err("bad hex escape must fail");
        assert_eq!(errs_01b.len(), 1);
        assert_eq!(errs_01b[0].code, super::E_LEX_INVALID_BYTE_ESCAPE);
        assert_eq!(errs_01b[0].location.to_string(), "bad_hex_escape.lam:2:8");

        let errs_trunc = parse_program("trunc.lam", "proc f() -> !Bytes { b\"\\x4\" }\n")
            .expect_err("truncated \\x4 must fail without eating closing quote");
        assert_eq!(errs_trunc.len(), 1);
        assert_eq!(errs_trunc[0].code, super::E_LEX_INVALID_BYTE_ESCAPE);

        // NEG-01 C: Multiline `b"HTTP/1.1\n  "` (`E-LEX-UNTERMINATED-BYTES` at 2:3, zero cascading)
        let neg_01c = "proc raw_newline() -> !Bytes {\n  b\"HTTP/1.1\n  \"\n}\n";
        let errs_01c = parse_program("multiline_bytes.lam", neg_01c)
            .expect_err("multiline byte literal must fail");
        assert_eq!(errs_01c.len(), 1);
        assert_eq!(errs_01c[0].code, super::E_LEX_UNTERMINATED_BYTES);
        assert_eq!(errs_01c[0].location.to_string(), "multiline_bytes.lam:2:3");

        // Unprefixed `"..."` in value expression -> `E-PARSE-UNEXPECTED-TOKEN` with `b"..."` repair
        let errs_unpref = parse_program("unpref.lam", "proc f() -> !Bytes { \"PING\" }\n")
            .expect_err("unprefixed string literal in value position must fail");
        assert_eq!(errs_unpref[0].code, E_PARSE_UNEXPECTED_TOKEN);
        assert!(errs_unpref[0].repair[0].contains("Prefix the literal with b to form an immutable !Bytes slice: b\"...\""));

        // `decode_byte_literal_str` negative checks:
        assert!(super::decode_byte_literal_str("\"no_b\"").is_err());
        assert!(super::decode_byte_literal_str("b\"unterminated").is_err());
        assert!(super::decode_byte_literal_str("b\"ok\"extra").is_err());
        assert!(super::decode_byte_literal_str("b\"\\xZZ\"").is_err());

        // NEG-02: Off-by-one constant index on `b"LAM\x01"` (`E-VERIFY-PRECOND-UNMET`)
        let neg_02 = "\
extern proc get_byte(s: !Bytes, idx: Int) -> Int;
proc read_past_magic() -> Int {
  let hdr = b\"LAM\\x01\";
  get_byte(hdr, 4)
}
";
        let errs_02 = compile_source("hdr_off_by_one.lam", neg_02, &CompileOptions::new(), None)
            .expect_err("index 4 on 4-byte literal must fail Oct_!= bounds check");
        assert_eq!(errs_02[0].code, "E-VERIFY-PRECOND-UNMET");

        // NEG-03: Mutating `!Bytes` via `Buf / Buf` lens (`E-FLOW-TYPE-MISMATCH`)
        let neg_03 = "\
extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
proc overwrite_literal() -> !Bytes {
  let hdr = b\"LAM\\x01\";
  set_buf(~hdr, 0, 88);
  hdr
}
";
        let errs_03 = compile_source(
            "mutate_bytes.lam",
            neg_03,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("mutating !Bytes via Buf / Buf must fail Stage 2");
        assert_eq!(errs_03[0].code, "E-FLOW-TYPE-MISMATCH");

        // NEG-04: Dynamic slice index without `idx < len(pkt)` (`E-VERIFY-PRECOND-UNMET`)
        let neg_04 = "\
extern proc get_byte(s: !Bytes, idx: Int) -> Int;
requires 0 <= idx
proc read_dynamic_octet(pkt: !Bytes, idx: Int) -> Int {
  get_byte(pkt, idx)
}
";
        let errs_04 =
            compile_source("unchecked_pkt_idx.lam", neg_04, &CompileOptions::new(), None)
                .expect_err("dynamic index without upper bound must fail");
        assert_eq!(errs_04[0].code, "E-VERIFY-PRECOND-UNMET");
        assert!(errs_04[0]
            .violation
            .contains("idx_0 = 0, len(pkt_0) = 0"));
    }

    // =========================================================================
    // Specification 007 (§3.1 Contextual `capacity: IntLit` & Physical Actions) Tests
    // =========================================================================

    #[test]
    fn spec_007_pos_02_neg_03_neg_04_contextual_action_capacity_and_physical_rules() {
        // POS-02: `nic_driver.lam` (`capacity: 2` inside `[ ... ]` + local `let capacity = 1500;`)
        let nic_src = "\
extern proc len_buf(b: Buf / Buf) -> Int;
extern proc checksum_and_free(b: Buf) -> Int;

proc capacity(capacity: Int) -> Int {
  capacity
}

reactor NicIngress {
  state total_sum : Int = 0;
  output last_mtu_ok : Bool;
  physical action rx_pkt : Buf [min_delay: 1, min_spacing: 5, policy: Defer, capacity: 2];

  reaction on_packet priority 1 (
    state:    total_sum : Int / Int,
    triggers: (pkt : rx_pkt),
    effects:  (last_mtu_ok : OutShare(Bool))
  ) -> 1 {
    let capacity = 1500;
    let n = len_buf(~pkt);
    let c = checksum_and_free(pkt);
    ~total_sum := total_sum + c;
    set(~last_mtu_ok, n <= capacity);
  }
}
";
        let (parsed_nic, art_nic) =
            compile_source("nic_driver.lam", nic_src, &CompileOptions::new(), None)
                .expect("specs/007 POS-02 nic_driver.lam must compile and verify");
        let rx_decl = &parsed_nic
            .unit
            .reactors
            .as_ref()
            .unwrap()
            .reactors[0]
            .actions[0];
        assert_eq!(rx_decl.capacity, Some(2));
        assert_eq!(rx_decl.effective_capacity(), Some(2));
        assert!(art_nic.verified_reactors.is_some());

        // Duplicate `capacity` inside `[ ... ]` rejected at parse time:
        let dup_cap = "\
reactor DupCap {
  physical action rx : Int [capacity: 4, capacity: 8];
  reaction r stateless (triggers: (x : rx)) -> 1 {}
}
";
        let dup_errs = parse_program("dup_cap.lam", dup_cap)
            .expect_err("duplicate capacity attribute must fail");
        assert_eq!(dup_errs[0].code, E_PARSE_UNEXPECTED_TOKEN);

        // NEG-03: Scheduling a `physical action` inside a reaction (`E-REACTOR-PHYSICAL-SCHEDULE`)
        let bad_phys_sched = "\
extern proc checksum_and_free(b: Buf) -> Int;

reactor BadLoopback {
  physical action rx_pkt : Buf [min_delay: 1, policy: Defer, capacity: 8];

  reaction bounce stateless (
    triggers: (pkt : rx_pkt),
    actions:  (rx_pkt : ActCap(Buf))
  ) -> 1 {
    schedule(~rx_pkt, 1, pkt);
  }
}
";
        let errs_sched = compile_source(
            "bad_phys_sched.lam",
            bad_phys_sched,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("scheduling physical action must fail");
        assert!(errs_sched
            .iter()
            .any(|d| d.code == "E-REACTOR-PHYSICAL-SCHEDULE"));

        // NEG-04 Case A: `capacity: 0` on physical action & `capacity: 16` on logical action
        let bad_capacity = "\
reactor BadQueues {
  physical action rx_zero : Int [capacity: 0];
  logical action  tick    : Int [min_delay: 1, capacity: 16];

  reaction r1 stateless (triggers: (x : rx_zero)) -> 1 {}
  reaction r2 stateless (triggers: (y : tick)) -> 1 {}
}
";
        let errs_cap = compile_source(
            "bad_capacity.lam",
            bad_capacity,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("capacity: 0 and logical capacity must fail Stage 2");
        let cap_codes: Vec<&str> = errs_cap
            .iter()
            .filter(|d| d.code == "E-REACTOR-INVALID-CAPACITY")
            .map(|d| d.code.as_str())
            .collect();
        assert_eq!(cap_codes.len(), 2);

        // NEG-04 Case B: `policy: Drop` on linear `Buf` physical action (`E-REACTOR-LINEAR-DROP-POLICY`)
        let bad_phys_drop = "\
extern proc checksum_and_free(b: Buf) -> Int;

reactor LeakyNic {
  physical action rx_pkt : Buf [min_spacing: 5, policy: Drop, capacity: 16];

  reaction drain stateless (triggers: (pkt : rx_pkt)) -> 1 {
    let _ = checksum_and_free(pkt);
  }
}
";
        let errs_drop = compile_source(
            "bad_phys_drop.lam",
            bad_phys_drop,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("Drop policy on linear Buf physical action must fail");
        assert!(errs_drop
            .iter()
            .any(|d| d.code == "E-REACTOR-LINEAR-DROP-POLICY"));
    }

    // =========================================================================
    // Specifications 008, 009, and 010 (Horizon-3 `.lam` Surface & Elaborator)
    // =========================================================================

    #[test]
    fn spec_008_009_surface_extern_contracts_slice_bytes_and_eq_bytes_end_to_end() {
        use laminar_lpvm::{
            frozen_bytes_type, ContractBlame, EvalError, ExternSig, HostPurity, HostRegistry,
            E_FFI_CONTRACT_VIOLATION,
        };
        use laminar_pipeline::run_proc_with_host;

        // 1. Spec 008 POS-01 & NEG-01 + BUG-006 (`out`/`ret` parameter names in `.lam` surface):
        let spec008_src = "\
extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
  requires 0 <= off && off + 2 <= len(pkt)
  ensures  0 <= result && result <= 65535;

requires 0 <= off && off + 2 <= len(pkt)
ensures  0 <= result && result <= 65535
proc parse_port(pkt: !Bytes, off: Int) -> Int {
  let port = read_u16_be(pkt, off);
  assert 0 <= port;
  assert port <= 65535;
  port
}
";
        let (_, art08) = compile_source("decode_u16.lam", spec008_src, &CompileOptions::new(), None)
            .expect("specs/008 POS-01 .lam surface must compile and verify");
        assert!(!format_lpvm_module(&art08.lpvm).contains("assert_cmp"));
        assert!(art08.extern_contracts.contains_key("read_u16_be"));

        let mut bad_host = HostRegistry::new();
        bad_host
            .register_raw(
                ExternSig::new(
                    "read_u16_be",
                    vec![frozen_bytes_type(), laminar_core::PlainType::int()],
                    vec![laminar_core::PlainType::int()],
                ),
                HostPurity::EffectRoot,
                |_ctx, _args| Ok(vec![RtVal::Int(-1)]),
            )
            .expect("register bad read_u16_be");
        let err08 = run_proc_with_host(
            &art08,
            "parse_port",
            vec![RtVal::shared_bytes(vec![0x01, 0xBB]), RtVal::Int(0)],
            DEFAULT_STEP_BUDGET,
            &mut bad_host,
        )
        .expect_err("HostContractViolation expected");
        match &err08 {
            EvalError::HostContractViolation(v) => assert_eq!(v.blame, ContractBlame::Host),
            other => panic!("unexpected error: {other:?}"),
        }
        assert_eq!(
            err08
                .to_ffi_diagnostic(art08.extern_spans["read_u16_be"].clone())
                .unwrap()
                .code,
            E_FFI_CONTRACT_VIOLATION
        );

        // BUG-006 surface check: `proc dec_bad(ret: Int) -> Int { ret - 1 }` with `ensures result >= ret` fails!
        let bug006_src = "\
ensures result >= ret
proc dec_bad(ret: Int) -> Int {
  ret - 1
}
";
        let bug006_errs =
            compile_source("bug006.lam", bug006_src, &CompileOptions::new(), None)
                .expect_err("BUG-006 dec_bad(ret) must fail postcondition");
        assert_eq!(bug006_errs[0].code, "E-VERIFY-POSTCOND-UNMET");

        // 2. Spec 009 POS-01 (`strip_lam_header`), POS-02 (`tlv_first_payload_byte`), POS-03 (`read_auth_suffix`), POS-04 (`PacketRouter`):
        let spec009_src = "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

ensures 0 <= len(result) && len(result) <= len(pkt)
proc strip_lam_header(pkt: !Bytes) -> !Bytes {
  if len_bytes(pkt) < 4 {
    b\"\"
  } else {
    let hdr = slice_bytes(pkt, 0, 4);
    assert len_bytes(hdr) == 4;
    if eq_bytes(hdr, b\"LAM\\x01\") {
      let plen = len_bytes(pkt);
      let body = slice_bytes(pkt, 4, plen - 4);
      assert len_bytes(body) == plen - 4;
      body
    } else {
      b\"\"
    }
  }
}

requires 0 <= off && 1 <= pay_len
ensures  0 <= result && result <= 255
proc tlv_first_payload_byte(frame: !Bytes, off: Int, pay_len: Int) -> Int {
  let end = off + pay_len;
  if end <= len_bytes(frame) {
    let body = slice_bytes(frame, off, pay_len);
    assert len_bytes(body) == pay_len;
    get_byte(body, 0)
  } else {
    0
  }
}

ensures 0 <= result && result <= 255
proc read_auth_suffix(tok: !Bytes) -> Int {
  if eq_bytes(tok, b\"AUTH_OK!\") {
    get_byte(tok, 7)
  } else {
    0
  }
}
";
        let (_, art09) = compile_source("spec009.lam", spec009_src, &CompileOptions::new(), None)
            .expect("specs/009 POS-01..POS-03 surface must verify");
        assert!(!format_lpvm_module(&art09.lpvm).contains("assert_cmp"));

        let router_src = "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;

reactor FrameSplitter {
  input  frame : !Bytes;
  output hdr   : !Bytes;
  output body  : !Bytes;

  reaction demux stateless (
    triggers: (pkt : frame),
    effects:  (hdr : OutShare(!Bytes), body : OutShare(!Bytes))
  ) -> 1 {
    let total = len_bytes(pkt);
    if total >= 4 {
      let h = slice_bytes(pkt, 0, 4);
      let b = slice_bytes(pkt, 4, total - 4);
      set(~hdr, h);
      set(~body, b);
    }
  }
}

reactor HeaderSink {
  state auth_hits : Int = 0;
  input hdr       : !Bytes;

  reaction check_hdr priority 1 (
    state:    auth_hits : Int / Int,
    triggers: (h : hdr)
  ) -> 1 {
    if eq_bytes(h, b\"LAM\\x01\") {
      ~auth_hits := auth_hits + 1;
    }
  }
}

reactor BodySink {
  state bytes_seen : Int = 0;
  input body       : !Bytes;

  reaction ingest priority 1 (
    state:    bytes_seen : Int / Int,
    triggers: (b : body)
  ) -> 1 {
    ~bytes_seen := bytes_seen + len_bytes(b);
  }
}

reactor PacketRouter {
  input frame : !Bytes;
  child split = FrameSplitter;
  child audit = HeaderSink;
  child s1    = BodySink;
  child s2    = BodySink;
  connect frame -> split.frame;
  connect split.hdr -> audit.hdr;
  connect split.body -> s1.body;
  connect split.body -> s2.body;
  invariant s1.bytes_seen - s2.bytes_seen == 0;
}
";
        let (parsed_r, art_r) =
            compile_source("packet_router.lam", router_src, &CompileOptions::new(), None)
                .expect("specs/009 POS-04 PacketRouter must verify");
        let init_r = parsed_r.initial_states_for(&art_r);
        let mut sim_r = ReactorSim::new(&art_r, init_r, DEFAULT_STEP_BUDGET).expect("router sim");
        let tr_r = sim_r
            .run_timed(vec![(
                Tag::ORIGIN,
                vec![port_present(RtVal::shared_bytes(vec![
                    76, 65, 77, 1, 0xCA, 0xFE,
                ]))],
            )])
            .expect("PacketRouter step");
        assert_eq!(
            tr_r.final_state,
            vec![RtVal::Int(1), RtVal::Int(2), RtVal::Int(2)]
        );

        // Spec 009 NEG-04 A: Passing linear `Buf` to `slice_bytes` (`E-FLOW-TYPE-MISMATCH`)
        let neg04a = "\
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
proc slice_mutable_buf(b: Buf) -> !Bytes {
  slice_bytes(b, 0, 2)
}
";
        let e04a = compile_source(
            "slice_linear_buf.lam",
            neg04a,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("linear Buf to slice_bytes must fail");
        assert_eq!(e04a[0].code, "E-FLOW-TYPE-MISMATCH");
    }

    #[test]
    fn spec_010_surface_reactor_decreases_pos_01_04_and_neg_01_04() {
        // 1. Duplicate `decreases` on same reactor rejected with `E-PARSE-UNEXPECTED-TOKEN`:
        let dup_dec = "\
reactor DupDec {
  state rem : Int = 0;
  decreases rem;
  decreases rem;
}
";
        let dup_errs = parse_program("dup_dec.lam", dup_dec).expect_err("duplicate decreases");
        assert_eq!(dup_errs[0].code, E_PARSE_UNEXPECTED_TOKEN);

        // 2. POS-03: `AdaptiveBackoff` (`let delay = if retries < 3 { 0 } else { 50 };`)
        let pos_03 = "\
reactor AdaptiveBackoff {
  state retries : Int = 0;
  output sent_at_retry : Int;
  logical action retry : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
  decreases 3 - retries;

  reaction boot priority 1 (
    triggers: (startup),
    actions:  (retry : ActCap(1))
  ) -> 1 {
    schedule(~retry, 0);
  }

  reaction attempt priority 2 (
    state:    retries : Int / Int,
    triggers: (retry),
    effects:  (sent_at_retry : OutShare(Int)),
    actions:  (retry : ActCap(1))
  ) -> 1 {
    set(~sent_at_retry, retries);
    let delay = if retries < 3 { 0 } else { 50 };
    if retries < 3 {
      ~retries := retries + 1;
      schedule(~retry, delay);
    } else {
      schedule(~retry, delay);
    }
  }
}
";
        compile_source(
            "adaptive_backoff.lam",
            pos_03,
            &CompileOptions::new(),
            None,
        )
        .expect("specs/010 POS-03 AdaptiveBackoff surface must verify Zeno-free");

        // 3. POS-04: `BatchDrainer` (`decreases len(queue_buf);` with omitted `else` block!)
        let pos_04 = "\
extern proc pack_nil() -> List(Buf);
extern proc len_list(xs: List(Buf) / List(Buf)) -> Int;
extern proc uncons_buf(xs: List(Buf)) -> Buf * List(Buf)
  requires 1 <= len(xs)
  ensures  len(xs) >= 1;
extern proc cons_buf(h: Buf, t: List(Buf)) -> List(Buf);
extern proc checksum_and_free(b: Buf) -> Int;
extern proc free_empty_buf_list(xs: List(Buf)) -> 1
  requires len(xs) == 0;

requires 1 <= len(xs)
ensures  len(xs) == len(post(xs)) + 1
proc pop_head(xs: List(Buf) / List(Buf)) -> Buf {
  let (h, t) = uncons_buf(xs);
  ~xs := t;
  h
}

ensures len(post(xs)) == len(xs) + 1
proc push_head(xs: List(Buf) / List(Buf), b: Buf) -> 1 {
  ~xs := cons_buf(b, xs);
}

decreases len(xs)
proc free_all_bufs(xs: List(Buf)) -> 1 {
  let n = len_list(~xs);
  if n > 0 {
    let (h, t) = uncons_buf(xs);
    let _ = checksum_and_free(h);
    free_all_bufs(t)
  } else {
    free_empty_buf_list(xs)
  }
}

reactor BatchDrainer {
  state queue_buf : List(Buf);
  input ingest    : Buf;
  output sum_out  : Int;
  logical action drain : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
  decreases len(queue_buf);

  reaction boot priority 1 (
    state:    queue_buf : 1 / List(Buf),
    triggers: (startup)
  ) -> 1 {
    ~queue_buf := pack_nil();
  }

  reaction on_ingest priority 2 (
    state:    queue_buf : List(Buf) / List(Buf),
    triggers: (b : ingest),
    actions:  (drain : ActCap(1))
  ) -> 1 {
    push_head(~queue_buf, b);
    schedule(~drain, 0);
  }

  reaction drain_step priority 3 (
    state:    queue_buf : List(Buf) / List(Buf),
    triggers: (drain),
    effects:  (sum_out : OutShare(Int)),
    actions:  (drain : ActCap(1))
  ) -> 1 {
    let n = len_list(~queue_buf);
    if n > 0 {
      let pkt = pop_head(~queue_buf);
      let c = checksum_and_free(pkt);
      set(~sum_out, c);
      schedule(~drain, 0);
    }
  }

  reaction teardown priority 4 (
    state:    queue_buf : List(Buf) / 1,
    triggers: (shutdown)
  ) -> 1 {
    free_all_bufs(queue_buf);
  }
}
";
        compile_source("batch_drainer.lam", pos_04, &CompileOptions::new(), None)
            .expect("specs/010 POS-04 BatchDrainer verbatim .lam must verify Zeno-free");

        // 4. Cross-child governing ancestor (`Parent` declaring `decreases cfg.limit - worker.count;` + multi-file import):
        let child_mod = "\
reactor ConfigHolder {
  state limit : Int = 3;
  output max_out : Int;
  reaction publish priority 1 (
    state:    limit : Int / Int,
    triggers: (startup),
    effects:  (max_out : OutShare(Int))
  ) -> 1 {
    set(~max_out, limit);
  }
}

reactor StepWorker {
  state count : Int = 0;
  input lim   : Int;
  logical action step_act : 1 [min_delay: 0, min_spacing: 0, policy: Defer];

  reaction arm priority 1 (
    triggers: (m : lim),
    actions:  (step_act : ActCap(1))
  ) -> 1 {
    if m > 0 {
      schedule(~step_act, 0);
    }
  }

  reaction run_step priority 2 (
    state:    count : Int / Int,
    triggers: (step_act),
    actions:  (step_act : ActCap(1))
  ) -> 1 {
    if count < 2 {
      ~count := count + 1;
      schedule(~step_act, 0);
    }
  }
}
";
        let parent_mod = "\
import \"workers.lam\" exposing (ConfigHolder, StepWorker);

reactor Supervisor {
  child cfg    = ConfigHolder;
  child worker = StepWorker;
  connect cfg.max_out -> worker.lim;
  invariant cfg.limit >= 3;
  decreases cfg.limit - worker.count;
}
";
        let pkg_loader = super::InMemoryLoader::from_files([
            ("workers.lam", child_mod),
            ("supervisor.lam", parent_mod),
        ]);
        super::compile_package("supervisor.lam", &pkg_loader, &CompileOptions::new(), None)
            .expect("multi-file cross-child `decreases cfg.limit - worker.count;` must verify");

        // 5. NEG-01: Unannotated `RetryWorker` passes `without_horn_verify()` (`check`) and fails `CompileOptions::new()` (`verify`)!
        let neg_01 = POS_04_SRC.replace("  decreases 3 - attempts;\n", "");
        compile_source(
            "retry_unannotated.lam",
            &neg_01,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect("laminar check boundary skips Stage 4 Zeno check");
        let e_neg01 = compile_source("retry_unannotated.lam", &neg_01, &CompileOptions::new(), None)
            .expect_err("unannotated RetryWorker must fail verify with E-VERIFY-ZENO-MICROSTEP");
        assert_eq!(e_neg01[0].code, "E-VERIFY-ZENO-MICROSTEP");

        // 6. NEG-04 B: Referencing a port (`pkt`) in `decreases pkt;` fails with `E-REACTOR-UNDECLARED-ACCESS`!
        let neg_04b = "\
reactor BadVariantPort {
  state count : Int = 0;
  input pkt   : Int;
  logical action retry : 1 [min_delay: 0, min_spacing: 0, policy: Defer];
  decreases pkt;

  reaction r priority 1 (triggers: (x : pkt)) -> 1 {}
}
";
        let e_neg04b = compile_source(
            "bad_decreases_port.lam",
            neg_04b,
            &CompileOptions::without_horn_verify(),
            None,
        )
        .expect_err("decreases referencing port must fail in Stage 2");
        assert_eq!(e_neg04b[0].code, "E-REACTOR-UNDECLARED-ACCESS");
    }
}
