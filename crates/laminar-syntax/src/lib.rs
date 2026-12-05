//! `.lam` UTF-8 lexer, zero-backtracking `LL(1)` recursive-descent parser, and
//! unified `ProgramUnit` elaborator (`specs/004-surface-and-pipeline.md`).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

pub mod elaborate;
pub mod lexer;
pub mod parser;
pub mod surface;

use laminar_core::{Diagnostic, LpvmModule};
use laminar_pipeline::{compile_and_verify, CompileOptions, CompiledArtifact, ProgramUnit};

pub use elaborate::{elaborate_surface_program, ParsedSurfaceProgram};
pub use lexer::{lex, Keyword, Token, TokenKind};
pub use parser::parse_surface_program;
pub use surface::{
    EffectMode, SurfaceActionCap, SurfaceEffect, SurfaceInvariant, SurfaceProgram,
    SurfaceReactionDecl, SurfaceReactorDecl, SurfaceStateDecl, SurfaceTrigger,
};

/// Diagnostic code emitted when `~` is omitted on a lens assignment (`:=`),
/// `fst`/`snd` projection, `lens` literal, or reaction capability operation.
pub const E_PARSE_MISSING_TILDE: &str = "E-PARSE-MISSING-TILDE";

/// Diagnostic code emitted when a curried `->` arrow appears inside a parameter,
/// return, or `Fn` type (`T01`).
pub const E_PARSE_CURRIED_FN: &str = "E-PARSE-CURRIED-FN";

/// Diagnostic code emitted on any `LL(1)` lexical or syntactic token mismatch.
pub const E_PARSE_UNEXPECTED_TOKEN: &str = "E-PARSE-UNEXPECTED-TOKEN";

/// Lexes, parses, and elaborates a UTF-8 `.lam` source file into a
/// [`ParsedSurfaceProgram`].
pub fn parse_program(file: &str, source: &str) -> Result<ParsedSurfaceProgram, Vec<Diagnostic>> {
    let surface = parse_surface_program(file, source)?;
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
        assert_eq!(outs, vec![RtVal::Shared(Box::new(RtVal::Bytes(vec![42, 5, 9])))]);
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
}
