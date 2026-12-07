//! Comprehensive unit, diagnostic, multi-file, and end-to-end verification/execution tests
//! for Stage-1 monomorphized generic `struct`/`enum` ADTs (`specs/019-generic-adts.md`, Card `C-051`).

use laminar_lpvm::RtVal;
use laminar_pipeline::{
    port_present, render_diagnostics, run_proc, CompileOptions, DiagnosticFormat, ReactorSim,
    DEFAULT_STEP_BUDGET,
};
use laminar_reactor::Tag;
use laminar_syntax::{
    compile_package, compile_source, parse_program, verified_summary_counts, InMemoryLoader,
    E_ADT_DUPLICATE_TYPE_PARAM, E_ADT_LINEAR_FIELD_DROP, E_ADT_LINEAR_SHARED, E_ADT_MONO_DEPTH,
    E_ADT_RECURSIVE_TYPE, E_ADT_RESERVED_TYPE_NAME, E_ADT_TYPE_ARITY_MISMATCH, E_ADT_TYPE_MISMATCH,
    E_ADT_UNBOUND_TYPE_PARAM, E_ADT_UNKNOWN_TYPE, E_IMPORT_EXTERN_MISMATCH,
    E_IMPORT_UNKNOWN_SYMBOL, E_PARSE_CURRIED_FN, E_PARSE_UNEXPECTED_TOKEN,
};

// ============================================================================
// POS-01: Generic `Pair(A, B)` & `Option(T)` with Dual Modalities, `!`-Peeling,
//         Unit Erasure, and Borrow Lenses
// ============================================================================

const SPEC_019_POS_01: &str = "\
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
  let p = Pair(Int, Buf) { first: 10, second: alloc_buf(5) };
  let head = {
    let Pair { first, .. } = ~p;
    first
  };
  append_int(~p.second, x);
  let b = p.second;

  let opt = Option(Buf)::Some(b);
  let n = append_opt_buf(~opt, 7);
  let sum = match opt {
    Option::None => 0,
    Option::Some(buf) => checksum_and_free(buf),
  };

  let meta = !Pair(Int, !Bytes) { first: 3, second: b\"OK\" };

  let flag = Option(1)::Some(());
  let flag_score = match flag {
    Option::None => 0,
    Option::Some(_) => 1,
  };

  head + n + sum + meta.first + len_bytes(meta.second) + flag_score
}
";

#[test]
fn spec_019_pos_01_generic_containers_dual_modality_peeling_unit_erasure_and_lenses() {
    let (parsed, artifact) =
        compile_source("generic_containers.lam", SPEC_019_POS_01, &CompileOptions::new(), None)
            .expect("POS-01 must verify cleanly");
    assert_eq!(parsed.unit.flow.procs.len(), 2);
    assert_eq!(parsed.reactor_decl_count, 0);
    assert_eq!(verified_summary_counts(&parsed, &artifact).1, 0);

    let (outs, trace) = run_proc(
        &artifact,
        "exercise_generics",
        vec![RtVal::Int(20)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("POS-01 must execute cleanly");
    assert_eq!(outs, vec![RtVal::Int(51)]);
    assert!(trace.live_bufs.is_empty());

    // Additional unit-type erasure (`Box(1)`, `Pair(1, Buf)`), single-field generic borrow
    // (`let Box { val } = ~b;`), and `CanonTypeKey` canonical equivalence (`Maybe(Int)` == `1 + Int`,
    // `!Header` == `Header`):
    let extra_src = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

struct Box(T) { val: T }
struct Pair(A, B) { first: A, second: B }
struct Header { ver: Int }

proc bump_box(b: Box(Buf) / Box(Buf), v: Int) -> 1 {
  let Box { val } = ~b;
  append_int(~val, v)
}

proc takes_canon_pair(p: Pair(1 + Int, Header)) -> Int {
  let Pair(Maybe(Int), !Header) { first, second } = p;
  let m = case first {
    inl(_) => 0,
    inr(n) => n,
  };
  m + second.ver
}

proc exercise_unit_and_canon() -> Int {
  let u = Box(1) { val: () };
  let _ = u.val;

  let b = Box(Buf) { val: alloc_buf(4) };
  bump_box(~b, 6);
  let pb = Pair(1, Buf) { first: (), second: b.val };
  append_int(~pb.second, 10);
  let buf_sum = checksum_and_free(pb.second);

  let cp = Pair(Maybe(Int), !Header) { first: some(7), second: !Header { ver: 3 } };
  buf_sum + takes_canon_pair(cp)
}
";
    let (_, art2) = compile_source("unit_canon.lam", extra_src, &CompileOptions::new(), None)
        .expect("unit-erased and canonical generic ADTs must verify");
    let (outs2, trace2) = run_proc(&art2, "exercise_unit_and_canon", vec![], DEFAULT_STEP_BUDGET)
        .expect("unit_canon must execute");
    assert_eq!(outs2, vec![RtVal::Int(30)]);
    assert!(trace2.live_bufs.is_empty());
}

// ============================================================================
// POS-02: Generic Linear `enum Result(T, E)` (Stage-5 Clean & Used-Err Verify)
// ============================================================================

const SPEC_019_POS_02: &str = "\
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
";

#[test]
fn spec_019_pos_02_linear_result_enum_stage5_and_used_err_verify() {
    // Note: `BUG-012` (`crates/laminar-verify/src/dce.rs:1435`) is fixed concurrently by `C-052`.
    // With `verify_horn: false`, Stage 1 monomorphization + Stage 2 flow + Stage 3 lowering +
    // Stage 5 TV-1..TV-4 linear validation + LPVM execution all succeed on `POS-02`:
    let no_dce_opts = CompileOptions {
        verify_horn: false,
        ..CompileOptions::new()
    };
    let (_, artifact) = compile_source("linear_result_dce.lam", SPEC_019_POS_02, &no_dce_opts, None)
        .expect("POS-02 must pass Stage-1..3 and Stage-5 TV-1..TV-4");

    let (ok_outs, ok_trace) = run_proc(
        &artifact,
        "run_both",
        vec![RtVal::Bool(true)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("POS-02 Ok branch must execute");
    assert_eq!(ok_outs, vec![RtVal::Int(42)]);
    assert!(ok_trace.live_bufs.is_empty());

    let (err_outs, err_trace) = run_proc(
        &artifact,
        "run_both",
        vec![RtVal::Bool(false)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("POS-02 Err branch must execute");
    assert_eq!(err_outs, vec![RtVal::Int(0)]);
    assert!(err_trace.live_bufs.is_empty());

    // When `Err(code)` uses `code`, full `verify_horn: true` also verifies cleanly today:
    let used_err_src = SPEC_019_POS_02.replace("Result::Err(_) => 0,", "Result::Err(code) => code,");
    let (_, art_full) =
        compile_source("linear_result_used.lam", &used_err_src, &CompileOptions::new(), None)
            .expect("Result(Buf, Int) with used Err(code) must pass full verify");
    let (r_ok, t_ok) = run_proc(
        &art_full,
        "run_both",
        vec![RtVal::Bool(true)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("ok");
    let (r_err, t_err) = run_proc(
        &art_full,
        "run_both",
        vec![RtVal::Bool(false)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("err");
    assert_eq!(r_ok, vec![RtVal::Int(42)]);
    assert_eq!(r_err, vec![RtVal::Int(500)]);
    assert!(t_ok.live_bufs.is_empty());
    assert!(t_err.live_bufs.is_empty());
}

// ============================================================================
// POS-03: Multi-File Diamond Generic Package, `extern proc` α-Equivalence,
//         and `Reactor⁰` `state` / `OutLin` / `OutShare`
// ============================================================================

const SPEC_019_POS_03_TYPES: &str = "\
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
";

const SPEC_019_POS_03_PROTO: &str = "\
import \"types.lam\" exposing (Result);

struct Header {
  version: Int,
  tag: !Bytes,
}

extern proc decode_hdr(raw: !Bytes) -> Result(Header, Int);

proc default_hdr() -> Header {
  Header { version: 1, tag: b\"INIT\" }
}
";

const SPEC_019_POS_03_ROUTER: &str = "\
import \"types.lam\" exposing (Option, Result);
import \"proto.lam\" exposing (Header, default_hdr);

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
";

#[test]
fn spec_019_pos_03_multifile_diamond_generic_package_and_reactor() {
    let loader = InMemoryLoader::from_files([
        ("types.lam".to_string(), SPEC_019_POS_03_TYPES.to_string()),
        ("proto.lam".to_string(), SPEC_019_POS_03_PROTO.to_string()),
        ("router.lam".to_string(), SPEC_019_POS_03_ROUTER.to_string()),
    ]);

    let (parsed, artifact) = compile_package("router.lam", &loader, &CompileOptions::new(), None)
        .expect("POS-03 multi-file generic reactor package must verify cleanly");
    assert_eq!(verified_summary_counts(&parsed, &artifact), (3, 1));

    let init_val = parsed
        .state_init_by_reactor
        .get("GenericRouter")
        .cloned()
        .expect("GenericRouter initial state present");
    assert_eq!(
        init_val,
        RtVal::Inl(None),
        "Option(Header)::None must evaluate to unit-erased RtVal::Inl(None)"
    );

    let mut sim = ReactorSim::new(&artifact, vec![init_val.clone()], DEFAULT_STEP_BUDGET)
        .expect("ReactorSim initialization must succeed");

    // Tag 1: deliver `Result(Buf, Int)::Err(404)` -> `audit` (index 0) = Err(404), `fwd` (index 1) omitted:
    let err_in = RtVal::Inr(Some(Box::new(RtVal::Int(404))));
    let out1 = sim
        .step_tag(Tag::new(10, 0), vec![port_present(err_in.clone())])
        .expect("step 1 (Err) must succeed");
    assert!(out1.exec_trace.live_bufs.is_empty());
    assert_eq!(out1.root_outputs[0], port_present(err_in));
    assert_eq!(out1.root_outputs[1], RtVal::Inl(None));
    assert_eq!(sim.state(), &[init_val]);

    // Tag 2: deliver `Result(Buf, Int)::Ok(Buf([9, 8]))` -> `audit = Ok(Header(1, b"INIT"))`, `fwd = Buf`:
    let buf_val = RtVal::Buf {
        id: 1,
        data: vec![9, 8],
    };
    let ok_in = RtVal::Inl(Some(Box::new(buf_val.clone())));
    let out2 = sim
        .step_tag(Tag::new(20, 0), vec![port_present(ok_in)])
        .expect("step 2 (Ok) must succeed");
    let expected_hdr = RtVal::Pair(
        Box::new(RtVal::Int(1)),
        Box::new(RtVal::shared_bytes(vec![
            i64::from(b'I'),
            i64::from(b'N'),
            i64::from(b'I'),
            i64::from(b'T'),
        ])),
    );
    assert_eq!(
        out2.root_outputs[0],
        port_present(RtVal::Inl(Some(Box::new(expected_hdr.clone()))))
    );
    assert_eq!(out2.root_outputs[1], port_present(buf_val));
    assert_eq!(sim.state(), &[RtVal::Inr(Some(Box::new(expected_hdr)))]);

    // Sibling private generic structs with identical surface name `Pair` must stay isolated via `slug__Pair`:
    let priv_loader = InMemoryLoader::from_files([
        (
            "a.lam".to_string(),
            "struct Pair(A, B) { x: A, y: B }\nproc from_a(v: Int) -> Int { let p = Pair(Int, Bool) { x: v, y: true }; p.x }\n".to_string(),
        ),
        (
            "b.lam".to_string(),
            "struct Pair(T, U) { left: T, right: U }\nproc from_b(v: Int) -> Int { let p = Pair(Int, Int) { left: v, right: 2 }; p.left + p.right }\n".to_string(),
        ),
        (
            "main.lam".to_string(),
            "import \"a.lam\" exposing (from_a);\nimport \"b.lam\" exposing (from_b);\nproc run(k: Int) -> Int { from_a(k) + from_b(k) }\n".to_string(),
        ),
    ]);
    let (_, priv_art) = compile_package("main.lam", &priv_loader, &CompileOptions::new(), None)
        .expect("private generic templates in sibling modules must not collide");
    let (pr_outs, _) = run_proc(&priv_art, "run", vec![RtVal::Int(10)], DEFAULT_STEP_BUDGET)
        .expect("run");
    assert_eq!(pr_outs, vec![RtVal::Int(22)]);
}

// ============================================================================
// POS-04: Nested Generics, Explicit vs Inferred Patterns, `SharedWrap(T)`,
//         and Disambiguation Against `<` / `if`
// ============================================================================

const SPEC_019_POS_04: &str = "\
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
  let bonus = if is_small(w.val.id) { 1 } else { 0 };
  match res {
    Result(Pair(Int, Buf), !Bytes)::Ok(p) => {
      let Pair(Int, Buf) { first, second } = p;
      first + checksum_and_free(second) + bonus
    },
    Result::Err(msg) => len_bytes(msg) + bonus,
  }
}
";

#[test]
fn spec_019_pos_04_nested_generics_explicit_vs_inferred_patterns_and_disambiguation() {
    let (parsed, artifact) =
        compile_source("nested_generics.lam", SPEC_019_POS_04, &CompileOptions::new(), None)
            .expect("POS-04 must verify cleanly");
    assert_eq!(parsed.unit.flow.procs.len(), 2);
    assert_eq!(parsed.reactor_decl_count, 0);
    assert_eq!(verified_summary_counts(&parsed, &artifact).1, 0);

    let (r_small, _) = run_proc(&artifact, "is_small", vec![RtVal::Int(4)], DEFAULT_STEP_BUDGET)
        .expect("is_small(4)");
    assert_eq!(r_small, vec![RtVal::Bool(true)]);
    let (r_big, _) = run_proc(&artifact, "is_small", vec![RtVal::Int(12)], DEFAULT_STEP_BUDGET)
        .expect("is_small(12)");
    assert_eq!(r_big, vec![RtVal::Bool(false)]);

    let ok_val = RtVal::Inl(Some(Box::new(RtVal::Pair(
        Box::new(RtVal::Int(10)),
        Box::new(RtVal::Buf {
            id: 1,
            data: vec![5, 6],
        }),
    ))));
    let (h_ok, t_ok) = run_proc(
        &artifact,
        "handle_nested",
        vec![ok_val, RtVal::Int(3)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("handle_nested Ok");
    assert_eq!(h_ok, vec![RtVal::Int(22)]); // 10 + (5+6) + 1
    assert!(t_ok.live_bufs.is_empty());

    let err_val = RtVal::Inr(Some(Box::new(RtVal::shared_bytes(vec![1, 2, 3]))));
    let (h_err, _) = run_proc(
        &artifact,
        "handle_nested",
        vec![err_val, RtVal::Int(20)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("handle_nested Err");
    assert_eq!(h_err, vec![RtVal::Int(3)]); // len=3 + bonus=0

    // Expression-level `let ... in ...`, struct-style generic enum variants, and `SharedWrap(Bytes)`:
    let extra = "\
extern proc len_bytes(s: !Bytes) -> Int;

struct Pair(A, B) { first: A, second: B }
struct SharedWrap(T) { val: !T }
enum Event(T) {
  Empty,
  Data { id: Int, body: T },
}

proc test_extras(sw: SharedWrap(Bytes)) -> Int {
  let ev = Event(!Bytes)::Data { id: 5, body: sw.val };
  let score = match ev {
    Event(!Bytes)::Empty => 0,
    Event::Data { id, body } => id + len_bytes(body),
  };
  let p = Pair(Int, Int) { first: score, second: 3 };
  let Pair(Int, Int) { first, second } = p in first + second
}
";
    let (_, art2) = compile_source("extras.lam", extra, &CompileOptions::new(), None)
        .expect("struct-variant generic enum and expression-level let must verify");
    let (res, _) = run_proc(
        &art2,
        "test_extras",
        vec![RtVal::shared_bytes(vec![1, 2, 3, 4])],
        DEFAULT_STEP_BUDGET,
    )
    .expect("test_extras");
    assert_eq!(res, vec![RtVal::Int(12)]);
}

// ============================================================================
// NEG-01: Type-Argument Arity Mismatch, Duplicate Type Parameter, Unbound
//         Type Parameter, Reserved Type Parameter, and Parser Guards
// ============================================================================

#[test]
fn spec_019_neg_01_arity_duplicate_unbound_and_reserved_type_params() {
    // Case A: All 3 `E-ADT-TYPE-ARITY-MISMATCH` diagnostics in one run:
    let bad_arity = "\
struct Point { x: Int, y: Int }
enum Result(T, E) { Ok(T), Err(E) }

proc bad_types(a: Result(Int), b: Point(Int)) -> Int {
  let _ = Result::Ok(1);
  0
}
";
    let errs_a = parse_program("bad_arity.lam", bad_arity).expect_err("bad_arity must fail");
    assert_eq!(errs_a.len(), 3, "expected 3 arity diagnostics, got: {errs_a:#?}");
    assert_eq!(errs_a[0].code, E_ADT_TYPE_ARITY_MISMATCH);
    assert_eq!((errs_a[0].location.start_line, errs_a[0].location.start_col), (4, 19));
    assert_eq!(errs_a[1].code, E_ADT_TYPE_ARITY_MISMATCH);
    assert_eq!((errs_a[1].location.start_line, errs_a[1].location.start_col), (4, 35));
    assert_eq!(errs_a[2].code, E_ADT_TYPE_ARITY_MISMATCH);
    assert_eq!((errs_a[2].location.start_line, errs_a[2].location.start_col), (5, 11));

    // Case B: Duplicate & unbound type parameters:
    let bad_tparams = "\
struct BadPair(A, A) {
  x: A,
  y: B,
}
";
    let errs_b = parse_program("bad_tparams.lam", bad_tparams).expect_err("bad_tparams must fail");
    assert_eq!(errs_b.len(), 2, "expected 2 diagnostics, got: {errs_b:#?}");
    assert_eq!(errs_b[0].code, E_ADT_DUPLICATE_TYPE_PARAM);
    assert_eq!((errs_b[0].location.start_line, errs_b[0].location.start_col), (1, 19));
    assert_eq!(errs_b[1].code, E_ADT_UNBOUND_TYPE_PARAM);
    assert_eq!((errs_b[1].location.start_line, errs_b[1].location.start_col), (3, 6));

    // Parser non-empty `TypeParamList`/`TypeArgList` & forbidden `/` / `->` inside `TypeArgList`:
    let empty_tp_s = parse_program("e1.lam", "struct Empty() { x: Int }\n").expect_err("empty ()");
    assert_eq!(empty_tp_s[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let empty_tp_e = parse_program("e2.lam", "enum Empty() { A }\n").expect_err("empty ()");
    assert_eq!(empty_tp_e[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let empty_ta_ty =
        parse_program("e3.lam", "struct Pair(A) { a: A }\nproc f(x: Pair()) -> Int { 0 }\n")
            .expect_err("empty () type arg");
    assert_eq!(empty_ta_ty[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let empty_ta_lit =
        parse_program("e4.lam", "struct Pair(A) { a: A }\nproc f() -> Int { let _ = Pair() { a: 1 }; 0 }\n")
            .expect_err("empty () struct lit");
    assert_eq!(empty_ta_lit[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let empty_ta_enum =
        parse_program("e5.lam", "enum Opt(T) { None }\nproc f() -> Int { let _ = Opt()::None; 0 }\n")
            .expect_err("empty () enum lit");
    assert_eq!(empty_ta_enum[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let slash_ta =
        parse_program("e6.lam", "struct Box(T) { v: T }\nproc f(x: Box(Buf / Buf)) -> Int { 0 }\n")
            .expect_err("flow slash inside type arg");
    assert_eq!(slash_ta[0].code, E_PARSE_UNEXPECTED_TOKEN);
    let arrow_ta =
        parse_program("e7.lam", "struct Box(T) { v: T }\nproc f(x: Box(Int -> Int)) -> Int { 0 }\n")
            .expect_err("curried arrow inside type arg");
    assert_eq!(arrow_ta[0].code, E_PARSE_CURRIED_FN);

    // Reserved built-in type parameter name:
    let res_tp = parse_program("res_tp.lam", "struct Wrap(Buf) { v: Buf }\n")
        .expect_err("reserved type parameter must fail");
    assert_eq!(res_tp[0].code, E_ADT_RESERVED_TYPE_NAME);

    // Kind-`*` type parameter applied to type args, built-in arity mismatches, undeclared `Ghost(Int)`:
    let hkt = parse_program("hkt.lam", "struct Bad(F) { x: F(Int) }\n")
        .expect_err("applied type parameter must fail");
    assert_eq!(hkt[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let list_arity = parse_program("list_arity.lam", "proc f(xs: List(Int, Bool)) -> Int { 0 }\n")
        .expect_err("List with 2 args must fail");
    assert_eq!(list_arity[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let buf_arity = parse_program("buf_arity.lam", "proc f(b: Buf(Int)) -> Int { 0 }\n")
        .expect_err("Buf with 1 arg must fail");
    assert_eq!(buf_arity[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let ghost_app = parse_program("ghost_app.lam", "proc f(g: Ghost(Int)) -> Int { 0 }\n")
        .expect_err("undeclared Ghost(Int) must fail with unknown type");
    assert_eq!(ghost_app[0].code, E_ADT_UNKNOWN_TYPE);

    // Generic struct literal missing type args & explicit pattern arity / type mismatches:
    let bare_lit = parse_program(
        "bare_lit.lam",
        "struct Pair(A, B) { first: A, second: B }\nproc f() -> Int { let _ = Pair { first: 1, second: 2 }; 0 }\n",
    )
    .expect_err("generic struct literal without type args must fail");
    assert_eq!(bare_lit[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let pat_arity = parse_program(
        "pat_arity.lam",
        "struct Pair(A, B) { first: A, second: B }\nproc f(p: Pair(Int, Int)) -> Int { let Pair(Int) { first, second } = p; first + second }\n",
    )
    .expect_err("explicit struct pattern with wrong arity must fail");
    assert_eq!(pat_arity[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let pat_mismatch = parse_program(
        "pat_mm.lam",
        "struct Pair(A, B) { first: A, second: B }\nproc f(p: Pair(Int, Bool)) -> Int { let Pair(Int, Int) { first, .. } = p; first }\n",
    )
    .expect_err("explicit struct pattern with mismatched type args must fail");
    assert_eq!(pat_mismatch[0].code, E_ADT_TYPE_MISMATCH);

    let match_arity = parse_program(
        "m_arity.lam",
        "enum Result(T, E) { Ok(T), Err(E) }\nproc f(r: Result(Int, Int)) -> Int { match r { Result(Int)::Ok(x) => x, _ => 0 } }\n",
    )
    .expect_err("explicit match pattern with wrong arity must fail");
    assert_eq!(match_arity[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let match_mismatch = parse_program(
        "m_mm.lam",
        "enum Result(T, E) { Ok(T), Err(E) }\nproc f(r: Result(Int, Bool)) -> Int { match r { Result(Int, Int)::Ok(x) => x, _ => 0 } }\n",
    )
    .expect_err("explicit match pattern with mismatched type args must fail");
    assert_eq!(match_mismatch[0].code, E_ADT_TYPE_MISMATCH);

    // Multi-file: unbound type param vs unimported ADT exported by sibling module:
    let mf_unbound_loader = InMemoryLoader::from_files([
        ("lib.lam".to_string(), "struct Exported { v: Int }\n".to_string()),
        (
            "main.lam".to_string(),
            "import \"lib.lam\" exposing (Exported);\nstruct Good(T) { a: T, b: U }\n".to_string(),
        ),
    ]);
    let mf_ub = compile_package("main.lam", &mf_unbound_loader, &CompileOptions::new(), None)
        .expect_err("multi-file unbound type param must fail");
    assert_eq!(mf_ub[0].code, E_ADT_UNBOUND_TYPE_PARAM);

    let mf_unimported_loader = InMemoryLoader::from_files([
        (
            "lib.lam".to_string(),
            "struct Exported { v: Int }\nproc id(x: Int) -> Int { x }\n".to_string(),
        ),
        (
            "main.lam".to_string(),
            "import \"lib.lam\" exposing (id);\nstruct Box(T) { a: T, b: Exported }\n".to_string(),
        ),
    ]);
    let mf_unimp = compile_package("main.lam", &mf_unimported_loader, &CompileOptions::new(), None)
        .expect_err("unimported ADT exported by sibling module must emit E-ADT-UNKNOWN-TYPE");
    assert_eq!(mf_unimp[0].code, E_ADT_UNKNOWN_TYPE);
    assert!(mf_unimp[0]
        .repair
        .iter()
        .any(|r| r.contains("import \"lib.lam\" exposing (Exported)")));
}

// ============================================================================
// NEG-02: Polymorphic Recursion Cycle (`E-ADT-RECURSIVE-TYPE`) &
//         Static Monomorphization Expansion Caps (`E-ADT-MONO-DEPTH`)
// ============================================================================

#[test]
fn spec_019_neg_02_polymorphic_recursion_and_mono_caps() {
    // Case A: Polymorphic recursion:
    let poly_rec = "\
struct Pair(A, B) { a: A, b: B }

enum Nest(T) {
  Leaf(T),
  Branch(Nest(Pair(T, T))),
}
";
    let rec_errs = parse_program("poly_rec.lam", poly_rec)
        .expect_err("polymorphic recursion must fail");
    assert_eq!(rec_errs[0].code, E_ADT_RECURSIVE_TYPE);
    assert!(
        rec_errs[0].violation.contains("Nest -> Nest"),
        "expected cycle chain `Nest -> Nest`, got: {}",
        rec_errs[0].violation
    );

    // Mutual and container generic recursion:
    let mutual_rec = "\
struct A(T) { b: B(T) }
struct B(T) { a: A(T) }
";
    let m_errs = parse_program("mutual_rec.lam", mutual_rec).expect_err("mutual generic cycle");
    assert_eq!(m_errs[0].code, E_ADT_RECURSIVE_TYPE);

    let list_rec = "struct Tree(T) { val: T, children: List(Tree(T)) }\n";
    let l_errs = parse_program("list_rec.lam", list_rec).expect_err("container generic cycle");
    assert_eq!(l_errs[0].code, E_ADT_RECURSIVE_TYPE);

    // Case B: Acyclic exponential doubling DAG (`MAX_MONO_LAYOUT_NODES = 4096`):
    let mono_blowup = "\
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
";
    let blow_errs =
        parse_program("mono_blowup.lam", mono_blowup).expect_err("exponential DAG must trip cap");
    assert_eq!(blow_errs[0].code, E_ADT_MONO_DEPTH);
    assert!(blow_errs[0].violation.contains("MAX_MONO_LAYOUT_NODES = 4096"));
    assert_eq!(
        (blow_errs[0].location.start_line, blow_errs[0].location.start_col),
        (15, 14)
    );

    // `MAX_MONO_DEPTH = 32` test (deeply nested concrete application `Box^35(Int)`):
    let mut nested_ty = "Int".to_string();
    for _ in 0..35 {
        nested_ty = format!("Box({nested_ty})");
    }
    let depth_src = format!("struct Box(T) {{ val: T }}\nproc deep(x: {nested_ty}) -> Int {{ 0 }}\n");
    let depth_errs =
        parse_program("deep_mono.lam", &depth_src).expect_err("depth > 32 must trip MAX_MONO_DEPTH");
    assert_eq!(depth_errs[0].code, E_ADT_MONO_DEPTH);
    assert!(depth_errs[0].violation.contains("MAX_MONO_DEPTH = 32"));

    // `MAX_MONO_INSTANCES = 1024` test (> 1024 distinct concrete `Pair(Si, Sj)` instantiations):
    let mut inst_src = String::from("struct Pair(A, B) { a: A, b: B }\n");
    for i in 0..33 {
        inst_src.push_str(&format!("struct S{i} {{ v: Int }}\n"));
    }
    inst_src.push_str("proc many(");
    let mut first = true;
    for i in 0..33 {
        for j in 0..33 {
            if !first {
                inst_src.push_str(", ");
            }
            first = false;
            inst_src.push_str(&format!("p_{i}_{j}: Pair(S{i}, S{j})"));
        }
    }
    inst_src.push_str(") -> Int { 0 }\n");
    let inst_errs = parse_program("many_mono.lam", &inst_src)
        .expect_err("> 1024 distinct instances must trip MAX_MONO_INSTANCES");
    assert_eq!(inst_errs[0].code, E_ADT_MONO_DEPTH);
    assert!(inst_errs[0].violation.contains("MAX_MONO_INSTANCES = 1024"));
}

// ============================================================================
// NEG-03: Per-Instantiation Linear Violations (`E-ADT-LINEAR-SHARED`,
//         `E-ADT-LINEAR-FIELD-DROP`), Nominal Generic Mismatch, Unit Lens,
//         and Type-Parameter Shadowing
// ============================================================================

#[test]
fn spec_019_neg_03_linear_shared_linear_drop_and_nominal_mismatch() {
    // Case A: Sharing linear generic instantiation & dropping linear sibling:
    let linear_bad = "\
struct Pair(A, B) { first: A, second: B }
struct SharedWrap(T) { val: !T }

proc bad_share(p: !Pair(Int, Buf), w: SharedWrap(Pair(Int, Buf))) -> Int {
  p.first
}

proc bad_drop(p: Pair(Int, Buf)) -> Int {
  p.first
}
";
    let errs_a =
        parse_program("linear_generic_bad.lam", linear_bad).expect_err("linear violations must fail");
    assert!(
        errs_a.iter().any(|d| d.code == E_ADT_LINEAR_SHARED
            && (d.location.start_line, d.location.start_col) == (4, 19)),
        "expected E-ADT-LINEAR-SHARED at 4:19, got: {errs_a:#?}"
    );
    assert!(
        errs_a.iter().any(|d| d.code == E_ADT_LINEAR_SHARED
            && (d.location.start_line, d.location.start_col) == (4, 39)
            && d.violation.contains("SharedWrap(Pair(Int, Buf))")),
        "expected E-ADT-LINEAR-SHARED at 4:39 for SharedWrap(Pair(Int, Buf)), got: {errs_a:#?}"
    );
    assert!(
        errs_a.iter().any(|d| d.code == E_ADT_LINEAR_FIELD_DROP
            && d.location.start_line == 9
            && d.violation.contains("Pair(Int, Buf)")),
        "expected E-ADT-LINEAR-FIELD-DROP at line 9, got: {errs_a:#?}"
    );

    // Case B: Nominal distinction on layout-identical generic instantiations + JSON output:
    let nominal_mm = "\
struct Pair(A, B) { first: A, second: B }
struct Meters  { raw: Int }
struct Seconds { raw: Int }

proc expect_sec(p: Pair(Seconds, Int)) -> Int { p.second }

proc bad_call(p: Pair(Meters, Int)) -> Int {
  expect_sec(p)
}
";
    let errs_b = parse_program("nominal_generic_mismatch.lam", nominal_mm)
        .expect_err("nominal mismatch on generic ADT must fail");
    assert_eq!(errs_b.len(), 1);
    assert_eq!(errs_b[0].code, E_ADT_TYPE_MISMATCH);
    assert!(errs_b[0].violation.contains("Pair(Seconds, Int)"));
    assert!(errs_b[0].violation.contains("Pair(Meters, Int)"));

    let rendered_json = render_diagnostics(&errs_b, DiagnosticFormat::JsonLines);
    assert!(rendered_json.contains("\"code\":\"E-ADT-TYPE-MISMATCH\""));
    assert!(rendered_json.contains("Pair(Seconds, Int)"));
    assert!(rendered_json.contains("Pair(Meters, Int)"));

    // Borrowing a unit-typed field on `Box(1)` via `~b.val` fails with `E-ADT-TYPE-MISMATCH`:
    let unit_lens_err = parse_program(
        "unit_lens.lam",
        "struct Box(T) { val: T }\nproc bad(b: Box(1) / Box(1)) -> 1 { ~b.val := () }\n",
    )
    .expect_err("borrowing unit field on Box(1) must fail");
    assert_eq!(unit_lens_err[0].code, E_ADT_TYPE_MISMATCH);

    // Type parameter lexically shadows top-level ADT of the same name (no false cycle or type error):
    let shadow_src = "\
struct Outer { x: Int }
struct Wrap(Outer) { val: Outer }

proc check_shadow(w: Wrap(Bool)) -> Int {
  if w.val { 1 } else { 0 }
}
";
    let (_, art_sh) = compile_source("shadow.lam", shadow_src, &CompileOptions::new(), None)
        .expect("type parameter shadowing top-level struct must verify");
    let (r_sh, _) = run_proc(
        &art_sh,
        "check_shadow",
        vec![RtVal::Bool(true)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("run");
    assert_eq!(r_sh, vec![RtVal::Int(1)]);
}

// ============================================================================
// NEG-04: Cross-Module Generic `extern proc` α-Equivalence Rejection &
//         Transitive Generic Import Rejection
// ============================================================================

#[test]
fn spec_019_neg_04_cross_module_generic_extern_mismatch() {
    let loader = InMemoryLoader::from_files([
        (
            "types.lam".to_string(),
            "enum Result(T, E) { Ok(T), Err(E) }\n".to_string(),
        ),
        (
            "a.lam".to_string(),
            "import \"types.lam\" exposing (Result);\nstruct Meters { v: Int }\nextern proc parse_val(s: !Bytes) -> Result(Meters, Int);\n".to_string(),
        ),
        (
            "b.lam".to_string(),
            "import \"types.lam\" exposing (Result);\nimport \"a.lam\" exposing (Meters);\nstruct Seconds { v: Int }\nextern proc parse_val(s: !Bytes) -> Result(Seconds, Int);\n".to_string(),
        ),
    ]);

    let errs = compile_package("b.lam", &loader, &CompileOptions::new(), None)
        .expect_err("nominal mismatch on cross-module generic extern proc must fail");
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].code, E_IMPORT_EXTERN_MISMATCH);
    assert!(
        errs[0]
            .violation
            .contains("expected return type `types__Result(a__Meters, Int)`, found `types__Result(Seconds, Int)`"),
        "unexpected violation: {}",
        errs[0].violation
    );

    // Transitive re-export of generic ADT must be rejected (`E-IMPORT-UNKNOWN-SYMBOL`):
    let trans_loader = InMemoryLoader::from_files([
        (
            "base.lam".to_string(),
            "enum Option(T) { None, Some(T) }\n".to_string(),
        ),
        (
            "mid.lam".to_string(),
            "import \"base.lam\" exposing (Option);\nproc mk() -> Option(Int) { Option(Int)::None }\n".to_string(),
        ),
        (
            "top.lam".to_string(),
            "import \"mid.lam\" exposing (Option);\nproc use_opt() -> Option(Int) { Option(Int)::None }\n".to_string(),
        ),
    ]);
    let trans_errs = compile_package("top.lam", &trans_loader, &CompileOptions::new(), None)
        .expect_err("transitive import of generic ADT must fail");
    assert_eq!(trans_errs[0].code, E_IMPORT_UNKNOWN_SYMBOL);
    assert!(trans_errs[0]
        .repair
        .iter()
        .any(|r| r.contains("import \"base.lam\" exposing (Option)")));
}
