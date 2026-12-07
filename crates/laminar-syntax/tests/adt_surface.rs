//! Comprehensive unit, diagnostic, and end-to-end verification/execution tests
//! for Stage-1 surface `struct`/`enum` ADTs and exhaustive `match` lowering
//! (`specs/015-surface-adts.md`, Card `C-044`).

use laminar_lpvm::{val_matches_type, RtVal};
use laminar_pipeline::{
    port_present, render_diagnostics, run_proc, CompileOptions, DiagnosticFormat, ReactorSim,
    DEFAULT_STEP_BUDGET,
};
use laminar_reactor::Tag;
use laminar_syntax::{
    compile_package, compile_source, format_lpvm_module, lex, parse_program,
    verified_summary_counts, InMemoryLoader, Keyword, TokenKind, E_ADT_ARITY_MISMATCH,
    E_ADT_DUPLICATE_FIELD, E_ADT_DUPLICATE_VARIANT, E_ADT_EMPTY_ENUM, E_ADT_FIELD_MISMATCH,
    E_ADT_LINEAR_FIELD_DROP, E_ADT_LINEAR_SHARED, E_ADT_NONEXHAUSTIVE_MATCH, E_ADT_RECURSIVE_TYPE,
    E_ADT_REDUNDANT_ARM, E_ADT_RESERVED_TYPE_NAME, E_ADT_TYPE_ARITY_MISMATCH, E_ADT_TYPE_MISMATCH,
    E_ADT_UNKNOWN_FIELD, E_ADT_UNKNOWN_TYPE, E_ADT_UNKNOWN_VARIANT, E_IMPORT_COLLISION,
    E_IMPORT_EXTERN_MISMATCH, E_IMPORT_UNKNOWN_SYMBOL, E_PARSE_MISSING_TILDE,
    E_PARSE_UNEXPECTED_TOKEN,
};

// ============================================================================
// POS-01: Linear `struct Frame` with In-Place Borrow Lens, Partial `..` Borrow,
//         and `freeze_buf` Sealing
// ============================================================================

const SPEC_015_POS_01: &str = "\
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
";

#[test]
fn spec_015_pos_01_linear_struct_frame_verifies_and_executes_zero_leaks() {
    let (parsed, artifact) =
        compile_source("frame_adt.lam", SPEC_015_POS_01, &CompileOptions::new(), None)
            .expect("POS-01 frame_adt.lam must compile and verify");

    assert_eq!(verified_summary_counts(&parsed, &artifact), (3, 0));

    let (outs, trace) = run_proc(
        &artifact,
        "roundtrip_frame",
        vec![RtVal::Int(99)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("roundtrip_frame(99) must execute cleanly");

    assert_eq!(outs, vec![RtVal::Int(83)]);
    assert!(trace.live_bufs.is_empty());
}

// ============================================================================
// POS-02: Multi-Variant `enum WireMsg` (Unit, Tuple, Named-Field) with
//         Exhaustive Owned & Borrowed `match` (`T02`, `T05`)
// ============================================================================

const SPEC_015_POS_02: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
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

proc exercise_wire_msg(kind: Int) -> Int {
  if kind == 0 {
    let m = WireMsg::Ping;
    let t = tag_and_measure(~m);
    t + consume_msg(m)
  } else if kind == 1 {
    let b = alloc_buf(10);
    let m = WireMsg::Data(5, b);
    let t = tag_and_measure(~m);
    t + consume_msg(m)
  } else {
    let m = WireMsg::Fault { code: 400, reason: b\"BAD\" };
    let t = tag_and_measure(~m);
    t + consume_msg(m)
  }
}
";

#[test]
fn spec_015_pos_02_wire_msg_owned_and_borrowed_match_verifies_and_executes() {
    let (_, artifact) =
        compile_source("wire_msg.lam", SPEC_015_POS_02, &CompileOptions::new(), None)
            .expect("POS-02 wire_msg.lam must compile and verify");

    let lpvm_text = format_lpvm_module(&artifact.lpvm);
    assert!(
        lpvm_text.contains("inspect_tag("),
        "enum match must lower to T05 capability-threading inspect_tag:\n{lpvm_text}"
    );
    assert!(
        lpvm_text.contains("switch_cmp =="),
        "enum match must lower to T02 complementary switch_cmp ==:\n{lpvm_text}"
    );
    assert!(lpvm_text.contains("unpack_inl("));
    assert!(lpvm_text.contains("unpack_inr("));

    // Ping: tag_and_measure -> 0, consume_msg -> 0 => 0
    let (outs0, trace0) = run_proc(
        &artifact,
        "exercise_wire_msg",
        vec![RtVal::Int(0)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("Ping case must execute");
    assert_eq!(outs0, vec![RtVal::Int(0)]);
    assert!(trace0.live_bufs.is_empty());

    // Data(5, [10]): append_int(5) => [10, 5], len = 2; consume => 5 + (10 + 5) = 20; total = 22
    let (outs1, trace1) = run_proc(
        &artifact,
        "exercise_wire_msg",
        vec![RtVal::Int(1)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("Data case must execute");
    assert_eq!(outs1, vec![RtVal::Int(22)]);
    assert!(trace1.live_bufs.is_empty());

    // Fault { code: 400, reason: b"BAD" }: tag_and_measure -> 400, consume -> 403 => 803
    let (outs2, trace2) = run_proc(
        &artifact,
        "exercise_wire_msg",
        vec![RtVal::Int(2)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("Fault case must execute");
    assert_eq!(outs2, vec![RtVal::Int(803)]);
    assert!(trace2.live_bufs.is_empty());
}

// ============================================================================
// POS-03: Multi-File ADT Package (`proto.lam` -> `router.lam`) with `Reactor⁰`
//         `state`, `OutLin`, and `OutShare`
// ============================================================================

const SPEC_015_POS_03_PROTO: &str = "\
struct Header {
  version: Int,
  tag: !Bytes,
}

enum RouteCmd {
  Forward(Header, Buf),
  DropNotice(Int),
}

proc default_header() -> Header {
  Header { version: 1, tag: b\"INIT\" }
}
";

const SPEC_015_POS_03_ROUTER: &str = "\
import \"proto.lam\" exposing (Header, RouteCmd, default_header);

reactor PacketRouter {
  state  last_hdr : Header = Header { version: 1, tag: b\"INIT\" };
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
";

#[test]
fn spec_015_pos_03_multifile_adt_reactor_verifies_and_steps() {
    let loader = InMemoryLoader::from_files([
        ("proto.lam", SPEC_015_POS_03_PROTO),
        ("router.lam", SPEC_015_POS_03_ROUTER),
    ]);

    let (parsed, artifact) = compile_package("router.lam", &loader, &CompileOptions::new(), None)
        .expect("POS-03 proto.lam -> router.lam must compile and verify");

    let expected_init = RtVal::Pair(
        Box::new(RtVal::Int(1)),
        Box::new(RtVal::shared_bytes(vec![73, 78, 73, 84])),
    );
    assert_eq!(
        parsed.state_init_by_reactor.get("PacketRouter"),
        Some(&expected_init)
    );

    let init_states = parsed.initial_states_for(&artifact);
    assert_eq!(init_states, vec![expected_init.clone()]);

    // Step `ReactorSim` with `RouteCmd::DropNotice(404)` (Inr(404)):
    let mut sim = ReactorSim::new(&artifact, init_states, DEFAULT_STEP_BUDGET)
        .expect("ReactorSim initialization must succeed");
    let drop_cmd = RtVal::Inr(Some(Box::new(RtVal::Int(404))));
    let out1 = sim
        .step_tag(Tag::new(0, 0), vec![port_present(drop_cmd)])
        .expect("DropNotice tag step must succeed");
    assert!(out1.exec_trace.live_bufs.is_empty());
    // Root outputs are ordered deterministically by port name: `audit` (index 0), `fwd` (index 1).
    let expected_audit = RtVal::Pair(
        Box::new(RtVal::Int(404)),
        Box::new(RtVal::shared_bytes(vec![73, 78, 73, 84])),
    );
    assert_eq!(out1.root_outputs[0], port_present(expected_audit));
    assert_eq!(out1.root_outputs[1], RtVal::Inl(None));
    // `last_hdr` remains unchanged at initial Header:
    assert_eq!(sim.state(), &[expected_init]);

    // Step `ReactorSim` with `RouteCmd::Forward(Header { version: 2, tag: b"GO" }, Buf)`:
    let fwd_hdr = RtVal::Pair(
        Box::new(RtVal::Int(2)),
        Box::new(RtVal::shared_bytes(vec![71, 79])),
    );
    let buf_val = RtVal::Buf {
        id: 1,
        data: vec![42],
    };
    let fwd_cmd = RtVal::Inl(Some(Box::new(RtVal::Pair(
        Box::new(fwd_hdr.clone()),
        Box::new(buf_val.clone()),
    ))));
    let out2 = sim
        .step_tag(Tag::new(1, 0), vec![port_present(fwd_cmd)])
        .expect("Forward tag step must succeed");
    assert_eq!(out2.root_outputs[0], port_present(fwd_hdr.clone()));
    assert_eq!(out2.root_outputs[1], port_present(buf_val));
    assert_eq!(sim.state(), &[fwd_hdr]);
}

// ============================================================================
// POS-04: Unit `struct`, Zero-Overhead Newtypes, Single-Variant `enum`, and
//         Unrestricted `!`-Sharing Peeling
// ============================================================================

const SPEC_015_POS_04: &str = "\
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

proc driver() -> Int {
  let m = Marker {};
  let s = SeqNo { raw: 10 };
  let w = SingleWrap::Only(20);
  let h = !Header { ver: 30, tag: b\"OK\" };
  unwrap_all(m, s, w, h)
}
";

#[test]
fn spec_015_pos_04_unit_newtype_single_variant_and_shared_peeling() {
    let (_, artifact) =
        compile_source("newtypes.lam", SPEC_015_POS_04, &CompileOptions::new(), None)
            .expect("POS-04 newtypes.lam must compile and verify");

    // `Marker` erases to 0 LPVM parameters (`unwrap_all` takes only `s`, `w`, `h`):
    let unwrap_proc = artifact
        .lpvm
        .procs
        .iter()
        .find(|p| p.name == "unwrap_all")
        .expect("unwrap_all proc present");
    assert_eq!(
        unwrap_proc.inputs.len(),
        3,
        "unit struct `Marker` must erase to 0 LPVM parameters"
    );

    // Single-variant enum `SingleWrap` must emit zero `inspect_tag`:
    let lpvm_text = format_lpvm_module(&artifact.lpvm);
    assert!(
        !lpvm_text.contains("inspect_tag"),
        "single-variant enum must emit zero inspect_tag:\n{lpvm_text}"
    );

    let (outs, trace) = run_proc(&artifact, "driver", vec![], DEFAULT_STEP_BUDGET)
        .expect("driver() must execute cleanly");
    assert_eq!(outs, vec![RtVal::Int(60)]);
    assert!(trace.live_bufs.is_empty());
}

// ============================================================================
// NEG-01: Non-Exhaustive & Redundant `match` Arms
// ============================================================================

#[test]
fn spec_015_neg_01_nonexhaustive_and_redundant_match_arms() {
    // Case A: Missing variant (`WireMsg::Fault`):
    let bad_match = "\
enum WireMsg { Ping, Data(Int, Buf), Fault { code: Int, reason: !Bytes } }
extern proc checksum_and_free(b: Buf) -> Int;

proc bad_consume(m: WireMsg) -> Int {
  match m {
    WireMsg::Ping => 0,
    WireMsg::Data(seq, b) => seq + checksum_and_free(b),
  }
}
";
    let err_a = parse_program("bad_match.lam", bad_match)
        .expect_err("non-exhaustive match must fail");
    assert_eq!(err_a[0].code, E_ADT_NONEXHAUSTIVE_MATCH);
    assert!(err_a[0].violation.contains("WireMsg::Fault"));
    assert!(err_a[0]
        .repair
        .iter()
        .any(|r| r.contains("WireMsg::Fault { code, reason } => ...")));

    // Case B: Arm after `_` wildcard:
    let dup_match = "\
enum Color { Red, Green, Blue }

proc score(c: Color) -> Int {
  match c {
    Color::Red => 1,
    _ => 0,
    Color::Blue => 2,
  }
}
";
    let err_b = parse_program("dup_match.lam", dup_match)
        .expect_err("arm after wildcard must fail");
    assert_eq!(err_b[0].code, E_ADT_REDUNDANT_ARM);
    assert!(err_b[0].violation.contains("Color::Blue"));

    // Case C: Duplicate explicit variant arm:
    let dup_var = "\
enum Color { Red, Green, Blue }
proc f(c: Color) -> Int {
  match c {
    Color::Red => 1,
    Color::Red => 2,
    Color::Green => 3,
    Color::Blue => 4,
  }
}
";
    let err_c = parse_program("dup_var.lam", dup_var).expect_err("duplicate arm must fail");
    assert_eq!(err_c[0].code, E_ADT_REDUNDANT_ARM);

    // Case D: Redundant trailing `_` after all variants already covered:
    let redundant_wc = "\
enum Bit { Zero, One }
proc f(b: Bit) -> Int {
  match b {
    Bit::Zero => 0,
    Bit::One => 1,
    _ => 2,
  }
}
";
    let err_d =
        parse_program("red_wc.lam", redundant_wc).expect_err("redundant wildcard must fail");
    assert_eq!(err_d[0].code, E_ADT_REDUNDANT_ARM);
}

// ============================================================================
// NEG-02: Linear ADT Field Drop & Illegal `!`-Sharing
// ============================================================================

#[test]
fn spec_015_neg_02_linear_field_drop_and_linear_shared() {
    // Case A1: Owned `.field` dropping linear sibling `body: Buf`:
    let drop_field = "\
struct Frame { magic: Int, body: Buf }

proc leak_body(f: Frame) -> Int {
  f.magic
}
";
    let err_a1 =
        parse_program("drop_field.lam", drop_field).expect_err("owned .magic must reject");
    assert_eq!(err_a1[0].code, E_ADT_LINEAR_FIELD_DROP);
    assert!(err_a1[0].violation.contains("body: Buf"));

    // Case A2: Owned `let Frame { magic, .. } = f` dropping linear `body`:
    let drop_rest = "\
struct Frame { magic: Int, body: Buf }
proc leak_rest(f: Frame) -> Int {
  let Frame { magic, .. } = f;
  magic
}
";
    let err_a2 =
        parse_program("drop_rest.lam", drop_rest).expect_err("owned .. dropping Buf must reject");
    assert_eq!(err_a2[0].code, E_ADT_LINEAR_FIELD_DROP);

    // Case A3: Owned `let Frame { magic, body: _ } = f`:
    let drop_us = "\
struct Frame { magic: Int, body: Buf }
proc leak_us(f: Frame) -> Int {
  let Frame { magic, body: _ } = f;
  magic
}
";
    let err_a3 =
        parse_program("drop_us.lam", drop_us).expect_err("owned body: _ must reject");
    assert_eq!(err_a3[0].code, E_ADT_LINEAR_FIELD_DROP);

    // Case A4: Owned `match` wildcard `_` dropping linear enum variant:
    let drop_match_wc = "\
enum Msg { Ping, Payload(Buf) }
proc bad(m: Msg) -> Int {
  match m {
    Msg::Ping => 0,
    _ => 1,
  }
}
";
    let err_a4 = parse_program("drop_match_wc.lam", drop_match_wc)
        .expect_err("owned match _ over linear variant must reject");
    assert_eq!(err_a4[0].code, E_ADT_LINEAR_FIELD_DROP);

    // Case A5: Owned `match` tuple wildcard `Msg::Payload(_)`:
    let drop_tuple_wc = "\
enum Msg { Ping, Payload(Buf) }
proc bad(m: Msg) -> Int {
  match m {
    Msg::Ping => 0,
    Msg::Payload(_) => 1,
  }
}
";
    let err_a5 = parse_program("drop_tuple_wc.lam", drop_tuple_wc)
        .expect_err("owned tuple payload _ must reject");
    assert_eq!(err_a5[0].code, E_ADT_LINEAR_FIELD_DROP);

    // Case B1: Type-level `!Frame` on linear struct:
    let share_linear_ty = "\
struct Frame { magic: Int, body: Buf }

proc bad_share(f: !Frame) -> Int {
  f.magic
}
";
    let err_b1 =
        parse_program("share_linear.lam", share_linear_ty).expect_err("!Frame must reject");
    assert_eq!(err_b1[0].code, E_ADT_LINEAR_SHARED);
    assert!(err_b1[0].violation.contains("Frame"));
    assert!(err_b1[0].violation.contains("body: Buf"));

    // Case B2: Expression-level `!Frame { ... }` on linear struct:
    let share_linear_expr = "\
extern proc alloc_buf(seed: Int) -> Buf;
struct Frame { magic: Int, body: Buf }

proc bad_expr() -> Int {
  let b = alloc_buf(1);
  let f = !Frame { magic: 1, body: b };
  1
}
";
    let err_b2 = parse_program("share_expr.lam", share_linear_expr)
        .expect_err("!Frame { ... } must reject");
    assert_eq!(err_b2[0].code, E_ADT_LINEAR_SHARED);

    // Case B3: Linear enum `!WireMsg`:
    let share_linear_enum = "\
enum WireMsg { Ping, Data(Buf) }
proc bad(m: !WireMsg) -> Int { 0 }
";
    let err_b3 = parse_program("share_enum.lam", share_linear_enum)
        .expect_err("!WireMsg must reject");
    assert_eq!(err_b3[0].code, E_ADT_LINEAR_SHARED);
}

// ============================================================================
// NEG-03: Recursive Unboxed ADT Cycle, Unknown Field & Tuple Arity Mismatch
// ============================================================================

#[test]
fn spec_015_neg_03_recursive_adt_unknown_field_and_arity_mismatch() {
    // Case A1: Mutual recursive ADT cycle (`Node -> Link -> Node`) at line 2 col 23:
    let rec_adt = "\
struct Node { val: Int, next: Link }
enum Link { End, Cons(Node) }
";
    let err_a1 = parse_program("rec_adt.lam", rec_adt).expect_err("mutual cycle must reject");
    assert_eq!(err_a1[0].code, E_ADT_RECURSIVE_TYPE);
    assert_eq!(err_a1[0].location.start_line, 2);
    assert_eq!(err_a1[0].location.start_col, 23);
    assert!(err_a1[0].violation.contains("Node -> Link -> Node"));

    // Case A2: Direct self-cycle:
    let direct_rec = "struct Loop { next: Loop }\n";
    let err_a2 = parse_program("direct_rec.lam", direct_rec).expect_err("direct cycle must reject");
    assert_eq!(err_a2[0].code, E_ADT_RECURSIVE_TYPE);
    assert!(err_a2[0].violation.contains("Loop -> Loop"));

    // Case A3: Container cycle through `List(Tree)`:
    let list_rec = "struct Tree { kids: List(Tree) }\n";
    let err_a3 =
        parse_program("list_rec.lam", list_rec).expect_err("List(Tree) cycle must reject");
    assert_eq!(err_a3[0].code, E_ADT_RECURSIVE_TYPE);
    assert!(err_a3[0].violation.contains("Tree -> Tree"));

    // Case B: Unknown field + tuple-variant arity mismatch sorted deterministically:
    let bad_access = "\
struct Point { x: Int, y: Int }
enum PairMsg { Two(Int, Int) }

proc wrong(p: Point, m: PairMsg) -> Int {
  let a = p.z;
  match m {
    PairMsg::Two(only_one) => a + only_one,
  }
}
";
    let errs_b =
        parse_program("bad_access.lam", bad_access).expect_err("bad_access.lam must fail");
    assert_eq!(errs_b.len(), 2);
    assert_eq!(errs_b[0].code, E_ADT_UNKNOWN_FIELD);
    assert_eq!(errs_b[0].location.start_line, 5);
    assert!(errs_b[0].violation.contains("`z`"));
    assert_eq!(errs_b[1].code, E_ADT_ARITY_MISMATCH);
    assert_eq!(errs_b[1].location.start_line, 7);
    assert!(errs_b[1].violation.contains("declares 2 payload field(s), but pattern binds 1"));
}

// ============================================================================
// NEG-04: Module Visibility Violation & Nominal Struct Distinction (JSON)
// ============================================================================

#[test]
fn spec_015_neg_04_transitive_import_rejection_and_nominal_struct_mismatch() {
    // Case A: Transitive non-re-export of imported `struct Header`:
    let loader = InMemoryLoader::from_files([
        ("base.lam", "struct Header { ver: Int }\n"),
        (
            "mid.lam",
            "import \"base.lam\" exposing (Header);\nproc get_ver(h: Header) -> Int { h.ver }\n",
        ),
        (
            "app.lam",
            "import \"mid.lam\" exposing (Header, get_ver);\nproc main_v(h: Header) -> Int { get_ver(h) }\n",
        ),
    ]);
    let err_a = compile_package("app.lam", &loader, &CompileOptions::new(), None)
        .expect_err("transitive struct re-export must fail");
    assert_eq!(err_a[0].code, E_IMPORT_UNKNOWN_SYMBOL);
    assert!(err_a[0]
        .violation
        .contains("not defined in `mid.lam`'s own top-level declarations"));
    assert!(err_a[0]
        .repair
        .iter()
        .any(|r| r.contains("import \"base.lam\" exposing (Header);")));

    // Case B: Nominal distinction between layout-identical `Meters` and `Seconds` (JSONL):
    let units = "\
struct Meters  { val: Int }
struct Seconds { val: Int }

proc wait(t: Seconds) -> Int { t.val }

proc bad_call(d: Meters) -> Int {
  wait(d)
}
";
    let err_b = parse_program("units.lam", units)
        .expect_err("layout-identical nominal structs must not alias");
    assert_eq!(err_b[0].code, E_ADT_TYPE_MISMATCH);
    assert!(err_b[0].violation.contains("`Seconds`"));
    assert!(err_b[0].violation.contains("`Meters`"));

    let jsonl = render_diagnostics(&err_b, DiagnosticFormat::JsonLines);
    assert!(jsonl.contains("\"code\":\"E-ADT-TYPE-MISMATCH\""));
    assert!(jsonl.contains("\"file\":\"units.lam\""));
}

// ============================================================================
// Full Coverage of All 15 `E-ADT-*` Diagnostic Codes
// ============================================================================

#[test]
fn spec_015_all_remaining_adt_diagnostic_codes() {
    // 1. E-ADT-RESERVED-TYPE-NAME:
    for bad in [
        "struct Buf { x: Int }\n",
        "enum List { Nil }\n",
        "struct Fn { x: Int }\n",
    ] {
        let e = parse_program("res.lam", bad).expect_err("reserved type name must fail");
        assert_eq!(e[0].code, E_ADT_RESERVED_TYPE_NAME);
    }

    // 2. E-ADT-EMPTY-ENUM:
    let e_empty = parse_program("empty.lam", "enum Empty {}\n")
        .expect_err("empty enum must fail");
    assert_eq!(e_empty[0].code, E_ADT_EMPTY_ENUM);

    // 3. E-ADT-DUPLICATE-FIELD (struct decl, enum variant decl, struct lit, pattern):
    let e_df1 = parse_program("df1.lam", "struct S { x: Int, x: Bool }\n")
        .expect_err("dup field in struct decl");
    assert_eq!(e_df1[0].code, E_ADT_DUPLICATE_FIELD);

    let e_df2 = parse_program("df2.lam", "enum E { V { a: Int, a: Int } }\n")
        .expect_err("dup field in struct variant decl");
    assert_eq!(e_df2[0].code, E_ADT_DUPLICATE_FIELD);

    let e_df3 = parse_program(
        "df3.lam",
        "struct S { a: Int, b: Int }\nproc f() -> S { S { a: 1, a: 2, b: 3 } }\n",
    )
    .expect_err("dup field in struct literal");
    assert_eq!(e_df3[0].code, E_ADT_DUPLICATE_FIELD);

    let e_df4 = parse_program(
        "df4.lam",
        "struct S { a: Int, b: Int }\nproc f(s: S) -> Int { let S { a: x, a: y, b } = s; x + y + b }\n",
    )
    .expect_err("dup field in struct pattern");
    assert_eq!(e_df4[0].code, E_ADT_DUPLICATE_FIELD);

    // 4. E-ADT-DUPLICATE-VARIANT:
    let e_dv = parse_program("dv.lam", "enum E { A, B, A }\n")
        .expect_err("dup variant in enum decl");
    assert_eq!(e_dv[0].code, E_ADT_DUPLICATE_VARIANT);

    // 5. E-ADT-UNKNOWN-TYPE (unknown name, parameterized ADT, bare List, wrong kind):
    let e_ut1 = parse_program("ut1.lam", "proc f(x: Ghost) -> Int { 0 }\n")
        .expect_err("unknown type");
    assert_eq!(e_ut1[0].code, E_ADT_UNKNOWN_TYPE);

    let e_ut2 = parse_program(
        "ut2.lam",
        "struct Pair { a: Int }\nproc f(p: Pair(Int)) -> Int { 0 }\n",
    )
    .expect_err("type arguments on 0-parameter struct must fail with arity mismatch");
    assert_eq!(e_ut2[0].code, E_ADT_TYPE_ARITY_MISMATCH);

    let e_ut3 = parse_program("ut3.lam", "proc f(xs: List) -> Int { 0 }\n")
        .expect_err("bare List must fail");
    assert_eq!(e_ut3[0].code, E_ADT_UNKNOWN_TYPE);

    let e_ut4 = parse_program(
        "ut4.lam",
        "struct S { x: Int }\nproc f() -> Int { let _ = S::A; 0 }\n",
    )
    .expect_err("struct used as enum must fail");
    assert_eq!(e_ut4[0].code, E_ADT_UNKNOWN_TYPE);

    // 6. E-ADT-UNKNOWN-VARIANT (constructor and match):
    let e_uv1 = parse_program(
        "uv1.lam",
        "enum Color { Red, Blue }\nproc f() -> Color { Color::Green }\n",
    )
    .expect_err("unknown variant constructor");
    assert_eq!(e_uv1[0].code, E_ADT_UNKNOWN_VARIANT);

    let e_uv2 = parse_program(
        "uv2.lam",
        "enum Color { Red, Blue }\nproc f(c: Color) -> Int { match c { Color::Red => 1, Color::Green => 2 } }\n",
    )
    .expect_err("unknown variant in match");
    assert!(e_uv2.iter().any(|d| d.code == E_ADT_UNKNOWN_VARIANT));

    // 7. E-ADT-FIELD-MISMATCH (missing field in lit, missing field in pat without .., payload form mismatch):
    let e_fm1 = parse_program(
        "fm1.lam",
        "struct Pt { x: Int, y: Int }\nproc f() -> Pt { Pt { x: 1 } }\n",
    )
    .expect_err("missing field in literal");
    assert_eq!(e_fm1[0].code, E_ADT_FIELD_MISMATCH);

    let e_fm2 = parse_program(
        "fm2.lam",
        "struct Pt { x: Int, y: Int }\nproc f(p: Pt) -> Int { let Pt { x } = p; x }\n",
    )
    .expect_err("missing field in pattern without ..");
    assert_eq!(e_fm2[0].code, E_ADT_FIELD_MISMATCH);

    let e_fm3 = parse_program(
        "fm3.lam",
        "enum E { A, B(Int), C { v: Int } }\nproc f() -> E { E::A(1) }\n",
    )
    .expect_err("unit variant constructed with tuple args");
    assert_eq!(e_fm3[0].code, E_ADT_FIELD_MISMATCH);

    let e_fm4 = parse_program(
        "fm4.lam",
        "enum E { C { v: Int } }\nproc f(e: E) -> Int { match e { E::C(x) => x } }\n",
    )
    .expect_err("struct variant matched with tuple pattern");
    assert_eq!(e_fm4[0].code, E_ADT_FIELD_MISMATCH);

    // 8. E-ADT-ARITY-MISMATCH in constructor:
    let e_am = parse_program(
        "am.lam",
        "enum E { Pair(Int, Int) }\nproc f() -> E { E::Pair(1) }\n",
    )
    .expect_err("tuple variant constructor arity mismatch");
    assert_eq!(e_am[0].code, E_ADT_ARITY_MISMATCH);

    // 9. E-ADT-TYPE-MISMATCH variants:
    //   9a. `.field` on non-struct:
    let e_tm1 = parse_program("tm1.lam", "proc f(x: Int) -> Int { x.foo }\n")
        .expect_err(".field on Int");
    assert_eq!(e_tm1[0].code, E_ADT_TYPE_MISMATCH);

    //   9b. `~u.unit_field` (unit-typed field lens boundary):
    let e_tm2 = parse_program(
        "tm2.lam",
        "struct S { u: 1, x: Int }\nproc f(s: S / S) -> 1 { let _ = ~s.u := (); () }\n",
    )
    .expect_err("~s.u on unit field");
    assert_eq!(e_tm2[0].code, E_ADT_TYPE_MISMATCH);

    //   9c. `match` on non-enum:
    let e_tm3 = parse_program("tm3.lam", "proc f(x: Int) -> Int { match x { _ => 0 } }\n")
        .expect_err("match on Int");
    assert_eq!(e_tm3[0].code, E_ADT_TYPE_MISMATCH);

    //   9d. Wrong enum in `match` arm:
    let e_tm4 = parse_program(
        "tm4.lam",
        "enum A { X }\nenum B { Y }\nproc f(a: A) -> Int { match a { B::Y => 1 } }\n",
    )
    .expect_err("wrong enum in match arm");
    assert!(e_tm4.iter().any(|d| d.code == E_ADT_TYPE_MISMATCH));

    //   9e. Type-changing field assignment `~s.x := true`:
    let e_tm5 = parse_program(
        "tm5.lam",
        "struct Pt { x: Int, y: Int }\nproc f(p: Pt / Pt) -> Int { ~p.x := true }\n",
    )
    .expect_err("type-changing field assignment");
    assert_eq!(e_tm5[0].code, E_ADT_TYPE_MISMATCH);

    //   9f. Mismatched `match` arm return types:
    let e_tm6 = parse_program(
        "tm6.lam",
        "enum B { T, F }\nproc f(b: B) -> Int { match b { B::T => 1, B::F => true } }\n",
    )
    .expect_err("mismatched match arm return types");
    assert_eq!(e_tm6[0].code, E_ADT_TYPE_MISMATCH);
}

// ============================================================================
// Grammar Disambiguation, Chained Field Lenses, Single-Field Borrow,
// Evaluation Order, Unit-Erased Enum State Inits, and Multi-File Isolation
// ============================================================================

#[test]
fn spec_015_lexer_parser_disambiguation_and_syntax_guards() {
    // Lexer tokens: `struct`, `enum`, `match`, `::`, `..`:
    let toks = lex("tok.lam", "struct enum match :: .. := : .").expect("must lex");
    let kinds: Vec<TokenKind> = toks.into_iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::Kw(Keyword::Struct),
            TokenKind::Kw(Keyword::Enum),
            TokenKind::Kw(Keyword::Match),
            TokenKind::ColonColon,
            TokenKind::DotDot,
            TokenKind::ColonEq,
            TokenKind::Colon,
            TokenKind::Dot,
            TokenKind::Eof,
        ]
    );

    // Missing `~` guard preserved on `s.field := 42`:
    let missing_tilde = "\
struct Pt { x: Int, y: Int }
proc bad(p: Pt / Pt) -> Int {
  p.x := 42
}
";
    let e_mt =
        parse_program("mt.lam", missing_tilde).expect_err("p.x := 42 must trigger missing tilde");
    assert_eq!(e_mt[0].code, E_PARSE_MISSING_TILDE);
    assert!(e_mt[0].repair.iter().any(|r| r.contains("~p.x := 42")));

    // Contract clause before `struct` rejected with `E-PARSE-UNEXPECTED-TOKEN`:
    let bad_contract = "requires 0 <= x\nstruct S { x: Int }\n";
    let e_c = parse_program("bc.lam", bad_contract).expect_err("requires before struct must fail");
    assert_eq!(e_c[0].code, E_PARSE_UNEXPECTED_TOKEN);

    // Flow slash inside struct field rejected at parse time:
    let bad_slash = "struct Bad { b: Buf / Buf }\n";
    let e_s = parse_program("bs.lam", bad_slash).expect_err("flow slash in struct field");
    assert_eq!(e_s[0].code, E_PARSE_UNEXPECTED_TOKEN);

    // `allow_struct_lit = false` disambiguation in `if`, `match`, and parenthesized `match (Wrap { ... })`:
    let disambig = "\
struct Wrap { x: Int }
enum Flag { On, Off }

proc test_headers(flag: Bool, e: Flag) -> Int {
  let a = if flag { 10 } else { 20 };
  let b = match e {
    Flag::On => 1,
    Flag::Off => 2,
  };
  let c = match Flag::On {
    Flag::On => 3,
    Flag::Off => 4,
  };
  let w = Wrap { x: a + b + c };
  w.x
}
";
    let (_, artifact) = compile_source("disambig.lam", disambig, &CompileOptions::new(), None)
        .expect("allow_struct_lit disambiguation must verify");
    let (outs, _) = run_proc(
        &artifact,
        "test_headers",
        vec![RtVal::Bool(true), RtVal::Inr(None)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("test_headers must run");
    // flag=true -> a=10, e=Off -> b=2, Flag::On -> c=3 => 15
    assert_eq!(outs, vec![RtVal::Int(15)]);
}

#[test]
fn spec_015_chained_field_lenses_single_field_borrow_and_eval_order() {
    // Chained nested field lenses `~pkt.header.ver := ...`, single-field variable
    // and compound-lens borrow destructuring, and left-to-right out-of-order field init:
    let src = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

struct Inner { a: Int, b: Int }
struct Outer { tag: Int, inner: Inner }
struct WrapBuf { buf: Buf }
struct Holder { id: Int, wrap: WrapBuf }

proc mutate_nested(o: Outer / Outer) -> Int {
  let _ = ~o.inner.a := 100;
  let _ = ~o.inner.b := 23;
  let Outer { tag, inner } = ~o;
  let Inner { a, b } = ~inner;
  tag + a + b
}

proc borrow_single_var(w: WrapBuf / WrapBuf, x: Int) -> 1 {
  let WrapBuf { buf } = ~w;
  append_int(~buf, x)
}

proc borrow_single_compound(h: Holder / Holder, x: Int) -> Int {
  let WrapBuf { buf } = ~h.wrap;
  append_int(~buf, x);
  x + 1
}

proc run_all() -> Int {
  // Out-of-order struct literal initializes fields cleanly into declared order:
  let o = Outer { inner: Inner { b: 2, a: 1 }, tag: 7 };
  let n = mutate_nested(~o);
  let h = Holder { id: 5, wrap: WrapBuf { buf: alloc_buf(10) } };
  let _ = borrow_single_compound(~h, 20);
  let Holder { id, wrap } = h;
  borrow_single_var(~wrap, 30);
  let WrapBuf { buf } = wrap;
  // n = 7 + 100 + 23 = 130; id = 5; buf checksum = 10 + 20 + 30 = 60 => 195
  n + id + checksum_and_free(buf)
}
";
    let (_, artifact) = compile_source("nested.lam", src, &CompileOptions::new(), None)
        .expect("chained lenses and single-field borrows must verify");
    let (outs, trace) = run_proc(&artifact, "run_all", vec![], DEFAULT_STEP_BUDGET)
        .expect("run_all must execute");
    assert_eq!(outs, vec![RtVal::Int(195)]);
    assert!(trace.live_bufs.is_empty());

    // Single-field variable borrow still enforces `E-FLOW-LOCKED-BY-LENS` if outer var used inside body:
    let locked_err = "\
struct WrapInt { x: Int }
proc bad(w: WrapInt / WrapInt) -> Int {
  let WrapInt { x: v } = ~w;
  let WrapInt { x: y } = ~w;
  v + y
}
";
    let err = parse_program("locked.lam", locked_err)
        .expect_err("accessing locked outer single-field var must fail");
    assert_eq!(err[0].code, "E-FLOW-LOCKED-BY-LENS");
}

#[test]
fn spec_015_unit_erased_enum_state_inits_and_multifile_isolation() {
    // 1. Unit-erased enum variants in reactor `state` constant initializers:
    let enum_state = "\
enum Mode { Idle, Active(Int), Done }

reactor ModeA {
  state m : Mode = Mode::Idle;
  input go : 1;
  output out : Int;
  reaction step priority 1 (
    state: m : Mode / Mode,
    triggers: (go),
    effects: (out : OutShare(Int))
  ) -> 1 {
    let code = match ~m {
      Mode::Idle => 0,
      Mode::Active(v) => v,
      Mode::Done => 99,
    };
    set(~out, code);
  }
}

reactor ModeB {
  state m : Mode = Mode::Done;
  input go : 1;
  output out : Int;
  reaction step priority 1 (
    state: m : Mode / Mode,
    triggers: (go),
    effects: (out : OutShare(Int))
  ) -> 1 {
    let code = match ~m {
      Mode::Idle => 0,
      Mode::Active(v) => v,
      Mode::Done => 99,
    };
    set(~out, code);
  }
}
";
    let (parsed_a, art_a) =
        compile_source("modes.lam", enum_state, &CompileOptions::new(), Some("ModeA"))
            .expect("ModeA must verify");
    let init_a = parsed_a
        .state_init_by_reactor
        .get("ModeA")
        .expect("ModeA init");
    assert_eq!(init_a, &RtVal::Inl(None));
    let mode_ty = &art_a
        .verified_reactors
        .as_ref()
        .unwrap()
        .hierarchy
        .instances[0]
        .state
        .as_ref()
        .unwrap()
        .ty;
    assert!(val_matches_type(init_a, mode_ty));

    let (parsed_b, art_b) =
        compile_source("modes.lam", enum_state, &CompileOptions::new(), Some("ModeB"))
            .expect("ModeB must verify");
    let init_b = parsed_b
        .state_init_by_reactor
        .get("ModeB")
        .expect("ModeB init");
    assert_eq!(init_b, &RtVal::Inr(Some(Box::new(RtVal::Inr(None)))));
    let mode_ty_b = &art_b
        .verified_reactors
        .as_ref()
        .unwrap()
        .hierarchy
        .instances[0]
        .state
        .as_ref()
        .unwrap()
        .ty;
    assert!(val_matches_type(init_b, mode_ty_b));

    // 2. Multi-file private ADT isolation (`a.lam` and `b.lam` define unrelated private `Config`)
    //    + Diamond DAG nominal identity (`main.lam -> {a.lam, b.lam} -> shared.lam`):
    let loader = InMemoryLoader::from_files([
        ("shared.lam", "struct Token { id: Int }\n"),
        (
            "a.lam",
            "import \"shared.lam\" exposing (Token);\nstruct Config { x: Int }\nproc a_val(t: Token) -> Int { let c = Config { x: 10 }; c.x + t.id }\n",
        ),
        (
            "b.lam",
            "import \"shared.lam\" exposing (Token);\nstruct Config { flag: Bool, y: Int }\nproc b_val(t: Token) -> Int { let c = Config { flag: true, y: 20 }; c.y + t.id }\n",
        ),
        (
            "main.lam",
            "import \"shared.lam\" exposing (Token);\nimport \"a.lam\" exposing (a_val);\nimport \"b.lam\" exposing (b_val);\nproc combine(n: Int) -> Int { let t = Token { id: n }; a_val(t) + b_val(t) }\n",
        ),
    ]);
    let (_, art_diamond) = compile_package("main.lam", &loader, &CompileOptions::new(), None)
        .expect("diamond ADT + private Config isolation must verify");
    let (outs, _) = run_proc(
        &art_diamond,
        "combine",
        vec![RtVal::Int(5)],
        DEFAULT_STEP_BUDGET,
    )
    .expect("combine(5) must run");
    // (10 + 5) + (20 + 5) = 40
    assert_eq!(outs, vec![RtVal::Int(40)]);

    // 3. Cross-module `extern proc` α-equivalence rejects layout-identical distinct nominal structs:
    let bad_ext_loader = InMemoryLoader::from_files([
        (
            "a.lam",
            "struct Meters { val: Int }\nextern proc measure(x: Meters) -> Int;\nproc call_a(m: Meters) -> Int { measure(m) }\n",
        ),
        (
            "b.lam",
            "struct Seconds { val: Int }\nextern proc measure(x: Seconds) -> Int;\nproc call_b(s: Seconds) -> Int { measure(s) }\n",
        ),
        (
            "main.lam",
            "import \"a.lam\" exposing (call_a);\nimport \"b.lam\" exposing (call_b);\nproc ok() -> Int { 0 }\n",
        ),
    ]);
    let err_ext = compile_package("main.lam", &bad_ext_loader, &CompileOptions::new(), None)
        .expect_err("distinct nominal structs on extern proc must not merge");
    assert_eq!(err_ext[0].code, E_IMPORT_EXTERN_MISMATCH);

    // 4. Local `struct`/`enum` collision in single file emits `E-IMPORT-COLLISION`:
    let dup_local = "struct S { x: Int }\nenum S { A }\n";
    let err_col = parse_program("col.lam", dup_local).expect_err("struct/enum collision");
    assert_eq!(err_col[0].code, E_IMPORT_COLLISION);
}

#[test]
fn spec_015_adversarial_edge_cases_and_reactor_linearity() {
    // 1. Out-of-order struct literal preserves left-to-right source evaluation order
    //    AND unit-erased field side effects execute in source order:
    let eval_order_src = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

struct Pair { first: Int, second: Int }
struct WithUnit { a: Int, u: 1, b: Int }

proc mul_bump(c: Int / Int, k: Int) -> Int {
  let _ = ~c := c * k;
  c
}

proc add_bump(c: Int / Int, k: Int) -> Int {
  let _ = ~c := c + k;
  c
}

proc check_order() -> Int {
  let c = 1;
  // `second` runs first: c becomes 1 * 10 = 10; `first` runs second: c becomes 10 + 5 = 15.
  let p = Pair { second: mul_bump(~c, 10), first: add_bump(~c, 5) };
  let buf = alloc_buf(1);
  let w = WithUnit { u: append_int(~buf, 9), a: p.first, b: p.second };
  let _ = ~w.b := 20;
  let WithUnit { a, u, b } = w;
  let _ = u;
  // a = 15, b = 20, buf checksum = 1 + 9 = 10 => 45
  a + b + checksum_and_free(buf)
}
";
    let (_, art_ord) = compile_source(
        "eval_order.lam",
        eval_order_src,
        &CompileOptions::new(),
        None,
    )
    .expect("eval order + unit-field struct must verify");
    let (outs_ord, tr_ord) = run_proc(&art_ord, "check_order", vec![], DEFAULT_STEP_BUDGET)
        .expect("check_order must execute");
    assert_eq!(outs_ord, vec![RtVal::Int(45)]);
    assert!(tr_ord.live_bufs.is_empty());

    // 2. Borrowed `match ~m` with `_` wildcard over a LINEAR enum, single-variant linear enum,
    //    and single-field variant of a multi-variant linear enum:
    let borrow_lin_match = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc len_buf(b: Buf / Buf) -> Int;
extern proc checksum_and_free(b: Buf) -> Int;

enum WireMsg { Ping, Data(Int, Buf), Other(Buf) }
enum SingleLin { Only(Int, Buf) }
enum OptBuf { Empty, Full(Buf) }

proc is_ping(m: WireMsg / WireMsg) -> Int {
  match ~m {
    WireMsg::Ping => 1,
    _ => 2,
  }
}

proc touch_single(s: SingleLin / SingleLin) -> Int {
  match ~s {
    SingleLin::Only(k, b) => {
      append_int(~b, k);
      len_buf(~b)
    },
  }
}

proc touch_opt(o: OptBuf / OptBuf) -> Int {
  match ~o {
    OptBuf::Empty => 0,
    OptBuf::Full(b) => {
      append_int(~b, 7);
      len_buf(~b)
    },
  }
}

proc run_borrows() -> Int {
  let m = WireMsg::Data(3, alloc_buf(10));
  let p = is_ping(~m);
  let c1 = match m {
    WireMsg::Ping => 0,
    WireMsg::Data(k, b) => k + checksum_and_free(b),
    WireMsg::Other(b) => checksum_and_free(b),
  };

  let s = SingleLin::Only(4, alloc_buf(20));
  let l1 = touch_single(~s);
  let c2 = match s {
    SingleLin::Only(k, b) => k + checksum_and_free(b),
  };

  let o = OptBuf::Full(alloc_buf(30));
  let l2 = touch_opt(~o);
  let c3 = match o {
    OptBuf::Empty => 0,
    OptBuf::Full(b) => checksum_and_free(b),
  };

  // p=2, c1=3+10=13, l1=2, c2=4+(20+4)=28, l2=2, c3=30+7=37 => 2+13+2+28+2+37 = 84
  p + c1 + l1 + c2 + l2 + c3
}
";
    let (_, art_bm) = compile_source(
        "borrow_match.lam",
        borrow_lin_match,
        &CompileOptions::new(),
        None,
    )
    .expect("borrowed match wildcards and single-variant linear enums must verify");
    let (outs_bm, tr_bm) = run_proc(&art_bm, "run_borrows", vec![], DEFAULT_STEP_BUDGET)
        .expect("run_borrows must execute");
    assert_eq!(outs_bm, vec![RtVal::Int(84)]);
    assert!(tr_bm.live_bufs.is_empty());

    // 3. Multi-file `E-ADT-UNKNOWN-TYPE` proposes direct import from defining module,
    //    and local-vs-imported struct collision emits `E-IMPORT-COLLISION`:
    let missing_imp_loader = InMemoryLoader::from_files([
        ("proto.lam", "struct Header { v: Int }\nproc mk() -> Int { 1 }\n"),
        (
            "app.lam",
            "import \"proto.lam\" exposing (mk);\nproc bad(h: Header) -> Int { mk() }\n",
        ),
    ]);
    let err_ut = compile_package("app.lam", &missing_imp_loader, &CompileOptions::new(), None)
        .expect_err("unimported Header must emit E-ADT-UNKNOWN-TYPE");
    assert_eq!(err_ut[0].code, E_ADT_UNKNOWN_TYPE);
    assert!(err_ut[0]
        .repair
        .iter()
        .any(|r| r.contains("import \"proto.lam\" exposing (Header);")));

    let col_imp_loader = InMemoryLoader::from_files([
        ("proto.lam", "struct Header { v: Int }\n"),
        (
            "app.lam",
            "import \"proto.lam\" exposing (Header);\nstruct Header { v: Int }\n",
        ),
    ]);
    let err_col = compile_package("app.lam", &col_imp_loader, &CompileOptions::new(), None)
        .expect_err("imported vs local struct collision must fail");
    assert_eq!(err_col[0].code, E_IMPORT_COLLISION);

    // 4. Reactor enforces `E-REACTOR-LINEAR-DROP-POLICY` automatically on linear ADTs:
    let linear_drop_action = "\
struct LinPayload { id: Int, b: Buf }

reactor BadDrop {
  logical action a : LinPayload [min_delay: 0, min_spacing: 1, policy: Drop];
  reaction r stateless (triggers: (startup)) -> 1 { () }
}
";
    let err_r = compile_source("bad_drop.lam", linear_drop_action, &CompileOptions::new(), None)
        .expect_err("linear ADT action with policy: Drop must fail in Reactor0");
    assert_eq!(err_r[0].code, "E-REACTOR-LINEAR-DROP-POLICY");
}
