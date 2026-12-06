//! End-to-end subprocess integration tests invoking the compiled `laminar` binary.

use std::fs;
use std::process::Command;

const RETRY_WORKER_SRC: &str = "\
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
fn laminar_binary_executes_retry_worker_and_enforces_exit_codes_0_1_2() {
    let tmp_dir = std::env::temp_dir().join(format!("laminar_bin_e2e_{}", std::process::id()));
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let valid_path = tmp_dir.join("retry_worker.lam");
    let invalid_src_path = tmp_dir.join("missing_tilde.lam");
    let invalid_utf8_path = tmp_dir.join("invalid_utf8.lam");

    fs::write(&valid_path, RETRY_WORKER_SRC).expect("write retry_worker.lam");
    fs::write(
        &invalid_src_path,
        "proc bad(x: Int / Int) -> 1 {\n  x := x + 1;\n}\n",
    )
    .expect("write missing_tilde.lam");
    fs::write(&invalid_utf8_path, [0xFFu8, 0xFEu8, 0xFDu8]).expect("write invalid utf8");

    let bin = env!("CARGO_BIN_EXE_laminar");

    // 1. Exit code `0`: `laminar run retry_worker.lam --reactor RetryWorker --steps 5`
    let ok_out = Command::new(bin)
        .args([
            "run",
            valid_path.to_str().unwrap(),
            "--reactor",
            "RetryWorker",
            "--steps",
            "5",
        ])
        .output()
        .expect("spawn laminar run");
    assert_eq!(ok_out.status.code(), Some(0));
    assert!(ok_out.stderr.is_empty());
    assert_eq!(
        String::from_utf8(ok_out.stdout).unwrap(),
        "OK: RetryWorker completed 4 tag step(s) through (0, 3)\n  state attempts = 3\n  last output done = Present(16)\n  live_bufs = 0, leaked = 0\n"
    );

    // 2. Exit code `1`: `laminar check missing_tilde.lam --diagnostics=json`
    let err1_out = Command::new(bin)
        .args([
            "check",
            invalid_src_path.to_str().unwrap(),
            "--diagnostics=json",
        ])
        .output()
        .expect("spawn laminar check json");
    assert_eq!(err1_out.status.code(), Some(1));
    assert!(err1_out.stderr.is_empty());
    let json_s = String::from_utf8(err1_out.stdout).unwrap();
    assert_eq!(json_s.lines().count(), 1);
    assert!(json_s.starts_with("{\"code\":\"E-PARSE-MISSING-TILDE\""));

    // 3. Exit code `2`: invalid UTF-8 file on `stderr`
    let err2_out = Command::new(bin)
        .args(["check", invalid_utf8_path.to_str().unwrap()])
        .output()
        .expect("spawn laminar check invalid utf8");
    assert_eq!(err2_out.status.code(), Some(2));
    assert!(err2_out.stdout.is_empty());
    let stderr_s = String::from_utf8(err2_out.stderr).unwrap();
    assert!(stderr_s.starts_with("CLI ERROR: "));
    assert!(stderr_s.contains("invalid UTF-8"));

    // 4. Multi-file `--package-root` + `b"..."` `--arg` + `E-FFI-UNBOUND-EXTERN` subprocess checks:
    let pkg_dir = tmp_dir.join("pkg");
    let cmd_dir = tmp_dir.join("cmd");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::create_dir_all(&cmd_dir).unwrap();

    fs::write(
        pkg_dir.join("hdr.lam"),
        "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

proc read_ver(pkt: !Bytes) -> Int {
  if len_bytes(pkt) < 4 {
    0
  } else {
    if get_byte(pkt, 0) == get_byte(b\"LAM\\x01\", 0) {
      get_byte(pkt, 3)
    } else {
      0
    }
  }
}
",
    )
    .unwrap();
    let app_path = cmd_dir.join("app.lam");
    fs::write(
        &app_path,
        "\
import \"../pkg/hdr.lam\" exposing (read_ver);

proc inspect_pkt(pkt: !Bytes) -> Int {
  read_ver(pkt)
}
",
    )
    .unwrap();

    let pkg_run = Command::new(bin)
        .args([
            "run",
            app_path.to_str().unwrap(),
            "--package-root",
            tmp_dir.to_str().unwrap(),
            "--entry",
            "inspect_pkt",
            "--arg",
            "b\"LAM\\x07\"",
        ])
        .output()
        .expect("spawn multi-file laminar run");
    assert_eq!(pkg_run.status.code(), Some(0));
    assert!(String::from_utf8(pkg_run.stdout)
        .unwrap()
        .contains("outputs = [7]"));

    // 5. Horizon-3 subprocess checks: `laminar verify retry_worker.lam` (`0`),
    //    unannotated Zeno `check` (`0`) vs `verify` (`1`, `E-VERIFY-ZENO-MICROSTEP`),
    //    and `slice_bytes` + `eq_bytes` subprocess execution (`0`)!
    let ver_ok = Command::new(bin)
        .args(["verify", valid_path.to_str().unwrap()])
        .output()
        .expect("spawn laminar verify retry_worker");
    assert_eq!(ver_ok.status.code(), Some(0));
    assert!(String::from_utf8(ver_ok.stdout)
        .unwrap()
        .starts_with("OK: verified "));

    let unannot_path = tmp_dir.join("retry_unannotated.lam");
    fs::write(
        &unannot_path,
        RETRY_WORKER_SRC.replace("  decreases 3 - attempts;\n", ""),
    )
    .unwrap();
    let chk_unannot = Command::new(bin)
        .args(["check", unannot_path.to_str().unwrap()])
        .output()
        .expect("spawn laminar check retry_unannotated");
    assert_eq!(chk_unannot.status.code(), Some(0));

    let ver_unannot = Command::new(bin)
        .args(["verify", unannot_path.to_str().unwrap()])
        .output()
        .expect("spawn laminar verify retry_unannotated");
    assert_eq!(ver_unannot.status.code(), Some(1));
    assert!(String::from_utf8(ver_unannot.stdout)
        .unwrap()
        .contains("E-VERIFY-ZENO-MICROSTEP"));

    let slice_path = tmp_dir.join("strip_hdr.lam");
    fs::write(
        &slice_path,
        "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

ensures 0 <= len(result) && len(result) <= len(pkt)
proc strip_lam_header(pkt: !Bytes) -> !Bytes {
  if len_bytes(pkt) < 4 {
    b\"\"
  } else {
    let hdr = slice_bytes(pkt, 0, 4);
    if eq_bytes(hdr, b\"LAM\\x01\") {
      slice_bytes(pkt, 4, len_bytes(pkt) - 4)
    } else {
      b\"\"
    }
  }
}
",
    )
    .unwrap();
    let slice_run = Command::new(bin)
        .args([
            "run",
            slice_path.to_str().unwrap(),
            "--entry",
            "strip_lam_header",
            "--arg",
            "b\"LAM\\x01\\xde\\xad\"",
        ])
        .output()
        .expect("spawn slice_bytes laminar run");
    assert_eq!(slice_run.status.code(), Some(0));
    assert!(String::from_utf8(slice_run.stdout)
        .unwrap()
        .contains("outputs = [b\"\\xde\\xad\"]"));

    let _ = fs::remove_dir_all(&tmp_dir);
}

fn compile_and_run_c99(dir: &std::path::Path, name: &str, c_sources: &[(&str, &str)]) -> (i32, String, String) {
    let sub = dir.join(name);
    fs::create_dir_all(&sub).expect("create c99 build subdir");
    let mut paths = Vec::with_capacity(c_sources.len());
    for &(fname, src) in c_sources {
        let p = sub.join(fname);
        fs::write(&p, src).expect("write c99 source");
        paths.push(p);
    }
    let out_bin = sub.join("prog");
    let mut cmd = Command::new("cc");
    cmd.args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2"]);
    for p in &paths {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(&out_bin);
    let cc_out = cmd.output().expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "cc failed for `{name}`:\nstderr:\n{}\n--- C99 ---\n{}",
        String::from_utf8_lossy(&cc_out.stderr),
        c_sources[0].1
    );
    let run_out = Command::new(&out_bin).output().expect("execute c99 binary");
    (
        run_out.status.code().unwrap_or(-1),
        String::from_utf8(run_out.stdout).expect("utf8 stdout"),
        String::from_utf8(run_out.stderr).expect("utf8 stderr"),
    )
}

const FRAME_CODEC_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

requires 0 <= x && x <= 254
ensures  0 <= result && result <= 255
proc build_and_verify_frame(x: Int) -> Int {
  let b = alloc_buf(0);
  append_bytes(~b, b\"LAM\\x01\");
  set_buf(~b, 0, x + 1);
  let pkt = freeze_buf(b);
  let hdr = slice_bytes(pkt, 1, 4);
  if eq_bytes(hdr, b\"LAM\\x01\") {
    get_byte(pkt, 0)
  } else {
    0
  }
}
";

const NTH_LENS_SRC: &str = "\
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

const PACKET_ROUTER_SRC: &str = "\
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
    if total < 4 {
      ()
    } else {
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
    } else {
      ()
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

const TELEMETRY_FFI_SRC: &str = "\
extern proc len_bytes(s: !Bytes) -> Int;

extern proc log_tag(code: Int) -> 1;

extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
  requires 0 <= off && off + 2 <= len(pkt)
  ensures  0 <= result && result <= 65535;

extern proc append_u16_be(b: Buf / Buf, val: Int) -> Int
  requires 0 <= val && val <= 65535
  ensures  result == 2 && len(post(b)) == len(b) + 2;

proc transcode_port(pkt: !Bytes, out_buf: Buf / Buf) -> Maybe(Int) {
  if len_bytes(pkt) < 2 {
    none[Int]
  } else {
    let port = read_u16_be(pkt, 0);
    log_tag(port);
    let _ = append_u16_be(~out_buf, port);
    some(port)
  }
}
";

const UNBOUNDED_SCALE_SRC: &str = "\
requires 0 <= x && 1 <= y
proc add_unbounded(x: Int, y: Int) -> Int {
  x + y
}
";

#[test]
fn laminar_emit_c_and_strict_i64_differential_c99_execution_e2e() {
    let tmp_dir = std::env::temp_dir().join(format!("laminar_emit_c_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");

    // 1. `frame_codec.lam` (`ProcEntry`, `--strict-i64`, zero `lam_add_i64_checked`, differential vs `run`):
    let frame_path = tmp_dir.join("frame_codec.lam");
    fs::write(&frame_path, FRAME_CODEC_SRC).unwrap();

    let frame_c = Command::new(bin)
        .args([
            "emit-c",
            frame_path.to_str().unwrap(),
            "--entry",
            "build_and_verify_frame",
            "--arg",
            "41",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c frame_codec");
    assert_eq!(frame_c.status.code(), Some(0));
    assert!(frame_c.stderr.is_empty());
    let frame_c_src = String::from_utf8(frame_c.stdout).unwrap();
    let proc_start = frame_c_src
        .find("int64_t lam_p_build_and_verify_frame(")
        .expect("proc body");
    assert!(!frame_c_src[proc_start..].contains("lam_add_i64_checked("));

    let (rc, c_out, c_err) = compile_and_run_c99(&tmp_dir, "frame_codec", &[("main.c", &frame_c_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert!(c_err.is_empty());
    assert_eq!(
        c_out,
        "OK: build_and_verify_frame\n  outputs = [42]\n  live_bufs = 0, frozen_bufs = 1, freed_bufs = 0\n"
    );

    let frame_run = Command::new(bin)
        .args([
            "run",
            frame_path.to_str().unwrap(),
            "--entry",
            "build_and_verify_frame",
            "--arg",
            "41",
            "--strict-i64",
        ])
        .output()
        .expect("run frame_codec");
    assert_eq!(frame_run.status.code(), Some(0));
    let frame_run_out = String::from_utf8(frame_run.stdout).unwrap();
    assert_eq!(
        c_out.lines().skip(1).collect::<Vec<_>>(),
        frame_run_out.lines().skip(1).collect::<Vec<_>>()
    );

    // 2. Linear `Buf` lenses (`nth_lens.lam` `write_ninety_nine`): differential `run` vs `emit-c` binary!
    let lens_path = tmp_dir.join("nth_lens.lam");
    fs::write(&lens_path, NTH_LENS_SRC).unwrap();

    let lens_run = Command::new(bin)
        .args([
            "run",
            lens_path.to_str().unwrap(),
            "--entry",
            "write_ninety_nine",
            "--arg",
            "list[buf[10], buf[20], buf[30]]",
            "--arg",
            "1",
        ])
        .output()
        .expect("run nth_lens");
    assert_eq!(lens_run.status.code(), Some(0));
    let lens_run_out = String::from_utf8(lens_run.stdout).unwrap();

    let lens_c = Command::new(bin)
        .args([
            "emit-c",
            lens_path.to_str().unwrap(),
            "--entry",
            "write_ninety_nine",
            "--arg",
            "list[buf[10], buf[20], buf[30]]",
            "--arg",
            "1",
        ])
        .output()
        .expect("emit-c nth_lens");
    assert_eq!(lens_c.status.code(), Some(0));
    let lens_c_src = String::from_utf8(lens_c.stdout).unwrap();
    let (rc, c_out, c_err) = compile_and_run_c99(&tmp_dir, "nth_lens", &[("main.c", &lens_c_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert_eq!(
        c_out.lines().skip(1).collect::<Vec<_>>(),
        lens_run_out.lines().skip(1).collect::<Vec<_>>()
    );
    assert!(c_out.contains("outputs = [list[buf#1[10], buf#2[20, 99], buf#3[30]]]"));

    // 3. Zeno-bounded `RetryWorker` (`ReactorSteps`, `--strict-i64`): byte-for-byte identical `stdout`!
    let retry_path = tmp_dir.join("retry_worker.lam");
    fs::write(&retry_path, RETRY_WORKER_SRC).unwrap();

    let retry_run = Command::new(bin)
        .args([
            "run",
            retry_path.to_str().unwrap(),
            "--reactor",
            "RetryWorker",
            "--steps",
            "5",
            "--strict-i64",
        ])
        .output()
        .expect("run RetryWorker");
    assert_eq!(retry_run.status.code(), Some(0));
    let retry_run_out = String::from_utf8(retry_run.stdout).unwrap();

    let retry_c = Command::new(bin)
        .args([
            "emit-c",
            retry_path.to_str().unwrap(),
            "--reactor",
            "RetryWorker",
            "--steps",
            "5",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c RetryWorker");
    assert_eq!(retry_c.status.code(), Some(0));
    let retry_c_src = String::from_utf8(retry_c.stdout).unwrap();
    let (rc, c_out, c_err) = compile_and_run_c99(&tmp_dir, "retry_worker", &[("main.c", &retry_c_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert_eq!(c_out, retry_run_out);

    // 4. `!Bytes` `PacketRouter` (`ReactorSteps` + `Library` zero-copy multicast C99 driver):
    let router_path = tmp_dir.join("packet_router.lam");
    fs::write(&router_path, PACKET_ROUTER_SRC).unwrap();

    let router_run = Command::new(bin)
        .args([
            "run",
            router_path.to_str().unwrap(),
            "--reactor",
            "PacketRouter",
            "--steps",
            "1",
        ])
        .output()
        .expect("run PacketRouter");
    assert_eq!(router_run.status.code(), Some(0));
    let router_run_out = String::from_utf8(router_run.stdout).unwrap();

    let router_step_c = Command::new(bin)
        .args([
            "emit-c",
            router_path.to_str().unwrap(),
            "--reactor",
            "PacketRouter",
            "--steps",
            "1",
        ])
        .output()
        .expect("emit-c PacketRouter steps");
    assert_eq!(router_step_c.status.code(), Some(0));
    let router_step_src = String::from_utf8(router_step_c.stdout).unwrap();
    let (rc, c_out, c_err) =
        compile_and_run_c99(&tmp_dir, "packet_router_steps", &[("main.c", &router_step_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert_eq!(c_out, router_run_out);

    let router_lib_c = Command::new(bin)
        .args(["emit-c", router_path.to_str().unwrap()])
        .output()
        .expect("emit-c PacketRouter library");
    assert_eq!(router_lib_c.status.code(), Some(0));
    let mut router_driver = String::from_utf8(router_lib_c.stdout).unwrap();
    router_driver.push_str(
        r#"
int main(void) {
    static const int64_t pkt_words[9] = { 76, 65, 77, 1, 104, 101, 108, 108, 111 };
    lam_bytes_t pkt = { .data = pkt_words, .offset = 0, .len = 9 };
    lam_ty_Sum_1_Bytes_t frame_in = { .tag = INT64_C(1), .inr = pkt };
    lam_ret_step_tag_PacketRouter_t r = lam_p_step_tag_PacketRouter(0, 0, 0, frame_in);
    printf("auth=%" PRId64 " s1=%" PRId64 " s2=%" PRId64 " live=%zu frozen=%zu\n",
           r.out_0, r.out_1, r.out_2, lam_rt_live_bufs, lam_rt_frozen_bufs);
    lam_rt_release_frozen();
    return 0;
}
"#,
    );
    let (rc, c_out, c_err) =
        compile_and_run_c99(&tmp_dir, "packet_router_lib", &[("main.c", &router_driver)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert_eq!(c_out, "auth=1 s1=5 s2=5 live=0 frozen=3\n");

    // 5. `EntryMode::Library` foreign `extern proc` linkage (`telemetry_ffi.lam`, `--strict-i64`):
    let ffi_path = tmp_dir.join("telemetry_ffi.lam");
    fs::write(&ffi_path, TELEMETRY_FFI_SRC).unwrap();

    let ffi_c = Command::new(bin)
        .args(["emit-c", ffi_path.to_str().unwrap(), "--strict-i64"])
        .output()
        .expect("emit-c telemetry_ffi");
    assert_eq!(ffi_c.status.code(), Some(0));
    let mut ffi_driver = String::from_utf8(ffi_c.stdout).unwrap();
    ffi_driver.push_str(
        r#"
static int64_t g_last_logged = -1;
void lam_ext_log_tag(int64_t code) { g_last_logged = code; }
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    return (lam_get_byte(pkt, off, "host") << 8) | lam_get_byte(pkt, off + 1, "host");
}
lam_ret_ext_append_u16_be_t lam_ext_append_u16_be(lam_buf_t b, int64_t val) {
    b = lam_append_int(b, (val >> 8) & 0xFF);
    b = lam_append_int(b, val & 0xFF);
    return (lam_ret_ext_append_u16_be_t){ .out_0 = 2, .out_1 = b };
}
int main(void) {
    static const int64_t raw[2] = { 0x01, 0xBB };
    lam_bytes_t pkt = { .data = raw, .offset = 0, .len = 2 };
    lam_buf_t b = lam_alloc_buf_empty();
    lam_ret_transcode_port_t res = lam_p_transcode_port(pkt, b);
    printf("tag=%" PRId64 " port=%" PRId64 " log=%" PRId64 " len=%" PRId64 "\n",
           res.out_0.tag, res.out_0.inr, g_last_logged, res.out_1.len);
    lam_free_buf(res.out_1);
    lam_rt_release_frozen();
    return 0;
}
"#,
    );
    let (rc, c_out, c_err) =
        compile_and_run_c99(&tmp_dir, "telemetry_ffi", &[("main.c", &ffi_driver)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert_eq!(c_out, "tag=1 port=443 log=443 len=2\n");

    // 6. `--strict-i64` `E-VERIFY-INT-OVERFLOW` text & JSONL vs default checked runtime trap (`unbounded_scale.lam`):
    let unb_path = tmp_dir.join("unbounded_scale.lam");
    fs::write(&unb_path, UNBOUNDED_SCALE_SRC).unwrap();

    let strict_txt = Command::new(bin)
        .args(["emit-c", unb_path.to_str().unwrap(), "--strict-i64"])
        .output()
        .expect("emit-c strict-i64 text");
    assert_eq!(strict_txt.status.code(), Some(1));
    assert!(strict_txt.stderr.is_empty());
    let strict_txt_s = String::from_utf8(strict_txt.stdout).unwrap();
    assert!(strict_txt_s.starts_with("FAIL [E-VERIFY-INT-OVERFLOW]"));
    assert!(strict_txt_s.contains("9223372036854775807"));

    let strict_json = Command::new(bin)
        .args([
            "verify",
            unb_path.to_str().unwrap(),
            "--strict-i64",
            "--diagnostics=json",
        ])
        .output()
        .expect("verify strict-i64 json");
    assert_eq!(strict_json.status.code(), Some(1));
    assert!(strict_json.stderr.is_empty());
    let strict_json_s = String::from_utf8(strict_json.stdout).unwrap();
    assert_eq!(strict_json_s.lines().count(), 1);
    assert!(strict_json_s.starts_with("{\"code\":\"E-VERIFY-INT-OVERFLOW\""));

    let trap_c = Command::new(bin)
        .args([
            "emit-c",
            unb_path.to_str().unwrap(),
            "--entry",
            "add_unbounded",
            "--arg",
            "1",
            "--arg",
            "9223372036854775807",
        ])
        .output()
        .expect("emit-c checked trap");
    assert_eq!(trap_c.status.code(), Some(0));
    let trap_c_src = String::from_utf8(trap_c.stdout).unwrap();
    let (rc, c_out, c_err) = compile_and_run_c99(&tmp_dir, "checked_trap", &[("main.c", &trap_c_src)]);
    assert_eq!(rc, 1, "expected runtime overflow trap exit 1, stdout: {c_out}");
    assert!(c_out.is_empty());
    assert!(c_err.contains("LAMINAR RUNTIME TRAP [overflow]"));

    // 7. Multi-file `--package-root` `emit-c` + `cc -std=c99 -Werror` execution (`cmd/app.lam` -> `pkg/hdr.lam`):
    let pkg_dir = tmp_dir.join("pkg");
    let cmd_dir = tmp_dir.join("cmd");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::create_dir_all(&cmd_dir).unwrap();
    fs::write(
        pkg_dir.join("hdr.lam"),
        "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

ensures 0 <= len(result) && len(result) <= len(pkt)
proc strip_v1(pkt: !Bytes) -> !Bytes {
  if len_bytes(pkt) < 4 {
    b\"\"
  } else {
    let hdr = slice_bytes(pkt, 0, 4);
    if eq_bytes(hdr, b\"LAM\\x01\") {
      slice_bytes(pkt, 4, len_bytes(pkt) - 4)
    } else {
      b\"\"
    }
  }
}
",
    )
    .unwrap();
    let app_path = cmd_dir.join("app.lam");
    fs::write(
        &app_path,
        "\
import \"../pkg/hdr.lam\" exposing (strip_v1);

proc unwrap_pkt(pkt: !Bytes) -> !Bytes {
  strip_v1(pkt)
}
",
    )
    .unwrap();

    let pkg_c = Command::new(bin)
        .args([
            "emit-c",
            app_path.to_str().unwrap(),
            "--package-root",
            tmp_dir.to_str().unwrap(),
            "--entry",
            "unwrap_pkt",
            "--arg",
            "b\"LAM\\x01\\xde\\xad\"",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c multi-file package");
    assert_eq!(pkg_c.status.code(), Some(0));
    let pkg_c_src = String::from_utf8(pkg_c.stdout).unwrap();
    let (rc, c_out, c_err) = compile_and_run_c99(&tmp_dir, "pkg_strip", &[("main.c", &pkg_c_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert!(c_out.contains("outputs = [b\"\\xde\\xad\"]"));

    // 8. Subprocess `E-CODEGEN-ENTRY-NOT-FOUND`, `E-CODEGEN-UNSUPPORTED`, and exit code `2` flag errors:
    let not_found = Command::new(bin)
        .args([
            "emit-c",
            frame_path.to_str().unwrap(),
            "--entry",
            "missing_entry",
        ])
        .output()
        .expect("emit-c entry not found");
    assert_eq!(not_found.status.code(), Some(1));
    assert!(String::from_utf8(not_found.stdout)
        .unwrap()
        .contains("E-CODEGEN-ENTRY-NOT-FOUND"));

    let unsup_lens = Command::new(bin)
        .args([
            "emit-c",
            lens_path.to_str().unwrap(),
            "--entry",
            "nth_buf",
            "--arg",
            "list[buf[10]]",
            "--arg",
            "0",
        ])
        .output()
        .expect("emit-c unsupported lens");
    assert_eq!(unsup_lens.status.code(), Some(1));
    assert!(String::from_utf8(unsup_lens.stdout)
        .unwrap()
        .contains("E-CODEGEN-UNSUPPORTED"));

    for bad in [
        vec!["check", frame_path.to_str().unwrap(), "--strict-i64"],
        vec![
            "emit-lpvm",
            frame_path.to_str().unwrap(),
            "--unoptimized",
            "--strict-i64",
        ],
        vec![
            "emit-c",
            frame_path.to_str().unwrap(),
            "--entry",
            "build_and_verify_frame",
            "--reactor",
            "R",
        ],
    ] {
        let out = Command::new(bin).args(&bad).output().expect("invalid cli");
        assert_eq!(out.status.code(), Some(2), "bad args: {bad:?}");
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8(out.stderr)
            .unwrap()
            .starts_with("CLI ERROR: "));
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}
