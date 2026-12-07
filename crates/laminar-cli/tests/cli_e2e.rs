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

const MULTICAST_ROUTER_POS01_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;
extern proc len_bytes(s: !Bytes) -> Int;

reactor Framer {
  output frame : !Bytes;
  reaction emit stateless (
    triggers: (startup),
    effects:  (frame : OutShare(!Bytes))
  ) -> 1 {
    let b = alloc_buf(7);
    append_int(~b, 42);
    set(~frame, freeze_buf(b));
  }
}

reactor SlowAux {
  state ticks : Int = 0;
  output aux_out : Int;
  reaction work priority 1 (
    state:    ticks : Int / Int,
    triggers: (startup),
    effects:  (aux_out : OutShare(Int))
  ) -> 1 {
    ~ticks := ticks + 1;
    set(~aux_out, ticks);
  }
}

reactor Hasher {
  input  inp : !Bytes;
  output out : Int;
  reaction run stateless (
    triggers: (p : inp),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    let n = len_bytes(p);
    set(~out, n * 10);
  }
}

reactor Metrics {
  input  inp : !Bytes;
  output out : Int;
  reaction run stateless (
    triggers: (p : inp),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    let n = len_bytes(p);
    set(~out, n + 100);
  }
}

reactor Aggregator {
  state  total : Int = 0;
  input  a     : Int;
  input  b     : Int;
  output sum   : Int;
  reaction combine priority 1 (
    state:    total : Int / Int,
    triggers: (xa : a, xb : b),
    effects:  (sum : OutShare(Int))
  ) -> 1 {
    let va = case xa { inl(_) => 0, inr(v) => v };
    let vb = case xb { inl(_) => 0, inr(v) => v };
    ~total := total + va + vb;
    set(~sum, total);
  }
}

reactor Router {
  output sum : Int;
  output aux : Int;
  child framer  = Framer;
  child slow    = SlowAux;
  child hasher  = Hasher;
  child metrics = Metrics;
  child agg     = Aggregator;
  connect framer.frame -> hasher.inp;
  connect framer.frame -> metrics.inp;
  connect hasher.out   -> agg.a;
  connect metrics.out  -> agg.b;
  connect agg.sum      -> sum;
  connect slow.aux_out -> aux;
}
";

const DUAL_LINEAR_PIPE_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

reactor ProdA {
  output pkt : Buf;

  reaction emit stateless (
    triggers: (startup),
    effects:  (pkt : OutLin(Buf))
  ) -> 1 {
    let b = alloc_buf(10);
    append_int(~b, 5);
    send(~pkt, b);
  }
}

reactor ProdB {
  output pkt : Buf;

  reaction emit stateless (
    triggers: (startup),
    effects:  (pkt : OutLin(Buf))
  ) -> 1 {
    let b = alloc_buf(20);
    append_int(~b, 7);
    send(~pkt, b);
  }
}

reactor Consumer {
  state  acc : Int = 0;
  input  pkt : Buf;
  output tot : Int;

  reaction consume priority 1 (
    state:    acc : Int / Int,
    triggers: (b : pkt),
    effects:  (tot : OutShare(Int))
  ) -> 1 {
    let s = checksum_and_free(b);
    ~acc := acc + s;
    set(~tot, acc);
  }
}

reactor DualPipe {
  output out_a : Int;
  output out_b : Int;
  child pa = ProdA;
  child ca = Consumer;
  child pb = ProdB;
  child cb = Consumer;
  connect pa.pkt -> ca.pkt;
  connect pb.pkt -> cb.pkt;
  connect ca.tot -> out_a;
  connect cb.tot -> out_b;
}
";

#[test]
fn laminar_run_parallel_threads_equivalence_and_exit_code_2_e2e() {
    let tmp_dir =
        std::env::temp_dir().join(format!("laminar_parallel_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");
    let examples_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .canonicalize()
        .expect("resolve examples dir");

    // 1. Curated multi-file package `examples/bytes_router/cmd/router.lam` (`PacketRouter`):
    //    default, `--threads 1`, `--threads 2`, `--threads=4` produce byte-identical stdout!
    let router_entry = examples_dir.join("bytes_router/cmd/router.lam");
    let router_root = examples_dir.join("bytes_router");
    let expected_pkg_router = "\
OK: PacketRouter completed 2 tag step(s) through (1, 0)
  state src.emitted = 2
  state audit.auth_hits = 1
  state s1.bytes_seen = 9
  state s2.bytes_seen = 9
  live_bufs = 0, leaked = 0
";

    let mut baseline_pkg: Option<String> = None;
    for extra in [
        &[][..],
        &["--threads", "1"][..],
        &["--threads", "2"][..],
        &["--threads=4"][..],
    ] {
        let mut args = vec![
            "run",
            router_entry.to_str().unwrap(),
            "--package-root",
            router_root.to_str().unwrap(),
            "--reactor",
            "PacketRouter",
            "--steps",
            "5",
        ];
        args.extend_from_slice(extra);
        let out = Command::new(bin)
            .args(&args)
            .output()
            .expect("spawn bytes_router laminar run");
        assert_eq!(out.status.code(), Some(0), "args={args:?}, out={out:?}");
        assert!(out.stderr.is_empty(), "args={args:?}");
        let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
        assert_eq!(stdout, expected_pkg_router, "args={args:?}");
        if let Some(base) = &baseline_pkg {
            assert_eq!(&stdout, base);
        } else {
            baseline_pkg = Some(stdout);
        }
    }

    // 2. Spec 013 `POS-01` diamond `!Bytes` multicast `Router` (`--threads 1`, `2`, `4`):
    let multicast_path = tmp_dir.join("multicast_router.lam");
    fs::write(&multicast_path, MULTICAST_ROUTER_POS01_SRC).expect("write multicast_router.lam");
    let expected_pos01 = "\
OK: Router completed 1 tag step(s) through (0, 0)
  state slow.ticks = 1
  state agg.total = 122
  last output aux = Present(1)
  last output sum = Present(122)
  live_bufs = 0, leaked = 0
";
    for t in ["1", "2", "4"] {
        let out = Command::new(bin)
            .args([
                "run",
                multicast_path.to_str().unwrap(),
                "--reactor",
                "Router",
                "--steps",
                "4",
                "--threads",
                t,
            ])
            .output()
            .expect("spawn POS-01 Router");
        assert_eq!(out.status.code(), Some(0), "threads={t}: {out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(
            String::from_utf8(out.stdout).expect("utf8 stdout"),
            expected_pos01,
            "threads={t}"
        );
    }

    // 3. Parallel dual linear `Buf` pipelines (`DualPipe`, `specs/013` POS-02, `--threads 1`, `2`, `4`):
    let dual_path = tmp_dir.join("dual_pipe.lam");
    fs::write(&dual_path, DUAL_LINEAR_PIPE_SRC).expect("write dual_pipe.lam");
    let mut dual_baseline: Option<String> = None;
    for t in ["1", "2", "4"] {
        let out = Command::new(bin)
            .args([
                "run",
                dual_path.to_str().unwrap(),
                "--reactor",
                "DualPipe",
                "--steps",
                "4",
                "--threads",
                t,
            ])
            .output()
            .expect("spawn DualPipe");
        assert_eq!(out.status.code(), Some(0), "threads={t}: {out:?}");
        assert!(out.stderr.is_empty());
        let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
        assert!(stdout.contains("OK: DualPipe completed 1 tag step(s) through (0, 0)"));
        assert!(stdout.contains("state ca.acc = 15"));
        assert!(stdout.contains("state cb.acc = 27"));
        assert!(stdout.contains("last output out_a = Present(15)"));
        assert!(stdout.contains("last output out_b = Present(27)"));
        assert!(stdout.contains("live_bufs = 0, leaked = 0"));
        if let Some(base) = &dual_baseline {
            assert_eq!(&stdout, base, "threads={t} diverged from threads=1");
        } else {
            dual_baseline = Some(stdout);
        }
    }

    // 4. Deterministic exit code `2` on invalid `--threads` in BOTH text and JSON diagnostic modes:
    let multicast_str = multicast_path.to_str().unwrap();
    let frame_path = tmp_dir.join("frame_codec.lam");
    fs::write(&frame_path, FRAME_CODEC_SRC).expect("write frame_codec.lam");
    let frame_str = frame_path.to_str().unwrap();

    for diag_mode in ["--diagnostics=text", "--diagnostics=json"] {
        let bad_cases: &[(&[&str], &str)] = &[
            (
                &["run", multicast_str, "--reactor", "Router", "--threads", "0", diag_mode],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", "--threads=0", diag_mode],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", "--threads", "257", diag_mode],
                "CLI ERROR: invalid --threads 257 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", "--threads", "abc", diag_mode],
                "CLI ERROR: invalid --threads abc (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", "--threads", "-2", diag_mode],
                "CLI ERROR: invalid --threads -2 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", diag_mode, "--threads"],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["run", multicast_str, "--reactor", "Router", "--threads=", diag_mode],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &[
                    "run",
                    frame_str,
                    "--entry",
                    "build_and_verify_frame",
                    "--arg",
                    "41",
                    "--threads",
                    "2",
                    diag_mode,
                ],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["emit-c", multicast_str, "--threads", "2", diag_mode],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not library mode\n",
            ),
            (
                &[
                    "emit-c",
                    frame_str,
                    "--entry",
                    "build_and_verify_frame",
                    "--arg",
                    "41",
                    "--threads",
                    "2",
                    diag_mode,
                ],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["check", multicast_str, "--threads", "2", diag_mode],
                "CLI ERROR: unknown option `--threads` for `laminar check`\n",
            ),
            (
                &["verify", multicast_str, "--threads", "2", diag_mode],
                "CLI ERROR: unknown option `--threads` for `laminar verify`\n",
            ),
            (
                &["emit-lpvm", multicast_str, "--threads", "2", diag_mode],
                "CLI ERROR: unknown option `--threads` for `laminar emit-lpvm`\n",
            ),
        ];

        for &(args, expected_err) in bad_cases {
            let out = Command::new(bin)
                .args(args)
                .output()
                .expect("spawn invalid --threads");
            assert_eq!(out.status.code(), Some(2), "expected exit 2 for {args:?}");
            assert!(
                out.stdout.is_empty(),
                "expected empty stdout for {args:?}, got {}",
                String::from_utf8_lossy(&out.stdout)
            );
            assert_eq!(
                String::from_utf8(out.stderr).expect("utf8 stderr"),
                expected_err,
                "unexpected stderr for {args:?}"
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

const EPOCH_FRAME_COUNTER_2500_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

reactor FrameCounterDaemon {
  state ticks : Int = 0;
  output last_tag_byte : Int;
  logical action tick : 1 [min_delay: 1, min_spacing: 0, policy: Defer];

  reaction boot priority 1 (
    triggers: (startup),
    actions:  (tick : ActCap(1))
  ) -> 1 {
    schedule(~tick, 0);
  }

  reaction on_tick priority 2 (
    state:    ticks : Int / Int,
    triggers: (tick),
    effects:  (last_tag_byte : OutShare(Int)),
    actions:  (tick : ActCap(1))
  ) -> 1 {
    let b = alloc_buf(ticks);
    append_bytes(~b, b\"LAM\\x01\");
    let pkt = freeze_buf(b);
    let hdr = slice_bytes(pkt, 1, 4);
    if eq_bytes(hdr, b\"LAM\\x01\") {
      set(~last_tag_byte, get_byte(pkt, 0));
    } else {
      set(~last_tag_byte, 0);
    }
    if ticks < 2498 {
      ~ticks := ticks + 1;
      schedule(~tick, 0);
    } else {
      if ticks < 2499 {
        ~ticks := ticks + 1;
      } else {
        ()
      }
    }
  }
}
";

const EPOCH_PIPELINE_RELAY_2000_SRC: &str = "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;
extern proc len_bytes(s: !Bytes) -> Int;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

reactor PipelineRelay {
  state cached : Int * (!Bytes * !Bytes);
  output out_hdr : !Bytes;
  logical action pipe : !Bytes [min_delay: 1, min_spacing: 0, policy: Defer];

  reaction boot priority 1 (
    state:    cached : 1 / (Int * (!Bytes * !Bytes)),
    triggers: (startup),
    actions:  (pipe : ActCap(!Bytes))
  ) -> 1 {
    ~cached := (0, (b\"\", b\"\"));
    let b0 = alloc_buf(65);
    append_bytes(~b0, b\"HDR0PAY\");
    let f0 = freeze_buf(b0);
    schedule(~pipe, 0, f0);
  }

  reaction relay priority 2 (
    state:    cached : (Int * (!Bytes * !Bytes)) / (Int * (!Bytes * !Bytes)),
    triggers: (pkt : pipe),
    effects:  (out_hdr : OutShare(!Bytes)),
    actions:  (pipe : ActCap(!Bytes))
  ) -> 1 {
    let (step_cnt, _old_pair) = cached;
    if len_bytes(pkt) >= 8 {
      let hdr = slice_bytes(pkt, 0, 4);
      let tail = slice_bytes(pkt, 4, 4);
      let nil = slice_bytes(pkt, 0, 0);
      let _ = eq_bytes(nil, b\"\");
      set(~out_hdr, hdr);
      let e = alloc_buf(1);
      append_bytes(~e, b\"TMP\");
      let tmp = freeze_buf(e);
      let _ = len_bytes(tmp);
      if step_cnt < 1998 {
        ~cached := (step_cnt + 1, (hdr, tail));
        let next_b = alloc_buf(get_byte(hdr, 0));
        append_bytes(~next_b, b\"HDR1PAY\");
        let next_pkt = freeze_buf(next_b);
        schedule(~pipe, 0, next_pkt);
      } else {
        if step_cnt < 1999 {
          ~cached := (step_cnt + 1, (hdr, tail));
        } else {
          ~cached := (step_cnt, (hdr, tail));
        }
      }
    } else {
      ~cached := (step_cnt, (b\"\", b\"\"));
    }
  }
}
";

#[derive(Debug)]
struct ParsedEpochStats {
    sweeps: u64,
    live_slabs: usize,
    peak_slabs: usize,
    live_words: usize,
    peak_words: usize,
    live_bytes: usize,
    peak_bytes: usize,
    total_alloc: u64,
    total_freed: u64,
}

fn parse_epoch_stats_line(stderr: &str) -> ParsedEpochStats {
    let lines: Vec<&str> = stderr.lines().collect();
    assert_eq!(
        lines.len(),
        1,
        "expected exactly 1 LAMINAR EPOCH STATS line on stderr, got:\n{stderr}"
    );
    let body = lines[0]
        .strip_prefix("LAMINAR EPOCH STATS: ")
        .unwrap_or_else(|| panic!("unexpected epoch stats prefix: {}", lines[0]));

    let mut kv = std::collections::BTreeMap::new();
    for tok in body.split_whitespace() {
        let (k, v) = tok
            .split_once('=')
            .unwrap_or_else(|| panic!("malformed epoch stats token `{tok}` in `{body}`"));
        kv.insert(k, v);
    }

    let get_u64 = |k: &str| -> u64 {
        kv.get(k)
            .unwrap_or_else(|| panic!("missing `{k}` in `{body}`"))
            .parse::<u64>()
            .unwrap_or_else(|e| panic!("bad u64 for `{k}`: {e}"))
    };
    let get_usize = |k: &str| -> usize {
        kv.get(k)
            .unwrap_or_else(|| panic!("missing `{k}` in `{body}`"))
            .parse::<usize>()
            .unwrap_or_else(|e| panic!("bad usize for `{k}`: {e}"))
    };

    ParsedEpochStats {
        sweeps: get_u64("sweeps"),
        live_slabs: get_usize("live_slabs"),
        peak_slabs: get_usize("peak_slabs"),
        live_words: get_usize("live_words"),
        peak_words: get_usize("peak_words"),
        live_bytes: get_usize("live_bytes"),
        peak_bytes: get_usize("peak_bytes"),
        total_alloc: get_u64("total_alloc"),
        total_freed: get_u64("total_freed"),
    }
}

fn compile_c99_binary(dir: &std::path::Path, name: &str, c_src: &str) -> std::path::PathBuf {
    let sub = dir.join(name);
    fs::create_dir_all(&sub).expect("create c99 build subdir");
    let c_path = sub.join("main.c");
    let out_bin = sub.join("prog");
    fs::write(&c_path, c_src).expect("write c99 source");

    let cc_out = Command::new("cc")
        .args([
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-O2",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&out_bin)
        .output()
        .expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "cc failed for `{name}`:\nstderr:\n{}\n--- C99 ---\n{c_src}",
        String::from_utf8_lossy(&cc_out.stderr),
    );
    out_bin
}

#[test]
fn laminar_emit_c_multi_thousand_step_epoch_reclamation_bounded_heap_e2e() {
    let tmp_dir = std::env::temp_dir().join(format!("laminar_epoch_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");

    // 1. `FrameCounterDaemon` (`2500` superdense tag steps, `specs/014` POS-01):
    //    ephemeral dynamic `!Bytes` frames allocated & swept every tag step.
    let counter_path = tmp_dir.join("frame_counter_daemon.lam");
    fs::write(&counter_path, EPOCH_FRAME_COUNTER_2500_SRC)
        .expect("write frame_counter_daemon.lam");

    let counter_run = Command::new(bin)
        .args([
            "run",
            counter_path.to_str().unwrap(),
            "--reactor",
            "FrameCounterDaemon",
            "--steps",
            "2500",
            "--strict-i64",
        ])
        .output()
        .expect("run FrameCounterDaemon");
    assert_eq!(counter_run.status.code(), Some(0), "{counter_run:?}");
    assert!(counter_run.stderr.is_empty());
    let counter_run_out = String::from_utf8(counter_run.stdout).expect("utf8 stdout");
    assert!(counter_run_out.contains("OK: FrameCounterDaemon completed 2500 tag step(s) through (2499, 0)"));
    assert!(counter_run_out.contains("state ticks = 2499"));
    assert!(counter_run_out.contains("live_bufs = 0, leaked = 0"));

    let counter_emit = Command::new(bin)
        .args([
            "emit-c",
            counter_path.to_str().unwrap(),
            "--reactor",
            "FrameCounterDaemon",
            "--steps",
            "2500",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c FrameCounterDaemon");
    assert_eq!(counter_emit.status.code(), Some(0), "{counter_emit:?}");
    assert!(counter_emit.stderr.is_empty());
    let counter_c_src = String::from_utf8(counter_emit.stdout).expect("utf8 c99");
    let counter_bin = compile_c99_binary(&tmp_dir, "frame_counter_2500", &counter_c_src);

    // Default native execution (without `LAMINAR_TRACE_EPOCHS`):
    // byte-for-byte identical `stdout` to `laminar run` with empty `stderr`!
    let counter_default = Command::new(&counter_bin)
        .env_remove("LAMINAR_TRACE_EPOCHS")
        .output()
        .expect("run FrameCounterDaemon native default");
    assert_eq!(counter_default.status.code(), Some(0));
    assert!(counter_default.stderr.is_empty());
    assert_eq!(
        String::from_utf8(counter_default.stdout).expect("utf8 stdout"),
        counter_run_out
    );

    // Traced native execution (`LAMINAR_TRACE_EPOCHS=1`):
    // identical `stdout`, bounded O(1) `live_slabs`/`peak_slabs`/`live_bytes`/`peak_bytes`,
    // and linear `total_freed == 2499` across 2500 tags!
    let counter_traced = Command::new(&counter_bin)
        .env("LAMINAR_TRACE_EPOCHS", "1")
        .output()
        .expect("run FrameCounterDaemon native traced");
    assert_eq!(counter_traced.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(counter_traced.stdout).expect("utf8 stdout"),
        counter_run_out
    );
    let counter_stats =
        parse_epoch_stats_line(&String::from_utf8(counter_traced.stderr).expect("utf8 stderr"));
    assert_eq!(counter_stats.sweeps, 2500);
    assert_eq!(counter_stats.live_slabs, 0);
    assert_eq!(counter_stats.peak_slabs, 1);
    assert_eq!(counter_stats.live_words, 0);
    assert_eq!(counter_stats.peak_words, 5);
    assert_eq!(counter_stats.live_bytes, 0);
    assert_eq!(counter_stats.peak_bytes, 64);
    assert_eq!(counter_stats.total_alloc, 2499);
    assert_eq!(counter_stats.total_freed, 2499);

    // 2. `PipelineRelay` (`2000` superdense tag steps, `specs/014` POS-02):
    //    persistent nested composite `Int * (!Bytes * !Bytes)` state, queued `Q_E` `!Bytes`
    //    payloads, sub-slices, empty slices, and retained final root output `!Bytes`.
    let relay_path = tmp_dir.join("pipeline_relay.lam");
    fs::write(&relay_path, EPOCH_PIPELINE_RELAY_2000_SRC).expect("write pipeline_relay.lam");

    let relay_run = Command::new(bin)
        .args([
            "run",
            relay_path.to_str().unwrap(),
            "--reactor",
            "PipelineRelay",
            "--steps",
            "2000",
            "--strict-i64",
        ])
        .output()
        .expect("run PipelineRelay");
    assert_eq!(relay_run.status.code(), Some(0), "{relay_run:?}");
    assert!(relay_run.stderr.is_empty());
    let relay_run_out = String::from_utf8(relay_run.stdout).expect("utf8 stdout");
    assert!(relay_run_out.contains("OK: PipelineRelay completed 2000 tag step(s) through (1999, 0)"));
    assert!(relay_run_out.contains("state cached = (1999, (b\"AHDR\", b\"1PAY\"))"));
    assert!(relay_run_out.contains("last output out_hdr = Present(b\"AHDR\")"));
    assert!(relay_run_out.contains("live_bufs = 0, leaked = 0"));

    let relay_emit = Command::new(bin)
        .args([
            "emit-c",
            relay_path.to_str().unwrap(),
            "--reactor",
            "PipelineRelay",
            "--steps",
            "2000",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c PipelineRelay");
    assert_eq!(relay_emit.status.code(), Some(0), "{relay_emit:?}");
    assert!(relay_emit.stderr.is_empty());
    let relay_c_src = String::from_utf8(relay_emit.stdout).expect("utf8 c99");
    let relay_bin = compile_c99_binary(&tmp_dir, "pipeline_relay_2000", &relay_c_src);

    let relay_default = Command::new(&relay_bin)
        .env_remove("LAMINAR_TRACE_EPOCHS")
        .output()
        .expect("run PipelineRelay native default");
    assert_eq!(relay_default.status.code(), Some(0));
    assert!(relay_default.stderr.is_empty());
    assert_eq!(
        String::from_utf8(relay_default.stdout).expect("utf8 stdout"),
        relay_run_out
    );

    let relay_traced = Command::new(&relay_bin)
        .env("LAMINAR_TRACE_EPOCHS", "1")
        .output()
        .expect("run PipelineRelay native traced");
    assert_eq!(relay_traced.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(relay_traced.stdout).expect("utf8 stdout"),
        relay_run_out
    );
    let relay_stats =
        parse_epoch_stats_line(&String::from_utf8(relay_traced.stderr).expect("utf8 stderr"));
    assert_eq!(relay_stats.sweeps, 2000);
    assert_eq!(relay_stats.live_slabs, 1);
    assert_eq!(relay_stats.peak_slabs, 4);
    assert_eq!(relay_stats.live_words, 8);
    assert_eq!(relay_stats.peak_words, 28);
    assert_eq!(relay_stats.live_bytes, 64);
    assert_eq!(relay_stats.peak_bytes, 224);
    assert_eq!(relay_stats.total_alloc, 3998);
    assert_eq!(relay_stats.total_freed, 3997);
    assert_eq!(
        relay_stats.total_alloc - relay_stats.total_freed,
        relay_stats.live_slabs as u64
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn laminar_horizon6_adt_diagnostics_text_and_json_e2e() {
    let tmp_dir =
        std::env::temp_dir().join(format!("laminar_h6_adt_diag_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");

    let cases: &[(&str, &str, &[&str])] = &[
        (
            "nonexhaustive.lam",
            "\
extern proc checksum_and_free(b: Buf) -> Int;
enum WireMsg { Ping, Data(Int, Buf), Fault { code: Int, reason: !Bytes } }
proc bad_consume(m: WireMsg) -> Int {
  match m {
    WireMsg::Ping => 0,
    WireMsg::Data(seq, b) => seq + checksum_and_free(b),
  }
}
",
            &["E-ADT-NONEXHAUSTIVE-MATCH"],
        ),
        (
            "redundant_arm.lam",
            "\
enum Color { Red, Green, Blue }
proc score(c: Color) -> Int {
  match c {
    Color::Red => 1,
    _ => 0,
    Color::Blue => 2,
  }
}
",
            &["E-ADT-REDUNDANT-ARM"],
        ),
        (
            "linear_field_drop.lam",
            "\
struct Frame { magic: Int, body: Buf }
proc leak_body(f: Frame) -> Int {
  f.magic
}
",
            &["E-ADT-LINEAR-FIELD-DROP"],
        ),
        (
            "linear_shared.lam",
            "\
struct Frame { magic: Int, body: Buf }
proc bad_share(f: !Frame) -> Int {
  0
}
",
            &["E-ADT-LINEAR-SHARED"],
        ),
        (
            "recursive_adt.lam",
            "\
struct Node { val: Int, next: Link }
enum Link { End, Cons(Node) }
proc id(x: Int) -> Int { x }
",
            &["E-ADT-RECURSIVE-TYPE"],
        ),
        (
            "nominal_mismatch.lam",
            "\
struct Meters  { val: Int }
struct Seconds { val: Int }
proc wait(t: Seconds) -> Int { t.val }
proc bad_call(d: Meters) -> Int {
  wait(d)
}
",
            &["E-ADT-TYPE-MISMATCH"],
        ),
        (
            "field_and_arity.lam",
            "\
struct Point { x: Int, y: Int }
enum PairMsg { Two(Int, Int) }
proc wrong(p: Point, m: PairMsg) -> Int {
  let a = p.z;
  match m {
    PairMsg::Two(only_one) => a + only_one,
  }
}
",
            &["E-ADT-UNKNOWN-FIELD", "E-ADT-ARITY-MISMATCH"],
        ),
    ];

    for &(fname, src, expected_codes) in cases {
        let path = tmp_dir.join(fname);
        fs::write(&path, src).expect("write adt diag fixture");

        // Text diagnostic mode
        let text_out = Command::new(bin)
            .args(["check", path.to_str().unwrap(), "--diagnostics=text"])
            .output()
            .expect("spawn laminar check text");
        assert_eq!(
            text_out.status.code(),
            Some(1),
            "expected exit 1 for {fname}, got: {text_out:?}"
        );
        assert!(text_out.stderr.is_empty(), "non-empty stderr for {fname}");
        let text_s = String::from_utf8(text_out.stdout).expect("utf8 text");
        assert!(
            text_s.contains("repair:"),
            "expected repair hint in text output for {fname}:\n{text_s}"
        );
        for &code in expected_codes {
            assert!(
                text_s.contains(&format!("FAIL [{code}]")),
                "expected `FAIL [{code}]` in text output for {fname}:\n{text_s}"
            );
        }

        // JSONL diagnostic mode
        let json_out = Command::new(bin)
            .args(["check", path.to_str().unwrap(), "--diagnostics=json"])
            .output()
            .expect("spawn laminar check json");
        assert_eq!(
            json_out.status.code(),
            Some(1),
            "expected exit 1 (json) for {fname}, got: {json_out:?}"
        );
        assert!(json_out.stderr.is_empty(), "non-empty stderr for {fname}");
        let json_s = String::from_utf8(json_out.stdout).expect("utf8 json");
        let lines: Vec<&str> = json_s.lines().collect();
        assert_eq!(
            lines.len(),
            expected_codes.len(),
            "unexpected JSONL count for {fname}:\n{json_s}"
        );
        for &code in expected_codes {
            assert!(
                lines
                    .iter()
                    .any(|line| line.starts_with(&format!("{{\"code\":\"{code}\""))),
                "expected JSONL diagnostic for `{code}` in {fname}:\n{json_s}"
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn laminar_horizon6_builtin_shadow_and_strict_i64_c99_differential_e2e() {
    use laminar_core::PlainType;
    use laminar_lpvm::{frozen_bytes_type, ExternSig, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW};
    use laminar_pipeline::{render_diagnostics, DiagnosticFormat};

    // 1. `HostRegistry` rejects shadowing all four Horizon-6 pure builtins with
    //    `E-FFI-BUILTIN-SHADOW` (rendering cleanly in text and JSONL).
    let shadow_sigs = [
        ExternSig::new(
            "wrapping_add_i64",
            vec![PlainType::int(), PlainType::int()],
            vec![PlainType::int()],
        ),
        ExternSig::new(
            "wrapping_sub_i64",
            vec![PlainType::int(), PlainType::int()],
            vec![PlainType::int()],
        ),
        ExternSig::new(
            "wrapping_mul_i64",
            vec![PlainType::int(), PlainType::int()],
            vec![PlainType::int()],
        ),
        ExternSig::new(
            "compact_bytes",
            vec![frozen_bytes_type()],
            vec![frozen_bytes_type()],
        ),
    ];

    for sig in shadow_sigs {
        let name = sig.name.clone();
        let mut host = HostRegistry::new();
        let diag = *host
            .register_raw(sig, HostPurity::Pure, |_ctx, args| Ok(vec![args[0].clone()]))
            .expect_err("builtin shadowing must be rejected");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW, "builtin `{name}`");
        let text = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::Text);
        assert!(text.contains(&format!("FAIL [{E_FFI_BUILTIN_SHADOW}]")));
        assert!(text.contains(&name));
        let json = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::JsonLines);
        assert!(json.starts_with(&format!("{{\"code\":\"{E_FFI_BUILTIN_SHADOW}\"")));
        assert!(json.contains(&name));
    }

    // 2. All four Horizon-6 builtins run with an empty `HostRegistry` (zero
    //    `E-FFI-UNBOUND-EXTERN`), including across `--threads 2` parallel reactors.
    let builtin_reactor_src = "\
extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
extern proc wrapping_sub_i64(a: Int, b: Int) -> Int;
extern proc wrapping_mul_i64(a: Int, b: Int) -> Int;
extern proc compact_bytes(s: !Bytes) -> !Bytes;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;
extern proc len_bytes(s: !Bytes) -> Int;

reactor Worker {
  state acc : Int = 0;
  output digest : Int;
  reaction boot priority 1 (
    state:    acc : Int / Int,
    triggers: (startup),
    effects:  (digest : OutShare(Int))
  ) -> 1 {
    let sub = compact_bytes(slice_bytes(b\"LAM\\x01payload\", 0, 4));
    let s1 = wrapping_add_i64(acc, len_bytes(sub));
    let s2 = wrapping_mul_i64(s1, 31);
    let s3 = wrapping_sub_i64(s2, 1);
    ~acc := s3;
    set(~digest, s3);
  }
}

reactor DualBuiltin {
  output a : Int;
  output b : Int;
  child w1 = Worker;
  child w2 = Worker;
  connect w1.digest -> a;
  connect w2.digest -> b;
}
";
    for threads in ["1", "2"] {
        let mut empty_host = HostRegistry::empty();
        let outcome = laminar_cli::run_cli_with_host(
            [
                "run",
                "dual_builtin.lam",
                "--reactor",
                "DualBuiltin",
                "--steps",
                "2",
                "--threads",
                threads,
                "--strict-i64",
            ],
            |_| Ok(builtin_reactor_src.to_string()),
            &mut empty_host,
        );
        assert_eq!(outcome.exit_code, 0, "threads={threads}: {outcome:?}");
        assert!(outcome.stderr.is_empty());
        assert!(outcome.stdout.contains("last output a = Present(123)"));
        assert!(outcome.stdout.contains("last output b = Present(123)"));
    }

    // 3. Multi-file ADT package (`--package-root`) + wrapping/compact/mutual-TCO
    //    differential `--strict-i64` `laminar run` vs `laminar emit-c` C99 execution.
    let tmp_dir =
        std::env::temp_dir().join(format!("laminar_h6_c99_diff_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    let pkg_dir = tmp_dir.join("pkg");
    let cmd_dir = tmp_dir.join("cmd");
    fs::create_dir_all(&pkg_dir).expect("create pkg dir");
    fs::create_dir_all(&cmd_dir).expect("create cmd dir");

    let bin = env!("CARGO_BIN_EXE_laminar");

    fs::write(
        pkg_dir.join("proto.lam"),
        "\
extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
extern proc wrapping_mul_i64(a: Int, b: Int) -> Int;
extern proc compact_bytes(s: !Bytes) -> !Bytes;
extern proc len_bytes(s: !Bytes) -> Int;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

struct Packet {
  tag: Int,
  body: !Bytes,
}

enum DecodeResult {
  Empty,
  Ready(Packet),
}

proc wrap_packet(tag: Int, body: !Bytes) -> DecodeResult {
  if len_bytes(body) == 0 {
    DecodeResult::Empty
  } else {
    let detached = compact_bytes(body);
    DecodeResult::Ready(Packet { tag, body: detached })
  }
}

proc score_packet(res: DecodeResult) -> Int {
  match res {
    DecodeResult::Empty => 0,
    DecodeResult::Ready(pkt) => {
      let Packet { tag, body } = pkt;
      let n = len_bytes(body);
      if n > 0 {
        let first = get_byte(body, 0);
        wrapping_add_i64(wrapping_mul_i64(tag, 1000), wrapping_add_i64(n, first))
      } else {
        wrapping_mul_i64(tag, 1000)
      }
    },
  }
}
",
    )
    .expect("write proto.lam");

    let app_path = cmd_dir.join("app.lam");
    fs::write(
        &app_path,
        "\
import \"../pkg/proto.lam\" exposing (DecodeResult, Packet, wrap_packet, score_packet);
extern proc wrapping_add_i64(a: Int, b: Int) -> Int;

requires  0 <= hops && hops <= 200000
decreases hops
proc hop_even(hops: Int, acc: Int) -> Int {
  if hops == 0 {
    acc
  } else {
    hop_odd(hops - 1, wrapping_add_i64(acc, 2))
  }
}

requires  0 <= hops && hops <= 200000
decreases hops
proc hop_odd(hops: Int, acc: Int) -> Int {
  if hops == 0 {
    acc
  } else {
    hop_even(hops - 1, wrapping_add_i64(acc, 3))
  }
}

requires 0 <= hops && hops <= 200000
proc process_and_walk(tag: Int, body: !Bytes, hops: Int) -> Int {
  let decoded = wrap_packet(tag, body);
  let base = score_packet(decoded);
  hop_even(hops, base)
}
",
    )
    .expect("write app.lam");

    // Differential `run` vs `emit-c --strict-i64` at `hops = 100`
    let run_out = Command::new(bin)
        .args([
            "run",
            app_path.to_str().unwrap(),
            "--package-root",
            tmp_dir.to_str().unwrap(),
            "--entry",
            "process_and_walk",
            "--arg",
            "7",
            "--arg",
            "b\"LAM\"",
            "--arg",
            "100",
            "--strict-i64",
        ])
        .output()
        .expect("spawn h6 multi-file run");
    assert_eq!(run_out.status.code(), Some(0), "{run_out:?}");
    assert!(run_out.stderr.is_empty());
    let run_s = String::from_utf8(run_out.stdout).expect("utf8 run stdout");
    // base = 7*1000 + (3 + 'L'(76)) = 7079; 100 hops = 50*(2+3) = 250; total = 7329
    assert!(run_s.contains("outputs = [7329]"), "run stdout:\n{run_s}");

    let emit_out = Command::new(bin)
        .args([
            "emit-c",
            app_path.to_str().unwrap(),
            "--package-root",
            tmp_dir.to_str().unwrap(),
            "--entry",
            "process_and_walk",
            "--arg",
            "7",
            "--arg",
            "b\"LAM\"",
            "--arg",
            "100",
            "--strict-i64",
        ])
        .output()
        .expect("spawn h6 multi-file emit-c");
    assert_eq!(emit_out.status.code(), Some(0), "{emit_out:?}");
    assert!(emit_out.stderr.is_empty());
    let c_src = String::from_utf8(emit_out.stdout).expect("utf8 c99");
    assert!(c_src.contains("lam_tco_run_0("));
    assert!(c_src.contains("lam_bytes_compact("));

    let (rc, c_out, c_err) =
        compile_and_run_c99(&tmp_dir, "h6_multifile_diff", &[("main.c", &c_src)]);
    assert_eq!(rc, 0, "stderr: {c_err}");
    assert!(c_err.is_empty());
    assert_eq!(
        c_out.lines().skip(1).collect::<Vec<_>>(),
        run_s.lines().skip(1).collect::<Vec<_>>()
    );

    // 4. Soundness check: assuming monotonicity `y > x` on `wrapping_add_i64(x, 1)`
    //    is rejected statically with `E-VERIFY-UNPROVEN-ASSERT` under `--strict-i64`.
    let bad_wrap_path = tmp_dir.join("bad_wrap_assert.lam");
    fs::write(
        &bad_wrap_path,
        "\
extern proc wrapping_add_i64(a: Int, b: Int) -> Int;
proc bad_wrap_monotone(x: Int) -> Int {
  let y = wrapping_add_i64(x, 1);
  assert y > x;
  y
}
",
    )
    .expect("write bad_wrap_assert.lam");
    let bad_wrap = Command::new(bin)
        .args(["verify", bad_wrap_path.to_str().unwrap(), "--strict-i64"])
        .output()
        .expect("spawn verify bad_wrap_assert");
    assert_eq!(bad_wrap.status.code(), Some(1));
    assert!(bad_wrap.stderr.is_empty());
    let bad_wrap_s = String::from_utf8(bad_wrap.stdout).expect("utf8 stdout");
    assert!(
        bad_wrap_s.contains("E-VERIFY-UNPROVEN-ASSERT"),
        "expected E-VERIFY-UNPROVEN-ASSERT:\n{bad_wrap_s}"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

fn compile_c99_binary_with_flags(
    dir: &std::path::Path,
    name: &str,
    c_src: &str,
    pthread: bool,
) -> std::path::PathBuf {
    let sub = dir.join(name);
    fs::create_dir_all(&sub).expect("create c99 build subdir");
    let c_path = sub.join("main.c");
    let out_bin = sub.join("prog");
    fs::write(&c_path, c_src).expect("write c99 source");

    let mut cmd = Command::new("cc");
    cmd.args([
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-pedantic",
        "-O2",
    ]);
    if pthread {
        cmd.arg("-pthread");
    }
    let cc_out = cmd
        .arg(&c_path)
        .arg("-o")
        .arg(&out_bin)
        .output()
        .expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "cc failed for `{name}` (pthread={pthread}):\nstderr:\n{}\n--- C99 ---\n{c_src}",
        String::from_utf8_lossy(&cc_out.stderr),
    );
    out_bin
}

#[test]
fn laminar_horizon7_emit_c_threads_slab_pool_and_monitored_ffi_e2e() {
    let tmp_dir =
        std::env::temp_dir().join(format!("laminar_h7_emit_c_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");
    let router_path = tmp_dir.join("multicast_router.lam");
    fs::write(&router_path, MULTICAST_ROUTER_POS01_SRC).expect("write multicast_router.lam");
    let router_str = router_path.to_str().unwrap();

    let counter_path = tmp_dir.join("frame_counter_daemon.lam");
    fs::write(&counter_path, EPOCH_FRAME_COUNTER_2500_SRC).expect("write frame_counter_daemon.lam");
    let counter_str = counter_path.to_str().unwrap();

    // 1. Subprocess exit-code-`2` flag validation in both text and JSONL modes.
    for diag_mode in ["--diagnostics=text", "--diagnostics=json"] {
        let bad_cases: &[(&[&str], &str)] = &[
            (
                &["emit-c", router_str, "--reactor", "Router", "--threads", "0", diag_mode],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["emit-c", router_str, "--reactor", "Router", "--threads=257", diag_mode],
                "CLI ERROR: invalid --threads 257 (expected positive integer in 1..=256)\n",
            ),
            (
                &["emit-c", router_str, "--reactor", "Router", "--threads", "abc", diag_mode],
                "CLI ERROR: invalid --threads abc (expected positive integer in 1..=256)\n",
            ),
            (
                &["emit-c", router_str, "--reactor", "Router", diag_mode, "--threads"],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["emit-c", router_str, "--reactor", "Router", "--threads=", diag_mode],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["emit-c", router_str, "--threads", "4", diag_mode],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not library mode\n",
            ),
            (
                &["check", router_str, "--slab-pool", diag_mode],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["verify", router_str, "--slab-pool", diag_mode],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["emit-lpvm", router_str, "--slab-pool", diag_mode],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["run", router_str, "--reactor", "Router", "--slab-pool", diag_mode],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["check", router_str, "--monitored-ffi", diag_mode],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar check`\n",
            ),
            (
                &["verify", router_str, "--monitored-ffi", diag_mode],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar verify`\n",
            ),
            (
                &["emit-lpvm", router_str, "--monitored-ffi", diag_mode],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar emit-lpvm`\n",
            ),
            (
                &["run", router_str, "--reactor", "Router", "--monitored-ffi", diag_mode],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar run`\n",
            ),
            (
                &["emit-c", router_str, "--no-verify", "--strict-i64", diag_mode],
                "CLI ERROR: cannot combine `--strict-i64` with `--no-verify` on `laminar emit-c` (Stage-5 `Oct_≠` verification is disabled)\n",
            ),
        ];

        for &(args, expected_err) in bad_cases {
            let out = Command::new(bin)
                .args(args)
                .output()
                .expect("spawn invalid h7 flag");
            assert_eq!(out.status.code(), Some(2), "expected exit 2 for {args:?}");
            assert!(out.stdout.is_empty(), "expected empty stdout for {args:?}");
            assert_eq!(
                String::from_utf8(out.stderr).expect("utf8 stderr"),
                expected_err,
                "args={args:?}"
            );
        }
    }

    // 2. `emit-c --reactor Router --threads 1` (zero pthread) vs `--threads 4 --slab-pool`
    //    (POSIX `pthread`) byte-identical to `laminar run --threads 1/4`.
    let run_out = Command::new(bin)
        .args(["run", router_str, "--reactor", "Router", "--steps", "4", "--threads", "4"])
        .output()
        .expect("run Router t4");
    assert_eq!(run_out.status.code(), Some(0));
    let expected_router = String::from_utf8(run_out.stdout).expect("utf8");

    let c_t1 = Command::new(bin)
        .args(["emit-c", router_str, "--reactor", "Router", "--steps", "4", "--threads", "1"])
        .output()
        .expect("emit-c Router t1");
    assert_eq!(c_t1.status.code(), Some(0));
    let c_t1_src = String::from_utf8(c_t1.stdout).expect("utf8");
    assert!(!c_t1_src.contains("_POSIX_C_SOURCE"));
    assert!(!c_t1_src.contains("<pthread.h>"));
    assert!(!c_t1_src.contains("pthread_"));
    let t1_bin = compile_c99_binary_with_flags(&tmp_dir, "router_t1", &c_t1_src, false);
    let t1_run = Command::new(&t1_bin).output().expect("exec router_t1");
    assert_eq!(t1_run.status.code(), Some(0));
    assert_eq!(String::from_utf8(t1_run.stdout).expect("utf8"), expected_router);

    let c_t4 = Command::new(bin)
        .args([
            "emit-c",
            router_str,
            "--reactor",
            "Router",
            "--steps",
            "4",
            "--threads",
            "4",
            "--slab-pool",
        ])
        .output()
        .expect("emit-c Router t4 slab-pool");
    assert_eq!(c_t4.status.code(), Some(0));
    let c_t4_src = String::from_utf8(c_t4.stdout).expect("utf8");
    assert!(c_t4_src.contains("#include <pthread.h>"));
    let t4_bin = compile_c99_binary_with_flags(&tmp_dir, "router_t4_pool", &c_t4_src, true);
    let t4_run = Command::new(&t4_bin)
        .env("LAMINAR_TRACE_EPOCHS", "1")
        .output()
        .expect("exec router_t4_pool");
    assert_eq!(t4_run.status.code(), Some(0));
    assert_eq!(String::from_utf8(t4_run.stdout).expect("utf8"), expected_router);
    let t4_stderr = String::from_utf8(t4_run.stderr).expect("utf8");
    assert!(t4_stderr.contains("LAMINAR EPOCH STATS:"));
    assert!(t4_stderr.contains("pool_hits="));
    assert!(t4_stderr.contains("pool_misses="));

    // 3. Single-threaded `--slab-pool` on 2,500-step `FrameCounterDaemon`:
    //    zero `pthread` symbols and exact steady-state warmup metrics (`pool_misses=2`, `pool_hits=4996`).
    let pool_emit = Command::new(bin)
        .args([
            "emit-c",
            counter_str,
            "--reactor",
            "FrameCounterDaemon",
            "--steps",
            "2500",
            "--slab-pool",
            "--strict-i64",
        ])
        .output()
        .expect("emit-c FrameCounterDaemon --slab-pool");
    assert_eq!(pool_emit.status.code(), Some(0));
    let pool_src = String::from_utf8(pool_emit.stdout).expect("utf8");
    assert!(!pool_src.contains("pthread_"));
    let pool_bin = compile_c99_binary_with_flags(&tmp_dir, "counter_2500_pool", &pool_src, false);
    let pool_run = Command::new(&pool_bin)
        .env("LAMINAR_TRACE_EPOCHS", "1")
        .output()
        .expect("exec counter_2500_pool");
    assert_eq!(pool_run.status.code(), Some(0));
    let pool_stderr = String::from_utf8(pool_run.stderr).expect("utf8");
    assert!(
        pool_stderr.contains("pool_hits=4996 pool_misses=2 pool_recycled=4998 pool_cached_slabs=2"),
        "unexpected pool telemetry:\n{pool_stderr}"
    );

    // 4. `emit-c --no-verify --monitored-ffi`: portable 65-bit `lam_i65_t` catches
    //    `INT64_MAX + 1 <= INT64_MAX` caller precondition violation without `__int128`.
    let i65_path = tmp_dir.join("i65_contract.lam");
    fs::write(
        &i65_path,
        "\
extern proc inc_bounded(x: Int) -> Int
  requires x + 1 <= 9223372036854775807
  ensures  result == x + 1;

proc call_inc(x: Int) -> Int {
  inc_bounded(x)
}
",
    )
    .expect("write i65_contract.lam");
    let i65_emit = Command::new(bin)
        .args([
            "emit-c",
            i65_path.to_str().unwrap(),
            "--no-verify",
            "--monitored-ffi",
        ])
        .output()
        .expect("emit-c i65 monitored");
    assert_eq!(i65_emit.status.code(), Some(0), "{i65_emit:?}");
    let mut i65_c = String::from_utf8(i65_emit.stdout).expect("utf8");
    assert!(!i65_c.contains("__int128"));
    i65_c.push_str(
        r#"
int64_t lam_ext_inc_bounded(int64_t x) {
    return x + INT64_C(1);
}
int main(void) {
    (void)lam_p_call_inc(INT64_MAX);
    return 0;
}
"#,
    );
    let (rc, out, err) = compile_and_run_c99(&tmp_dir, "i65_caller_trap", &[("main.c", &i65_c)]);
    assert_eq!(rc, 1, "expected caller i65 trap exit 1, stdout={out}");
    assert!(
        err.contains("LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (caller):"),
        "stderr={err}"
    );
    assert!(err.contains("9223372036854775808"), "expected exact i65 value in stderr:\n{err}");

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn laminar_horizon7_generic_adt_diagnostics_and_bitwise_shadow_e2e() {
    use laminar_core::PlainType;
    use laminar_lpvm::{ExternSig, HostPurity, HostRegistry, E_FFI_BUILTIN_SHADOW};
    use laminar_pipeline::{render_diagnostics, DiagnosticFormat};

    let tmp_dir =
        std::env::temp_dir().join(format!("laminar_h7_adt_diag_e2e_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin = env!("CARGO_BIN_EXE_laminar");

    // 1. All Horizon-7 generic ADT diagnostics in text + JSONL via subprocess `laminar check`.
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "bad_arity.lam",
            "\
struct Point { x: Int, y: Int }
enum Result(T, E) { Ok(T), Err(E) }
proc bad_types(a: Result(Int), b: Point(Int)) -> Int {
  let _ = Result::Ok(1);
  0
}
",
            &["E-ADT-TYPE-ARITY-MISMATCH"],
        ),
        (
            "dup_tparam.lam",
            "\
struct BadPair(A, A) {
  x: A,
  y: A,
}
",
            &["E-ADT-DUPLICATE-TYPE-PARAM"],
        ),
        (
            "unbound_tparam.lam",
            "\
struct BadUnbound(A) {
  x: A,
  y: B,
}
",
            &["E-ADT-UNBOUND-TYPE-PARAM"],
        ),
        (
            "poly_rec.lam",
            "\
struct Pair(A, B) { a: A, b: B }
enum Nest(T) {
  Leaf(T),
  Branch(Nest(Pair(T, T))),
}
",
            &["E-ADT-RECURSIVE-TYPE"],
        ),
        (
            "mono_blowup.lam",
            "\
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
",
            &["E-ADT-MONO-DEPTH"],
        ),
        (
            "linear_generic_bad.lam",
            "\
struct Pair(A, B) { first: A, second: B }
proc bad_share(p: !Pair(Int, Buf)) -> Int { p.first }
proc bad_drop(p: Pair(Int, Buf)) -> Int { p.first }
",
            &["E-ADT-LINEAR-SHARED", "E-ADT-LINEAR-FIELD-DROP"],
        ),
        (
            "nominal_generic_mismatch.lam",
            "\
struct Pair(A, B) { first: A, second: B }
struct Meters { raw: Int }
struct Seconds { raw: Int }
proc expect_sec(p: Pair(Seconds, Int)) -> Int { p.second }
proc bad_call(p: Pair(Meters, Int)) -> Int { expect_sec(p) }
",
            &["E-ADT-TYPE-MISMATCH"],
        ),
    ];

    for &(fname, src, expected_codes) in cases {
        let path = tmp_dir.join(fname);
        fs::write(&path, src).expect("write generic adt diag fixture");

        let text_out = Command::new(bin)
            .args(["check", path.to_str().unwrap(), "--diagnostics=text"])
            .output()
            .expect("spawn check text");
        assert_eq!(text_out.status.code(), Some(1), "fname={fname}: {text_out:?}");
        assert!(text_out.stderr.is_empty());
        let text_s = String::from_utf8(text_out.stdout).expect("utf8");
        for &code in expected_codes {
            assert!(
                text_s.contains(&format!("FAIL [{code}]")),
                "missing `FAIL [{code}]` in {fname}:\n{text_s}"
            );
        }

        let json_out = Command::new(bin)
            .args(["check", path.to_str().unwrap(), "--diagnostics=json"])
            .output()
            .expect("spawn check json");
        assert_eq!(json_out.status.code(), Some(1), "fname={fname}: {json_out:?}");
        assert!(json_out.stderr.is_empty());
        let json_s = String::from_utf8(json_out.stdout).expect("utf8");
        let lines: Vec<&str> = json_s.lines().collect();
        assert!(!lines.is_empty());
        for &code in expected_codes {
            assert!(
                lines
                    .iter()
                    .any(|line| line.starts_with(&format!("{{\"code\":\"{code}\""))),
                "missing JSONL `{code}` in {fname}:\n{json_s}"
            );
        }
    }

    // 2. All 6 Horizon-7 bitwise builtins rejected by `HostRegistry` with `E-FFI-BUILTIN-SHADOW`.
    for builtin in [
        "bitand_i64",
        "bitor_i64",
        "bitxor_i64",
        "shl_i64",
        "lshr_i64",
        "rotr_i64",
    ] {
        let sig = ExternSig::new(
            builtin,
            vec![PlainType::int(), PlainType::int()],
            vec![PlainType::int()],
        );
        let mut host = HostRegistry::new();
        let diag = *host
            .register_raw(sig, HostPurity::Pure, |_ctx, args| Ok(vec![args[0].clone()]))
            .expect_err("bitwise builtin shadowing must be rejected");
        assert_eq!(diag.code, E_FFI_BUILTIN_SHADOW, "builtin `{builtin}`");
        let txt = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::Text);
        assert!(txt.contains(&format!("FAIL [{E_FFI_BUILTIN_SHADOW}]")));
        assert!(txt.contains(builtin));
        let json = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::JsonLines);
        assert!(json.starts_with(&format!("{{\"code\":\"{E_FFI_BUILTIN_SHADOW}\"")));
    }

    // 3. Multi-file generic ADT package (`--package-root`) differential `run` vs `emit-c`.
    let pkg_dir = tmp_dir.join("pkg");
    let cmd_dir = tmp_dir.join("cmd");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::create_dir_all(&cmd_dir).unwrap();
    fs::write(
        pkg_dir.join("types.lam"),
        "\
struct Pair(A, B) { first: A, second: B }
enum Result(T, E) { Ok(T), Err(E) }
",
    )
    .unwrap();
    let app_path = cmd_dir.join("app.lam");
    fs::write(
        &app_path,
        "\
import \"../pkg/types.lam\" exposing (Pair, Result);
extern proc alloc_buf(seed: Int) -> Buf;
extern proc checksum_and_free(b: Buf) -> Int;

proc unwrap_pair_or_zero(r: Result(Pair(Int, Buf), Int)) -> Int {
  match r {
    Result::Ok(p) => {
      let Pair(Int, Buf) { first, second } = p;
      let s = checksum_and_free(second);
      if 0 <= first && first <= 1000 && 0 <= s && s <= 1000 {
        first + s
      } else {
        0
      }
    },
    Result::Err(_) => 0,
  }
}

proc run_pkg(ok: Bool) -> Int {
  if ok {
    let b = alloc_buf(40);
    unwrap_pair_or_zero(Result(Pair(Int, Buf), Int)::Ok(Pair(Int, Buf) { first: 2, second: b }))
  } else {
    unwrap_pair_or_zero(Result(Pair(Int, Buf), Int)::Err(500))
  }
}
",
    )
    .unwrap();

    for (arg, expected) in [("true", "outputs = [42]"), ("false", "outputs = [0]")] {
        let r_out = Command::new(bin)
            .args([
                "run",
                app_path.to_str().unwrap(),
                "--package-root",
                tmp_dir.to_str().unwrap(),
                "--entry",
                "run_pkg",
                "--arg",
                arg,
            ])
            .output()
            .expect("run generic pkg");
        assert_eq!(r_out.status.code(), Some(0), "arg={arg}: {r_out:?}");
        let r_s = String::from_utf8(r_out.stdout).expect("utf8");
        assert!(r_s.contains(expected), "arg={arg}: {r_s}");

        let c_out = Command::new(bin)
            .args([
                "emit-c",
                app_path.to_str().unwrap(),
                "--package-root",
                tmp_dir.to_str().unwrap(),
                "--entry",
                "run_pkg",
                "--arg",
                arg,
            ])
            .output()
            .expect("emit-c generic pkg");
        assert_eq!(c_out.status.code(), Some(0), "arg={arg}: {c_out:?}");
        let c_src = String::from_utf8(c_out.stdout).expect("utf8");
        let (rc, native_out, native_err) =
            compile_and_run_c99(&tmp_dir, &format!("gen_pkg_{arg}"), &[("main.c", &c_src)]);
        assert_eq!(rc, 0, "stderr: {native_err}");
        assert_eq!(
            native_out.lines().skip(1).collect::<Vec<_>>(),
            r_s.lines().skip(1).collect::<Vec<_>>()
        );
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}
