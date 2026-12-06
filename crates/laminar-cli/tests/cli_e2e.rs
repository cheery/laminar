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
