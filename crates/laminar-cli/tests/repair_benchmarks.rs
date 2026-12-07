//! Automated closed-loop agent repair benchmark harness (`C-043`,
//! `docs/roadmap.md` Bridge 3).
//!
//! Discovers every `.lam` file under `benchmarks/` via `CARGO_MANIFEST_DIR`,
//! enforces zero orphaned files and full 5-family coverage (`E-FLOW-*`,
//! `E-REACTOR-*`, `E-VERIFY-*`, `E-FFI-*`, `E-CODEGEN-*`), and verifies for
//! every case that:
//! 1. `broken.lam` fails with exit code `1` and exact structured diagnostics
//!    in BOTH `--diagnostics=text` and `--diagnostics=json` (strictly parsed
//!    as RFC 8259 JSON-Lines validating `code`, `location`, `violation`,
//!    `repair`, and `blind_spot` fields).
//! 2. `gold.lam` passes `laminar check`, `laminar verify --strict-i64`,
//!    `laminar emit-c --strict-i64` (`cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`),
//!    and `laminar run` (differential stdout match against native C99 for
//!    standalone cases and deterministic multi-thread execution for parallel
//!    host-FFI reactor cases).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use laminar_cli::run_cli_with_host;
use laminar_core::PlainType;
use laminar_lpvm::{ExternSig, HostPurity, HostRegistry, SharedBytes};
use laminar_pipeline::{render_diagnostics, DiagnosticFormat};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempBuildDir {
    dir: PathBuf,
}

impl TempBuildDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("laminar-bench-{tag}-{pid}-{seq}"));
        fs::create_dir_all(&dir).expect("create temp c99 build dir");
        Self { dir }
    }
}

impl Drop for TempBuildDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn benchmarks_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../benchmarks")
        .canonicalize()
        .expect("resolve ../../benchmarks from CARGO_MANIFEST_DIR")
}

fn laminar_bin() -> &'static str {
    env!("CARGO_BIN_EXE_laminar")
}

fn collect_lam_files(root: &Path, dir: &Path, out: &mut BTreeSet<String>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read benchmarks dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_lam_files(root, &path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("lam") {
            let rel = path
                .strip_prefix(root)
                .expect("strip benchmarks root")
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel);
        }
    }
}

fn run_laminar_bin(args: &[String]) -> (i32, String, String) {
    let out = Command::new(laminar_bin())
        .args(args)
        .output()
        .expect("spawn laminar binary");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).expect("laminar stdout utf8"),
        String::from_utf8(out.stderr).expect("laminar stderr utf8"),
    )
}

fn compile_and_run_c99_with_flags(
    tag: &str,
    c_src: &str,
    pthread: bool,
) -> (i32, String, String) {
    let tmp = TempBuildDir::new(tag);
    let c_path = tmp.dir.join("main.c");
    let bin_path = tmp.dir.join("prog");
    fs::write(&c_path, c_src).expect("write emitted c99 source");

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
        .arg(&bin_path)
        .output()
        .expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "cc failed for `{tag}` (pthread={pthread}):\nstderr:\n{}\n--- C99 ---\n{c_src}",
        String::from_utf8_lossy(&cc_out.stderr),
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("execute compiled c99 binary");
    (
        run_out.status.code().unwrap_or(-1),
        String::from_utf8(run_out.stdout).expect("c99 stdout utf8"),
        String::from_utf8(run_out.stderr).expect("c99 stderr utf8"),
    )
}

fn compile_and_run_c99(tag: &str, c_src: &str) -> (i32, String, String) {
    compile_and_run_c99_with_flags(tag, c_src, false)
}

fn compile_c99_library_object(tag: &str, c_src: &str) {
    let tmp = TempBuildDir::new(tag);
    let c_path = tmp.dir.join("lib.c");
    let obj_path = tmp.dir.join("lib.o");
    fs::write(&c_path, c_src).expect("write library c99 source");

    let cc_out = Command::new("cc")
        .args([
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-O2",
            "-c",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .expect("invoke cc -c");
    assert!(
        cc_out.status.success(),
        "cc -c failed for library `{tag}`:\nstderr:\n{}\n--- C99 ---\n{c_src}",
        String::from_utf8_lossy(&cc_out.stderr),
    );
}

fn assert_elided_checked_arithmetic(tag: &str, c_src: &str) {
    let procs_marker = "/* Defined Laminar procedure return structs & forward prototypes */";
    let main_marker = "int main(void)";
    let start = c_src
        .find(procs_marker)
        .unwrap_or_else(|| panic!("expected `{procs_marker}` in emitted C99 for `{tag}`"));
    let tail = &c_src[start..];
    let end = tail.find(main_marker).unwrap_or(tail.len());
    let user_region = &tail[..end];

    for helper in [
        "lam_add_i64_checked(",
        "lam_sub_i64_checked(",
        "lam_mul_i64_checked(",
        "lam_div_i64_checked(",
    ] {
        assert!(
            !user_region.contains(helper),
            "`{tag}` verified under `--strict-i64` unexpectedly emitted `{helper}` in lowered procedures:\n{user_region}",
        );
    }
}

// ============================================================================
// Pure-`std` strict RFC 8259 JSON parser for validating `--diagnostics=json`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(input: &'a str) -> Result<JsonVal, String> {
        let mut p = Self {
            bytes: input.as_bytes(),
            pos: 0,
        };
        let val = p.parse_value()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!(
                "trailing characters at byte {} in `{input}`",
                p.pos
            ));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err("unexpected end of JSON input".to_string());
        };
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonVal::Str),
            b't' => self.expect_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_int().map(JsonVal::Int),
            other => Err(format!(
                "unexpected byte 0x{other:02x} at position {}",
                self.pos
            )),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("expected literal at byte {}", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == digits_start {
            return Err(format!("invalid integer at byte {start}"));
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("utf8 error in number: {e}"))?;
        s.parse::<i64>()
            .map_err(|e| format!("integer parse error `{s}`: {e}"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected `\"` at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(esc) = self.peek() else {
                    return Err("unterminated escape sequence in JSON string".to_string());
                };
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err("truncated \\uXXXX escape in JSON string".to_string());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|e| format!("invalid utf8 in \\u escape: {e}"))?;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|e| format!("invalid hex `{hex}` in \\u escape: {e}"))?;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| format!("invalid unicode scalar 0x{code:04x}"))?;
                        out.push(ch);
                        self.pos += 4;
                    }
                    other => {
                        return Err(format!("invalid JSON escape `\\{}`", other as char));
                    }
                }
            } else if b < 0x20 {
                return Err(format!(
                    "unescaped control character 0x{b:02x} in JSON string at byte {}",
                    self.pos
                ));
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|e| format!("invalid UTF-8 in JSON string: {e}"))?;
                let ch = tail.chars().next().expect("non-empty tail");
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                _ => return Err(format!("expected `,` or `]` at byte {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected `:` after key `{key}` at byte {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                _ => return Err(format!("expected `,` or `}}` at byte {}", self.pos)),
            }
        }
    }
}

#[derive(Debug)]
struct ParsedJsonDiagnostic {
    code: String,
    file: String,
    start_line: i64,
    start_col: i64,
    end_line: i64,
    end_col: i64,
    violation: String,
    repair: Vec<String>,
    blind_spot: Option<String>,
}

fn parse_jsonl_diagnostics(raw: &str, case_id: &str) -> Vec<ParsedJsonDiagnostic> {
    let lines: Vec<&str> = raw.lines().collect();
    assert!(
        !lines.is_empty(),
        "expected at least one JSONL diagnostic line for `{case_id}`, got empty stdout"
    );

    let mut out = Vec::with_capacity(lines.len());
    for (idx, line) in lines.iter().enumerate() {
        let val = JsonParser::parse(line).unwrap_or_else(|e| {
            panic!("invalid JSONL on line {} for `{case_id}`: {e}\nraw line: {line}", idx + 1)
        });
        let JsonVal::Object(obj) = val else {
            panic!("JSONL line {} for `{case_id}` is not a JSON object: {line}", idx + 1);
        };

        let code = match obj.get("code") {
            Some(JsonVal::Str(s)) => s.clone(),
            other => panic!("missing/non-string `code` on `{case_id}`: {other:?}"),
        };
        let loc_obj = match obj.get("location") {
            Some(JsonVal::Object(m)) => m,
            other => panic!("missing/non-object `location` on `{case_id}`: {other:?}"),
        };
        let file = match loc_obj.get("file") {
            Some(JsonVal::Str(s)) => s.clone(),
            other => panic!("missing/non-string `location.file` on `{case_id}`: {other:?}"),
        };
        let get_pos = |k: &str| -> i64 {
            match loc_obj.get(k) {
                Some(JsonVal::Int(n)) => *n,
                other => panic!("missing/non-int `location.{k}` on `{case_id}`: {other:?}"),
            }
        };
        let start_line = get_pos("start_line");
        let start_col = get_pos("start_col");
        let end_line = get_pos("end_line");
        let end_col = get_pos("end_col");

        let violation = match obj.get("violation") {
            Some(JsonVal::Str(s)) => s.clone(),
            other => panic!("missing/non-string `violation` on `{case_id}`: {other:?}"),
        };
        let repair = match obj.get("repair") {
            Some(JsonVal::Array(arr)) => arr
                .iter()
                .map(|item| match item {
                    JsonVal::Str(s) => s.clone(),
                    other => panic!("non-string entry in `repair` array on `{case_id}`: {other:?}"),
                })
                .collect::<Vec<_>>(),
            other => panic!("missing/non-array `repair` on `{case_id}`: {other:?}"),
        };
        let blind_spot = match obj.get("blind_spot") {
            Some(JsonVal::Null) => None,
            Some(JsonVal::Str(s)) => Some(s.clone()),
            other => panic!("invalid `blind_spot` field on `{case_id}`: {other:?}"),
        };

        out.push(ParsedJsonDiagnostic {
            code,
            file,
            start_line,
            start_col,
            end_line,
            end_col,
            violation,
            repair,
            blind_spot,
        });
    }
    out
}

// ============================================================================
// Benchmark Corpus Manifest & Host Fixtures
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HostFixture {
    None,
    ScorePacketInt,
    AuditSeqEffectRoot,
}

fn build_host_registry(fixture: HostFixture) -> HostRegistry {
    let mut host = HostRegistry::new();
    match fixture {
        HostFixture::None => {}
        HostFixture::ScorePacketInt => {
            host.register_sync_shared_bytes_to_int(
                "score_packet",
                HostPurity::Pure,
                |_ctx, pkt: SharedBytes| Ok(pkt.len() as i64 * 10),
            )
            .expect("register score_packet");
        }
        HostFixture::AuditSeqEffectRoot => {
            host.register_sync_int_to_int(
                "record_audit_seq",
                HostPurity::EffectRoot,
                |_ctx, seq: i64| Ok(seq + 1),
            )
            .expect("register record_audit_seq");
        }
    }
    host
}

#[derive(Clone, Copy, Debug)]
enum BrokenTrigger<'a> {
    Check,
    Verify { strict_i64: bool },
    RunProc { entry: &'a str, args: &'a [&'a str] },
    RunReactor { reactor: &'a str, steps: usize, threads: usize },
    EmitCLibrary,
    EmitCProc { entry: &'a str, args: &'a [&'a str] },
    EmitCReactor { reactor: &'a str, steps: usize, threads: usize },
    HostBuiltinShadow { builtin: &'a str },
}

#[derive(Clone, Copy, Debug)]
enum GoldRunSpec<'a> {
    StandaloneProc {
        entry: &'a str,
        args: &'a [&'a str],
        expected_substrings: &'a [&'a str],
        assert_no_checked_i64_ops: bool,
    },
    StandaloneReactor {
        reactor: &'a str,
        steps: usize,
        expected_substrings: &'a [&'a str],
        assert_no_checked_i64_ops: bool,
    },
    StandaloneParallelReactor {
        reactor: &'a str,
        steps: usize,
        threads: usize,
        expected_substrings: &'a [&'a str],
    },
    HostProc {
        entry: &'a str,
        args: &'a [&'a str],
        expected_substrings: &'a [&'a str],
    },
    HostReactorParallel {
        reactor: &'a str,
        steps: usize,
        expected_substrings: &'a [&'a str],
    },
}

struct BenchmarkCase<'a> {
    id: &'a str,
    family_prefix: &'a str,
    expected_code: &'a str,
    expected_violation_substr: &'a str,
    expected_repair_substr: &'a str,
    host_fixture: HostFixture,
    broken_trigger: BrokenTrigger<'a>,
    gold_strict_i64: bool,
    gold_run: GoldRunSpec<'a>,
}

const REQUIRED_FAMILIES: &[&str] = &[
    "E-FLOW-",
    "E-REACTOR-",
    "E-VERIFY-",
    "E-FFI-",
    "E-CODEGEN-",
    "E-ADT-",
];

const BENCHMARKS: &[BenchmarkCase<'static>] = &[
    // --- Family 1: E-FLOW-* ---
    BenchmarkCase {
        id: "flow/01_unconsumed_linear_buf",
        family_prefix: "E-FLOW-",
        expected_code: "E-FLOW-UNCONSUMED-LINEAR",
        expected_violation_substr: "exits its lexical scope without being consumed",
        expected_repair_substr: "consuming procedure",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "build_checksum",
            args: &["32"],
            expected_substrings: &[
                "outputs = [42]",
                "live_bufs = 0, frozen_bufs = 0, freed_bufs = 1",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "flow/02_use_after_consume",
        family_prefix: "E-FLOW-",
        expected_code: "E-FLOW-USE-AFTER-CONSUME",
        expected_violation_substr: "dead (`b†`)",
        expected_repair_substr: "remove the subsequent use of `b`",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "freeze_and_measure",
            args: &["7"],
            expected_substrings: &[
                "outputs = [2]",
                "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "flow/03_branch_linearity_mismatch",
        family_prefix: "E-FLOW-",
        expected_code: "E-FLOW-BRANCH-MISMATCH",
        expected_violation_substr: "remains live (`b: Buf`) in `else` branch",
        expected_repair_substr: "Consume `b` in the `else` branch",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "maybe_checksum",
            args: &["false", "37"],
            expected_substrings: &[
                "outputs = [0]",
                "live_bufs = 0, frozen_bufs = 0, freed_bufs = 1",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    // --- Family 2: E-REACTOR-* ---
    BenchmarkCase {
        id: "reactor/01_causality_cycle",
        family_prefix: "E-REACTOR-",
        expected_code: "E-REACTOR-CAUSALITY-CYCLE",
        expected_violation_substr: "cycle",
        expected_repair_substr: "logical action",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneReactor {
            reactor: "FeedbackLoop",
            steps: 5,
            expected_substrings: &[
                "OK: FeedbackLoop completed 4 tag step(s) through (3, 0)",
                "state a.ticks = 3",
                "state b.last = 3",
                "last output latest = Present(3)",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "reactor/02_linear_port_fanout",
        family_prefix: "E-REACTOR-",
        expected_code: "E-REACTOR-LINEAR-FANOUT",
        expected_violation_substr: "src.pkt",
        expected_repair_substr: "freeze_buf",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneReactor {
            reactor: "FanoutPipeline",
            steps: 2,
            expected_substrings: &[
                "OK: FanoutPipeline completed 1 tag step(s) through (0, 0)",
                "state c1.acc = 2",
                "state c2.acc = 2",
                "last output out_a = Present(2)",
                "last output out_b = Present(2)",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "reactor/03_physical_action_schedule",
        family_prefix: "E-REACTOR-",
        expected_code: "E-REACTOR-PHYSICAL-SCHEDULE",
        expected_violation_substr: "physical action",
        expected_repair_substr: "logical action pulse",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneReactor {
            reactor: "PulseDriver",
            steps: 3,
            expected_substrings: &[
                "OK: PulseDriver completed 2 tag step(s) through (1, 0)",
                "state count = 7",
                "last output fired = Present(7)",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    // --- Family 3: E-VERIFY-* ---
    BenchmarkCase {
        id: "verify/01_postcond_unmet",
        family_prefix: "E-VERIFY-",
        expected_code: "E-VERIFY-POSTCOND-UNMET",
        expected_violation_substr: "next_nonneg",
        expected_repair_substr: "ensures",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Verify { strict_i64: false },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "next_nonneg",
            args: &["-5"],
            expected_substrings: &["outputs = [0]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "verify/02_bytes_bounds_precond",
        family_prefix: "E-VERIFY-",
        expected_code: "E-VERIFY-PRECOND-UNMET",
        expected_violation_substr: "get_byte",
        expected_repair_substr: "guard",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Verify { strict_i64: false },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "read_version_byte",
            args: &["b\"LAM\\x07\""],
            expected_substrings: &["outputs = [7]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "verify/03_strict_i64_overflow",
        family_prefix: "E-VERIFY-",
        expected_code: "E-VERIFY-INT-OVERFLOW",
        expected_violation_substr: "9223372036854775807",
        expected_repair_substr: "requires",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Verify { strict_i64: true },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "slice_payload",
            args: &["b\"LAM\\x01\\xde\\xad\"", "4", "2"],
            expected_substrings: &["outputs = [b\"\\xde\\xad\"]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "verify/04_zeno_microstep_bound",
        family_prefix: "E-VERIFY-",
        expected_code: "E-VERIFY-ZENO-MICROSTEP",
        expected_violation_substr: "RetryLoop",
        expected_repair_substr: "decreases",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Verify { strict_i64: false },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneReactor {
            reactor: "RetryLoop",
            steps: 5,
            expected_substrings: &[
                "OK: RetryLoop completed 4 tag step(s) through (0, 3)",
                "state attempts = 3",
                "last output done = Present(16)",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "verify/05_bitwise_unsound_order",
        family_prefix: "E-VERIFY-",
        expected_code: "E-VERIFY-UNPROVEN-ASSERT",
        expected_violation_substr: "assert_cmp",
        expected_repair_substr: "requires",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Verify { strict_i64: true },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "extract_byte_or_flip",
            args: &["-1"],
            expected_substrings: &["outputs = [255]"],
            assert_no_checked_i64_ops: true,
        },
    },
    // --- Family 4: E-FFI-* ---
    BenchmarkCase {
        id: "ffi/01_unbound_extern",
        family_prefix: "E-FFI-",
        expected_code: "E-FFI-UNBOUND-EXTERN",
        expected_violation_substr: "compute_tag",
        expected_repair_substr: "HostRegistry",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::RunProc {
            entry: "packet_tag",
            args: &["21"],
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "packet_tag",
            args: &["21"],
            expected_substrings: &["outputs = [658]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "ffi/02_extern_sig_mismatch",
        family_prefix: "E-FFI-",
        expected_code: "E-FFI-SIG-MISMATCH",
        expected_violation_substr: "score_packet",
        expected_repair_substr: "score_packet",
        host_fixture: HostFixture::ScorePacketInt,
        broken_trigger: BrokenTrigger::RunProc {
            entry: "inspect_score",
            args: &["b\"LAM\\x01\""],
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::HostProc {
            entry: "inspect_score",
            args: &["b\"LAM\\x01\""],
            expected_substrings: &["outputs = [40]"],
        },
    },
    BenchmarkCase {
        id: "ffi/03_parallel_effect_race",
        family_prefix: "E-FFI-",
        expected_code: "E-FFI-PARALLEL-EFFECT-RACE",
        expected_violation_substr: "record_audit_seq",
        expected_repair_substr: "causal",
        host_fixture: HostFixture::AuditSeqEffectRoot,
        broken_trigger: BrokenTrigger::RunReactor {
            reactor: "AuditSystem",
            steps: 2,
            threads: 2,
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::HostReactorParallel {
            reactor: "AuditSystem",
            steps: 2,
            expected_substrings: &[
                "OK: AuditSystem completed 1 tag step(s) through (0, 0)",
                "state a.last = 11",
                "state b.last = 21",
                "live_bufs = 0, leaked = 0",
            ],
        },
    },
    BenchmarkCase {
        id: "ffi/04_parallel_c99_not_thread_safe",
        family_prefix: "E-FFI-",
        expected_code: "E-FFI-NOT-THREAD-SAFE",
        expected_violation_substr: "crc32_buf",
        expected_repair_substr: "thread safety",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::EmitCReactor {
            reactor: "FfiRouter",
            steps: 2,
            threads: 2,
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneParallelReactor {
            reactor: "FfiRouter",
            steps: 2,
            threads: 2,
            expected_substrings: &[
                "OK: FfiRouter completed 1 tag step(s) through (0, 0)",
                "last output digest = Present(21)",
                "last output tag = Present(7)",
                "live_bufs = 0, leaked = 0",
            ],
        },
    },
    BenchmarkCase {
        id: "ffi/05_bitwise_builtin_shadow",
        family_prefix: "E-FFI-",
        expected_code: "E-FFI-BUILTIN-SHADOW",
        expected_violation_substr: "rotr_i64",
        expected_repair_substr: "host_rotr_i64",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::HostBuiltinShadow {
            builtin: "rotr_i64",
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "mix_rotate",
            args: &["1", "1"],
            expected_substrings: &["outputs = [-9223372036854775808]"],
            assert_no_checked_i64_ops: true,
        },
    },
    // --- Family 5: E-CODEGEN-* ---
    BenchmarkCase {
        id: "codegen/01_unsupported_empty_type",
        family_prefix: "E-CODEGEN-",
        expected_code: "E-CODEGEN-UNSUPPORTED",
        expected_violation_substr: "empty type `0`",
        expected_repair_substr: "Maybe(A)",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::EmitCLibrary,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "fallback_value",
            args: &["some(42)"],
            expected_substrings: &["outputs = [42]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "codegen/02_missing_entry_proc",
        family_prefix: "E-CODEGEN-",
        expected_code: "E-CODEGEN-ENTRY-NOT-FOUND",
        expected_violation_substr: "encode_sample",
        expected_repair_substr: "encode_sampl",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::EmitCProc {
            entry: "encode_sample",
            args: &["20"],
        },
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "encode_sample",
            args: &["20"],
            expected_substrings: &["outputs = [41]"],
            assert_no_checked_i64_ops: true,
        },
    },
    // --- Family 6: E-ADT-* (Horizon-7 Generic ADTs) ---
    BenchmarkCase {
        id: "adt/01_generic_type_arity_mismatch",
        family_prefix: "E-ADT-",
        expected_code: "E-ADT-TYPE-ARITY-MISMATCH",
        expected_violation_substr: "Result",
        expected_repair_substr: "type argument",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "run_decode",
            args: &["false", "42"],
            expected_substrings: &[
                "outputs = [0]",
                "live_bufs = 0, frozen_bufs = 0, freed_bufs = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "adt/02_polymorphic_recursive_adt",
        family_prefix: "E-ADT-",
        expected_code: "E-ADT-RECURSIVE-TYPE",
        expected_violation_substr: "Nest",
        expected_repair_substr: "cycle",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "score_pair",
            args: &["19", "23"],
            expected_substrings: &["outputs = [42]"],
            assert_no_checked_i64_ops: true,
        },
    },
    BenchmarkCase {
        id: "adt/03_linear_generic_shared",
        family_prefix: "E-ADT-",
        expected_code: "E-ADT-LINEAR-SHARED",
        expected_violation_substr: "Pair(Int, Buf)",
        expected_repair_substr: "freeze_buf",
        host_fixture: HostFixture::None,
        broken_trigger: BrokenTrigger::Check,
        gold_strict_i64: true,
        gold_run: GoldRunSpec::StandaloneProc {
            entry: "run_shared",
            args: &["41"],
            expected_substrings: &[
                "outputs = [42]",
                "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
            ],
            assert_no_checked_i64_ops: true,
        },
    },
];

fn build_broken_cli_args(
    file_arg: &str,
    trigger: BrokenTrigger<'_>,
    diag_flag: &str,
) -> Vec<String> {
    let mut args = Vec::new();
    match trigger {
        BrokenTrigger::Check => {
            args.push("check".to_string());
            args.push(file_arg.to_string());
        }
        BrokenTrigger::Verify { strict_i64 } => {
            args.push("verify".to_string());
            args.push(file_arg.to_string());
            if strict_i64 {
                args.push("--strict-i64".to_string());
            }
        }
        BrokenTrigger::RunProc { entry, args: proc_args } => {
            args.push("run".to_string());
            args.push(file_arg.to_string());
            args.push("--entry".to_string());
            args.push(entry.to_string());
            for &a in proc_args {
                args.push("--arg".to_string());
                args.push(a.to_string());
            }
        }
        BrokenTrigger::RunReactor {
            reactor,
            steps,
            threads,
        } => {
            args.push("run".to_string());
            args.push(file_arg.to_string());
            args.push("--reactor".to_string());
            args.push(reactor.to_string());
            args.push("--steps".to_string());
            args.push(steps.to_string());
            if threads > 1 {
                args.push("--threads".to_string());
                args.push(threads.to_string());
            }
        }
        BrokenTrigger::EmitCLibrary => {
            args.push("emit-c".to_string());
            args.push(file_arg.to_string());
        }
        BrokenTrigger::EmitCProc { entry, args: proc_args } => {
            args.push("emit-c".to_string());
            args.push(file_arg.to_string());
            args.push("--entry".to_string());
            args.push(entry.to_string());
            for &a in proc_args {
                args.push("--arg".to_string());
                args.push(a.to_string());
            }
        }
        BrokenTrigger::EmitCReactor {
            reactor,
            steps,
            threads,
        } => {
            args.push("emit-c".to_string());
            args.push(file_arg.to_string());
            args.push("--reactor".to_string());
            args.push(reactor.to_string());
            args.push("--steps".to_string());
            args.push(steps.to_string());
            if threads > 1 {
                args.push("--threads".to_string());
                args.push(threads.to_string());
            }
        }
        BrokenTrigger::HostBuiltinShadow { .. } => {
            unreachable!("HostBuiltinShadow is handled directly via HostRegistry::register_raw")
        }
    }
    args.push(diag_flag.to_string());
    args
}

fn invoke_case_cli(
    case: &BenchmarkCase<'_>,
    file_path: &Path,
    virtual_name: &str,
    args_with_file: impl FnOnce(&str) -> Vec<String>,
) -> (i32, String, String) {
    match case.host_fixture {
        HostFixture::None => {
            let file_str = file_path.to_string_lossy();
            let args = args_with_file(&file_str);
            run_laminar_bin(&args)
        }
        fixture => {
            let src = fs::read_to_string(file_path)
                .unwrap_or_else(|e| panic!("read `{}` failed: {e}", file_path.display()));
            let args = args_with_file(virtual_name);
            let mut host = build_host_registry(fixture);
            let outcome = run_cli_with_host(
                args.iter().map(String::as_str),
                |p| {
                    if p == virtual_name {
                        Ok(src.clone())
                    } else {
                        Err(format!("unexpected file lookup `{p}`"))
                    }
                },
                &mut host,
            );
            (i32::from(outcome.exit_code), outcome.stdout, outcome.stderr)
        }
    }
}

fn verify_benchmark_case(case: &BenchmarkCase<'_>) {
    let root = benchmarks_root();
    let broken_path = root.join(case.id).join("broken.lam");
    let gold_path = root.join(case.id).join("gold.lam");
    assert!(
        broken_path.is_file(),
        "missing `{}`",
        broken_path.display()
    );
    assert!(gold_path.is_file(), "missing `{}`", gold_path.display());
    assert_ne!(
        fs::read_to_string(&broken_path).expect("read broken.lam"),
        fs::read_to_string(&gold_path).expect("read gold.lam"),
        "broken.lam and gold.lam must differ for `{}`",
        case.id
    );

    // ------------------------------------------------------------------------
    // Phase 1: `broken.lam` MUST fail with exit code 1 and exact structured
    // diagnostics in BOTH `--diagnostics=text` and `--diagnostics=json`.
    // ------------------------------------------------------------------------
    let (txt_rc, txt_out, txt_err, json_rc, json_out, json_err) =
        if let BrokenTrigger::HostBuiltinShadow { builtin } = case.broken_trigger {
            let sig = ExternSig::new(
                builtin,
                vec![PlainType::int(), PlainType::int()],
                vec![PlainType::int()],
            );
            let mut host = HostRegistry::new();
            let diag = *host
                .register_raw(sig, HostPurity::Pure, |_ctx, args| Ok(vec![args[0].clone()]))
                .expect_err("builtin shadowing must be rejected");
            let txt = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::Text);
            let json = render_diagnostics(std::slice::from_ref(&diag), DiagnosticFormat::JsonLines);
            (1, txt, String::new(), 1, json, String::new())
        } else {
            let (tr, to, te) = invoke_case_cli(case, &broken_path, "broken.lam", |f| {
                build_broken_cli_args(f, case.broken_trigger, "--diagnostics=text")
            });
            let (jr, jo, je) = invoke_case_cli(case, &broken_path, "broken.lam", |f| {
                build_broken_cli_args(f, case.broken_trigger, "--diagnostics=json")
            });
            (tr, to, te, jr, jo, je)
        };
    assert_eq!(
        txt_rc, 1,
        "expected exit code 1 for broken `{}` (text), got {txt_rc}:\nstdout:\n{txt_out}\nstderr:\n{txt_err}",
        case.id
    );
    assert!(
        txt_err.is_empty(),
        "expected empty stderr for broken `{}` (text): {txt_err}",
        case.id
    );
    let expected_header = format!("FAIL [{}] ", case.expected_code);
    assert!(
        txt_out.contains(&expected_header),
        "missing `{expected_header}` in text diagnostic for `{}`:\n{txt_out}",
        case.id
    );
    assert!(
        txt_out.contains("  violation:  "),
        "missing `violation:` line in text diagnostic for `{}`:\n{txt_out}",
        case.id
    );
    assert!(
        txt_out.contains("  repair:     "),
        "missing `repair:` line in text diagnostic for `{}`:\n{txt_out}",
        case.id
    );

    assert_eq!(
        json_rc, 1,
        "expected exit code 1 for broken `{}` (json), got {json_rc}:\nstdout:\n{json_out}\nstderr:\n{json_err}",
        case.id
    );
    assert!(
        json_err.is_empty(),
        "expected empty stderr for broken `{}` (json): {json_err}",
        case.id
    );

    let parsed_diags = parse_jsonl_diagnostics(&json_out, case.id);
    let matching = parsed_diags
        .iter()
        .find(|d| d.code == case.expected_code)
        .unwrap_or_else(|| {
            panic!(
                "JSONL diagnostics for `{}` did not contain `{}`; got: {parsed_diags:?}",
                case.id, case.expected_code
            )
        });

    assert!(
        matching.code.starts_with(case.family_prefix),
        "code `{}` does not start with family `{}` for `{}`",
        matching.code,
        case.family_prefix,
        case.id
    );
    match case.broken_trigger {
        BrokenTrigger::HostBuiltinShadow { builtin } => {
            assert_eq!(
                matching.file,
                format!("host_registry:{builtin}"),
                "unexpected `location.file` `{}` for `{}`",
                matching.file,
                case.id
            );
        }
        _ => {
            assert!(
                matching.file.ends_with("broken.lam"),
                "unexpected `location.file` `{}` for `{}`",
                matching.file,
                case.id
            );
        }
    }
    assert!(
        matching.start_line >= 1
            && matching.start_col >= 1
            && matching.end_line >= matching.start_line
            && matching.end_col >= 1,
        "invalid span coordinates for `{}`: {matching:?}",
        case.id
    );
    assert!(
        !matching.violation.trim().is_empty(),
        "empty `violation` in JSONL diagnostic for `{}`",
        case.id
    );
    assert!(
        matching
            .violation
            .to_ascii_lowercase()
            .contains(&case.expected_violation_substr.to_ascii_lowercase()),
        "violation for `{}` did not contain `{}`:\nactual: {}",
        case.id,
        case.expected_violation_substr,
        matching.violation
    );
    assert!(
        !matching.repair.is_empty(),
        "expected non-empty `repair` array in JSONL diagnostic for `{}`",
        case.id
    );
    assert!(
        matching.repair.iter().all(|r| !r.trim().is_empty()),
        "empty repair action in JSONL diagnostic for `{}`: {:?}",
        case.id,
        matching.repair
    );
    assert!(
        matching.repair.iter().any(|r| {
            r.to_ascii_lowercase()
                .contains(&case.expected_repair_substr.to_ascii_lowercase())
        }),
        "repair actions for `{}` did not contain `{}`:\nactual: {:?}",
        case.id,
        case.expected_repair_substr,
        matching.repair
    );
    if let Some(bs) = &matching.blind_spot {
        assert!(
            !bs.trim().is_empty(),
            "blind_spot string must not be blank for `{}`",
            case.id
        );
    }

    // Cross-check text/JSON consistency: every field from JSONL matches text block.
    assert!(
        txt_out.contains(&matching.violation),
        "text output for `{}` missing JSON violation `{}`:\n{txt_out}",
        case.id,
        matching.violation
    );
    for r in &matching.repair {
        assert!(
            txt_out.contains(r),
            "text output for `{}` missing JSON repair `{r}`:\n{txt_out}",
            case.id
        );
    }

    // ------------------------------------------------------------------------
    // Phase 2: `gold.lam` MUST pass `check`, `verify`, `emit-c` (strict C99),
    // and `run` (with C99 differential or multi-thread equivalence).
    // ------------------------------------------------------------------------
    let gold_str = gold_path.to_string_lossy().into_owned();
    let tag = case.id.replace('/', "_");

    // 2a. `laminar check gold.lam`
    let (chk_rc, chk_out, chk_err) =
        run_laminar_bin(&["check".to_string(), gold_str.clone()]);
    assert_eq!(
        chk_rc, 0,
        "`laminar check` failed on gold `{}`:\nstdout:\n{chk_out}\nstderr:\n{chk_err}",
        case.id
    );
    assert!(chk_err.is_empty());
    assert!(
        chk_out.starts_with("OK: checked "),
        "unexpected `check` output on gold `{}`: {chk_out}",
        case.id
    );

    // 2b. `laminar verify gold.lam [--strict-i64]`
    let mut ver_args = vec!["verify".to_string(), gold_str.clone()];
    if case.gold_strict_i64 {
        ver_args.push("--strict-i64".to_string());
    }
    let (ver_rc, ver_out, ver_err) = run_laminar_bin(&ver_args);
    assert_eq!(
        ver_rc, 0,
        "`laminar verify` failed on gold `{}`:\nstdout:\n{ver_out}\nstderr:\n{ver_err}",
        case.id
    );
    assert!(ver_err.is_empty());
    assert!(
        ver_out.starts_with("OK: verified "),
        "unexpected `verify` output on gold `{}`: {ver_out}",
        case.id
    );

    // 2c. `laminar emit-c gold.lam [--strict-i64]` compiles cleanly under `cc -std=c99 -Werror -pedantic -c`
    let mut lib_c_args = vec!["emit-c".to_string(), gold_str.clone()];
    if case.gold_strict_i64 {
        lib_c_args.push("--strict-i64".to_string());
    }
    let (lib_rc, lib_c_src, lib_err) = run_laminar_bin(&lib_c_args);
    assert_eq!(
        lib_rc, 0,
        "`laminar emit-c` (library) failed on gold `{}`:\nstdout:\n{lib_c_src}\nstderr:\n{lib_err}",
        case.id
    );
    assert!(lib_err.is_empty());
    compile_c99_library_object(&format!("{tag}_lib"), &lib_c_src);

    // 2d. Execution + differential verification on `gold.lam`
    match case.gold_run {
        GoldRunSpec::StandaloneProc {
            entry,
            args,
            expected_substrings,
            assert_no_checked_i64_ops,
        } => {
            let mut run_args = vec![
                "run".to_string(),
                gold_str.clone(),
                "--entry".to_string(),
                entry.to_string(),
            ];
            let mut emit_args = vec![
                "emit-c".to_string(),
                gold_str.clone(),
                "--entry".to_string(),
                entry.to_string(),
            ];
            for &a in args {
                run_args.push("--arg".to_string());
                run_args.push(a.to_string());
                emit_args.push("--arg".to_string());
                emit_args.push(a.to_string());
            }
            if case.gold_strict_i64 {
                run_args.push("--strict-i64".to_string());
                emit_args.push("--strict-i64".to_string());
            }

            let (run_rc, run_out, run_err) = run_laminar_bin(&run_args);
            assert_eq!(
                run_rc, 0,
                "`laminar run` failed on gold `{}`:\nstdout:\n{run_out}\nstderr:\n{run_err}",
                case.id
            );
            assert!(run_err.is_empty());

            let (emit_rc, c_src, emit_err) = run_laminar_bin(&emit_args);
            assert_eq!(
                emit_rc, 0,
                "`laminar emit-c --entry` failed on gold `{}`:\nstdout:\n{c_src}\nstderr:\n{emit_err}",
                case.id
            );
            assert!(emit_err.is_empty());
            if assert_no_checked_i64_ops {
                assert_elided_checked_arithmetic(&tag, &c_src);
            }

            let (c_rc, c_out, c_err) = compile_and_run_c99(&tag, &c_src);
            assert_eq!(
                c_rc, 0,
                "native C99 binary failed on gold `{}`:\nstdout:\n{c_out}\nstderr:\n{c_err}",
                case.id
            );
            assert!(c_err.is_empty());

            let run_lines: Vec<&str> = run_out.lines().collect();
            let c_lines: Vec<&str> = c_out.lines().collect();
            assert!(
                run_lines
                    .first()
                    .is_some_and(|l| l.starts_with(&format!("OK: {entry} completed in "))),
                "unexpected `run` header for gold `{}`: {run_out}",
                case.id
            );
            assert_eq!(
                c_lines.first().copied(),
                Some(format!("OK: {entry}").as_str()),
                "unexpected C99 header for gold `{}`: {c_out}",
                case.id
            );
            assert_eq!(
                c_lines[1..],
                run_lines[1..],
                "differential stdout mismatch for gold `{}`:\n--- laminar run ---\n{run_out}\n--- C99 ---\n{c_out}",
                case.id
            );
            for &sub in expected_substrings {
                assert!(
                    c_out.contains(sub),
                    "expected `{sub}` in gold `{}` output:\n{c_out}",
                    case.id
                );
            }
        }
        GoldRunSpec::StandaloneReactor {
            reactor,
            steps,
            expected_substrings,
            assert_no_checked_i64_ops,
        } => {
            let mut run_args = vec![
                "run".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
            ];
            let mut emit_args = vec![
                "emit-c".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
            ];
            if case.gold_strict_i64 {
                run_args.push("--strict-i64".to_string());
                emit_args.push("--strict-i64".to_string());
            }

            let (run_rc, run_out, run_err) = run_laminar_bin(&run_args);
            assert_eq!(
                run_rc, 0,
                "`laminar run --reactor` failed on gold `{}`:\nstdout:\n{run_out}\nstderr:\n{run_err}",
                case.id
            );
            assert!(run_err.is_empty());

            let (emit_rc, c_src, emit_err) = run_laminar_bin(&emit_args);
            assert_eq!(
                emit_rc, 0,
                "`laminar emit-c --reactor` failed on gold `{}`:\nstdout:\n{c_src}\nstderr:\n{emit_err}",
                case.id
            );
            assert!(emit_err.is_empty());
            if assert_no_checked_i64_ops {
                assert_elided_checked_arithmetic(&tag, &c_src);
            }

            let (c_rc, c_out, c_err) = compile_and_run_c99(&tag, &c_src);
            assert_eq!(
                c_rc, 0,
                "native C99 reactor binary failed on gold `{}`:\nstdout:\n{c_out}\nstderr:\n{c_err}",
                case.id
            );
            assert!(c_err.is_empty());
            assert_eq!(
                c_out, run_out,
                "differential reactor stdout mismatch for gold `{}`:\n--- laminar run ---\n{run_out}\n--- C99 ---\n{c_out}",
                case.id
            );
            for &sub in expected_substrings {
                assert!(
                    c_out.contains(sub),
                    "expected `{sub}` in gold `{}` output:\n{c_out}",
                    case.id
                );
            }
        }
        GoldRunSpec::StandaloneParallelReactor {
            reactor,
            steps,
            threads,
            expected_substrings,
        } => {
            let mut run1_args = vec![
                "run".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
                "--threads".to_string(),
                "1".to_string(),
            ];
            let mut run_n_args = vec![
                "run".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
                "--threads".to_string(),
                threads.to_string(),
            ];
            let mut emit1_args = vec![
                "emit-c".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
                "--threads".to_string(),
                "1".to_string(),
            ];
            let mut emit_n_args = vec![
                "emit-c".to_string(),
                gold_str.clone(),
                "--reactor".to_string(),
                reactor.to_string(),
                "--steps".to_string(),
                steps.to_string(),
                "--threads".to_string(),
                threads.to_string(),
                "--slab-pool".to_string(),
            ];
            if case.gold_strict_i64 {
                for cmd in [&mut run1_args, &mut run_n_args, &mut emit1_args, &mut emit_n_args] {
                    cmd.push("--strict-i64".to_string());
                }
            }
            let (r1_rc, r1_out, r1_err) = run_laminar_bin(&run1_args);
            assert_eq!(r1_rc, 0, "gold `{}` run --threads 1 failed: {r1_out}\n{r1_err}", case.id);
            assert!(r1_err.is_empty());

            let (rn_rc, rn_out, rn_err) = run_laminar_bin(&run_n_args);
            assert_eq!(rn_rc, 0, "gold `{}` run --threads {threads} failed: {rn_out}\n{rn_err}", case.id);
            assert!(rn_err.is_empty());
            assert_eq!(rn_out, r1_out, "gold `{}` run 1-vs-{threads} mismatch", case.id);

            let (e1_rc, c1_src, e1_err) = run_laminar_bin(&emit1_args);
            assert_eq!(e1_rc, 0, "gold `{}` emit-c --threads 1 failed: {c1_src}\n{e1_err}", case.id);
            assert!(e1_err.is_empty());
            assert!(!c1_src.contains("pthread_"));
            let (c1_rc, c1_out, c1_err) = compile_and_run_c99_with_flags(&format!("{tag}_t1"), &c1_src, false);
            assert_eq!(c1_rc, 0, "gold `{}` c99 t1 failed: {c1_err}", case.id);
            assert_eq!(c1_out, r1_out);

            let (en_rc, cn_src, en_err) = run_laminar_bin(&emit_n_args);
            assert_eq!(en_rc, 0, "gold `{}` emit-c --threads {threads} failed: {cn_src}\n{en_err}", case.id);
            assert!(en_err.is_empty());
            let (cn_rc, cn_out, cn_err) = compile_and_run_c99_with_flags(&format!("{tag}_t{threads}"), &cn_src, true);
            assert_eq!(cn_rc, 0, "gold `{}` c99 t{threads} failed: {cn_err}", case.id);
            assert_eq!(cn_out, r1_out);

            for &sub in expected_substrings {
                assert!(
                    cn_out.contains(sub),
                    "expected `{sub}` in gold `{}` parallel C99 output:\n{cn_out}",
                    case.id
                );
            }
        }
        GoldRunSpec::HostProc {
            entry,
            args,
            expected_substrings,
        } => {
            let (rc, out, err) = invoke_case_cli(case, &gold_path, "gold.lam", |f| {
                let mut cmd = vec![
                    "run".to_string(),
                    f.to_string(),
                    "--entry".to_string(),
                    entry.to_string(),
                ];
                for &a in args {
                    cmd.push("--arg".to_string());
                    cmd.push(a.to_string());
                }
                if case.gold_strict_i64 {
                    cmd.push("--strict-i64".to_string());
                }
                cmd
            });
            assert_eq!(
                rc, 0,
                "host `run` failed on gold `{}`:\nstdout:\n{out}\nstderr:\n{err}",
                case.id
            );
            assert!(err.is_empty());
            for &sub in expected_substrings {
                assert!(
                    out.contains(sub),
                    "expected `{sub}` in gold `{}` host run output:\n{out}",
                    case.id
                );
            }
        }
        GoldRunSpec::HostReactorParallel {
            reactor,
            steps,
            expected_substrings,
        } => {
            let mut baseline: Option<String> = None;
            for threads in [1usize, 2, 4] {
                let (rc, out, err) = invoke_case_cli(case, &gold_path, "gold.lam", |f| {
                    let mut cmd = vec![
                        "run".to_string(),
                        f.to_string(),
                        "--reactor".to_string(),
                        reactor.to_string(),
                        "--steps".to_string(),
                        steps.to_string(),
                        "--threads".to_string(),
                        threads.to_string(),
                    ];
                    if case.gold_strict_i64 {
                        cmd.push("--strict-i64".to_string());
                    }
                    cmd
                });
                assert_eq!(
                    rc, 0,
                    "host parallel reactor `run --threads {threads}` failed on gold `{}`:\nstdout:\n{out}\nstderr:\n{err}",
                    case.id
                );
                assert!(err.is_empty());
                for &sub in expected_substrings {
                    assert!(
                        out.contains(sub),
                        "expected `{sub}` in gold `{}` (--threads {threads}) output:\n{out}",
                        case.id
                    );
                }
                if let Some(base) = &baseline {
                    assert_eq!(
                        &out, base,
                        "stdout diverged between `--threads 1` and `--threads {threads}` on gold `{}`",
                        case.id
                    );
                } else {
                    baseline = Some(out);
                }
            }
        }
    }
}

fn verify_family(family_prefix: &str) {
    let cases: Vec<&BenchmarkCase<'static>> = BENCHMARKS
        .iter()
        .filter(|c| c.family_prefix == family_prefix)
        .collect();
    assert!(
        !cases.is_empty(),
        "no benchmark cases registered for family `{family_prefix}`"
    );
    for case in cases {
        verify_benchmark_case(case);
    }
}

#[test]
fn benchmarks_corpus_manifest_and_family_coverage() {
    let root = benchmarks_root();
    let mut discovered = BTreeSet::new();
    collect_lam_files(&root, &root, &mut discovered);
    assert!(
        !discovered.is_empty(),
        "benchmarks/ must contain broken/gold .lam case pairs"
    );

    let mut covered = BTreeSet::new();
    let mut seen_ids = BTreeSet::new();
    let mut seen_codes = BTreeSet::new();
    let mut counts_by_family: BTreeMap<&str, usize> = BTreeMap::new();

    for case in BENCHMARKS {
        assert!(
            seen_ids.insert(case.id),
            "duplicate benchmark case id `{}`",
            case.id
        );
        assert!(
            seen_codes.insert(case.expected_code),
            "duplicate diagnostic code `{}` across benchmark cases",
            case.expected_code
        );
        assert!(
            case.expected_code.starts_with(case.family_prefix),
            "case `{}` expected_code `{}` does not match family `{}`",
            case.id,
            case.expected_code,
            case.family_prefix
        );
        *counts_by_family.entry(case.family_prefix).or_insert(0) += 1;

        for leaf in ["broken.lam", "gold.lam"] {
            let rel = format!("{}/{leaf}", case.id);
            assert!(
                root.join(&rel).is_file(),
                "manifest file `benchmarks/{rel}` does not exist on disk"
            );
            covered.insert(rel);
        }
    }

    assert_eq!(
        discovered, covered,
        "every .lam file under benchmarks/ must be registered in BENCHMARKS (no orphaned files)"
    );

    for &family in REQUIRED_FAMILIES {
        let cnt = counts_by_family.get(family).copied().unwrap_or(0);
        assert!(
            cnt >= 2,
            "diagnostic family `{family}` must have at least 2 benchmark cases (found {cnt})"
        );
    }

    let readme = fs::read_to_string(root.join("README.md")).expect("read benchmarks/README.md");
    for case in BENCHMARKS {
        assert!(
            readme.contains(case.id),
            "benchmarks/README.md must index `{}`",
            case.id
        );
        assert!(
            readme.contains(case.expected_code),
            "benchmarks/README.md must document diagnostic code `{}`",
            case.expected_code
        );
    }

    // Negative checks verifying our strict RFC 8259 JSON parser rejects malformed lines.
    for bad in ["", "{", "{\"code\":}", "{\"a\":1} trailing", "\"unterminated"] {
        assert!(
            JsonParser::parse(bad).is_err(),
            "JsonParser unexpectedly accepted malformed JSON `{bad}`"
        );
    }
}

#[test]
fn bench_family_flow() {
    verify_family("E-FLOW-");
}

#[test]
fn bench_family_reactor() {
    verify_family("E-REACTOR-");
}

#[test]
fn bench_family_verify() {
    verify_family("E-VERIFY-");
}

#[test]
fn bench_family_ffi() {
    verify_family("E-FFI-");
}

#[test]
fn bench_family_codegen() {
    verify_family("E-CODEGEN-");
}

#[test]
fn bench_family_adt() {
    verify_family("E-ADT-");
}
