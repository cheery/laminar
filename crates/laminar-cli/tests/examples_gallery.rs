//! Curated `examples/` gallery verification and differential CLI vs ISO C99
//! execution test suite (`C-037`, `docs/roadmap.md` Bridge 3).
//!
//! Discovers every `.lam` file under `examples/` via `CARGO_MANIFEST_DIR`,
//! verifies that none are orphaned outside the curated showcase manifest, and
//! exercises `laminar check`, `laminar verify` (including `--strict-i64`),
//! `laminar run`, and `laminar emit-c` -> `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`
//! differential native execution.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempBuildDir {
    dir: PathBuf,
}

impl TempBuildDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("laminar-examples-{tag}-{pid}-{seq}"));
        fs::create_dir_all(&dir).expect("create temp c99 build dir");
        Self { dir }
    }
}

impl Drop for TempBuildDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn examples_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .canonicalize()
        .expect("resolve ../../examples from CARGO_MANIFEST_DIR")
}

fn laminar_bin() -> &'static str {
    env!("CARGO_BIN_EXE_laminar")
}

fn collect_lam_files(root: &Path, dir: &Path, out: &mut BTreeSet<String>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read examples dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_lam_files(root, &path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("lam") {
            let rel = path
                .strip_prefix(root)
                .expect("strip examples root")
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel);
        }
    }
}

fn run_laminar(args: &[String]) -> (i32, String, String) {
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

fn compile_and_run_c99_ext(
    tag: &str,
    c_src: &str,
    pthread: bool,
    envs: &[(&str, Option<&str>)],
) -> (i32, String, String) {
    let tmp = TempBuildDir::new(tag);
    let c_path = tmp.dir.join("main.c");
    let bin_path = tmp.dir.join("prog");
    fs::write(&c_path, c_src).expect("write emitted c99 source");

    let mut cc_cmd = Command::new("cc");
    cc_cmd.args([
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-pedantic",
        "-O2",
    ]);
    if pthread {
        cc_cmd.arg("-pthread");
    }
    let cc_out = cc_cmd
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

    let mut run_cmd = Command::new(&bin_path);
    for &(k, v) in envs {
        match v {
            Some(val) => {
                run_cmd.env(k, val);
            }
            None => {
                run_cmd.env_remove(k);
            }
        }
    }
    let run_out = run_cmd.output().expect("execute compiled c99 binary");
    (
        run_out.status.code().unwrap_or(-1),
        String::from_utf8(run_out.stdout).expect("c99 stdout utf8"),
        String::from_utf8(run_out.stderr).expect("c99 stderr utf8"),
    )
}

fn compile_and_run_c99_with_env(
    tag: &str,
    c_src: &str,
    envs: &[(&str, Option<&str>)],
) -> (i32, String, String) {
    compile_and_run_c99_ext(tag, c_src, false, envs)
}

fn compile_and_run_c99(tag: &str, c_src: &str) -> (i32, String, String) {
    compile_and_run_c99_ext(tag, c_src, false, &[("LAMINAR_TRACE_EPOCHS", None)])
}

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
    pool_hits: Option<u64>,
    pool_misses: Option<u64>,
    pool_recycled: Option<u64>,
    pool_cached_slabs: Option<usize>,
}

fn parse_epoch_stats(stderr: &str) -> ParsedEpochStats {
    let lines: Vec<&str> = stderr.lines().collect();
    assert_eq!(
        lines.len(),
        1,
        "expected exactly 1 LAMINAR EPOCH STATS line on stderr, got:\n{stderr}"
    );
    let body = lines[0]
        .strip_prefix("LAMINAR EPOCH STATS: ")
        .unwrap_or_else(|| panic!("unexpected epoch stats prefix: {}", lines[0]));
    let mut kv = BTreeMap::new();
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
        pool_hits: kv.get("pool_hits").map(|v| v.parse().expect("valid u64")),
        pool_misses: kv.get("pool_misses").map(|v| v.parse().expect("valid u64")),
        pool_recycled: kv.get("pool_recycled").map(|v| v.parse().expect("valid u64")),
        pool_cached_slabs: kv
            .get("pool_cached_slabs")
            .map(|v| v.parse().expect("valid usize")),
    }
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

#[derive(Clone, Copy)]
enum InvocationKind<'a> {
    Proc {
        entry: &'a str,
        args: &'a [&'a str],
    },
    Reactor {
        reactor: &'a str,
        steps: usize,
    },
}

struct DifferentialCase<'a> {
    tag: &'a str,
    kind: InvocationKind<'a>,
    expected_substrings: &'a [&'a str],
    assert_no_checked_i64_ops: bool,
}

struct GalleryExample<'a> {
    name: &'a str,
    entry_rel: &'a str,
    package_root_rel: Option<&'a str>,
    member_files: &'a [&'a str],
    strict_i64: bool,
    cases: &'a [DifferentialCase<'a>],
}

const GALLERY: &[GalleryExample<'static>] = &[
    GalleryExample {
        name: "buf_frame_codec",
        entry_rel: "buf_frame_codec.lam",
        package_root_rel: None,
        member_files: &["buf_frame_codec.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "buf_frame_codec_roundtrip",
                kind: InvocationKind::Proc {
                    entry: "roundtrip_frame",
                    args: &["41", "b\"hello\""],
                },
                expected_substrings: &[
                    "outputs = [42]",
                    "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "buf_frame_codec_encode",
                kind: InvocationKind::Proc {
                    entry: "encode_frame",
                    args: &["42", "b\"hi\""],
                },
                expected_substrings: &[
                    "outputs = [b\"LAM\\x01*\\x02hi\"]",
                    "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "zip_list_lens",
        entry_rel: "zip_list_lens.lam",
        package_root_rel: None,
        member_files: &["zip_list_lens.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "zip_list_lens_append_tag_at",
                kind: InvocationKind::Proc {
                    entry: "append_tag_at",
                    args: &["list[buf[10], buf[20], buf[30]]", "1", "99"],
                },
                expected_substrings: &[
                    "outputs = [2, list[buf#1[10], buf#2[20, 99], buf#3[30]]]",
                    "live_bufs = 3, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "zip_list_lens_read_slot_head",
                kind: InvocationKind::Proc {
                    entry: "read_slot_head",
                    args: &["list[buf[10], buf[20], buf[30]]", "2", "-1"],
                },
                expected_substrings: &[
                    "outputs = [30, list[buf#1[10], buf#2[20], buf#3[30]]]",
                    "live_bufs = 3, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "zip_list_lens_stamp_pair",
                kind: InvocationKind::Proc {
                    entry: "stamp_pair",
                    args: &["list[buf[10], buf[20], buf[30]]", "0", "2"],
                },
                expected_substrings: &[
                    "outputs = [list[buf#1[10, 77], buf#2[20], buf#3[30, 99]]]",
                    "live_bufs = 3, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "bytes_router",
        entry_rel: "bytes_router/cmd/router.lam",
        package_root_rel: Some("bytes_router"),
        member_files: &[
            "bytes_router/cmd/router.lam",
            "bytes_router/pkg/framing.lam",
            "bytes_router/pkg/sinks.lam",
        ],
        strict_i64: false,
        cases: &[
            DifferentialCase {
                tag: "bytes_router_reactor",
                kind: InvocationKind::Reactor {
                    reactor: "PacketRouter",
                    steps: 5,
                },
                expected_substrings: &[
                    "OK: PacketRouter completed 2 tag step(s) through (1, 0)",
                    "state src.emitted = 2",
                    "state audit.auth_hits = 1",
                    "state s1.bytes_seen = 9",
                    "state s2.bytes_seen = 9",
                    "live_bufs = 0, leaked = 0",
                ],
                assert_no_checked_i64_ops: false,
            },
            DifferentialCase {
                tag: "bytes_router_extract_payload",
                kind: InvocationKind::Proc {
                    entry: "inspect_payload",
                    args: &["b\"LAM\\x01\\xde\\xad\""],
                },
                expected_substrings: &[
                    "outputs = [b\"\\xde\\xad\"]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: false,
            },
        ],
    },
    GalleryExample {
        name: "zeno_retry_reactor",
        entry_rel: "zeno_retry_reactor.lam",
        package_root_rel: None,
        member_files: &["zeno_retry_reactor.lam"],
        strict_i64: true,
        cases: &[DifferentialCase {
            tag: "zeno_retry_reactor",
            kind: InvocationKind::Reactor {
                reactor: "RetryBackoff",
                steps: 8,
            },
            expected_substrings: &[
                "OK: RetryBackoff completed 5 tag step(s) through (0, 4)",
                "state attempts = 4",
                "last output result_code = Present(200)",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        }],
    },
    GalleryExample {
        name: "strict_i64_kernel",
        entry_rel: "strict_i64_kernel.lam",
        package_root_rel: None,
        member_files: &["strict_i64_kernel.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "strict_i64_clamp",
                kind: InvocationKind::Proc {
                    entry: "clamp_i64",
                    args: &["500", "0", "255"],
                },
                expected_substrings: &["outputs = [255]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "strict_i64_safe_abs",
                kind: InvocationKind::Proc {
                    entry: "safe_abs",
                    args: &["-9223372036854775807"],
                },
                expected_substrings: &["outputs = [9223372036854775807]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "strict_i64_safe_div_min_neg1",
                kind: InvocationKind::Proc {
                    entry: "safe_div_or_zero",
                    args: &["-9223372036854775808", "-1"],
                },
                expected_substrings: &["outputs = [9223372036854775807]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "strict_i64_ema_step",
                kind: InvocationKind::Proc {
                    entry: "ema_step",
                    args: &["1000", "2000"],
                },
                expected_substrings: &["outputs = [1625]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "strict_i64_weighted_blend",
                kind: InvocationKind::Proc {
                    entry: "weighted_blend",
                    args: &["1000", "2000", "25"],
                },
                expected_substrings: &["outputs = [1750]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "strict_i64_saturating_sum",
                kind: InvocationKind::Proc {
                    entry: "saturating_sum_range",
                    args: &["0", "101", "0"],
                },
                expected_substrings: &["outputs = [5050]"],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "protocol_adts",
        entry_rel: "protocol_adts.lam",
        package_root_rel: None,
        member_files: &["protocol_adts.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "protocol_adts_roundtrip_frame",
                kind: InvocationKind::Proc {
                    entry: "roundtrip_frame",
                    args: &["99"],
                },
                expected_substrings: &[
                    "outputs = [83]",
                    "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "protocol_adts_wire_ping",
                kind: InvocationKind::Proc {
                    entry: "exercise_wire_msg",
                    args: &["0", "b\"ok\""],
                },
                expected_substrings: &[
                    "outputs = [0]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "protocol_adts_wire_data",
                kind: InvocationKind::Proc {
                    entry: "exercise_wire_msg",
                    args: &["1", "b\"ok\""],
                },
                expected_substrings: &[
                    "outputs = [87]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 1",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "protocol_adts_wire_fault",
                kind: InvocationKind::Proc {
                    entry: "exercise_wire_msg",
                    args: &["2", "b\"timeout\""],
                },
                expected_substrings: &[
                    "outputs = [1013]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "protocol_adts_reactor_switch",
                kind: InvocationKind::Reactor {
                    reactor: "ProtocolSwitch",
                    steps: 5,
                },
                expected_substrings: &[
                    "OK: ProtocolSwitch completed 3 tag step(s) through (2, 0)",
                    "state src.sent = 2",
                    "state sw.last_hdr = (2, b\"LAM\\x02\")",
                    "state sink.checksum = 42",
                    "state audit.last_ver = 408",
                    "live_bufs = 0, leaked = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "wrapping_hash_kernel",
        entry_rel: "wrapping_hash_kernel.lam",
        package_root_rel: None,
        member_files: &["wrapping_hash_kernel.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "wrapping_hash_bytes",
                kind: InvocationKind::Proc {
                    entry: "hash_bytes",
                    args: &["b\"LAM\""],
                },
                expected_substrings: &["outputs = [7815823541624378846]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "wrapping_hash_boundaries",
                kind: InvocationKind::Proc {
                    entry: "wrap_max_plus_one",
                    args: &[],
                },
                expected_substrings: &["outputs = [-9223372036854775808]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "wrapping_hash_mix_pair",
                kind: InvocationKind::Proc {
                    entry: "mix_pair",
                    args: &["9223372036854775807", "-9223372036854775808"],
                },
                expected_substrings: &["outputs = [-7376628929740290969]"],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "compact_header_cache",
        entry_rel: "compact_header_cache.lam",
        package_root_rel: None,
        member_files: &["compact_header_cache.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "compact_header_slice_first",
                kind: InvocationKind::Proc {
                    entry: "compact_then_slice_first",
                    args: &["b\"LAM\\x01hello\"", "4", "5"],
                },
                expected_substrings: &["outputs = [104]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "compact_header_cache_reactor_2000",
                kind: InvocationKind::Reactor {
                    reactor: "CompactHeaderCache",
                    steps: 2000,
                },
                expected_substrings: &[
                    "OK: CompactHeaderCache completed 2000 tag step(s) through (1999, 0)",
                    "state cached = (1999, b\"LAM\\x01\")",
                    "last output last_hdr = Present(b\"LAM\\x01\")",
                    "live_bufs = 0, leaked = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "mutual_tco_fsm",
        entry_rel: "mutual_tco_fsm.lam",
        package_root_rel: None,
        member_files: &["mutual_tco_fsm.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "mutual_tco_state_a_300",
                kind: InvocationKind::Proc {
                    entry: "state_a",
                    args: &["300", "0"],
                },
                expected_substrings: &["outputs = [1500]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "mutual_tco_ping_buf",
                kind: InvocationKind::Proc {
                    entry: "ping_buf",
                    args: &["buf[0]", "6"],
                },
                expected_substrings: &[
                    "outputs = [0, buf#1[0, 1, 2, 1, 2, 1, 2]]",
                    "live_bufs = 1, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "generic_adts",
        entry_rel: "generic_adts.lam",
        package_root_rel: None,
        member_files: &["generic_adts.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "generic_adts_result_ok",
                kind: InvocationKind::Proc {
                    entry: "exercise_result_dce",
                    args: &["true", "30"],
                },
                expected_substrings: &[
                    "outputs = [42]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 1",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "generic_adts_result_err_dce_bug012",
                kind: InvocationKind::Proc {
                    entry: "exercise_result_dce",
                    args: &["false", "30"],
                },
                expected_substrings: &[
                    "outputs = [0]",
                    "live_bufs = 0, frozen_bufs = 0, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "generic_adts_pair_and_option",
                kind: InvocationKind::Proc {
                    entry: "exercise_pair_and_option",
                    args: &["10", "b\"LAM\""],
                },
                expected_substrings: &[
                    "outputs = [19]",
                    "live_bufs = 0, frozen_bufs = 1, freed_bufs = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "generic_adts_reactor_pipeline",
                kind: InvocationKind::Reactor {
                    reactor: "GenericPipeline",
                    steps: 5,
                },
                expected_substrings: &[
                    "OK: GenericPipeline completed 3 tag step(s) through (2, 0)",
                    "state src.sent = 2",
                    "state router.router_st = (inr((42, b\"OK\")), 547)",
                    "last output last_audit = Present(inr(503))",
                    "live_bufs = 0, leaked = 0",
                ],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "siphash_bitwise_kernel",
        entry_rel: "siphash_bitwise_kernel.lam",
        package_root_rel: None,
        member_files: &["siphash_bitwise_kernel.lam"],
        strict_i64: true,
        cases: &[
            DifferentialCase {
                tag: "siphash_bitwise_bytes",
                kind: InvocationKind::Proc {
                    entry: "siphash_bytes",
                    args: &["b\"LAM\\x01\"", "12345", "67890"],
                },
                expected_substrings: &["outputs = [-7312177842082406968]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "siphash_bitwise_octets",
                kind: InvocationKind::Proc {
                    entry: "extract_low_high_octets",
                    args: &["-1"],
                },
                expected_substrings: &["outputs = [510]"],
                assert_no_checked_i64_ops: true,
            },
            DifferentialCase {
                tag: "siphash_bitwise_identities",
                kind: InvocationKind::Proc {
                    entry: "bitwise_boundary_identities",
                    args: &[],
                },
                expected_substrings: &["outputs = [1]"],
                assert_no_checked_i64_ops: true,
            },
        ],
    },
    GalleryExample {
        name: "parallel_pooled_reactor",
        entry_rel: "parallel_pooled_reactor.lam",
        package_root_rel: None,
        member_files: &["parallel_pooled_reactor.lam"],
        strict_i64: true,
        cases: &[DifferentialCase {
            tag: "parallel_pooled_reactor_t1",
            kind: InvocationKind::Reactor {
                reactor: "ParallelHeaderCache",
                steps: 500,
            },
            expected_substrings: &[
                "OK: ParallelHeaderCache completed 500 tag step(s) through (499, 0)",
                "state clk.step = 499",
                "state a.cached = (499, b\"LAM\\x01\")",
                "state d.cached = (499, b\"LAM\\x01\")",
                "last output hdr_a = Present(b\"LAM\\x01\")",
                "last output hdr_d = Present(b\"LAM\\x01\")",
                "live_bufs = 0, leaked = 0",
            ],
            assert_no_checked_i64_ops: true,
        }],
    },
    GalleryExample {
        name: "monitored_ffi_watchdog",
        entry_rel: "monitored_ffi_watchdog.lam",
        package_root_rel: None,
        member_files: &["monitored_ffi_watchdog.lam"],
        strict_i64: true,
        cases: &[],
    },
];

fn push_common_path_args(
    args: &mut Vec<String>,
    root: &Path,
    entry_rel: &str,
    package_root_rel: Option<&str>,
) {
    args.push(root.join(entry_rel).to_string_lossy().into_owned());
    if let Some(pkg_rel) = package_root_rel {
        args.push("--package-root".to_string());
        args.push(root.join(pkg_rel).to_string_lossy().into_owned());
    }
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

const TESTED_EXAMPLE_NAMES: &[&str] = &[
    "buf_frame_codec",
    "zip_list_lens",
    "bytes_router",
    "zeno_retry_reactor",
    "strict_i64_kernel",
    "protocol_adts",
    "wrapping_hash_kernel",
    "compact_header_cache",
    "mutual_tco_fsm",
    "generic_adts",
    "siphash_bitwise_kernel",
    "parallel_pooled_reactor",
    "monitored_ffi_watchdog",
];

#[test]
fn examples_directory_has_no_untested_lam_files_and_readme_indexes_all_examples() {
    let root = examples_root();
    let mut discovered = BTreeSet::new();
    collect_lam_files(&root, &root, &mut discovered);
    assert!(
        !discovered.is_empty(),
        "examples/ must contain curated .lam programs"
    );

    let mut covered = BTreeSet::new();
    let mut gallery_names = BTreeSet::new();
    for ex in GALLERY {
        assert!(
            gallery_names.insert(ex.name),
            "duplicate gallery entry `{}`",
            ex.name
        );
        for &member in ex.member_files {
            assert!(
                root.join(member).is_file(),
                "manifest member `examples/{member}` does not exist on disk"
            );
            covered.insert(member.to_string());
        }
    }

    let tested_names: BTreeSet<&str> = TESTED_EXAMPLE_NAMES.iter().copied().collect();
    assert_eq!(
        gallery_names, tested_names,
        "every GALLERY entry must have a dedicated test function"
    );
    assert_eq!(
        discovered, covered,
        "every .lam file under examples/ must be registered in GALLERY"
    );

    let readme_path = root.join("README.md");
    let readme = fs::read_to_string(&readme_path).expect("read examples/README.md");
    for ex in GALLERY {
        assert!(
            readme.contains(ex.entry_rel),
            "examples/README.md must index `{}`",
            ex.entry_rel
        );
    }
}

fn verify_gallery_example(name: &str) {
    let root = examples_root();
    let ex = GALLERY
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("unknown gallery example `{name}`"));

    // 1. `laminar check`
    let mut check_args = vec!["check".to_string()];
    push_common_path_args(&mut check_args, &root, ex.entry_rel, ex.package_root_rel);
    let (rc, stdout, stderr) = run_laminar(&check_args);
    assert_eq!(
        rc, 0,
        "`laminar check` failed for `{}`:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        ex.name
    );
    assert!(
        stderr.is_empty(),
        "`check` wrote stderr for `{}`: {stderr}",
        ex.name
    );
    assert!(
        stdout.starts_with("OK: checked "),
        "unexpected `check` stdout for `{}`: {stdout}",
        ex.name
    );

    // 2. `laminar verify` (with `--strict-i64` when applicable)
    let mut verify_args = vec!["verify".to_string()];
    push_common_path_args(&mut verify_args, &root, ex.entry_rel, ex.package_root_rel);
    if ex.strict_i64 {
        verify_args.push("--strict-i64".to_string());
    }
    let (rc, stdout, stderr) = run_laminar(&verify_args);
    assert_eq!(
        rc, 0,
        "`laminar verify` failed for `{}`:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        ex.name
    );
    assert!(
        stderr.is_empty(),
        "`verify` wrote stderr for `{}`: {stderr}",
        ex.name
    );
    assert!(
        stdout.starts_with("OK: verified "),
        "unexpected `verify` stdout for `{}`: {stdout}",
        ex.name
    );

    // 3. `laminar emit-c` (`EntryMode::Library`) compiles cleanly under strict C99 (`cc -c`)
    let mut lib_c_args = vec!["emit-c".to_string()];
    push_common_path_args(&mut lib_c_args, &root, ex.entry_rel, ex.package_root_rel);
    if ex.strict_i64 {
        lib_c_args.push("--strict-i64".to_string());
    }
    let (rc, lib_c_src, stderr) = run_laminar(&lib_c_args);
    assert_eq!(
        rc, 0,
        "`laminar emit-c` (library) failed for `{}`:\nstdout:\n{lib_c_src}\nstderr:\n{stderr}",
        ex.name
    );
    assert!(stderr.is_empty());
    compile_c99_library_object(&format!("{}_lib", ex.name), &lib_c_src);

    // 4. Differential execution: `laminar run` vs `laminar emit-c` -> `cc -std=c99 -Werror -pedantic`
    for case in ex.cases {
        let mut run_args = vec!["run".to_string()];
        let mut emit_args = vec!["emit-c".to_string()];
        push_common_path_args(&mut run_args, &root, ex.entry_rel, ex.package_root_rel);
        push_common_path_args(&mut emit_args, &root, ex.entry_rel, ex.package_root_rel);

        match case.kind {
            InvocationKind::Proc { entry, args } => {
                for cmd_args in [&mut run_args, &mut emit_args] {
                    cmd_args.push("--entry".to_string());
                    cmd_args.push(entry.to_string());
                    for &a in args {
                        cmd_args.push("--arg".to_string());
                        cmd_args.push(a.to_string());
                    }
                }
            }
            InvocationKind::Reactor { reactor, steps } => {
                for cmd_args in [&mut run_args, &mut emit_args] {
                    cmd_args.push("--reactor".to_string());
                    cmd_args.push(reactor.to_string());
                    cmd_args.push("--steps".to_string());
                    cmd_args.push(steps.to_string());
                }
            }
        }

        if ex.strict_i64 {
            run_args.push("--strict-i64".to_string());
            emit_args.push("--strict-i64".to_string());
        }

        let (run_rc, run_out, run_err) = run_laminar(&run_args);
        assert_eq!(
            run_rc, 0,
            "`laminar run` failed for `{}`:\nstdout:\n{run_out}\nstderr:\n{run_err}",
            case.tag
        );
        assert!(
            run_err.is_empty(),
            "`laminar run` stderr for `{}`: {run_err}",
            case.tag
        );

        let (emit_rc, c_src, emit_err) = run_laminar(&emit_args);
        assert_eq!(
            emit_rc, 0,
            "`laminar emit-c` failed for `{}`:\nstdout:\n{c_src}\nstderr:\n{emit_err}",
            case.tag
        );
        assert!(
            emit_err.is_empty(),
            "`laminar emit-c` stderr for `{}`: {emit_err}",
            case.tag
        );

        if case.assert_no_checked_i64_ops {
            assert_elided_checked_arithmetic(case.tag, &c_src);
        }

        let (c_rc, c_out, c_err) = compile_and_run_c99(case.tag, &c_src);
        assert_eq!(
            c_rc, 0,
            "native C99 binary exited non-zero for `{}`:\nstdout:\n{c_out}\nstderr:\n{c_err}",
            case.tag
        );
        assert!(
            c_err.is_empty(),
            "native C99 binary stderr for `{}`: {c_err}",
            case.tag
        );

        match case.kind {
            InvocationKind::Proc { entry, .. } => {
                let run_lines: Vec<&str> = run_out.lines().collect();
                let c_lines: Vec<&str> = c_out.lines().collect();
                assert!(
                    run_lines
                        .first()
                        .is_some_and(|l| l.starts_with(&format!("OK: {entry} completed in "))),
                    "unexpected `laminar run` header for `{}`: {run_out}",
                    case.tag
                );
                assert_eq!(
                    c_lines.first().copied(),
                    Some(format!("OK: {entry}").as_str()),
                    "unexpected C99 header for `{}`: {c_out}",
                    case.tag
                );
                assert_eq!(
                    c_lines[1..],
                    run_lines[1..],
                    "differential stdout mismatch for proc `{}`:\n--- laminar run ---\n{run_out}\n--- native C99 ---\n{c_out}",
                    case.tag
                );
            }
            InvocationKind::Reactor { .. } => {
                assert_eq!(
                    c_out, run_out,
                    "differential stdout mismatch for reactor `{}`:\n--- laminar run ---\n{run_out}\n--- native C99 ---\n{c_out}",
                    case.tag
                );
            }
        }

        for &expected in case.expected_substrings {
            assert!(
                c_out.contains(expected),
                "expected `{expected}` in differential output of `{}`:\n{c_out}",
                case.tag
            );
        }
    }
}

#[test]
fn example_buf_frame_codec() {
    verify_gallery_example("buf_frame_codec");
}

#[test]
fn example_zip_list_lens() {
    verify_gallery_example("zip_list_lens");
}

#[test]
fn example_bytes_router_multifile_package() {
    verify_gallery_example("bytes_router");
}

#[test]
fn example_zeno_retry_reactor() {
    verify_gallery_example("zeno_retry_reactor");
}

#[test]
fn example_strict_i64_kernel() {
    verify_gallery_example("strict_i64_kernel");
}

#[test]
fn example_protocol_adts() {
    verify_gallery_example("protocol_adts");
}

#[test]
fn example_wrapping_hash_kernel() {
    verify_gallery_example("wrapping_hash_kernel");

    // Verify branch-free `uint64_t` lowering with zero checked-overflow helpers
    // and zero foreign `lam_ext_wrapping_*` declarations.
    let root = examples_root();
    let emit_args = vec![
        "emit-c".to_string(),
        root.join("wrapping_hash_kernel.lam")
            .to_string_lossy()
            .into_owned(),
        "--strict-i64".to_string(),
    ];
    let (rc, c_src, stderr) = run_laminar(&emit_args);
    assert_eq!(rc, 0, "emit-c failed:\nstdout:\n{c_src}\nstderr:\n{stderr}");
    assert!(stderr.is_empty());
    assert_elided_checked_arithmetic("wrapping_hash_kernel_lib", &c_src);
    assert!(
        c_src.contains("(int64_t)((uint64_t)("),
        "expected branch-free uint64_t wrapping arithmetic in C99:\n{c_src}"
    );
    for forbidden in [
        "lam_ext_wrapping_add_i64",
        "lam_ext_wrapping_sub_i64",
        "lam_ext_wrapping_mul_i64",
    ] {
        assert!(
            !c_src.contains(forbidden),
            "unexpected foreign extern `{forbidden}` in wrapping_hash_kernel C99"
        );
    }
}

#[test]
fn example_compact_header_cache() {
    verify_gallery_example("compact_header_cache");

    // Verify direct `lam_bytes_compact` lowering and O(1) bounded-slab epoch
    // telemetry under `LAMINAR_TRACE_EPOCHS=1` across 2,000 superdense steps.
    let root = examples_root();
    let emit_args = vec![
        "emit-c".to_string(),
        root.join("compact_header_cache.lam")
            .to_string_lossy()
            .into_owned(),
        "--reactor".to_string(),
        "CompactHeaderCache".to_string(),
        "--steps".to_string(),
        "2000".to_string(),
        "--strict-i64".to_string(),
    ];
    let (rc, c_src, stderr) = run_laminar(&emit_args);
    assert_eq!(rc, 0, "emit-c failed:\nstdout:\n{c_src}\nstderr:\n{stderr}");
    assert!(stderr.is_empty());
    assert!(
        c_src.contains("lam_bytes_compact("),
        "expected direct `lam_bytes_compact(` lowering in compact_header_cache C99"
    );
    assert!(
        !c_src.contains("lam_ext_compact_bytes"),
        "unexpected foreign extern `lam_ext_compact_bytes` in compact_header_cache C99"
    );

    let (c_rc, c_out, c_err) = compile_and_run_c99_with_env(
        "compact_header_cache_traced_2000",
        &c_src,
        &[("LAMINAR_TRACE_EPOCHS", Some("1"))],
    );
    assert_eq!(c_rc, 0, "traced C99 exited non-zero: stderr={c_err}");
    assert!(c_out.contains("OK: CompactHeaderCache completed 2000 tag step(s) through (1999, 0)"));
    assert!(c_out.contains("state cached = (1999, b\"LAM\\x01\")"));
    assert!(c_out.contains("last output last_hdr = Present(b\"LAM\\x01\")"));
    assert!(c_out.contains("live_bufs = 0, leaked = 0"));

    let stats = parse_epoch_stats(&c_err);
    assert_eq!(stats.sweeps, 2000);
    assert_eq!(stats.live_slabs, 1);
    assert!(
        stats.peak_slabs <= 3,
        "expected O(1) peak_slabs <= 3, got {:?}",
        stats
    );
    assert_eq!(stats.live_words, 4);
    assert_eq!(stats.live_bytes, 32);
    assert!(
        stats.peak_words >= 1028 && stats.peak_bytes < 32768,
        "expected bounded peak across 1028-word ephemeral frames, got {:?}",
        stats
    );
    assert_eq!(stats.total_alloc, 3998);
    assert_eq!(stats.total_freed, 3997);
    assert_eq!(stats.total_alloc - stats.total_freed, stats.live_slabs as u64);
}

#[test]
fn example_mutual_tco_fsm() {
    verify_gallery_example("mutual_tco_fsm");

    // Verify Tarjan SCC tagged-switch trampoline emission (`lam_tco_run_0`,
    // `lam_tco_run_1`) and 300,000-hop O(1)-stack native C99 execution.
    let root = examples_root();
    let emit_args = vec![
        "emit-c".to_string(),
        root.join("mutual_tco_fsm.lam")
            .to_string_lossy()
            .into_owned(),
        "--entry".to_string(),
        "state_a".to_string(),
        "--arg".to_string(),
        "300000".to_string(),
        "--arg".to_string(),
        "0".to_string(),
        "--strict-i64".to_string(),
    ];
    let (rc, c_src, stderr) = run_laminar(&emit_args);
    assert_eq!(rc, 0, "emit-c failed:\nstdout:\n{c_src}\nstderr:\n{stderr}");
    assert!(stderr.is_empty());
    assert_elided_checked_arithmetic("mutual_tco_fsm_300k", &c_src);
    for expected_sym in [
        "lam_tco_tag_0_t",
        "lam_tco_frame_0_t",
        "lam_tco_run_0(",
        "switch (_tag)",
        "lam_tco_ret_1_t",
        "lam_tco_run_1(",
    ] {
        assert!(
            c_src.contains(expected_sym),
            "expected mutual-TCO symbol `{expected_sym}` in emitted C99"
        );
    }

    let (c_rc, c_out, c_err) = compile_and_run_c99("mutual_tco_fsm_300k", &c_src);
    assert_eq!(c_rc, 0, "300k-hop C99 binary failed: stderr={c_err}");
    assert!(c_err.is_empty());
    assert_eq!(
        c_out,
        "OK: state_a\n  outputs = [1500000]\n  live_bufs = 0, frozen_bufs = 0, freed_bufs = 0\n"
    );
}

#[test]
fn example_generic_adts() {
    verify_gallery_example("generic_adts");
}

#[test]
fn example_siphash_bitwise_kernel() {
    verify_gallery_example("siphash_bitwise_kernel");

    let root = examples_root();
    let emit_args = vec![
        "emit-c".to_string(),
        root.join("siphash_bitwise_kernel.lam")
            .to_string_lossy()
            .into_owned(),
        "--strict-i64".to_string(),
    ];
    let (rc, c_src, stderr) = run_laminar(&emit_args);
    assert_eq!(rc, 0, "emit-c failed:\nstdout:\n{c_src}\nstderr:\n{stderr}");
    assert!(stderr.is_empty());
    assert_elided_checked_arithmetic("siphash_bitwise_kernel_lib", &c_src);
    assert!(
        c_src.contains("lam_rotr_i64("),
        "expected branch-free `lam_rotr_i64(` in emitted C99"
    );
    assert!(
        c_src.contains("(int64_t)((uint64_t)("),
        "expected branch-free `uint64_t` bitwise/wrapping arithmetic in C99"
    );
    for forbidden in [
        "lam_ext_bitand_i64",
        "lam_ext_bitor_i64",
        "lam_ext_bitxor_i64",
        "lam_ext_shl_i64",
        "lam_ext_lshr_i64",
        "lam_ext_rotr_i64",
        "lam_ext_wrapping_add_i64",
        "lam_ext_wrapping_sub_i64",
        "lam_ext_wrapping_mul_i64",
    ] {
        assert!(
            !c_src.contains(forbidden),
            "unexpected foreign extern `{forbidden}` in siphash_bitwise_kernel C99"
        );
    }
}

#[test]
fn example_parallel_pooled_reactor() {
    verify_gallery_example("parallel_pooled_reactor");

    let root = examples_root();
    let file_str = root
        .join("parallel_pooled_reactor.lam")
        .to_string_lossy()
        .into_owned();

    // 1. `laminar run --threads 1` vs `--threads 4` byte-identical stdout.
    let (r1_rc, r1_out, r1_err) = run_laminar(&[
        "run".to_string(),
        file_str.clone(),
        "--reactor".to_string(),
        "ParallelHeaderCache".to_string(),
        "--steps".to_string(),
        "500".to_string(),
        "--threads".to_string(),
        "1".to_string(),
        "--strict-i64".to_string(),
    ]);
    assert_eq!(r1_rc, 0, "run t1 failed:\n{r1_out}\n{r1_err}");
    assert!(r1_err.is_empty());

    let (r4_rc, r4_out, r4_err) = run_laminar(&[
        "run".to_string(),
        file_str.clone(),
        "--reactor".to_string(),
        "ParallelHeaderCache".to_string(),
        "--steps".to_string(),
        "500".to_string(),
        "--threads".to_string(),
        "4".to_string(),
        "--strict-i64".to_string(),
    ]);
    assert_eq!(r4_rc, 0, "run t4 failed:\n{r4_out}\n{r4_err}");
    assert!(r4_err.is_empty());
    assert_eq!(r4_out, r1_out, "laminar run 1-vs-4 stdout diverged");

    // 2. `laminar emit-c --threads 1`: zero `pthread` symbols, compiles without `-pthread`.
    let (e1_rc, c1_src, e1_err) = run_laminar(&[
        "emit-c".to_string(),
        file_str.clone(),
        "--reactor".to_string(),
        "ParallelHeaderCache".to_string(),
        "--steps".to_string(),
        "500".to_string(),
        "--threads".to_string(),
        "1".to_string(),
        "--strict-i64".to_string(),
    ]);
    assert_eq!(e1_rc, 0, "emit-c t1 failed:\n{c1_src}\n{e1_err}");
    assert!(e1_err.is_empty());
    assert!(!c1_src.contains("<pthread.h>"));
    assert!(!c1_src.contains("pthread_"));
    let (c1_rc, c1_out, c1_err) =
        compile_and_run_c99_ext("parallel_pooled_t1", &c1_src, false, &[("LAMINAR_TRACE_EPOCHS", None)]);
    assert_eq!(c1_rc, 0, "c99 t1 failed: {c1_err}");
    assert!(c1_err.is_empty());
    assert_eq!(c1_out, r1_out, "C99 t1 diverged from laminar run");

    // 3. `laminar emit-c --strict-i64 --threads 4 --slab-pool`: compiles with
    //    `cc -std=c99 -pthread -Wall -Wextra -Werror -pedantic -O2`, matches `laminar run`
    //    byte-for-byte, and reports `LAMINAR_TRACE_EPOCHS=1` pool recycling metrics!
    let (e4_rc, c4_src, e4_err) = run_laminar(&[
        "emit-c".to_string(),
        file_str,
        "--reactor".to_string(),
        "ParallelHeaderCache".to_string(),
        "--steps".to_string(),
        "500".to_string(),
        "--threads".to_string(),
        "4".to_string(),
        "--slab-pool".to_string(),
        "--strict-i64".to_string(),
    ]);
    assert_eq!(e4_rc, 0, "emit-c t4 slab-pool failed:\n{c4_src}\n{e4_err}");
    assert!(e4_err.is_empty());
    assert!(c4_src.contains("#include <pthread.h>"));
    assert!(c4_src.contains("lam_slab_pool_t"));

    let (c4_rc, c4_out, c4_err) = compile_and_run_c99_ext(
        "parallel_pooled_t4_slab_pool",
        &c4_src,
        true,
        &[("LAMINAR_TRACE_EPOCHS", Some("1"))],
    );
    assert_eq!(c4_rc, 0, "c99 t4 slab-pool failed: {c4_err}");
    assert_eq!(c4_out, r1_out, "C99 t4 --slab-pool diverged from laminar run");

    let stats = parse_epoch_stats(&c4_err);
    assert_eq!(stats.sweeps, 500);
    assert_eq!(stats.live_slabs, 4);
    assert!(
        stats.peak_slabs <= 16,
        "expected O(1) peak_slabs <= 16, got {:?}",
        stats
    );
    assert_eq!(stats.live_words, 16);
    assert_eq!(stats.live_bytes, 128);
    assert_eq!(stats.total_alloc - stats.total_freed, stats.live_slabs as u64);
    let pool_hits = stats.pool_hits.expect("expected pool_hits in traced output");
    let pool_misses = stats.pool_misses.expect("expected pool_misses in traced output");
    let pool_recycled = stats
        .pool_recycled
        .expect("expected pool_recycled in traced output");
    let pool_cached = stats
        .pool_cached_slabs
        .expect("expected pool_cached_slabs in traced output");
    assert!(
        pool_hits > 10_000,
        "expected heavy steady-state pool recycling (pool_hits > 10000), got {:?}",
        stats
    );
    assert!(
        pool_misses <= 88,
        "expected bounded warmup pool_misses <= 88, got {:?}",
        stats
    );
    assert!(pool_recycled > 10_000);
    assert!(pool_cached > 0);
}

#[test]
fn example_monitored_ffi_watchdog() {
    use laminar_cli::run_cli_with_host;
    use laminar_lpvm::{ClockDriver, HostRegistry, TimerDriver};

    verify_gallery_example("monitored_ffi_watchdog");

    let root = examples_root();
    let file_path = root.join("monitored_ffi_watchdog.lam");
    let file_str = file_path.to_string_lossy().into_owned();

    // 1. Verified `emit-c --strict-i64 --monitored-ffi` emits Layer-2/3 wrappers.
    let (rc, mon_c, stderr) = run_laminar(&[
        "emit-c".to_string(),
        file_str.clone(),
        "--strict-i64".to_string(),
        "--monitored-ffi".to_string(),
    ]);
    assert_eq!(rc, 0, "emit-c --monitored-ffi failed:\n{mon_c}\n{stderr}");
    assert!(stderr.is_empty());
    assert!(mon_c.contains("lam_monitored_ext_read_u16_be("));
    assert!(mon_c.contains("lam_monitored_ext_append_u32_be("));
    assert!(mon_c.contains("lam_i65_add_i64("));
    assert!(!mon_c.contains("__int128"));

    // 2. Compliant C99 driver passes Layer-2 & Layer-3 checks cleanly.
    let mut compliant_src = mon_c.clone();
    compliant_src.push_str(
        r#"
static int64_t g_clock_ns = INT64_C(1000);
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    return (lam_get_byte(pkt, off, "host") << 8) | lam_get_byte(pkt, off + 1, "host");
}
lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t b, int64_t x) {
    b = lam_append_int(b, (x >> 24) & 0xFF);
    b = lam_append_int(b, (x >> 16) & 0xFF);
    b = lam_append_int(b, (x >> 8) & 0xFF);
    b = lam_append_int(b, x & 0xFF);
    return (lam_ret_ext_append_u32_be_t){ .out_0 = INT64_C(4), .out_1 = b };
}
int64_t lam_ext_host_clock_now_ns(void) {
    int64_t cur = g_clock_ns;
    g_clock_ns += INT64_C(2500);
    return cur;
}
lam_handle_t lam_ext_host_timer_arm(int64_t delay_ns) {
    (void)delay_ns;
    return lam_alloc_handle("timer");
}
lam_ret_ext_host_timer_is_ready_t lam_ext_host_timer_is_ready(lam_handle_t h) {
    return (lam_ret_ext_host_timer_is_ready_t){ .out_0 = true, .out_1 = h };
}
void lam_ext_host_timer_cancel(lam_handle_t h) {
    lam_close_handle_void(h);
}
int main(void) {
    static const int64_t raw[2] = { 0x01, 0xBB };
    lam_bytes_t pkt = { .data = raw, .offset = 0, .len = 2 };
    lam_buf_t b = lam_alloc_buf_empty();
    lam_bytes_t framed = lam_p_reframe_port(b, pkt, INT64_C(0));
    int64_t ts = lam_p_sample_monotonic_ns();
    printf("len=%" PRId64 " b2=%" PRId64 " b3=%" PRId64 " ts=%" PRId64 " live=%zu\n",
           framed.len, framed.data[2], framed.data[3], ts, lam_rt_live_bufs);
    lam_rt_release_frozen();
    return 0;
}
"#,
    );
    let (ok_rc, ok_out, ok_err) =
        compile_and_run_c99("monitored_ffi_watchdog_compliant", &compliant_src);
    assert_eq!(ok_rc, 0, "compliant driver failed: stderr={ok_err}");
    assert!(ok_err.is_empty());
    assert_eq!(ok_out, "len=4 b2=1 b3=187 ts=1000 live=0\n");

    // 3. Buggy C stub falsifying Layer-3 `ensures` (`read_u16_be` returns -1) traps
    //    deterministically with `E-FFI-CONTRACT-VIOLATION` (`(host)` blame).
    let mut bad_l3_src = mon_c.clone();
    bad_l3_src.push_str(
        r#"
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    (void)pkt; (void)off;
    return INT64_C(-1);
}
lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t b, int64_t x) {
    (void)x;
    return (lam_ret_ext_append_u32_be_t){ .out_0 = INT64_C(4), .out_1 = b };
}
int64_t lam_ext_host_clock_now_ns(void) { return INT64_C(0); }
lam_handle_t lam_ext_host_timer_arm(int64_t d) { (void)d; return lam_alloc_handle("t"); }
lam_ret_ext_host_timer_is_ready_t lam_ext_host_timer_is_ready(lam_handle_t h) {
    return (lam_ret_ext_host_timer_is_ready_t){ .out_0 = true, .out_1 = h };
}
void lam_ext_host_timer_cancel(lam_handle_t h) { lam_close_handle_void(h); }
int main(void) {
    static const int64_t raw[2] = { 0x01, 0xBB };
    lam_bytes_t pkt = { .data = raw, .offset = 0, .len = 2 };
    lam_buf_t b = lam_alloc_buf_empty();
    (void)lam_p_reframe_port(b, pkt, INT64_C(0));
    return 0;
}
"#,
    );
    let (l3_rc, l3_out, l3_err) = compile_and_run_c99("monitored_ffi_watchdog_bad_l3", &bad_l3_src);
    assert_eq!(l3_rc, 1, "expected Layer-3 trap exit 1, stdout={l3_out}");
    assert!(
        l3_err.contains("LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (host):"),
        "expected Layer-3 host contract trap, got:\n{l3_err}"
    );

    // 4. Buggy C stub returning NULL `lam_buf_t` AND wrong scalar `-1` traps at
    //    Step 6 (Layer-2 `E-FFI-LINEAR-VIOLATION`) strictly before Step 7 (`ensures`)!
    let mut bad_l2_src = mon_c;
    bad_l2_src.push_str(
        r#"
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    (void)pkt; (void)off;
    return INT64_C(443);
}
lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t b, int64_t x) {
    (void)b; (void)x;
    lam_buf_t bad = { .data = NULL, .len = 0, .cap = 0, .id = 0 };
    return (lam_ret_ext_append_u32_be_t){ .out_0 = INT64_C(-1), .out_1 = bad };
}
int64_t lam_ext_host_clock_now_ns(void) { return INT64_C(0); }
lam_handle_t lam_ext_host_timer_arm(int64_t d) { (void)d; return lam_alloc_handle("t"); }
lam_ret_ext_host_timer_is_ready_t lam_ext_host_timer_is_ready(lam_handle_t h) {
    return (lam_ret_ext_host_timer_is_ready_t){ .out_0 = true, .out_1 = h };
}
void lam_ext_host_timer_cancel(lam_handle_t h) { lam_close_handle_void(h); }
int main(void) {
    static const int64_t raw[2] = { 0x01, 0xBB };
    lam_bytes_t pkt = { .data = raw, .offset = 0, .len = 2 };
    lam_buf_t b = lam_alloc_buf_empty();
    (void)lam_p_reframe_port(b, pkt, INT64_C(0));
    return 0;
}
"#,
    );
    let (l2_rc, l2_out, l2_err) = compile_and_run_c99("monitored_ffi_watchdog_bad_l2", &bad_l2_src);
    assert_eq!(l2_rc, 1, "expected Layer-2 trap exit 1, stdout={l2_out}");
    assert!(
        l2_err.contains("LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]:"),
        "expected Layer-2 linear violation before Layer-3 ensures, got:\n{l2_err}"
    );

    // 5. `--no-verify --monitored-ffi` enables `RequiresAndEnsures`, trapping
    //    unverified caller precondition violations with `(caller)` blame.
    let (nv_rc, nv_c, nv_err) = run_laminar(&[
        "emit-c".to_string(),
        file_str,
        "--no-verify".to_string(),
        "--monitored-ffi".to_string(),
    ]);
    assert_eq!(nv_rc, 0, "emit-c --no-verify --monitored-ffi failed:\n{nv_c}\n{nv_err}");
    let mut bad_caller_src = nv_c;
    bad_caller_src.push_str(
        r#"
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    (void)pkt; (void)off;
    return INT64_C(443);
}
lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t b, int64_t x) {
    (void)x;
    return (lam_ret_ext_append_u32_be_t){ .out_0 = INT64_C(4), .out_1 = b };
}
int64_t lam_ext_host_clock_now_ns(void) { return INT64_C(0); }
lam_handle_t lam_ext_host_timer_arm(int64_t d) { (void)d; return lam_alloc_handle("t"); }
lam_ret_ext_host_timer_is_ready_t lam_ext_host_timer_is_ready(lam_handle_t h) {
    return (lam_ret_ext_host_timer_is_ready_t){ .out_0 = true, .out_1 = h };
}
void lam_ext_host_timer_cancel(lam_handle_t h) { lam_close_handle_void(h); }
int main(void) {
    static const int64_t raw[2] = { 0x01, 0xBB };
    lam_bytes_t pkt = { .data = raw, .offset = 0, .len = 2 };
    lam_buf_t b = lam_alloc_buf_empty();
    /* Violates `requires 0 <= off && off + 2 <= len(pkt)` with `off = 1` on len=2 */
    (void)lam_p_reframe_port(b, pkt, INT64_C(1));
    return 0;
}
"#,
    );
    let (caller_rc, caller_out, caller_err) =
        compile_and_run_c99("monitored_ffi_watchdog_bad_caller", &bad_caller_src);
    assert_eq!(caller_rc, 1, "expected caller trap exit 1, stdout={caller_out}");
    assert!(
        caller_err.contains("LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (caller):"),
        "expected Layer-3 caller precondition trap, got:\n{caller_err}"
    );

    // 6. Execute `DeadlineWatchdog` against pure-`std` Rust `ClockDriver` + `TimerDriver`
    //    across `--threads 1` and `--threads 2` with deterministic output parity!
    let src = fs::read_to_string(&file_path).expect("read monitored_ffi_watchdog.lam");
    let mut baseline: Option<String> = None;
    for threads in ["1", "2"] {
        let clock = ClockDriver::virtual_at(1_000, 2_500);
        let timer = TimerDriver::with_clock(clock.clone());
        let mut host = HostRegistry::new();
        clock.register(&mut host).expect("register clock");
        timer.register(&mut host).expect("register timer");
        host.register_raw(
            laminar_lpvm::ExternSig::new(
                "read_u16_be",
                vec![laminar_lpvm::frozen_bytes_type(), laminar_core::PlainType::int()],
                vec![laminar_core::PlainType::int()],
            ),
            laminar_lpvm::HostPurity::Pure,
            |_ctx, _args| Ok(vec![laminar_lpvm::RtVal::Int(443)]),
        )
        .expect("register read_u16_be");
        host.register_raw(
            laminar_lpvm::ExternSig::new(
                "append_u32_be",
                vec![laminar_core::PlainType::resource("Buf"), laminar_core::PlainType::int()],
                vec![laminar_core::PlainType::int(), laminar_core::PlainType::resource("Buf")],
            ),
            laminar_lpvm::HostPurity::EffectRoot,
            |_ctx, mut args| {
                let b = args.remove(0);
                Ok(vec![laminar_lpvm::RtVal::Int(4), b])
            },
        )
        .expect("register append_u32_be");

        let outcome = run_cli_with_host(
            [
                "run",
                "monitored_ffi_watchdog.lam",
                "--reactor",
                "DeadlineWatchdog",
                "--steps",
                "5",
                "--threads",
                threads,
                "--strict-i64",
            ],
            |_| Ok(src.clone()),
            &mut host,
        );
        assert_eq!(outcome.exit_code, 0, "DeadlineWatchdog t={threads}: {outcome:?}");
        assert!(outcome.stderr.is_empty());
        assert!(outcome.stdout.contains("OK: DeadlineWatchdog completed 3 tag step(s) through (2000, 0)"));
        assert!(outcome.stdout.contains("last output fired_at_ns = Present(8500)"));
        if let Some(base) = &baseline {
            assert_eq!(&outcome.stdout, base);
        } else {
            baseline = Some(outcome.stdout);
        }
    }
}
