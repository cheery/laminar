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

fn compile_and_run_c99_with_env(
    tag: &str,
    c_src: &str,
    envs: &[(&str, Option<&str>)],
) -> (i32, String, String) {
    let tmp = TempBuildDir::new(tag);
    let c_path = tmp.dir.join("main.c");
    let bin_path = tmp.dir.join("prog");
    fs::write(&c_path, c_src).expect("write emitted c99 source");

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
        .arg(&bin_path)
        .output()
        .expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "cc failed for `{tag}`:\nstderr:\n{}\n--- C99 ---\n{c_src}",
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

fn compile_and_run_c99(tag: &str, c_src: &str) -> (i32, String, String) {
    compile_and_run_c99_with_env(tag, c_src, &[("LAMINAR_TRACE_EPOCHS", None)])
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
