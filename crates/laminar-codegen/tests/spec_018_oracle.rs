//! Comprehensive `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential and
//! negative-trap execution oracle tests for Specification 018 (`C-054`):
//! 1. Pure UB-free bitwise, shift, and rotate `i64` C99 lowering (`POS-01`).
//! 2. Portable 65-bit `lam_i65_t` overflow boundary arithmetic (zero `__int128`).
//! 3. Monitored C99 FFI contract wrappers (`POS-02`, `NEG-02`, `NEG-03`, `Disabled` zero-overhead).
//! 4. Optional `MockDeterministic` and `PosixOs` C99 OS driver helpers (`POS-03`, `POS-04`).
//! 5. Combined `--monitored-ffi` + `--threads 2` + `--slab-pool` race-free compilation & execution.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use laminar_codegen::{
    emit_c99_driver_header, emit_c99_driver_impl, emit_c_module, C99DriverMode, C99FfiMonitorMode,
    CExternParallelAttr, CExternPurity, CInitVal, CParallelEffectTarget, CParallelPortSpec,
    CParallelReactionSpec, CParallelReactorPlan, CParallelTriggerSource, CodegenExtern,
    CodegenOptions, EntryMode, ReactorHarnessSpec, ReactorPortSpec, ReactorStateSlotSpec,
};
use laminar_core::{
    CmpOp, LinTerm, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, PosTerm,
    ProcContracts, RelAtom, Span, TypedReg,
};
use laminar_lpvm::{eval_proc, eval_proc_with_host, ClockDriver, HostRegistry, RtVal, TimerDriver};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempBuildDir {
    dir: PathBuf,
}

impl TempBuildDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("laminar-spec018-{tag}-{pid}-{seq}"));
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self { dir }
    }

    fn write_file(&self, name: &str, content: &str) -> PathBuf {
        let path = self.dir.join(name);
        fs::write(&path, content).expect("write temp source file");
        path
    }
}

impl Drop for TempBuildDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

struct RunResult {
    exit_code: i32,
    stdout: String,
    stderr: String,
}

fn compile_and_run(tag: &str, extra_flags: &[&str], sources: &[(&str, &str)]) -> RunResult {
    let tmp = TempBuildDir::new(tag);
    let mut c_paths = Vec::with_capacity(sources.len());
    for &(fname, code) in sources {
        let path = tmp.write_file(fname, code);
        if fname.ends_with(".c") {
            c_paths.push(path);
        }
    }
    let bin_path = tmp.dir.join("prog");

    let mut cmd = Command::new("cc");
    cmd.args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2"]);
    cmd.args(extra_flags);
    cmd.arg("-I").arg(&tmp.dir);
    for p in &c_paths {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(&bin_path);

    let cc_out = cmd.output().expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "C99 compilation failed for `{tag}`:\nstdout:\n{}\nstderr:\n{}\n--- C99 SOURCE ({}) ---\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        sources[0].0,
        sources[0].1
    );

    let run_out = Command::new(&bin_path).output().expect("run compiled binary");
    RunResult {
        exit_code: run_out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&run_out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&run_out.stderr).into_owned(),
    }
}

fn bytes_ty() -> PlainType {
    PlainType::shared(PlainType::resource("Bytes"))
}

fn buf_ty() -> PlainType {
    PlainType::resource("Buf")
}

fn handle_ty() -> PlainType {
    PlainType::resource("Handle")
}

fn rel(op: CmpOp, lhs: LinTerm, rhs: LinTerm) -> RelAtom {
    RelAtom { op, lhs, rhs }
}

// ============================================================================
// Test 1: POS-01 — Pure Bitwise, Shift & Rotate C99 Lowering & Differential
// ============================================================================

#[test]
fn spec_018_pos_01_bitwise_shift_rotate_edge_cases_and_siphash_differential() {
    let ops = [
        ("do_and", "bitand_i64", true),
        ("do_or", "bitor_i64", false),
        ("do_xor", "bitxor_i64", true),
        ("do_shl", "shl_i64", false),
        ("do_lshr", "lshr_i64", true),
        ("do_rotr", "rotr_i64", false),
    ];

    let mut procs = Vec::new();
    let mut externs = Vec::new();
    for (pname, op, use_primop) in ops {
        externs.push(CodegenExtern {
            name: op.into(),
            inputs: vec![PlainType::int(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic(op),
        });
        let goal = if use_primop {
            LpvmGoal::PrimOp {
                op: op.into(),
                inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("z_0", PlainType::int())],
            }
        } else {
            LpvmGoal::Call {
                callee: op.into(),
                inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("z_0", PlainType::int())],
            }
        };
        procs.push(LpvmProc::new(
            pname,
            vec![
                TypedReg::new("a_0", PlainType::int()),
                TypedReg::new("b_0", PlainType::int()),
            ],
            vec![TypedReg::new("z_0", PlainType::int())],
            LpvmBody::done(vec![goal]),
        ));
    }

    // SipHash-style ARX mixer combining wrapping_add_i64 + all 6 bitwise/shift/rotate ops.
    procs.push(LpvmProc::new(
        "arx_round",
        vec![
            TypedReg::new("v0_0", PlainType::int()),
            TypedReg::new("v1_0", PlainType::int()),
            TypedReg::new("key_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "wrapping_add_i64".into(),
                inputs: vec![LpvmVal::reg("v0_0"), LpvmVal::reg("v1_0")],
                outputs: vec![TypedReg::new("s0_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "rotr_i64".into(),
                inputs: vec![LpvmVal::reg("v1_0"), LpvmVal::IntLit(51)],
                outputs: vec![TypedReg::new("r1_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "bitxor_i64".into(),
                inputs: vec![LpvmVal::reg("r1_0"), LpvmVal::reg("s0_0")],
                outputs: vec![TypedReg::new("x1_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "shl_i64".into(),
                inputs: vec![LpvmVal::reg("x1_0"), LpvmVal::IntLit(3)],
                outputs: vec![TypedReg::new("hi_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "lshr_i64".into(),
                inputs: vec![LpvmVal::reg("key_0"), LpvmVal::IntLit(5)],
                outputs: vec![TypedReg::new("lo_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "bitand_i64".into(),
                inputs: vec![LpvmVal::reg("lo_0"), LpvmVal::IntLit(0x7FFF_FFFF)],
                outputs: vec![TypedReg::new("lo_m_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "bitxor_i64".into(),
                inputs: vec![LpvmVal::reg("s0_0"), LpvmVal::reg("hi_0")],
                outputs: vec![TypedReg::new("t0_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "bitor_i64".into(),
                inputs: vec![LpvmVal::reg("t0_0"), LpvmVal::reg("lo_m_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            },
        ]),
    ));

    let module = LpvmModule { procs };
    let c_lib = emit_c_module(&module, &externs, &CodegenOptions::default())
        .expect("emit bitwise library");

    // Verify ZERO foreign prototypes and ZERO checked overflow calls inside generated procedures.
    assert!(
        !c_lib.contains("lam_ext_"),
        "builtins must emit zero foreign prototypes"
    );
    let proc_section = c_lib
        .split("/* Defined Laminar procedure return structs & forward prototypes */")
        .nth(1)
        .expect("proc section present");
    assert!(
        !proc_section.contains("_checked("),
        "bitwise/wrapping procs must emit zero checked overflow helper calls"
    );
    assert!(proc_section.contains("lam_rotr_i64("));
    assert!(proc_section.contains("UINT64_C(63)"));

    // Build differential test cases verified against `laminar_lpvm::eval_proc`.
    let test_vals = [
        0_i64,
        1,
        -1,
        255,
        i64::MIN,
        i64::MAX,
        0x0123_4567_89ab_cdef_i64,
        -0x0fed_cba9_8765_4321_i64,
    ];
    let shift_vals = [0_i64, 1, 5, 51, 63, 64, -1, -64, i64::MIN, i64::MAX];

    let mut c_main = String::from("int main(void) {\n");
    let mut expected_lines = Vec::new();

    for &(pname, _, _) in &ops {
        for &a in &test_vals {
            for &b in &shift_vals {
                let (outs, _) = eval_proc(
                    &module,
                    pname,
                    vec![RtVal::Int(a), RtVal::Int(b)],
                    1024,
                )
                .expect("lpvm eval bitwise");
                let RtVal::Int(exp) = outs[0] else {
                    panic!("expected Int output");
                };
                expected_lines.push(format!("{pname}({a},{b})={exp}"));
                let a_lit = if a == i64::MIN {
                    "INT64_MIN".to_string()
                } else {
                    format!("INT64_C({a})")
                };
                let b_lit = if b == i64::MIN {
                    "INT64_MIN".to_string()
                } else {
                    format!("INT64_C({b})")
                };
                c_main.push_str(&format!(
                    "    printf(\"{pname}(%\" PRId64 \",%\" PRId64 \")=%\" PRId64 \"\\n\", {a_lit}, {b_lit}, lam_p_{pname}({a_lit}, {b_lit}));\n"
                ));
            }
        }
    }

    // Check SipHash ARX round differential parity.
    for &(v0, v1, key) in &[
        (0_i64, 0_i64, 0_i64),
        (i64::MAX, i64::MIN, -1_i64),
        (0x736f6d6570736575_i64, 0x646f72616e646f6d_i64, 0x6c7967656e657261_i64),
        (-123456789012345_i64, 987654321098765_i64, -1_i64),
    ] {
        let (outs, _) = eval_proc(
            &module,
            "arx_round",
            vec![RtVal::Int(v0), RtVal::Int(v1), RtVal::Int(key)],
            1024,
        )
        .expect("lpvm eval arx_round");
        let RtVal::Int(exp) = outs[0] else {
            panic!("expected Int");
        };
        expected_lines.push(format!("arx={exp}"));
        let fmt_lit = |n: i64| {
            if n == i64::MIN {
                "INT64_MIN".to_string()
            } else {
                format!("INT64_C({n})")
            }
        };
        c_main.push_str(&format!(
            "    printf(\"arx=%\" PRId64 \"\\n\", lam_p_arx_round({}, {}, {}));\n",
            fmt_lit(v0),
            fmt_lit(v1),
            fmt_lit(key)
        ));
    }

    // Explicit edge identity checks in C99 as well.
    c_main.push_str(
        r#"    if (lam_p_do_lshr(INT64_C(-1), INT64_C(1)) != INT64_MAX) { return 2; }
    if (lam_p_do_shl(INT64_C(1), INT64_C(63)) != INT64_MIN) { return 3; }
    if (lam_p_do_shl(INT64_C(1), INT64_C(64)) != INT64_C(1)) { return 4; }
    if (lam_p_do_rotr(INT64_C(1), INT64_C(0)) != INT64_C(1)) { return 5; }
    if (lam_p_do_rotr(INT64_C(1), INT64_C(64)) != INT64_C(1)) { return 6; }
    if (lam_p_do_rotr(INT64_C(1), INT64_C(1)) != INT64_MIN) { return 7; }
    if (lam_p_do_rotr(INT64_C(1), INT64_C(-1)) != INT64_C(2)) { return 8; }
    return 0;
}
"#,
    );

    let full_src = format!("{c_lib}\n{c_main}");
    let res = compile_and_run("pos_01_bitwise", &[], &[("main.c", &full_src)]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    let actual_lines: Vec<&str> = res.stdout.lines().collect();
    assert_eq!(actual_lines.len(), expected_lines.len());
    for (act, exp) in actual_lines.iter().zip(expected_lines.iter()) {
        assert_eq!(act, exp);
    }
}

// ============================================================================
// Test 2: Portable 65-bit `lam_i65_t` Overflow Boundaries (Zero `__int128`)
// ============================================================================

#[test]
fn spec_018_lam_i65_overflow_boundaries_and_zero_int128() {
    let module = LpvmModule { procs: vec![] };
    let opts = CodegenOptions::new().with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures);
    let c_lib = emit_c_module(&module, &[], &opts).expect("emit monitored prelude");

    assert!(
        !c_lib.contains("__int128"),
        "monitored C99 output must NEVER use GNU __int128 extension"
    );
    assert!(c_lib.contains("lam_i65_t"));
    assert!(c_lib.contains("lam_i65_add_i64"));
    assert!(c_lib.contains("lam_i65_cmp"));
    assert!(c_lib.contains("lam_fmt_i65"));

    let cases: &[(i64, i64)] = &[
        (0, 0),
        (1, -1),
        (-1, 1),
        (-5, 0),
        (i64::MAX, 0),
        (i64::MIN, 0),
        (i64::MAX, 1),
        (i64::MIN, -1),
        (i64::MAX, i64::MAX),
        (i64::MIN, i64::MIN),
        (i64::MIN, i64::MAX),
        (i64::MAX, i64::MIN),
    ];

    let mut c_main = String::from("int main(void) {\n");
    let mut expected = String::new();
    for &(a, b) in cases {
        let sum = i128::from(a) + i128::from(b);
        expected.push_str(&format!("{sum}\n"));
        let a_s = if a == i64::MIN {
            "INT64_MIN".to_string()
        } else {
            format!("INT64_C({a})")
        };
        let b_s = if b == i64::MIN {
            "INT64_MIN".to_string()
        } else {
            format!("INT64_C({b})")
        };
        c_main.push_str(&format!(
            "    lam_fmt_i65(stdout, lam_i65_add_i64({a_s}, {b_s})); putchar('\\n');\n"
        ));
    }

    // Verify exact mathematical ordering across overflow boundaries.
    c_main.push_str(
        r#"    if (!(lam_i65_cmp(lam_i65_add_i64(INT64_MAX, INT64_C(1)), lam_i65_add_i64(INT64_MAX, INT64_C(0))) > 0)) { return 10; }
    if (!(lam_i65_cmp(lam_i65_add_i64(INT64_MIN, INT64_C(-1)), lam_i65_add_i64(INT64_MIN, INT64_C(0))) < 0)) { return 11; }
    if (!(lam_i65_cmp(lam_i65_add_i64(INT64_MIN, INT64_MIN), lam_i65_add_i64(INT64_MIN, INT64_C(-1))) < 0)) { return 12; }
    if (!(lam_i65_cmp(lam_i65_add_i64(INT64_MAX, INT64_MAX), lam_i65_add_i64(INT64_MAX, INT64_C(1))) > 0)) { return 13; }
    if (!(lam_i65_cmp(lam_i65_add_i64(INT64_MIN, INT64_MAX), lam_i65_add_i64(INT64_C(-1), INT64_C(0))) == 0)) { return 14; }
    return 0;
}
"#,
    );

    let full_src = format!("{c_lib}\n{c_main}");
    let res = compile_and_run("i65_boundaries", &[], &[("main.c", &full_src)]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert_eq!(res.stdout, expected);
}

// ============================================================================
// Test 3: POS-02 — Zero-Overhead Disabled Mode & Passing Monitored FFI
// ============================================================================

#[test]
fn spec_018_pos_02_monitored_ffi_zero_overhead_disabled_and_passing_contracts() {
    let externs = vec![
        CodegenExtern {
            name: "read_u16_be".into(),
            inputs: vec![bytes_ty(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("read_u16_be"),
        },
        CodegenExtern {
            name: "append_u32_be".into(),
            inputs: vec![buf_ty(), PlainType::int()],
            outputs: vec![PlainType::int(), buf_ty()],
            span: Span::synthetic("append_u32_be"),
        },
        // Unused extern: must compile with zero `-Werror=unused-function` warnings!
        CodegenExtern {
            name: "unused_ext".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("unused_ext"),
        },
    ];

    let mut contracts = BTreeMap::new();
    contracts.insert(
        "read_u16_be".into(),
        ProcContracts {
            requires: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("in_1".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::VarOffset {
                        reg: "in_1".into(),
                        offset: 2,
                    },
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "in_0".into(),
                    }),
                ),
            ],
            ensures: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::Base(PosTerm::Const(65535)),
                ),
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "append_u32_be".into(),
        ProcContracts {
            requires: vec![rel(
                CmpOp::Le,
                LinTerm::Base(PosTerm::Const(0)),
                LinTerm::Base(PosTerm::Var("in_1".into())),
            )],
            ensures: vec![
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::Base(PosTerm::Const(4)),
                ),
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                    LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 4,
                    },
                ),
            ],
            decreases: None,
        },
    );

    let reframe_proc = LpvmProc::new(
        "reframe_port",
        vec![
            TypedReg::new("b_0", buf_ty()),
            TypedReg::new("pkt_0", bytes_ty()),
            TypedReg::new("off_0", PlainType::int()),
        ],
        vec![TypedReg::new("res_0", bytes_ty())],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "read_u16_be".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("off_0")],
                outputs: vec![TypedReg::new("port_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "append_u32_be".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("port_0")],
                outputs: vec![
                    TypedReg::new("written_0", PlainType::int()),
                    TypedReg::new("b_1", buf_ty()),
                ],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_1")],
                outputs: vec![TypedReg::new("res_0", bytes_ty())],
            },
        ]),
    );
    let module = LpvmModule {
        procs: vec![reframe_proc],
    };

    // 1. Disabled mode: ZERO overhead invariant.
    let disabled_opts = CodegenOptions::new()
        .with_monitored_ffi(C99FfiMonitorMode::Disabled)
        .with_extern_contracts(contracts.clone())
        .with_entry_mode(EntryMode::ProcEntry {
            entry: "reframe_port".into(),
            args: vec![
                CInitVal::Buf(vec![9]),
                CInitVal::Bytes(vec![0x01, 0xBB]),
                CInitVal::Int(0),
            ],
        });
    let c_disabled = emit_c_module(&module, &externs, &disabled_opts).expect("emit disabled");
    assert!(!c_disabled.contains("lam_i65_t"));
    assert!(!c_disabled.contains("lam_trap_ffi_"));
    assert!(!c_disabled.contains("lam_monitored_ext_"));
    assert!(c_disabled.contains("lam_ext_read_u16_be("));
    assert!(c_disabled.contains("lam_ext_append_u32_be("));

    // 2. EnsuresOnly & RequiresAndEnsures modes: compile & run cleanly with valid C host.
    let host_impl = r#"
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    int64_t hi = pkt.data[pkt.offset + off] & INT64_C(0xFF);
    int64_t lo = pkt.data[pkt.offset + off + 1] & INT64_C(0xFF);
    return (hi << 8) | lo;
}

lam_ret_ext_append_u32_be_t lam_ext_append_u32_be(lam_buf_t b, int64_t x) {
    b = lam_append_int(b, (x >> 24) & INT64_C(0xFF));
    b = lam_append_int(b, (x >> 16) & INT64_C(0xFF));
    b = lam_append_int(b, (x >> 8) & INT64_C(0xFF));
    b = lam_append_int(b, x & INT64_C(0xFF));
    return (lam_ret_ext_append_u32_be_t){ .out_0 = INT64_C(4), .out_1 = b };
}

int64_t lam_ext_unused_ext(int64_t x) { return x; }
"#;

    for mode in [
        C99FfiMonitorMode::Disabled,
        C99FfiMonitorMode::EnsuresOnly,
        C99FfiMonitorMode::RequiresAndEnsures,
    ] {
        let opts = CodegenOptions::new()
            .with_monitored_ffi(mode)
            .with_extern_contracts(contracts.clone())
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "reframe_port".into(),
                args: vec![
                    CInitVal::Buf(vec![9]),
                    CInitVal::Bytes(vec![0x01, 0xBB]),
                    CInitVal::Int(0),
                ],
            });
        let c_src = emit_c_module(&module, &externs, &opts).expect("emit pos_02");
        if mode != C99FfiMonitorMode::Disabled {
            assert!(c_src.contains("lam_monitored_ext_read_u16_be("));
            assert!(c_src.contains("lam_monitored_ext_append_u32_be("));
            assert!(!c_src.contains("__int128"));
        }
        let full = format!("{c_src}\n{host_impl}");
        let res = compile_and_run(&format!("pos_02_{mode:?}"), &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 0, "mode={mode:?} stderr={}", res.stderr);
        assert!(res.stdout.contains("OK: reframe_port"), "stdout={}", res.stdout);
        assert!(
            res.stdout.contains("b\"\\t\\0\\0\\x01\\xbb\""),
            "expected reframed bytes output, got: {}",
            res.stdout
        );
        assert!(
            res.stdout.contains("live_bufs = 0, frozen_bufs = 1, freed_bufs = 0"),
            "stdout={}",
            res.stdout
        );
    }
}

// ============================================================================
// Test 4: NEG-02 — Layer-2 Traps Strictly Precede Layer-3 `ensures`
// ============================================================================

#[test]
fn spec_018_neg_02_layer2_precedes_layer3_null_aliased_leaked_forged_and_type_traps() {
    // 4a. NULL/zeroed `lam_buf_t` that ALSO falsifies `ensures` -> E-FFI-LINEAR-VIOLATION!
    {
        let ext = CodegenExtern {
            name: "c_corrupt_buf".into(),
            inputs: vec![buf_ty(), PlainType::int()],
            outputs: vec![PlainType::int(), buf_ty()],
            span: Span::synthetic("c_corrupt_buf"),
        };
        let mut contracts = BTreeMap::new();
        contracts.insert(
            "c_corrupt_buf".into(),
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    rel(
                        CmpOp::Eq,
                        LinTerm::Base(PosTerm::Var("out_0".into())),
                        LinTerm::Base(PosTerm::Const(1)),
                    ),
                    rel(
                        CmpOp::Eq,
                        LinTerm::Base(PosTerm::Measure {
                            measure: "len".into(),
                            reg: "out_1".into(),
                        }),
                        LinTerm::MeasureOffset {
                            measure: "len".into(),
                            reg: "in_0".into(),
                            offset: 1,
                        },
                    ),
                ],
                decreases: None,
            },
        );
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "run_corrupt",
                vec![
                    TypedReg::new("b_0", buf_ty()),
                    TypedReg::new("x_0", PlainType::int()),
                ],
                vec![TypedReg::new("b_1", buf_ty())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "c_corrupt_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("x_0")],
                    outputs: vec![
                        TypedReg::new("ign_0", PlainType::int()),
                        TypedReg::new("b_1", buf_ty()),
                    ],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_extern_contracts(contracts)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "run_corrupt".into(),
                args: vec![CInitVal::Buf(vec![1, 2]), CInitVal::Int(7)],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_02_null");
        let faulty = r#"
lam_ret_ext_c_corrupt_buf_t lam_ext_c_corrupt_buf(lam_buf_t b, int64_t x) {
    (void)b;
    (void)x;
    lam_buf_t bad = { .data = NULL, .len = 0, .cap = 0, .id = 0 };
    return (lam_ret_ext_c_corrupt_buf_t){ .out_0 = INT64_C(-1), .out_1 = bad };
}
"#;
        let full = format!("{c_src}\n{faulty}");
        let res = compile_and_run("neg_02_null_buf", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            res.stderr.contains("LAMINAR RUNTIME TRAP [E-FFI-LINEAR-VIOLATION]: host `c_corrupt_buf` in `run_corrupt` returned corrupted or NULL linear `lam_buf_t` capability (data=NULL or id=0)"),
            "expected Layer-2 linear violation before Layer-3, got stderr: {}",
            res.stderr
        );
        assert!(!res.stderr.contains("E-FFI-CONTRACT-VIOLATION"));
    }

    // 4b. Aliased `.data` pointer (shallow copy with bumped ID) -> E-FFI-LINEAR-VIOLATION!
    {
        let ext = CodegenExtern {
            name: "c_alias_bufs".into(),
            inputs: vec![buf_ty(), buf_ty()],
            outputs: vec![buf_ty(), buf_ty()],
            span: Span::synthetic("c_alias_bufs"),
        };
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "run_alias",
                vec![
                    TypedReg::new("a_0", buf_ty()),
                    TypedReg::new("b_0", buf_ty()),
                ],
                vec![
                    TypedReg::new("a_1", buf_ty()),
                    TypedReg::new("b_1", buf_ty()),
                ],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "c_alias_bufs".into(),
                    inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("a_1", buf_ty()),
                        TypedReg::new("b_1", buf_ty()),
                    ],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "run_alias".into(),
                args: vec![CInitVal::Buf(vec![1]), CInitVal::Buf(vec![2])],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_02_alias");
        let faulty = r#"
lam_ret_ext_c_alias_bufs_t lam_ext_c_alias_bufs(lam_buf_t a, lam_buf_t b) {
    lam_buf_t shallow = a;
    shallow.id = b.id; /* Evades duplicate-ID check, caught by `.data` pointer alias check! */
    return (lam_ret_ext_c_alias_bufs_t){ .out_0 = a, .out_1 = shallow };
}
"#;
        let full = format!("{c_src}\n{faulty}");
        let res = compile_and_run("neg_02_alias_ptr", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            res.stderr.contains("[E-FFI-LINEAR-VIOLATION]") && res.stderr.contains("aliased `lam_buf_t`"),
            "stderr: {}",
            res.stderr
        );
    }

    // 4c. Leaked input `Buf` (`Buf -> Int` forgetting `lam_free_buf`) -> E-FFI-LINEAR-VIOLATION!
    {
        let ext = CodegenExtern {
            name: "c_leak_buf".into(),
            inputs: vec![buf_ty()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("c_leak_buf"),
        };
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "run_leak",
                vec![TypedReg::new("b_0", buf_ty())],
                vec![TypedReg::new("n_0", PlainType::int())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "c_leak_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("n_0", PlainType::int())],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "run_leak".into(),
                args: vec![CInitVal::Buf(vec![10, 20])],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_02_leak");
        let faulty = r#"
int64_t lam_ext_c_leak_buf(lam_buf_t b) {
    return b.len; /* Bug: forgot to call lam_free_buf(b)! */
}
"#;
        let full = format!("{c_src}\n{faulty}");
        let res = compile_and_run("neg_02_leak_buf", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            res.stderr.contains("[E-FFI-LINEAR-VIOLATION]")
                && res.stderr.contains("violated linear `Buf` conservation"),
            "stderr: {}",
            res.stderr
        );
    }

    // 4d. Forged capability ID (`() -> Buf` returning unminted id=99999) -> E-FFI-LINEAR-VIOLATION!
    {
        let ext = CodegenExtern {
            name: "c_forge_buf".into(),
            inputs: vec![],
            outputs: vec![buf_ty()],
            span: Span::synthetic("c_forge_buf"),
        };
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "run_forge",
                vec![],
                vec![TypedReg::new("b_0", buf_ty())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "c_forge_buf".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("b_0", buf_ty())],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "run_forge".into(),
                args: vec![],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_02_forge");
        let faulty = r#"
lam_buf_t lam_ext_c_forge_buf(void) {
    int64_t *raw = (int64_t *)malloc(4 * sizeof(int64_t));
    return (lam_buf_t){ .data = raw, .len = 0, .cap = 4, .id = UINT64_C(99999) };
}
"#;
        let full = format!("{c_src}\n{faulty}");
        let res = compile_and_run("neg_02_forge_buf", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            res.stderr.contains("[E-FFI-LINEAR-VIOLATION]") && res.stderr.contains("forged or stashed"),
            "stderr: {}",
            res.stderr
        );
    }

    // 4e. Step-5 structural corruption (`!Bytes` with len < 0) -> E-FFI-TYPE-MISMATCH!
    {
        let ext = CodegenExtern {
            name: "c_bad_bytes".into(),
            inputs: vec![],
            outputs: vec![bytes_ty()],
            span: Span::synthetic("c_bad_bytes"),
        };
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "run_bad_bytes",
                vec![],
                vec![TypedReg::new("s_0", bytes_ty())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "c_bad_bytes".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("s_0", bytes_ty())],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "run_bad_bytes".into(),
                args: vec![],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_02_bad_bytes");
        let faulty = r#"
lam_bytes_t lam_ext_c_bad_bytes(void) {
    return (lam_bytes_t){ .data = NULL, .offset = 0, .len = INT64_C(5), .slab = NULL };
}
"#;
        let full = format!("{c_src}\n{faulty}");
        let res = compile_and_run("neg_02_bad_bytes", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            res.stderr.contains("[E-FFI-TYPE-MISMATCH]")
                && res.stderr.contains("corrupted `!Bytes` header"),
            "stderr: {}",
            res.stderr
        );
    }
}

// ============================================================================
// Test 5: NEG-03 — Host vs Caller Blame & `INT64_MAX + 1` `lam_i65_t` Trap
// ============================================================================

#[test]
fn spec_018_neg_03_layer3_host_vs_caller_blame_and_i65_boundary_trap() {
    // Case A: Host violates `ensures 0 <= out_0` (`ContractBlame::Host`)
    {
        let ext = CodegenExtern {
            name: "read_u16_be".into(),
            inputs: vec![bytes_ty(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("read_u16_be"),
        };
        let mut contracts = BTreeMap::new();
        contracts.insert(
            "read_u16_be".into(),
            ProcContracts {
                requires: vec![],
                ensures: vec![
                    rel(
                        CmpOp::Le,
                        LinTerm::Base(PosTerm::Const(0)),
                        LinTerm::Base(PosTerm::Var("out_0".into())),
                    ),
                    rel(
                        CmpOp::Le,
                        LinTerm::Base(PosTerm::Var("out_0".into())),
                        LinTerm::Base(PosTerm::Const(65535)),
                    ),
                ],
                decreases: None,
            },
        );
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "decode_port",
                vec![
                    TypedReg::new("pkt_0", bytes_ty()),
                    TypedReg::new("off_0", PlainType::int()),
                ],
                vec![TypedReg::new("port_0", PlainType::int())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "read_u16_be".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("off_0")],
                    outputs: vec![TypedReg::new("port_0", PlainType::int())],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly)
            .with_extern_contracts(contracts)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "decode_port".into(),
                args: vec![CInitVal::Bytes(vec![0x01, 0xBB]), CInitVal::Int(0)],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_03_host");
        let buggy_host = r#"
int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {
    (void)pkt;
    (void)off;
    return INT64_C(-1);
}
"#;
        let full = format!("{c_src}\n{buggy_host}");
        let res = compile_and_run("neg_03_host", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert_eq!(
            res.stderr.trim(),
            "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (host): `read_u16_be` in `decode_port` violated postcondition `0 <= out_0` (`0 <= -1` is false; witness: `len(in_0) = 2, in_1 = 0, out_0 = -1`)"
        );
    }

    // Case B: Caller violates `requires in_0 + 1 <= 9223372036854775807` at `INT64_MAX`!
    // Must trap BEFORE calling `lam_ext_inc_bounded` (checked via sentinel output!).
    {
        let ext = CodegenExtern {
            name: "inc_bounded".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("inc_bounded"),
        };
        let mut contracts = BTreeMap::new();
        contracts.insert(
            "inc_bounded".into(),
            ProcContracts {
                requires: vec![rel(
                    CmpOp::Le,
                    LinTerm::VarOffset {
                        reg: "in_0".into(),
                        offset: 1,
                    },
                    LinTerm::Base(PosTerm::Const(i64::MAX)),
                )],
                ensures: vec![rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::VarOffset {
                        reg: "in_0".into(),
                        offset: 1,
                    },
                )],
                decreases: None,
            },
        );
        let module = LpvmModule {
            procs: vec![LpvmProc::new(
                "call_inc",
                vec![TypedReg::new("x_0", PlainType::int())],
                vec![TypedReg::new("y_0", PlainType::int())],
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "inc_bounded".into(),
                    inputs: vec![LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("y_0", PlainType::int())],
                }]),
            )],
        };
        let opts = CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
            .with_extern_contracts(contracts)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "call_inc".into(),
                args: vec![CInitVal::Int(i64::MAX)],
            });
        let c_src = emit_c_module(&module, &[ext], &opts).expect("emit neg_03_caller");
        let host = r#"
int64_t lam_ext_inc_bounded(int64_t x) {
    fputs("SENTINEL_HOST_CALLED\n", stdout);
    return (int64_t)((uint64_t)x + UINT64_C(1));
}
"#;
        let full = format!("{c_src}\n{host}");
        let res = compile_and_run("neg_03_caller", &[], &[("main.c", &full)]);
        assert_eq!(res.exit_code, 1);
        assert!(
            !res.stdout.contains("SENTINEL_HOST_CALLED"),
            "Step 3 precondition trap must fire BEFORE invoking lam_ext_inc_bounded"
        );
        assert_eq!(
            res.stderr.trim(),
            "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (caller): `inc_bounded` in `call_inc` violated precondition `in_0 + 1 <= 9223372036854775807` (`9223372036854775808 <= 9223372036854775807` is false; witness: `in_0 = 9223372036854775807`)"
        );
    }
}

// ============================================================================
// Test 6: POS-03 — MockDeterministic Clock & Timer Driver Parity + Monitored FFI
// ============================================================================

#[test]
fn spec_018_pos_03_mock_clock_timer_driver_differential_and_monitored_ffi() {
    let externs = vec![
        CodegenExtern {
            name: "host_clock_now_ns".into(),
            inputs: vec![],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("host_clock_now_ns"),
        },
        CodegenExtern {
            name: "host_timer_arm".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![handle_ty()],
            span: Span::synthetic("host_timer_arm"),
        },
        CodegenExtern {
            name: "host_timer_is_ready".into(),
            inputs: vec![handle_ty()],
            outputs: vec![PlainType::bool_ty(), handle_ty()],
            span: Span::synthetic("host_timer_is_ready"),
        },
        CodegenExtern {
            name: "host_timer_cancel".into(),
            inputs: vec![handle_ty()],
            outputs: vec![],
            span: Span::synthetic("host_timer_cancel"),
        },
    ];

    let mut contracts = BTreeMap::new();
    contracts.insert(
        "host_clock_now_ns".into(),
        ProcContracts {
            requires: vec![],
            ensures: vec![rel(
                CmpOp::Le,
                LinTerm::Base(PosTerm::Const(0)),
                LinTerm::Base(PosTerm::Var("out_0".into())),
            )],
            decreases: None,
        },
    );
    contracts.insert(
        "host_timer_arm".into(),
        ProcContracts {
            requires: vec![rel(
                CmpOp::Le,
                LinTerm::Base(PosTerm::Const(0)),
                LinTerm::Base(PosTerm::Var("in_0".into())),
            )],
            ensures: vec![],
            decreases: None,
        },
    );

    // Procedure executing the exact POS-03 DeadlineWatchdog sequence:
    // arm(5000) -> poll1 (false) -> poll2 (true) -> clock_now_ns (8500) -> cancel -> return now
    let watchdog_proc = LpvmProc::new(
        "run_watchdog_seq",
        vec![],
        vec![
            TypedReg::new("r1_0", PlainType::bool_ty()),
            TypedReg::new("r2_0", PlainType::bool_ty()),
            TypedReg::new("now_0", PlainType::int()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "host_timer_arm".into(),
                inputs: vec![LpvmVal::IntLit(5000)],
                outputs: vec![TypedReg::new("t_0", handle_ty())],
            },
            LpvmGoal::Call {
                callee: "host_timer_is_ready".into(),
                inputs: vec![LpvmVal::reg("t_0")],
                outputs: vec![
                    TypedReg::new("r1_0", PlainType::bool_ty()),
                    TypedReg::new("t_1", handle_ty()),
                ],
            },
            LpvmGoal::Call {
                callee: "host_timer_is_ready".into(),
                inputs: vec![LpvmVal::reg("t_1")],
                outputs: vec![
                    TypedReg::new("r2_0", PlainType::bool_ty()),
                    TypedReg::new("t_2", handle_ty()),
                ],
            },
            LpvmGoal::Call {
                callee: "host_clock_now_ns".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("now_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "host_timer_cancel".into(),
                inputs: vec![LpvmVal::reg("t_2")],
                outputs: vec![],
            },
        ]),
    );
    let module = LpvmModule {
        procs: vec![watchdog_proc],
    };

    // 1. Run in Rust `laminar-lpvm` with `ClockDriver::virtual_at(1000, 2500)` + `TimerDriver`.
    let clock = ClockDriver::virtual_at(1_000, 2_500);
    let timer = TimerDriver::with_clock(clock.clone());
    let mut host = HostRegistry::new();
    clock.register(&mut host).expect("reg clock");
    timer.register(&mut host).expect("reg timer");
    host.attach_contracts(&contracts);
    let (rust_outs, rust_trace) =
        eval_proc_with_host(&module, "run_watchdog_seq", vec![], 1024, &mut host)
            .expect("rust watchdog");
    assert_eq!(
        rust_outs,
        vec![RtVal::Bool(false), RtVal::Bool(true), RtVal::Int(8_500)]
    );
    assert!(rust_trace.live_handles.is_empty());
    assert_eq!(rust_trace.closed_handles, vec![1]);

    // 2. Emit monitored C99 + `emit_c99_driver_impl(..., MockDeterministic)` and verify parity!
    let opts = CodegenOptions::new()
        .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
        .with_extern_contracts(contracts);
    let c_lib = emit_c_module(&module, &externs, &opts).expect("emit pos_03");
    let c_drv = emit_c99_driver_impl(&externs, C99DriverMode::MockDeterministic);
    let c_main = r#"
int main(void) {
    lam_drv_mock_clock_init(INT64_C(1000), INT64_C(2500));
    lam_ret_run_watchdog_seq_t res = lam_p_run_watchdog_seq();
    printf("r1=%d r2=%d now=%" PRId64 " live=%zu closed=%zu\n",
           res.out_0 ? 1 : 0,
           res.out_1 ? 1 : 0,
           res.out_2,
           lam_rt_live_handles,
           lam_rt_closed_handles);
    lam_rt_release_frozen();
    return 0;
}
"#;
    let full = format!("{c_lib}\n{c_drv}\n{c_main}");
    let res = compile_and_run("pos_03_mock_clock_timer", &[], &[("main.c", &full)]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert_eq!(res.stdout.trim(), "r1=0 r2=1 now=8500 live=0 closed=1");
}

// ============================================================================
// Test 7: POS-04 — Loopback Socket Mock & PosixOs Drivers + Driver Headers
// ============================================================================

#[test]
fn spec_018_pos_04_loopback_socket_mock_and_posix_os_and_driver_header() {
    let externs = vec![
        CodegenExtern {
            name: "host_sock_bind_loopback".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![handle_ty()],
            span: Span::synthetic("host_sock_bind_loopback"),
        },
        CodegenExtern {
            name: "host_sock_local_port".into(),
            inputs: vec![handle_ty()],
            outputs: vec![PlainType::int(), handle_ty()],
            span: Span::synthetic("host_sock_local_port"),
        },
        CodegenExtern {
            name: "host_sock_send_to".into(),
            inputs: vec![handle_ty(), PlainType::int(), bytes_ty()],
            outputs: vec![PlainType::int(), handle_ty()],
            span: Span::synthetic("host_sock_send_to"),
        },
        CodegenExtern {
            name: "host_sock_recv".into(),
            inputs: vec![handle_ty(), PlainType::int()],
            outputs: vec![bytes_ty(), handle_ty()],
            span: Span::synthetic("host_sock_recv"),
        },
        CodegenExtern {
            name: "host_sock_close".into(),
            inputs: vec![handle_ty()],
            outputs: vec![],
            span: Span::synthetic("host_sock_close"),
        },
    ];

    let mut contracts = BTreeMap::new();
    contracts.insert(
        "host_sock_bind_loopback".into(),
        ProcContracts {
            requires: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("in_0".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Var("in_0".into())),
                    LinTerm::Base(PosTerm::Const(65535)),
                ),
            ],
            ensures: vec![],
            decreases: None,
        },
    );
    contracts.insert(
        "host_sock_local_port".into(),
        ProcContracts {
            requires: vec![],
            ensures: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::Base(PosTerm::Const(65535)),
                ),
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "host_sock_send_to".into(),
        ProcContracts {
            requires: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("in_1".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Var("in_1".into())),
                    LinTerm::Base(PosTerm::Const(65535)),
                ),
            ],
            ensures: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "in_2".into(),
                    }),
                ),
            ],
            decreases: None,
        },
    );
    contracts.insert(
        "host_sock_recv".into(),
        ProcContracts {
            requires: vec![rel(
                CmpOp::Le,
                LinTerm::Base(PosTerm::Const(0)),
                LinTerm::Base(PosTerm::Var("in_1".into())),
            )],
            ensures: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(0)),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_0".into(),
                    }),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_0".into(),
                    }),
                    LinTerm::Base(PosTerm::Var("in_1".into())),
                ),
            ],
            decreases: None,
        },
    );

    let ping_pong_proc = LpvmProc::new(
        "loopback_ping_pong",
        vec![],
        vec![TypedReg::new("res_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::Call {
                    callee: "host_sock_bind_loopback".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("srv_0", handle_ty())],
                },
                LpvmGoal::Call {
                    callee: "host_sock_bind_loopback".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("cli_0", handle_ty())],
                },
                LpvmGoal::Call {
                    callee: "host_sock_local_port".into(),
                    inputs: vec![LpvmVal::reg("srv_0")],
                    outputs: vec![
                        TypedReg::new("srv_port_0", PlainType::int()),
                        TypedReg::new("srv_1", handle_ty()),
                    ],
                },
                LpvmGoal::Call {
                    callee: "host_sock_send_to".into(),
                    inputs: vec![
                        LpvmVal::reg("cli_0"),
                        LpvmVal::reg("srv_port_0"),
                        LpvmVal::bytes(b"PING".as_slice()),
                    ],
                    outputs: vec![
                        TypedReg::new("sent_0", PlainType::int()),
                        TypedReg::new("cli_1", handle_ty()),
                    ],
                },
                LpvmGoal::Call {
                    callee: "host_sock_recv".into(),
                    inputs: vec![LpvmVal::reg("srv_1"), LpvmVal::IntLit(64)],
                    outputs: vec![
                        TypedReg::new("rx_0", bytes_ty()),
                        TypedReg::new("srv_2", handle_ty()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "eq_bytes".into(),
                    inputs: vec![LpvmVal::reg("rx_0"), LpvmVal::bytes(b"PING".as_slice())],
                    outputs: vec![TypedReg::new("ok_0", PlainType::bool_ty())],
                },
                LpvmGoal::Call {
                    callee: "host_sock_close".into(),
                    inputs: vec![LpvmVal::reg("cli_1")],
                    outputs: vec![],
                },
                LpvmGoal::Call {
                    callee: "host_sock_close".into(),
                    inputs: vec![LpvmVal::reg("srv_2")],
                    outputs: vec![],
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("ok_0"),
            LpvmVal::BoolLit(true),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("sent_0")],
                outputs: vec![TypedReg::new("res_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("res_0", PlainType::int())],
            }]),
        ),
    );
    let module = LpvmModule {
        procs: vec![ping_pong_proc],
    };

    let opts = CodegenOptions::new()
        .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
        .with_extern_contracts(contracts.clone())
        .with_entry_mode(EntryMode::ProcEntry {
            entry: "loopback_ping_pong".into(),
            args: vec![],
        });
    let c_entry = emit_c_module(&module, &externs, &opts).expect("emit pos_04");

    // 1. MockDeterministic execution oracle.
    let mock_drv = emit_c99_driver_impl(&externs, C99DriverMode::MockDeterministic);
    let full_mock = format!("{c_entry}\n{mock_drv}");
    let res = compile_and_run("pos_04_mock_sock", &[], &[("main.c", &full_mock)]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert!(res.stdout.contains("outputs = [4]"), "stdout: {}", res.stdout);
    assert!(
        res.stdout.contains("live_bufs = 0, frozen_bufs = 1, freed_bufs = 0"),
        "stdout: {}",
        res.stdout
    );

    // 2. PosixOs compilation + execution oracle (strict `-std=c99 -D_POSIX_C_SOURCE=200809L`).
    let posix_drv = emit_c99_driver_impl(&externs, C99DriverMode::PosixOs);
    let full_posix = format!("{c_entry}\n{posix_drv}");
    let posix_res = compile_and_run(
        "pos_04_posix_sock",
        &["-D_POSIX_C_SOURCE=200809L"],
        &[("main.c", &full_posix)],
    );
    // In sandboxes where 127.0.0.1 UDP bind is permitted, expect outputs = [4];
    // if sandbox disables socket() syscall, the strict POSIX C99 compilation still succeeded above.
    if posix_res.exit_code == 0 {
        assert!(
            posix_res.stdout.contains("outputs = [4]"),
            "stdout: {}",
            posix_res.stdout
        );
    } else {
        assert!(
            posix_res.stderr.contains("host_sock_bind_loopback"),
            "unexpected PosixOs failure: {}",
            posix_res.stderr
        );
    }

    // 3. PosixOs clock + timer execution oracle (always works even without network syscalls!).
    let clock_timer_externs = vec![
        CodegenExtern {
            name: "host_clock_now_ns".into(),
            inputs: vec![],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("host_clock_now_ns"),
        },
        CodegenExtern {
            name: "host_timer_arm".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![handle_ty()],
            span: Span::synthetic("host_timer_arm"),
        },
        CodegenExtern {
            name: "host_timer_is_ready".into(),
            inputs: vec![handle_ty()],
            outputs: vec![PlainType::bool_ty(), handle_ty()],
            span: Span::synthetic("host_timer_is_ready"),
        },
        CodegenExtern {
            name: "host_timer_cancel".into(),
            inputs: vec![handle_ty()],
            outputs: vec![],
            span: Span::synthetic("host_timer_cancel"),
        },
    ];
    let mut clock_contracts = BTreeMap::new();
    clock_contracts.insert(
        "host_clock_now_ns".into(),
        ProcContracts {
            requires: vec![],
            ensures: vec![rel(
                CmpOp::Le,
                LinTerm::Base(PosTerm::Const(0)),
                LinTerm::Base(PosTerm::Var("out_0".into())),
            )],
            decreases: None,
        },
    );
    let clock_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "posix_clock_check",
            vec![],
            vec![TypedReg::new("ready_0", PlainType::bool_ty())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "host_clock_now_ns".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("t0_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "host_timer_arm".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("h_0", handle_ty())],
                },
                LpvmGoal::Call {
                    callee: "host_timer_is_ready".into(),
                    inputs: vec![LpvmVal::reg("h_0")],
                    outputs: vec![
                        TypedReg::new("ready_0", PlainType::bool_ty()),
                        TypedReg::new("h_1", handle_ty()),
                    ],
                },
                LpvmGoal::Call {
                    callee: "host_timer_cancel".into(),
                    inputs: vec![LpvmVal::reg("h_1")],
                    outputs: vec![],
                },
            ]),
        )],
    };
    let clock_c = emit_c_module(
        &clock_mod,
        &clock_timer_externs,
        &CodegenOptions::new()
            .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
            .with_extern_contracts(clock_contracts)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "posix_clock_check".into(),
                args: vec![],
            }),
    )
    .expect("emit posix clock");
    let posix_clock_drv = emit_c99_driver_impl(&clock_timer_externs, C99DriverMode::PosixOs);
    let full_posix_clock = format!("{clock_c}\n{posix_clock_drv}");
    let res = compile_and_run(
        "pos_04_posix_clock",
        &["-D_POSIX_C_SOURCE=200809L"],
        &[("main.c", &full_posix_clock)],
    );
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert!(
        res.stdout.contains("outputs = [true]"),
        "stdout: {}",
        res.stdout
    );

    // 4. Verify `emit_c99_driver_header` compiles cleanly via `#include "laminar_os_drivers.h"`
    //    for both `MockDeterministic` (subset) and `PosixOs` (`LAMINAR_EXT_ALL`).
    let mock_hdr = emit_c99_driver_header(C99DriverMode::MockDeterministic);
    let mock_hdr_c = format!(
        "{c_entry}\n#define LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK 1\n#define LAMINAR_EXT_HOST_SOCK_LOCAL_PORT 1\n#define LAMINAR_EXT_HOST_SOCK_SEND_TO 1\n#define LAMINAR_EXT_HOST_SOCK_RECV 1\n#define LAMINAR_EXT_HOST_SOCK_CLOSE 1\n#include \"laminar_os_drivers.h\"\n"
    );
    let hdr_res = compile_and_run(
        "pos_04_mock_hdr",
        &[],
        &[
            ("main.c", &mock_hdr_c),
            ("laminar_os_drivers.h", &mock_hdr),
        ],
    );
    assert_eq!(hdr_res.exit_code, 0, "stderr: {}", hdr_res.stderr);
    assert!(hdr_res.stdout.contains("outputs = [4]"));

    let mut all_externs = clock_timer_externs;
    all_externs.extend(externs);
    let all_lib = emit_c_module(
        &LpvmModule { procs: vec![] },
        &all_externs,
        &CodegenOptions::new().with_monitored_ffi(C99FfiMonitorMode::EnsuresOnly),
    )
    .expect("emit all externs lib");
    let posix_hdr = emit_c99_driver_header(C99DriverMode::PosixOs);
    let posix_hdr_c = format!(
        "{all_lib}\n#define LAMINAR_EXT_ALL 1\n#include \"laminar_os_drivers.h\"\nint main(void) {{ return (lam_ext_host_clock_now_ns() >= 0) ? 0 : 1; }}\n"
    );
    let posix_hdr_res = compile_and_run(
        "pos_04_posix_hdr_all",
        &["-D_POSIX_C_SOURCE=200809L"],
        &[
            ("main.c", &posix_hdr_c),
            ("laminar_os_drivers.h", &posix_hdr),
        ],
    );
    assert_eq!(posix_hdr_res.exit_code, 0, "stderr: {}", posix_hdr_res.stderr);
}

// ============================================================================
// Test 8: Combined `--monitored-ffi` + `--threads 2` + `--slab-pool`
// ============================================================================

#[test]
fn spec_018_monitored_ffi_combined_with_parallel_threads_and_slab_pool() {
    let ext = CodegenExtern {
        name: "double_buf_len".into(),
        inputs: vec![buf_ty()],
        outputs: vec![PlainType::int(), buf_ty()],
        span: Span::synthetic("double_buf_len"),
    };
    let mut contracts = BTreeMap::new();
    contracts.insert(
        "double_buf_len".into(),
        ProcContracts {
            requires: vec![],
            ensures: vec![
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                    LinTerm::MeasureOffset {
                        measure: "len".into(),
                        reg: "in_0".into(),
                        offset: 1,
                    },
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(1)),
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                ),
            ],
            decreases: None,
        },
    );

    // Two independent reactions on 2 parallel chains each calling `double_buf_len`.
    let make_rx_proc = |name: &str, seed: i64| {
        let out_opt = PlainType::sum(PlainType::unit(), PlainType::int());
        LpvmProc::new(
            name,
            vec![TypedReg::new("st_0", PlainType::int())],
            vec![
                TypedReg::new("st_1", PlainType::int()),
                TypedReg::new("eff_0", out_opt.clone()),
            ],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(seed)],
                    outputs: vec![TypedReg::new("b_0", buf_ty())],
                },
                LpvmGoal::Call {
                    callee: "double_buf_len".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![
                        TypedReg::new("n_0", PlainType::int()),
                        TypedReg::new("b_1", buf_ty()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "free_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("st_0"), LpvmVal::reg("n_0")],
                    outputs: vec![TypedReg::new("st_1", PlainType::int())],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::reg("st_1")),
                    sum_out: TypedReg::new("eff_0", out_opt),
                },
            ]),
        )
    };

    let module = LpvmModule {
        procs: vec![
            make_rx_proc("react_left", 10),
            make_rx_proc("react_right", 20),
        ],
    };

    let mut reach = BTreeSet::new();
    reach.insert("double_buf_len".to_string());
    let plan = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![0, 1],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 0,
                qualified_name: "left.r".into(),
                proc_name: "react_left".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 1u64 << 0,
                state_slot: Some(0),
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: reach.clone(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "right.r".into(),
                proc_name: "react_right".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 1u64 << 1,
                state_slot: Some(1),
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: reach,
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_ParMon".into(),
        state_slots: vec![
            ReactorStateSlotSpec {
                qualified_name: "left.acc".into(),
                ty: PlainType::int(),
                initial: Some(CInitVal::Int(0)),
                constructed_at_startup: false,
            },
            ReactorStateSlotSpec {
                qualified_name: "right.acc".into(),
                ty: PlainType::int(),
                initial: Some(CInitVal::Int(0)),
                constructed_at_startup: false,
            },
        ],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "out_l".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "out_r".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: Some(plan),
    };

    let opts = CodegenOptions::new()
        .with_threads(2)
        .with_slab_pool(true)
        .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
        .with_extern_contracts(contracts)
        .with_extern_parallel_attr(
            "double_buf_len",
            CExternParallelAttr {
                thread_safe: true,
                purity: CExternPurity::Pure,
            },
        )
        .with_entry_mode(EntryMode::ReactorSteps {
            reactor: "ParMon".into(),
            steps: 1,
            harness: Box::new(harness),
        });

    let c_src = emit_c_module(&module, &[ext], &opts).expect("emit parallel monitored");
    assert!(c_src.contains("lam_l2_snap_t"));
    assert!(c_src.contains("lam_monitored_ext_double_buf_len"));
    assert!(!c_src.contains("__int128"));

    let host_impl = r#"
lam_ret_ext_double_buf_len_t lam_ext_double_buf_len(lam_buf_t b) {
    b = lam_append_int(b, INT64_C(42));
    return (lam_ret_ext_double_buf_len_t){ .out_0 = b.len, .out_1 = b };
}
"#;
    let full = format!("{c_src}\n{host_impl}");
    let res = compile_and_run(
        "parallel_monitored_slab",
        &["-pthread"],
        &[("main.c", &full)],
    );
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert!(
        res.stdout.contains("out_l = Present(2)"),
        "stdout: {}",
        res.stdout
    );
    assert!(
        res.stdout.contains("out_r = Present(2)"),
        "stdout: {}",
        res.stdout
    );
    assert!(
        res.stdout.contains("live_bufs = 0, leaked = 0"),
        "stdout: {}",
        res.stdout
    );
}

// ============================================================================
// Test 9: Monitored FFI with `List` (`len`) and `Zip` (`depth`) Measures
// ============================================================================

#[test]
fn spec_018_monitored_ffi_list_len_and_zip_depth_measures() {
    let list_int = PlainType::resource("List(Int)");
    let zip_int = PlainType::resource("Zip(Int)");
    let ext = CodegenExtern {
        name: "inspect_containers".into(),
        inputs: vec![list_int.clone(), zip_int.clone()],
        outputs: vec![PlainType::int(), list_int.clone(), zip_int.clone()],
        span: Span::synthetic("inspect_containers"),
    };
    let mut contracts = BTreeMap::new();
    contracts.insert(
        "inspect_containers".into(),
        ProcContracts {
            requires: vec![
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(1)),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "in_0".into(),
                    }),
                ),
                rel(
                    CmpOp::Le,
                    LinTerm::Base(PosTerm::Const(1)),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "depth".into(),
                        reg: "in_1".into(),
                    }),
                ),
            ],
            ensures: vec![
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "out_1".into(),
                    }),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "len".into(),
                        reg: "in_0".into(),
                    }),
                ),
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Measure {
                        measure: "depth".into(),
                        reg: "out_2".into(),
                    }),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "depth".into(),
                        reg: "in_1".into(),
                    }),
                ),
                rel(
                    CmpOp::Eq,
                    LinTerm::Base(PosTerm::Var("out_0".into())),
                    LinTerm::Base(PosTerm::Measure {
                        measure: "depth".into(),
                        reg: "in_1".into(),
                    }),
                ),
            ],
            decreases: None,
        },
    );

    let module = LpvmModule {
        procs: vec![LpvmProc::new(
            "run_containers",
            vec![
                TypedReg::new("xs_0", list_int.clone()),
                TypedReg::new("z_0", zip_int.clone()),
            ],
            vec![
                TypedReg::new("d_0", PlainType::int()),
                TypedReg::new("xs_1", list_int),
                TypedReg::new("z_1", zip_int),
            ],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "inspect_containers".into(),
                inputs: vec![LpvmVal::reg("xs_0"), LpvmVal::reg("z_0")],
                outputs: vec![
                    TypedReg::new("d_0", PlainType::int()),
                    TypedReg::new("xs_1", PlainType::resource("List(Int)")),
                    TypedReg::new("z_1", PlainType::resource("Zip(Int)")),
                ],
            }]),
        )],
    };

    let opts = CodegenOptions::new()
        .with_monitored_ffi(C99FfiMonitorMode::RequiresAndEnsures)
        .with_extern_contracts(contracts);
    let c_lib = emit_c_module(&module, &[ext], &opts).expect("emit container monitor");

    let driver_ok = r#"
lam_ret_ext_inspect_containers_t lam_ext_inspect_containers(lam_list_Int_t xs, lam_zip_Int_t z) {
    int64_t d = lam_zip_depth_Int(z);
    return (lam_ret_ext_inspect_containers_t){ .out_0 = d, .out_1 = xs, .out_2 = z };
}

int main(void) {
    lam_list_Int_t xs = lam_pack_cons_Int(INT64_C(10), lam_pack_cons_Int(INT64_C(20), NULL));
    lam_zip_Int_t z = lam_pack_znext_Int(INT64_C(1), lam_pack_znext_Int(INT64_C(2), lam_pack_zhere_Int(NULL)));
    lam_ret_run_containers_t r = lam_p_run_containers(xs, z);
    printf("d=%" PRId64 " len=%" PRId64 "\n", r.out_0, r.out_1->len);
    /* Free allocated nodes cleanly. */
    while (r.out_1 != NULL) { lam_list_Int_t next = r.out_1->tail; free(r.out_1); r.out_1 = next; }
    while (r.out_2 != NULL) {
        if (r.out_2->tag == INT64_C(0)) { free(r.out_2); break; }
        lam_zip_Int_t next = r.out_2->u.next.rest;
        free(r.out_2);
        r.out_2 = next;
    }
    return 0;
}
"#;
    let full_ok = format!("{c_lib}\n{driver_ok}");
    let res_ok = compile_and_run("list_zip_ok", &[], &[("main.c", &full_ok)]);
    assert_eq!(res_ok.exit_code, 0, "stderr: {}", res_ok.stderr);
    assert_eq!(res_ok.stdout.trim(), "d=2 len=2");

    // Also verify depth(in_1) == 0 violates `requires 1 <= depth(in_1)` with exact witness!
    let driver_fail = r#"
lam_ret_ext_inspect_containers_t lam_ext_inspect_containers(lam_list_Int_t xs, lam_zip_Int_t z) {
    return (lam_ret_ext_inspect_containers_t){ .out_0 = INT64_C(0), .out_1 = xs, .out_2 = z };
}

int main(void) {
    lam_list_Int_t xs = lam_pack_cons_Int(INT64_C(10), NULL);
    lam_zip_Int_t z = lam_pack_zhere_Int(NULL);
    (void)lam_p_run_containers(xs, z);
    return 0;
}
"#;
    let full_fail = format!("{c_lib}\n{driver_fail}");
    let res_fail = compile_and_run("list_zip_fail_req", &[], &[("main.c", &full_fail)]);
    assert_eq!(res_fail.exit_code, 1);
    assert_eq!(
        res_fail.stderr.trim(),
        "LAMINAR RUNTIME TRAP [E-FFI-CONTRACT-VIOLATION] (caller): `inspect_containers` in `run_containers` violated precondition `1 <= depth(in_1)` (`1 <= 0` is false; witness: `len(in_0) = 1, depth(in_1) = 0`)"
    );
}
