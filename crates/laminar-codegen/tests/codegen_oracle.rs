//! Comprehensive unit and `cc -std=c99 -Wall -Wextra -Werror -pedantic` differential
//! oracle tests for `laminar-codegen` (`specs/012-c99-codegen.md`).

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use laminar_codegen::{
    emit_c99_module, emit_c_module, CInitVal, CSpacingPolicy, CodegenExtern, CodegenOptions,
    EntryMode, LifecycleCallSpec, OverflowSafeSet, ReactorActionSpec, ReactorHarnessSpec,
    ReactorPortSpec, ReactorStateSlotSpec, E_CODEGEN_ENTRY_NOT_FOUND, E_CODEGEN_UNSUPPORTED,
};
use laminar_core::{
    CmpOp, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, ParamType, PlainType, RetType, Span,
    TypedReg,
};
use laminar_lpvm::{eval_proc, verify_module, EvalError, RtVal};
use laminar_reactor::{ActionDecl, EventQueue, SpacingPolicy, Tag};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempBuildDir {
    dir: PathBuf,
}

impl TempBuildDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("laminar-codegen-{tag}-{pid}-{seq}"));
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

fn compile_and_run_c99(tag: &str, sources: &[(&str, &str)]) -> RunResult {
    let tmp = TempBuildDir::new(tag);
    let mut c_paths = Vec::with_capacity(sources.len());
    for &(fname, code) in sources {
        c_paths.push(tmp.write_file(fname, code));
    }
    let bin_path = tmp.dir.join("prog");

    let mut cmd = Command::new("cc");
    cmd.args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2"]);
    for p in &c_paths {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(&bin_path);

    let cc_out = cmd.output().expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "C99 compilation failed for `{tag}`:\nstdout:\n{}\nstderr:\n{}\n--- C99 SOURCE ---\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        sources[0].1
    );

    let run_out = Command::new(&bin_path).output().expect("run compiled binary");
    RunResult {
        exit_code: run_out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&run_out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&run_out.stderr).into_owned(),
    }
}

fn compile_library_object_c99(tag: &str, c_src: &str) {
    let tmp = TempBuildDir::new(tag);
    let c_path = tmp.write_file("lib.c", c_src);
    let obj_path = tmp.dir.join("lib.o");
    let cc_out = Command::new("cc")
        .args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", "-c"])
        .arg(&c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .expect("invoke cc -c");
    assert!(
        cc_out.status.success(),
        "C99 library compilation failed for `{tag}`:\nstderr:\n{}\n--- C99 SOURCE ---\n{c_src}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
}

fn format_rtval_like_cli(val: &RtVal) -> String {
    match val {
        RtVal::Int(n) => n.to_string(),
        RtVal::Bool(b) => b.to_string(),
        RtVal::Pair(a, b) => format!(
            "({}, {})",
            format_rtval_like_cli(a),
            format_rtval_like_cli(b)
        ),
        RtVal::Inl(None) => "inl(())".to_string(),
        RtVal::Inl(Some(v)) => format!("inl({})", format_rtval_like_cli(v)),
        RtVal::Inr(None) => "inr(())".to_string(),
        RtVal::Inr(Some(v)) => format!("inr({})", format_rtval_like_cli(v)),
        RtVal::Shared(inner) => match inner.as_ref() {
            RtVal::Bytes(words) if words.iter().all(|&w| (0..=255).contains(&w)) => {
                let octets: Vec<u8> = words.iter().map(|&w| w as u8).collect();
                laminar_core::format_byte_literal(&octets)
            }
            _ => format!("!{}", format_rtval_like_cli(inner)),
        },
        RtVal::Bytes(words) => {
            let ws: Vec<String> = words.iter().map(ToString::to_string).collect();
            format!("bytes[{}]", ws.join(", "))
        }
        RtVal::Buf { id, data } => {
            let ws: Vec<String> = data.iter().map(ToString::to_string).collect();
            format!("buf#{id}[{}]", ws.join(", "))
        }
        RtVal::Handle { id, label } => format!("handle#{id}({label})"),
        RtVal::Receipt { id, handle_id, .. } => format!("receipt#{id}(handle#{handle_id})"),
        RtVal::List(items) => {
            let es: Vec<String> = items.iter().map(format_rtval_like_cli).collect();
            format!("list[{}]", es.join(", "))
        }
        RtVal::Zipper(z) => format!("{z:?}"),
    }
}

fn cinit_to_rtval(val: &CInitVal, next_id: &mut u64) -> RtVal {
    match val {
        CInitVal::Int(n) => RtVal::Int(*n),
        CInitVal::Bool(b) => RtVal::Bool(*b),
        CInitVal::Bytes(b) => RtVal::shared_bytes(b.iter().map(|&x| i64::from(x)).collect::<Vec<_>>()),
        CInitVal::Buf(words) => {
            let id = *next_id;
            *next_id += 1;
            RtVal::buf(id, words.clone())
        }
        CInitVal::Pair(a, b) => RtVal::Pair(
            Box::new(cinit_to_rtval(a, next_id)),
            Box::new(cinit_to_rtval(b, next_id)),
        ),
        CInitVal::Inl(opt) => RtVal::Inl(opt.as_ref().map(|v| Box::new(cinit_to_rtval(v, next_id)))),
        CInitVal::Inr(opt) => RtVal::Inr(opt.as_ref().map(|v| Box::new(cinit_to_rtval(v, next_id)))),
        CInitVal::List(items) => {
            RtVal::List(items.iter().map(|i| cinit_to_rtval(i, next_id)).collect())
        }
    }
}

fn assert_differential_proc_entry(
    tag: &str,
    module: &LpvmModule,
    entry: &str,
    args: Vec<CInitVal>,
    overflow_safe: OverflowSafeSet,
) -> String {
    verify_module(module, &[]).expect("test LpvmModule must pass Stage-5 translation validation");

    let mut next_id = 1u64;
    let rt_args: Vec<RtVal> = args.iter().map(|a| cinit_to_rtval(a, &mut next_id)).collect();
    let (oracle_outs, oracle_trace) =
        eval_proc(module, entry, rt_args, 200_000).expect("laminar-lpvm oracle must succeed");

    let opts = CodegenOptions {
        overflow_safe,
        entry_mode: EntryMode::ProcEntry {
            entry: entry.to_string(),
            args,
        },
        ..CodegenOptions::default()
    };
    let c_src = emit_c_module(module, &[], &opts).expect("emit_c_module must succeed");
    let run = compile_and_run_c99(tag, &[("main.c", &c_src)]);
    assert_eq!(
        run.exit_code, 0,
        "C99 binary `{tag}` exited non-zero:\nstderr: {}",
        run.stderr
    );
    assert!(
        run.stderr.is_empty(),
        "C99 binary `{tag}` wrote unexpected stderr: {}",
        run.stderr
    );

    let out_strs: Vec<String> = oracle_outs.iter().map(format_rtval_like_cli).collect();
    let expected = format!(
        "OK: {entry}\n  outputs = [{}]\n  live_bufs = {}, frozen_bufs = {}, freed_bufs = {}\n",
        out_strs.join(", "),
        oracle_trace.live_bufs.len(),
        oracle_trace.frozen_bufs.len(),
        oracle_trace.freed_bufs.len(),
    );
    assert_eq!(run.stdout, expected, "C99 stdout diverged from laminar-lpvm oracle");
    c_src
}

#[test]
fn pos_01_frame_codec_inplace_buf_slice_bytes_and_fast_path() {
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));

    let proc_ir = LpvmProc::new(
        "build_and_verify_frame",
        vec![TypedReg::new("x_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(b"LAM\x01".to_vec())],
                    outputs: vec![TypedReg::new("lit_0", bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("lit_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("t_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "set_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::IntLit(0), LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("b_2", buf)],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_2")],
                    outputs: vec![TypedReg::new("pkt_0", bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "slice_bytes".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(1), LpvmVal::IntLit(4)],
                    outputs: vec![TypedReg::new("hdr_0", bytes)],
                },
                LpvmGoal::Call {
                    callee: "eq_bytes".into(),
                    inputs: vec![LpvmVal::reg("hdr_0"), LpvmVal::reg("lit_0")],
                    outputs: vec![TypedReg::new("eq_0", PlainType::bool_ty())],
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("eq_0"),
            LpvmVal::BoolLit(true),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "get_byte".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        ),
    );

    let module = LpvmModule {
        procs: vec![proc_ir],
    };
    let mut safe = OverflowSafeSet::new();
    safe.insert(("build_and_verify_frame".to_string(), vec![], 3));

    let c_src = assert_differential_proc_entry(
        "pos01_frame_codec",
        &module,
        "build_and_verify_frame",
        vec![CInitVal::Int(41)],
        safe,
    );

    let fn_start = c_src
        .find("int64_t lam_p_build_and_verify_frame(")
        .expect("proc emitted");
    let fn_body = &c_src[fn_start..];
    assert!(
        fn_body.contains("(int64_t)((uint64_t)(r_x_0) + (uint64_t)(INT64_C(1)))"),
        "expected fast-path uint64_t wrap-cast in emitted C99:\n{fn_body}"
    );
    assert!(
        !fn_body.contains("lam_add_i64_checked"),
        "proven safe add_int must elide checked helper"
    );
}

#[test]
fn empty_bytes_append_and_zero_len_freeze_have_zero_ub() {
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));

    let proc_ir = LpvmProc::new(
        "empty_bytes_roundtrip",
        vec![],
        vec![TypedReg::new("out_0", bytes.clone())],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::bytes(Vec::new())],
                outputs: vec![TypedReg::new("empty_0", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("empty_0")],
                outputs: vec![TypedReg::new("b_1", buf)],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_1")],
                outputs: vec![TypedReg::new("frozen_0", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("frozen_0"),
                    LpvmVal::IntLit(0),
                    LpvmVal::IntLit(0),
                ],
                outputs: vec![TypedReg::new("out_0", bytes)],
            },
        ]),
    );
    let module = LpvmModule {
        procs: vec![proc_ir],
    };
    assert_differential_proc_entry(
        "empty_bytes_ub_guard",
        &module,
        "empty_bytes_roundtrip",
        vec![],
        OverflowSafeSet::new(),
    );
}

#[test]
fn pos_02_self_tail_call_while_loop_and_zipper_lenses() {
    // Part A: `sum_range(i_0, n_0, acc_0 ; out_0)` with selective OverflowSafeSet + O(1) stack.
    let sum_range = LpvmProc::new(
        "sum_range",
        vec![
            TypedReg::new("i_0", PlainType::int()),
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("acc_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Ge,
            LpvmVal::reg("i_0"),
            LpvmVal::reg("n_0"),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("acc_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("i_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("i_1", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("i_0")],
                    outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "sum_range".into(),
                    inputs: vec![
                        LpvmVal::reg("i_1"),
                        LpvmVal::reg("n_0"),
                        LpvmVal::reg("acc_1"),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    // Argument permutation self-tail-call: `swap_countdown(a, b, k ; out)` -> `swap_countdown(b, a, k - 1 ; out)`.
    let swap_countdown = LpvmProc::new(
        "swap_countdown",
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
            TypedReg::new("k_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Le,
            LpvmVal::reg("k_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("a_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("k_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("k_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "swap_countdown".into(),
                    inputs: vec![
                        LpvmVal::reg("b_0"),
                        LpvmVal::reg("a_0"),
                        LpvmVal::reg("k_1"),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    let tco_mod = LpvmModule {
        procs: vec![sum_range, swap_countdown],
    };
    let mut safe = OverflowSafeSet::new();
    safe.insert(("sum_range".to_string(), vec![false], 0));
    safe.insert(("swap_countdown".to_string(), vec![false], 0));

    let c_src = assert_differential_proc_entry(
        "pos02_sum_range_oracle",
        &tco_mod,
        "sum_range",
        vec![CInitVal::Int(0), CInitVal::Int(50), CInitVal::Int(0)],
        safe.clone(),
    );
    let fn_idx = c_src
        .find("int64_t lam_p_sum_range(int64_t r_i_0, int64_t r_n_0, int64_t r_acc_0) {")
        .expect("sum_range definition");
    let fn_end = c_src[fn_idx..]
        .find("int64_t lam_p_swap_countdown(")
        .unwrap();
    let sum_fn = &c_src[fn_idx..fn_idx + fn_end];
    assert!(sum_fn.contains("while (1)"), "expected TCO while(1) loop");
    assert!(sum_fn.contains("continue;"), "expected TCO continue");
    assert!(
        sum_fn.contains("(int64_t)((uint64_t)(r_i_0) + (uint64_t)(INT64_C(1)))"),
        "expected fast path for proven i + 1"
    );
    assert!(
        sum_fn.contains("lam_add_i64_checked(r_acc_0, r_i_0, \"sum_range\")"),
        "expected checked fallback for unproven acc + i"
    );

    // Deep loop (100,000 iterations) executes in O(1) C stack space!
    let deep_opts = CodegenOptions {
        overflow_safe: safe.clone(),
        entry_mode: EntryMode::ProcEntry {
            entry: "sum_range".into(),
            args: vec![
                CInitVal::Int(0),
                CInitVal::Int(100_000),
                CInitVal::Int(0),
            ],
        },
        ..CodegenOptions::default()
    };
    let deep_c = emit_c99_module(&tco_mod, &[], &deep_opts).expect("emit deep TCO");
    let deep_run = compile_and_run_c99("pos02_deep_tco", &[("main.c", &deep_c)]);
    assert_eq!(deep_run.exit_code, 0);
    assert!(deep_run.stdout.contains("outputs = [4999950000]"));

    // Permutation TCO check: 3 swaps of (10, 20) -> 20.
    assert_differential_proc_entry(
        "pos02_swap_tco",
        &tco_mod,
        "swap_countdown",
        vec![CInitVal::Int(10), CInitVal::Int(20), CInitVal::Int(3)],
        safe,
    );

    // Part B: `nth_buf_get`, `nth_buf_put`, `append_at` with List(Buf) & Zip(Buf).
    let buf = PlainType::resource("Buf");
    let list_buf = PlainType::resource("List(Buf)");
    let zip_buf = PlainType::resource("Zip(Buf)");

    let nth_buf_get = LpvmProc::new(
        "nth_buf_get",
        vec![
            TypedReg::new("xs_0", list_buf.clone()),
            TypedReg::new("i_0", PlainType::int()),
        ],
        vec![
            TypedReg::new("focus_0", buf.clone()),
            TypedReg::new("z_0", zip_buf.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::PrimOp {
                op: "unpack_cons".into(),
                inputs: vec![LpvmVal::reg("xs_0")],
                outputs: vec![
                    TypedReg::new("h_0", buf.clone()),
                    TypedReg::new("t_0", list_buf.clone()),
                ],
            }],
            CmpOp::Eq,
            LpvmVal::reg("i_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "pack_zhere".into(),
                    inputs: vec![LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("z_0", zip_buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_buf".into(),
                    inputs: vec![LpvmVal::reg("h_0")],
                    outputs: vec![TypedReg::new("focus_0", buf.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("i_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("i_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "nth_buf_get".into(),
                    inputs: vec![LpvmVal::reg("t_0"), LpvmVal::reg("i_1")],
                    outputs: vec![
                        TypedReg::new("focus_0", buf.clone()),
                        TypedReg::new("z_sub", zip_buf.clone()),
                    ],
                },
                LpvmGoal::PrimOp {
                    op: "pack_znext".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("z_sub")],
                    outputs: vec![TypedReg::new("z_0", zip_buf.clone())],
                },
            ]),
        ),
    );

    let nth_buf_put = LpvmProc::new(
        "nth_buf_put",
        vec![
            TypedReg::new("z_0", zip_buf.clone()),
            TypedReg::new("focus_new", buf.clone()),
        ],
        vec![TypedReg::new("xs_out", list_buf.clone())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::PrimOp {
                op: "inspect_ztag".into(),
                inputs: vec![LpvmVal::reg("z_0")],
                outputs: vec![
                    TypedReg::new("tag_0", PlainType::int()),
                    TypedReg::new("z_1", zip_buf.clone()),
                ],
            }],
            CmpOp::Eq,
            LpvmVal::reg("tag_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_zhere".into(),
                    inputs: vec![LpvmVal::reg("z_1")],
                    outputs: vec![TypedReg::new("t_0", list_buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("focus_new"), LpvmVal::reg("t_0")],
                    outputs: vec![TypedReg::new("xs_out", list_buf.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "unpack_znext".into(),
                    inputs: vec![LpvmVal::reg("z_1")],
                    outputs: vec![
                        TypedReg::new("h_0", buf.clone()),
                        TypedReg::new("z_sub", zip_buf),
                    ],
                },
                LpvmGoal::Call {
                    callee: "nth_buf_put".into(),
                    inputs: vec![LpvmVal::reg("z_sub"), LpvmVal::reg("focus_new")],
                    outputs: vec![TypedReg::new("t_new", list_buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("h_0"), LpvmVal::reg("t_new")],
                    outputs: vec![TypedReg::new("xs_out", list_buf.clone())],
                },
            ]),
        ),
    );

    let id_buf = LpvmProc::new(
        "id_buf",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_0", buf.clone())],
        LpvmBody::done(vec![]),
    );

    let append_at = LpvmProc::new(
        "append_at",
        vec![
            TypedReg::new("xs_0", list_buf.clone()),
            TypedReg::new("i_0", PlainType::int()),
            TypedReg::new("v_0", PlainType::int()),
        ],
        vec![TypedReg::new("xs_1", list_buf)],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "nth_buf_get".into(),
                inputs: vec![LpvmVal::reg("xs_0"), LpvmVal::reg("i_0")],
                outputs: vec![
                    TypedReg::new("focus_0", buf.clone()),
                    TypedReg::new("z_0", PlainType::resource("Zip(Buf)")),
                ],
            },
            LpvmGoal::Call {
                callee: "append_int".into(),
                inputs: vec![LpvmVal::reg("focus_0"), LpvmVal::reg("v_0")],
                outputs: vec![TypedReg::new("focus_1", buf)],
            },
            LpvmGoal::Call {
                callee: "nth_buf_put".into(),
                inputs: vec![LpvmVal::reg("z_0"), LpvmVal::reg("focus_1")],
                outputs: vec![TypedReg::new("xs_1", PlainType::resource("List(Buf)"))],
            },
        ]),
    );

    let zip_mod = LpvmModule {
        procs: vec![id_buf, nth_buf_get, nth_buf_put, append_at],
    };

    assert_differential_proc_entry(
        "pos02_zipper_lens",
        &zip_mod,
        "append_at",
        vec![
            CInitVal::List(vec![
                CInitVal::Buf(vec![10]),
                CInitVal::Buf(vec![20, 30]),
                CInitVal::Buf(vec![40]),
            ]),
            CInitVal::Int(1),
            CInitVal::Int(99),
        ],
        OverflowSafeSet::new(),
    );
}

#[test]
fn pos_03_library_extern_prototypes_four_case_sums_and_handles() {
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let maybe_int = PlainType::sum(PlainType::unit(), PlainType::int());
    let sum_unit_unit = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_buf_unit = PlainType::sum(buf.clone(), PlainType::unit());
    let sum_buf_int = PlainType::sum(buf.clone(), PlainType::int());
    let handle = PlainType::resource("Handle");
    let receipt = PlainType::resource("ClosedReceipt");
    let sp = Span::point("telemetry_ffi.lam", 1, 1);

    let externs = vec![
        CodegenExtern {
            name: "len_bytes".into(),
            inputs: vec![bytes.clone()],
            outputs: vec![PlainType::int()],
            span: sp.clone(),
        },
        CodegenExtern {
            name: "log_tag".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![],
            span: sp.clone(),
        },
        CodegenExtern {
            name: "read_u16_be".into(),
            inputs: vec![bytes.clone(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: sp.clone(),
        },
        CodegenExtern {
            name: "append_u16_be".into(),
            inputs: vec![buf.clone(), PlainType::int()],
            outputs: vec![PlainType::int(), buf.clone()],
            span: sp,
        },
    ];

    let transcode_port = LpvmProc::new(
        "transcode_port",
        vec![
            TypedReg::new("pkt_0", bytes),
            TypedReg::new("out_buf_0", buf.clone()),
        ],
        vec![
            TypedReg::new("out_0", maybe_int.clone()),
            TypedReg::new("out_buf_out", buf.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0")],
                outputs: vec![TypedReg::new("len_0", PlainType::int())],
            }],
            CmpOp::Lt,
            LpvmVal::reg("len_0"),
            LpvmVal::IntLit(2),
            LpvmBody::done(vec![
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("out_0", maybe_int.clone()),
                },
                LpvmGoal::Call {
                    callee: "pass_buf".into(),
                    inputs: vec![LpvmVal::reg("out_buf_0")],
                    outputs: vec![TypedReg::new("out_buf_out", buf.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "read_u16_be".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("port_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "log_tag".into(),
                    inputs: vec![LpvmVal::reg("port_0")],
                    outputs: vec![],
                },
                LpvmGoal::Call {
                    callee: "append_u16_be".into(),
                    inputs: vec![LpvmVal::reg("out_buf_0"), LpvmVal::reg("port_0")],
                    outputs: vec![
                        TypedReg::new("written_0", PlainType::int()),
                        TypedReg::new("out_buf_out", buf.clone()),
                    ],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::reg("port_0")),
                    sum_out: TypedReg::new("out_0", maybe_int),
                },
            ]),
        ),
    );

    let pass_buf = LpvmProc::new(
        "pass_buf",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_0", buf.clone())],
        LpvmBody::done(vec![]),
    );

    // Exercise all four sum layouts + Handle/ClosedReceipt (0-output & 1-output `close_handle`).
    let sum_and_handle_audit = LpvmProc::new(
        "sum_and_handle_audit",
        vec![
            TypedReg::new("u_0", sum_unit_unit.clone()),
            TypedReg::new("bu_0", sum_buf_unit.clone()),
            TypedReg::new("bi_0", sum_buf_int.clone()),
            TypedReg::new("h_a", handle.clone()),
            TypedReg::new("h_b", handle),
        ],
        vec![
            TypedReg::new("score_0", PlainType::int()),
            TypedReg::new("rcpt_0", receipt.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::Call {
                    callee: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("h_a")],
                    outputs: vec![],
                },
                LpvmGoal::Call {
                    callee: "close_handle".into(),
                    inputs: vec![LpvmVal::reg("h_b")],
                    outputs: vec![TypedReg::new("rcpt_0", receipt)],
                },
                LpvmGoal::InspectTag {
                    sum_in: "u_0".into(),
                    tag_out: TypedReg::new("utag", PlainType::int()),
                    sum_out: TypedReg::new("u_1", sum_unit_unit),
                },
                LpvmGoal::InspectTag {
                    sum_in: "bu_0".into(),
                    tag_out: TypedReg::new("butag", PlainType::int()),
                    sum_out: TypedReg::new("bu_1", sum_buf_unit),
                },
                LpvmGoal::InspectTag {
                    sum_in: "bi_0".into(),
                    tag_out: TypedReg::new("bitag", PlainType::int()),
                    sum_out: TypedReg::new("bi_1", sum_buf_int),
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("utag"),
            LpvmVal::IntLit(0),
            LpvmBody::switch_cmp(
                vec![LpvmGoal::UnpackInl {
                    sum_in: "u_1".into(),
                    out: None,
                }],
                CmpOp::Eq,
                LpvmVal::reg("butag"),
                LpvmVal::IntLit(0),
                LpvmBody::switch_cmp(
                    vec![
                        LpvmGoal::UnpackInl {
                            sum_in: "bu_1".into(),
                            out: Some(TypedReg::new("b_left", buf.clone())),
                        },
                        LpvmGoal::Call {
                            callee: "checksum_and_free".into(),
                            inputs: vec![LpvmVal::reg("b_left")],
                            outputs: vec![TypedReg::new("s1", PlainType::int())],
                        },
                    ],
                    CmpOp::Eq,
                    LpvmVal::reg("bitag"),
                    LpvmVal::IntLit(0),
                    LpvmBody::done(vec![
                        LpvmGoal::UnpackInl {
                            sum_in: "bi_1".into(),
                            out: Some(TypedReg::new("b_gen", buf)),
                        },
                        LpvmGoal::Call {
                            callee: "checksum_and_free".into(),
                            inputs: vec![LpvmVal::reg("b_gen")],
                            outputs: vec![TypedReg::new("s2", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("s1"), LpvmVal::reg("s2")],
                            outputs: vec![TypedReg::new("score_0", PlainType::int())],
                        },
                    ]),
                    LpvmBody::done(vec![
                        LpvmGoal::UnpackInr {
                            sum_in: "bi_1".into(),
                            out: Some(TypedReg::new("k_gen", PlainType::int())),
                        },
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("s1"), LpvmVal::reg("k_gen")],
                            outputs: vec![TypedReg::new("score_0", PlainType::int())],
                        },
                    ]),
                ),
                LpvmBody::switch_cmp(
                    vec![LpvmGoal::UnpackInr {
                        sum_in: "bu_1".into(),
                        out: None,
                    }],
                    CmpOp::Eq,
                    LpvmVal::reg("bitag"),
                    LpvmVal::IntLit(0),
                    LpvmBody::done(vec![
                        LpvmGoal::UnpackInl {
                            sum_in: "bi_1".into(),
                            out: Some(TypedReg::new("b_gen", PlainType::resource("Buf"))),
                        },
                        LpvmGoal::Call {
                            callee: "checksum_and_free".into(),
                            inputs: vec![LpvmVal::reg("b_gen")],
                            outputs: vec![TypedReg::new("score_0", PlainType::int())],
                        },
                    ]),
                    LpvmBody::done(vec![LpvmGoal::UnpackInr {
                        sum_in: "bi_1".into(),
                        out: Some(TypedReg::new("score_0", PlainType::int())),
                    }]),
                ),
            ),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "u_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInr {
                    sum_in: "bu_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInr {
                    sum_in: "bi_1".into(),
                    out: Some(TypedReg::new("score_0", PlainType::int())),
                },
            ]),
        ),
    );

    let module = LpvmModule {
        procs: vec![pass_buf, transcode_port, sum_and_handle_audit],
    };

    let c_lib = emit_c_module(
        &module,
        &externs,
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit library C99");

    assert!(!c_lib.contains("lam_ext_len_bytes"), "builtin must not emit extern");
    assert!(c_lib.contains("extern void lam_ext_log_tag(int64_t r_in_0);"));
    assert!(c_lib.contains("extern int64_t lam_ext_read_u16_be(lam_bytes_t r_in_0, int64_t r_in_1);"));
    assert!(c_lib.contains("lam_ret_ext_append_u16_be_t"));
    assert!(c_lib.contains("(void)r_written_0;"));
    assert!(!c_lib.contains("int main("), "Library mode must not emit main");

    // Verify clean standalone object compilation (`cc -c`).
    compile_library_object_c99("pos03_lib_obj", &c_lib);

    // Link with a C99 host driver implementing the 3 externs and exercising all procs.
    let host_c = format!(
        r#"{c_lib}
static int64_t host_logged_tag = -1;

void lam_ext_log_tag(int64_t code) {{
    host_logged_tag = code;
}}

int64_t lam_ext_read_u16_be(lam_bytes_t pkt, int64_t off) {{
    int64_t hi = lam_get_byte(pkt, off, "host");
    int64_t lo = lam_get_byte(pkt, off + 1, "host");
    return (hi << 8) | lo;
}}

lam_ret_ext_append_u16_be_t lam_ext_append_u16_be(lam_buf_t b, int64_t val) {{
    b = lam_append_int(b, (val >> 8) & INT64_C(0xFF));
    b = lam_append_int(b, val & INT64_C(0xFF));
    return (lam_ret_ext_append_u16_be_t){{ .out_0 = INT64_C(2), .out_1 = b }};
}}

int main(void) {{
    static const int64_t pkt_words[2] = {{ INT64_C(0x01), INT64_C(0xBB) }};
    lam_bytes_t pkt = (lam_bytes_t){{ .data = pkt_words, .offset = 0, .len = 2 }};
    lam_buf_t out_b = lam_alloc_buf_empty();
    lam_ret_transcode_port_t r = lam_p_transcode_port(pkt, out_b);
    if (r.out_0.tag != 1 || r.out_0.inr != 443 || host_logged_tag != 443 || r.out_1.len != 2) {{
        return 2;
    }}
    lam_free_buf(r.out_1);

    lam_ty_Sum_1_1_t u = (lam_ty_Sum_1_1_t){{ .tag = 0 }};
    lam_ty_Sum_Buf_1_t bu = (lam_ty_Sum_Buf_1_t){{ .tag = 0, .inl = lam_alloc_buf_seed(15) }};
    lam_ty_Sum_Buf_Int_t bi = (lam_ty_Sum_Buf_Int_t){{ .tag = 1, .u = {{ .inr = 27 }} }};
    lam_handle_t ha = (lam_handle_t){{ .id = 10, .label = "sockA" }};
    lam_handle_t hb = (lam_handle_t){{ .id = 11, .label = "sockB" }};
    lam_rt_live_handles += 2;
    lam_ret_sum_and_handle_audit_t hr = lam_p_sum_and_handle_audit(u, bu, bi, ha, hb);
    if (hr.out_0 != 42 || hr.out_1.handle_id != 11 || lam_rt_closed_handles != 2 || lam_rt_live_bufs != 0) {{
        return 3;
    }}
    lam_rt_release_frozen();
    printf("HOST_OK port=%" PRId64 " score=%" PRId64 "\n", r.out_0.inr, hr.out_0);
    return 0;
}}
"#
    );

    let run = compile_and_run_c99("pos03_linked", &[("linked.c", &host_c)]);
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eq!(run.stdout, "HOST_OK port=443 score=42\n");
}

#[test]
fn pos_04_reactor_steps_retry_worker_matches_spec_stdout() {
    // Post-Stage-5 canonical `step_tag_RetryWorker` (`specs/012-c99-codegen.md` `POS-04`).
    let buf = PlainType::resource("Buf");
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_1_buf = PlainType::sum(PlainType::unit(), buf.clone());
    let sum_1_int = PlainType::sum(PlainType::unit(), PlainType::int());
    let sched_pair = PlainType::tensor(PlainType::int(), buf.clone());
    let actq_buf = PlainType::resource(format!("List({sched_pair})"));

    let id_int = LpvmProc::new(
        "id_int",
        vec![TypedReg::new("v_0", PlainType::int())],
        vec![TypedReg::new("v_0", PlainType::int())],
        LpvmBody::done(vec![]),
    );
    let id_actq = LpvmProc::new(
        "id_actq",
        vec![TypedReg::new("q_0", actq_buf.clone())],
        vec![TypedReg::new("q_0", actq_buf.clone())],
        LpvmBody::done(vec![]),
    );

    // `react_boot(att_0, startup_in, actq_0 ; att_1, actq_1)`
    let react_boot = LpvmProc::new(
        "react_boot",
        vec![
            TypedReg::new("att_0", PlainType::int()),
            TypedReg::new("startup_in", sum_1_1.clone()),
            TypedReg::new("actq_0", actq_buf.clone()),
        ],
        vec![
            TypedReg::new("att_1", PlainType::int()),
            TypedReg::new("actq_1", actq_buf.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "startup_in".into(),
                tag_out: TypedReg::new("s_tag", PlainType::int()),
                sum_out: TypedReg::new("startup_1", sum_1_1.clone()),
            }],
            CmpOp::Eq,
            LpvmVal::reg("s_tag"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInl {
                    sum_in: "startup_1".into(),
                    out: None,
                },
                LpvmGoal::Call {
                    callee: "id_int".into(),
                    inputs: vec![LpvmVal::reg("att_0")],
                    outputs: vec![TypedReg::new("att_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "id_actq".into(),
                    inputs: vec![LpvmVal::reg("actq_0")],
                    outputs: vec![TypedReg::new("actq_1", actq_buf.clone())],
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "startup_1".into(),
                    out: None,
                },
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(10)],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("att_1", PlainType::int())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::reg("b_0"),
                    pair_out: TypedReg::new("ev_0", sched_pair.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("ev_0"), LpvmVal::reg("actq_0")],
                    outputs: vec![TypedReg::new("actq_1", actq_buf.clone())],
                },
            ]),
        ),
    );

    // `react_step(att_1, act_retry_in, actq_1 ; att_2, actq_2, done_out)`
    let react_step = LpvmProc::new(
        "react_step",
        vec![
            TypedReg::new("att_1", PlainType::int()),
            TypedReg::new("act_retry_in", sum_1_buf.clone()),
            TypedReg::new("actq_1", actq_buf.clone()),
        ],
        vec![
            TypedReg::new("att_2", PlainType::int()),
            TypedReg::new("actq_2", actq_buf.clone()),
            TypedReg::new("done_out", sum_1_int.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "act_retry_in".into(),
                tag_out: TypedReg::new("r_tag", PlainType::int()),
                sum_out: TypedReg::new("act_retry_1", sum_1_buf.clone()),
            }],
            CmpOp::Eq,
            LpvmVal::reg("r_tag"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInl {
                    sum_in: "act_retry_1".into(),
                    out: None,
                },
                LpvmGoal::Call {
                    callee: "id_int".into(),
                    inputs: vec![LpvmVal::reg("att_1")],
                    outputs: vec![TypedReg::new("att_2", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "id_actq".into(),
                    inputs: vec![LpvmVal::reg("actq_1")],
                    outputs: vec![TypedReg::new("actq_2", actq_buf.clone())],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("done_out", sum_1_int.clone()),
                },
            ]),
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::UnpackInr {
                        sum_in: "act_retry_1".into(),
                        out: Some(TypedReg::new("b_in", buf.clone())),
                    },
                    LpvmGoal::Call {
                        callee: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_in"), LpvmVal::reg("att_1")],
                        outputs: vec![TypedReg::new("b_1", buf.clone())],
                    },
                ],
                CmpOp::Ge,
                LpvmVal::reg("att_1"),
                LpvmVal::IntLit(3),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "checksum_and_free".into(),
                        inputs: vec![LpvmVal::reg("b_1")],
                        outputs: vec![TypedReg::new("total_0", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "id_int".into(),
                        inputs: vec![LpvmVal::reg("att_1")],
                        outputs: vec![TypedReg::new("att_2", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "id_actq".into(),
                        inputs: vec![LpvmVal::reg("actq_1")],
                        outputs: vec![TypedReg::new("actq_2", actq_buf.clone())],
                    },
                    LpvmGoal::PackInr {
                        in_val: Some(LpvmVal::reg("total_0")),
                        sum_out: TypedReg::new("done_out", sum_1_int.clone()),
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("att_1"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("att_2", PlainType::int())],
                    },
                    LpvmGoal::PackPair {
                        left: LpvmVal::IntLit(0),
                        right: LpvmVal::reg("b_1"),
                        pair_out: TypedReg::new("ev_1", sched_pair),
                    },
                    LpvmGoal::PrimOp {
                        op: "pack_cons".into(),
                        inputs: vec![LpvmVal::reg("ev_1"), LpvmVal::reg("actq_1")],
                        outputs: vec![TypedReg::new("actq_2", actq_buf.clone())],
                    },
                    LpvmGoal::PackInl {
                        in_val: None,
                        sum_out: TypedReg::new("done_out", sum_1_int.clone()),
                    },
                ]),
            ),
        ),
    );

    let step_tag = LpvmProc::new(
        "step_tag_RetryWorker",
        vec![
            TypedReg::new("attempts_0", PlainType::int()),
            TypedReg::new("startup_in", sum_1_1),
            TypedReg::new("act_retry_in", sum_1_buf),
            TypedReg::new("actq_retry_0", actq_buf.clone()),
        ],
        vec![
            TypedReg::new("attempts_out", PlainType::int()),
            TypedReg::new("actq_retry_out", actq_buf.clone()),
            TypedReg::new("done_out", sum_1_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "react_boot".into(),
                inputs: vec![
                    LpvmVal::reg("attempts_0"),
                    LpvmVal::reg("startup_in"),
                    LpvmVal::reg("actq_retry_0"),
                ],
                outputs: vec![
                    TypedReg::new("attempts_1", PlainType::int()),
                    TypedReg::new("actq_retry_1", actq_buf.clone()),
                ],
            },
            LpvmGoal::Call {
                callee: "react_step".into(),
                inputs: vec![
                    LpvmVal::reg("attempts_1"),
                    LpvmVal::reg("act_retry_in"),
                    LpvmVal::reg("actq_retry_1"),
                ],
                outputs: vec![
                    TypedReg::new("attempts_out", PlainType::int()),
                    TypedReg::new("actq_retry_out", actq_buf),
                    TypedReg::new("done_out", sum_1_int),
                ],
            },
        ]),
    );

    let lpvm = LpvmModule {
        procs: vec![id_int, id_actq, react_boot, react_step, step_tag],
    };
    verify_module(&lpvm, &[]).expect("RetryWorker LpvmModule passes Stage-5 verification");

    let mut safe = OverflowSafeSet::new();
    safe.insert(("react_step".to_string(), vec![false, false], 0));

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_RetryWorker".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "attempts".into(),
            ty: PlainType::int(),
            initial: Some(CInitVal::Int(0)),
            constructed_at_startup: false,
        }],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![ReactorActionSpec {
            qualified_name: "retry".into(),
            payload_ty: buf.clone(),
            min_delay: 0,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        scheduled_actions: vec![ReactorActionSpec {
            qualified_name: "retry".into(),
            payload_ty: buf,
            min_delay: 0,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "done".into(),
            ty: PlainType::int(),
        }],
        parallel_plan: None,
    };

    // 1. Full run (5 steps -> completes in 4 steps through (0, 3)).
    let c_src = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: safe.clone(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "RetryWorker".into(),
                steps: 5,
                harness: Box::new(harness.clone()),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit RetryWorker C99");
    let react_step_idx = c_src
        .find("lam_ret_react_step_t lam_p_react_step(")
        .expect("react_step def");
    assert!(
        c_src[react_step_idx..].contains("(int64_t)((uint64_t)(r_att_1) + (uint64_t)(INT64_C(1)))"),
        "expected fast-path elided add_int in react_step"
    );

    let run = compile_and_run_c99("pos04_retry_worker", &[("main.c", &c_src)]);
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eq!(
        run.stdout,
        concat!(
            "OK: RetryWorker completed 4 tag step(s) through (0, 3)\n",
            "  state attempts = 3\n",
            "  last output done = Present(16)\n",
            "  live_bufs = 0, leaked = 0\n"
        )
    );

    // 2. Zero steps (`steps = 0`, checks zero `-Wtype-limits` warnings!).
    let c_zero = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: safe.clone(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "RetryWorker".into(),
                steps: 0,
                harness: Box::new(harness.clone()),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit 0-step RetryWorker");
    let run_zero = compile_and_run_c99("pos04_retry_zero", &[("main.c", &c_zero)]);
    assert_eq!(run_zero.exit_code, 0, "stderr: {}", run_zero.stderr);
    assert_eq!(
        run_zero.stdout,
        concat!(
            "OK: RetryWorker completed 0 tag step(s) through none\n",
            "  state attempts = 0\n",
            "  live_bufs = 0, leaked = 0\n"
        )
    );

    // 3. Early stop (`steps = 2` -> 1 queued Buf reported as `live_bufs = 1, leaked = 1`).
    let c_early = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::ReactorSteps {
                reactor: "RetryWorker".into(),
                steps: 2,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit 2-step RetryWorker");
    let run_early = compile_and_run_c99("pos04_retry_early", &[("main.c", &c_early)]);
    assert_eq!(run_early.exit_code, 0, "stderr: {}", run_early.stderr);
    assert_eq!(
        run_early.stdout,
        concat!(
            "OK: RetryWorker completed 2 tag step(s) through (0, 1)\n",
            "  state attempts = 2\n",
            "  last output done = Absent\n",
            "  live_bufs = 1, leaked = 1\n"
        )
    );
}

#[test]
fn neg_01_entry_not_found_for_proc_and_reactor() {
    let p = LpvmProc::new(
        "build_and_verify_frame",
        vec![TypedReg::new("x_0", PlainType::int())],
        vec![TypedReg::new("x_0", PlainType::int())],
        LpvmBody::done(vec![]),
    )
    .with_span(Span::point("frame_codec.lam", 1, 1));
    let module = LpvmModule { procs: vec![p] };

    let err = emit_c_module(
        &module,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "missing_entry".into(),
                args: vec![],
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert_eq!(err.len(), 1);
    assert_eq!(err[0].code, E_CODEGEN_ENTRY_NOT_FOUND);
    assert!(err[0].violation.contains("missing_entry"));
    assert!(err[0].violation.contains("build_and_verify_frame"));
    assert!(err[0].to_json_line().contains("E-CODEGEN-ENTRY-NOT-FOUND"));

    let r_err = emit_c_module(
        &module,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "MissingReactor".into(),
                steps: 4,
                harness: Box::new(ReactorHarnessSpec {
                    step_proc_name: "step_tag_MissingReactor".into(),
                    state_slots: vec![],
                    constructive_startups: vec![],
                    destructive_shutdowns: vec![],
                    uses_startup_trig: false,
                    uses_shutdown_trig: false,
                    triggered_actions: vec![],
                    scheduled_actions: vec![],
                    root_inputs: vec![],
                    root_outputs: vec![],
                    parallel_plan: None,
                }),
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert_eq!(r_err[0].code, E_CODEGEN_ENTRY_NOT_FOUND);
}

#[test]
fn neg_02_unsupported_empty_fn_shared_linear_and_unknown_prim() {
    let sp = Span::point("empty_param.lam", 1, 1);

    // Case A: Empty type `0`.
    let ex_falso = LpvmProc::new(
        "ex_falso",
        vec![TypedReg::new("impossible_0", PlainType::Empty)],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "const_int".into(),
            inputs: vec![LpvmVal::IntLit(0)],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    )
    .with_span(sp.clone());
    let err_a = emit_c_module(
        &LpvmModule {
            procs: vec![ex_falso],
        },
        &[],
        &CodegenOptions::default(),
    )
    .unwrap_err();
    assert_eq!(err_a[0].code, E_CODEGEN_UNSUPPORTED);
    assert!(err_a[0].violation.contains("impossible_0 : 0"));

    // Case B1: `PlainType::Fn` in `CodegenExtern`.
    let fn_ty = PlainType::func(
        vec![ParamType::value(PlainType::int())],
        RetType::Plain(PlainType::int()),
    );
    let err_fn = emit_c_module(
        &LpvmModule::default(),
        &[CodegenExtern {
            name: "ho_cb".into(),
            inputs: vec![fn_ty],
            outputs: vec![PlainType::int()],
            span: sp.clone(),
        }],
        &CodegenOptions::default(),
    )
    .unwrap_err();
    assert_eq!(err_fn[0].code, E_CODEGEN_UNSUPPORTED);

    // Case B2: Shared linear `!Buf`.
    let shared_buf_proc = LpvmProc::new(
        "bad_shared",
        vec![TypedReg::new(
            "b_0",
            PlainType::shared(PlainType::resource("Buf")),
        )],
        vec![],
        LpvmBody::done(vec![]),
    )
    .with_span(sp.clone());
    let err_sbuf = emit_c_module(
        &LpvmModule {
            procs: vec![shared_buf_proc],
        },
        &[],
        &CodegenOptions::default(),
    )
    .unwrap_err();
    assert_eq!(err_sbuf[0].code, E_CODEGEN_UNSUPPORTED);

    // Case C: Unrecognized primitive.
    let bad_prim = LpvmProc::new(
        "bad_prim",
        vec![],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "magic_intrinsic".into(),
            inputs: vec![],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    )
    .with_span(sp);
    let err_prim = emit_c_module(
        &LpvmModule {
            procs: vec![bad_prim],
        },
        &[],
        &CodegenOptions::default(),
    )
    .unwrap_err();
    assert_eq!(err_prim[0].code, E_CODEGEN_UNSUPPORTED);
}

#[test]
fn neg_03_returned_lens_and_handle_rejected_on_proc_entry() {
    let sp = Span::point("nth_lens.lam", 9, 1);
    let buf = PlainType::resource("Buf");
    let list_buf = PlainType::resource("List(Buf)");
    let zip_buf = PlainType::resource("Zip(Buf)");

    let lens_mod = LpvmModule {
        procs: vec![
            LpvmProc::new(
                "nth_buf_get",
                vec![
                    TypedReg::new("xs_0", list_buf.clone()),
                    TypedReg::new("i_0", PlainType::int()),
                ],
                vec![
                    TypedReg::new("f_0", buf.clone()),
                    TypedReg::new("z_0", zip_buf.clone()),
                ],
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "unpack_cons".into(),
                        inputs: vec![LpvmVal::reg("xs_0")],
                        outputs: vec![
                            TypedReg::new("f_0", buf.clone()),
                            TypedReg::new("t_0", list_buf.clone()),
                        ],
                    },
                    LpvmGoal::PrimOp {
                        op: "pack_zhere".into(),
                        inputs: vec![LpvmVal::reg("t_0")],
                        outputs: vec![TypedReg::new("z_0", zip_buf.clone())],
                    },
                ]),
            )
            .with_span(sp.clone()),
            LpvmProc::new(
                "nth_buf_put",
                vec![
                    TypedReg::new("z_0", zip_buf),
                    TypedReg::new("f_0", buf),
                ],
                vec![TypedReg::new("xs_0", list_buf)],
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "unpack_zhere".into(),
                        inputs: vec![LpvmVal::reg("z_0")],
                        outputs: vec![TypedReg::new("t_0", PlainType::resource("List(Buf)"))],
                    },
                    LpvmGoal::PrimOp {
                        op: "pack_cons".into(),
                        inputs: vec![LpvmVal::reg("f_0"), LpvmVal::reg("t_0")],
                        outputs: vec![TypedReg::new("xs_0", PlainType::resource("List(Buf)"))],
                    },
                ]),
            )
            .with_span(sp.clone()),
        ],
    };

    let err_lens = emit_c_module(
        &lens_mod,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "nth_buf".into(),
                args: vec![],
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert_eq!(err_lens[0].code, E_CODEGEN_UNSUPPORTED);
    assert!(err_lens[0].violation.contains("nth_buf_get"));

    let rotate_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "rotate",
            vec![TypedReg::new("h_0", PlainType::resource("Handle"))],
            vec![TypedReg::new("r_0", PlainType::resource("ClosedReceipt"))],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "close_handle".into(),
                inputs: vec![LpvmVal::reg("h_0")],
                outputs: vec![TypedReg::new("r_0", PlainType::resource("ClosedReceipt"))],
            }]),
        )
        .with_span(sp)],
    };
    let err_handle = emit_c_module(
        &rotate_mod,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "rotate".into(),
                args: vec![CInitVal::Int(1)],
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert_eq!(err_handle[0].code, E_CODEGEN_UNSUPPORTED);
}

#[test]
fn neg_04_checked_i64_traps_and_int64_min_ub_freedom() {
    // Helper to build a single-op checked arithmetic proc and verify trap exit(1) + stderr.
    let check_binary_trap = |tag: &str, op: &str, a: i64, b: i64, expected_msg: &str| {
        let p = LpvmProc::new(
            "test_op",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("y_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: op.into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::reg("y_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        );
        let module = LpvmModule { procs: vec![p] };
        let c_src = emit_c_module(
            &module,
            &[],
            &CodegenOptions {
                overflow_safe: OverflowSafeSet::new(),
                entry_mode: EntryMode::ProcEntry {
                    entry: "test_op".into(),
                    args: vec![CInitVal::Int(a), CInitVal::Int(b)],
                },
                ..CodegenOptions::default()
            },
        )
        .expect("emit checked op");
        let run = compile_and_run_c99(tag, &[("main.c", &c_src)]);
        assert_eq!(run.exit_code, 1, "expected trap exit(1) for {tag}");
        assert!(
            run.stderr.contains(expected_msg),
            "expected `{expected_msg}` in stderr, got: {}",
            run.stderr
        );

        // Differential check against `laminar-lpvm` for ops implemented in `laminar-lpvm`.
        if matches!(op, "add_int" | "sub_int" | "mul_int" | "div_int") {
            let err = eval_proc(&module, "test_op", vec![RtVal::Int(a), RtVal::Int(b)], 100)
                .unwrap_err();
            if b == 0 && op == "div_int" {
                assert!(matches!(err, EvalError::DivisionByZero { .. }));
            } else {
                assert!(matches!(err, EvalError::ArithmeticOverflow { .. }));
            }
        }
    };

    check_binary_trap(
        "trap_add_hi",
        "add_int",
        1,
        i64::MAX,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `add_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_sub_lo",
        "sub_int",
        i64::MIN,
        1,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `sub_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_mul_min_neg1",
        "mul_int",
        i64::MIN,
        -1,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `mul_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_mul_sq",
        "mul_int",
        3_037_000_500,
        3_037_000_500,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `mul_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_div_min_neg1",
        "div_int",
        i64::MIN,
        -1,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `div_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_div_zero",
        "div_int",
        10,
        0,
        "LAMINAR RUNTIME TRAP [div_by_zero]: division by zero in `div_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_mod_min_neg1",
        "mod_int",
        i64::MIN,
        -1,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `mod_int` inside `test_op`",
    );
    check_binary_trap(
        "trap_mod_zero",
        "mod_int",
        10,
        0,
        "LAMINAR RUNTIME TRAP [div_by_zero]: division by zero in `mod_int` inside `test_op`",
    );

    // Unary `neg_int(INT64_MIN)` trap.
    let neg_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "neg_op",
            vec![TypedReg::new("x_0", PlainType::int())],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "neg_int".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )],
    };
    let neg_c = emit_c_module(
        &neg_mod,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "neg_op".into(),
                args: vec![CInitVal::Int(i64::MIN)],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit neg_op");
    let neg_run = compile_and_run_c99("trap_neg_min", &[("main.c", &neg_c)]);
    assert_eq!(neg_run.exit_code, 1);
    assert!(neg_run
        .stderr
        .contains("LAMINAR RUNTIME TRAP [overflow]: integer overflow in `neg_int` inside `neg_op`"));

    // `checksum_and_free` overflow trap frees buffer cleanly before exiting.
    let csum_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "sum_ovf",
            vec![TypedReg::new("b_0", PlainType::resource("Buf"))],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "checksum_and_free".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        )],
    };
    let csum_c = emit_c_module(
        &csum_mod,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "sum_ovf".into(),
                args: vec![CInitVal::Buf(vec![i64::MAX, 1])],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit sum_ovf");
    let csum_run = compile_and_run_c99("trap_csum_ovf", &[("main.c", &csum_c)]);
    assert_eq!(csum_run.exit_code, 1);
    assert!(csum_run.stderr.contains("checksum_and_free"));
}

#[test]
fn fast_path_all_six_ops_int64_min_lit_bool_cmp_and_keyword_mangling() {
    // Also exercises C99 keywords (`double`, `restrict`, `switch`, `div`, `free`, `main`) as names!
    let proc_ir = LpvmProc::new(
        "main",
        vec![
            TypedReg::new("double", PlainType::int()),
            TypedReg::new("restrict", PlainType::bool_ty()),
        ],
        vec![TypedReg::new("switch", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(i64::MIN)],
                    outputs: vec![TypedReg::new("min_v", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("double"), LpvmVal::IntLit(5)],
                    outputs: vec![TypedReg::new("t1", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("t1"), LpvmVal::IntLit(2)],
                    outputs: vec![TypedReg::new("t2", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "mul_int".into(),
                    inputs: vec![LpvmVal::reg("t2"), LpvmVal::IntLit(3)],
                    outputs: vec![TypedReg::new("t3", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "neg_int".into(),
                    inputs: vec![LpvmVal::reg("t3")],
                    outputs: vec![TypedReg::new("t4", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "div_int".into(),
                    inputs: vec![LpvmVal::reg("t4"), LpvmVal::IntLit(2)],
                    outputs: vec![TypedReg::new("div", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "mod_int".into(),
                    inputs: vec![LpvmVal::reg("t4"), LpvmVal::IntLit(5)],
                    outputs: vec![TypedReg::new("free", PlainType::int())],
                },
            ],
            CmpOp::Lt,
            LpvmVal::reg("restrict"),
            LpvmVal::BoolLit(true),
            // `false < true` branch: returns `div + free`
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("div"), LpvmVal::reg("free")],
                outputs: vec![TypedReg::new("switch", PlainType::int())],
            }]),
            // Unreachable-style branch containing literal `div_int(min_v, 0)`,
            // `div_int(i64::MIN, -1)`, and `mod_int(i64::MIN, -1)` all marked safe:
            // must still avoid GCC `-Werror=div-by-zero` and `-Werror=overflow`!
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "div_int".into(),
                    inputs: vec![LpvmVal::reg("min_v"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("dead_z", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "div_int".into(),
                    inputs: vec![LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(-1)],
                    outputs: vec![TypedReg::new("dead_div_ovf", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "mod_int".into(),
                    inputs: vec![LpvmVal::IntLit(i64::MIN), LpvmVal::IntLit(-1)],
                    outputs: vec![TypedReg::new("switch", PlainType::int())],
                },
            ]),
        ),
    );

    let mut safe: OverflowSafeSet = BTreeSet::new();
    for idx in 1..=6 {
        safe.insert(("main".to_string(), vec![], idx));
    }
    safe.insert(("main".to_string(), vec![true], 0));
    safe.insert(("main".to_string(), vec![false], 0));
    safe.insert(("main".to_string(), vec![false], 1));
    safe.insert(("main".to_string(), vec![false], 2));

    let module = LpvmModule {
        procs: vec![proc_ir],
    };
    let c_src = emit_c_module(
        &module,
        &[],
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::ProcEntry {
                entry: "main".into(),
                args: vec![CInitVal::Int(10), CInitVal::Bool(false)],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit keyword/fast-path module");

    assert!(c_src.contains("INT64_MIN"));
    assert!(c_src.contains("((int64_t)(r_restrict) < (int64_t)(true))"));

    // For double = 10: t1 = 15, t2 = 13, t3 = 39, t4 = -39, div = -19, free = -4 -> sum = -23.
    let run = compile_and_run_c99("fast_path_keywords", &[("main.c", &c_src)]);
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert!(
        run.stdout.contains("outputs = [-23]"),
        "unexpected stdout:\n{}",
        run.stdout
    );
}

#[test]
fn reactor_spacing_drop_replace_unit_action_and_constructive_startup() {
    // Verify `EventQueue` oracle agreement with C99 `CSpacingPolicy::{Drop, Replace}`,
    // unit action (`List(Int)`), unit output (`Present(())`), and constructive `startup`.
    let sp = Span::point("spacing_test.lam", 1, 1);
    let mut eq_oracle: EventQueue<i64> = EventQueue::new();
    eq_oracle.register_action(
        "drop_act",
        &ActionDecl::logical("drop_act", PlainType::int(), sp.clone())
            .with_min_delay(5)
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Drop),
    );
    eq_oracle.register_action(
        "rep_act",
        &ActionDecl::logical("rep_act", PlainType::int(), sp)
            .with_min_delay(5)
            .with_min_spacing(10)
            .with_policy(SpacingPolicy::Replace),
    );
    // At (0, 0), schedule two events at delay 0 (d_eff = 5 -> (5, 0)) then delay 2 (d_eff = 7 < 15 -> violation):
    let _ = eq_oracle.schedule_logical("drop_act", Tag::ORIGIN, 0, 100);
    let _ = eq_oracle.schedule_logical("drop_act", Tag::ORIGIN, 2, 200); // dropped -> stays 100
    let _ = eq_oracle.schedule_logical("rep_act", Tag::ORIGIN, 0, 10);
    let _ = eq_oracle.schedule_logical("rep_act", Tag::ORIGIN, 2, 77); // replaces 10 -> 77 at (5, 0)
    let (tag_oracle, popped_oracle) = eq_oracle.pop_next_tag().expect("scheduled at (5, 0)");
    assert_eq!(tag_oracle, Tag::new(5, 0));
    assert_eq!(popped_oracle.get("drop_act"), Some(&100));
    assert_eq!(popped_oracle.get("rep_act"), Some(&77));

    let buf = PlainType::resource("Buf");
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_1_int = PlainType::sum(PlainType::unit(), PlainType::int());
    let list_int = PlainType::resource("List(Int)");
    let pair_ii = PlainType::tensor(PlainType::int(), PlainType::int());
    let list_pair_ii = PlainType::resource(format!("List({pair_ii})"));

    // Constructive startup reaction: `_lifecycle_startup_0( ; st_buf : Buf)` allocates `alloc_buf(5)`
    let lc_startup = LpvmProc::new(
        "_lifecycle_startup_0",
        vec![],
        vec![TypedReg::new("st_buf", buf.clone())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "alloc_buf".into(),
            inputs: vec![LpvmVal::IntLit(5)],
            outputs: vec![TypedReg::new("st_buf", buf.clone())],
        }]),
    );

    // `step_tag_SpacingDemo(st_0: Buf, startup: 1+1, drop_in: 1+Int, rep_in: 1+Int, ping_in: 1+1,
    //                       q_drop_0, q_rep_0, q_ping_0 ; st_out, q_drop_out, q_rep_out, q_ping_out, tick_out: 1+1)`
    let step_proc = LpvmProc::new(
        "step_tag_SpacingDemo",
        vec![
            TypedReg::new("st_0", buf.clone()),
            TypedReg::new("startup_in", sum_1_1.clone()),
            TypedReg::new("drop_in", sum_1_int.clone()),
            TypedReg::new("rep_in", sum_1_int.clone()),
            TypedReg::new("ping_in", sum_1_1.clone()),
            TypedReg::new("q_drop_0", list_pair_ii.clone()),
            TypedReg::new("q_rep_0", list_pair_ii.clone()),
            TypedReg::new("q_ping_0", list_int.clone()),
        ],
        vec![
            TypedReg::new("st_out", buf.clone()),
            TypedReg::new("q_drop_out", list_pair_ii.clone()),
            TypedReg::new("q_rep_out", list_pair_ii.clone()),
            TypedReg::new("q_ping_out", list_int.clone()),
            TypedReg::new("tick_out", sum_1_1.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "startup_in".into(),
                tag_out: TypedReg::new("s_tag", PlainType::int()),
                sum_out: TypedReg::new("startup_1", sum_1_1.clone()),
            }],
            CmpOp::Eq,
            LpvmVal::reg("s_tag"),
            LpvmVal::IntLit(1),
            // On startup (0, 0): schedule drop_act(0, 100) then drop_act(2, 200),
            // rep_act(0, 10) then rep_act(2, 77), and unit ping_act(5).
            // Remember `ActQ` is consed in reverse order so C99 reversal restores chronological order!
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "startup_1".into(),
                    out: None,
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::IntLit(100),
                    pair_out: TypedReg::new("d_ev1", pair_ii.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("d_ev1"), LpvmVal::reg("q_drop_0")],
                    outputs: vec![TypedReg::new("q_drop_1", list_pair_ii.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(2),
                    right: LpvmVal::IntLit(200),
                    pair_out: TypedReg::new("d_ev2", pair_ii.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("d_ev2"), LpvmVal::reg("q_drop_1")],
                    outputs: vec![TypedReg::new("q_drop_out", list_pair_ii.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::IntLit(10),
                    pair_out: TypedReg::new("r_ev1", pair_ii.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("r_ev1"), LpvmVal::reg("q_rep_0")],
                    outputs: vec![TypedReg::new("q_rep_1", list_pair_ii.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(2),
                    right: LpvmVal::IntLit(77),
                    pair_out: TypedReg::new("r_ev2", pair_ii),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("r_ev2"), LpvmVal::reg("q_rep_1")],
                    outputs: vec![TypedReg::new("q_rep_out", list_pair_ii.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(5), LpvmVal::reg("q_ping_0")],
                    outputs: vec![TypedReg::new("q_ping_out", list_int.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_buf".into(),
                    inputs: vec![LpvmVal::reg("st_0")],
                    outputs: vec![TypedReg::new("st_out", buf.clone())],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("tick_out", sum_1_1.clone()),
                },
            ]),
            // On (5, 0): unpack drop_in (100), rep_in (77), append both to st_0, emit Present(()) on tick_out.
            LpvmBody::done(vec![
                LpvmGoal::UnpackInl {
                    sum_in: "startup_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInr {
                    sum_in: "drop_in".into(),
                    out: Some(TypedReg::new("dv", PlainType::int())),
                },
                LpvmGoal::UnpackInr {
                    sum_in: "rep_in".into(),
                    out: Some(TypedReg::new("rv", PlainType::int())),
                },
                LpvmGoal::UnpackInr {
                    sum_in: "ping_in".into(),
                    out: None,
                },
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("st_0"), LpvmVal::reg("dv")],
                    outputs: vec![TypedReg::new("st_1", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("st_1"), LpvmVal::reg("rv")],
                    outputs: vec![TypedReg::new("st_out", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_qpair".into(),
                    inputs: vec![LpvmVal::reg("q_drop_0")],
                    outputs: vec![TypedReg::new("q_drop_out", list_pair_ii.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_qpair".into(),
                    inputs: vec![LpvmVal::reg("q_rep_0")],
                    outputs: vec![TypedReg::new("q_rep_out", list_pair_ii.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_qint".into(),
                    inputs: vec![LpvmVal::reg("q_ping_0")],
                    outputs: vec![TypedReg::new("q_ping_out", list_int.clone())],
                },
                LpvmGoal::PackInr {
                    in_val: None,
                    sum_out: TypedReg::new("tick_out", sum_1_1),
                },
            ]),
        ),
    );

    let id_buf = LpvmProc::new(
        "id_buf",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_0", buf.clone())],
        LpvmBody::done(vec![]),
    );
    let id_qpair = LpvmProc::new(
        "id_qpair",
        vec![TypedReg::new("q_0", list_pair_ii.clone())],
        vec![TypedReg::new("q_0", list_pair_ii)],
        LpvmBody::done(vec![]),
    );
    let id_qint = LpvmProc::new(
        "id_qint",
        vec![TypedReg::new("q_0", list_int.clone())],
        vec![TypedReg::new("q_0", list_int)],
        LpvmBody::done(vec![]),
    );

    let lpvm = LpvmModule {
        procs: vec![id_buf, id_qpair, id_qint, lc_startup, step_proc],
    };
    verify_module(&lpvm, &[]).expect("SpacingDemo LpvmModule passes Stage-5 verification");

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_SpacingDemo".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "acc_buf".into(),
            ty: buf,
            initial: None,
            constructed_at_startup: true,
        }],
        constructive_startups: vec![LifecycleCallSpec {
            proc_name: "_lifecycle_startup_0".into(),
            state_slot: Some(0),
            takes_state_in: false,
            produces_state_out: true,
            source_port_types: vec![],
            multi_writer_effect_types: vec![],
            effect_out_types: vec![],
            scheduled_action_indices: vec![],
        }],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![
            ReactorActionSpec {
                qualified_name: "drop_act".into(),
                payload_ty: PlainType::int(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Drop,
            },
            ReactorActionSpec {
                qualified_name: "rep_act".into(),
                payload_ty: PlainType::int(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Replace,
            },
            ReactorActionSpec {
                qualified_name: "ping_act".into(),
                payload_ty: PlainType::unit(),
                min_delay: 0,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        scheduled_actions: vec![
            ReactorActionSpec {
                qualified_name: "drop_act".into(),
                payload_ty: PlainType::int(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Drop,
            },
            ReactorActionSpec {
                qualified_name: "rep_act".into(),
                payload_ty: PlainType::int(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Replace,
            },
            ReactorActionSpec {
                qualified_name: "ping_act".into(),
                payload_ty: PlainType::unit(),
                min_delay: 0,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "tick".into(),
            ty: PlainType::unit(),
        }],
        parallel_plan: None,
    };

    let c_src = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "SpacingDemo".into(),
                steps: 8,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit SpacingDemo C99");
    let run = compile_and_run_c99("reactor_spacing_lifecycle", &[("main.c", &c_src)]);
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eq!(
        run.stdout,
        concat!(
            "OK: SpacingDemo completed 2 tag step(s) through (5, 0)\n",
            "  state acc_buf = buf#1[5, 100, 77]\n",
            "  last output tick = Present(())\n",
            "  live_bufs = 1, leaked = 0\n"
        )
    );
}

#[test]
fn buf_ops_list_len_pairs_assert_and_non_octet_bytes_oracle() {
    // Exercises `len_buf`, `get_buf`, `assert_cmp`, `pack_nil`, `pack_cons`, `len_list`,
    // `unpack_cons`, `pack_pair`, `unpack_pair`, and non-octet `freeze_buf`.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let list_int = PlainType::resource("List(Int)");
    let pair_ty = PlainType::tensor(PlainType::int(), bytes.clone());
    let clean_proc = LpvmProc::new(
        "inspect_and_pack",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![
            TypedReg::new("out_pair", pair_ty.clone()),
            TypedReg::new("out_sum", PlainType::int()),
            TypedReg::new("t_0", list_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "len_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![
                    TypedReg::new("n_0", PlainType::int()),
                    TypedReg::new("b_1", buf.clone()),
                ],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Ge,
                lhs: LpvmVal::reg("n_0"),
                rhs: LpvmVal::IntLit(2),
            },
            LpvmGoal::Call {
                callee: "get_buf".into(),
                inputs: vec![LpvmVal::reg("b_1"), LpvmVal::IntLit(0)],
                outputs: vec![
                    TypedReg::new("v0", PlainType::int()),
                    TypedReg::new("b_2", buf),
                ],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_2")],
                outputs: vec![TypedReg::new("frozen_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "pack_nil".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("xs_0", list_int.clone())],
            },
            LpvmGoal::PrimOp {
                op: "pack_cons".into(),
                inputs: vec![LpvmVal::reg("v0"), LpvmVal::reg("xs_0")],
                outputs: vec![TypedReg::new("xs_1", list_int.clone())],
            },
            LpvmGoal::PrimOp {
                op: "len_list".into(),
                inputs: vec![LpvmVal::reg("xs_1")],
                outputs: vec![
                    TypedReg::new("l_0", PlainType::int()),
                    TypedReg::new("xs_2", list_int.clone()),
                ],
            },
            LpvmGoal::PrimOp {
                op: "unpack_cons".into(),
                inputs: vec![LpvmVal::reg("xs_2")],
                outputs: vec![
                    TypedReg::new("h_0", PlainType::int()),
                    TypedReg::new("t_0", list_int),
                ],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("h_0"),
                right: LpvmVal::reg("frozen_0"),
                pair_out: TypedReg::new("p_0", pair_ty.clone()),
            },
            LpvmGoal::UnpackPair {
                pair_in: "p_0".into(),
                left_out: TypedReg::new("p_l", PlainType::int()),
                right_out: TypedReg::new("p_r", bytes),
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("p_l"),
                right: LpvmVal::reg("p_r"),
                pair_out: TypedReg::new("out_pair", pair_ty),
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("n_0"), LpvmVal::reg("l_0")],
                outputs: vec![TypedReg::new("out_sum", PlainType::int())],
            },
        ]),
    );
    let module = LpvmModule {
        procs: vec![clean_proc],
    };

    // Non-octet words `[1000, -5]` format identically to `!bytes[1000, -5]`!
    assert_differential_proc_entry(
        "buf_ops_non_octet_oracle",
        &module,
        "inspect_and_pack",
        vec![CInitVal::Buf(vec![1000, -5])],
        OverflowSafeSet::new(),
    );

    // Triggering `assert_cmp` failure with 1-element buf traps cleanly with exit(1).
    let c_fail = emit_c_module(
        &module,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "inspect_and_pack".into(),
                args: vec![CInitVal::Buf(vec![7])],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit assert fail");
    let run_fail = compile_and_run_c99("assert_cmp_trap", &[("main.c", &c_fail)]);
    assert_eq!(run_fail.exit_code, 1);
    assert!(run_fail.stderr.contains("LAMINAR RUNTIME TRAP [assert]"));
}

// ============================================================================
// Tag-Epoch `!Bytes` Slab Reclamation Oracle Tests (`specs/014-c99-epoch-reclamation.md`)
// ============================================================================

#[derive(Debug, PartialEq, Eq)]
struct EpochTraceStats {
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

fn compile_and_run_c99_with_env(
    tag: &str,
    sources: &[(&str, &str)],
    envs: &[(&str, &str)],
) -> RunResult {
    let tmp = TempBuildDir::new(tag);
    let mut c_paths = Vec::with_capacity(sources.len());
    for &(fname, code) in sources {
        c_paths.push(tmp.write_file(fname, code));
    }
    let bin_path = tmp.dir.join("prog");

    let mut cmd = Command::new("cc");
    cmd.args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2"]);
    for p in &c_paths {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(&bin_path);

    let cc_out = cmd.output().expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "C99 compilation failed for `{tag}`:\nstdout:\n{}\nstderr:\n{}\n--- C99 SOURCE ---\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        sources[0].1
    );

    let mut run_cmd = Command::new(&bin_path);
    run_cmd.env_remove("LAMINAR_TRACE_EPOCHS");
    for &(k, v) in envs {
        run_cmd.env(k, v);
    }
    let run_out = run_cmd.output().expect("run compiled binary");
    RunResult {
        exit_code: run_out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&run_out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&run_out.stderr).into_owned(),
    }
}

fn parse_epoch_trace_stats(stderr: &str) -> EpochTraceStats {
    let line = stderr
        .lines()
        .find(|l| l.starts_with("LAMINAR EPOCH STATS:"))
        .unwrap_or_else(|| panic!("missing LAMINAR EPOCH STATS line in stderr: {stderr:?}"));
    let mut fields = std::collections::BTreeMap::new();
    for tok in line.trim_start_matches("LAMINAR EPOCH STATS:").split_whitespace() {
        let (k, v) = tok
            .split_once('=')
            .unwrap_or_else(|| panic!("malformed stat token `{tok}` in `{line}`"));
        fields.insert(k, v);
    }
    let get_u64 = |k: &str| -> u64 {
        fields
            .get(k)
            .unwrap_or_else(|| panic!("missing field `{k}` in `{line}`"))
            .parse()
            .unwrap_or_else(|e| panic!("bad u64 for `{k}`: {e}"))
    };
    let get_usize = |k: &str| -> usize {
        fields
            .get(k)
            .unwrap_or_else(|| panic!("missing field `{k}` in `{line}`"))
            .parse()
            .unwrap_or_else(|e| panic!("bad usize for `{k}`: {e}"))
    };
    EpochTraceStats {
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

#[test]
fn epoch_pos_01_ephemeral_freeze_buf_daemon_bounded_10000_steps() {
    // `specs/014-c99-epoch-reclamation.md` POS-01: FrameCounterDaemon over 10,000 tags.
    // Every tick allocates an ephemeral 5-word (cap=8, 64-byte) `freeze_buf` slab, slices
    // and compares it against static `b"LAM\x01"`, emits `get_byte(pkt, 0)` as `Int`, and
    // drops `pkt` at tag end. Steady-state live slabs must stay strictly 0 (peak = 1).
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_1_int = PlainType::sum(PlainType::unit(), PlainType::int());
    let list_int = PlainType::resource("List(Int)");

    let id_q = LpvmProc::new(
        "id_q",
        vec![TypedReg::new("q_0", list_int.clone())],
        vec![TypedReg::new("q_0", list_int.clone())],
        LpvmBody::done(vec![]),
    );

    // Step 0 (`startup`): schedule `tick` with delay 0 (min_delay=1 -> fires at (1, 0)).
    // Steps 1..=9999 (`tick`): build ephemeral `pkt`, slice/compare, output `get_byte(pkt, 0)`,
    // increment `ticks`, reschedule if `ticks < 9998`.
    let on_tick_body = LpvmBody::switch_cmp(
        vec![
            LpvmGoal::UnpackInl {
                sum_in: "st_trig_1".into(),
                out: None,
            },
            LpvmGoal::UnpackInr {
                sum_in: "tick_in".into(),
                out: None,
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("ticks_0")],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"LAM\x01".to_vec())],
                outputs: vec![TypedReg::new("k_lam", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("k_lam")],
                outputs: vec![TypedReg::new("b_1", buf)],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_1")],
                outputs: vec![TypedReg::new("pkt_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(1), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("hdr_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "eq_bytes".into(),
                inputs: vec![LpvmVal::reg("hdr_0"), LpvmVal::reg("k_lam")],
                outputs: vec![TypedReg::new("ok_hdr", PlainType::bool_ty())],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Eq,
                lhs: LpvmVal::reg("ok_hdr"),
                rhs: LpvmVal::BoolLit(true),
            },
            LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("b0_val", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("b0_val")),
                sum_out: TypedReg::new("out_byte", sum_1_int.clone()),
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("ticks_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("ticks_next", PlainType::int())],
            },
        ],
        CmpOp::Lt,
        LpvmVal::reg("ticks_0"),
        LpvmVal::IntLit(9998),
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "pack_cons".into(),
            inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
            outputs: vec![TypedReg::new("q_out", list_int.clone())],
        }]),
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "id_q".into(),
            inputs: vec![LpvmVal::reg("q_in")],
            outputs: vec![TypedReg::new("q_out", list_int.clone())],
        }]),
    );

    let step_proc = LpvmProc::new(
        "step_tag_FrameCounterDaemon",
        vec![
            TypedReg::new("ticks_0", PlainType::int()),
            TypedReg::new("st_trig_0", sum_1_1.clone()),
            TypedReg::new("tick_in", sum_1_1.clone()),
            TypedReg::new("q_in", list_int.clone()),
        ],
        vec![
            TypedReg::new("ticks_next", PlainType::int()),
            TypedReg::new("q_out", list_int.clone()),
            TypedReg::new("out_byte", sum_1_int.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "st_trig_0".into(),
                tag_out: TypedReg::new("st_tag", PlainType::int()),
                sum_out: TypedReg::new("st_trig_1", sum_1_1),
            }],
            CmpOp::Ne,
            LpvmVal::reg("st_tag"),
            LpvmVal::IntLit(0),
            // Origin startup step: schedule first tick, keep ticks = 0, output Absent.
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "st_trig_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInl {
                    sum_in: "tick_in".into(),
                    out: None,
                },
                LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("ticks_0")],
                    outputs: vec![TypedReg::new("ticks_next", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                    outputs: vec![TypedReg::new("q_out", list_int)],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("out_byte", sum_1_int),
                },
            ]),
            on_tick_body,
        ),
    );

    let lpvm = LpvmModule {
        procs: vec![id_q, step_proc],
    };
    verify_module(&lpvm, &[]).expect("FrameCounterDaemon passes Stage-5 verification");

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_FrameCounterDaemon".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "ticks".into(),
            ty: PlainType::int(),
            initial: Some(CInitVal::Int(0)),
            constructed_at_startup: false,
        }],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![ReactorActionSpec {
            qualified_name: "tick".into(),
            payload_ty: PlainType::unit(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        scheduled_actions: vec![ReactorActionSpec {
            qualified_name: "tick".into(),
            payload_ty: PlainType::unit(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "last_tag_byte".into(),
            ty: PlainType::int(),
        }],
        parallel_plan: None,
    };

    let c_src = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "FrameCounterDaemon".into(),
                steps: 10_000,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit FrameCounterDaemon C99");

    let expected_stdout = concat!(
        "OK: FrameCounterDaemon completed 10000 tag step(s) through (9999, 0)\n",
        "  state ticks = 9999\n",
        "  last output last_tag_byte = Present(14)\n",
        "  live_bufs = 0, leaked = 0\n"
    );

    // 1. Default run: byte-identical stdout and empty stderr.
    let run_default = compile_and_run_c99_with_env("epoch_pos_01_default", &[("main.c", &c_src)], &[]);
    assert_eq!(run_default.exit_code, 0, "stderr: {}", run_default.stderr);
    assert_eq!(run_default.stdout, expected_stdout);
    assert!(run_default.stderr.is_empty(), "stderr should be empty: {}", run_default.stderr);

    // 2. LAMINAR_TRACE_EPOCHS=0 also keeps stderr empty.
    let run_zero = compile_and_run_c99_with_env(
        "epoch_pos_01_zero",
        &[("main.c", &c_src)],
        &[("LAMINAR_TRACE_EPOCHS", "0")],
    );
    assert_eq!(run_zero.exit_code, 0);
    assert_eq!(run_zero.stdout, expected_stdout);
    assert!(run_zero.stderr.is_empty());

    // 3. LAMINAR_TRACE_EPOCHS=1 proves strict O(1) bounded memory across 10,000 steps.
    let run_traced = compile_and_run_c99_with_env(
        "epoch_pos_01_traced",
        &[("main.c", &c_src)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(run_traced.exit_code, 0, "stderr: {}", run_traced.stderr);
    assert_eq!(run_traced.stdout, expected_stdout);
    let stats = parse_epoch_trace_stats(&run_traced.stderr);
    assert_eq!(
        stats,
        EpochTraceStats {
            sweeps: 10_000,
            live_slabs: 0,
            peak_slabs: 1,
            live_words: 0,
            peak_words: 5,
            live_bytes: 0,
            peak_bytes: 64,
            total_alloc: 9_999,
            total_freed: 9_999,
        }
    );
}

#[test]
fn epoch_pos_02_persistent_composite_state_qe_payloads_and_subslices_3000_steps() {
    // `specs/014-c99-epoch-reclamation.md` POS-02: PipelineRelay over 3,000 superdense tags.
    // Tests all 3 root groups simultaneously:
    //   1. Persistent composite state `Int * (!Bytes * !Bytes)` initialized at constructive startup
    //      holding sub-slices (`hdr`, `tail`) of a dynamic frozen slab.
    //   2. Queued `Q_E` `!Bytes` payloads surviving across tags (`pipe : !Bytes`).
    //   3. Retained final output `lam_last_out_0 : 1 + !Bytes` holding a sub-slice read after loop exit.
    // Also exercises ephemeral `tmp` slabs (reclaimed every tag), empty `slice_bytes(pkt, 0, 0)`,
    // and static `b""` literals.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let bytes_pair = PlainType::tensor(bytes.clone(), bytes.clone());
    let state_ty = PlainType::tensor(PlainType::int(), bytes_pair.clone());
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_1_bytes = PlainType::sum(PlainType::unit(), bytes.clone());
    let act_elem = PlainType::tensor(PlainType::int(), bytes.clone());
    let act_list = PlainType::resource(format!("List({act_elem})"));

    let id_state = LpvmProc::new(
        "id_state",
        vec![TypedReg::new("s_0", state_ty.clone())],
        vec![TypedReg::new("s_0", state_ty.clone())],
        LpvmBody::done(vec![]),
    );
    let id_act = LpvmProc::new(
        "id_act",
        vec![TypedReg::new("q_0", act_list.clone())],
        vec![TypedReg::new("q_0", act_list.clone())],
        LpvmBody::done(vec![]),
    );

    // Constructive startup: initializes `cached = (0, (b"", b""))` and schedules `f0`
    // (`[65, 'H','D','R','0','P','A','Y']`, 8 words, cap=8, 64 bytes) on `pipe`.
    let lc_startup = LpvmProc::new(
        "_lifecycle_startup_0",
        vec![TypedReg::new("q_0", act_list.clone())],
        vec![
            TypedReg::new("st_init", state_ty.clone()),
            TypedReg::new("q_1", act_list.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(vec![])],
                outputs: vec![TypedReg::new("empty_b", bytes.clone())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("empty_b"),
                right: LpvmVal::reg("empty_b"),
                pair_out: TypedReg::new("epair", bytes_pair.clone()),
            },
            LpvmGoal::PackPair {
                left: LpvmVal::IntLit(0),
                right: LpvmVal::reg("epair"),
                pair_out: TypedReg::new("st_init", state_ty.clone()),
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(65)],
                outputs: vec![TypedReg::new("b0_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"HDR0PAY".to_vec())],
                outputs: vec![TypedReg::new("k_hdr0", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b0_0"), LpvmVal::reg("k_hdr0")],
                outputs: vec![TypedReg::new("b0_1", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b0_1")],
                outputs: vec![TypedReg::new("f0", bytes.clone())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::IntLit(0),
                right: LpvmVal::reg("f0"),
                pair_out: TypedReg::new("ev0", act_elem.clone()),
            },
            LpvmGoal::PrimOp {
                op: "pack_cons".into(),
                inputs: vec![LpvmVal::reg("ev0"), LpvmVal::reg("q_0")],
                outputs: vec![TypedReg::new("q_1", act_list.clone())],
            },
        ]),
    );

    let relay_body = LpvmBody::switch_cmp(
        vec![
            LpvmGoal::UnpackInl {
                sum_in: "st_trig_1".into(),
                out: None,
            },
            LpvmGoal::UnpackInr {
                sum_in: "pipe_in".into(),
                out: Some(TypedReg::new("pkt_0", bytes.clone())),
            },
            LpvmGoal::UnpackPair {
                pair_in: "cached_0".into(),
                left_out: TypedReg::new("step_cnt", PlainType::int()),
                right_out: TypedReg::new("old_pair", bytes_pair.clone()),
            },
            LpvmGoal::UnpackPair {
                pair_in: "old_pair".into(),
                left_out: TypedReg::new("_old_h", bytes.clone()),
                right_out: TypedReg::new("_old_t", bytes.clone()),
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("hdr_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(4), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("tail_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::IntLit(0), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("nil_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(vec![])],
                outputs: vec![TypedReg::new("k_empty", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "eq_bytes".into(),
                inputs: vec![LpvmVal::reg("nil_0"), LpvmVal::reg("k_empty")],
                outputs: vec![TypedReg::new("nil_ok", PlainType::bool_ty())],
            },
            LpvmGoal::AssertCmp {
                op: CmpOp::Eq,
                lhs: LpvmVal::reg("nil_ok"),
                rhs: LpvmVal::BoolLit(true),
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("hdr_0")),
                sum_out: TypedReg::new("out_hdr", sum_1_bytes.clone()),
            },
            // Ephemeral 4-word (32-byte) slab dropped every step.
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("e_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"TMP".to_vec())],
                outputs: vec![TypedReg::new("k_tmp", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("e_0"), LpvmVal::reg("k_tmp")],
                outputs: vec![TypedReg::new("e_1", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("e_1")],
                outputs: vec![TypedReg::new("_tmp_slab", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("step_cnt"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("next_cnt", PlainType::int())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("hdr_0"),
                right: LpvmVal::reg("tail_0"),
                pair_out: TypedReg::new("new_pair", bytes_pair),
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("next_cnt"),
                right: LpvmVal::reg("new_pair"),
                pair_out: TypedReg::new("cached_out", state_ty.clone()),
            },
        ],
        CmpOp::Lt,
        LpvmVal::reg("step_cnt"),
        LpvmVal::IntLit(2998),
        // Schedule next 8-word (64-byte) dynamic slab on `pipe`.
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "get_byte".into(),
                inputs: vec![LpvmVal::reg("hdr_0"), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("seed_ch", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("seed_ch")],
                outputs: vec![TypedReg::new("nb_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"HDR1PAY".to_vec())],
                outputs: vec![TypedReg::new("k_hdr1", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("nb_0"), LpvmVal::reg("k_hdr1")],
                outputs: vec![TypedReg::new("nb_1", buf)],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("nb_1")],
                outputs: vec![TypedReg::new("next_pkt", bytes.clone())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::IntLit(0),
                right: LpvmVal::reg("next_pkt"),
                pair_out: TypedReg::new("next_ev", act_elem),
            },
            LpvmGoal::PrimOp {
                op: "pack_cons".into(),
                inputs: vec![LpvmVal::reg("next_ev"), LpvmVal::reg("q_in")],
                outputs: vec![TypedReg::new("q_out", act_list.clone())],
            },
        ]),
        // Final tick: do not reschedule; keep cached_out and out_hdr live through post-loop print.
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "id_act".into(),
            inputs: vec![LpvmVal::reg("q_in")],
            outputs: vec![TypedReg::new("q_out", act_list.clone())],
        }]),
    );

    let step_proc = LpvmProc::new(
        "step_tag_PipelineRelay",
        vec![
            TypedReg::new("cached_0", state_ty.clone()),
            TypedReg::new("st_trig_0", sum_1_1.clone()),
            TypedReg::new("pipe_in", sum_1_bytes.clone()),
            TypedReg::new("q_in", act_list.clone()),
        ],
        vec![
            TypedReg::new("cached_out", state_ty.clone()),
            TypedReg::new("q_out", act_list.clone()),
            TypedReg::new("out_hdr", sum_1_bytes.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "st_trig_0".into(),
                tag_out: TypedReg::new("st_tag", PlainType::int()),
                sum_out: TypedReg::new("st_trig_1", sum_1_1),
            }],
            CmpOp::Ne,
            LpvmVal::reg("st_tag"),
            LpvmVal::IntLit(0),
            // Origin step: constructive startup already populated `cached_0` and `lam_actq_0`.
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "st_trig_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInl {
                    sum_in: "pipe_in".into(),
                    out: None,
                },
                LpvmGoal::Call {
                    callee: "id_state".into(),
                    inputs: vec![LpvmVal::reg("cached_0")],
                    outputs: vec![TypedReg::new("cached_out", state_ty.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_act".into(),
                    inputs: vec![LpvmVal::reg("q_in")],
                    outputs: vec![TypedReg::new("q_out", act_list)],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("out_hdr", sum_1_bytes),
                },
            ]),
            relay_body,
        ),
    );

    let lpvm = LpvmModule {
        procs: vec![id_state, id_act, lc_startup, step_proc],
    };
    verify_module(&lpvm, &[]).expect("PipelineRelay passes Stage-5 verification");

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_PipelineRelay".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "cached".into(),
            ty: state_ty,
            initial: None,
            constructed_at_startup: true,
        }],
        constructive_startups: vec![LifecycleCallSpec {
            proc_name: "_lifecycle_startup_0".into(),
            state_slot: Some(0),
            takes_state_in: false,
            produces_state_out: true,
            source_port_types: vec![],
            multi_writer_effect_types: vec![],
            effect_out_types: vec![],
            scheduled_action_indices: vec![0],
        }],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![ReactorActionSpec {
            qualified_name: "pipe".into(),
            payload_ty: bytes.clone(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        scheduled_actions: vec![ReactorActionSpec {
            qualified_name: "pipe".into(),
            payload_ty: bytes.clone(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "out_hdr".into(),
            ty: bytes,
        }],
        parallel_plan: None,
    };

    let c_src = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "PipelineRelay".into(),
                steps: 3_000,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit PipelineRelay C99");

    let expected_stdout = concat!(
        "OK: PipelineRelay completed 3000 tag step(s) through (2999, 0)\n",
        "  state cached = (2999, (b\"AHDR\", b\"1PAY\"))\n",
        "  last output out_hdr = Present(b\"AHDR\")\n",
        "  live_bufs = 0, leaked = 0\n"
    );

    let run_default = compile_and_run_c99_with_env("epoch_pos_02_default", &[("main.c", &c_src)], &[]);
    assert_eq!(run_default.exit_code, 0, "stderr: {}", run_default.stderr);
    assert_eq!(run_default.stdout, expected_stdout);
    assert!(run_default.stderr.is_empty());

    let run_traced = compile_and_run_c99_with_env(
        "epoch_pos_02_traced",
        &[("main.c", &c_src)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(run_traced.exit_code, 0, "stderr: {}", run_traced.stderr);
    assert_eq!(run_traced.stdout, expected_stdout);
    let stats = parse_epoch_trace_stats(&run_traced.stderr);
    assert_eq!(
        stats,
        EpochTraceStats {
            sweeps: 3_000,
            live_slabs: 1,
            peak_slabs: 4,
            live_words: 8,
            peak_words: 28,
            live_bytes: 64,
            peak_bytes: 224,
            total_alloc: 5_998,
            total_freed: 5_997,
        }
    );
}

#[test]
fn epoch_pos_03_and_neg_04_detach_slice_vs_uncompacted_pinning_2000_steps() {
    // `specs/014-c99-epoch-reclamation.md` POS-03 & NEG-04 Case A (`OQ-009-2`):
    // Over 2,000 steps, each tick creates a 256-word (2,048-byte) dynamic slab `big` and
    // retains a 4-word sub-slice `hdr`:
    //   - With `detach_slice`: live_words == 4, live_bytes == 32 (64x reduction; parent reclaimed).
    //   - Without `detach_slice`: live_words == 256, live_bytes == 2048 (parent pinned, zero UAF).
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let state_ty = PlainType::tensor(PlainType::int(), bytes.clone());
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let list_int = PlainType::resource("List(Int)");

    let build_header_cache = |detach: bool| -> String {
        let fill_words = LpvmProc::new(
            "fill_words",
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("rem_0", PlainType::int()),
            ],
            vec![TypedReg::new("b_out", buf.clone())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("rem_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "id_buf".into(),
                    inputs: vec![LpvmVal::reg("b_0")],
                    outputs: vec![TypedReg::new("b_out", buf.clone())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("rem_0")],
                        outputs: vec![TypedReg::new("b_1", buf.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("rem_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "fill_words".into(),
                        inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("rem_1")],
                        outputs: vec![TypedReg::new("b_out", buf.clone())],
                    },
                ]),
            ),
        );

        let id_buf = LpvmProc::new(
            "id_buf",
            vec![TypedReg::new("b_0", buf.clone())],
            vec![TypedReg::new("b_0", buf.clone())],
            LpvmBody::done(vec![]),
        );
        let id_q = LpvmProc::new(
            "id_q",
            vec![TypedReg::new("q_0", list_int.clone())],
            vec![TypedReg::new("q_0", list_int.clone())],
            LpvmBody::done(vec![]),
        );
        let id_state = LpvmProc::new(
            "id_state",
            vec![TypedReg::new("s_0", state_ty.clone())],
            vec![TypedReg::new("s_0", state_ty.clone())],
            LpvmBody::done(vec![]),
        );
        let detach_slice = LpvmProc::new(
            "detach_slice",
            vec![TypedReg::new("s_0", bytes.clone())],
            vec![TypedReg::new("out_0", bytes.clone())],
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("b_0", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("s_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("b_1")],
                    outputs: vec![TypedReg::new("out_0", bytes.clone())],
                },
            ]),
        );

        let mut ingest_goals = vec![
            LpvmGoal::UnpackInl {
                sum_in: "st_trig_1".into(),
                out: None,
            },
            LpvmGoal::UnpackInr {
                sum_in: "tick_in".into(),
                out: None,
            },
            LpvmGoal::UnpackPair {
                pair_in: "cached_0".into(),
                left_out: TypedReg::new("n_0", PlainType::int()),
                right_out: TypedReg::new("_prev", bytes.clone()),
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "fill_words".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(256)],
                outputs: vec![TypedReg::new("b_1", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_1")],
                outputs: vec![TypedReg::new("big_0", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![LpvmVal::reg("big_0"), LpvmVal::IntLit(0), LpvmVal::IntLit(4)],
                outputs: vec![TypedReg::new("hdr_0", bytes.clone())],
            },
        ];
        let stored_reg = if detach {
            ingest_goals.push(LpvmGoal::Call {
                callee: "detach_slice".into(),
                inputs: vec![LpvmVal::reg("hdr_0")],
                outputs: vec![TypedReg::new("compact_0", bytes.clone())],
            });
            "compact_0"
        } else {
            "hdr_0"
        };
        ingest_goals.push(LpvmGoal::PrimOp {
            op: "add_int".into(),
            inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
            outputs: vec![TypedReg::new("n_1", PlainType::int())],
        });
        ingest_goals.push(LpvmGoal::PackPair {
            left: LpvmVal::reg("n_1"),
            right: LpvmVal::reg(stored_reg),
            pair_out: TypedReg::new("cached_out", state_ty.clone()),
        });

        let ingest_body = LpvmBody::switch_cmp(
            ingest_goals,
            CmpOp::Lt,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(1998),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "pack_cons".into(),
                inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                outputs: vec![TypedReg::new("q_out", list_int.clone())],
            }]),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "id_q".into(),
                inputs: vec![LpvmVal::reg("q_in")],
                outputs: vec![TypedReg::new("q_out", list_int.clone())],
            }]),
        );

        let step_proc = LpvmProc::new(
            "step_tag_HeaderCache",
            vec![
                TypedReg::new("cached_0", state_ty.clone()),
                TypedReg::new("st_trig_0", sum_1_1.clone()),
                TypedReg::new("tick_in", sum_1_1.clone()),
                TypedReg::new("q_in", list_int.clone()),
            ],
            vec![
                TypedReg::new("cached_out", state_ty.clone()),
                TypedReg::new("q_out", list_int.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![LpvmGoal::InspectTag {
                    sum_in: "st_trig_0".into(),
                    tag_out: TypedReg::new("st_tag", PlainType::int()),
                    sum_out: TypedReg::new("st_trig_1", sum_1_1.clone()),
                }],
                CmpOp::Ne,
                LpvmVal::reg("st_tag"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::UnpackInr {
                        sum_in: "st_trig_1".into(),
                        out: None,
                    },
                    LpvmGoal::UnpackInl {
                        sum_in: "tick_in".into(),
                        out: None,
                    },
                    LpvmGoal::Call {
                        callee: "id_state".into(),
                        inputs: vec![LpvmVal::reg("cached_0")],
                        outputs: vec![TypedReg::new("cached_out", state_ty.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "pack_cons".into(),
                        inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                        outputs: vec![TypedReg::new("q_out", list_int.clone())],
                    },
                ]),
                ingest_body,
            ),
        );

        let lpvm = LpvmModule {
            procs: vec![id_buf, id_q, id_state, fill_words, detach_slice, step_proc],
        };
        verify_module(&lpvm, &[]).expect("HeaderCache passes Stage-5 verification");

        let harness = ReactorHarnessSpec {
            step_proc_name: "step_tag_HeaderCache".into(),
            state_slots: vec![ReactorStateSlotSpec {
                qualified_name: "cached".into(),
                ty: state_ty.clone(),
                initial: Some(CInitVal::Pair(
                    Box::new(CInitVal::Int(0)),
                    Box::new(CInitVal::Bytes(vec![])),
                )),
                constructed_at_startup: false,
            }],
            constructive_startups: vec![],
            destructive_shutdowns: vec![],
            uses_startup_trig: true,
            uses_shutdown_trig: false,
            triggered_actions: vec![ReactorActionSpec {
                qualified_name: "tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            }],
            scheduled_actions: vec![ReactorActionSpec {
                qualified_name: "tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            }],
            root_inputs: vec![],
            root_outputs: vec![],
            parallel_plan: None,
        };

        emit_c_module(
            &lpvm,
            &[],
            &CodegenOptions {
                overflow_safe: OverflowSafeSet::new(),
                entry_mode: EntryMode::ReactorSteps {
                    reactor: "HeaderCache".into(),
                    steps: 2_000,
                    harness: Box::new(harness),
                },
                ..CodegenOptions::default()
            },
        )
        .expect("emit HeaderCache C99")
    };

    let expected_stdout = concat!(
        "OK: HeaderCache completed 2000 tag step(s) through (1999, 0)\n",
        "  state cached = (1999, !bytes[256, 255, 254, 253])\n",
        "  live_bufs = 0, leaked = 0\n"
    );

    // Compacted (`detach_slice`): steady-state live_bytes == 32 (4 words), parent 2048-byte slab freed every tag.
    let c_compact = build_header_cache(true);
    let run_compact = compile_and_run_c99_with_env(
        "epoch_pos_03_compact",
        &[("main.c", &c_compact)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(run_compact.exit_code, 0, "stderr: {}", run_compact.stderr);
    assert_eq!(run_compact.stdout, expected_stdout);
    let compact_stats = parse_epoch_trace_stats(&run_compact.stderr);
    assert_eq!(
        compact_stats,
        EpochTraceStats {
            sweeps: 2_000,
            live_slabs: 1,
            peak_slabs: 3,
            live_words: 4,
            peak_words: 264,
            live_bytes: 32,
            peak_bytes: 2_112,
            total_alloc: 3_998,
            total_freed: 3_997,
        }
    );

    // Uncompacted (`NEG-04` Case A): temporally safe, identical stdout, but parent 2048-byte slab stays pinned.
    let c_pinned = build_header_cache(false);
    let run_pinned = compile_and_run_c99_with_env(
        "epoch_neg_04_pinned",
        &[("main.c", &c_pinned)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(run_pinned.exit_code, 0, "stderr: {}", run_pinned.stderr);
    assert_eq!(run_pinned.stdout, expected_stdout);
    let pinned_stats = parse_epoch_trace_stats(&run_pinned.stderr);
    assert_eq!(
        pinned_stats,
        EpochTraceStats {
            sweeps: 2_000,
            live_slabs: 1,
            peak_slabs: 2,
            live_words: 256,
            peak_words: 512,
            live_bytes: 2_048,
            peak_bytes: 4_096,
            total_alloc: 1_999,
            total_freed: 1_998,
        }
    );
}

#[test]
fn epoch_library_host_nested_sum_list_zip_compact_and_wraparound_2500_steps() {
    // Verifies `EntryMode::Library`:
    //   1. POS-04 mixed linear `Buf` + persistent `Tensor(Int, !Bytes)` over 2,500 steps.
    //   2. Generated `lam_mark_*` across `Sum(1, !Bytes)`, `Sum(!Bytes, 1)`, `Sum(!Bytes, Int)`,
    //      `List(!Bytes)` (iterative 500-node list), `Zip(!Bytes)` (iterative ZNext/ZHere chain),
    //      and `O(1)` no-op `List(Buf)` / `Zip(Buf)`.
    //   3. `lam_bytes_compact` exact-fit parent detachment + idempotency + static/empty fast paths.
    //   4. `UINT64_MAX` epoch wraparound totality (no stale mark_epoch collision).
    //   5. Zero-root stateless `lam_rt_epoch_reclaim()` and static/empty slice safety.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let st_ty = PlainType::tensor(PlainType::int(), bytes.clone());
    let sum_1_b = PlainType::sum(PlainType::unit(), bytes.clone());
    let sum_b_1 = PlainType::sum(bytes.clone(), PlainType::unit());
    let sum_b_i = PlainType::sum(bytes.clone(), PlainType::int());
    let list_b = PlainType::resource("List(!Bytes)");
    let zip_b = PlainType::resource("Zip(!Bytes)");
    let zip_buf = PlainType::resource("Zip(Buf)");

    let step_mixed = LpvmProc::new(
        "step_mixed",
        vec![
            TypedReg::new("st_0", st_ty.clone()),
            TypedReg::new("work_0", buf.clone()),
            TypedReg::new("seq_0", PlainType::int()),
        ],
        vec![TypedReg::new("st_out", st_ty.clone())],
        LpvmBody::done(vec![
            LpvmGoal::UnpackPair {
                pair_in: "st_0".into(),
                left_out: TypedReg::new("acc_0", PlainType::int()),
                right_out: TypedReg::new("_prev", bytes.clone()),
            },
            LpvmGoal::Call {
                callee: "checksum_and_free".into(),
                inputs: vec![LpvmVal::reg("work_0")],
                outputs: vec![TypedReg::new("sum_0", PlainType::int())],
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("seq_0")],
                outputs: vec![TypedReg::new("b_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"OK!".to_vec())],
                outputs: vec![TypedReg::new("k_ok", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("k_ok")],
                outputs: vec![TypedReg::new("b_1", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_1")],
                outputs: vec![TypedReg::new("next_tag", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("bt_0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "const_bytes".into(),
                inputs: vec![LpvmVal::Bytes(b"EPHEMERAL".to_vec())],
                outputs: vec![TypedReg::new("k_eph", bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("bt_0"), LpvmVal::reg("k_eph")],
                outputs: vec![TypedReg::new("bt_1", buf)],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("bt_1")],
                outputs: vec![TypedReg::new("_ephem", bytes)],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("sum_0")],
                outputs: vec![TypedReg::new("acc_1", PlainType::int())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("acc_1"),
                right: LpvmVal::reg("next_tag"),
                pair_out: TypedReg::new("st_out", st_ty),
            },
        ]),
    );

    // Type-anchor proc ensuring Library mode emits all composite `lam_mark_*` helpers.
    let anchor = LpvmProc::new(
        "touch_composites",
        vec![
            TypedReg::new("a", sum_1_b.clone()),
            TypedReg::new("b", sum_b_1.clone()),
            TypedReg::new("c", sum_b_i.clone()),
            TypedReg::new("d", list_b.clone()),
            TypedReg::new("e", zip_b.clone()),
            TypedReg::new("f", zip_buf.clone()),
        ],
        vec![
            TypedReg::new("a", sum_1_b),
            TypedReg::new("b", sum_b_1),
            TypedReg::new("c", sum_b_i),
            TypedReg::new("d", list_b),
            TypedReg::new("e", zip_b),
            TypedReg::new("f", zip_buf),
        ],
        LpvmBody::done(vec![]),
    );

    let lpvm = LpvmModule {
        procs: vec![step_mixed, anchor],
    };
    verify_module(&lpvm, &[]).expect("library module passes Stage-5 verification");

    let lib_c = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit Library C99");

    // Verify designated-initializer backwards compatibility (`lam_bytes_t` with 3 fields)
    // and full epoch reclamation protocol inside the same C99 TU.
    let host_c = format!(
        "{lib_c}\n{}",
        r#"
static lam_bytes_t make_dyn_slab(int64_t seed, int64_t extra_words) {
    lam_buf_t b = lam_alloc_buf_seed(seed);
    for (int64_t i = 0; i < extra_words; i++) {
        b = lam_append_int(b, seed + i + INT64_C(1));
    }
    return lam_freeze_buf(b);
}

int main(void) {
    /* 0. Legacy 3-field designated initializer compatibility (zero warnings, .slab == NULL). */
    static const int64_t legacy_words[2] = { 79, 75 };
    lam_bytes_t legacy_view = (lam_bytes_t){ .data = legacy_words, .offset = 0, .len = 2 };
    if (legacy_view.slab != NULL) { return 10; }

    /* 1. POS-04 loop: 2,500 steps mixing linear `Buf` and persistent `Tensor(Int, !Bytes)`. */
    lam_ty_Tensor_Int_Bytes_t st = {
        .fst = INT64_C(0),
        .snd = lam_bytes_from_static(legacy_words, INT64_C(2))
    };
    for (int64_t i = 0; i < INT64_C(2500); i++) {
        lam_buf_t work = lam_alloc_buf_seed(INT64_C(1));
        lam_rt_epoch_pin_begin();
        st = lam_p_step_mixed(st, work, i);
        lam_rt_epoch_pin_end();
        lam_rt_epoch_begin();
        lam_mark_Tensor_Int_Bytes(st);
        (void)lam_rt_epoch_reclaim();
        lam_rt_epoch_stats_t snap = lam_rt_get_epoch_stats();
        if (lam_rt_live_bufs != 0 || snap.live_slabs != 1 || snap.peak_live_slabs > 3) {
            return 11;
        }
    }
    if (st.fst != INT64_C(2500) || lam_get_byte(st.snd, 0, "host") != (INT64_C(2499) & 0xFF)) {
        return 12;
    }
    /* Stateless zero-root reclaim sweeps the surviving `st.snd` slab cleanly. */
    size_t swept_all = lam_rt_epoch_reclaim();
    lam_rt_epoch_stats_t after_pos04 = lam_rt_get_epoch_stats();
    if (swept_all != 1 || after_pos04.live_slabs != 0 || after_pos04.live_bytes != 0 ||
        after_pos04.total_slabs_alloc != UINT64_C(5000) ||
        after_pos04.total_slabs_freed != UINT64_C(5000)) {
        return 13;
    }

    /* 2. Nested Sum, iterative 500-element List(!Bytes), and Zip(!Bytes) root marking. */
    lam_ty_Sum_1_Bytes_t s1b = { .tag = INT64_C(1), .inr = make_dyn_slab(10, 2) };
    lam_ty_Sum_Bytes_1_t sb1 = { .tag = INT64_C(0), .inl = make_dyn_slab(20, 2) };
    lam_ty_Sum_Bytes_Int_t sbi_l = { .tag = INT64_C(0), .u = { .inl = make_dyn_slab(30, 2) } };
    lam_ty_Sum_Bytes_Int_t sbi_r = { .tag = INT64_C(1), .u = { .inr = INT64_C(999) } };
    lam_list_Bytes_t xs = NULL;
    for (int64_t i = 0; i < INT64_C(500); i++) {
        xs = lam_pack_cons_Bytes(make_dyn_slab(100 + i, 1), xs);
    }
    lam_list_Bytes_t ztail = lam_pack_cons_Bytes(make_dyn_slab(700, 1), NULL);
    lam_zip_Bytes_t zb = lam_pack_znext_Bytes(
        make_dyn_slab(701, 1),
        lam_pack_znext_Bytes(make_dyn_slab(702, 1), lam_pack_zhere_Bytes(ztail))
    );
    /* Linear-only Zip(Buf) marker must O(1) short-circuit without touching slabs. */
    lam_buf_t lb = lam_alloc_buf_seed(42);
    lam_list_Buf_t lbufs = lam_pack_cons_Buf(lb, NULL);
    lam_zip_Buf_t zbuf = lam_pack_zhere_Buf(lbufs);
    /* Unrooted ephemeral slab + empty slice of ephemeral slab (must NOT pin parent). */
    lam_bytes_t ephem = make_dyn_slab(9000, 15);
    lam_bytes_t empty_sub = lam_slice_bytes(ephem, 0, 0, "host");
    if (empty_sub.slab != NULL) { return 14; }

    lam_rt_epoch_begin();
    lam_mark_Sum_1_Bytes(s1b);
    lam_mark_Sum_Bytes_1(sb1);
    lam_mark_Sum_Bytes_Int(sbi_l);
    lam_mark_Sum_Bytes_Int(sbi_r);
    lam_mark_List_Bytes(xs);
    lam_mark_Zip_Bytes(zb);
    lam_mark_Zip_Buf(zbuf);
    lam_mark_Bytes(empty_sub);
    lam_mark_Bytes(legacy_view);
    size_t freed_ephem = lam_rt_epoch_reclaim();
    /* Expected live slabs: 3 (sums) + 500 (list) + 3 (zip) = 506; ephem (1) freed. */
    if (freed_ephem != 1 || lam_rt_get_epoch_stats().live_slabs != 506) {
        return 15;
    }
    /* Verify surviving payloads are intact (zero UAF / corruption). */
    if (s1b.inr.data[0] != 10 || sb1.inl.data[0] != 20 || sbi_l.u.inl.data[0] != 30) {
        return 16;
    }
    if (xs->head.data[0] != 599 || zb->u.next.head.data[0] != 701 ||
        zb->u.next.rest->u.next.head.data[0] != 702 ||
        zb->u.next.rest->u.next.rest->u.tail->head.data[0] != 700) {
        return 17;
    }
    /* Free linear list/zip nodes cleanly and sweep all dynamic slabs. */
    while (xs != NULL) { lam_list_Bytes_t nx = xs->tail; free(xs); xs = nx; }
    {
        lam_zip_Bytes_t z0 = zb;
        lam_zip_Bytes_t z1 = z0->u.next.rest;
        lam_zip_Bytes_t z2 = z1->u.next.rest;
        free(z2->u.tail);
        free(z2);
        free(z1);
        free(z0);
    }
    lam_free_buf(zbuf->u.tail->head);
    free(zbuf->u.tail);
    free(zbuf);
    if (lam_rt_epoch_reclaim() != 506 || lam_rt_get_epoch_stats().live_slabs != 0) {
        return 18;
    }

    /* 3. `lam_bytes_compact` (`OQ-009-2`): parent detachment, idempotency, static/empty fast paths. */
    lam_bytes_t big = make_dyn_slab(5000, 1023); /* 1024 words, cap=1024, 8192 bytes */
    lam_bytes_t hdr = lam_slice_bytes(big, 500, 3, "host");
    lam_rt_epoch_begin();
    lam_mark_Bytes(hdr);
    (void)lam_rt_epoch_reclaim();
    if (lam_rt_get_epoch_stats().live_slabs != 1 || lam_rt_get_epoch_stats().live_bytes != 8192) {
        return 19;
    }
    lam_bytes_t compact = lam_bytes_compact(hdr);
    if (compact.len != 3 || compact.offset != 0 || compact.slab == NULL || compact.slab == hdr.slab) {
        return 20;
    }
    if (!lam_eq_bytes(compact, hdr)) { return 21; }
    lam_rt_epoch_begin();
    lam_mark_Bytes(compact);
    size_t freed_parent = lam_rt_epoch_reclaim();
    lam_rt_epoch_stats_t after_compact = lam_rt_get_epoch_stats();
    if (freed_parent != 1 || after_compact.live_slabs != 1 ||
        after_compact.live_words != 3 || after_compact.live_bytes != 24) {
        return 22;
    }
    /* Exact-fit compaction is O(1) zero-copy idempotent. */
    uint64_t alloc_before = after_compact.total_slabs_alloc;
    lam_bytes_t compact_again = lam_bytes_compact(compact);
    if (compact_again.slab != compact.slab ||
        lam_rt_get_epoch_stats().total_slabs_alloc != alloc_before) {
        return 23;
    }
    /* Static and empty compaction are O(1) zero-copy no-ops. */
    lam_bytes_t static_c = lam_bytes_compact(legacy_view);
    lam_bytes_t empty_c = lam_bytes_compact(lam_bytes_empty());
    if (static_c.slab != NULL || empty_c.slab != NULL ||
        lam_rt_get_epoch_stats().total_slabs_alloc != alloc_before) {
        return 24;
    }
    (void)lam_rt_epoch_reclaim();

    /* 4. `UINT64_MAX` epoch wraparound totality: no stale mark_epoch == 1 collision. */
    lam_bytes_t stale = make_dyn_slab(111, 3);
    lam_bytes_t keeper = make_dyn_slab(222, 3);
    stale.slab->mark_epoch = UINT64_C(1); /* Would collide after wraparound if not cleared! */
    lam_rt_epoch_stats.current_epoch = UINT64_MAX;
    uint64_t wrapped = lam_rt_epoch_begin();
    if (wrapped != UINT64_C(1)) { return 25; }
    lam_mark_Bytes(keeper);
    size_t freed_stale = lam_rt_epoch_reclaim();
    if (freed_stale != 1 || lam_rt_get_epoch_stats().live_slabs != 1 || keeper.data[0] != 222) {
        return 26;
    }

    lam_rt_release_frozen();
    lam_rt_epoch_stats_t fin = lam_rt_get_epoch_stats();
    if (fin.live_slabs != 0 || fin.live_words != 0 || fin.live_bytes != 0 ||
        fin.total_slabs_alloc != fin.total_slabs_freed) {
        return 27;
    }
    return 0;
}
"#
    );

    let run = compile_and_run_c99("epoch_library_host_all", &[("main.c", &host_c)]);
    assert_eq!(
        run.exit_code, 0,
        "host C99 check failed with code {}, stderr: {}",
        run.exit_code, run.stderr
    );
    assert!(run.stderr.is_empty());
}

#[test]
fn epoch_qe_drop_and_replace_reclaim_dynamic_bytes_payloads() {
    // Verifies that when `CSpacingPolicy::Drop` drops a dynamic `!Bytes` event payload or
    // `CSpacingPolicy::Replace` overwrites an existing queued `!Bytes` payload in `Q_E`,
    // the evicted slabs are reclaimed at the end of that tag while surviving queued slabs stay live.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let sum_1_bytes = PlainType::sum(PlainType::unit(), bytes.clone());
    let act_elem = PlainType::tensor(PlainType::int(), bytes.clone());
    let act_list = PlainType::resource(format!("List({act_elem})"));

    let id_q = LpvmProc::new(
        "id_q",
        vec![TypedReg::new("q_0", act_list.clone())],
        vec![TypedReg::new("q_0", act_list.clone())],
        LpvmBody::done(vec![]),
    );

    // Step 0 (`startup`): schedule two events on `drop_act` (first kept, second dropped -> slab reclaimed)
    // and two events on `rep_act` (first replaced by second -> first slab reclaimed).
    // Step 1 (`(5, 0)`): receive `drop_in` (first payload "KEEP") and `rep_in` (second payload "NEW2"),
    // store `rep_in` in `out_msg`.
    let step_proc = LpvmProc::new(
        "step_tag_BytesSpacing",
        vec![
            TypedReg::new("st_trig_0", sum_1_1.clone()),
            TypedReg::new("drop_in", sum_1_bytes.clone()),
            TypedReg::new("rep_in", sum_1_bytes.clone()),
            TypedReg::new("q_drop_0", act_list.clone()),
            TypedReg::new("q_rep_0", act_list.clone()),
        ],
        vec![
            TypedReg::new("q_drop_out", act_list.clone()),
            TypedReg::new("q_rep_out", act_list.clone()),
            TypedReg::new("out_msg", sum_1_bytes.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "st_trig_0".into(),
                tag_out: TypedReg::new("st_tag", PlainType::int()),
                sum_out: TypedReg::new("st_trig_1", sum_1_1),
            }],
            CmpOp::Ne,
            LpvmVal::reg("st_tag"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "st_trig_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInl {
                    sum_in: "drop_in".into(),
                    out: None,
                },
                LpvmGoal::UnpackInl {
                    sum_in: "rep_in".into(),
                    out: None,
                },
                // drop_act first ("K1") and second ("D2", dropped) — note ActQ is reversed on enqueue!
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(75)],
                    outputs: vec![TypedReg::new("bd1", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("bd1")],
                    outputs: vec![TypedReg::new("fd1", bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(68)],
                    outputs: vec![TypedReg::new("bd2", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("bd2")],
                    outputs: vec![TypedReg::new("fd2", bytes.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::reg("fd1"),
                    pair_out: TypedReg::new("ed1", act_elem.clone()),
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::reg("fd2"),
                    pair_out: TypedReg::new("ed2", act_elem.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("ed1"), LpvmVal::reg("q_drop_0")],
                    outputs: vec![TypedReg::new("qd_1", act_list.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("ed2"), LpvmVal::reg("qd_1")],
                    outputs: vec![TypedReg::new("q_drop_out", act_list.clone())],
                },
                // rep_act first ("O" replaced) and second ("N" kept)
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(79)],
                    outputs: vec![TypedReg::new("br1", buf.clone())],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("br1")],
                    outputs: vec![TypedReg::new("fr1", bytes.clone())],
                },
                LpvmGoal::Call {
                    callee: "alloc_buf".into(),
                    inputs: vec![LpvmVal::IntLit(78)],
                    outputs: vec![TypedReg::new("br2", buf)],
                },
                LpvmGoal::Call {
                    callee: "freeze_buf".into(),
                    inputs: vec![LpvmVal::reg("br2")],
                    outputs: vec![TypedReg::new("fr2", bytes.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::reg("fr1"),
                    pair_out: TypedReg::new("er1", act_elem.clone()),
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::reg("fr2"),
                    pair_out: TypedReg::new("er2", act_elem),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("er1"), LpvmVal::reg("q_rep_0")],
                    outputs: vec![TypedReg::new("qr_1", act_list.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::reg("er2"), LpvmVal::reg("qr_1")],
                    outputs: vec![TypedReg::new("q_rep_out", act_list.clone())],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("out_msg", sum_1_bytes.clone()),
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::UnpackInl {
                    sum_in: "st_trig_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInr {
                    sum_in: "drop_in".into(),
                    out: Some(TypedReg::new("dv", bytes.clone())),
                },
                LpvmGoal::UnpackInr {
                    sum_in: "rep_in".into(),
                    out: Some(TypedReg::new("rv", bytes.clone())),
                },
                LpvmGoal::PrimOp {
                    op: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("dv"), LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("d_ch", PlainType::int())],
                },
                LpvmGoal::AssertCmp {
                    op: CmpOp::Eq,
                    lhs: LpvmVal::reg("d_ch"),
                    rhs: LpvmVal::IntLit(75), // 'K'
                },
                LpvmGoal::Call {
                    callee: "id_q".into(),
                    inputs: vec![LpvmVal::reg("q_drop_0")],
                    outputs: vec![TypedReg::new("q_drop_out", act_list.clone())],
                },
                LpvmGoal::Call {
                    callee: "id_q".into(),
                    inputs: vec![LpvmVal::reg("q_rep_0")],
                    outputs: vec![TypedReg::new("q_rep_out", act_list)],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::reg("rv")),
                    sum_out: TypedReg::new("out_msg", sum_1_bytes),
                },
            ]),
        ),
    );

    let lpvm = LpvmModule {
        procs: vec![id_q, step_proc],
    };
    verify_module(&lpvm, &[]).expect("BytesSpacing passes Stage-5 verification");

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_BytesSpacing".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![
            ReactorActionSpec {
                qualified_name: "drop_act".into(),
                payload_ty: bytes.clone(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Drop,
            },
            ReactorActionSpec {
                qualified_name: "rep_act".into(),
                payload_ty: bytes.clone(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Replace,
            },
        ],
        scheduled_actions: vec![
            ReactorActionSpec {
                qualified_name: "drop_act".into(),
                payload_ty: bytes.clone(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Drop,
            },
            ReactorActionSpec {
                qualified_name: "rep_act".into(),
                payload_ty: bytes.clone(),
                min_delay: 5,
                min_spacing: 10,
                policy: CSpacingPolicy::Replace,
            },
        ],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "out_msg".into(),
            ty: bytes,
        }],
        parallel_plan: None,
    };

    let c_src = emit_c_module(
        &lpvm,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "BytesSpacing".into(),
                steps: 10,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit BytesSpacing C99");

    let run = compile_and_run_c99_with_env(
        "epoch_qe_drop_replace",
        &[("main.c", &c_src)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eq!(
        run.stdout,
        concat!(
            "OK: BytesSpacing completed 2 tag step(s) through (5, 0)\n",
            "  last output out_msg = Present(b\"N\")\n",
            "  live_bufs = 0, leaked = 0\n"
        )
    );
    let stats = parse_epoch_trace_stats(&run.stderr);
    // 4 slabs allocated on step 0; 2 evicted by Drop/Replace on step 0; 1 (`dv`) freed on step 1;
    // 1 (`rv` in `lam_last_out_0`) retained until final teardown.
    assert_eq!(stats.sweeps, 2);
    assert_eq!(stats.total_alloc, 4);
    assert_eq!(stats.total_freed, 3);
    assert_eq!(stats.live_slabs, 1);
}

#[test]
fn epoch_neg_02_uninitialized_composite_and_oob_lifecycle_indices_rejected() {
    // `specs/014-c99-epoch-reclamation.md` NEG-02:
    //   A. Non-startup `Tensor(!Bytes, !Bytes)` state with `initial: None` -> E-CODEGEN-UNSUPPORTED.
    //   B. Out-of-bounds `LifecycleCallSpec::state_slot`, `scheduled_action_indices`, and
    //      `effect_out_types` root output index -> E-CODEGEN-UNSUPPORTED.
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let pair_bb = PlainType::tensor(bytes.clone(), bytes);

    let step_a = LpvmProc::new(
        "step_tag_BadState",
        vec![TypedReg::new("s_0", pair_bb.clone())],
        vec![TypedReg::new("s_0", pair_bb.clone())],
        LpvmBody::done(vec![]),
    );
    let mod_a = LpvmModule {
        procs: vec![step_a],
    };
    let harness_a = ReactorHarnessSpec {
        step_proc_name: "step_tag_BadState".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "BadState.cached".into(),
            ty: pair_bb,
            initial: None,
            constructed_at_startup: false,
        }],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: false,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![],
        parallel_plan: None,
    };
    let err_a = emit_c_module(
        &mod_a,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "BadState".into(),
                steps: 1,
                harness: Box::new(harness_a),
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert!(err_a.iter().any(|d| d.code == E_CODEGEN_UNSUPPORTED));

    // Case B: OOB lifecycle indices (`state_slot: Some(3)`, `scheduled_action_indices: vec![2]`,
    // `effect_out_types: vec![(Int, Some(4))]`).
    let lc_proc = LpvmProc::new("_lifecycle_startup_bad", vec![], vec![], LpvmBody::done(vec![]));
    let step_b = LpvmProc::new(
        "step_tag_BadLifecycle",
        vec![TypedReg::new("s_0", PlainType::int())],
        vec![TypedReg::new("s_0", PlainType::int())],
        LpvmBody::done(vec![]),
    );
    let mod_b = LpvmModule {
        procs: vec![lc_proc, step_b],
    };
    let harness_b = ReactorHarnessSpec {
        step_proc_name: "step_tag_BadLifecycle".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "BadLifecycle.x".into(),
            ty: PlainType::int(),
            initial: Some(CInitVal::Int(0)),
            constructed_at_startup: false,
        }],
        constructive_startups: vec![LifecycleCallSpec {
            proc_name: "_lifecycle_startup_bad".into(),
            state_slot: Some(3),
            takes_state_in: false,
            produces_state_out: false,
            source_port_types: vec![],
            multi_writer_effect_types: vec![],
            effect_out_types: vec![(PlainType::int(), Some(4))],
            scheduled_action_indices: vec![2],
        }],
        destructive_shutdowns: vec![],
        uses_startup_trig: false,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![],
        parallel_plan: None,
    };
    let err_b = emit_c_module(
        &mod_b,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "BadLifecycle".into(),
                steps: 1,
                harness: Box::new(harness_b),
            },
            ..CodegenOptions::default()
        },
    )
    .unwrap_err();
    assert!(
        err_b.len() >= 3 && err_b.iter().all(|d| d.code == E_CODEGEN_UNSUPPORTED),
        "expected >= 3 E-CODEGEN-UNSUPPORTED diagnostics for OOB indices, got: {err_b:?}"
    );
}

#[test]
fn epoch_neg_03_reentrant_reclaim_in_extern_callback_and_library_traps() {
    // `specs/014-c99-epoch-reclamation.md` NEG-03:
    //   1. Foreign `lam_ext_emit_metric` calling `lam_rt_epoch_reclaim()` while `step_tag_StreamWorker`
    //      is active (`lam_rt_step_depth == 1`) deterministically aborts with
    //      `LAMINAR RUNTIME TRAP [epoch_reentrant]` and exit code 1.
    //   2. Calling `lam_rt_epoch_begin()` or `lam_rt_mark_bytes()` inside `lam_rt_epoch_pin_begin()`
    //      in `EntryMode::Library` also triggers `LAMINAR RUNTIME TRAP [epoch_reentrant]`.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let sp = Span::point("stream_worker.lam", 1, 1);

    let ext_emit = CodegenExtern {
        name: "emit_metric".into(),
        inputs: vec![bytes.clone()],
        outputs: vec![PlainType::int()],
        span: sp,
    };

    let step_proc = LpvmProc::new(
        "step_tag_StreamWorker",
        vec![TypedReg::new("cnt_0", PlainType::int())],
        vec![TypedReg::new("cnt_1", PlainType::int())],
        LpvmBody::done(vec![
            LpvmGoal::Call {
                callee: "alloc_buf".into(),
                inputs: vec![LpvmVal::reg("cnt_0")],
                outputs: vec![TypedReg::new("b_0", buf)],
            },
            LpvmGoal::Call {
                callee: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("frame_0", bytes)],
            },
            LpvmGoal::PrimOp {
                op: "emit_metric".into(),
                inputs: vec![LpvmVal::reg("frame_0")],
                outputs: vec![TypedReg::new("cnt_1", PlainType::int())],
            },
        ]),
    );

    let lpvm = LpvmModule {
        procs: vec![step_proc],
    };
    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_StreamWorker".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "cnt".into(),
            ty: PlainType::int(),
            initial: Some(CInitVal::Int(1)),
            constructed_at_startup: false,
        }],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: false,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![],
        parallel_plan: None,
    };

    let reactor_c = emit_c_module(
        &lpvm,
        std::slice::from_ref(&ext_emit),
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ReactorSteps {
                reactor: "StreamWorker".into(),
                steps: 5,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit StreamWorker C99");

    // Append buggy callback in the same translation unit so it shares `lam_rt_step_depth`.
    let buggy_tu = format!(
        "{reactor_c}\nint64_t lam_ext_emit_metric(lam_bytes_t frame) {{\n    int64_t n = frame.len;\n    (void)lam_rt_epoch_reclaim();\n    return n;\n}}\n"
    );
    let run_reactor = compile_and_run_c99("epoch_neg_03_reactor", &[("main.c", &buggy_tu)]);
    assert_eq!(run_reactor.exit_code, 1);
    assert!(
        run_reactor
            .stderr
            .contains("LAMINAR RUNTIME TRAP [epoch_reentrant]: `lam_rt_epoch_reclaim` called while a reactor step is active (depth=1)"),
        "unexpected stderr: {}",
        run_reactor.stderr
    );

    // Also test `lam_rt_epoch_begin` and `lam_rt_mark_bytes` re-entrancy traps under `Library`.
    let lib_c = emit_c_module(
        &lpvm,
        &[ext_emit],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit StreamWorker library");

    let begin_trap_c = format!(
        "{lib_c}\n{}",
        r#"
int64_t lam_ext_emit_metric(lam_bytes_t frame) { return frame.len; }
int main(void) {
    lam_rt_epoch_pin_begin();
    (void)lam_rt_epoch_begin();
    lam_rt_epoch_pin_end();
    return 0;
}
"#
    );
    let run_begin = compile_and_run_c99("epoch_neg_03_begin_trap", &[("main.c", &begin_trap_c)]);
    assert_eq!(run_begin.exit_code, 1);
    assert!(run_begin.stderr.contains("LAMINAR RUNTIME TRAP [epoch_reentrant]"));

    let mark_trap_c = format!(
        "{lib_c}\n{}",
        r#"
int64_t lam_ext_emit_metric(lam_bytes_t frame) { return frame.len; }
int main(void) {
    lam_rt_epoch_pin_begin();
    lam_rt_mark_bytes(lam_bytes_empty());
    lam_rt_epoch_pin_end();
    return 0;
}
"#
    );
    let run_mark = compile_and_run_c99("epoch_neg_03_mark_trap", &[("main.c", &mark_trap_c)]);
    assert_eq!(run_mark.exit_code, 1);
    assert!(run_mark.stderr.contains("LAMINAR RUNTIME TRAP [epoch_reentrant]"));
}

#[test]
fn spec_016_pos_01_wrapping_i64_edge_cases_and_hash_mixer_zero_checked_helpers() {
    // `specs/016-wrapping-compact-tco.md` §1 & POS-01:
    // - Both `PrimOp` and non-shadowed `Call` dispatch for `wrapping_{add,sub,mul}_i64`.
    // - `CodegenExtern` declarations for built-ins emit zero `extern` prototypes.
    // - Unconditional branch-free `uint64_t` lowering even with EMPTY `OverflowSafeSet`,
    //   while standard `add_int` in a sibling proc still uses `lam_add_i64_checked`.
    // - Boundary identities (`INT64_MAX + 1`, `INT64_MIN - 1`, `INT64_MIN * -1`, `0 - INT64_MIN`,
    //   `2^62 * 2`) and FNV-1a hash mixer kernel verified bit-for-bit under
    //   `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2`.
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let sp = Span::point("wrapping_hash_kernel.lam", 1, 1);

    let externs = vec![
        CodegenExtern {
            name: "wrapping_add_i64".into(),
            inputs: vec![PlainType::int(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: sp.clone(),
        },
        CodegenExtern {
            name: "wrapping_sub_i64".into(),
            inputs: vec![PlainType::int(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: sp.clone(),
        },
        CodegenExtern {
            name: "wrapping_mul_i64".into(),
            inputs: vec![PlainType::int(), PlainType::int()],
            outputs: vec![PlainType::int()],
            span: sp,
        },
    ];

    // Direct `Call` + `PrimOp` boundary wrapper procs.
    let w_add = LpvmProc::new(
        "w_add",
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "wrapping_add_i64".into(),
            inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );
    let w_sub = LpvmProc::new(
        "w_sub",
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "wrapping_sub_i64".into(),
            inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );
    let w_mul = LpvmProc::new(
        "w_mul",
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "wrapping_mul_i64".into(),
            inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );

    // Literal `INT64_MIN` / `INT64_MAX` boundary folding kernel.
    let wrap_max_plus_one = LpvmProc::new(
        "wrap_max_plus_one",
        vec![],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "wrapping_add_i64".into(),
            inputs: vec![LpvmVal::IntLit(i64::MAX), LpvmVal::IntLit(1)],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );

    // Spec 016 POS-01 `mix_loop` + `hash_bytes`.
    let mix_loop = LpvmProc::new(
        "mix_loop",
        vec![
            TypedReg::new("pkt_0", bytes.clone()),
            TypedReg::new("idx_0", PlainType::int()),
            TypedReg::new("acc_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("pkt_0")],
                outputs: vec![TypedReg::new("n_0", PlainType::int())],
            }],
            CmpOp::Ge,
            LpvmVal::reg("idx_0"),
            LpvmVal::reg("n_0"),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("acc_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "get_byte".into(),
                    inputs: vec![LpvmVal::reg("pkt_0"), LpvmVal::reg("idx_0")],
                    outputs: vec![TypedReg::new("byte_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "wrapping_add_i64".into(),
                    inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::reg("byte_0")],
                    outputs: vec![TypedReg::new("s1_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "wrapping_mul_i64".into(),
                    inputs: vec![LpvmVal::reg("s1_0"), LpvmVal::IntLit(1_099_511_628_211)],
                    outputs: vec![TypedReg::new("s2_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "wrapping_sub_i64".into(),
                    inputs: vec![LpvmVal::reg("s2_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("s3_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("idx_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("idx_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "mix_loop".into(),
                    inputs: vec![
                        LpvmVal::reg("pkt_0"),
                        LpvmVal::reg("idx_1"),
                        LpvmVal::reg("s3_0"),
                    ],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    let hash_bytes = LpvmProc::new(
        "hash_bytes",
        vec![TypedReg::new("pkt_0", bytes)],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::Call {
            callee: "mix_loop".into(),
            inputs: vec![
                LpvmVal::reg("pkt_0"),
                LpvmVal::IntLit(0),
                LpvmVal::IntLit(-3_750_763_034_362_895_579),
            ],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );

    // Sibling checked add_int (unproven) to verify wrapping ops never leak into `is_arith_op`.
    let checked_add = LpvmProc::new(
        "checked_add",
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "add_int".into(),
            inputs: vec![LpvmVal::reg("a_0"), LpvmVal::reg("b_0")],
            outputs: vec![TypedReg::new("out_0", PlainType::int())],
        }]),
    );

    let module = LpvmModule {
        procs: vec![
            w_add,
            w_sub,
            w_mul,
            wrap_max_plus_one,
            mix_loop,
            hash_bytes,
            checked_add,
        ],
    };

    // Only `idx_0 + 1` in `mix_loop` is marked safe; wrapping ops MUST NOT require OverflowSafeSet!
    let mut safe = OverflowSafeSet::new();
    safe.insert(("mix_loop".to_string(), vec![false], 4));

    let lib_c = emit_c_module(
        &module,
        &externs,
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit wrapping_i64 C99 library");

    // Built-ins must NOT emit foreign `extern` prototypes.
    assert!(!lib_c.contains("lam_ext_wrapping_add_i64"));
    assert!(!lib_c.contains("lam_ext_wrapping_sub_i64"));
    assert!(!lib_c.contains("lam_ext_wrapping_mul_i64"));

    // Verify `w_add`, `w_sub`, `w_mul`, and `mix_loop` contain ZERO checked overflow helper calls.
    let w_add_idx = lib_c
        .find("int64_t lam_p_w_add(int64_t r_a_0, int64_t r_b_0) {")
        .unwrap();
    let checked_idx = lib_c
        .find("int64_t lam_p_checked_add(int64_t r_a_0, int64_t r_b_0) {")
        .unwrap();
    let wrapping_region = &lib_c[w_add_idx..checked_idx];
    assert!(!wrapping_region.contains("lam_add_i64_checked"));
    assert!(!wrapping_region.contains("lam_sub_i64_checked"));
    assert!(!wrapping_region.contains("lam_mul_i64_checked"));
    assert!(wrapping_region.contains("(int64_t)((uint64_t)(r_a_0) + (uint64_t)(r_b_0))"));
    assert!(wrapping_region.contains("(int64_t)((uint64_t)(r_a_0) - (uint64_t)(r_b_0))"));
    assert!(wrapping_region.contains("(int64_t)((uint64_t)(r_a_0) * (uint64_t)(r_b_0))"));
    // Meanwhile `checked_add` still emits `lam_add_i64_checked`.
    assert!(lib_c[checked_idx..].contains("lam_add_i64_checked"));

    // Compute exact reference FNV-style hash in Rust.
    let rust_hash = |data: &[u8]| -> i64 {
        let mut acc: i64 = -3_750_763_034_362_895_579;
        for &b in data {
            let s1 = acc.wrapping_add(i64::from(b));
            let s2 = s1.wrapping_mul(1_099_511_628_211);
            acc = s2.wrapping_sub(1);
        }
        acc
    };
    let expected_lam = rust_hash(b"LAM");
    let expected_long = rust_hash(b"Laminar-Horizon-6-Wrapping-Hash!");

    let host_c = format!(
        r#"{lib_c}
int main(void) {{
    if (lam_p_w_add(INT64_MAX, INT64_C(1)) != INT64_MIN) {{ return 10; }}
    if (lam_p_w_add(INT64_MIN, INT64_C(-1)) != INT64_MAX) {{ return 11; }}
    if (lam_p_w_sub(INT64_MIN, INT64_C(1)) != INT64_MAX) {{ return 12; }}
    if (lam_p_w_sub(INT64_C(0), INT64_MIN) != INT64_MIN) {{ return 13; }}
    if (lam_p_w_mul(INT64_MIN, INT64_C(-1)) != INT64_MIN) {{ return 14; }}
    if (lam_p_w_mul(INT64_C(4611686018427387904), INT64_C(2)) != INT64_MIN) {{ return 15; }}
    if (lam_p_wrap_max_plus_one() != INT64_MIN) {{ return 16; }}

    static const int64_t k_lam[3] = {{ 76, 65, 77 }};
    if (lam_p_hash_bytes(lam_bytes_from_static(k_lam, 3)) != INT64_C({expected_lam})) {{
        return 17;
    }}
    static const int64_t k_long[32] = {{
        76, 97, 109, 105, 110, 97, 114, 45,
        72, 111, 114, 105, 122, 111, 110, 45,
        54, 45, 87, 114, 97, 112, 112, 105,
        110, 103, 45, 72, 97, 115, 104, 33
    }};
    if (lam_p_hash_bytes(lam_bytes_from_static(k_long, 32)) != INT64_C({expected_long})) {{
        return 18;
    }}
    return 0;
}}
"#
    );
    let run = compile_and_run_c99("spec016_pos01_wrapping", &[("main.c", &host_c)]);
    assert_eq!(
        run.exit_code, 0,
        "wrapping_i64 C99 check failed with code {}, stderr: {}",
        run.exit_code, run.stderr
    );
    assert!(run.stderr.is_empty());
}

#[test]
fn spec_016_pos_02_compact_bytes_lowering_and_2000_step_bounded_slab_reclamation() {
    // `specs/016-wrapping-compact-tco.md` §2 & POS-02 (`CompactHeaderCache`):
    // - Direct lowering of `compact_bytes` (both `PrimOp` and `Call`) to `lam_bytes_compact`,
    //   with zero `extern` prototype emitted when declared in `CodegenExtern`.
    // - 2,000-step superdense reactor allocating a 1024-word (8192-byte) dynamic slab each tag,
    //   slicing a 2-word (16-byte) header, calling `compact_bytes`, and storing `(n, compact)`
    //   in persistent state: proves old 8192-byte slabs are reclaimed every tag so `live_slabs == 1`,
    //   `live_words == 2`, `live_bytes == 16`, `peak_slabs <= 3`, `peak_bytes <= 8224`.
    let buf = PlainType::resource("Buf");
    let bytes = PlainType::shared(PlainType::resource("Bytes"));
    let st_ty = PlainType::tensor(PlainType::int(), bytes.clone());
    let sum_1_1 = PlainType::sum(PlainType::unit(), PlainType::unit());
    let act_list = PlainType::resource("List(Int)");
    let sp = Span::point("compact_header_cache.lam", 1, 1);

    let externs = vec![CodegenExtern {
        name: "compact_bytes".into(),
        inputs: vec![bytes.clone()],
        outputs: vec![bytes.clone()],
        span: sp,
    }];

    // Self-TCO helper `fill_words(b_0, rem_0 ; b_out)` appending `rem_0` words to `b_0`.
    let fill_words = LpvmProc::new(
        "fill_words",
        vec![
            TypedReg::new("b_0", buf.clone()),
            TypedReg::new("rem_0", PlainType::int()),
        ],
        vec![TypedReg::new("b_out", buf.clone())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("rem_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "id_buf".into(),
                inputs: vec![LpvmVal::reg("b_0")],
                outputs: vec![TypedReg::new("b_out", buf.clone())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "append_int".into(),
                    inputs: vec![LpvmVal::reg("b_0"), LpvmVal::reg("rem_0")],
                    outputs: vec![TypedReg::new("b_1", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("rem_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "fill_words".into(),
                    inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("rem_1")],
                    outputs: vec![TypedReg::new("b_out", buf.clone())],
                },
            ]),
        ),
    );
    let id_buf = LpvmProc::new(
        "id_buf",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_0", buf.clone())],
        LpvmBody::done(vec![]),
    );
    let id_q = LpvmProc::new(
        "id_q",
        vec![TypedReg::new("q_0", act_list.clone())],
        vec![TypedReg::new("q_0", act_list.clone())],
        LpvmBody::done(vec![]),
    );

    // Extra proc exercising `PrimOp("compact_bytes")` on immediate literal `b"LAM\x01"`.
    let compact_lit = LpvmProc::new(
        "compact_lit",
        vec![],
        vec![TypedReg::new("out_0", bytes.clone())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "compact_bytes".into(),
            inputs: vec![LpvmVal::bytes(b"LAM\x01".to_vec())],
            outputs: vec![TypedReg::new("out_0", bytes.clone())],
        }]),
    );

    // Reactor step proc for 2,000-step CompactHeaderCache (1 startup + 1,999 ticks).
    let step_proc = LpvmProc::new(
        "step_tag_CompactHeaderCache",
        vec![
            TypedReg::new("st_0", st_ty.clone()),
            TypedReg::new("startup_in", sum_1_1.clone()),
            TypedReg::new("tick_in", sum_1_1.clone()),
            TypedReg::new("q_tick_0", act_list.clone()),
        ],
        vec![
            TypedReg::new("st_out", st_ty.clone()),
            TypedReg::new("q_tick_out", act_list.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::InspectTag {
                sum_in: "startup_in".into(),
                tag_out: TypedReg::new("st_tag", PlainType::int()),
                sum_out: TypedReg::new("startup_1", sum_1_1.clone()),
            }],
            CmpOp::Ne,
            LpvmVal::reg("st_tag"),
            LpvmVal::IntLit(0),
            // Step 0 (`startup`): schedule tick, keep initial `(0, b"")`.
            LpvmBody::done(vec![
                LpvmGoal::UnpackInr {
                    sum_in: "startup_1".into(),
                    out: None,
                },
                LpvmGoal::UnpackInl {
                    sum_in: "tick_in".into(),
                    out: None,
                },
                LpvmGoal::UnpackPair {
                    pair_in: "st_0".into(),
                    left_out: TypedReg::new("n_init", PlainType::int()),
                    right_out: TypedReg::new("_b_init", bytes.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "const_bytes".into(),
                    inputs: vec![LpvmVal::bytes(Vec::new())],
                    outputs: vec![TypedReg::new("empty_b", bytes.clone())],
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::reg("n_init"),
                    right: LpvmVal::reg("empty_b"),
                    pair_out: TypedReg::new("st_out", st_ty.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_tick_0")],
                    outputs: vec![TypedReg::new("q_tick_out", act_list.clone())],
                },
            ]),
            // Tick steps: build 1024-word slab, slice 2 words, compact via `compact_bytes`.
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::UnpackInl {
                        sum_in: "startup_1".into(),
                        out: None,
                    },
                    LpvmGoal::UnpackInr {
                        sum_in: "tick_in".into(),
                        out: None,
                    },
                    LpvmGoal::UnpackPair {
                        pair_in: "st_0".into(),
                        left_out: TypedReg::new("n_0", PlainType::int()),
                        right_out: TypedReg::new("_prev", bytes.clone()),
                    },
                    LpvmGoal::Call {
                        callee: "alloc_buf".into(),
                        inputs: vec![],
                        outputs: vec![TypedReg::new("b_0", buf.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "fill_words".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(1024)],
                        outputs: vec![TypedReg::new("b_full", buf)],
                    },
                    LpvmGoal::Call {
                        callee: "freeze_buf".into(),
                        inputs: vec![LpvmVal::reg("b_full")],
                        outputs: vec![TypedReg::new("big_0", bytes.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "slice_bytes".into(),
                        inputs: vec![LpvmVal::reg("big_0"), LpvmVal::IntLit(0), LpvmVal::IntLit(2)],
                        outputs: vec![TypedReg::new("hdr_0", bytes.clone())],
                    },
                    LpvmGoal::Call {
                        callee: "compact_bytes".into(),
                        inputs: vec![LpvmVal::reg("hdr_0")],
                        outputs: vec![TypedReg::new("compact_0", bytes.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::PackPair {
                        left: LpvmVal::reg("n_1"),
                        right: LpvmVal::reg("compact_0"),
                        pair_out: TypedReg::new("st_out", st_ty.clone()),
                    },
                ],
                CmpOp::Lt,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(1998),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_tick_0")],
                    outputs: vec![TypedReg::new("q_tick_out", act_list.clone())],
                }]),
                LpvmBody::done(vec![LpvmGoal::Call {
                    callee: "id_q".into(),
                    inputs: vec![LpvmVal::reg("q_tick_0")],
                    outputs: vec![TypedReg::new("q_tick_out", act_list)],
                }]),
            ),
        ),
    );

    let module = LpvmModule {
        procs: vec![id_buf, id_q, fill_words, compact_lit, step_proc],
    };

    let harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_CompactHeaderCache".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "cached".into(),
            ty: st_ty,
            initial: Some(CInitVal::Pair(
                Box::new(CInitVal::Int(0)),
                Box::new(CInitVal::Bytes(Vec::new())),
            )),
            constructed_at_startup: false,
        }],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![ReactorActionSpec {
            qualified_name: "tick".into(),
            payload_ty: PlainType::unit(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        scheduled_actions: vec![ReactorActionSpec {
            qualified_name: "tick".into(),
            payload_ty: PlainType::unit(),
            min_delay: 1,
            min_spacing: 0,
            policy: CSpacingPolicy::Defer,
        }],
        root_inputs: vec![],
        root_outputs: vec![],
        parallel_plan: None,
    };

    let mut safe = OverflowSafeSet::new();
    safe.insert(("fill_words".to_string(), vec![false], 1));
    safe.insert(("step_tag_CompactHeaderCache".to_string(), vec![false], 8));

    let c_src = emit_c_module(
        &module,
        &externs,
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::ReactorSteps {
                reactor: "CompactHeaderCache".into(),
                steps: 2000,
                harness: Box::new(harness),
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit CompactHeaderCache C99");

    assert!(!c_src.contains("lam_ext_compact_bytes"));
    assert!(
        c_src.contains("lam_bytes_t r_compact_0 = lam_bytes_compact(r_hdr_0);"),
        "expected direct lam_bytes_compact lowering"
    );

    // 1. Default run: clean stdout and empty stderr.
    let default_run = compile_and_run_c99("spec016_pos02_compact_default", &[("main.c", &c_src)]);
    assert_eq!(default_run.exit_code, 0, "stderr: {}", default_run.stderr);
    assert!(default_run.stderr.is_empty());
    assert_eq!(
        default_run.stdout,
        concat!(
            "OK: CompactHeaderCache completed 2000 tag step(s) through (1999, 0)\n",
            "  state cached = (1999, !bytes[1024, 1023])\n",
            "  live_bufs = 0, leaked = 0\n"
        )
    );

    // 2. Traced run (`LAMINAR_TRACE_EPOCHS=1`): exact 16-byte steady-state retention.
    let traced_run = compile_and_run_c99_with_env(
        "spec016_pos02_compact_traced",
        &[("main.c", &c_src)],
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(traced_run.exit_code, 0, "stderr: {}", traced_run.stderr);
    assert_eq!(traced_run.stdout, default_run.stdout);
    let stats = parse_epoch_trace_stats(&traced_run.stderr);
    assert_eq!(stats.sweeps, 2000);
    assert_eq!(stats.live_slabs, 1);
    assert_eq!(stats.live_words, 2);
    assert_eq!(stats.live_bytes, 16);
    assert!(
        stats.peak_slabs <= 3,
        "expected bounded peak_slabs <= 3, got {}",
        stats.peak_slabs
    );
    assert!(
        stats.peak_bytes <= 8224,
        "expected bounded peak_bytes <= 8224, got {}",
        stats.peak_bytes
    );
    assert_eq!(stats.total_alloc, 3998);
    assert_eq!(stats.total_freed, 3997);
}

#[test]
fn spec_016_pos_03_mutual_tco_3node_scc_300k_hops_and_linear_buf_ping_pong() {
    // `specs/016-wrapping-compact-tco.md` §3 & POS-03 (`mutual_tco_fsm.lam`):
    // - SCC 0 (`|C| = 3`, `n_out = 1`): `state_a -> state_b -> state_c -> state_a` with
    //   `wrapping_add_i64` + `sub_int`, executing 300,000 mutual hops in O(1) C stack depth.
    // - SCC 1 (`|C| = 2`, `n_out = 2`): linear `Buf`-threading `ping_buf <-> pong_buf` with
    //   shared `lam_tco_ret_1_t`, differential parity against `laminar-lpvm`, and 100,000-hop
    //   O(1) C stack run with zero refcounting (`live_bufs = 1, frozen_bufs = 0, freed_bufs = 0`).
    let buf = PlainType::resource("Buf");

    let make_fsm_state = |name: &str, next: &str, delta: i64| -> LpvmProc {
        LpvmProc::new(
            name,
            vec![
                TypedReg::new("n_0", PlainType::int()),
                TypedReg::new("acc_0", PlainType::int()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("acc_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "wrapping_add_i64".into(),
                        inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(delta)],
                        outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: next.into(),
                        inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("acc_1")],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
            ),
        )
    };

    let state_a = make_fsm_state("state_a", "state_b", 3);
    let state_b = make_fsm_state("state_b", "state_c", 5);
    let state_c = make_fsm_state("state_c", "state_a", 7);

    let id_buf = LpvmProc::new(
        "id_buf",
        vec![TypedReg::new("b_0", buf.clone())],
        vec![TypedReg::new("b_0", buf.clone())],
        LpvmBody::done(vec![]),
    );

    let make_ping_pong = |name: &str, next: &str, base_ret: i64, item: i64| -> LpvmProc {
        LpvmProc::new(
            name,
            vec![
                TypedReg::new("b_0", buf.clone()),
                TypedReg::new("n_0", PlainType::int()),
            ],
            vec![
                TypedReg::new("out_0", PlainType::int()),
                TypedReg::new("b_out", buf.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "const_int".into(),
                        inputs: vec![LpvmVal::IntLit(base_ret)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "id_buf".into(),
                        inputs: vec![LpvmVal::reg("b_0")],
                        outputs: vec![TypedReg::new("b_out", buf.clone())],
                    },
                ]),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b_0"), LpvmVal::IntLit(item)],
                        outputs: vec![TypedReg::new("b_1", buf.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: next.into(),
                        inputs: vec![LpvmVal::reg("b_1"), LpvmVal::reg("n_1")],
                        outputs: vec![
                            TypedReg::new("out_0", PlainType::int()),
                            TypedReg::new("b_out", buf.clone()),
                        ],
                    },
                ]),
            ),
        )
    };

    let ping_buf = make_ping_pong("ping_buf", "pong_buf", 0, 1);
    let pong_buf = make_ping_pong("pong_buf", "ping_buf", 1, 2);

    // 1. Combined module with both SCC 0 (3-node FSM) and SCC 1 (2-node linear Buf ping-pong).
    let combined_mod = LpvmModule {
        procs: vec![
            state_a,
            state_b,
            state_c,
            id_buf.clone(),
            ping_buf.clone(),
            pong_buf.clone(),
        ],
    };

    let mut safe = OverflowSafeSet::new();
    safe.insert(("state_a".to_string(), vec![false], 0));
    safe.insert(("state_b".to_string(), vec![false], 0));
    safe.insert(("state_c".to_string(), vec![false], 0));
    safe.insert(("ping_buf".to_string(), vec![false], 1));
    safe.insert(("pong_buf".to_string(), vec![false], 1));

    let fsm_c = emit_c_module(
        &combined_mod,
        &[],
        &CodegenOptions {
            overflow_safe: safe.clone(),
            entry_mode: EntryMode::ProcEntry {
                entry: "state_a".into(),
                args: vec![CInitVal::Int(300_000), CInitVal::Int(0)],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit POS-03 combined mutual-TCO C99");

    // Verify exact Spec 016 §3.3 symbol generation for both SCCs.
    assert!(fsm_c.contains("typedef enum {\n    LAM_TCO_0_state_a = 0,\n    LAM_TCO_0_state_b = 1,\n    LAM_TCO_0_state_c = 2\n} lam_tco_tag_0_t;"));
    assert!(fsm_c.contains("} lam_tco_frame_0_t;"));
    assert!(fsm_c.contains("static int64_t lam_tco_run_0(lam_tco_tag_0_t _tag, lam_tco_frame_0_t *_frame)"));
    assert!(fsm_c.contains("typedef enum {\n    LAM_TCO_1_ping_buf = 0,\n    LAM_TCO_1_pong_buf = 1\n} lam_tco_tag_1_t;"));
    assert!(fsm_c.contains("} lam_tco_ret_1_t;"));
    assert!(fsm_c.contains("static lam_tco_ret_1_t lam_tco_run_1(lam_tco_tag_1_t _tag, lam_tco_frame_1_t *_frame)"));

    // 300,000 mutual hops = 100,000 * (3 + 5 + 7) = 1,500,000 in O(1) C stack!
    let fsm_run = compile_and_run_c99("spec016_pos03_300k_fsm", &[("main.c", &fsm_c)]);
    assert_eq!(fsm_run.exit_code, 0, "stderr: {}", fsm_run.stderr);
    assert!(fsm_run.stderr.is_empty());
    assert_eq!(
        fsm_run.stdout,
        "OK: state_a\n  outputs = [1500000]\n  live_bufs = 0, frozen_bufs = 0, freed_bufs = 0\n"
    );

    // 2. Differential parity of linear `Buf` ping-pong against `laminar-lpvm` (`verify_module` + `eval_proc`).
    let buf_mod = LpvmModule {
        procs: vec![id_buf, ping_buf, pong_buf],
    };
    assert_differential_proc_entry(
        "spec016_pos03_ping_pong_oracle",
        &buf_mod,
        "ping_buf",
        vec![CInitVal::Buf(vec![9]), CInitVal::Int(7)],
        safe.clone(),
    );

    // 3. Deep 100,000-hop linear `Buf` ping-pong in O(1) C stack (check len + checksum via wrapper).
    let deep_ping_c = emit_c_module(
        &buf_mod,
        &[],
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit ping_buf library");
    let deep_host = format!(
        "{deep_ping_c}\n{}",
        r#"
int main(void) {
    lam_buf_t b = lam_alloc_buf_empty();
    lam_ret_ping_buf_t res = lam_p_ping_buf(b, INT64_C(100000));
    if (res.out_0 != INT64_C(0)) { return 10; }
    if (res.out_1.len != INT64_C(100000)) { return 11; }
    if (lam_rt_live_bufs != 1 || lam_rt_frozen_bufs != 0 || lam_rt_freed_bufs != 0) {
        return 12;
    }
    int64_t sum = lam_checksum_and_free(res.out_1, "host");
    /* 50,000 ones + 50,000 twos = 150,000 */
    if (sum != INT64_C(150000) || lam_rt_live_bufs != 0 || lam_rt_freed_bufs != 1) {
        return 13;
    }
    return 0;
}
"#
    );
    let deep_ping_run = compile_and_run_c99("spec016_pos03_deep_buf_pingpong", &[("main.c", &deep_host)]);
    assert_eq!(
        deep_ping_run.exit_code, 0,
        "deep linear Buf ping-pong failed with code {}, stderr: {}",
        deep_ping_run.exit_code, deep_ping_run.stderr
    );
    assert!(deep_ping_run.stderr.is_empty());
}

#[test]
fn spec_016_pos_04_mixed_self_tco_nontail_branch_mismatched_return_and_zero_arity_sccs() {
    // `specs/016-wrapping-compact-tco.md` §§3.2–3.4 & POS-04:
    // Part A: Coexistence in one verified module:
    //   - `self_loop` (`|C| == 1`, self-tail) -> direct `while (1)`, no `lam_tco_*`.
    //   - `{mix_even, mix_odd}` (`|C| == 2`, mutual tail + self-tail + non-tail branch) -> `lam_tco_run_0`.
    //   - `{parity_int, parity_bool}` (mismatched return `[Int]` vs `[Bool]`) -> fallback direct calls.
    //   - `{nt_f, nt_g}` (purely non-tail mutual recursion) -> fallback direct calls.
    // Part B: Edge-case trampoline shapes in `Library` mode compiled with `-Wall -Wextra -Werror -pedantic -O2`:
    //   - 0-input mutual SCC (`has_any_inputs == false` -> zero `lam_tco_frame_*_t` emitted).
    //   - Mixed 0-input + 2-input mutual SCC (no empty union sub-struct; 100,000 hops).
    //   - 0-output (`void`) mutual SCC (`return;` / no `return void_call();`; 100,000 hops).
    //   - Unused parameter inside mutual-TCO SCC + cross-SCC multi-output tail exit.
    let self_loop = LpvmProc::new(
        "self_loop",
        vec![
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("acc_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("acc_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "self_loop".into(),
                    inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("acc_1")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    // `mix_even`: n == 0 -> acc; n == 1 -> non-tail `mix_odd(0, acc) + 10`;
    //             n == 2 -> self-tail `mix_even(0, acc + 5)`; else -> mutual-tail `mix_odd(n - 1, acc + 1)`.
    let mix_even = LpvmProc::new(
        "mix_even",
        vec![
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("acc_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("acc_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(1),
                LpvmBody::done(vec![
                    LpvmGoal::Call {
                        callee: "mix_odd".into(),
                        inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("acc_0")],
                        outputs: vec![TypedReg::new("sub_0", PlainType::int())],
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("sub_0"), LpvmVal::IntLit(10)],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
                LpvmBody::switch_cmp(
                    vec![],
                    CmpOp::Eq,
                    LpvmVal::reg("n_0"),
                    LpvmVal::IntLit(2),
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(5)],
                            outputs: vec![TypedReg::new("acc_s", PlainType::int())],
                        },
                        LpvmGoal::Call {
                            callee: "mix_even".into(),
                            inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("acc_s")],
                            outputs: vec![TypedReg::new("out_0", PlainType::int())],
                        },
                    ]),
                    LpvmBody::done(vec![
                        LpvmGoal::PrimOp {
                            op: "sub_int".into(),
                            inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("n_1", PlainType::int())],
                        },
                        LpvmGoal::PrimOp {
                            op: "add_int".into(),
                            inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(1)],
                            outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                        },
                        LpvmGoal::Call {
                            callee: "mix_odd".into(),
                            inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("acc_1")],
                            outputs: vec![TypedReg::new("out_0", PlainType::int())],
                        },
                    ]),
                ),
            ),
        ),
    );

    let mix_odd = LpvmProc::new(
        "mix_odd",
        vec![
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("acc_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("acc_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("acc_0"), LpvmVal::IntLit(2)],
                    outputs: vec![TypedReg::new("acc_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "mix_even".into(),
                    inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("acc_1")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    let parity_int = LpvmProc::new(
        "parity_int",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "parity_bool".into(),
                        inputs: vec![LpvmVal::reg("n_1")],
                        outputs: vec![TypedReg::new("b_0", PlainType::bool_ty())],
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("b_0"),
                LpvmVal::BoolLit(true),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
            ),
        ),
    );

    let parity_bool = LpvmProc::new(
        "parity_bool",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::bool_ty())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_bool".into(),
                inputs: vec![LpvmVal::BoolLit(false)],
                outputs: vec![TypedReg::new("out_0", PlainType::bool_ty())],
            }]),
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "parity_int".into(),
                        inputs: vec![LpvmVal::reg("n_1")],
                        outputs: vec![TypedReg::new("i_0", PlainType::int())],
                    },
                ],
                CmpOp::Eq,
                LpvmVal::reg("i_0"),
                LpvmVal::IntLit(1),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_bool".into(),
                    inputs: vec![LpvmVal::BoolLit(true)],
                    outputs: vec![TypedReg::new("out_0", PlainType::bool_ty())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_bool".into(),
                    inputs: vec![LpvmVal::BoolLit(false)],
                    outputs: vec![TypedReg::new("out_0", PlainType::bool_ty())],
                }]),
            ),
        ),
    );

    // Purely non-tail mutual recursion (`nt_f`, `nt_g`).
    let nt_f = LpvmProc::new(
        "nt_f",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "nt_g".into(),
                    inputs: vec![LpvmVal::reg("n_1")],
                    outputs: vec![TypedReg::new("sub_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("sub_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );
    let nt_g = LpvmProc::new(
        "nt_g",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "nt_f".into(),
                    inputs: vec![LpvmVal::reg("n_1")],
                    outputs: vec![TypedReg::new("sub_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "add_int".into(),
                    inputs: vec![LpvmVal::reg("sub_0"), LpvmVal::IntLit(2)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    let mixed_mod = LpvmModule {
        procs: vec![
            self_loop,
            mix_even,
            mix_odd,
            parity_int,
            parity_bool,
            nt_f,
            nt_g,
        ],
    };

    // Differential checks against `laminar-lpvm` across all modes.
    let c_mix_odd = assert_differential_proc_entry(
        "spec016_pos04_mix_even_nontail",
        &mixed_mod,
        "mix_even",
        vec![CInitVal::Int(11), CInitVal::Int(0)],
        OverflowSafeSet::new(),
    );
    // Only ONE trampoline (for `{mix_even, mix_odd}`) should be emitted!
    assert!(c_mix_odd.contains("lam_tco_run_0"));
    assert!(!c_mix_odd.contains("lam_tco_run_1"));
    assert!(!c_mix_odd.contains("LAM_TCO_0_self_loop"));
    assert!(!c_mix_odd.contains("LAM_TCO_0_parity_int"));
    assert!(!c_mix_odd.contains("LAM_TCO_0_nt_f"));
    // Non-tail branch inside `mix_even` calls `lam_p_mix_odd(...)` directly!
    assert!(c_mix_odd.contains("int64_t r_sub_0 = lam_p_mix_odd(INT64_C(0), r_acc_0);"));

    // Even path hitting self-tail edge inside mutual SCC (`n == 2` -> `mix_even(0, acc + 5)`).
    assert_differential_proc_entry(
        "spec016_pos04_mix_even_selftail",
        &mixed_mod,
        "mix_even",
        vec![CInitVal::Int(12), CInitVal::Int(0)],
        OverflowSafeSet::new(),
    );
    assert_differential_proc_entry(
        "spec016_pos04_self_loop",
        &mixed_mod,
        "self_loop",
        vec![CInitVal::Int(25), CInitVal::Int(0)],
        OverflowSafeSet::new(),
    );
    assert_differential_proc_entry(
        "spec016_pos04_parity_even",
        &mixed_mod,
        "parity_int",
        vec![CInitVal::Int(10)],
        OverflowSafeSet::new(),
    );
    assert_differential_proc_entry(
        "spec016_pos04_parity_odd",
        &mixed_mod,
        "parity_int",
        vec![CInitVal::Int(11)],
        OverflowSafeSet::new(),
    );
    assert_differential_proc_entry(
        "spec016_pos04_nontail_mutual",
        &mixed_mod,
        "nt_f",
        vec![CInitVal::Int(10)],
        OverflowSafeSet::new(),
    );

    // Deep 100,001-hop run on mixed mutual-TCO SCC (hits non-tail branch at n == 1 after 100,000 O(1) hops!).
    let deep_mix_c = emit_c_module(
        &mixed_mod,
        &[],
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::ProcEntry {
                entry: "mix_even".into(),
                args: vec![CInitVal::Int(100_001), CInitVal::Int(0)],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit deep mixed mutual-TCO");
    let deep_mix_run = compile_and_run_c99("spec016_pos04_deep_mixed", &[("main.c", &deep_mix_c)]);
    assert_eq!(deep_mix_run.exit_code, 0, "stderr: {}", deep_mix_run.stderr);
    // 50,000 pairs of (+1, +2) = 150,000, then n == 1 -> mix_odd(0, 150000) + 10 = 150,010.
    assert!(
        deep_mix_run.stdout.contains("outputs = [150010]"),
        "unexpected stdout: {}",
        deep_mix_run.stdout
    );

    // Part B: 0-input SCC, mixed 0-input/N-input SCC, 0-output (`void`) SCC, unused param,
    // and cross-SCC multi-output tail exit.
    let sp = Span::point("edge_tco.lam", 1, 1);
    let edge_externs = vec![CodegenExtern {
        name: "host_tick".into(),
        inputs: vec![],
        outputs: vec![PlainType::int()],
        span: sp,
    }];

    // SCC 0: 0-input mutual SCC (`zero_a() <-> zero_b()`, returns `Int`, ZERO `lam_tco_frame_0_t`!).
    let zero_a = LpvmProc::new(
        "zero_a",
        vec![],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "host_tick".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("rem_0", PlainType::int())],
            }],
            CmpOp::Le,
            LpvmVal::reg("rem_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(111)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "zero_b".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        ),
    );
    let zero_b = LpvmProc::new(
        "zero_b",
        vec![],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "host_tick".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("rem_0", PlainType::int())],
            }],
            CmpOp::Le,
            LpvmVal::reg("rem_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(222)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "zero_a".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
        ),
    );

    // SCC 1: mixed 0-input (`mix0_start()`) + 2-input (`mix0_step(n, unused)`) with cross-SCC exit!
    let cross_exit = LpvmProc::new(
        "cross_exit",
        vec![TypedReg::new("x_0", PlainType::int())],
        vec![
            TypedReg::new("a_0", PlainType::int()),
            TypedReg::new("b_0", PlainType::int()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("a_0", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("b_0", PlainType::int())],
            },
        ]),
    );
    let mix0_start = LpvmProc::new(
        "mix0_start",
        vec![],
        vec![
            TypedReg::new("r0", PlainType::int()),
            TypedReg::new("r1", PlainType::int()),
        ],
        LpvmBody::switch_cmp(
            vec![LpvmGoal::Call {
                callee: "host_tick".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("rem_0", PlainType::int())],
            }],
            CmpOp::Le,
            LpvmVal::reg("rem_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "cross_exit".into(),
                inputs: vec![LpvmVal::IntLit(77)],
                outputs: vec![
                    TypedReg::new("r0", PlainType::int()),
                    TypedReg::new("r1", PlainType::int()),
                ],
            }]),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "mix0_step".into(),
                inputs: vec![LpvmVal::reg("rem_0"), LpvmVal::IntLit(999)],
                outputs: vec![
                    TypedReg::new("r0", PlainType::int()),
                    TypedReg::new("r1", PlainType::int()),
                ],
            }]),
        ),
    );
    let mix0_step = LpvmProc::new(
        "mix0_step",
        vec![
            TypedReg::new("k_0", PlainType::int()),
            TypedReg::new("unused_0", PlainType::int()),
        ],
        vec![
            TypedReg::new("r0", PlainType::int()),
            TypedReg::new("r1", PlainType::int()),
        ],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Le,
            LpvmVal::reg("k_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "cross_exit".into(),
                inputs: vec![LpvmVal::IntLit(88)],
                outputs: vec![
                    TypedReg::new("r0", PlainType::int()),
                    TypedReg::new("r1", PlainType::int()),
                ],
            }]),
            LpvmBody::done(vec![LpvmGoal::Call {
                callee: "mix0_start".into(),
                inputs: vec![],
                outputs: vec![
                    TypedReg::new("r0", PlainType::int()),
                    TypedReg::new("r1", PlainType::int()),
                ],
            }]),
        ),
    );

    // SCC 2: 0-output (`void`) mutual SCC (`void_a(n) <-> void_b(n)`).
    let void_a = LpvmProc::new(
        "void_a",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Le,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "void_b".into(),
                    inputs: vec![LpvmVal::reg("n_1")],
                    outputs: vec![],
                },
            ]),
        ),
    );
    let void_b = LpvmProc::new(
        "void_b",
        vec![TypedReg::new("n_0", PlainType::int())],
        vec![],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Le,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "void_a".into(),
                    inputs: vec![LpvmVal::reg("n_1")],
                    outputs: vec![],
                },
            ]),
        ),
    );

    let edge_mod = LpvmModule {
        procs: vec![
            zero_a, zero_b, cross_exit, mix0_start, mix0_step, void_a, void_b,
        ],
    };
    let edge_c = emit_c_module(
        &edge_mod,
        &edge_externs,
        &CodegenOptions {
            overflow_safe: OverflowSafeSet::new(),
            entry_mode: EntryMode::Library,
            ..CodegenOptions::default()
        },
    )
    .expect("emit zero-arity & void mutual-TCO library");

    // SCC 0 has zero inputs -> must NOT emit empty union `lam_tco_frame_0_t`!
    assert!(!edge_c.contains("lam_tco_frame_0_t"));
    assert!(edge_c.contains("static int64_t lam_tco_run_0(lam_tco_tag_0_t _tag)"));
    // SCC 1 has mixed 0-input/2-input -> frame union must omit empty struct for `mix0_start`!
    assert!(edge_c.contains("lam_tco_frame_1_t"));
    assert!(!edge_c.contains("} p_mix0_start;"));
    assert!(edge_c.contains("} p_mix0_step;"));
    // SCC 2 is void -> `static void lam_tco_run_2(...)`.
    assert!(edge_c.contains("static void lam_tco_run_2("));

    let edge_host = format!(
        "{edge_c}\n{}",
        r#"
static int64_t g_ticks = 0;
int64_t lam_ext_host_tick(void) {
    if (g_ticks > 0) {
        g_ticks -= 1;
        return g_ticks;
    }
    return INT64_C(0);
}

int main(void) {
    /* 1. 0-input SCC: 100,001 ticks -> stops in zero_a (111); 100,002 ticks -> stops in zero_b (222). */
    g_ticks = INT64_C(100001);
    if (lam_p_zero_a() != INT64_C(111)) { return 10; }
    g_ticks = INT64_C(100002);
    if (lam_p_zero_a() != INT64_C(222)) { return 14; }

    /* 2. Mixed 0-input/2-input SCC with cross-SCC multi-output exit: 100,000 hops. */
    g_ticks = INT64_C(50000);
    lam_ret_mix0_start_t res = lam_p_mix0_start();
    if (res.out_0 != INT64_C(77) || res.out_1 != INT64_C(78)) { return 11; }

    /* 3. 0-output (void) SCC: 100,000 hops. */
    lam_p_void_a(INT64_C(100000));
    return 0;
}
"#
    );
    let edge_run = compile_and_run_c99("spec016_pos04_edge_sccs", &[("main.c", &edge_host)]);
    assert_eq!(
        edge_run.exit_code, 0,
        "edge SCCs failed with code {}, stderr: {}",
        edge_run.exit_code, edge_run.stderr
    );
    assert!(edge_run.stderr.is_empty());
}

#[test]
fn spec_016_neg_04_trap_provenance_overflow_safe_and_unsupported_types_in_mutual_scc() {
    // 1. Deterministic trap provenance + exact `GoalCoord` `OverflowSafeSet` preservation inside
    //    a mutual-TCO SCC (`specs/016-wrapping-compact-tco.md` §3.5):
    //    - `trap_a` has `sub_int` at `("trap_a", vec![false], 0)` IN `overflow_safe` (fast path).
    //    - `trap_b` has `add_int` NOT in `overflow_safe` -> overflows on `INT64_MAX + 1` and
    //      reports `inside \`trap_b\`` (NEVER `lam_tco_run_0` or `trap_a`).
    let trap_a = LpvmProc::new(
        "trap_a",
        vec![
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("x_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("x_0")],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "trap_b".into(),
                    inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );
    let trap_b = LpvmProc::new(
        "trap_b",
        vec![
            TypedReg::new("n_0", PlainType::int()),
            TypedReg::new("x_0", PlainType::int()),
        ],
        vec![TypedReg::new("out_0", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("n_0"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("out_0", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n_1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "trap_a".into(),
                    inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        ),
    );

    let trap_mod = LpvmModule {
        procs: vec![trap_a, trap_b],
    };
    let mut safe = OverflowSafeSet::new();
    safe.insert(("trap_a".to_string(), vec![false], 0));

    let trap_c = emit_c_module(
        &trap_mod,
        &[],
        &CodegenOptions {
            overflow_safe: safe,
            entry_mode: EntryMode::ProcEntry {
                entry: "trap_a".into(),
                args: vec![CInitVal::Int(1), CInitVal::Int(i64::MAX)],
            },
            ..CodegenOptions::default()
        },
    )
    .expect("emit trap provenance mutual-TCO C99");

    // Verify `trap_a`'s proven `sub_int` used fast path, while `trap_b`'s unproven `add_int` stayed checked.
    let case_a_idx = trap_c.find("case LAM_TCO_0_trap_a:").unwrap();
    let case_b_idx = trap_c.find("case LAM_TCO_0_trap_b:").unwrap();
    assert!(trap_c[case_a_idx..case_b_idx].contains("(int64_t)((uint64_t)(r_n_0) - (uint64_t)(INT64_C(1)))"));
    assert!(!trap_c[case_a_idx..case_b_idx].contains("lam_sub_i64_checked"));
    assert!(trap_c[case_b_idx..].contains("lam_add_i64_checked(r_x_0, INT64_C(1), \"trap_b\")"));

    let trap_run = compile_and_run_c99("spec016_neg04_trap_provenance", &[("main.c", &trap_c)]);
    assert_eq!(trap_run.exit_code, 1);
    assert!(
        trap_run
            .stderr
            .contains("LAMINAR RUNTIME TRAP [overflow]: integer overflow in `add_int` inside `trap_b`"),
        "expected trap_b provenance, got stderr: {}",
        trap_run.stderr
    );
    assert!(!trap_run.stderr.contains("lam_tco_run_0"));

    // 2. `NEG-04` Case B: Unsupported types (`0`, `!Buf`, unlowered `Fn`) inside a mutual-TCO SCC
    //    must be rejected with `E-CODEGEN-UNSUPPORTED` before trampoline emission.
    let make_bad_scc = |bad_ty: PlainType| -> LpvmModule {
        let a = LpvmProc::new(
            "bad_tco_a",
            vec![
                TypedReg::new("n_0", PlainType::int()),
                TypedReg::new("z_0", bad_ty.clone()),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(0)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "bad_tco_b".into(),
                        inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("z_0")],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
            ),
        );
        let b = LpvmProc::new(
            "bad_tco_b",
            vec![
                TypedReg::new("n_0", PlainType::int()),
                TypedReg::new("z_0", bad_ty),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::switch_cmp(
                vec![],
                CmpOp::Eq,
                LpvmVal::reg("n_0"),
                LpvmVal::IntLit(0),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "const_int".into(),
                    inputs: vec![LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                }]),
                LpvmBody::done(vec![
                    LpvmGoal::PrimOp {
                        op: "sub_int".into(),
                        inputs: vec![LpvmVal::reg("n_0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("n_1", PlainType::int())],
                    },
                    LpvmGoal::Call {
                        callee: "bad_tco_a".into(),
                        inputs: vec![LpvmVal::reg("n_1"), LpvmVal::reg("z_0")],
                        outputs: vec![TypedReg::new("out_0", PlainType::int())],
                    },
                ]),
            ),
        );
        LpvmModule { procs: vec![a, b] }
    };

    for bad_ty in [
        PlainType::Empty,
        PlainType::shared(PlainType::resource("Buf")),
        PlainType::Fn {
            params: vec![ParamType::value(PlainType::int())],
            ret: Box::new(RetType::Plain(PlainType::int())),
        },
    ] {
        let bad_mod = make_bad_scc(bad_ty);
        let err = emit_c_module(&bad_mod, &[], &CodegenOptions::default()).unwrap_err();
        assert_eq!(err.len(), 2, "expected diagnostics for both SCC procs: {err:?}");
        assert!(err.iter().all(|d| d.code == E_CODEGEN_UNSUPPORTED));
    }

    // 3. Invalid arities for `wrapping_*_i64` and `compact_bytes` rejected with `E-CODEGEN-UNSUPPORTED`.
    let bad_arity_mod = LpvmModule {
        procs: vec![LpvmProc::new(
            "bad_arity",
            vec![
                TypedReg::new("x_0", PlainType::int()),
                TypedReg::new("s_0", PlainType::shared(PlainType::resource("Bytes"))),
            ],
            vec![TypedReg::new("out_0", PlainType::int())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "wrapping_add_i64".into(),
                    inputs: vec![LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("a_0", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "wrapping_sub_i64".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(1), LpvmVal::IntLit(2)],
                    outputs: vec![TypedReg::new("b_0", PlainType::int())],
                },
                LpvmGoal::PrimOp {
                    op: "wrapping_mul_i64".into(),
                    inputs: vec![LpvmVal::reg("x_0"), LpvmVal::IntLit(2)],
                    outputs: vec![],
                },
                LpvmGoal::Call {
                    callee: "compact_bytes".into(),
                    inputs: vec![LpvmVal::reg("s_0"), LpvmVal::reg("s_0")],
                    outputs: vec![TypedReg::new("c_0", PlainType::shared(PlainType::resource("Bytes")))],
                },
                LpvmGoal::PrimOp {
                    op: "copy_int".into(),
                    inputs: vec![LpvmVal::reg("x_0")],
                    outputs: vec![TypedReg::new("out_0", PlainType::int())],
                },
            ]),
        )],
    };
    let arity_errs = emit_c_module(&bad_arity_mod, &[], &CodegenOptions::default()).unwrap_err();
    assert_eq!(
        arity_errs.len(),
        4,
        "expected 4 E-CODEGEN-UNSUPPORTED arity errors, got: {arity_errs:?}"
    );
    assert!(arity_errs.iter().all(|d| d.code == E_CODEGEN_UNSUPPORTED));
}
