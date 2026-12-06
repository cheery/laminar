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
                }),
            },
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
        },
    )
    .expect("emit assert fail");
    let run_fail = compile_and_run_c99("assert_cmp_trap", &[("main.c", &c_fail)]);
    assert_eq!(run_fail.exit_code, 1);
    assert!(run_fail.stderr.contains("LAMINAR RUNTIME TRAP [assert]"));
}
