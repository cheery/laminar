//! Comprehensive unit and `cc -std=c99 [-pthread] -Wall -Wextra -Werror -pedantic -O2`
//! execution oracle tests for POSIX/C99 `pthread` parallel reactor worker pools and
//! deterministic slab free-list recycling (`specs/017-c99-parallel-and-slab-pools.md`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use laminar_codegen::{
    emit_c_module, CExternParallelAttr, CExternPurity, CInitVal, CParallelEffectTarget,
    CParallelPortSpec, CParallelReactionSpec, CParallelReactorPlan, CParallelTriggerSource,
    CSpacingPolicy, CodegenExtern, CodegenOptions, EntryMode, LifecycleCallSpec, OverflowSafeSet,
    ReactorActionSpec, ReactorHarnessSpec, ReactorPortSpec, ReactorStateSlotSpec,
    E_CODEGEN_ENTRY_NOT_FOUND, E_CODEGEN_UNSUPPORTED, E_FFI_NOT_THREAD_SAFE,
    E_FFI_PARALLEL_EFFECT_RACE, E_SCHED_INVALID_THREADS,
};
use laminar_core::{
    CmpOp, LpvmBody, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType, Span, TypedReg,
};
use laminar_lpvm::verify_module;

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempBuildDir {
    dir: PathBuf,
}

impl TempBuildDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("laminar-codegen-s017-{tag}-{pid}-{seq}"));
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

fn compile_and_run_c99_ext(
    tag: &str,
    sources: &[(&str, &str)],
    pthread: bool,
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
    if pthread {
        cmd.arg("-pthread");
    }
    for p in &c_paths {
        cmd.arg(p);
    }
    cmd.arg("-o").arg(&bin_path);

    let cc_out = cmd.output().expect("invoke cc");
    assert!(
        cc_out.status.success(),
        "C99 compilation failed for `{tag}` (pthread={pthread}):\nstdout:\n{}\nstderr:\n{}\n--- C99 SOURCE ---\n{}",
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

#[derive(Debug, PartialEq, Eq)]
struct EpochAndPoolStats {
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

fn parse_epoch_and_pool_stats(stderr: &str) -> EpochAndPoolStats {
    let line = stderr
        .lines()
        .find(|l| l.starts_with("LAMINAR EPOCH STATS:"))
        .unwrap_or_else(|| panic!("missing LAMINAR EPOCH STATS line in stderr: {stderr:?}"));
    let mut fields = BTreeMap::new();
    for tok in line
        .trim_start_matches("LAMINAR EPOCH STATS:")
        .split_whitespace()
    {
        let (k, v) = tok
            .split_once('=')
            .unwrap_or_else(|| panic!("malformed stat token `{tok}` in `{line}`"));
        fields.insert(k, v);
    }
    let get_u64 = |k: &str| -> u64 {
        fields
            .get(k)
            .unwrap_or_else(|| panic!("missing `{k}` in `{line}`"))
            .parse()
            .expect("valid u64")
    };
    let get_usize = |k: &str| -> usize {
        fields
            .get(k)
            .unwrap_or_else(|| panic!("missing `{k}` in `{line}`"))
            .parse()
            .expect("valid usize")
    };
    EpochAndPoolStats {
        sweeps: get_u64("sweeps"),
        live_slabs: get_usize("live_slabs"),
        peak_slabs: get_usize("peak_slabs"),
        live_words: get_usize("live_words"),
        peak_words: get_usize("peak_words"),
        live_bytes: get_usize("live_bytes"),
        peak_bytes: get_usize("peak_bytes"),
        total_alloc: get_u64("total_alloc"),
        total_freed: get_u64("total_freed"),
        pool_hits: fields.get("pool_hits").map(|v| v.parse().expect("u64")),
        pool_misses: fields.get("pool_misses").map(|v| v.parse().expect("u64")),
        pool_recycled: fields.get("pool_recycled").map(|v| v.parse().expect("u64")),
        pool_cached_slabs: fields
            .get("pool_cached_slabs")
            .map(|v| v.parse().expect("usize")),
    }
}

fn assert_no_pthread_symbols(c_src: &str) {
    assert!(
        !c_src.contains("_POSIX_C_SOURCE"),
        "single-threaded C99 must not emit _POSIX_C_SOURCE"
    );
    assert!(
        !c_src.contains("<pthread.h>"),
        "single-threaded C99 must not include <pthread.h>"
    );
    assert!(
        !c_src.contains("<setjmp.h>"),
        "single-threaded C99 must not include <setjmp.h>"
    );
    assert!(
        !c_src.contains("pthread_"),
        "single-threaded C99 must not reference pthread_* symbols"
    );
}

fn bytes_ty() -> PlainType {
    PlainType::shared(PlainType::resource("Bytes"))
}

fn buf_ty() -> PlainType {
    PlainType::resource("Buf")
}

fn maybe_ty(ty: PlainType) -> PlainType {
    PlainType::sum(PlainType::unit(), ty)
}

fn unit_sum_ty() -> PlainType {
    PlainType::sum(PlainType::unit(), PlainType::unit())
}

fn list_int_ty() -> PlainType {
    PlainType::resource("List(Int)")
}

/// Builds a bounded busy-wait self-TCO loop `spin_delay(n: Int) -> Int` returning `0`.
fn make_spin_delay_proc() -> LpvmProc {
    LpvmProc::new(
        "spin_delay",
        vec![TypedReg::new("n", PlainType::int())],
        vec![TypedReg::new("out", PlainType::int())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Le,
            LpvmVal::reg("n"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "const_int".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("out", PlainType::int())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("n1", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "spin_delay".into(),
                    inputs: vec![LpvmVal::reg("n1")],
                    outputs: vec![TypedReg::new("out", PlainType::int())],
                },
            ]),
        ),
    )
}

// ============================================================================
// POS-01: Diamond `!Bytes` Multicast (`Router`) — 1 vs 2 vs 4 Threads +
// Empty-Buf Worker Freeze + `Parallel-OverflowSafe-Reset`
// ============================================================================

#[test]
fn spec_017_pos_01_diamond_bytes_multicast_1_vs_2_vs_4_threads_and_overflow_safe_reset() {
    let bytes = bytes_ty();
    let buf = buf_ty();
    let opt_bytes = maybe_ty(bytes.clone());
    let opt_int = maybe_ty(PlainType::int());

    // 0: framer.emit (startup) -> frame: 1 + !Bytes
    let react_framer = LpvmProc::new(
        "react_framer_emit",
        vec![],
        vec![TypedReg::new("frame_out", opt_bytes.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(7)],
                outputs: vec![TypedReg::new("b0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b0"), LpvmVal::IntLit(42)],
                outputs: vec![TypedReg::new("b1", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b1")],
                outputs: vec![TypedReg::new("fr", bytes.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("fr")),
                sum_out: TypedReg::new("frame_out", opt_bytes.clone()),
            },
        ]),
    );

    // 1: slow.work (state ticks: Int, startup) -> (ticks': Int, aux_out: 1 + Int)
    // Also allocates & freezes an EMPTY `Buf` (b.len == 0) to verify worker-local routing on empty freeze!
    let react_slow = LpvmProc::new(
        "react_slow_work",
        vec![TypedReg::new("ticks", PlainType::int())],
        vec![
            TypedReg::new("ticks_out", PlainType::int()),
            TypedReg::new("aux_out", opt_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("eb", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("eb")],
                outputs: vec![TypedReg::new("es", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("es")],
                outputs: vec![TypedReg::new("ez", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("ticks"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("t1", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("t1"), LpvmVal::reg("ez")],
                outputs: vec![TypedReg::new("ticks_out", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("ticks_out")),
                sum_out: TypedReg::new("aux_out", opt_int.clone()),
            },
        ]),
    );

    // 2: hasher.run (p: !Bytes) -> out: 1 + Int (n * 10 = 20)
    let react_hasher = LpvmProc::new(
        "react_hasher_run",
        vec![TypedReg::new("p", bytes.clone())],
        vec![TypedReg::new("out", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("p")],
                outputs: vec![TypedReg::new("n", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "mul_int".into(),
                inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(10)],
                outputs: vec![TypedReg::new("v", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("v")),
                sum_out: TypedReg::new("out", opt_int.clone()),
            },
        ]),
    );

    // 3: metrics.run (p: !Bytes) -> out: 1 + Int (n + 100 = 102)
    let react_metrics = LpvmProc::new(
        "react_metrics_run",
        vec![TypedReg::new("p", bytes.clone())],
        vec![TypedReg::new("out", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "len_bytes".into(),
                inputs: vec![LpvmVal::reg("p")],
                outputs: vec![TypedReg::new("n", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(100)],
                outputs: vec![TypedReg::new("v", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("v")),
                sum_out: TypedReg::new("out", opt_int.clone()),
            },
        ]),
    );

    // 4: agg.combine (total: Int, xa: 1 + Int, xb: 1 + Int) -> (total': Int, sum: 1 + Int)
    let react_agg = LpvmProc::new(
        "react_agg_combine",
        vec![
            TypedReg::new("total", PlainType::int()),
            TypedReg::new("xa", opt_int.clone()),
            TypedReg::new("xb", opt_int.clone()),
        ],
        vec![
            TypedReg::new("total_out", PlainType::int()),
            TypedReg::new("sum_out", opt_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::UnpackInr {
                sum_in: "xa".into(),
                out: Some(TypedReg::new("va", PlainType::int())),
            },
            LpvmGoal::UnpackInr {
                sum_in: "xb".into(),
                out: Some(TypedReg::new("vb", PlainType::int())),
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("total"), LpvmVal::reg("va")],
                outputs: vec![TypedReg::new("s1", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("s1"), LpvmVal::reg("vb")],
                outputs: vec![TypedReg::new("total_out", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("total_out")),
                sum_out: TypedReg::new("sum_out", opt_int.clone()),
            },
        ]),
    );

    // Single-threaded `step_tag_Router(slow_ticks, agg_total, startup) -> (slow_ticks', agg_total', aux, sum)`
    let step_tag = LpvmProc::new(
        "step_tag_Router",
        vec![
            TypedReg::new("st0", PlainType::int()),
            TypedReg::new("st1", PlainType::int()),
            TypedReg::new("trig_s", unit_sum_ty()),
        ],
        vec![
            TypedReg::new("st0_out", PlainType::int()),
            TypedReg::new("st1_out", PlainType::int()),
            TypedReg::new("out_aux", opt_int.clone()),
            TypedReg::new("out_sum", opt_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::InspectTag {
                sum_in: "trig_s".into(),
                tag_out: TypedReg::new("_t", PlainType::int()),
                sum_out: TypedReg::new("_s", unit_sum_ty()),
            },
            LpvmGoal::Call {
                callee: "react_framer_emit".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("p_frame", opt_bytes.clone())],
            },
            LpvmGoal::Call {
                callee: "react_slow_work".into(),
                inputs: vec![LpvmVal::reg("st0")],
                outputs: vec![
                    TypedReg::new("st0_out", PlainType::int()),
                    TypedReg::new("out_aux", opt_int.clone()),
                ],
            },
            LpvmGoal::UnpackInr {
                sum_in: "p_frame".into(),
                out: Some(TypedReg::new("fr_val", bytes.clone())),
            },
            LpvmGoal::Call {
                callee: "react_hasher_run".into(),
                inputs: vec![LpvmVal::reg("fr_val")],
                outputs: vec![TypedReg::new("p_h", opt_int.clone())],
            },
            LpvmGoal::Call {
                callee: "react_metrics_run".into(),
                inputs: vec![LpvmVal::reg("fr_val")],
                outputs: vec![TypedReg::new("p_m", opt_int.clone())],
            },
            LpvmGoal::Call {
                callee: "react_agg_combine".into(),
                inputs: vec![LpvmVal::reg("st1"), LpvmVal::reg("p_h"), LpvmVal::reg("p_m")],
                outputs: vec![
                    TypedReg::new("st1_out", PlainType::int()),
                    TypedReg::new("out_sum", opt_int.clone()),
                ],
            },
        ]),
    );

    let seq_mod = LpvmModule {
        procs: vec![
            react_framer.clone(),
            react_slow.clone(),
            react_hasher.clone(),
            react_metrics.clone(),
            react_agg.clone(),
            step_tag,
        ],
    };
    // Parallel module intentionally OMITS `step_tag_Router` (`specs/017` §1.2)!
    let par_mod = LpvmModule {
        procs: vec![
            react_framer,
            react_slow,
            react_hasher,
            react_metrics,
            react_agg,
        ],
    };
    verify_module(&par_mod, &[]).expect("parallel LPVM module valid");

    // Ports: 0=frame(!Bytes), 1=aux(Int), 2=hasher.out(Int), 3=metrics.out(Int), 4=sum(Int)
    let plan = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec { ty: bytes },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![1, 4],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 0,
                qualified_name: "framer.emit".into(),
                proc_name: "react_framer_emit".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b001,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "slow.work".into(),
                proc_name: "react_slow_work".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b010,
                state_slot: Some(0),
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 2,
                reaction_id: 2,
                qualified_name: "hasher.run".into(),
                proc_name: "react_hasher_run".into(),
                level: 1,
                chain_id: 0,
                anc_mask_strict: 0b001,
                chain_mask: 0b001,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Port {
                    port_slot: 0,
                    is_linear: false,
                    is_unit_erased: false,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 2,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 3,
                reaction_id: 3,
                qualified_name: "metrics.run".into(),
                proc_name: "react_metrics_run".into(),
                level: 1,
                chain_id: 2,
                anc_mask_strict: 0b001,
                chain_mask: 0b101,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Port {
                    port_slot: 0,
                    is_linear: false,
                    is_unit_erased: false,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 3,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 4,
                reaction_id: 4,
                qualified_name: "agg.combine".into(),
                proc_name: "react_agg_combine".into(),
                level: 2,
                chain_id: 0,
                anc_mask_strict: 0b101,
                chain_mask: 0b101,
                state_slot: Some(1),
                triggers: vec![
                    CParallelTriggerSource::Port {
                        port_slot: 2,
                        is_linear: false,
                        is_unit_erased: false,
                    },
                    CParallelTriggerSource::Port {
                        port_slot: 3,
                        is_linear: false,
                        is_unit_erased: false,
                    },
                ],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 4,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1], vec![2, 3], vec![4]],
        transitive_ancestors: vec![
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::from([0]),
            BTreeSet::from([0]),
            BTreeSet::from([0, 2, 3]),
        ],
        num_chains: 3,
        max_level: 2,
    };

    let make_harness = |with_plan: bool| ReactorHarnessSpec {
        step_proc_name: "step_tag_Router".into(),
        state_slots: vec![
            ReactorStateSlotSpec {
                qualified_name: "slow.ticks".into(),
                ty: PlainType::int(),
                initial: Some(CInitVal::Int(0)),
                constructed_at_startup: false,
            },
            ReactorStateSlotSpec {
                qualified_name: "agg.total".into(),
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
                name: "aux".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "sum".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: with_plan.then(|| plan.clone()),
    };

    // Single-threaded (`threads = 1`): ZERO pthread symbols, compiles without `-pthread`.
    let c1 = emit_c_module(
        &seq_mod,
        &[],
        &CodegenOptions::default()
            .with_threads(1)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "Router".into(),
                steps: 1,
                harness: Box::new(make_harness(false)),
            }),
    )
    .expect("emit t=1");
    assert_no_pthread_symbols(&c1);
    let r1 = compile_and_run_c99_ext(
        "s017_pos01_t1",
        &[("router.c", &c1)],
        false,
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(r1.exit_code, 0, "t=1 failed: {}", r1.stderr);
    assert_eq!(
        r1.stdout,
        "OK: Router completed 1 tag step(s) through (0, 0)\n  state slow.ticks = 1\n  state agg.total = 122\n  last output aux = Present(1)\n  last output sum = Present(122)\n  live_bufs = 0, leaked = 0\n"
    );

    // Parallel (`threads = 2` and `threads = 4`), intentionally passing a non-empty
    // `overflow_safe` set to verify `Parallel-OverflowSafe-Reset` soundness!
    let mut bogus_safe = OverflowSafeSet::new();
    bogus_safe.insert(("react_agg_combine".into(), vec![], 2));
    bogus_safe.insert(("react_agg_combine".into(), vec![], 3));

    for threads in [2usize, 4usize] {
        let cp = emit_c_module(
            &par_mod,
            &[],
            &CodegenOptions::default()
                .with_threads(threads)
                .with_overflow_safe(bogus_safe.clone())
                .with_entry_mode(EntryMode::ReactorSteps {
                    reactor: "Router".into(),
                    steps: 1,
                    harness: Box::new(make_harness(true)),
                }),
        )
        .expect("emit parallel");
        assert!(cp.contains("#include <pthread.h>"));
        // Verify `Parallel-OverflowSafe-Reset`: `react_agg_combine` MUST still use checked add!
        let agg_idx = cp.find("lam_p_react_agg_combine(").unwrap();
        let agg_body = &cp[agg_idx..];
        assert!(
            agg_body.contains("lam_add_i64_checked("),
            "Parallel-OverflowSafe-Reset must keep checked arithmetic under threads >= 2"
        );

        let rp = compile_and_run_c99_ext(
            &format!("s017_pos01_t{threads}"),
            &[("router.c", &cp)],
            true,
            &[("LAMINAR_TRACE_EPOCHS", "1")],
        );
        assert_eq!(rp.exit_code, 0, "t={threads} failed: {}", rp.stderr);
        assert_eq!(
            rp.stdout, r1.stdout,
            "1-vs-{threads} stdout must be byte-identical"
        );
        assert_eq!(
            rp.stderr, r1.stderr,
            "1-vs-{threads} LAMINAR_TRACE_EPOCHS must be byte-identical"
        );
        let stats = parse_epoch_and_pool_stats(&rp.stderr);
        assert_eq!(stats.sweeps, 1);
        assert_eq!(stats.live_slabs, 0);
        assert_eq!(stats.peak_slabs, 1);
        assert_eq!(stats.peak_words, 2);
        assert_eq!(stats.peak_bytes, 32);
        assert_eq!(stats.total_alloc, 1);
        assert_eq!(stats.total_freed, 1);
    }
}

// ============================================================================
// POS-02: Parallel Linear `Buf` Lane-ID Canonicalization & `W = 70 > 64` Scaling
// ============================================================================

#[test]
fn spec_017_pos_02_parallel_linear_buf_lane_id_canonicalization_and_w_gt_64_scaling() {
    let buf = buf_ty();
    let opt_buf = maybe_ty(buf.clone());

    // Part A: Two parallel startup reactions producing surviving `Buf`s in states & root outputs.
    // `prod_a` (rank 0) spins 40,000 iterations before allocating so `prod_b` (rank 1) finishes first!
    let react_pa = LpvmProc::new(
        "react_pa",
        vec![TypedReg::new("st", buf.clone())],
        vec![
            TypedReg::new("st_out", buf.clone()),
            TypedReg::new("out_a", opt_buf.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "free_buf".into(),
                inputs: vec![LpvmVal::reg("st")],
                outputs: vec![],
            },
            LpvmGoal::Call {
                callee: "spin_delay".into(),
                inputs: vec![LpvmVal::IntLit(40_000)],
                outputs: vec![TypedReg::new("_z", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(10)],
                outputs: vec![TypedReg::new("st_out", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(11)],
                outputs: vec![TypedReg::new("ob", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("ob")),
                sum_out: TypedReg::new("out_a", opt_buf.clone()),
            },
        ]),
    );

    let react_pb = LpvmProc::new(
        "react_pb",
        vec![TypedReg::new("st", buf.clone())],
        vec![
            TypedReg::new("st_out", buf.clone()),
            TypedReg::new("out_b", opt_buf.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "free_buf".into(),
                inputs: vec![LpvmVal::reg("st")],
                outputs: vec![],
            },
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(20)],
                outputs: vec![TypedReg::new("st_out", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(21)],
                outputs: vec![TypedReg::new("ob", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("ob")),
                sum_out: TypedReg::new("out_b", opt_buf.clone()),
            },
        ]),
    );

    let step_tag_ab = LpvmProc::new(
        "step_tag_DualBuf",
        vec![
            TypedReg::new("s0", buf.clone()),
            TypedReg::new("s1", buf.clone()),
            TypedReg::new("st_trig", unit_sum_ty()),
        ],
        vec![
            TypedReg::new("s0_out", buf.clone()),
            TypedReg::new("s1_out", buf.clone()),
            TypedReg::new("oa", opt_buf.clone()),
            TypedReg::new("ob", opt_buf.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::InspectTag {
                sum_in: "st_trig".into(),
                tag_out: TypedReg::new("_t", PlainType::int()),
                sum_out: TypedReg::new("_s", unit_sum_ty()),
            },
            LpvmGoal::Call {
                callee: "react_pa".into(),
                inputs: vec![LpvmVal::reg("s0")],
                outputs: vec![
                    TypedReg::new("s0_out", buf.clone()),
                    TypedReg::new("oa", opt_buf.clone()),
                ],
            },
            LpvmGoal::Call {
                callee: "react_pb".into(),
                inputs: vec![LpvmVal::reg("s1")],
                outputs: vec![
                    TypedReg::new("s1_out", buf.clone()),
                    TypedReg::new("ob", opt_buf.clone()),
                ],
            },
        ]),
    );

    let plan_ab = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec { ty: buf.clone() },
            CParallelPortSpec { ty: buf.clone() },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![0, 1],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 0,
                qualified_name: "pa.emit".into(),
                proc_name: "react_pa".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: Some(0),
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: true,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "pb.emit".into(),
                proc_name: "react_pb".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: Some(1),
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: true,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };

    let make_harness_ab = |with_plan: bool| ReactorHarnessSpec {
        step_proc_name: "step_tag_DualBuf".into(),
        state_slots: vec![
            ReactorStateSlotSpec {
                qualified_name: "pa.held".into(),
                ty: buf.clone(),
                initial: Some(CInitVal::Buf(vec![0])),
                constructed_at_startup: false,
            },
            ReactorStateSlotSpec {
                qualified_name: "pb.held".into(),
                ty: buf.clone(),
                initial: Some(CInitVal::Buf(vec![0])),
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
                name: "out_a".into(),
                ty: buf.clone(),
            },
            ReactorPortSpec {
                name: "out_b".into(),
                ty: buf.clone(),
            },
        ],
        parallel_plan: with_plan.then(|| plan_ab.clone()),
    };

    let seq_mod_ab = LpvmModule {
        procs: vec![
            make_spin_delay_proc(),
            react_pa.clone(),
            react_pb.clone(),
            step_tag_ab,
        ],
    };
    let par_mod_ab = LpvmModule {
        procs: vec![make_spin_delay_proc(), react_pa, react_pb],
    };

    let c_ab_1 = emit_c_module(
        &seq_mod_ab,
        &[],
        &CodegenOptions::default()
            .with_threads(1)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "DualBuf".into(),
                steps: 1,
                harness: Box::new(make_harness_ab(false)),
            }),
    )
    .expect("emit ab t=1");
    let r_ab_1 = compile_and_run_c99_ext("s017_pos02_ab_t1", &[("ab.c", &c_ab_1)], false, &[]);
    assert_eq!(r_ab_1.exit_code, 0, "{}", r_ab_1.stderr);
    assert!(
        r_ab_1.stdout.contains("state pa.held = buf#3[10]\n")
            && r_ab_1.stdout.contains("state pb.held = buf#5[20]\n")
            && r_ab_1.stdout.contains("last output out_a = Present(buf#4[11])\n")
            && r_ab_1.stdout.contains("last output out_b = Present(buf#6[21])\n"),
        "unexpected canonical buf IDs in t=1:\n{}",
        r_ab_1.stdout
    );

    for threads in [2usize, 4usize] {
        let c_ab_p = emit_c_module(
            &par_mod_ab,
            &[],
            &CodegenOptions::default()
                .with_threads(threads)
                .with_entry_mode(EntryMode::ReactorSteps {
                    reactor: "DualBuf".into(),
                    steps: 1,
                    harness: Box::new(make_harness_ab(true)),
                }),
        )
        .expect("emit ab parallel");
        let r_ab_p = compile_and_run_c99_ext(
            &format!("s017_pos02_ab_t{threads}"),
            &[("ab.c", &c_ab_p)],
            true,
            &[],
        );
        assert_eq!(r_ab_p.exit_code, 0, "{}", r_ab_p.stderr);
        assert_eq!(
            r_ab_p.stdout, r_ab_1.stdout,
            "lane-ID canonicalization must produce byte-identical buf#<id> across 1 vs {threads} threads"
        );
    }

    // Part B: Wide `W = 70 > 64` 2-stage linear `Buf` pipeline (`N = 140` regular reactions).
    // Chains `0..6` collide mod 64 with chains `64..70`; `prod_64` spins so `prod_0` finishes first,
    // verifying `pending_counts[0][0]` refcount prevents `cons_64` from racing `prod_64`!
    const W: usize = 70;
    let opt_int = maybe_ty(PlainType::int());
    let mut procs = vec![make_spin_delay_proc()];
    let mut ports = Vec::with_capacity(2 * W);
    for _ in 0..W {
        ports.push(CParallelPortSpec { ty: buf.clone() });
    }
    for _ in 0..W {
        ports.push(CParallelPortSpec {
            ty: PlainType::int(),
        });
    }

    let mut reactions = Vec::with_capacity(2 * W);
    let mut level0 = Vec::with_capacity(W);
    let mut level1 = Vec::with_capacity(W);
    let mut trans_anc = vec![BTreeSet::new(); 2 * W];
    let mut root_outputs = Vec::with_capacity(W);
    let mut root_output_port_slots = Vec::with_capacity(W);

    for i in 0..W {
        let p_name = format!("react_prod_{i}");
        let mut p_goals = Vec::new();
        if i >= 64 {
            p_goals.push(LpvmGoal::Call {
                callee: "spin_delay".into(),
                inputs: vec![LpvmVal::IntLit(5_000)],
                outputs: vec![TypedReg::new("_spin", PlainType::int())],
            });
        }
        p_goals.extend([
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit((i as i64) + 1)],
                outputs: vec![TypedReg::new("b0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_int".into(),
                inputs: vec![LpvmVal::reg("b0"), LpvmVal::IntLit(100)],
                outputs: vec![TypedReg::new("b1", buf.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("b1")),
                sum_out: TypedReg::new("pkt", opt_buf.clone()),
            },
        ]);
        procs.push(LpvmProc::new(
            p_name.clone(),
            vec![],
            vec![TypedReg::new("pkt", opt_buf.clone())],
            LpvmBody::done(p_goals),
        ));
        let chain_bit = 1u64 << (i % 64);
        reactions.push(CParallelReactionSpec {
            topo_rank: i,
            reaction_id: i,
            qualified_name: format!("p{i}.emit"),
            proc_name: p_name,
            level: 0,
            chain_id: i as u32,
            anc_mask_strict: 0,
            chain_mask: chain_bit,
            state_slot: None,
            triggers: vec![CParallelTriggerSource::Startup],
            sources: vec![],
            effects: vec![CParallelEffectTarget {
                port_slot: i,
                is_multi_writer_shared: false,
                is_linear: true,
            }],
            scheduled_action_slots: vec![],
            reachable_externs: BTreeSet::new(),
        });
        level0.push(i);
    }

    for i in 0..W {
        let rank = W + i;
        let c_name = format!("react_cons_{i}");
        procs.push(LpvmProc::new(
            c_name.clone(),
            vec![TypedReg::new("b", buf.clone())],
            vec![TypedReg::new("out", opt_int.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("b")],
                    outputs: vec![TypedReg::new("s", PlainType::int())],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::reg("s")),
                    sum_out: TypedReg::new("out", opt_int.clone()),
                },
            ]),
        ));
        let chain_bit = 1u64 << (i % 64);
        reactions.push(CParallelReactionSpec {
            topo_rank: rank,
            reaction_id: rank,
            qualified_name: format!("c{i}.sink"),
            proc_name: c_name,
            level: 1,
            chain_id: i as u32,
            anc_mask_strict: chain_bit,
            chain_mask: chain_bit,
            state_slot: None,
            triggers: vec![CParallelTriggerSource::Port {
                port_slot: i,
                is_linear: true,
                is_unit_erased: false,
            }],
            sources: vec![],
            effects: vec![CParallelEffectTarget {
                port_slot: W + i,
                is_multi_writer_shared: false,
                is_linear: false,
            }],
            scheduled_action_slots: vec![],
            reachable_externs: BTreeSet::new(),
        });
        level1.push(rank);
        trans_anc[rank].insert(i);
        root_outputs.push(ReactorPortSpec {
            name: format!("out_{i}"),
            ty: PlainType::int(),
        });
        root_output_port_slots.push(W + i);
    }

    let wide_mod = LpvmModule { procs };
    let wide_plan = CParallelReactorPlan {
        ports,
        root_input_port_slots: vec![],
        root_output_port_slots,
        reactions,
        reactions_by_level: vec![level0, level1],
        transitive_ancestors: trans_anc,
        num_chains: W as u32,
        max_level: 1,
    };
    let wide_harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_Wide70".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs,
        parallel_plan: Some(wide_plan),
    };

    let c_wide = emit_c_module(
        &wide_mod,
        &[],
        &CodegenOptions::default()
            .with_threads(4)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "Wide70".into(),
                steps: 1,
                harness: Box::new(wide_harness),
            }),
    )
    .expect("emit W=70 parallel");
    let r_wide = compile_and_run_c99_ext("s017_pos02_wide70", &[("wide70.c", &c_wide)], true, &[]);
    assert_eq!(r_wide.exit_code, 0, "W=70 failed: {}", r_wide.stderr);
    for i in 0..W {
        let expected_val = (i as i64) + 101;
        let expected_line = format!("  last output out_{i} = Present({expected_val})\n");
        assert!(
            r_wide.stdout.contains(&expected_line),
            "missing `{expected_line}` in W=70 stdout:\n{}",
            r_wide.stdout
        );
    }
    assert!(r_wide.stdout.contains("  live_bufs = 0, leaked = 0\n"));
}

// ============================================================================
// `effective_workers <= 1` Zero-Pthread Sequential Fallback (`W == 1` and `K == 0`)
// ============================================================================

#[test]
fn spec_017_effective_workers_le_1_zero_pthread_sequential_fallback() {
    let opt_int = maybe_ty(PlainType::int());

    // Case A: Single-chain (`W = 1`) 2-stage reactor invoked with `threads = 4`,
    // against `parallel_plan.lpvm` (NO `step_tag_*`).
    let react_a = LpvmProc::new(
        "react_a",
        vec![],
        vec![TypedReg::new("p0", opt_int.clone())],
        LpvmBody::done(vec![LpvmGoal::PackInr {
            in_val: Some(LpvmVal::IntLit(41)),
            sum_out: TypedReg::new("p0", opt_int.clone()),
        }]),
    );
    let react_b = LpvmProc::new(
        "react_b",
        vec![TypedReg::new("x", PlainType::int())],
        vec![TypedReg::new("p1", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("x"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("y", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("y")),
                sum_out: TypedReg::new("p1", opt_int.clone()),
            },
        ]),
    );
    let mod_w1 = LpvmModule {
        procs: vec![react_a, react_b],
    };
    let plan_w1 = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![1],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 0,
                qualified_name: "a.emit".into(),
                proc_name: "react_a".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 1,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "b.inc".into(),
                proc_name: "react_b".into(),
                level: 1,
                chain_id: 0,
                anc_mask_strict: 1,
                chain_mask: 1,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Port {
                    port_slot: 0,
                    is_linear: false,
                    is_unit_erased: false,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0], vec![1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::from([0])],
        num_chains: 1,
        max_level: 1,
    };
    let harness_w1 = ReactorHarnessSpec {
        step_proc_name: "step_tag_SingleChain".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![ReactorPortSpec {
            name: "res".into(),
            ty: PlainType::int(),
        }],
        parallel_plan: Some(plan_w1),
    };

    let c_w1 = emit_c_module(
        &mod_w1,
        &[],
        &CodegenOptions::default()
            .with_threads(4)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "SingleChain".into(),
                steps: 1,
                harness: Box::new(harness_w1),
            }),
    )
    .expect("emit W=1 with threads=4");
    assert_no_pthread_symbols(&c_w1);
    let r_w1 = compile_and_run_c99_ext("s017_w1_fallback", &[("w1.c", &c_w1)], false, &[]);
    assert_eq!(r_w1.exit_code, 0, "{}", r_w1.stderr);
    assert_eq!(
        r_w1.stdout,
        "OK: SingleChain completed 1 tag step(s) through (0, 0)\n  last output res = Present(42)\n  live_bufs = 0, leaked = 0\n"
    );

    // Case B: `K = 0` empty regular reactions (with a constructive startup).
    let lc_boot = LpvmProc::new(
        "_lifecycle_startup_0",
        vec![],
        vec![TypedReg::new("st0", PlainType::int())],
        LpvmBody::done(vec![LpvmGoal::PrimOp {
            op: "const_int".into(),
            inputs: vec![LpvmVal::IntLit(99)],
            outputs: vec![TypedReg::new("st0", PlainType::int())],
        }]),
    );
    let mod_k0 = LpvmModule {
        procs: vec![lc_boot],
    };
    let plan_k0 = CParallelReactorPlan {
        ports: vec![],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![],
        reactions: vec![],
        reactions_by_level: vec![],
        transitive_ancestors: vec![],
        num_chains: 0,
        max_level: 0,
    };
    let harness_k0 = ReactorHarnessSpec {
        step_proc_name: "step_tag_BootOnly".into(),
        state_slots: vec![ReactorStateSlotSpec {
            qualified_name: "x".into(),
            ty: PlainType::int(),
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
        uses_startup_trig: false,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![],
        parallel_plan: Some(plan_k0),
    };
    let c_k0 = emit_c_module(
        &mod_k0,
        &[],
        &CodegenOptions::default()
            .with_threads(4)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "BootOnly".into(),
                steps: 1,
                harness: Box::new(harness_k0),
            }),
    )
    .expect("emit K=0 with threads=4");
    assert_no_pthread_symbols(&c_k0);
    let r_k0 = compile_and_run_c99_ext("s017_k0_fallback", &[("k0.c", &c_k0)], false, &[]);
    assert_eq!(r_k0.exit_code, 0, "{}", r_k0.stderr);
    assert_eq!(
        r_k0.stdout,
        "OK: BootOnly completed 1 tag step(s) through (0, 0)\n  state x = 99\n  live_bufs = 0, leaked = 0\n"
    );
}

// ============================================================================
// POS-03: `--slab-pool` 10,000-Step Zero Post-Warmup Churn + Oversized/Full-Bucket Fallback
// ============================================================================

#[test]
fn spec_017_pos_03_slab_pool_10000_steps_zero_post_warmup_churn_and_fallback() {
    let bytes = bytes_ty();
    let buf = buf_ty();
    let opt_int = maybe_ty(PlainType::int());
    let list_int = list_int_ty();
    let lam_hdr = b"LAM\x01".to_vec();

    // Exact POS-03 `FrameCounterDaemon` (`10,000` superdense steps):
    // step_tag_FrameCounterDaemon(ticks: Int, startup: 1+1, tick: 1+1, actq_tick: List(Int))
    //   -> (ticks': Int, actq_tick': List(Int), last_tag_byte: 1+Int)
    let on_tick_body = LpvmBody::done(vec![
        LpvmGoal::PrimOp {
            op: "alloc_buf".into(),
            inputs: vec![LpvmVal::reg("ticks")],
            outputs: vec![TypedReg::new("b0", buf.clone())],
        },
        LpvmGoal::PrimOp {
            op: "append_bytes".into(),
            inputs: vec![LpvmVal::reg("b0"), LpvmVal::Bytes(lam_hdr.clone())],
            outputs: vec![TypedReg::new("b1", buf.clone())],
        },
        LpvmGoal::PrimOp {
            op: "freeze_buf".into(),
            inputs: vec![LpvmVal::reg("b1")],
            outputs: vec![TypedReg::new("pkt", bytes.clone())],
        },
        LpvmGoal::PrimOp {
            op: "slice_bytes".into(),
            inputs: vec![
                LpvmVal::reg("pkt"),
                LpvmVal::IntLit(1),
                LpvmVal::IntLit(4),
            ],
            outputs: vec![TypedReg::new("hdr", bytes.clone())],
        },
        LpvmGoal::PrimOp {
            op: "eq_bytes".into(),
            inputs: vec![LpvmVal::reg("hdr"), LpvmVal::Bytes(lam_hdr)],
            outputs: vec![TypedReg::new("eq_ok", PlainType::bool_ty())],
        },
        LpvmGoal::PrimOp {
            op: "get_byte".into(),
            inputs: vec![LpvmVal::reg("pkt"), LpvmVal::IntLit(0)],
            outputs: vec![TypedReg::new("b0_val", PlainType::int())],
        },
        LpvmGoal::PackInr {
            in_val: Some(LpvmVal::reg("b0_val")),
            sum_out: TypedReg::new("out_byte", opt_int.clone()),
        },
        LpvmGoal::PrimOp {
            op: "add_int".into(),
            inputs: vec![LpvmVal::reg("ticks"), LpvmVal::IntLit(1)],
            outputs: vec![TypedReg::new("ticks_next", PlainType::int())],
        },
    ]);
    let on_tick_branch = LpvmBody::switch_cmp(
        on_tick_body.goals,
        CmpOp::Lt,
        LpvmVal::reg("ticks"),
        LpvmVal::IntLit(9998),
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "pack_cons".into(),
                inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                outputs: vec![TypedReg::new("q_out", list_int.clone())],
            },
            LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("ticks_next")],
                outputs: vec![TypedReg::new("ticks_out", PlainType::int())],
            },
        ]),
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "copy_int".into(),
                inputs: vec![LpvmVal::reg("ticks_next")],
                outputs: vec![TypedReg::new("ticks_out", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "pack_nil".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("q_out", list_int.clone())],
            },
        ]),
    );

    let boot_branch = LpvmBody::done(vec![
        LpvmGoal::PrimOp {
            op: "copy_int".into(),
            inputs: vec![LpvmVal::reg("ticks")],
            outputs: vec![TypedReg::new("ticks_out", PlainType::int())],
        },
        LpvmGoal::PrimOp {
            op: "pack_cons".into(),
            inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
            outputs: vec![TypedReg::new("q_out", list_int.clone())],
        },
        LpvmGoal::PackInl {
            in_val: None,
            sum_out: TypedReg::new("out_byte", opt_int.clone()),
        },
    ]);

    let step_daemon = LpvmProc::new(
        "step_tag_FrameCounterDaemon",
        vec![
            TypedReg::new("ticks", PlainType::int()),
            TypedReg::new("trig_s", unit_sum_ty()),
            TypedReg::new("trig_t", unit_sum_ty()),
            TypedReg::new("q_in", list_int.clone()),
        ],
        vec![
            TypedReg::new("ticks_out", PlainType::int()),
            TypedReg::new("q_out", list_int),
            TypedReg::new("out_byte", opt_int),
        ],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::InspectTag {
                    sum_in: "trig_s".into(),
                    tag_out: TypedReg::new("s_tag", PlainType::int()),
                    sum_out: TypedReg::new("_s1", unit_sum_ty()),
                },
                LpvmGoal::InspectTag {
                    sum_in: "trig_t".into(),
                    tag_out: TypedReg::new("t_tag", PlainType::int()),
                    sum_out: TypedReg::new("_t1", unit_sum_ty()),
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("s_tag"),
            LpvmVal::IntLit(1),
            boot_branch,
            on_tick_branch,
        ),
    );

    let daemon_mod = LpvmModule {
        procs: vec![step_daemon],
    };
    let daemon_harness = ReactorHarnessSpec {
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

    let c_pooled = emit_c_module(
        &daemon_mod,
        &[],
        &CodegenOptions::default()
            .with_threads(1)
            .with_slab_pool(true)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "FrameCounterDaemon".into(),
                steps: 10_000,
                harness: Box::new(daemon_harness),
            }),
    )
    .expect("emit POS-03 --slab-pool");
    assert_no_pthread_symbols(&c_pooled);

    let res = compile_and_run_c99_ext(
        "s017_pos03_10k",
        &[("daemon.c", &c_pooled)],
        false,
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(res.exit_code, 0, "{}", res.stderr);
    assert_eq!(
        res.stdout,
        "OK: FrameCounterDaemon completed 10000 tag step(s) through (9999, 0)\n  state ticks = 9999\n  last output last_tag_byte = Present(14)\n  live_bufs = 0, leaked = 0\n"
    );
    assert_eq!(
        res.stderr,
        "LAMINAR EPOCH STATS: sweeps=10000 live_slabs=0 peak_slabs=1 live_words=0 peak_words=5 live_bytes=0 peak_bytes=64 total_alloc=9999 total_freed=9999 pool_hits=19996 pool_misses=2 pool_recycled=19998 pool_cached_slabs=2\n"
    );
    let stats = parse_epoch_and_pool_stats(&res.stderr);
    assert_eq!(stats.pool_misses, Some(2));
    assert_eq!(stats.pool_hits, Some(19_996));
    assert_eq!(stats.pool_recycled, Some(19_998));
    assert_eq!(stats.pool_cached_slabs, Some(2));
    assert_eq!(
        stats.pool_cached_slabs.unwrap() as u64,
        stats.pool_recycled.unwrap() - stats.pool_hits.unwrap()
    );

    // Library-mode deep verification of all 11 classes, oversized (> 4096) fallback,
    // full-bucket (> 64) fallback, `lam_bytes_compact` idempotency, and `lam_rt_pool_drain()`.
    let empty_lib = LpvmModule { procs: vec![] };
    let mut c_lib = emit_c_module(
        &empty_lib,
        &[],
        &CodegenOptions::default()
            .with_slab_pool(true)
            .with_entry_mode(EntryMode::Library),
    )
    .expect("emit slab-pool library");
    c_lib.push_str(
        r#"
int main(void) {
    /* 1. Exercise all 11 power-of-two size classes (4..=4096 words): 1 miss + 1 hit each. */
    for (unsigned cls = 0U; cls < 11U; cls++) {
        size_t w = ((size_t)4U) << cls;
        lam_buf_t b1 = lam_alloc_buf_empty();
        if (w > 4U) {
            lam_buf_reserve(&b1, (int64_t)(w - 4U));
            b1.len = (int64_t)w;
        }
        lam_free_buf(b1);
    }
    lam_rt_pool_drain();
    lam_rt_slab_pool.pool_hits = 0;
    lam_rt_slab_pool.pool_misses = 0;
    lam_rt_slab_pool.pool_recycled = 0;
    lam_rt_slab_pool.node_pool_hits = 0;
    lam_rt_slab_pool.node_pool_misses = 0;

    /* 2. Oversized 8192-word slab bypasses pool cleanly (pool_hits == 0, pool_cached_slabs == 0). */
    size_t cap_big = 0;
    int64_t *big1 = lam_pool_alloc_words(&lam_rt_slab_pool, 8192U, &cap_big, "test");
    if (cap_big != 8192U) { return 10; }
    lam_pool_free_words(&lam_rt_slab_pool, big1, cap_big);
    lam_rt_pool_stats_t s_big = lam_rt_get_pool_stats();
    if (s_big.pool_hits != 0U || s_big.pool_misses != 1U || s_big.pool_cached_slabs != 0U) {
        return 11;
    }

    /* 3. Full-bucket (> 64 slabs in class 0) caps cache strictly at 64 and frees excess cleanly. */
    lam_buf_t burst[80];
    for (size_t i = 0U; i < 80U; i++) {
        burst[i] = lam_alloc_buf_empty();
    }
    for (size_t i = 0U; i < 80U; i++) {
        lam_free_buf(burst[i]);
    }
    lam_rt_pool_stats_t s_burst = lam_rt_get_pool_stats();
    if (s_burst.pool_cached_slabs != 64U || s_burst.pool_recycled != 64U) {
        return 12;
    }

    /* 4. `lam_bytes_compact` idempotency on pooled 4-word slab (word_len = 3, cap_words = 4). */
    lam_buf_t bf = lam_alloc_buf_seed(1);
    bf = lam_append_int(bf, 2);
    bf = lam_append_int(bf, 3);
    lam_bytes_t fr = lam_freeze_buf(bf);
    lam_bytes_t c1 = lam_bytes_compact(fr);
    if (c1.data != fr.data || c1.slab != fr.slab) {
        return 13;
    }

    /* 5. `lam_rt_release_frozen` + `lam_rt_pool_drain` resets cached counts to zero. */
    lam_rt_release_frozen();
    lam_rt_pool_drain();
    lam_rt_pool_stats_t s_end = lam_rt_get_pool_stats();
    if (s_end.pool_cached_slabs != 0U || s_end.node_cached != 0U) {
        return 14;
    }
    printf("POOL_UNIT_OK\n");
    return 0;
}
"#,
    );
    let r_lib = compile_and_run_c99_ext("s017_pool_unit", &[("pool_unit.c", &c_lib)], false, &[]);
    assert_eq!(r_lib.exit_code, 0, "pool unit failed: {}", r_lib.stderr);
    assert_eq!(r_lib.stdout, "POOL_UNIT_OK\n");
}

// ============================================================================
// POS-04: Combined `--threads 4 --slab-pool` 2,000-Step Multi-Core Header Cache
// + Cross-Worker Linear `Buf` Handoff Rebalance
// ============================================================================

#[test]
fn spec_017_pos_04_combined_threads_4_slab_pool_2000_steps_race_free_and_rebalance() {
    let bytes = bytes_ty();
    let buf = buf_ty();
    let state_ty = PlainType::tensor(PlainType::int(), bytes.clone());
    let opt_bytes = maybe_ty(bytes.clone());
    let list_int = list_int_ty();
    let lam_hdr = b"LAM\x01".to_vec();
    let block64 =
        b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".to_vec();

    // fill_blocks(b: Buf, blocks: Int) -> Buf (appends 16 * 64 = 1024 words)
    let fill_blocks = LpvmProc::new(
        "fill_blocks",
        vec![
            TypedReg::new("b", buf.clone()),
            TypedReg::new("blocks", PlainType::int()),
        ],
        vec![TypedReg::new("b_out", buf.clone())],
        LpvmBody::switch_cmp(
            vec![],
            CmpOp::Eq,
            LpvmVal::reg("blocks"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![LpvmGoal::PrimOp {
                op: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b"), LpvmVal::Bytes(vec![])],
                outputs: vec![TypedReg::new("b_out", buf.clone())],
            }]),
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "append_bytes".into(),
                    inputs: vec![LpvmVal::reg("b"), LpvmVal::Bytes(block64)],
                    outputs: vec![TypedReg::new("b1", buf.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "sub_int".into(),
                    inputs: vec![LpvmVal::reg("blocks"), LpvmVal::IntLit(1)],
                    outputs: vec![TypedReg::new("rem", PlainType::int())],
                },
                LpvmGoal::Call {
                    callee: "fill_blocks".into(),
                    inputs: vec![LpvmVal::reg("b1"), LpvmVal::reg("rem")],
                    outputs: vec![TypedReg::new("b_out", buf.clone())],
                },
            ]),
        ),
    );

    let make_boot = |name: &str| {
        LpvmProc::new(
            name,
            vec![TypedReg::new("q_in", list_int.clone())],
            vec![
                TypedReg::new("st_out", state_ty.clone()),
                TypedReg::new("q_out", list_int.clone()),
            ],
            LpvmBody::done(vec![
                LpvmGoal::PackPair {
                    left: LpvmVal::IntLit(0),
                    right: LpvmVal::Bytes(vec![]),
                    pair_out: TypedReg::new("st_out", state_ty.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                    outputs: vec![TypedReg::new("q_out", list_int.clone())],
                },
            ]),
        )
    };

    let make_ingest = |name: &str| {
        let prefix_goals = vec![
            LpvmGoal::UnpackPair {
                pair_in: "st_in".into(),
                left_out: TypedReg::new("n", PlainType::int()),
                right_out: TypedReg::new("_prev", bytes.clone()),
            },
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("b0", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "append_bytes".into(),
                inputs: vec![LpvmVal::reg("b0"), LpvmVal::Bytes(lam_hdr.clone())],
                outputs: vec![TypedReg::new("b1", buf.clone())],
            },
            LpvmGoal::Call {
                callee: "fill_blocks".into(),
                inputs: vec![LpvmVal::reg("b1"), LpvmVal::IntLit(16)],
                outputs: vec![TypedReg::new("b2", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "freeze_buf".into(),
                inputs: vec![LpvmVal::reg("b2")],
                outputs: vec![TypedReg::new("big", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "slice_bytes".into(),
                inputs: vec![
                    LpvmVal::reg("big"),
                    LpvmVal::IntLit(0),
                    LpvmVal::IntLit(4),
                ],
                outputs: vec![TypedReg::new("sl", bytes.clone())],
            },
            LpvmGoal::PrimOp {
                op: "compact_bytes".into(),
                inputs: vec![LpvmVal::reg("sl")],
                outputs: vec![TypedReg::new("h", bytes.clone())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("h")),
                sum_out: TypedReg::new("hdr_out", opt_bytes.clone()),
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::reg("n"), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("n1", PlainType::int())],
            },
            LpvmGoal::PackPair {
                left: LpvmVal::reg("n1"),
                right: LpvmVal::reg("h"),
                pair_out: TypedReg::new("st_out", state_ty.clone()),
            },
        ];
        LpvmProc::new(
            name,
            vec![
                TypedReg::new("st_in", state_ty.clone()),
                TypedReg::new("q_in", list_int.clone()),
            ],
            vec![
                TypedReg::new("st_out", state_ty.clone()),
                TypedReg::new("hdr_out", opt_bytes.clone()),
                TypedReg::new("q_out", list_int.clone()),
            ],
            LpvmBody::switch_cmp(
                prefix_goals,
                CmpOp::Lt,
                LpvmVal::reg("n"),
                LpvmVal::IntLit(1998),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                    outputs: vec![TypedReg::new("q_out", list_int.clone())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "pack_nil".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("q_out", list_int.clone())],
                }]),
            ),
        )
    };

    let lc_a = make_boot("_lifecycle_startup_0");
    let lc_b = make_boot("_lifecycle_startup_1");
    let rx_a = make_ingest("react_a_ingest");
    let rx_b = make_ingest("react_b_ingest");

    // Sequential `step_tag_ParallelHeaderCache` for differential `1`-vs-`4` comparison.
    let step_tag = LpvmProc::new(
        "step_tag_ParallelHeaderCache",
        vec![
            TypedReg::new("sa", state_ty.clone()),
            TypedReg::new("sb", state_ty.clone()),
            TypedReg::new("ta", unit_sum_ty()),
            TypedReg::new("tb", unit_sum_ty()),
            TypedReg::new("qa", list_int.clone()),
            TypedReg::new("qb", list_int.clone()),
        ],
        vec![
            TypedReg::new("sa_out", state_ty.clone()),
            TypedReg::new("sb_out", state_ty.clone()),
            TypedReg::new("qa_out", list_int.clone()),
            TypedReg::new("qb_out", list_int.clone()),
            TypedReg::new("ha", opt_bytes.clone()),
            TypedReg::new("hb", opt_bytes.clone()),
        ],
        LpvmBody::switch_cmp(
            vec![
                LpvmGoal::InspectTag {
                    sum_in: "ta".into(),
                    tag_out: TypedReg::new("ta_tag", PlainType::int()),
                    sum_out: TypedReg::new("_ta", unit_sum_ty()),
                },
                LpvmGoal::InspectTag {
                    sum_in: "tb".into(),
                    tag_out: TypedReg::new("_tb_tag", PlainType::int()),
                    sum_out: TypedReg::new("_tb", unit_sum_ty()),
                },
            ],
            CmpOp::Eq,
            LpvmVal::reg("ta_tag"),
            LpvmVal::IntLit(0),
            LpvmBody::done(vec![
                LpvmGoal::UnpackPair {
                    pair_in: "sa".into(),
                    left_out: TypedReg::new("san", PlainType::int()),
                    right_out: TypedReg::new("sab", bytes.clone()),
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::reg("san"),
                    right: LpvmVal::reg("sab"),
                    pair_out: TypedReg::new("sa_out", state_ty.clone()),
                },
                LpvmGoal::UnpackPair {
                    pair_in: "sb".into(),
                    left_out: TypedReg::new("sbn", PlainType::int()),
                    right_out: TypedReg::new("sbb", bytes.clone()),
                },
                LpvmGoal::PackPair {
                    left: LpvmVal::reg("sbn"),
                    right: LpvmVal::reg("sbb"),
                    pair_out: TypedReg::new("sb_out", state_ty.clone()),
                },
                LpvmGoal::PrimOp {
                    op: "pack_nil".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("qa_out", list_int.clone())],
                },
                LpvmGoal::PrimOp {
                    op: "pack_nil".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("qb_out", list_int.clone())],
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("ha", opt_bytes.clone()),
                },
                LpvmGoal::PackInl {
                    in_val: None,
                    sum_out: TypedReg::new("hb", opt_bytes.clone()),
                },
            ]),
            LpvmBody::done(vec![
                LpvmGoal::Call {
                    callee: "react_a_ingest".into(),
                    inputs: vec![LpvmVal::reg("sa"), LpvmVal::reg("qa")],
                    outputs: vec![
                        TypedReg::new("sa_out", state_ty.clone()),
                        TypedReg::new("ha", opt_bytes.clone()),
                        TypedReg::new("qa_out", list_int.clone()),
                    ],
                },
                LpvmGoal::Call {
                    callee: "react_b_ingest".into(),
                    inputs: vec![LpvmVal::reg("sb"), LpvmVal::reg("qb")],
                    outputs: vec![
                        TypedReg::new("sb_out", state_ty.clone()),
                        TypedReg::new("hb", opt_bytes.clone()),
                        TypedReg::new("qb_out", list_int.clone()),
                    ],
                },
            ]),
        ),
    );

    let seq_mod = LpvmModule {
        procs: vec![
            fill_blocks.clone(),
            lc_a.clone(),
            lc_b.clone(),
            rx_a.clone(),
            rx_b.clone(),
            step_tag,
        ],
    };
    let par_mod = LpvmModule {
        procs: vec![fill_blocks, lc_a, lc_b, rx_a, rx_b],
    };

    let plan = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec { ty: bytes.clone() },
            CParallelPortSpec { ty: bytes.clone() },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![0, 1],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 2,
                qualified_name: "a.ingest".into(),
                proc_name: "react_a_ingest".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: Some(0),
                triggers: vec![CParallelTriggerSource::Action {
                    action_slot: 0,
                    is_linear: false,
                    is_unit_erased: true,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![0],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 3,
                qualified_name: "b.ingest".into(),
                proc_name: "react_b_ingest".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: Some(1),
                triggers: vec![CParallelTriggerSource::Action {
                    action_slot: 1,
                    is_linear: false,
                    is_unit_erased: true,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![1],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };

    let make_harness = |with_plan: bool| ReactorHarnessSpec {
        step_proc_name: "step_tag_ParallelHeaderCache".into(),
        state_slots: vec![
            ReactorStateSlotSpec {
                qualified_name: "a.cached".into(),
                ty: state_ty.clone(),
                initial: None,
                constructed_at_startup: true,
            },
            ReactorStateSlotSpec {
                qualified_name: "b.cached".into(),
                ty: state_ty.clone(),
                initial: None,
                constructed_at_startup: true,
            },
        ],
        constructive_startups: vec![
            LifecycleCallSpec {
                proc_name: "_lifecycle_startup_0".into(),
                state_slot: Some(0),
                takes_state_in: false,
                produces_state_out: true,
                source_port_types: vec![],
                multi_writer_effect_types: vec![],
                effect_out_types: vec![],
                scheduled_action_indices: vec![0],
            },
            LifecycleCallSpec {
                proc_name: "_lifecycle_startup_1".into(),
                state_slot: Some(1),
                takes_state_in: false,
                produces_state_out: true,
                source_port_types: vec![],
                multi_writer_effect_types: vec![],
                effect_out_types: vec![],
                scheduled_action_indices: vec![1],
            },
        ],
        destructive_shutdowns: vec![],
        uses_startup_trig: false,
        uses_shutdown_trig: false,
        triggered_actions: vec![
            ReactorActionSpec {
                qualified_name: "a.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
            ReactorActionSpec {
                qualified_name: "b.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        scheduled_actions: vec![
            ReactorActionSpec {
                qualified_name: "a.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
            ReactorActionSpec {
                qualified_name: "b.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "hdr_a".into(),
                ty: bytes.clone(),
            },
            ReactorPortSpec {
                name: "hdr_b".into(),
                ty: bytes.clone(),
            },
        ],
        parallel_plan: with_plan.then(|| plan.clone()),
    };

    let expected_stdout = "OK: ParallelHeaderCache completed 2000 tag step(s) through (1999, 0)\n  state a.cached = (1999, b\"LAM\\x01\")\n  state b.cached = (1999, b\"LAM\\x01\")\n  last output hdr_a = Present(b\"LAM\\x01\")\n  last output hdr_b = Present(b\"LAM\\x01\")\n  live_bufs = 0, leaked = 0\n";

    for (threads, slab_pool) in [(1usize, false), (1, true), (4, false), (4, true)] {
        let is_par = threads >= 2;
        let c_src = emit_c_module(
            if is_par { &par_mod } else { &seq_mod },
            &[],
            &CodegenOptions::default()
                .with_threads(threads)
                .with_slab_pool(slab_pool)
                .with_entry_mode(EntryMode::ReactorSteps {
                    reactor: "ParallelHeaderCache".into(),
                    steps: 2000,
                    harness: Box::new(make_harness(is_par)),
                }),
        )
        .expect("emit POS-04");
        if !is_par {
            assert_no_pthread_symbols(&c_src);
        }
        let res = compile_and_run_c99_ext(
            &format!("s017_pos04_t{threads}_p{slab_pool}"),
            &[("cache.c", &c_src)],
            is_par,
            &[("LAMINAR_TRACE_EPOCHS", "1")],
        );
        assert_eq!(res.exit_code, 0, "t={threads} pool={slab_pool}: {}", res.stderr);
        assert_eq!(res.stdout, expected_stdout);

        let st = parse_epoch_and_pool_stats(&res.stderr);
        assert_eq!(st.sweeps, 2000);
        assert_eq!(st.live_slabs, 2);
        assert_eq!(st.live_words, 8);
        assert_eq!(st.live_bytes, 64);
        assert_eq!(st.total_alloc, 7996);
        assert_eq!(st.total_freed, 7994);
        if slab_pool {
            let hits = st.pool_hits.expect("pool_hits");
            let misses = st.pool_misses.expect("pool_misses");
            let recycled = st.pool_recycled.expect("pool_recycled");
            let cached = st.pool_cached_slabs.expect("pool_cached_slabs");
            assert!(
                misses <= 22,
                "expected bounded warmup pool_misses <= 2 * 11 = 22 (Spec 017 POS-04), got {misses} (hits={hits})"
            );
            assert!(
                hits > 27_000,
                "expected > 27,000 steady-state pool_hits across 2000 tags, got {hits}"
            );
            assert_eq!(
                cached as u64,
                recycled - hits,
                "pool conservation law violated: cached={cached}, recycled={recycled}, hits={hits}"
            );
        } else {
            assert!(st.pool_hits.is_none());
            assert!(st.pool_misses.is_none());
        }
    }

    // Cross-worker linear `Buf` handoff rebalance test (`specs/017` §3.4):
    // 2 parallel `prod -> cons` pipelines stepping 500 tags under `--threads 4 --slab-pool`,
    // where producers allocate `Buf`s and consumers free them via `checksum_and_free`.
    let opt_buf = maybe_ty(buf.clone());
    let opt_int = maybe_ty(PlainType::int());
    let make_prod = |name: &str| {
        LpvmProc::new(
            name,
            vec![
                TypedReg::new("cnt", PlainType::int()),
                TypedReg::new("q_in", list_int.clone()),
            ],
            vec![
                TypedReg::new("cnt_out", PlainType::int()),
                TypedReg::new("pkt_out", opt_buf.clone()),
                TypedReg::new("q_out", list_int.clone()),
            ],
            LpvmBody::switch_cmp(
                vec![
                    LpvmGoal::PrimOp {
                        op: "alloc_buf".into(),
                        inputs: vec![LpvmVal::reg("cnt")],
                        outputs: vec![TypedReg::new("b0", buf.clone())],
                    },
                    LpvmGoal::PrimOp {
                        op: "append_int".into(),
                        inputs: vec![LpvmVal::reg("b0"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("b1", buf.clone())],
                    },
                    LpvmGoal::PackInr {
                        in_val: Some(LpvmVal::reg("b1")),
                        sum_out: TypedReg::new("pkt_out", opt_buf.clone()),
                    },
                    LpvmGoal::PrimOp {
                        op: "add_int".into(),
                        inputs: vec![LpvmVal::reg("cnt"), LpvmVal::IntLit(1)],
                        outputs: vec![TypedReg::new("cnt_out", PlainType::int())],
                    },
                ],
                CmpOp::Lt,
                LpvmVal::reg("cnt"),
                LpvmVal::IntLit(499),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "pack_cons".into(),
                    inputs: vec![LpvmVal::IntLit(0), LpvmVal::reg("q_in")],
                    outputs: vec![TypedReg::new("q_out", list_int.clone())],
                }]),
                LpvmBody::done(vec![LpvmGoal::PrimOp {
                    op: "pack_nil".into(),
                    inputs: vec![],
                    outputs: vec![TypedReg::new("q_out", list_int.clone())],
                }]),
            ),
        )
    };
    let make_cons = |name: &str| {
        LpvmProc::new(
            name,
            vec![TypedReg::new("b", buf.clone())],
            vec![TypedReg::new("out", opt_int.clone())],
            LpvmBody::done(vec![
                LpvmGoal::PrimOp {
                    op: "checksum_and_free".into(),
                    inputs: vec![LpvmVal::reg("b")],
                    outputs: vec![TypedReg::new("s", PlainType::int())],
                },
                LpvmGoal::PackInr {
                    in_val: Some(LpvmVal::reg("s")),
                    sum_out: TypedReg::new("out", opt_int.clone()),
                },
            ]),
        )
    };
    let handoff_mod = LpvmModule {
        procs: vec![
            make_prod("react_pa"),
            make_prod("react_pb"),
            make_cons("react_ca"),
            make_cons("react_cb"),
        ],
    };
    let handoff_plan = CParallelReactorPlan {
        ports: vec![
            CParallelPortSpec { ty: buf.clone() },
            CParallelPortSpec { ty: buf },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
            CParallelPortSpec {
                ty: PlainType::int(),
            },
        ],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![2, 3],
        reactions: vec![
            CParallelReactionSpec {
                topo_rank: 0,
                reaction_id: 0,
                qualified_name: "pa.emit".into(),
                proc_name: "react_pa".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: Some(0),
                triggers: vec![
                    CParallelTriggerSource::Startup,
                    CParallelTriggerSource::Action {
                        action_slot: 0,
                        is_linear: false,
                        is_unit_erased: true,
                    },
                ],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: true,
                }],
                scheduled_action_slots: vec![0],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "pb.emit".into(),
                proc_name: "react_pb".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: Some(1),
                triggers: vec![
                    CParallelTriggerSource::Startup,
                    CParallelTriggerSource::Action {
                        action_slot: 1,
                        is_linear: false,
                        is_unit_erased: true,
                    },
                ],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: true,
                }],
                scheduled_action_slots: vec![1],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 2,
                reaction_id: 2,
                qualified_name: "ca.sink".into(),
                proc_name: "react_ca".into(),
                level: 1,
                chain_id: 0,
                anc_mask_strict: 0b01,
                chain_mask: 0b01,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Port {
                    port_slot: 0,
                    is_linear: true,
                    is_unit_erased: false,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 2,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 3,
                reaction_id: 3,
                qualified_name: "cb.sink".into(),
                proc_name: "react_cb".into(),
                level: 1,
                chain_id: 1,
                anc_mask_strict: 0b10,
                chain_mask: 0b10,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Port {
                    port_slot: 1,
                    is_linear: true,
                    is_unit_erased: false,
                }],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 3,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1], vec![2, 3]],
        transitive_ancestors: vec![
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::from([0]),
            BTreeSet::from([1]),
        ],
        num_chains: 2,
        max_level: 1,
    };
    // Note: `react_pa` and `react_pb` take 2 triggers (`Startup` + `Action`), so update their input arity!
    let mut handoff_mod_2trig = handoff_mod;
    for p in &mut handoff_mod_2trig.procs[..2] {
        p.inputs.insert(1, TypedReg::new("_t_s", unit_sum_ty()));
        p.inputs.insert(2, TypedReg::new("_t_a", unit_sum_ty()));
    }
    let handoff_harness = ReactorHarnessSpec {
        step_proc_name: "step_tag_Handoff".into(),
        state_slots: vec![
            ReactorStateSlotSpec {
                qualified_name: "pa.cnt".into(),
                ty: PlainType::int(),
                initial: Some(CInitVal::Int(0)),
                constructed_at_startup: false,
            },
            ReactorStateSlotSpec {
                qualified_name: "pb.cnt".into(),
                ty: PlainType::int(),
                initial: Some(CInitVal::Int(0)),
                constructed_at_startup: false,
            },
        ],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![
            ReactorActionSpec {
                qualified_name: "pa.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
            ReactorActionSpec {
                qualified_name: "pb.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        scheduled_actions: vec![
            ReactorActionSpec {
                qualified_name: "pa.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
            ReactorActionSpec {
                qualified_name: "pb.tick".into(),
                payload_ty: PlainType::unit(),
                min_delay: 1,
                min_spacing: 0,
                policy: CSpacingPolicy::Defer,
            },
        ],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "out_a".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "out_b".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: Some(handoff_plan),
    };
    let c_ho = emit_c_module(
        &handoff_mod_2trig,
        &[],
        &CodegenOptions::default()
            .with_threads(4)
            .with_slab_pool(true)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "Handoff".into(),
                steps: 500,
                harness: Box::new(handoff_harness),
            }),
    )
    .expect("emit handoff");
    let r_ho = compile_and_run_c99_ext(
        "s017_handoff_rebalance",
        &[("handoff.c", &c_ho)],
        true,
        &[("LAMINAR_TRACE_EPOCHS", "1")],
    );
    assert_eq!(r_ho.exit_code, 0, "handoff failed: {}", r_ho.stderr);
    assert_eq!(
        r_ho.stdout,
        "OK: Handoff completed 500 tag step(s) through (499, 0)\n  state pa.cnt = 500\n  state pb.cnt = 500\n  last output out_a = Present(500)\n  last output out_b = Present(500)\n  live_bufs = 0, leaked = 0\n"
    );
    let st_ho = parse_epoch_and_pool_stats(&r_ho.stderr);
    let ho_hits = st_ho.pool_hits.expect("pool_hits");
    let ho_misses = st_ho.pool_misses.expect("pool_misses");
    let ho_rec = st_ho.pool_recycled.expect("pool_recycled");
    let ho_cached = st_ho.pool_cached_slabs.expect("pool_cached_slabs");
    assert!(
        ho_misses <= 4,
        "cross-worker handoff rebalance should keep misses <= 4, got {ho_misses} (hits={ho_hits})"
    );
    assert_eq!(ho_hits + ho_misses, 1000);
    assert_eq!(ho_cached as u64, ho_rec - ho_hits);
}

// ============================================================================
// NEG-04: Deterministic Parallel Trap Ordering (`earliest_fault_rank` via `jmp_buf`)
// & Re-Entrant `lam_rt_epoch_reclaim()` Trap Inside Parallel Worker
// ============================================================================

#[test]
fn spec_017_neg_04_deterministic_earliest_fault_rank_and_reentrant_worker_trap() {
    let buf = buf_ty();
    let opt_int = maybe_ty(PlainType::int());

    // Case A: `rank 0` allocates a Buf (freed before trapping to verify safe fatal teardown),
    // spins 100,000 iterations, then overflows `INT64_MAX + 1`;
    // `rank 1` traps IMMEDIATELY on `10 / 0`!
    // `rank 0` MUST ALWAYS win deterministically across parallel workers!
    let react_first = LpvmProc::new(
        "react_first_run",
        vec![],
        vec![TypedReg::new("o0", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "alloc_buf".into(),
                inputs: vec![LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("b", buf.clone())],
            },
            LpvmGoal::PrimOp {
                op: "free_buf".into(),
                inputs: vec![LpvmVal::reg("b")],
                outputs: vec![],
            },
            LpvmGoal::Call {
                callee: "spin_delay".into(),
                inputs: vec![LpvmVal::IntLit(100_000)],
                outputs: vec![TypedReg::new("_z", PlainType::int())],
            },
            LpvmGoal::PrimOp {
                op: "add_int".into(),
                inputs: vec![LpvmVal::IntLit(i64::MAX), LpvmVal::IntLit(1)],
                outputs: vec![TypedReg::new("ov", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("ov")),
                sum_out: TypedReg::new("o0", opt_int.clone()),
            },
        ]),
    );
    let react_second = LpvmProc::new(
        "react_second_run",
        vec![],
        vec![TypedReg::new("o1", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "div_int".into(),
                inputs: vec![LpvmVal::IntLit(10), LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("q", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("q")),
                sum_out: TypedReg::new("o1", opt_int.clone()),
            },
        ]),
    );
    let step_trap = LpvmProc::new(
        "step_tag_TrapPair",
        vec![TypedReg::new("st", unit_sum_ty())],
        vec![
            TypedReg::new("o0", opt_int.clone()),
            TypedReg::new("o1", opt_int.clone()),
        ],
        LpvmBody::done(vec![
            LpvmGoal::InspectTag {
                sum_in: "st".into(),
                tag_out: TypedReg::new("_t", PlainType::int()),
                sum_out: TypedReg::new("_s", unit_sum_ty()),
            },
            LpvmGoal::Call {
                callee: "react_first_run".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("o0", opt_int.clone())],
            },
            LpvmGoal::Call {
                callee: "react_second_run".into(),
                inputs: vec![],
                outputs: vec![TypedReg::new("o1", opt_int.clone())],
            },
        ]),
    );

    let plan_trap = CParallelReactorPlan {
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
                qualified_name: "first.run".into(),
                proc_name: "react_first_run".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "second.run".into(),
                proc_name: "react_second_run".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };

    let make_trap_harness = |with_plan: bool| ReactorHarnessSpec {
        step_proc_name: "step_tag_TrapPair".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "a".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "b".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: with_plan.then(|| plan_trap.clone()),
    };

    let seq_mod = LpvmModule {
        procs: vec![
            make_spin_delay_proc(),
            react_first.clone(),
            react_second.clone(),
            step_trap,
        ],
    };
    let par_mod = LpvmModule {
        procs: vec![make_spin_delay_proc(), react_first, react_second],
    };

    let c1 = emit_c_module(
        &seq_mod,
        &[],
        &CodegenOptions::default()
            .with_threads(1)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "TrapPair".into(),
                steps: 1,
                harness: Box::new(make_trap_harness(false)),
            }),
    )
    .expect("emit trap t=1");
    let r1 = compile_and_run_c99_ext("s017_neg04_t1", &[("trap.c", &c1)], false, &[]);
    assert_eq!(r1.exit_code, 1);
    assert!(r1.stdout.is_empty());
    assert_eq!(
        r1.stderr,
        "LAMINAR RUNTIME TRAP [overflow]: integer overflow in `add_int` inside `react_first_run`\n"
    );

    for slab_pool in [false, true] {
        let cp = emit_c_module(
            &par_mod,
            &[],
            &CodegenOptions::default()
                .with_threads(4)
                .with_slab_pool(slab_pool)
                .with_entry_mode(EntryMode::ReactorSteps {
                    reactor: "TrapPair".into(),
                    steps: 1,
                    harness: Box::new(make_trap_harness(true)),
                }),
        )
        .expect("emit trap parallel");
        let rp = compile_and_run_c99_ext(
            &format!("s017_neg04_t4_p{slab_pool}"),
            &[("trap.c", &cp)],
            true,
            &[],
        );
        assert_eq!(rp.exit_code, 1);
        assert!(rp.stdout.is_empty());
        assert_eq!(
            rp.stderr, r1.stderr,
            "earliest_fault_rank must report rank-0 overflow trap even when rank-1 div_by_zero traps earlier"
        );
    }

    // Case B: Re-entrant `lam_rt_epoch_reclaim()` called from a foreign C callback on a worker thread.
    let ext_reent = CodegenExtern {
        name: "bad_reclaim".into(),
        inputs: vec![PlainType::int()],
        outputs: vec![PlainType::int()],
        span: Span::point("reent.lam", 1, 1),
    };
    let rx_ok = LpvmProc::new(
        "react_ok",
        vec![],
        vec![TypedReg::new("o0", opt_int.clone())],
        LpvmBody::done(vec![LpvmGoal::PackInr {
            in_val: Some(LpvmVal::IntLit(1)),
            sum_out: TypedReg::new("o0", opt_int.clone()),
        }]),
    );
    let rx_bad = LpvmProc::new(
        "react_bad",
        vec![],
        vec![TypedReg::new("o1", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "bad_reclaim".into(),
                inputs: vec![LpvmVal::IntLit(0)],
                outputs: vec![TypedReg::new("v", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("v")),
                sum_out: TypedReg::new("o1", opt_int.clone()),
            },
        ]),
    );
    let mod_reent = LpvmModule {
        procs: vec![rx_ok, rx_bad],
    };
    let plan_reent = CParallelReactorPlan {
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
                qualified_name: "ok.run".into(),
                proc_name: "react_ok".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "bad.run".into(),
                proc_name: "react_bad".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::from(["bad_reclaim".into()]),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };
    let harness_reent = ReactorHarnessSpec {
        step_proc_name: "step_tag_Reent".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "a".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "b".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: Some(plan_reent),
    };
    let mut c_reent = emit_c_module(
        &mod_reent,
        &[ext_reent],
        &CodegenOptions::default()
            .with_threads(2)
            .with_extern_parallel_attr(
                "bad_reclaim",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::Pure,
                },
            )
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "Reent".into(),
                steps: 1,
                harness: Box::new(harness_reent),
            }),
    )
    .expect("emit reentrant worker test");
    c_reent.push_str(
        r#"
int64_t lam_ext_bad_reclaim(int64_t x) {
    (void)x;
    (void)lam_rt_epoch_reclaim();
    return INT64_C(0);
}
"#,
    );
    let r_reent = compile_and_run_c99_ext("s017_neg04_reent", &[("reent.c", &c_reent)], true, &[]);
    assert_eq!(r_reent.exit_code, 1);
    assert!(r_reent.stdout.is_empty());
    assert_eq!(
        r_reent.stderr,
        "LAMINAR RUNTIME TRAP [epoch_reentrant]: `lam_rt_epoch_reclaim` called while a reactor step is active (depth=1); reclaim only at quiescent tag boundaries\n"
    );
}

// ============================================================================
// NEG-01, NEG-02, NEG-03: Validation Rejections (`E-SCHED-INVALID-THREADS`,
// `E-CODEGEN-*`, `E-FFI-NOT-THREAD-SAFE`, `E-FFI-PARALLEL-EFFECT-RACE`)
// ============================================================================

#[test]
fn spec_017_neg_01_02_03_all_validation_rejections() {
    let sp = Span::point("unsafe_ffi_router.lam", 2, 1);
    let opt_int = maybe_ty(PlainType::int());

    let ext_crc = CodegenExtern {
        name: "crc32_buf".into(),
        inputs: vec![PlainType::int()],
        outputs: vec![PlainType::int()],
        span: sp.clone(),
    };
    let ext_audit = CodegenExtern {
        name: "record_audit_seq".into(),
        inputs: vec![PlainType::int()],
        outputs: vec![PlainType::int()],
        span: Span::point("effect_race.lam", 1, 1),
    };

    let rx_left = LpvmProc::new(
        "react_left_run",
        vec![],
        vec![TypedReg::new("o0", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "crc32_buf".into(),
                inputs: vec![LpvmVal::IntLit(42)],
                outputs: vec![TypedReg::new("c", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("c")),
                sum_out: TypedReg::new("o0", opt_int.clone()),
            },
        ]),
    );
    let rx_right = LpvmProc::new(
        "react_right_run",
        vec![],
        vec![TypedReg::new("o1", opt_int.clone())],
        LpvmBody::done(vec![LpvmGoal::PackInr {
            in_val: Some(LpvmVal::IntLit(7)),
            sum_out: TypedReg::new("o1", opt_int.clone()),
        }]),
    );
    let mod_ffi = LpvmModule {
        procs: vec![rx_left, rx_right],
    };

    // NEG-01A: `threads = 0` and `threads = 257` -> `E-SCHED-INVALID-THREADS`
    for bad_t in [0usize, 257usize] {
        let errs = emit_c_module(&mod_ffi, std::slice::from_ref(&ext_crc), &CodegenOptions::default().with_threads(bad_t))
            .unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == E_SCHED_INVALID_THREADS),
            "expected E-SCHED-INVALID-THREADS for threads={bad_t}: {errs:?}"
        );
    }

    // NEG-01B: `threads = 2` on `Library`, `ProcEntry`, or `ReactorSteps` with `parallel_plan: None` -> `E-CODEGEN-UNSUPPORTED`
    let e_lib = emit_c_module(
        &mod_ffi,
        std::slice::from_ref(&ext_crc),
        &CodegenOptions::default().with_threads(2),
    )
    .unwrap_err();
    assert_eq!(e_lib[0].code, E_CODEGEN_UNSUPPORTED);

    let e_proc = emit_c_module(
        &mod_ffi,
        std::slice::from_ref(&ext_crc),
        &CodegenOptions::default()
            .with_threads(2)
            .with_entry_mode(EntryMode::ProcEntry {
                entry: "react_right_run".into(),
                args: vec![],
            }),
    )
    .unwrap_err();
    assert_eq!(e_proc[0].code, E_CODEGEN_UNSUPPORTED);

    let e_no_plan = emit_c_module(
        &mod_ffi,
        std::slice::from_ref(&ext_crc),
        &CodegenOptions::default()
            .with_threads(2)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "FfiRouter".into(),
                steps: 1,
                harness: Box::new(ReactorHarnessSpec {
                    step_proc_name: "step_tag_FfiRouter".into(),
                    state_slots: vec![],
                    constructive_startups: vec![],
                    destructive_shutdowns: vec![],
                    uses_startup_trig: true,
                    uses_shutdown_trig: false,
                    triggered_actions: vec![],
                    scheduled_actions: vec![],
                    root_inputs: vec![],
                    root_outputs: vec![],
                    parallel_plan: None,
                }),
            }),
    )
    .unwrap_err();
    assert_eq!(e_no_plan[0].code, E_CODEGEN_UNSUPPORTED);

    // NEG-01C: Missing `react_*` proc -> `E-CODEGEN-ENTRY-NOT-FOUND`; OOB slot / ABI mismatch -> `E-CODEGEN-UNSUPPORTED`
    let bad_plan_missing = CParallelReactorPlan {
        ports: vec![CParallelPortSpec {
            ty: PlainType::int(),
        }],
        root_input_port_slots: vec![],
        root_output_port_slots: vec![0],
        reactions: vec![CParallelReactionSpec {
            topo_rank: 0,
            reaction_id: 0,
            qualified_name: "missing.run".into(),
            proc_name: "react_missing".into(),
            level: 0,
            chain_id: 0,
            anc_mask_strict: 0,
            chain_mask: 1,
            state_slot: None,
            triggers: vec![CParallelTriggerSource::Startup],
            sources: vec![],
            effects: vec![CParallelEffectTarget {
                port_slot: 0,
                is_multi_writer_shared: false,
                is_linear: false,
            }],
            scheduled_action_slots: vec![],
            reachable_externs: BTreeSet::new(),
        }],
        reactions_by_level: vec![vec![0]],
        transitive_ancestors: vec![BTreeSet::new()],
        num_chains: 1,
        max_level: 0,
    };
    let e_missing = emit_c_module(
        &mod_ffi,
        std::slice::from_ref(&ext_crc),
        &CodegenOptions::default()
            .with_threads(2)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "MissingRx".into(),
                steps: 1,
                harness: Box::new(ReactorHarnessSpec {
                    step_proc_name: "step_tag_MissingRx".into(),
                    state_slots: vec![],
                    constructive_startups: vec![],
                    destructive_shutdowns: vec![],
                    uses_startup_trig: true,
                    uses_shutdown_trig: false,
                    triggered_actions: vec![],
                    scheduled_actions: vec![],
                    root_inputs: vec![],
                    root_outputs: vec![ReactorPortSpec {
                        name: "x".into(),
                        ty: PlainType::int(),
                    }],
                    parallel_plan: Some(bad_plan_missing),
                }),
            }),
    )
    .unwrap_err();
    assert_eq!(e_missing[0].code, E_CODEGEN_ENTRY_NOT_FOUND);

    // NEG-02: Unaudited / non-thread-safe custom `extern proc` -> `E-FFI-NOT-THREAD-SAFE`
    let plan_ffi = CParallelReactorPlan {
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
                qualified_name: "left.run".into(),
                proc_name: "react_left_run".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::from(["crc32_buf".into()]),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "right.run".into(),
                proc_name: "react_right_run".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::new(),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };
    let make_ffi_harness = |p: CParallelReactorPlan| ReactorHarnessSpec {
        step_proc_name: "step_tag_FfiRouter".into(),
        state_slots: vec![],
        constructive_startups: vec![],
        destructive_shutdowns: vec![],
        uses_startup_trig: true,
        uses_shutdown_trig: false,
        triggered_actions: vec![],
        scheduled_actions: vec![],
        root_inputs: vec![],
        root_outputs: vec![
            ReactorPortSpec {
                name: "digest".into(),
                ty: PlainType::int(),
            },
            ReactorPortSpec {
                name: "tag".into(),
                ty: PlainType::int(),
            },
        ],
        parallel_plan: Some(p),
    };

    let e_not_sync = emit_c_module(
        &mod_ffi,
        std::slice::from_ref(&ext_crc),
        &CodegenOptions::default()
            .with_threads(2)
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "FfiRouter".into(),
                steps: 1,
                harness: Box::new(make_ffi_harness(plan_ffi.clone())),
            }),
    )
    .unwrap_err();
    assert_eq!(e_not_sync.len(), 1);
    assert_eq!(e_not_sync[0].code, E_FFI_NOT_THREAD_SAFE);
    assert_eq!(e_not_sync[0].location, sp);
    assert!(e_not_sync[0].violation.contains("crc32_buf"));
    assert!(e_not_sync[0].violation.contains("left.run"));

    // Marking `crc32_buf` thread-safe resolves `NEG-02` cleanly!
    let ok_sync = emit_c_module(
        &mod_ffi,
        &[ext_crc],
        &CodegenOptions::default()
            .with_threads(2)
            .with_extern_parallel_attr(
                "crc32_buf",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::PureObserver,
                },
            )
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "FfiRouter".into(),
                steps: 1,
                harness: Box::new(make_ffi_harness(plan_ffi)),
            }),
    );
    assert!(ok_sync.is_ok(), "thread_safe=true should succeed: {ok_sync:?}");

    // NEG-03: Two causally incomparable regular reactions calling `EffectRoot` extern -> `E-FFI-PARALLEL-EFFECT-RACE`
    let rx_a = LpvmProc::new(
        "react_a_run",
        vec![],
        vec![TypedReg::new("o0", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "record_audit_seq".into(),
                inputs: vec![LpvmVal::IntLit(10)],
                outputs: vec![TypedReg::new("v", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("v")),
                sum_out: TypedReg::new("o0", opt_int.clone()),
            },
        ]),
    );
    let rx_b = LpvmProc::new(
        "react_b_run",
        vec![],
        vec![TypedReg::new("o1", opt_int.clone())],
        LpvmBody::done(vec![
            LpvmGoal::PrimOp {
                op: "record_audit_seq".into(),
                inputs: vec![LpvmVal::IntLit(20)],
                outputs: vec![TypedReg::new("v", PlainType::int())],
            },
            LpvmGoal::PackInr {
                in_val: Some(LpvmVal::reg("v")),
                sum_out: TypedReg::new("o1", opt_int),
            },
        ]),
    );
    let mod_race = LpvmModule {
        procs: vec![rx_a, rx_b],
    };
    let plan_race = CParallelReactorPlan {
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
                qualified_name: "a.run".into(),
                proc_name: "react_a_run".into(),
                level: 0,
                chain_id: 0,
                anc_mask_strict: 0,
                chain_mask: 0b01,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 0,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::from(["record_audit_seq".into()]),
            },
            CParallelReactionSpec {
                topo_rank: 1,
                reaction_id: 1,
                qualified_name: "b.run".into(),
                proc_name: "react_b_run".into(),
                level: 0,
                chain_id: 1,
                anc_mask_strict: 0,
                chain_mask: 0b10,
                state_slot: None,
                triggers: vec![CParallelTriggerSource::Startup],
                sources: vec![],
                effects: vec![CParallelEffectTarget {
                    port_slot: 1,
                    is_multi_writer_shared: false,
                    is_linear: false,
                }],
                scheduled_action_slots: vec![],
                reachable_externs: BTreeSet::from(["record_audit_seq".into()]),
            },
        ],
        reactions_by_level: vec![vec![0, 1]],
        transitive_ancestors: vec![BTreeSet::new(), BTreeSet::new()],
        num_chains: 2,
        max_level: 0,
    };

    let e_race = emit_c_module(
        &mod_race,
        std::slice::from_ref(&ext_audit),
        &CodegenOptions::default()
            .with_threads(2)
            .with_extern_parallel_attr(
                "record_audit_seq",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::EffectRoot,
                },
            )
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "RacyPair".into(),
                steps: 1,
                harness: Box::new(make_ffi_harness(plan_race.clone())),
            }),
    )
    .unwrap_err();
    assert_eq!(e_race.len(), 1);
    assert_eq!(e_race[0].code, E_FFI_PARALLEL_EFFECT_RACE);
    assert!(e_race[0].violation.contains("a.run"));
    assert!(e_race[0].violation.contains("b.run"));
    assert!(e_race[0].violation.contains("record_audit_seq"));

    // Repair 1: Reclassifying as `Pure` resolves `NEG-03`.
    let ok_pure = emit_c_module(
        &mod_race,
        std::slice::from_ref(&ext_audit),
        &CodegenOptions::default()
            .with_threads(2)
            .with_extern_parallel_attr(
                "record_audit_seq",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::Pure,
                },
            )
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "RacyPair".into(),
                steps: 1,
                harness: Box::new(make_ffi_harness(plan_race.clone())),
            }),
    );
    assert!(ok_pure.is_ok(), "Pure extern must pass: {ok_pure:?}");

    // Repair 2: Adding a causal ordering edge (`0 in transitive_ancestors[1]`) allows `EffectRoot`!
    let mut ordered_plan = plan_race;
    ordered_plan.reactions[1].level = 1;
    ordered_plan.reactions[1].chain_id = 0;
    ordered_plan.reactions[1].anc_mask_strict = 0b01;
    ordered_plan.reactions[1].chain_mask = 0b01;
    ordered_plan.reactions_by_level = vec![vec![0], vec![1]];
    ordered_plan.transitive_ancestors = vec![BTreeSet::new(), BTreeSet::from([0])];
    ordered_plan.num_chains = 1;
    ordered_plan.max_level = 1;
    let ok_ordered = emit_c_module(
        &mod_race,
        &[ext_audit],
        &CodegenOptions::default()
            .with_threads(2)
            .with_extern_parallel_attr(
                "record_audit_seq",
                CExternParallelAttr {
                    thread_safe: true,
                    purity: CExternPurity::EffectRoot,
                },
            )
            .with_entry_mode(EntryMode::ReactorSteps {
                reactor: "RacyPair".into(),
                steps: 1,
                harness: Box::new(make_ffi_harness(ordered_plan)),
            }),
    );
    assert!(
        ok_ordered.is_ok(),
        "Causally ordered EffectRoot reactions must pass: {ok_ordered:?}"
    );
}
