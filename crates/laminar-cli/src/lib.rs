//! Command-line driver for the `laminar` compiler, verifier, `LPVM_L` / ISO C99
//! emitters, and deterministic Flow / Reactor execution engine
//! (`specs/004-surface-and-pipeline.md` §5, `specs/011-fixed-width-overflow.md` §1.2,
//! `specs/012-c99-codegen.md` §5, `specs/013-parallel-reactor-scheduler.md` §5.2,
//! `specs/017-c99-parallel-and-slab-pools.md` §1.3, and
//! `specs/018-bitwise-and-monitored-c99-ffi.md` §2.5).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use laminar_codegen::{
    emit_c_module, C99FfiMonitorMode, CExternParallelAttr, CExternPurity, CInitVal,
    CParallelEffectTarget, CParallelPortSpec, CParallelReactionSpec, CParallelReactorPlan,
    CParallelTriggerSource, CSpacingPolicy, CodegenExtern, CodegenOptions, EntryMode,
    LifecycleCallSpec, OverflowSafeSet, ReactorActionSpec, ReactorHarnessSpec, ReactorPortSpec,
    ReactorStateSlotSpec, DEFAULT_CODEGEN_THREADS, E_CODEGEN_UNSUPPORTED,
};
use laminar_core::{format_byte_literal, Diagnostic, Span};
use laminar_lpvm::{ContractBlame, EvalError, HostPurity, HostRegistry, RtVal};
use laminar_pipeline::{
    bridge::{lifecycle_proc_name, DispatchTriggerSource, ParallelTagPlan},
    compile_and_verify, port_absent, render_diagnostics, run_proc_with_host,
    validate_host_bindings, validate_parallel_host_bindings, CompileOptions, CompiledArtifact,
    DiagnosticFormat, ReactorSim, ReactorSimError, DEFAULT_SCHEDULER_THREADS, DEFAULT_STEP_BUDGET,
    MAX_SCHEDULER_THREADS,
};
use laminar_reactor::{
    ActionNodeId, ActionOrigin, FlattenedHierarchy, PortNodeId, SpacingPolicy, Tag, TriggerRef,
    VerifiedReactorModule,
};
use laminar_syntax::{
    compile_package, decode_byte_literal_str, format_lpvm_module, load_and_elaborate_package,
    verified_summary_counts, FsSourceLoader, LoadedSource, ParsedSurfaceProgram, SourceLoadError,
    SourceLoader,
};

/// Default maximum superdense tag steps for `laminar run --reactor <Name>` when
/// `--steps` is omitted (`specs/004-surface-and-pipeline.md` §5.1).
pub const DEFAULT_REACTOR_RUN_STEPS: usize = 16;

/// Captured result of a `laminar` CLI invocation (`specs/004` §5.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliOutcome {
    /// `0` = ok, `1` = static verification diagnostics on `stdout`, `2` = CLI/IO error on `stderr`.
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}

impl CliOutcome {
    fn ok(mut stdout: String) -> Self {
        if !stdout.is_empty() && !stdout.ends_with('\n') {
            stdout.push('\n');
        }
        Self {
            exit_code: 0,
            stdout,
            stderr: String::new(),
        }
    }

    fn diagnostics(mut diags: Vec<Diagnostic>, fmt: DiagnosticFormat) -> Self {
        sort_and_dedup_diagnostics(&mut diags);
        let mut rendered = render_diagnostics(&diags, fmt);
        if !rendered.is_empty() && !rendered.ends_with('\n') {
            rendered.push('\n');
        }
        Self {
            exit_code: 1,
            stdout: rendered,
            stderr: String::new(),
        }
    }

    fn cli_error(msg: impl Into<String>) -> Self {
        let raw = msg.into();
        let single_line = raw.replace(['\r', '\n'], " ");
        Self {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("CLI ERROR: {}\n", single_line.trim()),
        }
    }
}

/// Deduplicates and sorts diagnostics lexicographically by
/// `(location.file, location.start_line, location.start_col, code)` (`specs/004` §5.2).
pub fn sort_and_dedup_diagnostics(diags: &mut Vec<Diagnostic>) {
    diags.sort_by(|a, b| {
        a.location
            .file
            .cmp(&b.location.file)
            .then_with(|| a.location.start_line.cmp(&b.location.start_line))
            .then_with(|| a.location.start_col.cmp(&b.location.start_col))
            .then_with(|| a.code.cmp(&b.code))
            .then_with(|| a.violation.cmp(&b.violation))
    });
    diags.dedup();
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EmitCMode {
    Library,
    ProcEntry {
        entry: String,
        raw_args: Vec<String>,
    },
    ReactorSteps {
        reactor: String,
        steps: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ParsedCommand {
    Check {
        file: String,
        package_root: Option<String>,
        diag_fmt: DiagnosticFormat,
    },
    Verify {
        file: String,
        package_root: Option<String>,
        strict_i64: bool,
        diag_fmt: DiagnosticFormat,
    },
    EmitLpvm {
        file: String,
        package_root: Option<String>,
        unoptimized: bool,
        strict_i64: bool,
        diag_fmt: DiagnosticFormat,
    },
    EmitC {
        file: String,
        package_root: Option<String>,
        mode: EmitCMode,
        threads: usize,
        slab_pool: bool,
        monitored_ffi: bool,
        no_verify: bool,
        strict_i64: bool,
        diag_fmt: DiagnosticFormat,
    },
    RunProc {
        file: String,
        package_root: Option<String>,
        entry: String,
        raw_args: Vec<String>,
        strict_i64: bool,
        diag_fmt: DiagnosticFormat,
    },
    RunReactor {
        file: String,
        package_root: Option<String>,
        reactor: String,
        steps: usize,
        threads: usize,
        strict_i64: bool,
        diag_fmt: DiagnosticFormat,
    },
}

impl ParsedCommand {
    fn file_and_root(&self) -> (&str, Option<&str>) {
        match self {
            Self::Check {
                file, package_root, ..
            }
            | Self::Verify {
                file, package_root, ..
            }
            | Self::EmitLpvm {
                file, package_root, ..
            }
            | Self::EmitC {
                file, package_root, ..
            }
            | Self::RunProc {
                file, package_root, ..
            }
            | Self::RunReactor {
                file, package_root, ..
            } => (file.as_str(), package_root.as_deref()),
        }
    }
}

const USAGE_SUMMARY: &str =
    "usage: laminar <check|verify|emit-lpvm|emit-c|run> <file.lam> [--package-root <dir>] [--strict-i64] [--threads <N>] [--slab-pool] [--monitored-ffi] [--diagnostics=text|json] [options]";

/// Executes `laminar` against the host filesystem for `args` (excluding `argv[0]`),
/// enforcing `package_root` confinement (`specs/005-module-imports.md` §2.1).
pub fn run_cli_with_fs<I, S>(args: I) -> CliOutcome
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let raw: Vec<String> = args.into_iter().map(|s| s.as_ref().to_string()).collect();
    let cmd = match parse_cli_args(&raw) {
        Ok(c) => c,
        Err(msg) => return CliOutcome::cli_error(msg),
    };
    let (file, pkg_root) = cmd.file_and_root();
    let (loader, entry_id) =
        match FsSourceLoader::for_entry(Path::new(file), pkg_root.map(Path::new)) {
            Ok(pair) => pair,
            Err(msg) => return CliOutcome::cli_error(msg),
        };
    execute_parsed_command(cmd, &entry_id, &loader, &mut HostRegistry::empty())
}

struct CallbackLoader<F> {
    prefix: String,
    load_fn: RefCell<F>,
}

impl<F> fmt::Debug for CallbackLoader<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CallbackLoader")
            .field("prefix", &self.prefix)
            .finish()
    }
}

impl<F> SourceLoader for CallbackLoader<F>
where
    F: FnMut(&str) -> Result<String, String>,
{
    fn load_module(&self, normalized_rel_path: &str) -> Result<LoadedSource, SourceLoadError> {
        let lookup_key = if self.prefix.is_empty() {
            normalized_rel_path.to_string()
        } else {
            format!("{}/{normalized_rel_path}", self.prefix)
        };
        match (self.load_fn.borrow_mut())(&lookup_key) {
            Ok(source) => Ok(LoadedSource {
                canonical_id: normalized_rel_path.to_string(),
                source,
            }),
            Err(msg) => Err(SourceLoadError::NotFound(msg)),
        }
    }
}

fn resolve_virtual_entry(file: &str, package_root: Option<&str>) -> Result<(String, String), String> {
    let norm_path = |raw: &str| -> Result<Vec<String>, String> {
        let replaced = raw.trim().replace('\\', "/");
        let mut stack: Vec<String> = Vec::new();
        for seg in replaced.split('/') {
            if seg.is_empty() || seg == "." {
                continue;
            }
            if seg == ".." {
                if stack.pop().is_none() {
                    return Err(format!("path `{raw}` escapes virtual root"));
                }
            } else {
                stack.push(seg.to_string());
            }
        }
        Ok(stack)
    };

    let file_segs = norm_path(file)?;
    if file_segs.is_empty() {
        return Err(format!("invalid empty entry file `{file}`"));
    }

    match package_root {
        Some(root_raw) => {
            let root_segs = norm_path(root_raw)?;
            if file_segs.len() <= root_segs.len() || file_segs[..root_segs.len()] != root_segs[..] {
                return Err(format!(
                    "entry file `{file}` lies outside `--package-root {root_raw}`"
                ));
            }
            let entry_rel = file_segs[root_segs.len()..].join("/");
            let prefix = root_segs.join("/");
            Ok((prefix, entry_rel))
        }
        None => {
            let entry_rel = file_segs.last().expect("non-empty").clone();
            let prefix = if file_segs.len() > 1 {
                file_segs[..file_segs.len() - 1].join("/")
            } else {
                String::new()
            };
            Ok((prefix, entry_rel))
        }
    }
}

/// Executes `laminar` using a custom `load_source` callback (enabling deterministic
/// in-memory single-file and multi-file package testing alongside filesystem execution).
pub fn run_cli<I, S, F>(args: I, load_source: F) -> CliOutcome
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
    F: FnMut(&str) -> Result<String, String>,
{
    run_cli_with_host(args, load_source, &mut HostRegistry::empty())
}

/// Executes `laminar` using both a custom `load_source` callback and a safe-Rust
/// [`HostRegistry`] (`specs/007-host-ffi.md` & `specs/008-host-contract-monitors.md` §4.3).
pub fn run_cli_with_host<I, S, F>(args: I, mut load_source: F, host: &mut HostRegistry) -> CliOutcome
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
    F: FnMut(&str) -> Result<String, String>,
{
    let raw: Vec<String> = args.into_iter().map(|s| s.as_ref().to_string()).collect();
    let cmd = match parse_cli_args(&raw) {
        Ok(c) => c,
        Err(msg) => return CliOutcome::cli_error(msg),
    };
    let (file, pkg_root) = cmd.file_and_root();
    let (prefix, entry_id) = match resolve_virtual_entry(file, pkg_root) {
        Ok(pair) => pair,
        Err(msg) => return CliOutcome::cli_error(msg),
    };
    let probe_path = if prefix.is_empty() {
        entry_id.clone()
    } else {
        format!("{prefix}/{entry_id}")
    };
    if let Err(e) = load_source(&probe_path) {
        return CliOutcome::cli_error(e);
    }
    let loader = CallbackLoader {
        prefix,
        load_fn: RefCell::new(load_source),
    };
    execute_parsed_command(cmd, &entry_id, &loader, host)
}

fn ffi_eval_span(artifact: &CompiledArtifact, err: &EvalError) -> Span {
    match err {
        EvalError::HostContractViolation(v) => match v.blame {
            ContractBlame::Host => artifact
                .extern_spans
                .get(&v.extern_name)
                .cloned()
                .unwrap_or_else(|| Span::synthetic(v.extern_name.clone())),
            ContractBlame::Caller => artifact
                .lpvm
                .procs
                .iter()
                .find(|p| p.name == v.proc_name)
                .or_else(|| {
                    artifact
                        .parallel_plan
                        .as_ref()
                        .and_then(|plan| plan.lpvm.procs.iter().find(|p| p.name == v.proc_name))
                })
                .map(|p| p.span.clone())
                .or_else(|| artifact.extern_spans.get(&v.extern_name).cloned())
                .unwrap_or_else(|| Span::synthetic(v.proc_name.clone())),
        },
        EvalError::HostLinearityViolation { extern_name, .. }
        | EvalError::HostTypeMismatch { extern_name, .. } => artifact
            .extern_spans
            .get(extern_name)
            .cloned()
            .unwrap_or_else(|| Span::synthetic(extern_name.clone())),
        _ => Span::synthetic("<ffi>".to_string()),
    }
}

fn execute_parsed_command(
    cmd: ParsedCommand,
    entry_id: &str,
    loader: &dyn SourceLoader,
    host: &mut HostRegistry,
) -> CliOutcome {
    match cmd {
        ParsedCommand::Check { diag_fmt, .. } => {
            match compile_package(entry_id, loader, &CompileOptions::without_horn_verify(), None) {
                Ok(_) => CliOutcome::ok(format!("OK: checked {entry_id}")),
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        ParsedCommand::Verify {
            strict_i64,
            diag_fmt,
            ..
        } => {
            let opts = compile_options_for_strict_i64(strict_i64);
            match compile_package(entry_id, loader, &opts, None) {
                Ok((parsed, artifact)) => {
                    let (p_cnt, r_cnt) = verified_summary_counts(&parsed, &artifact);
                    CliOutcome::ok(format!(
                        "OK: verified {entry_id} ({p_cnt} proc(s), {r_cnt} reactor(s))"
                    ))
                }
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        ParsedCommand::EmitLpvm {
            unoptimized,
            strict_i64,
            diag_fmt,
            ..
        } => {
            let opts = if unoptimized {
                CompileOptions::without_horn_verify()
            } else {
                compile_options_for_strict_i64(strict_i64)
            };
            match compile_package(entry_id, loader, &opts, None) {
                Ok((_, artifact)) => {
                    let target_mod = if unoptimized {
                        &artifact.pre_opt_lpvm
                    } else {
                        &artifact.lpvm
                    };
                    CliOutcome::ok(format_lpvm_module(target_mod))
                }
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        ParsedCommand::EmitC {
            mode,
            threads,
            slab_pool,
            monitored_ffi,
            no_verify,
            strict_i64,
            diag_fmt,
            ..
        } => execute_emit_c(
            entry_id,
            loader,
            host,
            mode,
            EmitCOpts {
                threads,
                slab_pool,
                monitored_ffi,
                no_verify,
                strict_i64,
                diag_fmt,
            },
        ),

        ParsedCommand::RunProc {
            entry,
            raw_args,
            strict_i64,
            diag_fmt,
            ..
        } => {
            let mut next_res_id = 1u64;
            let mut rt_args = Vec::with_capacity(raw_args.len());
            for a_str in &raw_args {
                match parse_rtval_lit(a_str, &mut next_res_id) {
                    Ok(v) => rt_args.push(v),
                    Err(e) => {
                        return CliOutcome::cli_error(format!("invalid `--arg {a_str}`: {e}"));
                    }
                }
            }

            let compile_opts = compile_options_for_strict_i64(strict_i64);

            // Preserve `--entry <proc>` against dead-parameter stripping so CLI
            // arguments match the declared signature of `<proc>`.
            let (canon_entry, artifact) = {
                let mut parsed = match load_and_elaborate_package(entry_id, loader, None) {
                    Ok(p) => p,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                let resolved_entry = parsed
                    .resolve_entry_proc(&entry)
                    .unwrap_or(entry.as_str())
                    .to_string();
                if !parsed.unit.public_roots.contains(&resolved_entry) {
                    parsed.unit.public_roots.push(resolved_entry.clone());
                }
                let art = match compile_and_verify(&parsed.unit, &compile_opts) {
                    Ok(a) => a,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                if !parsed.initiation_diagnostics.is_empty() {
                    return CliOutcome::diagnostics(parsed.initiation_diagnostics, diag_fmt);
                }
                (resolved_entry, art)
            };

            // Stage 5.5 (`specs/007-host-ffi.md` §2.1 & `NEG-01`): reject unbound custom externs
            // with structured `E-FFI-UNBOUND-EXTERN` diagnostic (exit code `1`) before step `0`.
            if let Err(diags) = validate_host_bindings(&artifact, host) {
                return CliOutcome::diagnostics(diags, diag_fmt);
            }

            match run_proc_with_host(&artifact, &canon_entry, rt_args, DEFAULT_STEP_BUDGET, host) {
                Ok((outs, trace)) => {
                    let out_strs: Vec<String> = outs.iter().map(format_rtval).collect();
                    let body = format!(
                        "OK: {entry} completed in {} step(s)\n  outputs = [{}]\n  live_bufs = {}, frozen_bufs = {}, freed_bufs = {}",
                        trace.steps,
                        out_strs.join(", "),
                        trace.live_bufs.len(),
                        trace.frozen_bufs.len(),
                        trace.freed_bufs.len()
                    );
                    CliOutcome::ok(body)
                }
                Err(eval_err) => {
                    let sp = ffi_eval_span(&artifact, &eval_err);
                    if let Some(diag) = eval_err.to_ffi_diagnostic(sp) {
                        return CliOutcome::diagnostics(vec![diag], diag_fmt);
                    }
                    CliOutcome::cli_error(format!(
                        "runtime execution of `{entry}` failed: {eval_err}"
                    ))
                }
            }
        }

        ParsedCommand::RunReactor {
            reactor,
            steps,
            threads,
            strict_i64,
            diag_fmt,
            ..
        } => {
            let compile_opts = compile_options_for_strict_i64(strict_i64);
            let (parsed, artifact) =
                match compile_package(entry_id, loader, &compile_opts, Some(&reactor)) {
                    Ok(pair) => pair,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };

            if let Err(diags) = validate_host_bindings(&artifact, host) {
                return CliOutcome::diagnostics(diags, diag_fmt);
            }

            if threads >= 2 {
                if let Err(diags) = validate_parallel_host_bindings(&artifact, host) {
                    return CliOutcome::diagnostics(diags, diag_fmt);
                }
            }

            let Some(verified) = &artifact.verified_reactors else {
                return CliOutcome::cli_error(format!(
                    "module `{entry_id}` does not contain reactor `{reactor}`"
                ));
            };

            let init_states = parsed.initial_states_for(&artifact);
            let mut sim = match ReactorSim::new(&artifact, init_states, DEFAULT_STEP_BUDGET)
                .and_then(|s| s.with_max_tag_steps(steps).with_threads(threads))
            {
                Ok(s) => s,
                Err(e) => {
                    if let Some(diag) = e.to_diagnostic(Span::synthetic(reactor.clone())) {
                        return CliOutcome::diagnostics(vec![diag], diag_fmt);
                    }
                    return CliOutcome::cli_error(format!(
                        "cannot initialize reactor `{reactor}`: {e}"
                    ));
                }
            };

            let root_inst = &verified.hierarchy.instances[verified.hierarchy.root_id.0];
            let initial_ext_inputs = vec![port_absent(); root_inst.inputs.len()];
            let stimuli = if steps == 0 {
                Vec::new()
            } else {
                vec![(Tag::ORIGIN, initial_ext_inputs)]
            };

            let trace = match sim.run_timed_with_host(stimuli, host) {
                Ok(t) => t,
                Err(ReactorSimError::ParallelHostRejected { diagnostics }) => {
                    return CliOutcome::diagnostics(diagnostics, diag_fmt);
                }
                Err(e) => {
                    let sp = match &e {
                        ReactorSimError::Eval { source, .. } => ffi_eval_span(&artifact, source),
                        _ => Span::synthetic(reactor.clone()),
                    };
                    if let Some(diag) = e.to_diagnostic(sp) {
                        return CliOutcome::diagnostics(vec![diag], diag_fmt);
                    }
                    return CliOutcome::cli_error(format!(
                        "simulation of reactor `{reactor}` aborted: {e}"
                    ));
                }
            };

            let step_count = trace.steps.len();
            let last_tag_str = trace
                .steps
                .last()
                .map(|s| s.tag.to_string())
                .unwrap_or_else(|| "none".to_string());

            let mut lines = vec![format!(
                "OK: {reactor} completed {step_count} tag step(s) through {last_tag_str}"
            )];

            // Format persistent final state bindings in hierarchy order:
            let mut state_cursor = 0usize;
            for inst in &verified.hierarchy.instances {
                if let Some(st) = &inst.state {
                    if !st.ty.is_unit_erased() {
                        if let Some(val) = trace.final_state.get(state_cursor) {
                            let label = inst.qualify_member(&st.name);
                            lines.push(format!("  state {label} = {}", format_rtval(val)));
                        }
                        state_cursor += 1;
                    }
                }
            }

            // Format root output ports from the final executed tag step:
            if let Some(last_rec) = trace.steps.last() {
                for ((_, &pid), val) in root_inst
                    .outputs
                    .iter()
                    .zip(last_rec.root_outputs.iter())
                {
                    let p_name = &verified.hierarchy.ports[pid.0].name;
                    lines.push(format!(
                        "  last output {p_name} = {}",
                        format_maybe_port_val(val)
                    ));
                }
            }

            // Drain any remaining queued events for clean shutdown leak accounting (`specs/004` §5.1):
            let live_bufs_last = trace
                .steps
                .last()
                .map(|s| s.exec_trace.live_bufs.len())
                .unwrap_or(0);
            let mut queue_clone = sim.event_queue().clone();
            let drained = queue_clone.drain_for_shutdown();
            let leaked_queued: usize = drained
                .iter()
                .map(|(_, _, v)| count_linear_resources(v))
                .sum();
            lines.push(format!(
                "  live_bufs = {live_bufs_last}, leaked = {leaked_queued}"
            ));

            CliOutcome::ok(lines.join("\n"))
        }
    }
}

fn compile_options_for_strict_i64(strict_i64: bool) -> CompileOptions {
    if strict_i64 {
        CompileOptions::with_strict_i64()
    } else {
        CompileOptions::new()
    }
}

fn build_codegen_externs(artifact: &CompiledArtifact) -> Vec<CodegenExtern> {
    artifact
        .extern_sigs
        .iter()
        .map(|sig| CodegenExtern {
            name: sig.name.clone(),
            inputs: sig.inputs.clone(),
            outputs: sig.outputs.clone(),
            span: artifact
                .extern_spans
                .get(&sig.name)
                .cloned()
                .unwrap_or_else(|| Span::synthetic(sig.name.clone())),
        })
        .collect()
}

fn rtval_to_cinit(val: &RtVal) -> Result<CInitVal, String> {
    match val {
        RtVal::Int(n) => Ok(CInitVal::Int(*n)),
        RtVal::Bool(b) => Ok(CInitVal::Bool(*b)),
        RtVal::Shared(inner) => match inner.as_ref() {
            RtVal::Bytes(words) => {
                let mut octets = Vec::with_capacity(words.len());
                for &w in words.iter() {
                    let byte = u8::try_from(w).map_err(|_| {
                        format!("`!Bytes` literal word `{w}` is outside octet range `0..=255`")
                    })?;
                    octets.push(byte);
                }
                Ok(CInitVal::Bytes(octets))
            }
            other => rtval_to_cinit(other),
        },
        RtVal::Bytes(words) => {
            let mut octets = Vec::with_capacity(words.len());
            for &w in words.iter() {
                let byte = u8::try_from(w).map_err(|_| {
                    format!("`!Bytes` literal word `{w}` is outside octet range `0..=255`")
                })?;
                octets.push(byte);
            }
            Ok(CInitVal::Bytes(octets))
        }
        RtVal::Buf { data, .. } => Ok(CInitVal::Buf(data.clone())),
        RtVal::Pair(a, b) => Ok(CInitVal::Pair(
            Box::new(rtval_to_cinit(a)?),
            Box::new(rtval_to_cinit(b)?),
        )),
        RtVal::Inl(None) => Ok(CInitVal::Inl(None)),
        RtVal::Inl(Some(v)) => Ok(CInitVal::Inl(Some(Box::new(rtval_to_cinit(v)?)))),
        RtVal::Inr(None) => Ok(CInitVal::Inr(None)),
        RtVal::Inr(Some(v)) => Ok(CInitVal::Inr(Some(Box::new(rtval_to_cinit(v)?)))),
        RtVal::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rtval_to_cinit(item)?);
            }
            Ok(CInitVal::List(out))
        }
        RtVal::Handle { .. } | RtVal::Receipt { .. } | RtVal::Zipper(_) => Err(format!(
            "runtime value `{}` cannot be materialized as a standalone C99 initializer",
            format_rtval(val)
        )),
    }
}

fn action_spec_from_hierarchy(
    hierarchy: &FlattenedHierarchy,
    aid: ActionNodeId,
) -> ReactorActionSpec {
    let act = &hierarchy.actions[aid.0];
    let policy = match act.decl.policy {
        SpacingPolicy::Defer => CSpacingPolicy::Defer,
        SpacingPolicy::Drop => CSpacingPolicy::Drop,
        SpacingPolicy::Replace => CSpacingPolicy::Replace,
    };
    ReactorActionSpec {
        qualified_name: act.qualified_name.clone(),
        payload_ty: act.decl.payload_ty.clone(),
        min_delay: act.decl.min_delay,
        min_spacing: act.decl.min_spacing,
        policy,
    }
}

struct PendingLifecycleSpec {
    proc_name: String,
    state_slot: Option<usize>,
    takes_state_in: bool,
    produces_state_out: bool,
    source_port_types: Vec<laminar_core::PlainType>,
    multi_writer_effect_types: Vec<laminar_core::PlainType>,
    effect_out_types: Vec<(laminar_core::PlainType, Option<usize>)>,
    scheduled_action_ids: Vec<ActionNodeId>,
}

fn build_reactor_harness_spec(
    parsed: &ParsedSurfaceProgram,
    verified: &VerifiedReactorModule,
    step_proc_name: String,
    default_span: &Span,
) -> Result<ReactorHarnessSpec, Vec<Diagnostic>> {
    let hierarchy = &verified.hierarchy;

    let mut canonical_port = Vec::with_capacity(hierarchy.ports.len());
    for pid_idx in 0..hierarchy.ports.len() {
        let mut cur = PortNodeId(pid_idx);
        let mut hops = 0;
        while let Some(&src) = verified.ownership.wire_driver.get(&cur) {
            cur = src;
            hops += 1;
            if hops > hierarchy.ports.len() {
                break;
            }
        }
        canonical_port.push(cur);
    }

    let mut stateful_instances = Vec::new();
    let mut slot_by_instance = BTreeMap::new();
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                let slot = stateful_instances.len();
                stateful_instances.push(inst.id);
                slot_by_instance.insert(inst.id, slot);
            }
        }
    }

    let root_inst = &hierarchy.instances[hierarchy.root_id.0];
    let root_input_ids: Vec<PortNodeId> = root_inst.inputs.values().copied().collect();
    let root_output_ids: Vec<PortNodeId> = root_inst.outputs.values().copied().collect();

    let mut regular_order = Vec::new();
    let mut constructed_at_startup = BTreeSet::new();
    let mut pending_startups = Vec::new();
    let mut pending_shutdowns = Vec::new();

    for &rid in &verified.schedule.topological_order {
        let r = &hierarchy.reactions[rid.0];
        let inst = &hierarchy.instances[r.owner.0];
        let pure_startup =
            r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Startup;
        let pure_shutdown =
            r.decl.triggers.len() == 1 && r.decl.triggers[0].trigger == TriggerRef::Shutdown;
        let carrier_changing = r
            .decl
            .state_flow
            .as_ref()
            .is_some_and(|f| f.before != f.after);

        if (pure_startup || pure_shutdown) && carrier_changing {
            let flow = r.decl.state_flow.as_ref().expect("carrier_changing");
            let takes_state_in = !flow.before.is_unit_erased();
            let produces_state_out = !flow.after.is_unit_erased();
            if pure_startup && !takes_state_in && produces_state_out {
                constructed_at_startup.insert(r.owner);
            }

            let mut source_port_types = Vec::with_capacity(r.decl.sources.len());
            for sb in &r.decl.sources {
                let pid = hierarchy
                    .resolve_port_ref(r.owner, &sb.port)
                    .expect("verified source");
                source_port_types.push(hierarchy.ports[pid.0].ty.clone());
            }

            let mut multi_writer_effect_types = Vec::new();
            let mut effect_out_types = Vec::with_capacity(r.decl.effects.len());
            for eb in &r.decl.effects {
                let pid = hierarchy
                    .resolve_port_ref(r.owner, &eb.port)
                    .expect("verified effect");
                let canon = canonical_port[pid.0];
                let p = &hierarchy.ports[canon.0];
                let writers = verified
                    .ownership
                    .reaction_writers
                    .get(&canon)
                    .map_or(0, Vec::len);
                if p.ty.is_unrestricted() && writers >= 2 {
                    multi_writer_effect_types.push(p.ty.clone());
                }
                let root_out_idx = root_output_ids
                    .iter()
                    .position(|&out_pid| canonical_port[out_pid.0] == canon);
                effect_out_types.push((p.ty.clone(), root_out_idx));
            }

            let mut scheduled_action_ids = Vec::with_capacity(r.decl.actions.len());
            for ab in &r.decl.actions {
                if let Some(&aid) = inst.actions.get(&ab.action) {
                    scheduled_action_ids.push(aid);
                }
            }

            let pending = PendingLifecycleSpec {
                proc_name: lifecycle_proc_name(pure_startup, rid),
                state_slot: slot_by_instance.get(&r.owner).copied(),
                takes_state_in,
                produces_state_out,
                source_port_types,
                multi_writer_effect_types,
                effect_out_types,
                scheduled_action_ids,
            };
            if pure_startup {
                pending_startups.push(pending);
            } else {
                pending_shutdowns.push(pending);
            }
        } else {
            regular_order.push(rid);
        }
    }

    let mut trig_acts = BTreeSet::new();
    let mut sched_acts = BTreeSet::new();
    let mut uses_startup_trig = false;
    let mut uses_shutdown_trig = false;

    for &rid in &regular_order {
        let r = &hierarchy.reactions[rid.0];
        let inst = &hierarchy.instances[r.owner.0];
        for tb in &r.decl.triggers {
            match &tb.trigger {
                TriggerRef::Action(aname) => {
                    if let Some(&aid) = inst.actions.get(aname) {
                        trig_acts.insert(aid);
                    }
                }
                TriggerRef::Startup => uses_startup_trig = true,
                TriggerRef::Shutdown => uses_shutdown_trig = true,
                TriggerRef::Port(_) => {}
            }
        }
        for ab in &r.decl.actions {
            if let Some(&aid) = inst.actions.get(&ab.action) {
                if hierarchy.actions[aid.0].decl.origin == ActionOrigin::Logical {
                    sched_acts.insert(aid);
                }
            }
        }
    }

    let trig_act_ids: Vec<ActionNodeId> = trig_acts.into_iter().collect();
    let sched_act_ids: Vec<ActionNodeId> = sched_acts.into_iter().collect();

    let finalize_lifecycle = |items: Vec<PendingLifecycleSpec>| -> Result<Vec<LifecycleCallSpec>, Vec<Diagnostic>> {
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let mut scheduled_action_indices = Vec::with_capacity(item.scheduled_action_ids.len());
            for aid in item.scheduled_action_ids {
                let Some(idx) = sched_act_ids.iter().position(|&s| s == aid) else {
                    let act_name = &hierarchy.actions[aid.0].qualified_name;
                    return Err(vec![Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        default_span.clone(),
                        format!(
                            "Lifecycle reaction `{}` schedules action `{act_name}` which has no regular-step `ActQ` queue in `{step_proc_name}`.",
                            item.proc_name
                        ),
                    )
                    .with_repairs([
                        "Use `EntryMode::Library` (omit `--reactor`) to drive custom lifecycle action queues from C",
                        "or trigger the scheduled action inside a regular carrier-preserving reaction",
                    ])]);
                };
                scheduled_action_indices.push(idx);
            }
            out.push(LifecycleCallSpec {
                proc_name: item.proc_name,
                state_slot: item.state_slot,
                takes_state_in: item.takes_state_in,
                produces_state_out: item.produces_state_out,
                source_port_types: item.source_port_types,
                multi_writer_effect_types: item.multi_writer_effect_types,
                effect_out_types: item.effect_out_types,
                scheduled_action_indices,
            });
        }
        Ok(out)
    };

    let constructive_startups = finalize_lifecycle(pending_startups)?;
    let destructive_shutdowns = finalize_lifecycle(pending_shutdowns)?;

    let mut state_slots = Vec::with_capacity(stateful_instances.len());
    for iid in stateful_instances {
        let inst = &hierarchy.instances[iid.0];
        let st = inst.state.as_ref().expect("stateful instance");
        let is_constructed = constructed_at_startup.contains(&iid);
        let initial = if is_constructed {
            None
        } else if let Some(rt_val) = parsed.state_init_by_reactor.get(&inst.decl_name) {
            match rtval_to_cinit(rt_val) {
                Ok(c_val) => Some(c_val),
                Err(msg) => {
                    return Err(vec![Diagnostic::new(
                        E_CODEGEN_UNSUPPORTED,
                        default_span.clone(),
                        format!(
                            "Initial value for reactor state `{}` cannot be lowered to C99: {msg}.",
                            inst.qualify_member(&st.name)
                        ),
                    )
                    .with_repair(
                        "Initialize the state with a ground scalar or `!Bytes` literal, or construct linear state in a `startup` reaction",
                    )]);
                }
            }
        } else {
            None
        };
        state_slots.push(ReactorStateSlotSpec {
            qualified_name: inst.qualify_member(&st.name),
            ty: st.ty.clone(),
            initial,
            constructed_at_startup: is_constructed,
        });
    }

    let triggered_actions = trig_act_ids
        .into_iter()
        .map(|aid| action_spec_from_hierarchy(hierarchy, aid))
        .collect();
    let scheduled_actions = sched_act_ids
        .into_iter()
        .map(|aid| action_spec_from_hierarchy(hierarchy, aid))
        .collect();
    let root_inputs = root_input_ids
        .into_iter()
        .map(|pid| {
            let p = &hierarchy.ports[pid.0];
            ReactorPortSpec {
                name: p.name.clone(),
                ty: p.ty.clone(),
            }
        })
        .collect();
    let root_outputs = root_output_ids
        .into_iter()
        .map(|pid| {
            let p = &hierarchy.ports[pid.0];
            ReactorPortSpec {
                name: p.name.clone(),
                ty: p.ty.clone(),
            }
        })
        .collect();

    Ok(ReactorHarnessSpec {
        step_proc_name,
        state_slots,
        constructive_startups,
        destructive_shutdowns,
        uses_startup_trig,
        uses_shutdown_trig,
        triggered_actions,
        scheduled_actions,
        root_inputs,
        root_outputs,
        parallel_plan: None,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct EmitCOpts {
    threads: usize,
    slab_pool: bool,
    monitored_ffi: bool,
    no_verify: bool,
    strict_i64: bool,
    diag_fmt: DiagnosticFormat,
}

fn monitored_ffi_mode_for(monitored_ffi: bool, verify_horn: bool) -> C99FfiMonitorMode {
    if !monitored_ffi {
        C99FfiMonitorMode::Disabled
    } else if verify_horn {
        C99FfiMonitorMode::EnsuresOnly
    } else {
        C99FfiMonitorMode::RequiresAndEnsures
    }
}

fn build_extern_parallel_attrs(host: &HostRegistry) -> BTreeMap<String, CExternParallelAttr> {
    let mut attrs = BTreeMap::new();
    for (name, _sig, purity) in host.iter_specs() {
        let c_purity = match purity {
            HostPurity::EffectRoot => CExternPurity::EffectRoot,
            HostPurity::Pure => CExternPurity::Pure,
            HostPurity::PureObserver { .. } => CExternPurity::PureObserver,
        };
        attrs.insert(
            name.to_string(),
            CExternParallelAttr {
                thread_safe: host.is_sync(name),
                purity: c_purity,
            },
        );
    }
    attrs
}

fn build_c_parallel_reactor_plan(
    verified: &VerifiedReactorModule,
    plan: &ParallelTagPlan,
) -> CParallelReactorPlan {
    let hierarchy = &verified.hierarchy;
    let root_inst = &hierarchy.instances[hierarchy.root_id.0];
    let root_input_ids: Vec<PortNodeId> = root_inst.inputs.values().copied().collect();
    let root_output_ids: Vec<PortNodeId> = root_inst.outputs.values().copied().collect();

    let mut canon_ports_set: BTreeSet<PortNodeId> = BTreeSet::new();
    for &pid in &root_input_ids {
        canon_ports_set.insert(plan.canonical_port[pid.0]);
    }
    for &pid in &root_output_ids {
        canon_ports_set.insert(plan.canonical_port[pid.0]);
    }
    for rx in &plan.reactions {
        for trig in &rx.triggers {
            if let DispatchTriggerSource::Port { canon_port, .. } = trig {
                canon_ports_set.insert(*canon_port);
            }
        }
        for &src in &rx.sources {
            canon_ports_set.insert(src);
        }
        for eff in &rx.effects {
            canon_ports_set.insert(eff.canon_port);
        }
    }

    let mut slot_of_canon: BTreeMap<PortNodeId, usize> = BTreeMap::new();
    let mut ports = Vec::with_capacity(canon_ports_set.len());
    for canon_pid in canon_ports_set {
        let slot = ports.len();
        slot_of_canon.insert(canon_pid, slot);
        ports.push(CParallelPortSpec {
            ty: hierarchy.ports[canon_pid.0].ty.clone(),
        });
    }

    let root_input_port_slots = root_input_ids
        .iter()
        .map(|&pid| slot_of_canon[&plan.canonical_port[pid.0]])
        .collect();
    let root_output_port_slots = root_output_ids
        .iter()
        .map(|&pid| slot_of_canon[&plan.canonical_port[pid.0]])
        .collect();

    let reactions = plan
        .reactions
        .iter()
        .map(|rx| CParallelReactionSpec {
            topo_rank: rx.topo_rank,
            reaction_id: rx.reaction_id.0,
            qualified_name: rx.qualified_name.clone(),
            proc_name: rx.proc_name.clone(),
            level: rx.level,
            chain_id: rx.chain_id,
            anc_mask_strict: rx.anc_mask_strict,
            chain_mask: rx.chain_mask,
            state_slot: rx.state_slot,
            triggers: rx
                .triggers
                .iter()
                .map(|t| match t {
                    DispatchTriggerSource::Startup => CParallelTriggerSource::Startup,
                    DispatchTriggerSource::Shutdown => CParallelTriggerSource::Shutdown,
                    DispatchTriggerSource::Port {
                        canon_port,
                        is_linear,
                        is_unit_erased,
                    } => CParallelTriggerSource::Port {
                        port_slot: slot_of_canon[canon_port],
                        is_linear: *is_linear,
                        is_unit_erased: *is_unit_erased,
                    },
                    DispatchTriggerSource::Action {
                        action_slot,
                        is_linear,
                        is_unit_erased,
                    } => CParallelTriggerSource::Action {
                        action_slot: *action_slot,
                        is_linear: *is_linear,
                        is_unit_erased: *is_unit_erased,
                    },
                })
                .collect(),
            sources: rx.sources.iter().map(|p| slot_of_canon[p]).collect(),
            effects: rx
                .effects
                .iter()
                .map(|e| CParallelEffectTarget {
                    port_slot: slot_of_canon[&e.canon_port],
                    is_multi_writer_shared: e.is_multi_writer_shared,
                    is_linear: e.is_linear,
                })
                .collect(),
            scheduled_action_slots: rx.scheduled_action_slots.clone(),
            reachable_externs: rx.reachable_externs.clone(),
        })
        .collect();

    CParallelReactorPlan {
        ports,
        root_input_port_slots,
        root_output_port_slots,
        reactions,
        reactions_by_level: plan.reactions_by_level.clone(),
        transitive_ancestors: plan.transitive_ancestors.clone(),
        num_chains: plan.num_chains,
        max_level: plan.max_level,
    }
}

fn execute_emit_c(
    entry_id: &str,
    loader: &dyn SourceLoader,
    host: &HostRegistry,
    mode: EmitCMode,
    opts: EmitCOpts,
) -> CliOutcome {
    let compile_opts = if opts.no_verify {
        CompileOptions::without_horn_verify()
    } else {
        compile_options_for_strict_i64(opts.strict_i64)
    };
    let diag_fmt = opts.diag_fmt;

    match mode {
        EmitCMode::Library => {
            let (_, artifact) = match compile_package(entry_id, loader, &compile_opts, None) {
                Ok(pair) => pair,
                Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
            };
            let externs = build_codegen_externs(&artifact);
            let monitored_ffi = monitored_ffi_mode_for(opts.monitored_ffi, artifact.verify_horn);
            let extern_contracts = if opts.monitored_ffi {
                artifact.extern_contracts
            } else {
                BTreeMap::new()
            };
            let codegen_opts = CodegenOptions {
                overflow_safe: artifact.overflow_safe,
                entry_mode: EntryMode::Library,
                threads: DEFAULT_CODEGEN_THREADS,
                slab_pool: opts.slab_pool,
                extern_parallel_attrs: BTreeMap::new(),
                monitored_ffi,
                extern_contracts,
            };
            match emit_c_module(&artifact.lpvm, &externs, &codegen_opts) {
                Ok(c_src) => CliOutcome::ok(c_src),
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        EmitCMode::ProcEntry { entry, raw_args } => {
            let mut next_res_id = 1u64;
            let mut c_args = Vec::with_capacity(raw_args.len());
            for a_str in &raw_args {
                let rt_val = match parse_rtval_lit(a_str, &mut next_res_id) {
                    Ok(v) => v,
                    Err(e) => {
                        return CliOutcome::cli_error(format!("invalid `--arg {a_str}`: {e}"));
                    }
                };
                match rtval_to_cinit(&rt_val) {
                    Ok(cv) => c_args.push(cv),
                    Err(e) => {
                        return CliOutcome::cli_error(format!("invalid `--arg {a_str}`: {e}"));
                    }
                }
            }

            let mut parsed = match load_and_elaborate_package(entry_id, loader, None) {
                Ok(p) => p,
                Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
            };
            let resolved_entry = parsed
                .resolve_entry_proc(&entry)
                .unwrap_or(entry.as_str())
                .to_string();
            // When `public_roots` is empty (single-file module), `compute_effective_roots`
            // already retains every declared procedure (preserving sibling procedures for
            // `E-CODEGEN-ENTRY-NOT-FOUND` and returned-lens wrapper suggestions). In
            // multi-file packages (`!public_roots.is_empty()`), explicitly preserve a
            // resolved imported `--entry` procedure so its declared ABI is not stripped.
            if !parsed.unit.public_roots.is_empty()
                && parsed.resolve_entry_proc(&entry).is_some()
                && !parsed.unit.public_roots.contains(&resolved_entry)
            {
                parsed.unit.public_roots.push(resolved_entry.clone());
            }
            let artifact = match compile_and_verify(&parsed.unit, &compile_opts) {
                Ok(a) => a,
                Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
            };
            if !parsed.initiation_diagnostics.is_empty() {
                return CliOutcome::diagnostics(parsed.initiation_diagnostics, diag_fmt);
            }

            let externs = build_codegen_externs(&artifact);
            let monitored_ffi = monitored_ffi_mode_for(opts.monitored_ffi, artifact.verify_horn);
            let extern_contracts = if opts.monitored_ffi {
                artifact.extern_contracts
            } else {
                BTreeMap::new()
            };
            let codegen_opts = CodegenOptions {
                overflow_safe: artifact.overflow_safe,
                entry_mode: EntryMode::ProcEntry {
                    entry: resolved_entry,
                    args: c_args,
                },
                threads: DEFAULT_CODEGEN_THREADS,
                slab_pool: opts.slab_pool,
                extern_parallel_attrs: BTreeMap::new(),
                monitored_ffi,
                extern_contracts,
            };
            match emit_c_module(&artifact.lpvm, &externs, &codegen_opts) {
                Ok(c_src) => CliOutcome::ok(c_src),
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        EmitCMode::ReactorSteps { reactor, steps } => {
            // Probe declared reactors first so requesting a missing reactor on a
            // valid (possibly reactor-free) module yields `E-CODEGEN-ENTRY-NOT-FOUND`
            // (`specs/012-c99-codegen.md` NEG-01) instead of `E-REACTOR-UNKNOWN-DEF`.
            let base_parsed = match load_and_elaborate_package(entry_id, loader, None) {
                Ok(p) => p,
                Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
            };
            if base_parsed.resolve_entry_reactor(&reactor).is_none() {
                let artifact = match compile_and_verify(&base_parsed.unit, &compile_opts) {
                    Ok(a) => a,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                if !base_parsed.initiation_diagnostics.is_empty() {
                    return CliOutcome::diagnostics(base_parsed.initiation_diagnostics, diag_fmt);
                }
                let externs = build_codegen_externs(&artifact);
                let missing_harness = ReactorHarnessSpec {
                    step_proc_name: format!("step_tag_{reactor}"),
                    state_slots: Vec::new(),
                    constructive_startups: Vec::new(),
                    destructive_shutdowns: Vec::new(),
                    uses_startup_trig: false,
                    uses_shutdown_trig: false,
                    triggered_actions: Vec::new(),
                    scheduled_actions: Vec::new(),
                    root_inputs: Vec::new(),
                    root_outputs: Vec::new(),
                    parallel_plan: None,
                };
                let codegen_opts = CodegenOptions {
                    overflow_safe: artifact.overflow_safe,
                    entry_mode: EntryMode::ReactorSteps {
                        reactor,
                        steps,
                        harness: Box::new(missing_harness),
                    },
                    ..CodegenOptions::default()
                };
                return match emit_c_module(&artifact.lpvm, &externs, &codegen_opts) {
                    Ok(c_src) => CliOutcome::ok(c_src),
                    Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
                };
            }

            let (parsed, artifact) =
                match compile_package(entry_id, loader, &compile_opts, Some(&reactor)) {
                    Ok(pair) => pair,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };

            let default_span = artifact
                .lpvm
                .procs
                .first()
                .map(|p| Span::point(p.span.file.clone(), 1, 1))
                .unwrap_or_else(|| Span::point(entry_id.to_string(), 1, 1));

            let (Some(verified), Some(step_proc_name)) = (
                artifact.verified_reactors.as_ref(),
                artifact.step_proc_name.clone(),
            ) else {
                return CliOutcome::cli_error(format!(
                    "module `{entry_id}` does not contain reactor `{reactor}`"
                ));
            };

            let mut harness =
                match build_reactor_harness_spec(&parsed, verified, step_proc_name, &default_span) {
                    Ok(h) => h,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };

            let externs = build_codegen_externs(&artifact);
            let monitored_ffi = monitored_ffi_mode_for(opts.monitored_ffi, artifact.verify_horn);
            let extern_contracts = if opts.monitored_ffi {
                artifact.extern_contracts.clone()
            } else {
                BTreeMap::new()
            };

            if opts.threads >= 2 {
                let Some(parallel_plan) = artifact.parallel_plan.as_ref() else {
                    return CliOutcome::cli_error(format!(
                        "module `{entry_id}` does not expose a parallel tag plan for reactor `{reactor}`"
                    ));
                };
                harness.parallel_plan = Some(build_c_parallel_reactor_plan(verified, parallel_plan));
                let codegen_opts = CodegenOptions {
                    // `Parallel-OverflowSafe-Reset` (`specs/017` §1.2): `parallel_plan.lpvm`
                    // retains pre-DCE `react_*` bodies, so post-DCE `step_tag_*` goal
                    // coordinates from `artifact.overflow_safe` must not be applied.
                    overflow_safe: OverflowSafeSet::new(),
                    entry_mode: EntryMode::ReactorSteps {
                        reactor,
                        steps,
                        harness: Box::new(harness),
                    },
                    threads: opts.threads,
                    slab_pool: opts.slab_pool,
                    extern_parallel_attrs: build_extern_parallel_attrs(host),
                    monitored_ffi,
                    extern_contracts,
                };
                match emit_c_module(&parallel_plan.lpvm, &externs, &codegen_opts) {
                    Ok(c_src) => CliOutcome::ok(c_src),
                    Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
                }
            } else {
                let codegen_opts = CodegenOptions {
                    overflow_safe: artifact.overflow_safe,
                    entry_mode: EntryMode::ReactorSteps {
                        reactor,
                        steps,
                        harness: Box::new(harness),
                    },
                    threads: DEFAULT_CODEGEN_THREADS,
                    slab_pool: opts.slab_pool,
                    extern_parallel_attrs: BTreeMap::new(),
                    monitored_ffi,
                    extern_contracts,
                };
                match emit_c_module(&artifact.lpvm, &externs, &codegen_opts) {
                    Ok(c_src) => CliOutcome::ok(c_src),
                    Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
                }
            }
        }
    }
}

fn parse_cli_args(args: &[String]) -> Result<ParsedCommand, String> {
    let Some(subcmd) = args.first().map(String::as_str) else {
        return Err(format!("missing subcommand ({USAGE_SUMMARY})"));
    };

    match subcmd {
        "check" | "verify" => {
            let mut file: Option<String> = None;
            let mut package_root: Option<String> = None;
            let mut strict_i64 = false;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;
            while idx < args.len() {
                let arg = &args[idx];
                if arg == "--strict-i64" {
                    if subcmd == "check" {
                        return Err(
                            "`--strict-i64` cannot be used with `laminar check` (Stage-5 `Oct_≠` verification is disabled); use `laminar verify --strict-i64` instead"
                                .to_string(),
                        );
                    }
                    strict_i64 = true;
                } else if arg == "--slab-pool" {
                    return Err("--slab-pool is only valid with laminar emit-c".to_string());
                } else if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
                } else if let Some(root_str) = arg.strip_prefix("--package-root=") {
                    if root_str.is_empty() {
                        return Err("empty path in `--package-root=`".to_string());
                    }
                    package_root = Some(root_str.to_string());
                } else if arg == "--package-root" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing directory after `--package-root`".to_string())?;
                    package_root = Some(val.clone());
                } else if arg.starts_with('-') {
                    return Err(format!("unknown option `{arg}` for `laminar {subcmd}`"));
                } else if file.is_none() {
                    file = Some(arg.clone());
                } else {
                    return Err(format!(
                        "unexpected positional argument `{arg}` (expected a single `<file.lam>`)"
                    ));
                }
                idx += 1;
            }
            let file = file.ok_or_else(|| format!("missing `<file.lam>` for `laminar {subcmd}`"))?;
            if subcmd == "check" {
                Ok(ParsedCommand::Check {
                    file,
                    package_root,
                    diag_fmt,
                })
            } else {
                Ok(ParsedCommand::Verify {
                    file,
                    package_root,
                    strict_i64,
                    diag_fmt,
                })
            }
        }

        "emit-lpvm" => {
            let mut file: Option<String> = None;
            let mut package_root: Option<String> = None;
            let mut unoptimized = false;
            let mut strict_i64 = false;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;
            while idx < args.len() {
                let arg = &args[idx];
                if arg == "--unoptimized" {
                    unoptimized = true;
                } else if arg == "--strict-i64" {
                    strict_i64 = true;
                } else if arg == "--slab-pool" {
                    return Err("--slab-pool is only valid with laminar emit-c".to_string());
                } else if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
                } else if let Some(root_str) = arg.strip_prefix("--package-root=") {
                    if root_str.is_empty() {
                        return Err("empty path in `--package-root=`".to_string());
                    }
                    package_root = Some(root_str.to_string());
                } else if arg == "--package-root" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing directory after `--package-root`".to_string())?;
                    package_root = Some(val.clone());
                } else if arg.starts_with('-') {
                    return Err(format!("unknown option `{arg}` for `laminar emit-lpvm`"));
                } else if file.is_none() {
                    file = Some(arg.clone());
                } else {
                    return Err(format!(
                        "unexpected positional argument `{arg}` (expected a single `<file.lam>`)"
                    ));
                }
                idx += 1;
            }
            if unoptimized && strict_i64 {
                return Err(
                    "cannot combine `--strict-i64` with `--unoptimized` on `laminar emit-lpvm` (Stage-5 `Oct_≠` verification is disabled)"
                        .to_string(),
                );
            }
            let file = file.ok_or_else(|| "missing `<file.lam>` for `laminar emit-lpvm`".to_string())?;
            Ok(ParsedCommand::EmitLpvm {
                file,
                package_root,
                unoptimized,
                strict_i64,
                diag_fmt,
            })
        }

        "emit-c" | "run" => {
            let mut file: Option<String> = None;
            let mut package_root: Option<String> = None;
            let mut entry: Option<String> = None;
            let mut raw_args: Vec<String> = Vec::new();
            let mut reactor: Option<String> = None;
            let mut steps: Option<usize> = None;
            let mut threads: Option<usize> = None;
            let mut slab_pool = false;
            let mut monitored_ffi = false;
            let mut no_verify = false;
            let mut strict_i64 = false;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;

            while idx < args.len() {
                let arg = &args[idx];
                if arg == "--strict-i64" {
                    strict_i64 = true;
                } else if arg == "--slab-pool" {
                    if subcmd != "emit-c" {
                        return Err("--slab-pool is only valid with laminar emit-c".to_string());
                    }
                    slab_pool = true;
                } else if arg == "--monitored-ffi" {
                    if subcmd != "emit-c" {
                        return Err(format!("unknown option `{arg}` for `laminar {subcmd}`"));
                    }
                    monitored_ffi = true;
                } else if arg == "--no-verify" {
                    if subcmd != "emit-c" {
                        return Err(format!("unknown option `{arg}` for `laminar {subcmd}`"));
                    }
                    no_verify = true;
                } else if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
                } else if let Some(root_str) = arg.strip_prefix("--package-root=") {
                    if root_str.is_empty() {
                        return Err("empty path in `--package-root=`".to_string());
                    }
                    package_root = Some(root_str.to_string());
                } else if arg == "--package-root" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing directory after `--package-root`".to_string())?;
                    package_root = Some(val.clone());
                } else if let Some(e_val) = arg.strip_prefix("--entry=") {
                    entry = Some(e_val.to_string());
                } else if arg == "--entry" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing procedure name after `--entry`".to_string())?;
                    entry = Some(val.clone());
                } else if let Some(a_val) = arg.strip_prefix("--arg=") {
                    raw_args.push(a_val.to_string());
                } else if arg == "--arg" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing literal value after `--arg`".to_string())?;
                    raw_args.push(val.clone());
                } else if let Some(r_val) = arg.strip_prefix("--reactor=") {
                    reactor = Some(r_val.to_string());
                } else if arg == "--reactor" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing reactor name after `--reactor`".to_string())?;
                    reactor = Some(val.clone());
                } else if let Some(s_val) = arg.strip_prefix("--steps=") {
                    steps = Some(parse_steps_usize(s_val)?);
                } else if arg == "--steps" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing step count after `--steps`".to_string())?;
                    steps = Some(parse_steps_usize(val)?);
                } else if let Some(t_val) = arg.strip_prefix("--threads=") {
                    if t_val.is_empty() {
                        return Err("missing thread count after --threads".to_string());
                    }
                    threads = Some(parse_threads_usize(t_val)?);
                } else if arg == "--threads" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing thread count after --threads".to_string())?;
                    threads = Some(parse_threads_usize(val)?);
                } else if arg.starts_with('-') {
                    return Err(format!("unknown option `{arg}` for `laminar {subcmd}`"));
                } else if file.is_none() {
                    file = Some(arg.clone());
                } else {
                    return Err(format!(
                        "unexpected positional argument `{arg}` (expected a single `<file.lam>`)"
                    ));
                }
                idx += 1;
            }

            if no_verify && strict_i64 {
                return Err(
                    "cannot combine `--strict-i64` with `--no-verify` on `laminar emit-c` (Stage-5 `Oct_≠` verification is disabled)"
                        .to_string(),
                );
            }

            let file = file.ok_or_else(|| format!("missing `<file.lam>` for `laminar {subcmd}`"))?;
            match (subcmd, entry, reactor) {
                (_, Some(_), Some(_)) => Err(format!(
                    "cannot specify both `--entry <proc>` and `--reactor <Name>` on `laminar {subcmd}`"
                )),
                ("run", None, None) => Err(
                    "`laminar run` requires either `--entry <proc>` or `--reactor <Name>`"
                        .to_string(),
                ),
                ("emit-c", None, None) => {
                    if !raw_args.is_empty() {
                        return Err(
                            "`--arg` is only valid with `--entry <proc>`, not library mode"
                                .to_string(),
                        );
                    }
                    if steps.is_some() {
                        return Err(
                            "`--steps` is only valid with `--reactor <Name>`, not library mode"
                                .to_string(),
                        );
                    }
                    if threads.is_some() {
                        return Err(
                            "--threads is only valid with --reactor <Name>, not library mode"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::EmitC {
                        file,
                        package_root,
                        mode: EmitCMode::Library,
                        threads: DEFAULT_CODEGEN_THREADS,
                        slab_pool,
                        monitored_ffi,
                        no_verify,
                        strict_i64,
                        diag_fmt,
                    })
                }
                ("run", Some(e_name), None) => {
                    if steps.is_some() {
                        return Err(
                            "`--steps` is only valid with `--reactor <Name>`, not `--entry <proc>`"
                                .to_string(),
                        );
                    }
                    if threads.is_some() {
                        return Err(
                            "--threads is only valid with --reactor <Name>, not --entry <proc>"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::RunProc {
                        file,
                        package_root,
                        entry: e_name,
                        raw_args,
                        strict_i64,
                        diag_fmt,
                    })
                }
                ("emit-c", Some(e_name), None) => {
                    if steps.is_some() {
                        return Err(
                            "`--steps` is only valid with `--reactor <Name>`, not `--entry <proc>`"
                                .to_string(),
                        );
                    }
                    if threads.is_some() {
                        return Err(
                            "--threads is only valid with --reactor <Name>, not --entry <proc>"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::EmitC {
                        file,
                        package_root,
                        mode: EmitCMode::ProcEntry {
                            entry: e_name,
                            raw_args,
                        },
                        threads: DEFAULT_CODEGEN_THREADS,
                        slab_pool,
                        monitored_ffi,
                        no_verify,
                        strict_i64,
                        diag_fmt,
                    })
                }
                ("run", None, Some(r_name)) => {
                    if !raw_args.is_empty() {
                        return Err(
                            "`--arg` is only valid with `--entry <proc>`, not `--reactor <Name>`"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::RunReactor {
                        file,
                        package_root,
                        reactor: r_name,
                        steps: steps.unwrap_or(DEFAULT_REACTOR_RUN_STEPS),
                        threads: threads.unwrap_or(DEFAULT_SCHEDULER_THREADS),
                        strict_i64,
                        diag_fmt,
                    })
                }
                ("emit-c", None, Some(r_name)) => {
                    if !raw_args.is_empty() {
                        return Err(
                            "`--arg` is only valid with `--entry <proc>`, not `--reactor <Name>`"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::EmitC {
                        file,
                        package_root,
                        mode: EmitCMode::ReactorSteps {
                            reactor: r_name,
                            steps: steps.unwrap_or(DEFAULT_REACTOR_RUN_STEPS),
                        },
                        threads: threads.unwrap_or(DEFAULT_CODEGEN_THREADS),
                        slab_pool,
                        monitored_ffi,
                        no_verify,
                        strict_i64,
                        diag_fmt,
                    })
                }
                _ => unreachable!("matched only `emit-c` and `run`"),
            }
        }

        other => Err(format!("unknown subcommand `{other}` ({USAGE_SUMMARY})")),
    }
}

fn parse_diag_format(raw: &str) -> Result<DiagnosticFormat, String> {
    match raw {
        "text" => Ok(DiagnosticFormat::Text),
        "json" => Ok(DiagnosticFormat::JsonLines),
        other => Err(format!(
            "invalid `--diagnostics={other}` (expected `text` or `json`)"
        )),
    }
}

fn parse_steps_usize(raw: &str) -> Result<usize, String> {
    raw.parse::<usize>()
        .map_err(|_| format!("invalid `--steps {raw}` (expected non-negative integer)"))
}

fn parse_threads_usize(raw: &str) -> Result<usize, String> {
    match raw.parse::<usize>() {
        Ok(n) if (1..=MAX_SCHEDULER_THREADS).contains(&n) => Ok(n),
        _ => Err(format!(
            "invalid --threads {raw} (expected positive integer in 1..={MAX_SCHEDULER_THREADS})"
        )),
    }
}

/// Parses a CLI `--arg <lit>` value (`42`, `-5`, `true`, `false`, `b"..."`,
/// `buf[1, 2]`, `list[...]`, `(a, b)`, `none`, `some(v)`).
pub fn parse_rtval_lit(raw: &str, next_id: &mut u64) -> Result<RtVal, String> {
    let s = raw.trim();
    if s == "true" {
        return Ok(RtVal::Bool(true));
    }
    if s == "false" {
        return Ok(RtVal::Bool(false));
    }
    if s == "none" {
        return Ok(RtVal::Inl(None));
    }
    if s.starts_with("b\"") {
        let octets = decode_byte_literal_str(s)?;
        return Ok(RtVal::shared_bytes(
            octets.into_iter().map(i64::from).collect::<Vec<_>>(),
        ));
    }
    if let Some(inner) = s.strip_prefix("some(").and_then(|r| r.strip_suffix(')')) {
        let v = parse_rtval_lit(inner, next_id)?;
        return Ok(RtVal::Inr(Some(Box::new(v))));
    }
    if let Some(inner) = s.strip_prefix("buf[").and_then(|r| r.strip_suffix(']')) {
        let id = *next_id;
        *next_id += 1;
        let inner = inner.trim();
        if inner.is_empty() {
            return Ok(RtVal::buf(id, Vec::new()));
        }
        let mut words = Vec::new();
        for item in split_top_level_commas(inner) {
            let w = item
                .trim()
                .parse::<i64>()
                .map_err(|_| format!("expected 64-bit integer inside `buf[...]`, found `{item}`"))?;
            words.push(w);
        }
        return Ok(RtVal::buf(id, words));
    }
    if let Some(inner) = s.strip_prefix("list[").and_then(|r| r.strip_suffix(']')) {
        let inner = inner.trim();
        if inner.is_empty() {
            return Ok(RtVal::List(Vec::new()));
        }
        let mut elems = Vec::new();
        for item in split_top_level_commas(inner) {
            elems.push(parse_rtval_lit(item, next_id)?);
        }
        return Ok(RtVal::List(elems));
    }
    if let Some(inner) = s.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        let parts = split_top_level_commas(inner);
        if parts.len() == 2 {
            let l = parse_rtval_lit(parts[0], next_id)?;
            let r = parse_rtval_lit(parts[1], next_id)?;
            return Ok(RtVal::Pair(Box::new(l), Box::new(r)));
        }
    }
    s.parse::<i64>()
        .map(RtVal::Int)
        .map_err(|_| format!("unsupported literal `{s}` (use `<Int>`, `true|false`, `b\"...\"`, `buf[...]`, `list[...]`, `none`, or `some(...)`)"))
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        match ch {
            '"' => in_quotes = true,
            '[' | '(' | '{' => depth += 1,
            ']' | ')' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(s[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(s[start..].trim());
    parts
}

fn format_rtval(val: &RtVal) -> String {
    match val {
        RtVal::Int(n) => n.to_string(),
        RtVal::Bool(b) => b.to_string(),
        RtVal::Pair(a, b) => format!("({}, {})", format_rtval(a), format_rtval(b)),
        RtVal::Inl(None) => "inl(())".to_string(),
        RtVal::Inl(Some(v)) => format!("inl({})", format_rtval(v)),
        RtVal::Inr(None) => "inr(())".to_string(),
        RtVal::Inr(Some(v)) => format!("inr({})", format_rtval(v)),
        RtVal::Shared(inner) => match inner.as_ref() {
            RtVal::Bytes(words) if words.iter().all(|&w| (0..=255).contains(&w)) => {
                let octets: Vec<u8> = words.iter().map(|&w| w as u8).collect();
                format_byte_literal(&octets)
            }
            _ => format!("!{}", format_rtval(inner)),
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
            let es: Vec<String> = items.iter().map(format_rtval).collect();
            format!("list[{}]", es.join(", "))
        }
        RtVal::Zipper(z) => format!("{z:?}"),
    }
}

fn format_maybe_port_val(val: &RtVal) -> String {
    match val {
        RtVal::Inl(None) => "Absent".to_string(),
        RtVal::Inr(None) => "Present(())".to_string(),
        RtVal::Inr(Some(inner)) => format!("Present({})", format_rtval(inner)),
        other => format_rtval(other),
    }
}

fn count_linear_resources(val: &RtVal) -> usize {
    match val {
        RtVal::Buf { .. } | RtVal::Handle { .. } | RtVal::Receipt { .. } => 1,
        RtVal::Pair(a, b) => count_linear_resources(a) + count_linear_resources(b),
        RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) => count_linear_resources(v),
        RtVal::List(items) => items.iter().map(count_linear_resources).sum(),
        RtVal::Zipper(_) => 1,
        RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Shared(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => 0,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{run_cli, run_cli_with_fs};

    fn fixture_map() -> BTreeMap<&'static str, &'static str> {
        BTreeMap::from([
            (
                "packet_header.lam",
                "\
extern proc len_buf(b: Buf / Buf) -> Int;
extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;

requires 1 <= len(b)
ensures  len(b) >= 1
proc write_header_and_freeze(b: Buf, magic: Int, ver: Int) -> !Bytes {
  let n = len_buf(~b);
  assert 0 < n;
  set_buf(~b, 0, magic);
  append_int(~b, ver);
  freeze_buf(b)
}
",
            ),
            (
                "nth_lens.lam",
                "\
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
",
            ),
            (
                "conservation.lam",
                "\
reactor Sender {
  state  sent : Int = 0;
  input  tick : 1;
  output xfer : Int;

  reaction emit priority 1 (
    state:    sent : Int / Int,
    triggers: (tick),
    effects:  (xfer : OutShare(Int))
  ) -> 1 {
    ~sent := sent + 1;
    set(~xfer, 1);
  }
}

reactor Receiver {
  state rcvd : Int = 0;
  input xfer : Int;

  reaction ingest priority 1 (
    state:    rcvd : Int / Int,
    triggers: (v : xfer)
  ) -> 1 {
    ~rcvd := rcvd + v;
  }
}

reactor Conservation {
  input tick : 1;
  child snd = Sender;
  child rcv = Receiver;
  connect tick -> snd.tick;
  connect snd.xfer -> rcv.xfer;
  invariant snd.sent - rcv.rcvd == 0;
}
",
            ),
            (
                "retry_worker.lam",
                "\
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
",
            ),
            (
                "missing_tilde.lam",
                "\
proc bump_counter(total: Int / Int, delta: Int) -> 1 {
  total := total + delta;
}
",
            ),
            (
                "curried_sig.lam",
                "\
proc add_curried(x: Int) -> Int -> Int {
  fn(y: Int) -> Int { x + y }
}
",
            ),
            (
                "self_merge.lam",
                "\
extern proc merge_into(dst: Buf / Buf, src: Buf / Buf) -> 1;
proc self_merge(b: Buf / Buf) -> 1 {
  merge_into(~b, ~b)
}
",
            ),
            (
                "bounds_off_by_one.lam",
                "\
extern proc len_buf(b: Buf / Buf) -> Int;
extern proc set_buf(b: Buf / Buf, idx: Int, val: Int) -> 1;
requires 0 <= i && i <= len(b)
proc write_slot_buggy(b: Buf, i: Int, val: Int) -> Buf {
  let n = len_buf(~b);
  assert i < n;
  set_buf(~b, i, val);
  b
}
",
            ),
            (
                "bad_broadcast.lam",
                "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc checksum_and_free(b: Buf) -> Int;

reactor Producer {
  input  seed : Int;
  output pkt  : Buf;
  reaction emit stateless (triggers: (s : seed), effects: (pkt : OutLin(Buf))) -> 1 {
    send(~pkt, alloc_buf(s));
  }
}

reactor Consumer {
  input pkt : Buf;
  reaction ingest stateless (triggers: (b : pkt)) -> 1 {
    let _ = checksum_and_free(b);
  }
}

reactor BadBroadcast {
  input seed : Int;
  child src = Producer;
  child c1  = Consumer;
  child c2  = Consumer;
  connect seed -> src.seed;
  connect src.pkt -> c1.pkt;
  connect src.pkt -> c2.pkt;
}
",
            ),
        ])
    }

    fn exec_mem(args: &[&str]) -> super::CliOutcome {
        let fixtures = fixture_map();
        run_cli(args, |p| {
            fixtures
                .get(p)
                .map(|s| (*s).to_string())
                .ok_or_else(|| format!("missing fixture `{p}`"))
        })
    }

    #[test]
    fn pos_01_through_04_subcommands_match_spec_004_outputs() {
        // POS-01: `laminar emit-lpvm packet_header.lam` (optimized vs `--unoptimized`)
        let out_opt = exec_mem(&["emit-lpvm", "packet_header.lam"]);
        assert_eq!(out_opt.exit_code, 0);
        assert!(out_opt.stderr.is_empty());
        assert!(out_opt.stdout.contains("requires <=(1, len(b_0))"));
        assert!(out_opt.stdout.contains("ensures  >=(len(b_0), 1)"));
        assert!(!out_opt.stdout.contains("len_buf("));
        assert!(!out_opt.stdout.contains("assert_cmp"));
        assert!(out_opt.stdout.contains("set_buf("));
        assert!(out_opt.stdout.contains("append_int("));
        assert!(out_opt.stdout.contains("freeze_buf("));

        let out_unopt = exec_mem(&["emit-lpvm", "packet_header.lam", "--unoptimized"]);
        assert_eq!(out_unopt.exit_code, 0);
        assert!(out_unopt.stdout.contains("len_buf("));
        assert!(out_unopt.stdout.contains("assert_cmp"));

        // Execute `write_header_and_freeze` via `laminar run --entry`:
        let run_pkt = exec_mem(&[
            "run",
            "packet_header.lam",
            "--entry",
            "write_header_and_freeze",
            "--arg",
            "buf[0, 5]",
            "--arg",
            "42",
            "--arg",
            "9",
        ]);
        assert_eq!(run_pkt.exit_code, 0);
        assert!(run_pkt.stdout.contains("outputs = [b\"*\\x05\\t\"]"));
        assert!(run_pkt.stdout.contains("live_bufs = 0, frozen_bufs = 1, freed_bufs = 0"));

        // POS-02: `laminar verify nth_lens.lam` & `laminar run nth_lens.lam --entry write_ninety_nine`
        let ver_02 = exec_mem(&["verify", "nth_lens.lam"]);
        assert_eq!(ver_02.exit_code, 0);
        assert_eq!(
            ver_02.stdout,
            "OK: verified nth_lens.lam (3 proc(s), 0 reactor(s))\n"
        );

        let run_02 = exec_mem(&[
            "run",
            "nth_lens.lam",
            "--entry",
            "write_ninety_nine",
            "--arg",
            "list[buf[10], buf[20], buf[30]]",
            "--arg",
            "1",
        ]);
        assert_eq!(run_02.exit_code, 0);
        assert!(run_02
            .stdout
            .contains("outputs = [list[buf#1[10], buf#2[20, 99], buf#3[30]]]"));

        // POS-03: `laminar verify conservation.lam`
        let ver_03 = exec_mem(&["verify", "conservation.lam"]);
        assert_eq!(ver_03.exit_code, 0);
        assert_eq!(
            ver_03.stdout,
            "OK: verified conservation.lam (3 proc(s), 3 reactor(s))\n"
        );

        // POS-04: `laminar verify retry_worker.lam` & `laminar run retry_worker.lam --reactor RetryWorker`
        let ver_04 = exec_mem(&["verify", "retry_worker.lam"]);
        assert_eq!(ver_04.exit_code, 0);
        assert_eq!(
            ver_04.stdout,
            "OK: verified retry_worker.lam (3 proc(s), 1 reactor(s))\n"
        );

        let run_04 = exec_mem(&[
            "run",
            "retry_worker.lam",
            "--reactor",
            "RetryWorker",
            "--steps",
            "5",
        ]);
        assert_eq!(run_04.exit_code, 0);
        assert_eq!(
            run_04.stdout,
            "OK: RetryWorker completed 4 tag step(s) through (0, 3)\n  state attempts = 3\n  last output done = Present(16)\n  live_bufs = 0, leaked = 0\n"
        );
    }

    #[test]
    fn neg_01_through_04_and_check_vs_verify_boundary_obey_spec_004() {
        // NEG-01A: `missing_tilde.lam`
        let n01a = exec_mem(&["check", "missing_tilde.lam"]);
        assert_eq!(n01a.exit_code, 1);
        assert!(n01a.stderr.is_empty());
        assert!(n01a
            .stdout
            .starts_with("FAIL [E-PARSE-MISSING-TILDE] missing_tilde.lam:2:3"));

        // NEG-01B: `curried_sig.lam`
        let n01b = exec_mem(&["check", "curried_sig.lam"]);
        assert_eq!(n01b.exit_code, 1);
        assert!(n01b
            .stdout
            .starts_with("FAIL [E-PARSE-CURRIED-FN] curried_sig.lam:1:33"));

        // NEG-02: `self_merge.lam`
        let n02 = exec_mem(&["check", "self_merge.lam"]);
        assert_eq!(n02.exit_code, 1);
        assert!(n02
            .stdout
            .starts_with("FAIL [E-FLOW-BORROW-CONFLICT] self_merge.lam:3:18"));

        // NEG-03: `bounds_off_by_one.lam` (`check` skips Stage 4 -> exit 0; `verify --diagnostics=json` -> exit 1!)
        let chk_03 = exec_mem(&["check", "bounds_off_by_one.lam"]);
        assert_eq!(chk_03.exit_code, 0);
        assert_eq!(chk_03.stdout, "OK: checked bounds_off_by_one.lam\n");

        let ver_03_json = exec_mem(&["verify", "bounds_off_by_one.lam", "--diagnostics=json"]);
        assert_eq!(ver_03_json.exit_code, 1);
        assert!(ver_03_json.stderr.is_empty());
        let lines: Vec<&str> = ver_03_json.stdout.lines().collect();
        assert_eq!(lines.len(), 1);
        assert!(lines[0].starts_with(
            "{\"code\":\"E-VERIFY-UNPROVEN-ASSERT\",\"location\":{\"file\":\"bounds_off_by_one.lam\",\"start_line\":4,\"start_col\":1,\"end_line\":9,\"end_col\":2}"
        ));
        assert!(lines[0].ends_with('}'));

        // NEG-04: `bad_broadcast.lam`
        let n04 = exec_mem(&["check", "bad_broadcast.lam"]);
        assert_eq!(n04.exit_code, 1);
        assert!(n04.stdout.contains("FAIL [E-REACTOR-LINEAR-FANOUT]"));
    }

    #[test]
    fn cli_exit_code_2_errors_and_flag_validation() {
        // Missing subcommand / bad flags -> exit code `2` on `stderr`, empty `stdout`!
        for bad in [
            &[][..],
            &["unknown-cmd", "a.lam"][..],
            &["check"][..],
            &["check", "a.lam", "--diagnostics=xml"][..],
            &["check", "a.lam", "--package-root"][..],
            &["check", "a.lam", "--package-root="][..],
            &["run", "a.lam"][..],
            &["run", "a.lam", "--entry", "f", "--reactor", "R"][..],
            &["check", "does_not_exist_anywhere.lam"][..],
        ] {
            let out = run_cli_with_fs(bad);
            assert_eq!(out.exit_code, 2, "expected exit 2 for {bad:?}, got {out:?}");
            assert!(out.stdout.is_empty());
            assert!(out.stderr.starts_with("CLI ERROR: "));
        }
    }

    #[test]
    fn spec_005_006_007_package_root_byte_args_and_unbound_extern_cli() {
        let virtual_fs = BTreeMap::from([
            (
                "ws/pkg/math.lam",
                "\
requires 0 < d
proc safe_div(n: Int, d: Int) -> Int {
  n / d
}
",
            ),
            (
                "ws/cmd/app.lam",
                "\
import \"../pkg/math.lam\" exposing (safe_div);

proc quarter(total: Int) -> Int {
  safe_div(total, 4)
}
",
            ),
            (
                "ws/cmd/escape.lam",
                "\
import \"../../outside.lam\" exposing (leak);
proc f() -> Int { leak() }
",
            ),
            (
                "magic_parser.lam",
                "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc get_byte(s: !Bytes, idx: Int) -> Int;

ensures 0 <= result && result <= 255
proc parse_lam_v1_flags(pkt: !Bytes) -> Int {
  let magic = b\"LAM\\x01\";
  assert len_bytes(magic) == 4;
  if len_bytes(pkt) < 5 {
    0
  } else {
    if get_byte(pkt, 0) == get_byte(magic, 0) && get_byte(pkt, 3) == get_byte(magic, 3) {
      get_byte(pkt, 4)
    } else {
      0
    }
  }
}
",
            ),
            (
                "frame_packet.lam",
                "\
extern proc alloc_buf() -> Buf;
extern proc append_bytes(b: Buf / Buf, s: !Bytes) -> 1;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc freeze_buf(b: Buf) -> !Bytes;

ensures len(result) == 5
proc frame_v1_tag(tag: Int) -> !Bytes {
  let b = alloc_buf();
  append_bytes(~b, b\"LAM\\x01\");
  append_int(~b, tag);
  freeze_buf(b)
}
",
            ),
            (
                "missing_host.lam",
                "\
extern proc tx_packet(pkt: !Bytes) -> 1;

proc send_empty() -> 1 {
  tx_packet(b\"PING\");
}
",
            ),
        ]);

        let exec_v = |args: &[&str]| {
            run_cli(args, |p| {
                virtual_fs
                    .get(p)
                    .map(|s| (*s).to_string())
                    .ok_or_else(|| format!("missing virtual file `{p}`"))
            })
        };

        // 1. Spec 005 POS-03: `--package-root ws` normalizes `Span.file` & summary to `cmd/app.lam`
        let ver_pkg = exec_v(&["verify", "ws/cmd/app.lam", "--package-root", "ws"]);
        assert_eq!(ver_pkg.exit_code, 0, "{ver_pkg:?}");
        assert_eq!(ver_pkg.stdout, "OK: verified cmd/app.lam (2 proc(s), 0 reactor(s))\n");

        let run_pkg = exec_v(&[
            "run",
            "ws/cmd/app.lam",
            "--package-root=ws",
            "--entry",
            "quarter",
            "--arg",
            "40",
        ]);
        assert_eq!(run_pkg.exit_code, 0, "{run_pkg:?}");
        assert!(run_pkg.stdout.contains("outputs = [10]"));

        // Entry outside `--package-root` -> exit code `2`; `..` import escape inside `.lam` -> exit code `1` (`E-IMPORT-INVALID-PATH`)!
        let out_of_root = exec_v(&["check", "magic_parser.lam", "--package-root", "ws"]);
        assert_eq!(out_of_root.exit_code, 2);
        assert!(out_of_root.stderr.contains("lies outside `--package-root ws`"));

        let esc_import = exec_v(&["check", "ws/cmd/escape.lam", "--package-root", "ws"]);
        assert_eq!(esc_import.exit_code, 1);
        assert!(esc_import.stdout.starts_with("FAIL [E-IMPORT-INVALID-PATH] cmd/escape.lam:1:8"));

        // 2. Spec 006 POS-01 & POS-02: `--arg 'b"LAM\x01\x2a"'` and `b"LAM\x01\x7f"` output formatting (+ wide word fallback)
        let run_magic = exec_v(&[
            "run",
            "magic_parser.lam",
            "--entry",
            "parse_lam_v1_flags",
            "--arg",
            "b\"LAM\\x01\\x2a\"",
        ]);
        assert_eq!(run_magic.exit_code, 0, "{run_magic:?}");
        assert!(run_magic.stdout.contains("outputs = [42]"));
        assert!(run_magic.stdout.contains("live_bufs = 0, frozen_bufs = 0, freed_bufs = 0"));

        let run_frame = exec_v(&[
            "run",
            "frame_packet.lam",
            "--entry",
            "frame_v1_tag",
            "--arg",
            "127",
        ]);
        assert_eq!(run_frame.exit_code, 0, "{run_frame:?}");
        assert!(run_frame.stdout.contains("outputs = [b\"LAM\\x01\\x7f\"]"));
        assert!(run_frame.stdout.contains("live_bufs = 0, frozen_bufs = 1, freed_bufs = 0"));

        let run_wide = exec_v(&[
            "run",
            "frame_packet.lam",
            "--entry",
            "frame_v1_tag",
            "--arg",
            "300",
        ]);
        assert_eq!(run_wide.exit_code, 0);
        assert!(run_wide.stdout.contains("outputs = [!bytes[76, 65, 77, 1, 300]]"));

        // Invalid `--arg b"\xGG"` -> exit code `2` CLI error
        let bad_b_arg = exec_v(&[
            "run",
            "magic_parser.lam",
            "--entry",
            "parse_lam_v1_flags",
            "--arg",
            "b\"\\xGG\"",
        ]);
        assert_eq!(bad_b_arg.exit_code, 2);
        assert!(bad_b_arg.stderr.starts_with("CLI ERROR: invalid `--arg b\"\\xGG\"`"));

        // 3. Spec 007 NEG-01: `laminar verify` succeeds (`0`), while `laminar run` emits `E-FFI-UNBOUND-EXTERN` (`1`)!
        let ver_ext = exec_v(&["verify", "missing_host.lam"]);
        assert_eq!(ver_ext.exit_code, 0);

        let run_ext = exec_v(&[
            "run",
            "missing_host.lam",
            "--entry",
            "send_empty",
            "--diagnostics=json",
        ]);
        assert_eq!(run_ext.exit_code, 1, "{run_ext:?}");
        assert!(run_ext.stderr.is_empty());
        assert!(run_ext.stdout.starts_with("{\"code\":\"E-FFI-UNBOUND-EXTERN\""));
    }

    #[test]
    fn spec_008_009_010_cli_host_monitors_slice_bytes_and_zeno_check_vs_verify() {
        use laminar_core::PlainType;
        use laminar_lpvm::{frozen_bytes_type, ExternSig, HostPurity, HostRegistry, RtVal};

        let virtual_fs = BTreeMap::from([
            (
                "bad_scalar_return.lam",
                "\
extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
  requires 0 <= off && off + 2 <= len(pkt)
  ensures  0 <= result && result <= 65535;

requires 0 <= off && off + 2 <= len(pkt)
proc decode_port(pkt: !Bytes, off: Int) -> Int {
  let port = read_u16_be(pkt, off);
  assert 0 <= port;
  port
}
",
            ),
            (
                "strip_header.lam",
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
    assert len_bytes(hdr) == 4;
    if eq_bytes(hdr, b\"LAM\\x01\") {
      let plen = len_bytes(pkt);
      let body = slice_bytes(pkt, 4, plen - 4);
      assert len_bytes(body) == plen - 4;
      body
    } else {
      b\"\"
    }
  }
}
",
            ),
            (
                "bad_eq_converse.lam",
                "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc eq_bytes(a: !Bytes, b: !Bytes) -> Bool;

proc reject_eq_converse(pkt: !Bytes) -> Int {
  if eq_bytes(pkt, b\"LAM\\x01\") {
    1
  } else {
    assert len_bytes(pkt) != 4;
    0
  }
}
",
            ),
            (
                "retry_unannotated.lam",
                "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc append_int(b: Buf / Buf, x: Int) -> 1;
extern proc checksum_and_free(b: Buf) -> Int;

reactor RetryWorker {
  state attempts : Int = 0;
  output done    : Int;
  logical action retry : Buf [min_delay: 0, min_spacing: 0, policy: Defer];

  reaction boot priority 1 (
    state:    attempts : Int / Int,
    triggers: (startup),
    actions:  (retry : ActCap(Buf))
  ) -> 1 {
    ~attempts := 1;
    schedule(~retry, 0, alloc_buf(10));
  }

  reaction step priority 2 (
    state:    attempts : Int / Int,
    triggers: (b : retry),
    effects:  (done : OutShare(Int)),
    actions:  (retry : ActCap(Buf))
  ) -> 1 {
    append_int(~b, attempts);
    if attempts >= 3 {
      set(~done, checksum_and_free(b));
    } else {
      ~attempts := attempts + 1;
      schedule(~retry, 0, b);
    }
  }
}
",
            ),
        ]);

        let load_v = |p: &str| {
            virtual_fs
                .get(p)
                .map(|s| (*s).to_string())
                .ok_or_else(|| format!("missing virtual file `{p}`"))
        };

        // 1. Spec 008 NEG-01: `laminar run` with faulty host callback emits `E-FFI-CONTRACT-VIOLATION`
        //    with exit code `1` on `stdout` in both `text` and `json` modes!
        let mut bad_host = HostRegistry::new();
        bad_host
            .register_raw(
                ExternSig::new(
                    "read_u16_be",
                    vec![frozen_bytes_type(), PlainType::int()],
                    vec![PlainType::int()],
                ),
                HostPurity::EffectRoot,
                |_ctx, _args| Ok(vec![RtVal::Int(-1)]),
            )
            .expect("register bad read_u16_be");

        let mon_txt = super::run_cli_with_host(
            [
                "run",
                "bad_scalar_return.lam",
                "--entry",
                "decode_port",
                "--arg",
                "b\"\\x01\\xbb\"",
                "--arg",
                "0",
            ],
            load_v,
            &mut bad_host,
        );
        assert_eq!(mon_txt.exit_code, 1, "{mon_txt:?}");
        assert!(mon_txt.stderr.is_empty());
        assert!(mon_txt
            .stdout
            .starts_with("FAIL [E-FFI-CONTRACT-VIOLATION] bad_scalar_return.lam:1:1"));

        let mon_json = super::run_cli_with_host(
            [
                "run",
                "bad_scalar_return.lam",
                "--entry",
                "decode_port",
                "--arg",
                "b\"\\x01\\xbb\"",
                "--arg",
                "0",
                "--diagnostics=json",
            ],
            load_v,
            &mut bad_host,
        );
        assert_eq!(mon_json.exit_code, 1);
        assert!(mon_json.stderr.is_empty());
        assert!(mon_json
            .stdout
            .starts_with("{\"code\":\"E-FFI-CONTRACT-VIOLATION\",\"location\":{\"file\":\"bad_scalar_return.lam\",\"start_line\":1,\"start_col\":1"));

        // 2. Spec 009 POS-01 & NEG-03: `strip_header.lam` and `bad_eq_converse.lam`
        let ver_strip = run_cli(["verify", "strip_header.lam"], load_v);
        assert_eq!(ver_strip.exit_code, 0, "{ver_strip:?}");

        let run_strip = run_cli(
            [
                "run",
                "strip_header.lam",
                "--entry",
                "strip_lam_header",
                "--arg",
                "b\"LAM\\x01\\xde\\xad\"",
            ],
            load_v,
        );
        assert_eq!(run_strip.exit_code, 0, "{run_strip:?}");
        assert!(run_strip.stdout.contains("outputs = [b\"\\xde\\xad\"]"));

        let chk_conv = run_cli(["check", "bad_eq_converse.lam"], load_v);
        assert_eq!(chk_conv.exit_code, 0);
        let ver_conv = run_cli(["verify", "bad_eq_converse.lam", "--diagnostics=json"], load_v);
        assert_eq!(ver_conv.exit_code, 1);
        assert!(ver_conv.stdout.starts_with("{\"code\":\"E-VERIFY-UNPROVEN-ASSERT\""));

        // 3. Spec 010 NEG-01: `laminar check` accepts unannotated zero-delay cycle (`0`),
        //    while `laminar verify` and `laminar run` reject it with `E-VERIFY-ZENO-MICROSTEP` (`1`)!
        let chk_zeno = run_cli(["check", "retry_unannotated.lam"], load_v);
        assert_eq!(chk_zeno.exit_code, 0, "{chk_zeno:?}");
        assert_eq!(chk_zeno.stdout, "OK: checked retry_unannotated.lam\n");

        let ver_zeno = run_cli(["verify", "retry_unannotated.lam"], load_v);
        assert_eq!(ver_zeno.exit_code, 1);
        assert!(ver_zeno
            .stdout
            .starts_with("FAIL [E-VERIFY-ZENO-MICROSTEP] retry_unannotated.lam:5:1"));

        let run_zeno = run_cli(
            [
                "run",
                "retry_unannotated.lam",
                "--reactor",
                "RetryWorker",
                "--diagnostics=json",
            ],
            load_v,
        );
        assert_eq!(run_zeno.exit_code, 1);
        assert!(run_zeno
            .stdout
            .starts_with("{\"code\":\"E-VERIFY-ZENO-MICROSTEP\""));
    }

    #[test]
    fn spec_011_012_strict_i64_emit_c_and_codegen_diagnostics() {
        let virtual_fs = BTreeMap::from([
            (
                "frame_codec.lam",
                "\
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
",
            ),
            (
                "tlv_overflow.lam",
                "\
extern proc len_bytes(s: !Bytes) -> Int;
extern proc slice_bytes(s: !Bytes, off: Int, n: Int) -> !Bytes;

requires 0 <= off && 1 <= pay_len
proc tlv_slice_unchecked_sum(frame: !Bytes, off: Int, pay_len: Int) -> !Bytes {
  let end = off + pay_len;
  if end <= len_bytes(frame) {
    slice_bytes(frame, off, pay_len)
  } else {
    b\"\"
  }
}
",
            ),
            (
                "div_min_neg_one.lam",
                "\
proc div_nonzero_only(x: Int, d: Int) -> Int {
  if d != 0 {
    x / d
  } else {
    0
  }
}
",
            ),
            (
                "empty_param.lam",
                "\
proc ex_falso(impossible: 0) -> Int {
  0
}
",
            ),
            (
                "handle_entry.lam",
                "\
extern proc close_handle(h: Handle) -> ClosedReceipt;

proc rotate(h: Handle) -> ClosedReceipt {
  close_handle(h)
}
",
            ),
            (
                "nth_lens.lam",
                "\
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
",
            ),
        ]);

        let exec_v = |args: &[&str]| {
            run_cli(args, |p| {
                virtual_fs
                    .get(p)
                    .map(|s| (*s).to_string())
                    .ok_or_else(|| format!("missing virtual file `{p}`"))
            })
        };

        // 1. `--strict-i64` invalid CLI combinations -> exit code `2` on `stderr` (`specs/011` §1.2).
        for bad in [
            &["check", "frame_codec.lam", "--strict-i64"][..],
            &["emit-lpvm", "frame_codec.lam", "--unoptimized", "--strict-i64"][..],
            &["emit-c"][..],
            &["emit-c", "frame_codec.lam", "--entry", "f", "--reactor", "R"][..],
            &["emit-c", "frame_codec.lam", "--arg", "1"][..],
            &["emit-c", "frame_codec.lam", "--steps", "5"][..],
            &["emit-c", "frame_codec.lam", "--entry", "f", "--steps", "5"][..],
            &["emit-c", "frame_codec.lam", "--reactor", "R", "--arg", "1"][..],
            &["emit-c", "frame_codec.lam", "--entry", "build_and_verify_frame", "--arg", "b\"\\xGG\""][..],
        ] {
            let out = exec_v(bad);
            assert_eq!(out.exit_code, 2, "expected exit 2 for {bad:?}, got {out:?}");
            assert!(out.stdout.is_empty());
            assert!(out.stderr.starts_with("CLI ERROR: "));
        }

        // 2. Bounded `frame_codec.lam` passes `verify`, `emit-lpvm`, `run`, and `emit-c` under `--strict-i64`,
        //    and `emit-c --strict-i64` elides `lam_add_i64_checked` calls cleanly!
        let ver_ok = exec_v(&["verify", "frame_codec.lam", "--strict-i64"]);
        assert_eq!(ver_ok.exit_code, 0, "{ver_ok:?}");
        assert_eq!(
            ver_ok.stdout,
            "OK: verified frame_codec.lam (1 proc(s), 0 reactor(s))\n"
        );

        let lpvm_ok = exec_v(&["emit-lpvm", "frame_codec.lam", "--strict-i64"]);
        assert_eq!(lpvm_ok.exit_code, 0, "{lpvm_ok:?}");
        assert!(lpvm_ok.stdout.contains("build_and_verify_frame("));

        let run_ok = exec_v(&[
            "run",
            "frame_codec.lam",
            "--entry",
            "build_and_verify_frame",
            "--arg",
            "41",
            "--strict-i64",
        ]);
        assert_eq!(run_ok.exit_code, 0, "{run_ok:?}");
        assert!(run_ok.stdout.contains("outputs = [42]"));

        let c_lib = exec_v(&["emit-c", "frame_codec.lam", "--strict-i64"]);
        assert_eq!(c_lib.exit_code, 0, "{c_lib:?}");
        assert!(c_lib.stderr.is_empty());
        assert!(c_lib.stdout.contains("lam_p_build_and_verify_frame("));
        assert!(!c_lib.stdout.contains("int main(void)"));
        // Verify fast-path arithmetic inside `lam_p_build_and_verify_frame` (no checked call in body):
        let proc_def_idx = c_lib
            .stdout
            .find("int64_t lam_p_build_and_verify_frame(")
            .expect("proc definition");
        assert!(!c_lib.stdout[proc_def_idx..].contains("lam_add_i64_checked("));

        // 3. Unbounded `tlv_overflow.lam` and `div_min_neg_one.lam`:
        //    Pass default `AllowMathematical` (`0`, checked C99 helper emitted),
        //    fail `--strict-i64` across `verify`, `emit-lpvm`, `run`, `emit-c` with `E-VERIFY-INT-OVERFLOW` (`1`)!
        let tlv_default = exec_v(&["emit-c", "tlv_overflow.lam"]);
        assert_eq!(tlv_default.exit_code, 0, "{tlv_default:?}");
        let tlv_def_idx = tlv_default
            .stdout
            .find("lam_bytes_t lam_p_tlv_slice_unchecked_sum(")
            .expect("tlv proc definition");
        assert!(tlv_default.stdout[tlv_def_idx..].contains("lam_add_i64_checked("));

        for cmd in [
            &["verify", "tlv_overflow.lam", "--strict-i64"][..],
            &["emit-lpvm", "tlv_overflow.lam", "--strict-i64"][..],
            &["emit-c", "tlv_overflow.lam", "--strict-i64"][..],
            &[
                "run",
                "tlv_overflow.lam",
                "--entry",
                "tlv_slice_unchecked_sum",
                "--arg",
                "b\"ABCD\"",
                "--arg",
                "0",
                "--arg",
                "1",
                "--strict-i64",
            ][..],
        ] {
            let out = exec_v(cmd);
            assert_eq!(out.exit_code, 1, "expected exit 1 for {cmd:?}, got {out:?}");
            assert!(out.stderr.is_empty());
            assert!(out.stdout.contains("FAIL [E-VERIFY-INT-OVERFLOW]"));
            assert!(out.stdout.contains("9223372036854775807"));
        }

        let div_json = exec_v(&[
            "verify",
            "div_min_neg_one.lam",
            "--strict-i64",
            "--diagnostics=json",
        ]);
        assert_eq!(div_json.exit_code, 1, "{div_json:?}");
        assert!(div_json.stderr.is_empty());
        assert_eq!(div_json.stdout.lines().count(), 1);
        assert!(div_json.stdout.starts_with("{\"code\":\"E-VERIFY-INT-OVERFLOW\""));
        assert!(div_json.stdout.contains("-9223372036854775808"));

        // 4. `E-CODEGEN-ENTRY-NOT-FOUND`: missing `--entry` and missing `--reactor` (text & JSONL).
        let miss_entry_txt = exec_v(&[
            "emit-c",
            "frame_codec.lam",
            "--entry",
            "missing_entry",
            "--diagnostics=text",
        ]);
        assert_eq!(miss_entry_txt.exit_code, 1, "{miss_entry_txt:?}");
        assert!(miss_entry_txt.stderr.is_empty());
        assert!(miss_entry_txt
            .stdout
            .starts_with("FAIL [E-CODEGEN-ENTRY-NOT-FOUND] frame_codec.lam:1:1"));
        assert!(miss_entry_txt.stdout.contains("build_and_verify_frame"));

        let miss_entry_json = exec_v(&[
            "emit-c",
            "frame_codec.lam",
            "--entry",
            "missing_entry",
            "--diagnostics=json",
        ]);
        assert_eq!(miss_entry_json.exit_code, 1);
        assert_eq!(miss_entry_json.stdout.lines().count(), 1);
        assert!(miss_entry_json
            .stdout
            .starts_with("{\"code\":\"E-CODEGEN-ENTRY-NOT-FOUND\""));

        let miss_reactor = exec_v(&[
            "emit-c",
            "frame_codec.lam",
            "--reactor",
            "MissingReactor",
            "--diagnostics=json",
        ]);
        assert_eq!(miss_reactor.exit_code, 1, "{miss_reactor:?}");
        assert!(miss_reactor.stderr.is_empty());
        assert!(miss_reactor
            .stdout
            .starts_with("{\"code\":\"E-CODEGEN-ENTRY-NOT-FOUND\""));

        // 5. `E-CODEGEN-UNSUPPORTED`: empty type `0`, returned lens `--entry nth_buf`,
        //    non-constructible `Handle` parameter, and wrong `--arg` type.
        let empty_ty = exec_v(&["emit-c", "empty_param.lam"]);
        assert_eq!(empty_ty.exit_code, 1, "{empty_ty:?}");
        assert!(empty_ty.stdout.contains("FAIL [E-CODEGEN-UNSUPPORTED]"));

        let lens_entry = exec_v(&[
            "emit-c",
            "nth_lens.lam",
            "--entry",
            "nth_buf",
            "--arg",
            "list[buf[10]]",
            "--arg",
            "0",
        ]);
        assert_eq!(lens_entry.exit_code, 1, "{lens_entry:?}");
        assert!(lens_entry.stdout.contains("FAIL [E-CODEGEN-UNSUPPORTED]"));
        assert!(lens_entry.stdout.contains("write_ninety_nine"));

        let handle_entry = exec_v(&["emit-c", "handle_entry.lam", "--entry", "rotate", "--arg", "0"]);
        assert_eq!(handle_entry.exit_code, 1, "{handle_entry:?}");
        assert!(handle_entry.stdout.contains("FAIL [E-CODEGEN-UNSUPPORTED]"));

        let wrong_arg = exec_v(&[
            "emit-c",
            "frame_codec.lam",
            "--entry",
            "build_and_verify_frame",
            "--arg",
            "true",
        ]);
        assert_eq!(wrong_arg.exit_code, 1, "{wrong_arg:?}");
        assert!(wrong_arg.stdout.contains("FAIL [E-CODEGEN-UNSUPPORTED]"));
    }

    #[test]
    fn spec_013_parallel_threads_flag_validation_equivalence_and_host_diagnostics() {
        use std::sync::{Arc, Mutex};

        use laminar_core::Span;
        use laminar_lpvm::{HostBuf, HostPurity, HostRegistry, SharedBytes};
        use laminar_pipeline::{
            render_diagnostics, DiagnosticFormat, ReactorSimError, E_SCHED_INVALID_THREADS,
            MAX_SCHEDULER_THREADS,
        };

        let virtual_fs = BTreeMap::from([
            (
                "multicast_router.lam",
                "\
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
",
            ),
            (
                "math.lam",
                "\
proc add_one(x: Int) -> Int {
  x + 1
}
",
            ),
            (
                "parallel_host_pipeline.lam",
                "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc crc32_buf(b: Buf / Buf) -> Int
  ensures 0 <= result && len(post(b)) == len(b);
extern proc freeze_buf(b: Buf) -> !Bytes;
extern proc score_bytes(pkt: !Bytes) -> Int
  ensures 0 <= result;
extern proc emit_summary(total: Int) -> 1;

reactor LeftBranch {
  output out : Int;
  reaction run stateless (
    triggers: (startup),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    let b = alloc_buf(17);
    let c = crc32_buf(~b);
    let _frozen = freeze_buf(b);
    set(~out, c);
  }
}

reactor RightBranch {
  output out : Int;
  reaction run stateless (
    triggers: (startup),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    set(~out, score_bytes(b\"LAM\\x01\"));
  }
}

reactor Sink {
  state last : Int = 0;
  input a    : Int;
  input b    : Int;
  output sum : Int;
  reaction finish priority 1 (
    state:    last : Int / Int,
    triggers: (xa : a, xb : b),
    effects:  (sum : OutShare(Int))
  ) -> 1 {
    let va = case xa { inl(_) => 0, inr(v) => v };
    let vb = case xb { inl(_) => 0, inr(v) => v };
    let total = va + vb;
    emit_summary(total);
    ~last := total;
    set(~sum, total);
  }
}

reactor Pipeline {
  output sum : Int;
  child left  = LeftBranch;
  child right = RightBranch;
  child sink  = Sink;
  connect left.out  -> sink.a;
  connect right.out -> sink.b;
  connect sink.sum  -> sum;
}
",
            ),
            (
                "effect_race.lam",
                "\
extern proc record_audit_seq(seq: Int) -> Int;

reactor WorkerA {
  state last : Int = 0;
  reaction run priority 1 (
    state:    last : Int / Int,
    triggers: (startup)
  ) -> 1 {
    ~last := record_audit_seq(10);
  }
}

reactor WorkerB {
  state last : Int = 0;
  reaction run priority 1 (
    state:    last : Int / Int,
    triggers: (startup)
  ) -> 1 {
    ~last := record_audit_seq(20);
  }
}

reactor RacyPair {
  child a = WorkerA;
  child b = WorkerB;
}
",
            ),
        ]);

        let load_v = |p: &str| {
            virtual_fs
                .get(p)
                .map(|s| (*s).to_string())
                .ok_or_else(|| format!("missing virtual file `{p}`"))
        };

        // 1. NEG-03 CLI `--threads` validation -> deterministic exit code `2` on `stderr`,
        //    empty `stdout` in both text and json diagnostic modes.
        let invalid_cases: &[(&[&str], &str)] = &[
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads", "0"],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads=0", "--diagnostics=json"],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads", "257"],
                "CLI ERROR: invalid --threads 257 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads", "512", "--diagnostics=text"],
                "CLI ERROR: invalid --threads 512 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads", "abc"],
                "CLI ERROR: invalid --threads abc (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads", "-1", "--diagnostics=json"],
                "CLI ERROR: invalid --threads -1 (expected positive integer in 1..=256)\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads"],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--threads="],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["run", "math.lam", "--entry", "add_one", "--arg", "41", "--threads", "2"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["run", "math.lam", "--entry", "add_one", "--arg", "41", "--threads=2", "--diagnostics=json"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["emit-c", "math.lam", "--entry", "add_one", "--arg", "41", "--threads", "2"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["emit-c", "multicast_router.lam", "--threads=2"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not library mode\n",
            ),
            (
                &["check", "multicast_router.lam", "--threads", "2"],
                "CLI ERROR: unknown option `--threads` for `laminar check`\n",
            ),
            (
                &["verify", "multicast_router.lam", "--threads", "2"],
                "CLI ERROR: unknown option `--threads` for `laminar verify`\n",
            ),
            (
                &["emit-lpvm", "multicast_router.lam", "--threads", "2"],
                "CLI ERROR: unknown option `--threads` for `laminar emit-lpvm`\n",
            ),
        ];

        for &(args, expected_stderr) in invalid_cases {
            let out = run_cli(args, load_v);
            assert_eq!(out.exit_code, 2, "expected exit 2 for {args:?}, got {out:?}");
            assert!(out.stdout.is_empty(), "expected empty stdout for {args:?}");
            assert_eq!(
                out.stderr, expected_stderr,
                "unexpected stderr for {args:?}"
            );
        }

        // Verify Rust API `ReactorSimError::InvalidThreadCount::to_diagnostic` renders `E-SCHED-INVALID-THREADS`
        // in both text and JSON formats (`specs/013` §5.1 / `NEG-03`).
        let invalid_err = ReactorSimError::InvalidThreadCount {
            requested: 0,
            max_supported: MAX_SCHEDULER_THREADS,
        };
        let invalid_diag = invalid_err
            .to_diagnostic(Span::point("<reactor>", 1, 1))
            .expect("InvalidThreadCount must produce diagnostic");
        assert_eq!(invalid_diag.code, E_SCHED_INVALID_THREADS);
        assert!(render_diagnostics(std::slice::from_ref(&invalid_diag), DiagnosticFormat::Text)
            .starts_with("FAIL [E-SCHED-INVALID-THREADS]"));
        assert!(render_diagnostics(&[invalid_diag], DiagnosticFormat::JsonLines)
            .starts_with("{\"code\":\"E-SCHED-INVALID-THREADS\""));

        // 2. POS-01: Diamond `!Bytes` multicast `Router` produces byte-identical stdout across
        //    omitted default, `--threads 1`, `--threads=1`, `--threads 2`, `--threads=4`, `--threads 256`.
        let expected_router_stdout = "\
OK: Router completed 1 tag step(s) through (0, 0)
  state slow.ticks = 1
  state agg.total = 122
  last output aux = Present(1)
  last output sum = Present(122)
  live_bufs = 0, leaked = 0
";
        for args in [
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4"][..],
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4", "--threads", "1"][..],
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4", "--threads=1"][..],
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4", "--threads", "2"][..],
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4", "--threads=4"][..],
            &["run", "multicast_router.lam", "--reactor", "Router", "--steps", "4", "--threads", "256"][..],
        ] {
            let out = run_cli(args, load_v);
            assert_eq!(out.exit_code, 0, "failed for {args:?}: {out:?}");
            assert!(out.stderr.is_empty());
            assert_eq!(out.stdout, expected_router_stdout, "mismatch for {args:?}");
        }

        // 3. POS-03: Concurrent `Sync` `PureObserver`/`Pure` + single chained `EffectRoot` sink
        //    via `run_cli_with_host` across `--threads 1`, `--threads 2`, `--threads 4`.
        let emitted: Arc<Mutex<Vec<i64>>> = Arc::new(Mutex::new(Vec::new()));
        let mut sync_host = HostRegistry::new();
        sync_host
            .register_sync_buf_lens_to_int(
                "crc32_buf",
                HostPurity::PureObserver {
                    carrier_in: 0,
                    carrier_out: 1,
                },
                |_ctx, buf: &mut HostBuf<'_>| {
                    let sum: i64 = buf.as_slice().iter().map(|&w| w.abs()).sum();
                    Ok(sum)
                },
            )
            .expect("register sync crc32_buf");
        sync_host
            .register_sync_shared_bytes_to_int(
                "score_bytes",
                HostPurity::Pure,
                |_ctx, pkt: SharedBytes| Ok(pkt.len() as i64 * 10),
            )
            .expect("register sync score_bytes");
        let emitted_cl = Arc::clone(&emitted);
        sync_host
            .register_sync_int_to_unit("emit_summary", move |_ctx, total: i64| {
                emitted_cl.lock().expect("unpoisoned").push(total);
                Ok(())
            })
            .expect("register sync emit_summary");

        let mut prev_out: Option<String> = None;
        for t in ["1", "2", "4"] {
            let out = super::run_cli_with_host(
                [
                    "run",
                    "parallel_host_pipeline.lam",
                    "--reactor",
                    "Pipeline",
                    "--steps",
                    "2",
                    "--threads",
                    t,
                ],
                load_v,
                &mut sync_host,
            );
            assert_eq!(out.exit_code, 0, "threads={t}: {out:?}");
            assert!(out.stderr.is_empty());
            assert!(out.stdout.contains("state sink.last = 57"));
            assert!(out.stdout.contains("last output sum = Present(57)"));
            if let Some(prev) = &prev_out {
                assert_eq!(&out.stdout, prev);
            } else {
                prev_out = Some(out.stdout);
            }
        }
        assert_eq!(*emitted.lock().expect("unpoisoned"), vec![57, 57, 57]);

        // 4. NEG-01 (`E-FFI-NOT-THREAD-SAFE`): `!Sync` local host callback works on `--threads 1`,
        //    rejected before step `0` on `--threads 2` in both text and JSON modes (exit code `1`).
        let mut local_host = HostRegistry::new();
        local_host
            .register_buf_lens_to_int("crc32_buf", |_ctx, buf: &mut HostBuf<'_>| {
                Ok(buf.as_slice().iter().sum())
            })
            .expect("register local crc32_buf");
        local_host
            .register_sync_shared_bytes_to_int(
                "score_bytes",
                HostPurity::Pure,
                |_ctx, pkt: SharedBytes| Ok(pkt.len() as i64 * 10),
            )
            .expect("register sync score_bytes");
        local_host
            .register_sync_int_to_unit("emit_summary", |_ctx, _total: i64| Ok(()))
            .expect("register sync emit_summary");

        let local_t1 = super::run_cli_with_host(
            [
                "run",
                "parallel_host_pipeline.lam",
                "--reactor",
                "Pipeline",
                "--threads",
                "1",
            ],
            load_v,
            &mut local_host,
        );
        assert_eq!(local_t1.exit_code, 0, "{local_t1:?}");

        let local_t2_txt = super::run_cli_with_host(
            [
                "run",
                "parallel_host_pipeline.lam",
                "--reactor",
                "Pipeline",
                "--threads",
                "2",
            ],
            load_v,
            &mut local_host,
        );
        assert_eq!(local_t2_txt.exit_code, 1, "{local_t2_txt:?}");
        assert!(local_t2_txt.stderr.is_empty());
        assert!(local_t2_txt
            .stdout
            .starts_with("FAIL [E-FFI-NOT-THREAD-SAFE]"));

        let local_t2_json = super::run_cli_with_host(
            [
                "run",
                "parallel_host_pipeline.lam",
                "--reactor",
                "Pipeline",
                "--threads",
                "2",
                "--diagnostics=json",
            ],
            load_v,
            &mut local_host,
        );
        assert_eq!(local_t2_json.exit_code, 1, "{local_t2_json:?}");
        assert!(local_t2_json.stderr.is_empty());
        assert_eq!(local_t2_json.stdout.lines().count(), 1);
        assert!(local_t2_json
            .stdout
            .starts_with("{\"code\":\"E-FFI-NOT-THREAD-SAFE\""));

        // 5. NEG-02 (`E-FFI-PARALLEL-EFFECT-RACE`): incomparable reactions calling `EffectRoot`
        //    succeed on `--threads 1`, fail before step `0` on `--threads 2` in text & JSON modes!
        let mut racy_host = HostRegistry::new();
        racy_host
            .register_sync_int_to_int("record_audit_seq", HostPurity::EffectRoot, |_ctx, x| Ok(x))
            .expect("register sync record_audit_seq");

        let racy_t1 = super::run_cli_with_host(
            [
                "run",
                "effect_race.lam",
                "--reactor",
                "RacyPair",
                "--threads",
                "1",
            ],
            load_v,
            &mut racy_host,
        );
        assert_eq!(racy_t1.exit_code, 0, "{racy_t1:?}");

        let racy_t2_txt = super::run_cli_with_host(
            [
                "run",
                "effect_race.lam",
                "--reactor",
                "RacyPair",
                "--threads",
                "2",
            ],
            load_v,
            &mut racy_host,
        );
        assert_eq!(racy_t2_txt.exit_code, 1, "{racy_t2_txt:?}");
        assert!(racy_t2_txt.stderr.is_empty());
        assert!(racy_t2_txt
            .stdout
            .starts_with("FAIL [E-FFI-PARALLEL-EFFECT-RACE]"));

        let racy_t2_json = super::run_cli_with_host(
            [
                "run",
                "effect_race.lam",
                "--reactor",
                "RacyPair",
                "--threads",
                "2",
                "--diagnostics=json",
            ],
            load_v,
            &mut racy_host,
        );
        assert_eq!(racy_t2_json.exit_code, 1, "{racy_t2_json:?}");
        assert!(racy_t2_json.stderr.is_empty());
        assert_eq!(racy_t2_json.stdout.lines().count(), 1);
        assert!(racy_t2_json
            .stdout
            .starts_with("{\"code\":\"E-FFI-PARALLEL-EFFECT-RACE\""));
    }

    #[test]
    fn spec_017_018_horizon7_emit_c_threads_slab_pool_and_monitored_ffi_cli() {
        use laminar_codegen::{
            emit_c_module, CodegenOptions, E_SCHED_INVALID_THREADS as CODEGEN_INVALID_THREADS,
        };
        use laminar_core::LpvmModule;
        use laminar_lpvm::{HostBuf, HostPurity, HostRegistry};

        let virtual_fs = BTreeMap::from([
            (
                "multicast_router.lam",
                "\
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

reactor Hasher {
  input  inp : !Bytes;
  output out : Int;
  reaction run stateless (
    triggers: (p : inp),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    set(~out, len_bytes(p) * 10);
  }
}

reactor Metrics {
  input  inp : !Bytes;
  output out : Int;
  reaction run stateless (
    triggers: (p : inp),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    set(~out, len_bytes(p) + 100);
  }
}

reactor Router {
  output a : Int;
  output b : Int;
  child framer  = Framer;
  child hasher  = Hasher;
  child metrics = Metrics;
  connect framer.frame -> hasher.inp;
  connect framer.frame -> metrics.inp;
  connect hasher.out   -> a;
  connect metrics.out  -> b;
}
",
            ),
            (
                "monitored_ffi.lam",
                "\
extern proc read_u16_be(pkt: !Bytes, off: Int) -> Int
  requires 0 <= off && off + 2 <= len(pkt)
  ensures  0 <= result && result <= 65535;

extern proc append_u32_be(b: Buf / Buf, x: Int) -> Int
  requires 0 <= x
  ensures  result == 4 && len(post(b)) == len(b) + 4;

extern proc freeze_buf(b: Buf) -> !Bytes;

requires 0 <= off && off + 2 <= len(pkt)
ensures  len(result) == len(b) + 4
proc reframe_port(b: Buf, pkt: !Bytes, off: Int) -> !Bytes {
  let port = read_u16_be(pkt, off);
  let _w = append_u32_be(~b, port);
  freeze_buf(b)
}
",
            ),
            (
                "parallel_host.lam",
                "\
extern proc alloc_buf(seed: Int) -> Buf;
extern proc crc32_buf(b: Buf / Buf) -> Int
  ensures 0 <= result && len(post(b)) == len(b);
extern proc free_buf(b: Buf) -> 1;
extern proc record_audit_seq(seq: Int) -> Int;

reactor Left {
  output out : Int;
  reaction run stateless (
    triggers: (startup),
    effects:  (out : OutShare(Int))
  ) -> 1 {
    let b = alloc_buf(17);
    let c = crc32_buf(~b);
    free_buf(b);
    set(~out, c);
  }
}

reactor Right {
  output seq : Int;
  reaction run stateless (
    triggers: (startup),
    effects:  (seq : OutShare(Int))
  ) -> 1 {
    let v = record_audit_seq(1);
    set(~seq, v);
  }
}

reactor RacyRight {
  output seq : Int;
  reaction run stateless (
    triggers: (startup),
    effects:  (seq : OutShare(Int))
  ) -> 1 {
    let v = record_audit_seq(2);
    set(~seq, v);
  }
}

reactor HostNet {
  output a : Int;
  output b : Int;
  child l = Left;
  child r = Right;
  connect l.out -> a;
  connect r.seq -> b;
}

reactor RacyNet {
  output a : Int;
  output b : Int;
  child l = Right;
  child r = RacyRight;
  connect l.seq -> a;
  connect r.seq -> b;
}
",
            ),
        ]);

        let load_v = |p: &str| {
            virtual_fs
                .get(p)
                .map(|s| (*s).to_string())
                .ok_or_else(|| format!("missing virtual file `{p}`"))
        };

        // 1. Exit code `2` flag validation across `emit-c` and non-`emit-c` subcommands.
        let invalid_cases: &[(&[&str], &str)] = &[
            (
                &["emit-c", "multicast_router.lam", "--reactor", "Router", "--threads", "0"],
                "CLI ERROR: invalid --threads 0 (expected positive integer in 1..=256)\n",
            ),
            (
                &["emit-c", "multicast_router.lam", "--reactor", "Router", "--threads=257", "--diagnostics=json"],
                "CLI ERROR: invalid --threads 257 (expected positive integer in 1..=256)\n",
            ),
            (
                &["emit-c", "multicast_router.lam", "--reactor", "Router", "--threads"],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["emit-c", "multicast_router.lam", "--reactor", "Router", "--threads="],
                "CLI ERROR: missing thread count after --threads\n",
            ),
            (
                &["emit-c", "multicast_router.lam", "--threads", "2"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not library mode\n",
            ),
            (
                &["emit-c", "monitored_ffi.lam", "--entry", "reframe_port", "--threads", "2"],
                "CLI ERROR: --threads is only valid with --reactor <Name>, not --entry <proc>\n",
            ),
            (
                &["check", "multicast_router.lam", "--slab-pool"],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["verify", "multicast_router.lam", "--slab-pool"],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["emit-lpvm", "multicast_router.lam", "--slab-pool"],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["run", "multicast_router.lam", "--reactor", "Router", "--slab-pool"],
                "CLI ERROR: --slab-pool is only valid with laminar emit-c\n",
            ),
            (
                &["check", "monitored_ffi.lam", "--monitored-ffi"],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar check`\n",
            ),
            (
                &["verify", "monitored_ffi.lam", "--monitored-ffi"],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar verify`\n",
            ),
            (
                &["emit-lpvm", "monitored_ffi.lam", "--monitored-ffi"],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar emit-lpvm`\n",
            ),
            (
                &["run", "monitored_ffi.lam", "--entry", "reframe_port", "--monitored-ffi"],
                "CLI ERROR: unknown option `--monitored-ffi` for `laminar run`\n",
            ),
            (
                &["emit-c", "monitored_ffi.lam", "--no-verify", "--strict-i64"],
                "CLI ERROR: cannot combine `--strict-i64` with `--no-verify` on `laminar emit-c` (Stage-5 `Oct_≠` verification is disabled)\n",
            ),
        ];

        for &(args, expected_stderr) in invalid_cases {
            let out = run_cli(args, load_v);
            assert_eq!(out.exit_code, 2, "expected exit 2 for {args:?}, got {out:?}");
            assert!(out.stdout.is_empty());
            assert_eq!(out.stderr, expected_stderr, "args={args:?}");
        }

        // Verify `emit_c_module` rejects out-of-range thread counts with `E-SCHED-INVALID-THREADS`.
        for bad_t in [0usize, 257] {
            let diags = emit_c_module(
                &LpvmModule::default(),
                &[],
                &CodegenOptions::default().with_threads(bad_t),
            )
            .expect_err("invalid thread count must fail");
            assert_eq!(diags[0].code, CODEGEN_INVALID_THREADS);
        }

        // 2. Single-thread zero-`pthread` invariant (`--threads 1`) vs parallel worker pool
        //    (`--threads 4 --slab-pool`).
        let c_t1 = run_cli(
            [
                "emit-c",
                "multicast_router.lam",
                "--reactor",
                "Router",
                "--steps",
                "2",
                "--threads",
                "1",
            ],
            load_v,
        );
        assert_eq!(c_t1.exit_code, 0, "{c_t1:?}");
        assert!(!c_t1.stdout.contains("<pthread.h>"));
        assert!(!c_t1.stdout.contains("pthread_"));
        assert!(!c_t1.stdout.contains("lam_slab_pool_t"));

        let c_t4_pool = run_cli(
            [
                "emit-c",
                "multicast_router.lam",
                "--reactor",
                "Router",
                "--steps",
                "2",
                "--threads",
                "4",
                "--slab-pool",
            ],
            load_v,
        );
        assert_eq!(c_t4_pool.exit_code, 0, "{c_t4_pool:?}");
        assert!(c_t4_pool.stdout.contains("#include <pthread.h>"));
        assert!(c_t4_pool.stdout.contains("lam_slab_pool_t"));
        assert!(c_t4_pool.stdout.contains("pool_hits="));

        // 3. `emit-c --threads 2` enforces Stage-5.5 `E-FFI-NOT-THREAD-SAFE` and
        //    `E-FFI-PARALLEL-EFFECT-RACE` from `HostRegistry` attributes.
        let unreg_t2 = run_cli(
            [
                "emit-c",
                "parallel_host.lam",
                "--reactor",
                "HostNet",
                "--threads",
                "2",
            ],
            load_v,
        );
        assert_eq!(unreg_t2.exit_code, 1, "{unreg_t2:?}");
        assert!(unreg_t2.stdout.contains("FAIL [E-FFI-NOT-THREAD-SAFE]"));

        let mut sync_host = HostRegistry::new();
        sync_host
            .register_sync_buf_lens_to_int(
                "crc32_buf",
                HostPurity::PureObserver {
                    carrier_in: 0,
                    carrier_out: 1,
                },
                |_ctx, buf: &mut HostBuf<'_>| Ok(buf.as_slice().iter().sum()),
            )
            .expect("register crc32_buf");
        sync_host
            .register_sync_int_to_int("record_audit_seq", HostPurity::EffectRoot, |_ctx, x| Ok(x))
            .expect("register record_audit_seq");

        let ok_host_t2 = super::run_cli_with_host(
            [
                "emit-c",
                "parallel_host.lam",
                "--reactor",
                "HostNet",
                "--threads",
                "2",
            ],
            load_v,
            &mut sync_host,
        );
        assert_eq!(ok_host_t2.exit_code, 0, "{ok_host_t2:?}");
        assert!(ok_host_t2.stdout.contains("#include <pthread.h>"));

        let race_t2 = super::run_cli_with_host(
            [
                "emit-c",
                "parallel_host.lam",
                "--reactor",
                "RacyNet",
                "--threads",
                "2",
                "--diagnostics=json",
            ],
            load_v,
            &mut sync_host,
        );
        assert_eq!(race_t2.exit_code, 1, "{race_t2:?}");
        assert!(
            race_t2
                .stdout
                .starts_with("{\"code\":\"E-FFI-PARALLEL-EFFECT-RACE\""),
            "got: {race_t2:?}"
        );

        // 4. `emit-c --monitored-ffi`: zero wrapper overhead when omitted; `EnsuresOnly`
        //    under verified default; `RequiresAndEnsures` when `--no-verify` is active.
        let unmon = run_cli(["emit-c", "monitored_ffi.lam", "--strict-i64"], load_v);
        assert_eq!(unmon.exit_code, 0, "{unmon:?}");
        assert!(!unmon.stdout.contains("lam_monitored_ext_"));
        assert!(!unmon.stdout.contains("lam_i65_add_i64"));

        let mon_ensures = run_cli(
            ["emit-c", "monitored_ffi.lam", "--strict-i64", "--monitored-ffi"],
            load_v,
        );
        assert_eq!(mon_ensures.exit_code, 0, "{mon_ensures:?}");
        assert!(mon_ensures.stdout.contains("lam_monitored_ext_read_u16_be("));
        assert!(mon_ensures.stdout.contains("lam_monitored_ext_append_u32_be("));
        assert!(mon_ensures.stdout.contains("\"host\""));
        assert!(!mon_ensures.stdout.contains("\"caller\""));

        let mon_both = run_cli(
            ["emit-c", "monitored_ffi.lam", "--no-verify", "--monitored-ffi"],
            load_v,
        );
        assert_eq!(mon_both.exit_code, 0, "{mon_both:?}");
        assert!(mon_both.stdout.contains("lam_monitored_ext_read_u16_be("));
        assert!(mon_both.stdout.contains("\"caller\""));
        assert!(mon_both.stdout.contains("\"host\""));
    }
}
