//! Command-line driver for the `laminar` compiler, verifier, `LPVM_L` emitter,
//! and deterministic Flow / Reactor execution engine
//! (`specs/004-surface-and-pipeline.md` §5).

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

use std::fs;
use std::path::Path;

use laminar_core::Diagnostic;
use laminar_lpvm::RtVal;
use laminar_pipeline::{
    port_absent, render_diagnostics, run_proc, CompileOptions, DiagnosticFormat, ReactorSim,
    DEFAULT_STEP_BUDGET,
};
use laminar_reactor::Tag;
use laminar_syntax::{compile_source, format_lpvm_module, verified_summary_counts};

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
enum ParsedCommand {
    Check {
        file: String,
        diag_fmt: DiagnosticFormat,
    },
    Verify {
        file: String,
        diag_fmt: DiagnosticFormat,
    },
    EmitLpvm {
        file: String,
        unoptimized: bool,
        diag_fmt: DiagnosticFormat,
    },
    RunProc {
        file: String,
        entry: String,
        raw_args: Vec<String>,
        diag_fmt: DiagnosticFormat,
    },
    RunReactor {
        file: String,
        reactor: String,
        steps: usize,
        diag_fmt: DiagnosticFormat,
    },
}

const USAGE_SUMMARY: &str = "usage: laminar <check|verify|emit-lpvm|run> <file.lam> [--diagnostics=text|json] [options]";

/// Executes `laminar` against the host filesystem for `args` (excluding `argv[0]`).
pub fn run_cli_with_fs<I, S>(args: I) -> CliOutcome
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    run_cli(args, |path| {
        let bytes = fs::read(Path::new(path))
            .map_err(|e| format!("cannot read `{path}`: {e}"))?;
        String::from_utf8(bytes)
            .map_err(|_| format!("input file `{path}` contains invalid UTF-8 byte sequence"))
    })
}

/// Executes `laminar` using a custom `load_source` callback (enabling deterministic
/// in-memory testing alongside filesystem execution).
pub fn run_cli<I, S, F>(args: I, mut load_source: F) -> CliOutcome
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

    match cmd {
        ParsedCommand::Check { file, diag_fmt } => {
            let src = match load_source(&file) {
                Ok(s) => s,
                Err(e) => return CliOutcome::cli_error(e),
            };
            match compile_source(&file, &src, &CompileOptions::without_horn_verify(), None) {
                Ok(_) => CliOutcome::ok(format!("OK: checked {file}")),
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        ParsedCommand::Verify { file, diag_fmt } => {
            let src = match load_source(&file) {
                Ok(s) => s,
                Err(e) => return CliOutcome::cli_error(e),
            };
            match compile_source(&file, &src, &CompileOptions::new(), None) {
                Ok((parsed, artifact)) => {
                    let (p_cnt, r_cnt) = verified_summary_counts(&parsed, &artifact);
                    CliOutcome::ok(format!(
                        "OK: verified {file} ({p_cnt} proc(s), {r_cnt} reactor(s))"
                    ))
                }
                Err(diags) => CliOutcome::diagnostics(diags, diag_fmt),
            }
        }

        ParsedCommand::EmitLpvm {
            file,
            unoptimized,
            diag_fmt,
        } => {
            let src = match load_source(&file) {
                Ok(s) => s,
                Err(e) => return CliOutcome::cli_error(e),
            };
            let opts = if unoptimized {
                CompileOptions::without_horn_verify()
            } else {
                CompileOptions::new()
            };
            match compile_source(&file, &src, &opts, None) {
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

        ParsedCommand::RunProc {
            file,
            entry,
            raw_args,
            diag_fmt,
        } => {
            let src = match load_source(&file) {
                Ok(s) => s,
                Err(e) => return CliOutcome::cli_error(e),
            };
            let mut next_res_id = 1u64;
            let mut rt_args = Vec::with_capacity(raw_args.len());
            for a_str in &raw_args {
                match parse_rtval_lit(a_str, &mut next_res_id) {
                    Ok(v) => rt_args.push(v),
                    Err(e) => {
                        return CliOutcome::cli_error(format!(
                            "invalid `--arg {a_str}`: {e}"
                        ));
                    }
                }
            }

            // Preserve `--entry <proc>` against dead-parameter stripping so CLI
            // arguments match the declared signature of `<proc>`.
            let (_, artifact) = {
                let surface = match laminar_syntax::parse_surface_program(&file, &src) {
                    Ok(s) => s,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                let mut parsed = match laminar_syntax::elaborate_surface_program(surface, None) {
                    Ok(p) => p,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                parsed.unit.public_roots.push(entry.clone());
                let art = match laminar_pipeline::compile_and_verify(
                    &parsed.unit,
                    &CompileOptions::new(),
                ) {
                    Ok(a) => a,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };
                if !parsed.initiation_diagnostics.is_empty() {
                    return CliOutcome::diagnostics(parsed.initiation_diagnostics, diag_fmt);
                }
                (parsed, art)
            };

            match run_proc(&artifact, &entry, rt_args, DEFAULT_STEP_BUDGET) {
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
                Err(eval_err) => CliOutcome::cli_error(format!(
                    "runtime execution of `{entry}` failed: {eval_err}"
                )),
            }
        }

        ParsedCommand::RunReactor {
            file,
            reactor,
            steps,
            diag_fmt,
        } => {
            let src = match load_source(&file) {
                Ok(s) => s,
                Err(e) => return CliOutcome::cli_error(e),
            };
            let (parsed, artifact) =
                match compile_source(&file, &src, &CompileOptions::new(), Some(&reactor)) {
                    Ok(pair) => pair,
                    Err(diags) => return CliOutcome::diagnostics(diags, diag_fmt),
                };

            let Some(verified) = &artifact.verified_reactors else {
                return CliOutcome::cli_error(format!(
                    "module `{file}` does not contain reactor `{reactor}`"
                ));
            };

            let init_states = parsed.initial_states_for(&artifact);
            let mut sim = match ReactorSim::new(&artifact, init_states, DEFAULT_STEP_BUDGET) {
                Ok(s) => s.with_max_tag_steps(steps),
                Err(e) => {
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

            let trace = match sim.run_timed(stimuli) {
                Ok(t) => t,
                Err(e) => {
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

fn parse_cli_args(args: &[String]) -> Result<ParsedCommand, String> {
    let Some(subcmd) = args.first().map(String::as_str) else {
        return Err(format!("missing subcommand ({USAGE_SUMMARY})"));
    };

    match subcmd {
        "check" | "verify" => {
            let mut file: Option<String> = None;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;
            while idx < args.len() {
                let arg = &args[idx];
                if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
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
                Ok(ParsedCommand::Check { file, diag_fmt })
            } else {
                Ok(ParsedCommand::Verify { file, diag_fmt })
            }
        }

        "emit-lpvm" => {
            let mut file: Option<String> = None;
            let mut unoptimized = false;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;
            while idx < args.len() {
                let arg = &args[idx];
                if arg == "--unoptimized" {
                    unoptimized = true;
                } else if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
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
            let file = file.ok_or_else(|| "missing `<file.lam>` for `laminar emit-lpvm`".to_string())?;
            Ok(ParsedCommand::EmitLpvm {
                file,
                unoptimized,
                diag_fmt,
            })
        }

        "run" => {
            let mut file: Option<String> = None;
            let mut entry: Option<String> = None;
            let mut raw_args: Vec<String> = Vec::new();
            let mut reactor: Option<String> = None;
            let mut steps: Option<usize> = None;
            let mut diag_fmt = DiagnosticFormat::Text;
            let mut idx = 1usize;

            while idx < args.len() {
                let arg = &args[idx];
                if let Some(fmt_str) = arg.strip_prefix("--diagnostics=") {
                    diag_fmt = parse_diag_format(fmt_str)?;
                } else if arg == "--diagnostics" {
                    idx += 1;
                    let val = args
                        .get(idx)
                        .ok_or_else(|| "missing value after `--diagnostics`".to_string())?;
                    diag_fmt = parse_diag_format(val)?;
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
                } else if arg.starts_with('-') {
                    return Err(format!("unknown option `{arg}` for `laminar run`"));
                } else if file.is_none() {
                    file = Some(arg.clone());
                } else {
                    return Err(format!(
                        "unexpected positional argument `{arg}` (expected a single `<file.lam>`)"
                    ));
                }
                idx += 1;
            }

            let file = file.ok_or_else(|| "missing `<file.lam>` for `laminar run`".to_string())?;
            match (entry, reactor) {
                (Some(_), Some(_)) => Err(
                    "cannot specify both `--entry <proc>` and `--reactor <Name>` on `laminar run`"
                        .to_string(),
                ),
                (None, None) => Err(
                    "`laminar run` requires either `--entry <proc>` or `--reactor <Name>`"
                        .to_string(),
                ),
                (Some(e_name), None) => {
                    if steps.is_some() {
                        return Err(
                            "`--steps` is only valid with `--reactor <Name>`, not `--entry <proc>`"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::RunProc {
                        file,
                        entry: e_name,
                        raw_args,
                        diag_fmt,
                    })
                }
                (None, Some(r_name)) => {
                    if !raw_args.is_empty() {
                        return Err(
                            "`--arg` is only valid with `--entry <proc>`, not `--reactor <Name>`"
                                .to_string(),
                        );
                    }
                    Ok(ParsedCommand::RunReactor {
                        file,
                        reactor: r_name,
                        steps: steps.unwrap_or(DEFAULT_REACTOR_RUN_STEPS),
                        diag_fmt,
                    })
                }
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

/// Parses a CLI `--arg <lit>` value (`42`, `-5`, `true`, `false`, `buf[1, 2]`,
/// `list[...]`, `(a, b)`, `none`, `some(v)`).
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
        .map_err(|_| format!("unsupported literal `{s}` (use `<Int>`, `true|false`, `buf[...]`, `list[...]`, `none`, or `some(...)`)"))
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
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
        RtVal::Shared(inner) => format!("!{}", format_rtval(inner)),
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
        assert!(run_pkt.stdout.contains("outputs = [!bytes[42, 5, 9]]"));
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

        // POS-04: `laminar run retry_worker.lam --reactor RetryWorker --steps 5`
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
}
