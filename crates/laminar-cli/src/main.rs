//! `laminar` command-line executable entry point (`specs/004-surface-and-pipeline.md` §5).

#![forbid(unsafe_code)]

use std::env;
use std::io::{self, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let outcome = laminar_cli::run_cli_with_fs(args);
    if !outcome.stdout.is_empty() {
        let _ = io::stdout().write_all(outcome.stdout.as_bytes());
    }
    if !outcome.stderr.is_empty() {
        let _ = io::stderr().write_all(outcome.stderr.as_bytes());
    }
    ExitCode::from(outcome.exit_code)
}
