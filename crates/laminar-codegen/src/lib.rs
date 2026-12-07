//! Zero-GC, in-place ISO C99 backend lowering from verified `LPVM_L`
//! (`specs/012-c99-codegen.md`, `DEC-007`).
//!
//! Depends strictly on `laminar-core` so Stage-6B C99 code generation remains
//! decoupled from Stage-4 verification (`laminar-verify`) and Stage-6A
//! interpretation (`laminar-lpvm`), communicating `Oct_≠`-proven arithmetic
//! elision coordinates through the pure-`std` [`OverflowSafeSet`] seam.

#![forbid(unsafe_code)]
#![deny(missing_debug_implementations)]

use std::collections::BTreeSet;

use laminar_core::{Diagnostic, LpvmModule, PlainType, Span};

pub mod emit;
pub mod harness;
pub mod mangle;
pub mod prelude;
pub mod tco;
pub mod types;

/// Post-DCE goal coordinate `(proc_name, switch_branch_path, goal_index)`:
/// - `proc_name`: `LpvmProc::name` in the post-DCE Stage-5 `LpvmModule`.
/// - `switch_branch_path`: root-to-block branch choices (`true` = `on_true`, `false` = `on_false`).
/// - `goal_index`: 0-based index into `LpvmBody::goals` at `switch_branch_path`.
pub type GoalCoord = (String, Vec<bool>, usize);

/// Set of post-DCE arithmetic goal coordinates statically proven free of signed `i64`
/// overflow (and division/modulo by zero) by Stage-4 `Oct_≠` verification.
pub type OverflowSafeSet = BTreeSet<GoalCoord>;

/// Diagnostic code emitted when an `LpvmModule`, `CodegenExtern`, or `EntryMode` uses
/// a type, primitive, or harness signature without a valid ISO C99 representation.
pub const E_CODEGEN_UNSUPPORTED: &str = "E-CODEGEN-UNSUPPORTED";

/// Diagnostic code emitted when `EntryMode::ProcEntry` or `EntryMode::ReactorSteps`
/// references an entry procedure or reactor absent from the module.
pub const E_CODEGEN_ENTRY_NOT_FOUND: &str = "E-CODEGEN-ENTRY-NOT-FOUND";

/// Erased plain-type foreign `extern proc` declaration lowered to a C99 `extern` prototype.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenExtern {
    pub name: String,
    pub inputs: Vec<PlainType>,
    pub outputs: Vec<PlainType>,
    pub span: Span,
}

/// Ground initial literal value for `EntryMode::ProcEntry` arguments and default reactor states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CInitVal {
    Int(i64),
    Bool(bool),
    Bytes(Vec<u8>),
    Buf(Vec<i64>),
    Pair(Box<CInitVal>, Box<CInitVal>),
    Inl(Option<Box<CInitVal>>),
    Inr(Option<Box<CInitVal>>),
    List(Vec<CInitVal>),
}

/// Action spacing collision policy mirrored from `Reactor⁰` for `EntryMode::ReactorSteps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CSpacingPolicy {
    Defer,
    Drop,
    Replace,
}

/// Persistent reactor state slot specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorStateSlotSpec {
    pub qualified_name: String,
    pub ty: PlainType,
    pub initial: Option<CInitVal>,
    pub constructed_at_startup: bool,
}

/// Logical or physical reactor action specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorActionSpec {
    pub qualified_name: String,
    pub payload_ty: PlainType,
    pub min_delay: u64,
    pub min_spacing: u64,
    pub policy: CSpacingPolicy,
}

/// Root input/output port specification for `EntryMode::ReactorSteps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorPortSpec {
    pub name: String,
    pub ty: PlainType,
}

/// Lifecycle (`startup` / `shutdown`) carrier-changing reaction descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LifecycleCallSpec {
    pub proc_name: String,
    pub state_slot: Option<usize>,
    pub takes_state_in: bool,
    pub produces_state_out: bool,
    pub source_port_types: Vec<PlainType>,
    pub multi_writer_effect_types: Vec<PlainType>,
    pub effect_out_types: Vec<(PlainType, Option<usize>)>,
    pub scheduled_action_indices: Vec<usize>,
}

/// Pure `laminar-core`-typed descriptor of `StepTagAbi` driving standalone
/// `EntryMode::ReactorSteps` C99 code generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorHarnessSpec {
    pub step_proc_name: String,
    pub state_slots: Vec<ReactorStateSlotSpec>,
    pub constructive_startups: Vec<LifecycleCallSpec>,
    pub destructive_shutdowns: Vec<LifecycleCallSpec>,
    pub uses_startup_trig: bool,
    pub uses_shutdown_trig: bool,
    pub triggered_actions: Vec<ReactorActionSpec>,
    pub scheduled_actions: Vec<ReactorActionSpec>,
    pub root_inputs: Vec<ReactorPortSpec>,
    pub root_outputs: Vec<ReactorPortSpec>,
}

/// Output translation-unit mode for [`emit_c_module`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum EntryMode {
    /// Emit C99 runtime prelude, composite `typedef`s, `extern` prototypes, and all `LpvmProc`
    /// definitions without `main()`.
    #[default]
    Library,
    /// Emit library definitions plus standalone `int main(void)` invoking `entry(args...)`.
    ProcEntry {
        entry: String,
        args: Vec<CInitVal>,
    },
    /// Emit library definitions plus standalone superdense `int main(void)` stepping `reactor`
    /// for up to `steps` superdense tags `(t, m)` from `(0, 0)`.
    ReactorSteps {
        reactor: String,
        steps: usize,
        harness: Box<ReactorHarnessSpec>,
    },
}

/// Configuration controlling ISO C99 code generation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CodegenOptions {
    pub overflow_safe: OverflowSafeSet,
    pub entry_mode: EntryMode,
}

/// Lowers a Stage-5 verified `LpvmModule` and its erased `extern` signatures into a
/// self-contained, strictly conforming ISO C99 translation unit (`specs/012-c99-codegen.md`).
pub fn emit_c_module(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<String, Vec<Diagnostic>> {
    let mut all_diags = Vec::new();
    if let Err(mut d) = emit::validate_module_and_externs(module, externs) {
        all_diags.append(&mut d);
    }
    if let Err(mut d) = harness::validate_entry_mode(module, &opts.entry_mode) {
        all_diags.append(&mut d);
    }
    if !all_diags.is_empty() {
        return Err(all_diags);
    }

    let mut type_reg = types::TypeRegistry::new();
    let mut bytes_pool = emit::BytesLiteralPool::new();
    emit::collect_module_types_and_literals(module, externs, &mut type_reg, &mut bytes_pool);
    harness::collect_entry_types_and_literals(&opts.entry_mode, &mut type_reg, &mut bytes_pool);

    let mut out = String::with_capacity(8192);
    prelude::emit_prelude(&mut out);
    type_reg.emit_typedefs(&mut out);
    type_reg.emit_mark_helpers(&mut out);

    match &opts.entry_mode {
        EntryMode::Library => {}
        EntryMode::ProcEntry { .. } => {
            type_reg.emit_harness_type_helpers(&mut out, false);
        }
        EntryMode::ReactorSteps { .. } => {
            type_reg.emit_harness_type_helpers(&mut out, true);
        }
    }

    bytes_pool.emit_decls(&mut out);
    emit::emit_extern_prototypes(externs, &mut out);
    emit::emit_proc_decls(module, &mut out);
    emit::emit_proc_defs(module, externs, &opts.overflow_safe, &bytes_pool, &mut out);
    harness::emit_entry_harness(module, &opts.entry_mode, &bytes_pool, &mut out);

    Ok(out)
}

/// Alias for [`emit_c_module`].
pub fn emit_c99_module(
    module: &LpvmModule,
    externs: &[CodegenExtern],
    opts: &CodegenOptions,
) -> Result<String, Vec<Diagnostic>> {
    emit_c_module(module, externs, opts)
}
