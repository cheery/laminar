//! Elaborates parsed [`SurfaceProgram`] ASTs into unified [`ProgramUnit`]s,
//! Flow-typed [`ReactionBody`] blocks, initial reactor state vectors, and
//! `Oct_≠` initiation/consecution obligations (`specs/004-surface-and-pipeline.md` §3.5 & §4).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{
    CmpOp, Diagnostic, LinTerm, LpvmBody, LpvmEnd, LpvmGoal, LpvmVal, ParamType, PlainType,
    PosTerm, ProcContracts, RelAtom, Span,
};
use laminar_flow::{
    BinOp, CallArg, Expr, ExprKind, ExternProcDecl, FlowBody, FlowModule, FlowProcDecl, LensExpr,
    LensExprKind, ProcParam,
};
use laminar_lpvm::{val_matches_type, RtVal};
use laminar_pipeline::{
    bridge::{canonicalize_flow_lpvm, inline_nonrecursive_helpers_into},
    CompiledArtifact, ProgramUnit,
};
use laminar_reactor::{
    actq_type, flatten_hierarchy, maybe_type, AccessKind, ActionCapBinding, EffectBinding,
    FlattenedHierarchy, InstanceId, PortRef, ReactionBlock, ReactionBody, ReactionDecl, ReactionOp,
    ReactionTarget, ReactorDecl, ReactorModule, StateDecl, TriggerBinding,
};

use crate::adt::elaborate_adts;
use crate::surface::{
    EffectMode, LoweredReactionDecl, LoweredReactorDecl, LoweredSurfaceProgram, SurfaceInvariant,
    SurfaceProgram, SurfaceTrigger,
};
use crate::{E_PARSE_MISSING_TILDE, E_PARSE_UNEXPECTED_TOKEN};

const MISSING_TILDE_BLIND_SPOT: &str =
    "Enforces syntactic `~` lens markers at parse time, not flow-type compatibility (`Stage 2`).";
const INVARIANT_BLIND_SPOT: &str =
    "Proves inductive invariance across `step_tag` transitions in `Oct_≠`, not cross-tag Zeno termination (`T03`).";

/// Fully elaborated `.lam` compilation unit ready for `laminar_pipeline::compile_and_verify`
/// and `ReactorSim`.
#[derive(Clone, Debug)]
pub struct ParsedSurfaceProgram {
    /// Unified Flow + Reactor + Contract compilation unit.
    pub unit: ProgramUnit,
    /// Original (or linked) ADT-erased surface program (retained so `--reactor <Name>` can re-root cleanly).
    surface: LoweredSurfaceProgram,
    /// Canonical `package_root`-relative `ModuleId` of the entry module `v_0` (when known).
    pub entry_module_id: String,
    /// Surface-to-canonical `proc` resolution table for `Env_top(v_0)` (`specs/005` §4.4).
    pub entry_proc_map: BTreeMap<String, String>,
    /// Surface-to-canonical `reactor` resolution table for `Env_top(v_0)` (`specs/005` §4.4).
    pub entry_reactor_map: BTreeMap<String, String>,
    /// Whether this unit was linked from a multi-file `G_mod` (`k >= 2`).
    is_multifile: bool,
    /// Canonical names of `proc` declarations syntactically local to `v_0`.
    v0_local_procs: Vec<String>,
    /// Evaluated initial constant values for default-initialized reactor states (`decl_name -> RtVal`).
    pub state_init_by_reactor: BTreeMap<String, RtVal>,
    /// Pre-computed Stage-4 initiation diagnostics on reactor `invariant`s at `(0, 0)`.
    pub initiation_diagnostics: Vec<Diagnostic>,
    /// Number of declared top-level reactors in the compilation unit.
    pub reactor_decl_count: usize,
}

impl ParsedSurfaceProgram {
    /// Resolves a `--entry <proc>` identifier in `Env_top(v_0)` to its canonical `LpvmProc` name.
    pub fn resolve_entry_proc(&self, surface_name: &str) -> Option<&str> {
        self.entry_proc_map.get(surface_name).map(String::as_str)
    }

    /// Resolves a `--reactor <Name>` identifier in `Env_top(v_0)` to its canonical `ReactorDecl` name.
    pub fn resolve_entry_reactor(&self, surface_name: &str) -> Option<&str> {
        self.entry_reactor_map.get(surface_name).map(String::as_str)
    }

    /// Re-elaborates reactor hierarchy & invariants rooted at `root_reactor`
    /// (used by `laminar run <file.lam> --reactor <Name>`).
    pub fn with_root_reactor(&self, root_reactor: &str) -> Result<Self, Vec<Diagnostic>> {
        if self.is_multifile || !self.entry_reactor_map.is_empty() {
            if let Some(canon_root) = self.entry_reactor_map.get(root_reactor) {
                return elaborate_linked_surface(
                    self.surface.clone(),
                    Some(canon_root.as_str()),
                    self.is_multifile,
                    &self.v0_local_procs,
                    self.entry_module_id.clone(),
                    self.entry_proc_map.clone(),
                    self.entry_reactor_map.clone(),
                );
            }
            if self.is_multifile {
                let loc = if self.entry_module_id.is_empty() {
                    Span::synthetic(root_reactor.to_string())
                } else {
                    Span::synthetic(self.entry_module_id.clone())
                };
                return Err(vec![Diagnostic::new(
                    "E-REACTOR-UNKNOWN-DEF",
                    loc,
                    format!(
                        "Requested root reactor `{root_reactor}` is not declared or imported in `{}`.",
                        if self.entry_module_id.is_empty() {
                            "<entry>"
                        } else {
                            self.entry_module_id.as_str()
                        }
                    ),
                )
                .with_repair(format!(
                    "Declare `reactor {root_reactor} {{ ... }}` in the entry file or expose `{root_reactor}` via `import \"...\" exposing ({root_reactor});`"
                ))]);
            }
        }
        elaborate_linked_surface(
            self.surface.clone(),
            Some(root_reactor),
            self.is_multifile,
            &self.v0_local_procs,
            self.entry_module_id.clone(),
            self.entry_proc_map.clone(),
            self.entry_reactor_map.clone(),
        )
    }

    /// Constructs the initial persistent state vector `Vec<RtVal>` matching
    /// `artifact`'s instantiated stateful reactors in `R*(root)`.
    pub fn initial_states_for(&self, artifact: &CompiledArtifact) -> Vec<RtVal> {
        let Some(verified) = &artifact.verified_reactors else {
            return Vec::new();
        };
        let mut init_vals = Vec::new();
        for inst in &verified.hierarchy.instances {
            if let Some(st) = &inst.state {
                if !st.ty.is_unit_erased() {
                    if let Some(v) = self.state_init_by_reactor.get(&inst.decl_name) {
                        init_vals.push(v.clone());
                    } else if st.ty == PlainType::int() {
                        init_vals.push(RtVal::Int(0));
                    } else if st.ty == PlainType::bool_ty() {
                        init_vals.push(RtVal::Bool(false));
                    } else if is_shared_bytes_type(&st.ty) {
                        init_vals.push(RtVal::shared_bytes(Vec::new()));
                    }
                }
            }
        }
        init_vals
    }
}

fn is_shared_bytes_type(ty: &PlainType) -> bool {
    matches!(ty, PlainType::Shared(inner) if **inner == PlainType::Resource("Bytes".to_string()))
}

/// Elaborates `surface` into a [`ParsedSurfaceProgram`], using `explicit_root`
/// (or the last `ReactorDecl` in source order when `None`) as the root reactor.
pub fn elaborate_surface_program(
    surface: SurfaceProgram,
    explicit_root: Option<&str>,
) -> Result<ParsedSurfaceProgram, Vec<Diagnostic>> {
    if !surface.imports.is_empty() {
        return Err(crate::loader::reject_unloaded_imports(&surface.imports));
    }

    let inferred_entry_id = surface
        .top_decls
        .first()
        .map(|d| d.decl_span.file.clone())
        .unwrap_or_default();

    // Stage 1c: validate & erase all nominal `struct`/`enum` ADTs onto unboxed `Tensor`/`Sum`.
    let lowered = elaborate_adts(surface, false)?;

    let entry_proc_map: BTreeMap<String, String> = lowered
        .procs
        .iter()
        .map(|p| (p.name.clone(), p.name.clone()))
        .collect();
    let entry_reactor_map: BTreeMap<String, String> = lowered
        .reactors
        .iter()
        .map(|r| (r.name.clone(), r.name.clone()))
        .collect();
    let v0_local_procs: Vec<String> = lowered.procs.iter().map(|p| p.name.clone()).collect();

    if lowered.reactors.is_empty() {
        if let Some(req_root) = explicit_root {
            return Err(vec![Diagnostic::new(
                "E-REACTOR-UNKNOWN-DEF",
                Span::synthetic(req_root.to_string()),
                format!(
                    "Requested root reactor `{req_root}`, but no `reactor` declarations exist in module."
                ),
            )
            .with_repair(format!(
                "Declare `reactor {req_root} {{ ... }}` in the `.lam` file"
            ))]);
        }
        return elaborate_linked_surface(
            lowered,
            None,
            false,
            &v0_local_procs,
            inferred_entry_id,
            entry_proc_map,
            entry_reactor_map,
        );
    }

    let root_name = explicit_root
        .map(str::to_string)
        .unwrap_or_else(|| lowered.reactors.last().expect("non-empty").name.clone());

    elaborate_linked_surface(
        lowered,
        Some(root_name.as_str()),
        false,
        &v0_local_procs,
        inferred_entry_id,
        entry_proc_map,
        entry_reactor_map,
    )
}

pub(crate) fn elaborate_linked_surface(
    surface: LoweredSurfaceProgram,
    selected_root_reactor: Option<&str>,
    is_multifile: bool,
    v0_local_procs: &[String],
    entry_module_id: String,
    entry_proc_map: BTreeMap<String, String>,
    entry_reactor_map: BTreeMap<String, String>,
) -> Result<ParsedSurfaceProgram, Vec<Diagnostic>> {
    let mut all_externs = surface.externs.clone();
    all_externs.extend(surface.synthesized_asserts.clone());
    let mut all_procs = surface.procs.clone();

    // Materialize tail-position `Int` / `Bool` scalar literals via canonical
    // `const_int` / `const_bool` goals so `Oct_≠` preserves exact constant
    // postconditions (`ensures result == 1`, `ensures 0 <= result <= 255`)
    // instead of losing constant bounds across `_id_Int(c ; out)` summaries.
    let mut need_const_int: Option<Span> = None;
    let mut need_const_bool: Option<Span> = None;
    for p in &mut all_procs {
        match &mut p.body {
            FlowBody::Plain(expr) => {
                materialize_tail_scalar_lits(expr, &mut need_const_int, &mut need_const_bool);
            }
            FlowBody::Lens(lens) => {
                materialize_nested_branch_tails_in_lens(
                    lens,
                    &mut need_const_int,
                    &mut need_const_bool,
                );
            }
        }
    }
    if let Some(sp) = need_const_int {
        if !all_externs.iter().any(|e| e.name == "const_int")
            && !all_procs.iter().any(|p| p.name == "const_int")
        {
            all_externs.push(ExternProcDecl::plain(
                "const_int",
                vec![ProcParam::value("c", PlainType::int(), sp.clone())],
                PlainType::int(),
                sp,
            ));
        }
    }
    if let Some(sp) = need_const_bool {
        if !all_externs.iter().any(|e| e.name == "const_bool")
            && !all_procs.iter().any(|p| p.name == "const_bool")
        {
            all_externs.push(ExternProcDecl::plain(
                "const_bool",
                vec![ProcParam::value("b", PlainType::bool_ty(), sp.clone())],
                PlainType::bool_ty(),
                sp,
            ));
        }
    }

    let mut proc_contracts = surface.proc_contracts.clone();
    let mut state_init_by_reactor = BTreeMap::new();
    let mut diags = Vec::new();

    if surface.reactors.is_empty() && selected_root_reactor.is_none() {
        let public_roots = if is_multifile {
            v0_local_procs.to_vec()
        } else {
            Vec::new()
        };
        let unit = ProgramUnit {
            flow: FlowModule::new(all_externs, all_procs),
            proc_contracts,
            reactors: None,
            public_roots,
        };
        return Ok(ParsedSurfaceProgram {
            unit,
            surface,
            entry_module_id,
            entry_proc_map,
            entry_reactor_map,
            is_multifile,
            v0_local_procs: v0_local_procs.to_vec(),
            state_init_by_reactor,
            initiation_diagnostics: Vec::new(),
            reactor_decl_count: 0,
        });
    }

    let surf_by_name: BTreeMap<&str, &LoweredReactorDecl> = surface
        .reactors
        .iter()
        .map(|r| (r.name.as_str(), r))
        .collect();

    let mut lowered_reactors = Vec::with_capacity(surface.reactors.len());
    let mut rxn_helper_procs = Vec::new();
    let mut helper_counter = 0usize;

    for r_surf in &surface.reactors {
        let state_decl = match &r_surf.state {
            Some(st) => {
                if let Some(init_e) = &st.init_expr {
                    match eval_const_state_init(init_e, &st.ty) {
                        Ok(rt_val) => {
                            state_init_by_reactor.insert(r_surf.name.clone(), rt_val);
                        }
                        Err(d) => diags.push(*d),
                    }
                    Some(StateDecl::with_init(
                        st.name.clone(),
                        st.ty.clone(),
                        st.span.clone(),
                    ))
                } else {
                    Some(StateDecl::uninit(
                        st.name.clone(),
                        st.ty.clone(),
                        st.span.clone(),
                    ))
                }
            }
            None => None,
        };

        let mut reactions = Vec::with_capacity(r_surf.reactions.len());
        for rxn_surf in &r_surf.reactions {
            match elaborate_reaction(
                r_surf,
                rxn_surf,
                &surf_by_name,
                &all_externs,
                &all_procs,
                &mut helper_counter,
            ) {
                Ok((rxn_decl, mut extra_procs)) => {
                    reactions.push(rxn_decl);
                    rxn_helper_procs.append(&mut extra_procs);
                }
                Err(mut rxn_diags) => {
                    diags.append(&mut rxn_diags);
                }
            }
        }

        lowered_reactors.push(ReactorDecl {
            name: r_surf.name.clone(),
            state: state_decl,
            decreases: r_surf.decreases.clone(),
            inputs: r_surf.inputs.clone(),
            outputs: r_surf.outputs.clone(),
            actions: r_surf.actions.clone(),
            children: r_surf.children.clone(),
            connections: r_surf.connections.clone(),
            reactions,
            span: r_surf.span.clone(),
        });
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let Some(root_name) = selected_root_reactor else {
        // Pure-Flow entry module `v_0` (`0` local reactors, no `--reactor`):
        // per `specs/005` §4.4, `ProgramUnit.reactors = None` so unrequested
        // `step_tag_*` procedures are not synthesized.
        let public_roots = if is_multifile {
            v0_local_procs.to_vec()
        } else {
            Vec::new()
        };
        let unit = ProgramUnit {
            flow: FlowModule::new(all_externs, all_procs),
            proc_contracts,
            reactors: None,
            public_roots,
        };
        return Ok(ParsedSurfaceProgram {
            unit,
            surface,
            entry_module_id,
            entry_proc_map,
            entry_reactor_map,
            is_multifile,
            v0_local_procs: v0_local_procs.to_vec(),
            state_init_by_reactor,
            initiation_diagnostics: Vec::new(),
            reactor_decl_count: 0,
        });
    };

    all_procs.append(&mut rxn_helper_procs);
    if surface_reactors_mention_shared_bytes(&surface.reactors) {
        inject_contracted_bytes_id_helper(&mut all_externs, &mut all_procs, &mut proc_contracts);
    }
    let reactor_decl_count = lowered_reactors.len();
    let reactor_module = ReactorModule::new(lowered_reactors, root_name.to_string());

    // Elaborate any `invariant φ;` declarations reachable in `R*(root_name)`.
    let mut initiation_diagnostics = Vec::new();
    let step_proc_name = format!("step_tag_{}", sanitize_ident(root_name));
    let has_any_invariants = surface.reactors.iter().any(|r| !r.invariants.is_empty());
    if has_any_invariants {
        if let Ok(hierarchy) = flatten_hierarchy(&reactor_module) {
            match elaborate_reactor_invariants(
                &hierarchy,
                &surf_by_name,
                &state_init_by_reactor,
                &mut initiation_diagnostics,
            ) {
                Ok(Some(step_contracts)) => {
                    let entry = proc_contracts.entry(step_proc_name.clone()).or_default();
                    entry.requires.extend(step_contracts.requires);
                    entry.ensures.extend(step_contracts.ensures);
                }
                Ok(None) => {}
                Err(inv_diags) => return Err(inv_diags),
            }
        }
    }

    let public_roots = if is_multifile {
        let mut roots = v0_local_procs.to_vec();
        if !roots.contains(&step_proc_name) {
            roots.push(step_proc_name);
        }
        roots
    } else {
        Vec::new()
    };

    let unit = ProgramUnit {
        flow: FlowModule::new(all_externs, all_procs),
        proc_contracts,
        reactors: Some(reactor_module),
        public_roots,
    };

    Ok(ParsedSurfaceProgram {
        unit,
        surface,
        entry_module_id,
        entry_proc_map,
        entry_reactor_map,
        is_multifile,
        v0_local_procs: v0_local_procs.to_vec(),
        state_init_by_reactor,
        initiation_diagnostics,
        reactor_decl_count,
    })
}

#[derive(Clone, Debug)]
enum ConstStateVal {
    Unit,
    Val(RtVal),
}

fn eval_const_state_init(expr: &Expr, expected_ty: &PlainType) -> Result<RtVal, Box<Diagnostic>> {
    let mut env = BTreeMap::new();
    let res = eval_const_state_val(expr, Some(expected_ty), &mut env)?;
    if expected_ty.is_unit_erased() {
        if matches!(res, ConstStateVal::Unit) {
            return Ok(RtVal::Int(0));
        }
        return Err(make_const_state_init_err(&expr.span, expected_ty));
    }
    match res {
        ConstStateVal::Val(rt_val) if val_matches_type(&rt_val, expected_ty) => Ok(rt_val),
        _ => Err(make_const_state_init_err(&expr.span, expected_ty)),
    }
}

fn eval_const_state_val(
    expr: &Expr,
    expected_ty: Option<&PlainType>,
    env: &mut BTreeMap<String, ConstStateVal>,
) -> Result<ConstStateVal, Box<Diagnostic>> {
    match &expr.kind {
        ExprKind::Unit => Ok(ConstStateVal::Unit),
        ExprKind::Int(n) => Ok(ConstStateVal::Val(RtVal::Int(*n))),
        ExprKind::BinOp { .. } => {
            let v = eval_const_int_expr(expr)?;
            Ok(ConstStateVal::Val(RtVal::Int(v)))
        }
        ExprKind::Bool(b) => Ok(ConstStateVal::Val(RtVal::Bool(*b))),
        ExprKind::Bytes(bytes) => Ok(ConstStateVal::Val(RtVal::shared_bytes(
            bytes.iter().map(|&b| i64::from(b)).collect::<Vec<_>>(),
        ))),
        ExprKind::Var(name) => env.get(name).cloned().ok_or_else(|| {
            make_const_state_init_err(
                &expr.span,
                expected_ty.unwrap_or(&PlainType::unit()),
            )
        }),
        ExprKind::Let { name, value, body } => {
            let v = eval_const_state_val(value, None, env)?;
            let saved = if name != "_" {
                env.insert(name.clone(), v)
            } else {
                None
            };
            let res = eval_const_state_val(body, expected_ty, env);
            if name != "_" {
                match saved {
                    Some(prev) => {
                        env.insert(name.clone(), prev);
                    }
                    None => {
                        env.remove(name);
                    }
                }
            }
            res
        }
        ExprKind::Pair(lhs, rhs) => {
            let (lt, rt) = match expected_ty {
                Some(PlainType::Tensor(a, b)) => (Some(a.as_ref()), Some(b.as_ref())),
                _ => (None, None),
            };
            let lv = match eval_const_state_val(lhs, lt, env)? {
                ConstStateVal::Val(v) => v,
                ConstStateVal::Unit => {
                    return Err(make_const_state_init_err(
                        &lhs.span,
                        expected_ty.unwrap_or(&PlainType::unit()),
                    ));
                }
            };
            let rv = match eval_const_state_val(rhs, rt, env)? {
                ConstStateVal::Val(v) => v,
                ConstStateVal::Unit => {
                    return Err(make_const_state_init_err(
                        &rhs.span,
                        expected_ty.unwrap_or(&PlainType::unit()),
                    ));
                }
            };
            Ok(ConstStateVal::Val(RtVal::Pair(Box::new(lv), Box::new(rv))))
        }
        ExprKind::Inl { val, .. } => {
            let left_ty = match expected_ty {
                Some(PlainType::Sum(l, _)) => Some(l.as_ref()),
                _ => None,
            };
            let inner = eval_const_state_val(val, left_ty, env)?;
            if left_ty.is_some_and(PlainType::is_unit_erased) {
                if matches!(inner, ConstStateVal::Unit) {
                    Ok(ConstStateVal::Val(RtVal::Inl(None)))
                } else {
                    Err(make_const_state_init_err(
                        &val.span,
                        expected_ty.unwrap_or(&PlainType::unit()),
                    ))
                }
            } else {
                match inner {
                    ConstStateVal::Unit => Ok(ConstStateVal::Val(RtVal::Inl(None))),
                    ConstStateVal::Val(v) => Ok(ConstStateVal::Val(RtVal::Inl(Some(Box::new(v))))),
                }
            }
        }
        ExprKind::Inr { val, .. } => {
            let right_ty = match expected_ty {
                Some(PlainType::Sum(_, r)) => Some(r.as_ref()),
                _ => None,
            };
            let inner = eval_const_state_val(val, right_ty, env)?;
            if right_ty.is_some_and(PlainType::is_unit_erased) {
                if matches!(inner, ConstStateVal::Unit) {
                    Ok(ConstStateVal::Val(RtVal::Inr(None)))
                } else {
                    Err(make_const_state_init_err(
                        &val.span,
                        expected_ty.unwrap_or(&PlainType::unit()),
                    ))
                }
            } else {
                match inner {
                    ConstStateVal::Unit => Ok(ConstStateVal::Val(RtVal::Inr(None))),
                    ConstStateVal::Val(v) => Ok(ConstStateVal::Val(RtVal::Inr(Some(Box::new(v))))),
                }
            }
        }
        ExprKind::PromoteShared(inner) => match expected_ty {
            Some(PlainType::Shared(inner_ty)) if !inner_ty.is_linear() => {
                if is_shared_bytes_type(expected_ty.expect("shared")) {
                    eval_const_state_val(inner, expected_ty, env)
                } else {
                    match eval_const_state_val(inner, Some(inner_ty), env)? {
                        ConstStateVal::Val(v) => {
                            Ok(ConstStateVal::Val(RtVal::Shared(Box::new(v))))
                        }
                        ConstStateVal::Unit => Err(make_const_state_init_err(
                            &expr.span,
                            expected_ty.unwrap_or(&PlainType::unit()),
                        )),
                    }
                }
            }
            Some(ty) if !ty.is_linear() => eval_const_state_val(inner, Some(ty), env),
            None => eval_const_state_val(inner, None, env),
            _ => Err(make_const_state_init_err(
                &expr.span,
                expected_ty.unwrap_or(&PlainType::unit()),
            )),
        },
        _ => Err(make_const_state_init_err(
            &expr.span,
            expected_ty.unwrap_or(&PlainType::unit()),
        )),
    }
}

fn make_const_state_init_err(span: &Span, expected_ty: &PlainType) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::new(
            E_PARSE_UNEXPECTED_TOKEN,
            span.clone(),
            format!(
                "Default reactor `state` initializer must be a constant `{expected_ty}` literal (or initialize linear state in a `triggers: (startup)` reaction)."
            ),
        )
        .with_repairs([
            format!("Provide a constant `{expected_ty}` literal initializer (e.g., `0`, `false`, `b\"...\"`, or a constant `struct`/`enum` literal)"),
            format!("omit `= ...` and construct `{expected_ty}` inside a `triggers: (startup)` reaction with `1 / {expected_ty}`"),
        ]),
    )
}

fn eval_const_int_expr(expr: &Expr) -> Result<i64, Box<Diagnostic>> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(*n),
        ExprKind::BinOp { op, lhs, rhs } => {
            let l = eval_const_int_expr(lhs)?;
            let r = eval_const_int_expr(rhs)?;
            match op {
                BinOp::Add => Ok(l.saturating_add(r)),
                BinOp::Sub => Ok(l.saturating_sub(r)),
                BinOp::Mul => Ok(l.saturating_mul(r)),
                _ => Err(Box::new(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        expr.span.clone(),
                        "Expected integer constant expression in reactor `state` initializer."
                            .to_string(),
                    )
                    .with_repair("Initialize `Int` reactor state with an integer constant such as `0`"),
                )),
            }
        }
        _ => Err(Box::new(
            Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                expr.span.clone(),
                "Expected integer constant expression in reactor `state` initializer.".to_string(),
            )
            .with_repair("Initialize `Int` reactor state with an integer constant such as `0`"),
        )),
    }
}

// ============================================================================
// Reactor `invariant φ;` Initiation & Consecution Elaboration
// ============================================================================

fn elaborate_reactor_invariants(
    hierarchy: &FlattenedHierarchy,
    surf_by_name: &BTreeMap<&str, &LoweredReactorDecl>,
    state_init_by_reactor: &BTreeMap<String, RtVal>,
    initiation_diags: &mut Vec<Diagnostic>,
) -> Result<Option<ProcContracts>, Vec<Diagnostic>> {
    // Compute exact state base names matching `TagLowerer::new`.
    let mut state_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                *state_name_counts.entry(st.name.as_str()).or_default() += 1;
            }
        }
    }
    let mut state_bases: BTreeMap<InstanceId, String> = BTreeMap::new();
    let mut init_ints: BTreeMap<InstanceId, i64> = BTreeMap::new();
    let mut init_lens: BTreeMap<InstanceId, i64> = BTreeMap::new();
    for inst in &hierarchy.instances {
        if let Some(st) = &inst.state {
            if !st.ty.is_unit_erased() {
                let base = if state_name_counts.get(st.name.as_str()).copied().unwrap_or(0) <= 1
                    || inst.path.is_empty()
                {
                    sanitize_ident(&st.name)
                } else {
                    format!(
                        "{}_{}",
                        sanitize_ident(&inst.path.join("_")),
                        sanitize_ident(&st.name)
                    )
                };
                state_bases.insert(inst.id, base);
                if let Some(rt_val) = state_init_by_reactor.get(&inst.decl_name) {
                    if let RtVal::Int(v) = rt_val {
                        init_ints.insert(inst.id, *v);
                    } else if let Some(slice) = rt_val.as_frozen_bytes() {
                        init_lens.insert(inst.id, slice.len() as i64);
                    }
                } else if st.has_default_init && st.ty == PlainType::int() {
                    init_ints.insert(inst.id, 0);
                }
            }
        }
    }

    let mut scope_diags = Vec::new();
    let mut requires = Vec::new();
    let mut ensures = Vec::new();

    let mut inv_ctx = InvariantResolveCtx {
        hierarchy,
        state_bases: &state_bases,
        init_ints: &init_ints,
        init_lens: &init_lens,
        requires: &mut requires,
        ensures: &mut ensures,
        initiation_diags,
        scope_diags: &mut scope_diags,
    };

    for inst in &hierarchy.instances {
        let Some(&surf_decl) = surf_by_name.get(inst.decl_name.as_str()) else {
            continue;
        };
        for inv in &surf_decl.invariants {
            inv_ctx.resolve_single_invariant(inst.id, inv);
        }
    }

    if !scope_diags.is_empty() {
        return Err(scope_diags);
    }
    if requires.is_empty() && ensures.is_empty() {
        Ok(None)
    } else {
        Ok(Some(ProcContracts {
            requires,
            ensures,
            decreases: None,
        }))
    }
}

struct InvariantResolveCtx<'a> {
    hierarchy: &'a FlattenedHierarchy,
    state_bases: &'a BTreeMap<InstanceId, String>,
    init_ints: &'a BTreeMap<InstanceId, i64>,
    init_lens: &'a BTreeMap<InstanceId, i64>,
    requires: &'a mut Vec<RelAtom>,
    ensures: &'a mut Vec<RelAtom>,
    initiation_diags: &'a mut Vec<Diagnostic>,
    scope_diags: &'a mut Vec<Diagnostic>,
}

impl<'a> InvariantResolveCtx<'a> {
    fn resolve_single_invariant(&mut self, owner_id: InstanceId, inv: &SurfaceInvariant) {
        let hierarchy = self.hierarchy;
        let state_bases = self.state_bases;
        let init_ints = self.init_ints;
        let init_lens = self.init_lens;
        let owner = &hierarchy.instances[owner_id.0];

    let resolve_qvar = |raw: &str, scope_diags: &mut Vec<Diagnostic>| -> Option<InstanceId> {
        let segs: Vec<&str> = raw.split('.').collect();
        let mut cur_id = owner_id;
        for &child_seg in &segs[..segs.len().saturating_sub(1)] {
            let cur_inst = &hierarchy.instances[cur_id.0];
            if let Some(&cid) = cur_inst.children.get(child_seg) {
                cur_id = cid;
            } else {
                scope_diags.push(
                    Diagnostic::new(
                        "E-REACTOR-UNDECLARED-ACCESS",
                        inv.span.clone(),
                        format!(
                            "Invariant on reactor `{}` references unknown child instance `{child_seg}` in `{raw}`.",
                            owner.decl_name
                        ),
                    )
                    .with_repair(format!(
                        "Declare `child {child_seg} = <Reactor>;` on `{}` or fix the qualified state path `{raw}`",
                        owner.decl_name
                    )),
                );
                return None;
            }
        }
        let field = *segs.last().expect("non-empty");
        let target_inst = &hierarchy.instances[cur_id.0];
        match &target_inst.state {
            Some(st) if st.name == field => Some(cur_id),
            Some(st) => {
                scope_diags.push(
                    Diagnostic::new(
                        "E-REACTOR-UNDECLARED-ACCESS",
                        inv.span.clone(),
                        format!(
                            "Invariant references `{raw}`, but reactor `{}` declares state `{}`.",
                            target_inst.decl_name, st.name
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{field}` with `{}` in `invariant`",
                        st.name
                    )),
                );
                None
            }
            None => {
                scope_diags.push(
                    Diagnostic::new(
                        "E-REACTOR-UNDECLARED-ACCESS",
                        inv.span.clone(),
                        format!(
                            "Invariant references `{raw}`, but reactor `{}` is stateless.",
                            target_inst.decl_name
                        ),
                    )
                    .with_repair(format!(
                        "Declare `state {field} : Int = 0;` on reactor `{}`",
                        target_inst.decl_name
                    )),
                );
                None
            }
        }
    };

        for atom in &inv.atoms {
            let before_len = self.scope_diags.len();
            let in_atom = map_inv_atom(atom, "_0", state_bases, &resolve_qvar, self.scope_diags);
            let out_atom = map_inv_atom(atom, "_out", state_bases, &resolve_qvar, self.scope_diags);
            if self.scope_diags.len() > before_len {
                continue;
            }
            let (Some(req_a), Some(ens_a)) = (in_atom, out_atom) else {
                continue;
            };

            // Check Initiation at `(0, 0)` whenever concrete `Int` / `!Bytes` initializers exist.
            if let Some((holds, witness_desc)) =
                eval_atom_on_init(atom, init_ints, init_lens, &resolve_qvar)
            {
                if !holds {
                    self.initiation_diags.push(
                        Diagnostic::new(
                            "E-VERIFY-POSTCOND-UNMET",
                            inv.span.clone(),
                            format!(
                                "Reactor invariant `{atom}` on `{}` fails initiation at initial tag `(0, 0)` ({witness_desc}).",
                                owner.decl_name
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Adjust initial `state` values so `{atom}` holds at `(0, 0)`"
                            ),
                            format!(
                                "update `invariant {atom};` on reactor `{}` to match initial state",
                                owner.decl_name
                            ),
                        ])
                        .with_blind_spot(INVARIANT_BLIND_SPOT),
                    );
                }
            }

            self.requires.push(req_a);
            self.ensures.push(ens_a);
        }
    }
}

fn map_inv_atom<F>(
    atom: &RelAtom,
    suffix: &str,
    state_bases: &BTreeMap<InstanceId, String>,
    resolve_qvar: &F,
    scope_diags: &mut Vec<Diagnostic>,
) -> Option<RelAtom>
where
    F: Fn(&str, &mut Vec<Diagnostic>) -> Option<InstanceId>,
{
    let lhs = map_inv_lin(&atom.lhs, suffix, state_bases, resolve_qvar, scope_diags)?;
    let rhs = map_inv_lin(&atom.rhs, suffix, state_bases, resolve_qvar, scope_diags)?;
    Some(RelAtom {
        op: atom.op,
        lhs,
        rhs,
    })
}

fn map_inv_lin<F>(
    lt: &LinTerm,
    suffix: &str,
    state_bases: &BTreeMap<InstanceId, String>,
    resolve_qvar: &F,
    scope_diags: &mut Vec<Diagnostic>,
) -> Option<LinTerm>
where
    F: Fn(&str, &mut Vec<Diagnostic>) -> Option<InstanceId>,
{
    match lt {
        LinTerm::Base(PosTerm::Const(c)) => Some(LinTerm::Base(PosTerm::Const(*c))),
        LinTerm::Base(PosTerm::Var(v)) => {
            let iid = resolve_qvar(v, scope_diags)?;
            let base = state_bases.get(&iid)?;
            Some(LinTerm::Base(PosTerm::Var(format!("{base}{suffix}"))))
        }
        LinTerm::Base(PosTerm::Measure { measure, reg }) => {
            let iid = resolve_qvar(reg, scope_diags)?;
            let base = state_bases.get(&iid)?;
            Some(LinTerm::Base(PosTerm::Measure {
                measure: measure.clone(),
                reg: format!("{base}{suffix}"),
            }))
        }
        LinTerm::VarOffset { reg, offset } => {
            let iid = resolve_qvar(reg, scope_diags)?;
            let base = state_bases.get(&iid)?;
            Some(LinTerm::VarOffset {
                reg: format!("{base}{suffix}"),
                offset: *offset,
            })
        }
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => {
            let iid = resolve_qvar(reg, scope_diags)?;
            let base = state_bases.get(&iid)?;
            Some(LinTerm::MeasureOffset {
                measure: measure.clone(),
                reg: format!("{base}{suffix}"),
                offset: *offset,
            })
        }
    }
}

fn eval_atom_on_init<F>(
    atom: &RelAtom,
    init_ints: &BTreeMap<InstanceId, i64>,
    init_lens: &BTreeMap<InstanceId, i64>,
    resolve_qvar: &F,
) -> Option<(bool, String)>
where
    F: Fn(&str, &mut Vec<Diagnostic>) -> Option<InstanceId>,
{
    let mut witnesses = Vec::new();
    let mut eval_lin = |lt: &LinTerm| -> Option<i64> {
        let mut dummy = Vec::new();
        match lt {
            LinTerm::Base(PosTerm::Const(c)) => Some(*c),
            LinTerm::Base(PosTerm::Var(v)) => {
                let iid = resolve_qvar(v, &mut dummy)?;
                let val = *init_ints.get(&iid)?;
                witnesses.push(format!("{v} = {val}"));
                Some(val)
            }
            LinTerm::VarOffset { reg, offset } => {
                let iid = resolve_qvar(reg, &mut dummy)?;
                let val = *init_ints.get(&iid)?;
                witnesses.push(format!("{reg} = {val}"));
                Some(val.saturating_add(*offset))
            }
            LinTerm::Base(PosTerm::Measure { measure, reg }) if measure == "len" => {
                let iid = resolve_qvar(reg, &mut dummy)?;
                let val = *init_lens.get(&iid)?;
                witnesses.push(format!("len({reg}) = {val}"));
                Some(val)
            }
            LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            } if measure == "len" => {
                let iid = resolve_qvar(reg, &mut dummy)?;
                let val = *init_lens.get(&iid)?;
                witnesses.push(format!("len({reg}) = {val}"));
                Some(val.saturating_add(*offset))
            }
            LinTerm::Base(PosTerm::Measure { .. }) | LinTerm::MeasureOffset { .. } => None,
        }
    };

    let l_val = eval_lin(&atom.lhs)?;
    let r_val = eval_lin(&atom.rhs)?;
    witnesses.dedup();
    Some((atom.op.eval_i64(l_val, r_val), witnesses.join(", ")))
}

// ============================================================================
// Reaction Body Scope Checking & Flow-Typed `ReactionBody` Lowering
// ============================================================================

#[derive(Clone, Debug)]
struct CapabilityCallMeta {
    kind: CapOpKind,
    span: Span,
}

#[derive(Clone, Debug)]
enum CapOpKind {
    Send(PortRef),
    Omit(PortRef),
    Set(PortRef),
    Schedule(String),
}

fn elaborate_reaction(
    r_surf: &LoweredReactorDecl,
    rxn: &LoweredReactionDecl,
    surf_by_name: &BTreeMap<&str, &LoweredReactorDecl>,
    externs: &[ExternProcDecl],
    user_procs: &[FlowProcDecl],
    helper_counter: &mut usize,
) -> Result<(ReactionDecl, Vec<FlowProcDecl>), Vec<Diagnostic>> {
    let action_tys: BTreeMap<&str, &PlainType> = r_surf
        .actions
        .iter()
        .map(|a| (a.name.as_str(), &a.payload_ty))
        .collect();

    let resolve_port_ty = |pref: &PortRef| -> Option<PlainType> {
        match pref {
            PortRef::Local(p) => r_surf
                .inputs
                .iter()
                .chain(r_surf.outputs.iter())
                .find(|pd| &pd.name == p)
                .map(|pd| pd.ty.clone()),
            PortRef::Child { child, port } => {
                let c_decl_name = r_surf
                    .children
                    .iter()
                    .find(|c| &c.instance_name == child)?
                    .reactor_name
                    .as_str();
                let c_surf = surf_by_name.get(c_decl_name)?;
                c_surf
                    .inputs
                    .iter()
                    .chain(c_surf.outputs.iter())
                    .find(|pd| &pd.name == port)
                    .map(|pd| pd.ty.clone())
            }
        }
    };

    // 1. Resolve trigger bindings & payload types.
    let mut trigger_bindings = Vec::with_capacity(rxn.triggers.len());
    let mut trigger_tys = Vec::with_capacity(rxn.triggers.len());

    for tb in &rxn.triggers {
        match tb {
            SurfaceTrigger::Startup(sp) => {
                trigger_bindings.push(TriggerBinding::startup(sp.clone()));
                trigger_tys.push((None, PlainType::unit(), sp.clone()));
            }
            SurfaceTrigger::Shutdown(sp) => {
                trigger_bindings.push(TriggerBinding::shutdown(sp.clone()));
                trigger_tys.push((None, PlainType::unit(), sp.clone()));
            }
            SurfaceTrigger::Bound { var, target, span } => {
                if let PortRef::Local(name) = target {
                    if let Some(&act_ty) = action_tys.get(name.as_str()) {
                        let binding = match var {
                            Some(v) => TriggerBinding::action(v.clone(), name.clone(), span.clone()),
                            None => TriggerBinding::unit_action(name.clone(), span.clone()),
                        };
                        trigger_bindings.push(binding);
                        trigger_tys.push((var.clone(), act_ty.clone(), span.clone()));
                        continue;
                    }
                }
                let p_ty = resolve_port_ty(target).unwrap_or_else(PlainType::int);
                let binding = match var {
                    Some(v) => TriggerBinding::port(v.clone(), target.clone(), span.clone()),
                    None => TriggerBinding::unit_port(target.clone(), span.clone()),
                };
                trigger_bindings.push(binding);
                trigger_tys.push((var.clone(), p_ty, span.clone()));
            }
        }
    }

    let source_bindings: Vec<_> = rxn.sources.iter().map(|(sb, _)| sb.clone()).collect();
    let effect_bindings: Vec<_> = rxn
        .effects
        .iter()
        .map(|eb| EffectBinding::new(eb.port.clone(), eb.span.clone()))
        .collect();
    let action_bindings: Vec<_> = rxn
        .actions
        .iter()
        .map(|ab| ActionCapBinding::new(ab.action.clone(), ab.span.clone()))
        .collect();
    let state_flow = rxn.state_clause.as_ref().map(|(_, ft, _)| ft.clone());

    // 2. Scan `rxn.body` for missing-`~` syntax errors, undeclared reactor symbols,
    //    and capability captures inside closures, while rewriting `send`/`omit`/`set`/`schedule`
    //    into capability-threaded Flow calls.
    let mut rewriter = ReactionBodyRewriter::new(r_surf, rxn, surf_by_name);
    let mut base_locals = BTreeSet::new();
    for (v_opt, _, _) in &trigger_tys {
        if let Some(v) = v_opt {
            base_locals.insert(v.clone());
        }
    }
    for (sb, _) in &rxn.sources {
        base_locals.insert(sb.param_reg.clone());
    }

    let rewritten_expr = rewriter.rewrite_expr(&rxn.body, &base_locals, None)?;

    // If the body violated reactor lexical scope or closure capability rules, emit
    // those `ReactionOp` probes directly so `laminar_reactor::check_ownership` produces
    // canonical `E-REACTOR-UNDECLARED-ACCESS` / `E-REACTOR-CLOSURE-ESCAPE` diagnostics.
    if !rewriter.scope_probe_ops.is_empty() {
        let probe_decl = ReactionDecl {
            name: rxn.name.clone(),
            priority: rxn.priority,
            state_flow,
            triggers: trigger_bindings,
            sources: source_bindings,
            effects: effect_bindings,
            actions: action_bindings,
            body: ReactionBody::new(ReactionBlock::done(rewriter.scope_probe_ops)),
            span: rxn.span.clone(),
        };
        return Ok((probe_decl, Vec::new()));
    }

    // 3. Build synthetic `FlowProcDecl` for `rxn` and run `laminar_flow::compile_module`.
    let mut flow_params = Vec::new();
    let mut body_expr = rewritten_expr;

    if let Some((st_var, st_ft, st_sp)) = &rxn.state_clause {
        flow_params.push(ProcParam::new(
            st_var.clone(),
            ParamType::Flow(st_ft.clone()),
            st_sp.clone(),
        ));
    }

    if trigger_tys.len() == 1 {
        let (ref v_opt, ref p_ty, ref sp) = trigger_tys[0];
        if let Some(v) = v_opt {
            if p_ty.is_unit_erased() {
                body_expr = Expr::let_in(v.clone(), Expr::unit(sp.clone()), body_expr, sp.clone());
            } else {
                flow_params.push(ProcParam::value(v.clone(), p_ty.clone(), sp.clone()));
            }
        } else if !p_ty.is_unit_erased() && p_ty.is_linear() {
            // Unbound linear trigger must surface `E-FLOW-UNCONSUMED-LINEAR`!
            flow_params.push(ProcParam::value("_trig_unused", p_ty.clone(), sp.clone()));
        }
    } else {
        for (idx, (v_opt, p_ty, sp)) in trigger_tys.iter().enumerate() {
            let p_name = v_opt
                .clone()
                .unwrap_or_else(|| format!("_trig_unused_{idx}"));
            if v_opt.is_some() || p_ty.is_linear() {
                flow_params.push(ProcParam::value(p_name, maybe_type(p_ty), sp.clone()));
            }
        }
    }

    for (sb, opt_annot) in &rxn.sources {
        let p_ty = opt_annot
            .clone()
            .or_else(|| resolve_port_ty(&sb.port))
            .unwrap_or_else(PlainType::int);
        flow_params.push(ProcParam::value(
            sb.param_reg.clone(),
            maybe_type(&p_ty),
            sb.span.clone(),
        ));
    }

    for (idx, eff) in rxn.effects.iter().enumerate() {
        let cap_ty = maybe_type(&eff.payload_ty);
        flow_params.push(ProcParam::borrow(
            format!("__eff_{idx}"),
            cap_ty,
            eff.span.clone(),
        ));
    }

    for (idx, act_cap) in rxn.actions.iter().enumerate() {
        let cap_ty = actq_type(&act_cap.payload_ty);
        flow_params.push(ProcParam::borrow(
            format!("__act_{idx}"),
            cap_ty,
            act_cap.span.clone(),
        ));
    }

    let mut temp_externs = externs.to_vec();
    for up in user_procs {
        temp_externs.push(ExternProcDecl {
            name: up.name.clone(),
            params: up.params.clone(),
            ret: up.ret.clone(),
            span: up.span.clone(),
        });
    }
    temp_externs.extend(rewriter.cap_externs.clone());

    let synth_name = format!(
        "__rxn_{}_{}",
        sanitize_ident(&r_surf.name),
        sanitize_ident(&rxn.name)
    );
    let synth_proc = FlowProcDecl::plain(
        synth_name.clone(),
        flow_params,
        PlainType::unit(),
        body_expr,
        rxn.span.clone(),
    );

    let temp_flow = FlowModule::new(temp_externs, vec![synth_proc]);
    let mut lowered_lpvm = laminar_flow::compile_module(&temp_flow)?;
    canonicalize_flow_lpvm(&temp_flow, &mut lowered_lpvm);
    inline_nonrecursive_helpers_into(
        &mut lowered_lpvm,
        &synth_name,
        &format!("{synth_name}_branch_"),
    );

    let main_proc = lowered_lpvm
        .procs
        .iter()
        .find(|p| p.name == synth_name)
        .ok_or_else(|| {
            vec![Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                rxn.span.clone(),
                format!("Internal elaboration error: missing lowered reaction `{synth_name}`."),
            )]
        })?
        .clone();

    // Determine incoming/outgoing state register names on `main_proc`.
    let has_state_in = state_flow
        .as_ref()
        .is_some_and(|ft| !ft.before.is_unit_erased());
    let has_state_out = state_flow
        .as_ref()
        .is_some_and(|ft| !ft.after.is_unit_erased());

    let state_in_reg = if has_state_in {
        main_proc.inputs.first().map(|r| r.name.clone())
    } else {
        None
    };
    let state_out_reg = if has_state_out {
        main_proc.outputs.first().map(|r| r.name.clone())
    } else {
        None
    };

    // Align trigger & source parameter names in `trigger_bindings`/`source_bindings`
    // with the exact `main_proc.inputs` register names chosen by `laminar_flow`!
    let mut in_cursor = usize::from(has_state_in);
    if trigger_bindings.len() == 1 {
        let (_, ref p_ty, _) = trigger_tys[0];
        if !p_ty.is_unit_erased()
            && (trigger_bindings[0].param_reg.is_some() || p_ty.is_linear())
        {
            if let Some(in_reg) = main_proc.inputs.get(in_cursor) {
                trigger_bindings[0].param_reg = Some(in_reg.name.clone());
                in_cursor += 1;
            }
        }
    } else {
        for (tb, (_, p_ty, _)) in trigger_bindings.iter_mut().zip(trigger_tys.iter()) {
            if tb.param_reg.is_some() || p_ty.is_linear() {
                if let Some(in_reg) = main_proc.inputs.get(in_cursor) {
                    tb.param_reg = Some(in_reg.name.clone());
                    in_cursor += 1;
                }
            }
        }
    }
    let mut updated_sources = source_bindings;
    for sb in &mut updated_sources {
        if let Some(in_reg) = main_proc.inputs.get(in_cursor) {
            sb.param_reg = in_reg.name.clone();
            in_cursor += 1;
        }
    }

    // Collect synthetic capability registers (`__eff_*` and `__act_*`) so administrative
    // identity residual moves on untouched branches are stripped cleanly.
    let mut synth_cap_regs = BTreeSet::new();
    for r in &main_proc.inputs[in_cursor..] {
        synth_cap_regs.insert(r.name.clone());
    }
    for r in &main_proc.outputs[usize::from(has_state_out)..] {
        synth_cap_regs.insert(r.name.clone());
    }

    let mut extra_flow_procs = Vec::new();
    let block = lpvm_body_to_reaction_block(
        &main_proc.body,
        state_out_reg.as_deref(),
        &rewriter.cap_calls,
        &synth_cap_regs,
        &rxn.span,
        helper_counter,
        &mut extra_flow_procs,
    );

    let rxn_body = match state_in_reg {
        Some(s_in) => ReactionBody::with_state_in(s_in, block),
        None => ReactionBody::new(block),
    };

    let rxn_decl = ReactionDecl {
        name: rxn.name.clone(),
        priority: rxn.priority,
        state_flow,
        triggers: trigger_bindings,
        sources: updated_sources,
        effects: effect_bindings,
        actions: action_bindings,
        body: rxn_body,
        span: rxn.span.clone(),
    };

    Ok((rxn_decl, extra_flow_procs))
}

fn lpvm_body_to_reaction_block(
    body: &LpvmBody,
    state_out_reg: Option<&str>,
    cap_calls: &BTreeMap<String, CapabilityCallMeta>,
    synth_cap_regs: &BTreeSet<String>,
    default_span: &Span,
    helper_counter: &mut usize,
    extra_flow_procs: &mut Vec<FlowProcDecl>,
) -> ReactionBlock {
    let mut ops = Vec::with_capacity(body.goals.len() + 1);

    for goal in &body.goals {
        let touches_synth_cap_out = goal
            .defined_regs()
            .iter()
            .any(|r| synth_cap_regs.contains(&r.name));
        match goal {
            LpvmGoal::PrimOp {
                op,
                inputs,
                outputs,
            } => {
                if touches_synth_cap_out
                    || inputs
                        .iter()
                        .filter_map(LpvmVal::as_reg)
                        .any(|r| synth_cap_regs.contains(r))
                {
                    continue;
                }
                ops.push(ReactionOp::PrimOp {
                    op: op.clone(),
                    inputs: inputs.clone(),
                    outputs: outputs.clone(),
                    span: default_span.clone(),
                });
            }
            LpvmGoal::Call {
                callee,
                inputs,
                outputs,
            } => {
                if let Some(meta) = cap_calls.get(callee) {
                    if let Some(out_r) = outputs.first() {
                        let _ = out_r;
                    }
                    match &meta.kind {
                        CapOpKind::Send(port) => {
                            // `inputs[0]` is `__eff_k`; `inputs.get(1)` is optional payload!
                            ops.push(ReactionOp::SendPort {
                                port: port.clone(),
                                val: inputs.get(1).cloned(),
                                span: meta.span.clone(),
                            });
                        }
                        CapOpKind::Omit(port) => {
                            ops.push(ReactionOp::OmitPort {
                                port: port.clone(),
                                span: meta.span.clone(),
                            });
                        }
                        CapOpKind::Set(port) => {
                            ops.push(ReactionOp::SetSharedPort {
                                port: port.clone(),
                                val: inputs.get(1).cloned(),
                                span: meta.span.clone(),
                            });
                        }
                        CapOpKind::Schedule(act) => {
                            // `inputs[0]` is `__act_k`, `inputs[1]` is `delay`, `inputs.get(2)` is optional payload!
                            let delay = inputs
                                .get(1)
                                .cloned()
                                .unwrap_or(LpvmVal::IntLit(0));
                            ops.push(ReactionOp::ScheduleAction {
                                action: act.clone(),
                                delay,
                                payload: inputs.get(2).cloned(),
                                span: meta.span.clone(),
                            });
                        }
                    }
                } else if touches_synth_cap_out
                    || inputs
                        .iter()
                        .filter_map(LpvmVal::as_reg)
                        .any(|r| synth_cap_regs.contains(r))
                {
                    continue;
                } else if callee.starts_with("_prim_") && inputs.len() == 2 && outputs.len() == 1 {
                    let raw_op = callee.trim_start_matches("_prim_").to_string();
                    ops.push(ReactionOp::PrimOp {
                        op: raw_op,
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                        span: default_span.clone(),
                    });
                } else if callee.starts_with("_id_") && inputs.len() == 1 && outputs.len() == 1 {
                    ops.push(ReactionOp::PrimOp {
                        op: "move_val".to_string(),
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                        span: default_span.clone(),
                    });
                } else {
                    ops.push(ReactionOp::CallStepProc {
                        callee: callee.clone(),
                        inputs: inputs.clone(),
                        outputs: outputs.clone(),
                        span: default_span.clone(),
                    });
                }
            }
            LpvmGoal::InspectTag {
                sum_in,
                tag_out,
                sum_out,
            } => {
                ops.push(ReactionOp::InspectTag {
                    sum_in: sum_in.clone(),
                    tag_out: tag_out.clone(),
                    sum_out: sum_out.clone(),
                    span: default_span.clone(),
                });
            }
            LpvmGoal::UnpackInl { sum_in, out } => {
                ops.push(ReactionOp::UnpackInl {
                    sum_in: sum_in.clone(),
                    out: out.clone(),
                    span: default_span.clone(),
                });
            }
            LpvmGoal::UnpackInr { sum_in, out } => {
                ops.push(ReactionOp::UnpackInr {
                    sum_in: sum_in.clone(),
                    out: out.clone(),
                    span: default_span.clone(),
                });
            }
            LpvmGoal::PackInl { in_val, sum_out } => {
                let h_name = synthesize_pack_sum_helper(
                    true,
                    in_val.is_some(),
                    &sum_out.ty,
                    default_span,
                    helper_counter,
                    extra_flow_procs,
                );
                ops.push(ReactionOp::CallStepProc {
                    callee: h_name,
                    inputs: in_val.iter().cloned().collect(),
                    outputs: vec![sum_out.clone()],
                    span: default_span.clone(),
                });
            }
            LpvmGoal::PackInr { in_val, sum_out } => {
                let h_name = synthesize_pack_sum_helper(
                    false,
                    in_val.is_some(),
                    &sum_out.ty,
                    default_span,
                    helper_counter,
                    extra_flow_procs,
                );
                ops.push(ReactionOp::CallStepProc {
                    callee: h_name,
                    inputs: in_val.iter().cloned().collect(),
                    outputs: vec![sum_out.clone()],
                    span: default_span.clone(),
                });
            }
            LpvmGoal::PackPair {
                left,
                right,
                pair_out,
            } => {
                if let PlainType::Tensor(lt, rt) = &pair_out.ty {
                    let id = *helper_counter;
                    *helper_counter += 1;
                    let h_name = format!("__rxn_pack_pair_{id}");
                    extra_flow_procs.push(FlowProcDecl::plain(
                        h_name.clone(),
                        vec![
                            ProcParam::value("l", (**lt).clone(), default_span.clone()),
                            ProcParam::value("r", (**rt).clone(), default_span.clone()),
                        ],
                        pair_out.ty.clone(),
                        Expr::pair(
                            Expr::var("l", default_span.clone()),
                            Expr::var("r", default_span.clone()),
                            default_span.clone(),
                        ),
                        default_span.clone(),
                    ));
                    ops.push(ReactionOp::CallStepProc {
                        callee: h_name,
                        inputs: vec![left.clone(), right.clone()],
                        outputs: vec![pair_out.clone()],
                        span: default_span.clone(),
                    });
                }
            }
            LpvmGoal::UnpackPair {
                pair_in,
                left_out,
                right_out,
            } => {
                let id = *helper_counter;
                *helper_counter += 1;
                let h_name = format!("__rxn_unpack_pair_{id}");
                let pair_ty = PlainType::tensor(left_out.ty.clone(), right_out.ty.clone());
                // `proc __rxn_unpack_pair(p: L * R, r_slot: 1 / R) -> L { let (l, r) = p; ~r_slot := r; l }`
                // outputs `(left_out : L, right_out : R)`!
                extra_flow_procs.push(FlowProcDecl::plain(
                    h_name.clone(),
                    vec![
                        ProcParam::value("p", pair_ty, default_span.clone()),
                        ProcParam::flow(
                            "r_slot",
                            PlainType::unit(),
                            right_out.ty.clone(),
                            default_span.clone(),
                        ),
                    ],
                    left_out.ty.clone(),
                    Expr::let_pair(
                        "l",
                        "r",
                        Expr::var("p", default_span.clone()),
                        Expr::let_in(
                            "_",
                            Expr::assign(
                                LensExpr::var("r_slot", default_span.clone()),
                                Expr::var("r", default_span.clone()),
                                default_span.clone(),
                            ),
                            Expr::var("l", default_span.clone()),
                            default_span.clone(),
                        ),
                        default_span.clone(),
                    ),
                    default_span.clone(),
                ));
                ops.push(ReactionOp::CallStepProc {
                    callee: h_name,
                    inputs: vec![LpvmVal::Reg(pair_in.clone())],
                    outputs: vec![left_out.clone(), right_out.clone()],
                    span: default_span.clone(),
                });
            }
            LpvmGoal::AssertCmp { op, lhs, rhs } => {
                let id = *helper_counter;
                *helper_counter += 1;
                let h_name = format!("__rxn_assert_{id}");
                let assert_callee = match op {
                    CmpOp::Eq => "assert_eq",
                    CmpOp::Ne => "assert_ne",
                    CmpOp::Lt => "assert_lt",
                    CmpOp::Le => "assert_le",
                    CmpOp::Gt => "assert_gt",
                    CmpOp::Ge => "assert_ge",
                };
                extra_flow_procs.push(FlowProcDecl::plain(
                    h_name.clone(),
                    vec![
                        ProcParam::value("a", PlainType::int(), default_span.clone()),
                        ProcParam::value("b", PlainType::int(), default_span.clone()),
                    ],
                    PlainType::unit(),
                    Expr::call(
                        assert_callee,
                        vec![
                            CallArg::Val(Expr::var("a", default_span.clone())),
                            CallArg::Val(Expr::var("b", default_span.clone())),
                        ],
                        default_span.clone(),
                    ),
                    default_span.clone(),
                ));
                ops.push(ReactionOp::CallStepProc {
                    callee: h_name,
                    inputs: vec![lhs.clone(), rhs.clone()],
                    outputs: vec![],
                    span: default_span.clone(),
                });
            }
        }
    }

    match &body.end {
        LpvmEnd::Done => {
            if let Some(st_out) = state_out_reg {
                ops.push(ReactionOp::WriteState {
                    val: LpvmVal::Reg(st_out.to_string()),
                    span: default_span.clone(),
                });
            }
            ReactionBlock::done(ops)
        }
        LpvmEnd::SwitchCmp {
            op,
            lhs,
            rhs,
            on_true,
            on_false,
        } => {
            let t_blk = lpvm_body_to_reaction_block(
                on_true,
                state_out_reg,
                cap_calls,
                synth_cap_regs,
                default_span,
                helper_counter,
                extra_flow_procs,
            );
            let f_blk = lpvm_body_to_reaction_block(
                on_false,
                state_out_reg,
                cap_calls,
                synth_cap_regs,
                default_span,
                helper_counter,
                extra_flow_procs,
            );
            ReactionBlock::switch_cmp(
                ops,
                *op,
                lhs.clone(),
                rhs.clone(),
                t_blk,
                f_blk,
                default_span.clone(),
            )
        }
    }
}

fn synthesize_pack_sum_helper(
    is_left: bool,
    has_val: bool,
    sum_ty: &PlainType,
    span: &Span,
    helper_counter: &mut usize,
    extra_flow_procs: &mut Vec<FlowProcDecl>,
) -> String {
    let id = *helper_counter;
    *helper_counter += 1;
    let h_name = format!("__rxn_pack_sum_{id}");
    let PlainType::Sum(lt, rt) = sum_ty else {
        return h_name;
    };
    let (params, body) = if is_left {
        if has_val {
            (
                vec![ProcParam::value("v", (**lt).clone(), span.clone())],
                Expr::inl(Expr::var("v", span.clone()), (**rt).clone(), span.clone()),
            )
        } else {
            (
                vec![],
                Expr::inl(Expr::unit(span.clone()), (**rt).clone(), span.clone()),
            )
        }
    } else if has_val {
        (
            vec![ProcParam::value("v", (**rt).clone(), span.clone())],
            Expr::inr((**lt).clone(), Expr::var("v", span.clone()), span.clone()),
        )
    } else {
        (
            vec![],
            Expr::inr((**lt).clone(), Expr::unit(span.clone()), span.clone()),
        )
    };
    extra_flow_procs.push(FlowProcDecl::plain(
        h_name.clone(),
        params,
        sum_ty.clone(),
        body,
        span.clone(),
    ));
    h_name
}

struct ReactionBodyRewriter<'a> {
    r_surf: &'a LoweredReactorDecl,
    rxn: &'a LoweredReactionDecl,
    reactor_ports: BTreeMap<PortRef, PlainType>,
    reactor_actions: BTreeMap<String, PlainType>,
    eff_index: BTreeMap<PortRef, (usize, EffectMode, PlainType)>,
    act_index: BTreeMap<String, (usize, PlainType)>,
    cap_externs: Vec<ExternProcDecl>,
    cap_calls: BTreeMap<String, CapabilityCallMeta>,
    call_counter: usize,
    scope_probe_ops: Vec<ReactionOp>,
}

impl<'a> ReactionBodyRewriter<'a> {
    fn new(
        r_surf: &'a LoweredReactorDecl,
        rxn: &'a LoweredReactionDecl,
        surf_by_name: &BTreeMap<&str, &LoweredReactorDecl>,
    ) -> Self {
        let mut reactor_ports = BTreeMap::new();
        for pd in r_surf.inputs.iter().chain(r_surf.outputs.iter()) {
            reactor_ports.insert(PortRef::local(pd.name.clone()), pd.ty.clone());
        }
        for cd in &r_surf.children {
            if let Some(c_surf) = surf_by_name.get(cd.reactor_name.as_str()) {
                for pd in c_surf.inputs.iter().chain(c_surf.outputs.iter()) {
                    reactor_ports.insert(
                        PortRef::child(cd.instance_name.clone(), pd.name.clone()),
                        pd.ty.clone(),
                    );
                }
            }
        }

        let mut reactor_actions = BTreeMap::new();
        for ad in &r_surf.actions {
            reactor_actions.insert(ad.name.clone(), ad.payload_ty.clone());
        }

        let mut eff_index = BTreeMap::new();
        for (idx, eb) in rxn.effects.iter().enumerate() {
            eff_index.insert(eb.port.clone(), (idx, eb.mode, eb.payload_ty.clone()));
        }

        let mut act_index = BTreeMap::new();
        for (idx, ab) in rxn.actions.iter().enumerate() {
            act_index.insert(ab.action.clone(), (idx, ab.payload_ty.clone()));
        }

        Self {
            r_surf,
            rxn,
            reactor_ports,
            reactor_actions,
            eff_index,
            act_index,
            cap_externs: Vec::new(),
            cap_calls: BTreeMap::new(),
            call_counter: 0,
            scope_probe_ops: Vec::new(),
        }
    }

    fn parse_lens_port_ref(raw: &str) -> PortRef {
        if let Some((c, p)) = raw.split_once('.') {
            PortRef::child(c, p)
        } else {
            PortRef::local(raw)
        }
    }

    fn rewrite_expr(
        &mut self,
        expr: &Expr,
        locals: &BTreeSet<String>,
        in_closure: Option<&str>,
    ) -> Result<Expr, Vec<Diagnostic>> {
        let sp = expr.span.clone();
        match &expr.kind {
            ExprKind::Unit | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Bytes(_) => {
                Ok(expr.clone())
            }

            ExprKind::Var(name) => {
                if locals.contains(name) {
                    return Ok(expr.clone());
                }
                if let Some((st_var, _, _)) = &self.rxn.state_clause {
                    if name == st_var {
                        if let Some(clos_lbl) = in_closure {
                            let st_target = self
                                .r_surf
                                .state
                                .as_ref()
                                .map(|s| s.name.clone())
                                .unwrap_or_else(|| st_var.clone());
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::State(st_target),
                                span: sp.clone(),
                            });
                        }
                        return Ok(expr.clone());
                    }
                }
                // Check shadow reactor symbol table for undeclared access / closure capture:
                if let Some(st) = &self.r_surf.state {
                    if name == &st.name {
                        self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                            target: ReactionTarget::State(name.clone()),
                            kind: AccessKind::Read,
                            span: sp.clone(),
                        });
                        return Ok(Expr::int(0, sp));
                    }
                }
                let pref = PortRef::local(name.clone());
                if self.reactor_ports.contains_key(&pref) {
                    if let Some(clos_lbl) = in_closure {
                        if self.eff_index.contains_key(&pref) {
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::Port(pref),
                                span: sp.clone(),
                            });
                            return Ok(Expr::int(0, sp));
                        }
                    }
                    self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                        target: ReactionTarget::Port(pref),
                        kind: AccessKind::Read,
                        span: sp.clone(),
                    });
                    return Ok(Expr::int(0, sp));
                }
                if self.reactor_actions.contains_key(name) {
                    if let Some(clos_lbl) = in_closure {
                        if self.act_index.contains_key(name) {
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::Action(name.clone()),
                                span: sp.clone(),
                            });
                            return Ok(Expr::int(0, sp));
                        }
                    }
                    self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                        target: ReactionTarget::Action(name.clone()),
                        kind: AccessKind::Read,
                        span: sp.clone(),
                    });
                    return Ok(Expr::int(0, sp));
                }
                Ok(expr.clone())
            }

            ExprKind::BinOp { op, lhs, rhs } => Ok(Expr::bin_op(
                *op,
                self.rewrite_expr(lhs, locals, in_closure)?,
                self.rewrite_expr(rhs, locals, in_closure)?,
                sp,
            )),

            ExprKind::Assign { target, value } => {
                let val = self.rewrite_expr(value, locals, in_closure)?;
                let tgt = self.rewrite_lens(target, locals, in_closure, AccessKind::Write)?;
                Ok(Expr::assign(tgt, val, sp))
            }

            ExprKind::Call { callee, args }
                if matches!(callee.as_str(), "send" | "omit" | "set" | "schedule") =>
            {
                self.rewrite_capability_call(callee, args, &sp, locals, in_closure)
            }

            ExprKind::Call { callee, args } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.rewrite_call_arg(a, locals, in_closure)?);
                }
                Ok(Expr::call(callee.clone(), new_args, sp))
            }

            ExprKind::Let { name, value, body } => {
                let v = self.rewrite_expr(value, locals, in_closure)?;
                let mut next_locals = locals.clone();
                if name != "_" {
                    next_locals.insert(name.clone());
                }
                let b = self.rewrite_expr(body, &next_locals, in_closure)?;
                Ok(Expr::let_in(name.clone(), v, b, sp))
            }

            ExprKind::LetPair {
                left,
                right,
                value,
                body,
            } => {
                let v = self.rewrite_expr(value, locals, in_closure)?;
                let mut next_locals = locals.clone();
                if left != "_" {
                    next_locals.insert(left.clone());
                }
                if right != "_" {
                    next_locals.insert(right.clone());
                }
                let b = self.rewrite_expr(body, &next_locals, in_closure)?;
                Ok(Expr::let_pair(left.clone(), right.clone(), v, b, sp))
            }

            ExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                let s = self.rewrite_lens(scrutinee, locals, in_closure, AccessKind::Write)?;
                let mut next_locals = locals.clone();
                if left != "_" {
                    next_locals.insert(left.clone());
                }
                if right != "_" {
                    next_locals.insert(right.clone());
                }
                let b = self.rewrite_expr(body, &next_locals, in_closure)?;
                Ok(Expr::let_pair_lens(left.clone(), right.clone(), s, b, sp))
            }

            ExprKind::Pair(a, b) => Ok(Expr::pair(
                self.rewrite_expr(a, locals, in_closure)?,
                self.rewrite_expr(b, locals, in_closure)?,
                sp,
            )),

            ExprKind::Inl { val, right_ty } => Ok(Expr::inl(
                self.rewrite_expr(val, locals, in_closure)?,
                right_ty.clone(),
                sp,
            )),

            ExprKind::Inr { left_ty, val } => Ok(Expr::inr(
                left_ty.clone(),
                self.rewrite_expr(val, locals, in_closure)?,
                sp,
            )),

            ExprKind::If {
                cond,
                then_br,
                else_br,
            } => Ok(Expr::if_expr(
                self.rewrite_expr(cond, locals, in_closure)?,
                self.rewrite_expr(then_br, locals, in_closure)?,
                self.rewrite_expr(else_br, locals, in_closure)?,
                sp,
            )),

            ExprKind::CaseSum {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                let s = self.rewrite_expr(scrutinee, locals, in_closure)?;
                let mut l_loc = locals.clone();
                if left_var != "_" {
                    l_loc.insert(left_var.clone());
                }
                let mut r_loc = locals.clone();
                if right_var != "_" {
                    r_loc.insert(right_var.clone());
                }
                Ok(Expr::case_sum(
                    s,
                    left_var.clone(),
                    self.rewrite_expr(left_br, &l_loc, in_closure)?,
                    right_var.clone(),
                    self.rewrite_expr(right_br, &r_loc, in_closure)?,
                    sp,
                ))
            }

            ExprKind::CaseSumLens {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                let s = self.rewrite_lens(scrutinee, locals, in_closure, AccessKind::Write)?;
                let mut l_loc = locals.clone();
                if left_var != "_" {
                    l_loc.insert(left_var.clone());
                }
                let mut r_loc = locals.clone();
                if right_var != "_" {
                    r_loc.insert(right_var.clone());
                }
                Ok(Expr::case_sum_lens(
                    s,
                    left_var.clone(),
                    self.rewrite_expr(left_br, &l_loc, in_closure)?,
                    right_var.clone(),
                    self.rewrite_expr(right_br, &r_loc, in_closure)?,
                    sp,
                ))
            }

            ExprKind::Closure {
                param_name,
                param_ty,
                ret_ty,
                body,
            } => {
                let lbl = format!("fn({param_name}: {param_ty})");
                let mut c_locals = locals.clone();
                c_locals.insert(param_name.clone());
                let b = self.rewrite_expr(body, &c_locals, Some(&lbl))?;
                Ok(Expr::closure(
                    param_name.clone(),
                    param_ty.clone(),
                    ret_ty.clone(),
                    b,
                    sp,
                ))
            }

            ExprKind::ApplyClosure { func, arg } => Ok(Expr::apply_closure(
                self.rewrite_expr(func, locals, in_closure)?,
                self.rewrite_call_arg(arg, locals, in_closure)?,
                sp,
            )),

            ExprKind::PromoteShared(inner) => Ok(Expr::promote_shared(
                self.rewrite_expr(inner, locals, in_closure)?,
                sp,
            )),
        }
    }

    fn rewrite_call_arg(
        &mut self,
        arg: &CallArg,
        locals: &BTreeSet<String>,
        in_closure: Option<&str>,
    ) -> Result<CallArg, Vec<Diagnostic>> {
        match arg {
            CallArg::Val(e) => Ok(CallArg::Val(self.rewrite_expr(e, locals, in_closure)?)),
            CallArg::Lens(u) => Ok(CallArg::Lens(self.rewrite_lens(
                u,
                locals,
                in_closure,
                AccessKind::Write,
            )?)),
        }
    }

    fn rewrite_lens(
        &mut self,
        lens: &LensExpr,
        locals: &BTreeSet<String>,
        in_closure: Option<&str>,
        access_kind: AccessKind,
    ) -> Result<LensExpr, Vec<Diagnostic>> {
        let sp = lens.span.clone();
        match &lens.kind {
            LensExprKind::Var(name) => {
                if locals.contains(name) {
                    return Ok(lens.clone());
                }
                if let Some((st_var, _, _)) = &self.rxn.state_clause {
                    if name == st_var {
                        if let Some(clos_lbl) = in_closure {
                            let st_target = self
                                .r_surf
                                .state
                                .as_ref()
                                .map(|s| s.name.clone())
                                .unwrap_or_else(|| st_var.clone());
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::State(st_target),
                                span: sp,
                            });
                        }
                        return Ok(lens.clone());
                    }
                }
                if let Some(st) = &self.r_surf.state {
                    if name == &st.name {
                        self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                            target: ReactionTarget::State(name.clone()),
                            kind: access_kind,
                            span: sp.clone(),
                        });
                        return Ok(lens.clone());
                    }
                }
                let pref = Self::parse_lens_port_ref(name);
                if self.reactor_ports.contains_key(&pref) {
                    if let Some(clos_lbl) = in_closure {
                        if self.eff_index.contains_key(&pref) {
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::Port(pref),
                                span: sp.clone(),
                            });
                            return Ok(lens.clone());
                        }
                    }
                    self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                        target: ReactionTarget::Port(pref),
                        kind: access_kind,
                        span: sp.clone(),
                    });
                    return Ok(lens.clone());
                }
                if self.reactor_actions.contains_key(name) {
                    if let Some(clos_lbl) = in_closure {
                        if self.act_index.contains_key(name) {
                            self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                                closure_label: clos_lbl.to_string(),
                                captured: ReactionTarget::Action(name.clone()),
                                span: sp.clone(),
                            });
                            return Ok(lens.clone());
                        }
                    }
                    self.scope_probe_ops.push(ReactionOp::AccessSymbol {
                        target: ReactionTarget::Action(name.clone()),
                        kind: access_kind,
                        span: sp,
                    });
                }
                Ok(lens.clone())
            }
            LensExprKind::Fst(inner) => Ok(LensExpr::fst(
                self.rewrite_lens(inner, locals, in_closure, access_kind)?,
                sp,
            )),
            LensExprKind::Snd(inner) => Ok(LensExpr::snd(
                self.rewrite_lens(inner, locals, in_closure, access_kind)?,
                sp,
            )),
            LensExprKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
            } => {
                let g = self.rewrite_expr(get_expr, locals, in_closure)?;
                let mut p_loc = locals.clone();
                p_loc.insert(put_var.clone());
                let pb = self.rewrite_expr(put_body, &p_loc, in_closure)?;
                Ok(LensExpr::lens_lit(
                    g,
                    put_var.clone(),
                    put_ty.clone(),
                    pb,
                    sp,
                ))
            }
            LensExprKind::CallLens { callee, args } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.rewrite_call_arg(a, locals, in_closure)?);
                }
                Ok(LensExpr::call_lens(callee.clone(), new_args, sp))
            }
            LensExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                let s = self.rewrite_lens(scrutinee, locals, in_closure, access_kind)?;
                let mut next_loc = locals.clone();
                next_loc.insert(left.clone());
                next_loc.insert(right.clone());
                let b = self.rewrite_lens(body, &next_loc, in_closure, access_kind)?;
                Ok(LensExpr::let_pair_lens(
                    left.clone(),
                    right.clone(),
                    s,
                    b,
                    sp,
                ))
            }
            LensExprKind::IfLens {
                cond,
                then_lens,
                else_lens,
            } => Ok(LensExpr::if_lens(
                self.rewrite_expr(cond, locals, in_closure)?,
                self.rewrite_lens(then_lens, locals, in_closure, access_kind)?,
                self.rewrite_lens(else_lens, locals, in_closure, access_kind)?,
                sp,
            )),
        }
    }

    fn rewrite_capability_call(
        &mut self,
        callee: &str,
        args: &[CallArg],
        call_span: &Span,
        locals: &BTreeSet<String>,
        in_closure: Option<&str>,
    ) -> Result<Expr, Vec<Diagnostic>> {
        let Some(first_arg) = args.first() else {
            return Err(vec![Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                call_span.clone(),
                format!("Reaction operation `{callee}(...)` requires a `~` capability target as its first argument."),
            )
            .with_repair(format!("Pass a `~` capability lens as the first argument to `{callee}`"))]);
        };

        let (cap_raw, cap_span) = match first_arg {
            CallArg::Lens(LensExpr {
                kind: LensExprKind::Var(raw),
                span,
            }) => (raw.clone(), span.clone()),
            CallArg::Val(v) => {
                let target_hint = match &v.kind {
                    ExprKind::Var(s) => s.as_str(),
                    _ => "target",
                };
                return Err(vec![Diagnostic::new(
                    E_PARSE_MISSING_TILDE,
                    v.span.clone(),
                    format!(
                        "Reaction capability operation `{callee}` requires an explicit `~` lens target as its first argument."
                    ),
                )
                .with_repair(format!(
                    "Prefix the target capability with `~`: `{callee}(~{target_hint}, ...)`"
                ))
                .with_blind_spot(MISSING_TILDE_BLIND_SPOT)]);
            }
            CallArg::Lens(other) => {
                return Err(vec![Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    other.span.clone(),
                    format!("`{callee}` expects a port or action capability `~name`, found complex lens."),
                )
                .with_repair(format!("Pass a declared effect port or action directly to `{callee}`"))]);
            }
        };

        match callee {
            "send" | "set" => {
                if args.is_empty() || args.len() > 2 {
                    return Err(vec![Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        call_span.clone(),
                        format!("`{callee}` expects `(~port, value)` (or `(~port)` for unit ports), found {} arguments.", args.len()),
                    )
                    .with_repair(format!("Call `{callee}(~{cap_raw}, value)`"))]);
                }
                let pref = Self::parse_lens_port_ref(&cap_raw);
                let val_expr_opt = if args.len() == 2 {
                    match &args[1] {
                        CallArg::Val(e) => Some(self.rewrite_expr(e, locals, in_closure)?),
                        CallArg::Lens(l) => {
                            return Err(vec![Diagnostic::new(
                                E_PARSE_UNEXPECTED_TOKEN,
                                l.span.clone(),
                                format!("Payload argument to `{callee}` must be a value expression, not a `~` lens."),
                            )
                            .with_repair("Remove `~` from the payload argument")]);
                        }
                    }
                } else {
                    None
                };

                if let Some(clos_lbl) = in_closure {
                    self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                        closure_label: clos_lbl.to_string(),
                        captured: ReactionTarget::Port(pref),
                        span: cap_span,
                    });
                    return Ok(Expr::unit(call_span.clone()));
                }

                let Some((eff_idx, _mode, payload_ty)) = self.eff_index.get(&pref).cloned() else {
                    let probe = if callee == "send" {
                        ReactionOp::SendPort {
                            port: pref,
                            val: None,
                            span: call_span.clone(),
                        }
                    } else {
                        ReactionOp::SetSharedPort {
                            port: pref,
                            val: None,
                            span: call_span.clone(),
                        }
                    };
                    self.scope_probe_ops.push(probe);
                    return Ok(Expr::unit(call_span.clone()));
                };

                let call_id = self.call_counter;
                self.call_counter += 1;
                let fn_name = format!("__rxn_{callee}_{call_id}");
                let cap_ty = maybe_type(&payload_ty);
                let mut ext_params =
                    vec![ProcParam::borrow("eff", cap_ty, cap_span.clone())];
                let mut call_args =
                    vec![CallArg::Lens(LensExpr::var(format!("__eff_{eff_idx}"), cap_span))];

                if let Some(ve) = val_expr_opt {
                    ext_params.push(ProcParam::value("val", payload_ty, ve.span.clone()));
                    call_args.push(CallArg::Val(ve));
                } else if !payload_ty.is_unit_erased() {
                    ext_params.push(ProcParam::value("val", payload_ty, call_span.clone()));
                }

                self.cap_externs.push(ExternProcDecl::plain(
                    fn_name.clone(),
                    ext_params,
                    PlainType::unit(),
                    call_span.clone(),
                ));
                self.cap_calls.insert(
                    fn_name.clone(),
                    CapabilityCallMeta {
                        kind: if callee == "send" {
                            CapOpKind::Send(pref)
                        } else {
                            CapOpKind::Set(pref)
                        },
                        span: call_span.clone(),
                    },
                );
                Ok(Expr::call(fn_name, call_args, call_span.clone()))
            }

            "omit" => {
                if args.len() != 1 {
                    return Err(vec![Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        call_span.clone(),
                        format!("`omit` expects exactly 1 argument `omit(~port)`, found {}.", args.len()),
                    )
                    .with_repair(format!("Call `omit(~{cap_raw})`"))]);
                }
                let pref = Self::parse_lens_port_ref(&cap_raw);
                if let Some(clos_lbl) = in_closure {
                    self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                        closure_label: clos_lbl.to_string(),
                        captured: ReactionTarget::Port(pref),
                        span: cap_span,
                    });
                    return Ok(Expr::unit(call_span.clone()));
                }
                let Some((eff_idx, _mode, payload_ty)) = self.eff_index.get(&pref).cloned() else {
                    self.scope_probe_ops.push(ReactionOp::OmitPort {
                        port: pref,
                        span: call_span.clone(),
                    });
                    return Ok(Expr::unit(call_span.clone()));
                };

                let call_id = self.call_counter;
                self.call_counter += 1;
                let fn_name = format!("__rxn_omit_{call_id}");
                let cap_ty = maybe_type(&payload_ty);
                self.cap_externs.push(ExternProcDecl::plain(
                    fn_name.clone(),
                    vec![ProcParam::borrow("eff", cap_ty, cap_span.clone())],
                    PlainType::unit(),
                    call_span.clone(),
                ));
                self.cap_calls.insert(
                    fn_name.clone(),
                    CapabilityCallMeta {
                        kind: CapOpKind::Omit(pref),
                        span: call_span.clone(),
                    },
                );
                Ok(Expr::call(
                    fn_name,
                    vec![CallArg::Lens(LensExpr::var(format!("__eff_{eff_idx}"), cap_span))],
                    call_span.clone(),
                ))
            }

            "schedule" => {
                if args.len() < 2 || args.len() > 3 {
                    return Err(vec![Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        call_span.clone(),
                        format!(
                            "`schedule` expects `(~action, delay, payload)` (or `(~action, delay)` for unit actions), found {} arguments.",
                            args.len()
                        ),
                    )
                    .with_repair(format!("Call `schedule(~{cap_raw}, 0, payload)`"))]);
                }
                let delay_expr = match &args[1] {
                    CallArg::Val(e) => self.rewrite_expr(e, locals, in_closure)?,
                    CallArg::Lens(l) => {
                        return Err(vec![Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            l.span.clone(),
                            "Delay argument to `schedule` must be an `Int` value expression."
                                .to_string(),
                        )
                        .with_repair("Pass a non-negative integer delay expression")]);
                    }
                };
                let payload_expr_opt = if args.len() == 3 {
                    match &args[2] {
                        CallArg::Val(e) => Some(self.rewrite_expr(e, locals, in_closure)?),
                        CallArg::Lens(l) => {
                            return Err(vec![Diagnostic::new(
                                E_PARSE_UNEXPECTED_TOKEN,
                                l.span.clone(),
                                "Payload argument to `schedule` must be a value expression, not a `~` lens.".to_string(),
                            )
                            .with_repair("Move or copy the payload into `schedule` without `~`")]);
                        }
                    }
                } else {
                    None
                };

                if let Some(clos_lbl) = in_closure {
                    self.scope_probe_ops.push(ReactionOp::CaptureInClosure {
                        closure_label: clos_lbl.to_string(),
                        captured: ReactionTarget::Action(cap_raw),
                        span: cap_span,
                    });
                    return Ok(Expr::unit(call_span.clone()));
                }

                let Some((act_idx, payload_ty)) = self.act_index.get(&cap_raw).cloned() else {
                    self.scope_probe_ops.push(ReactionOp::ScheduleAction {
                        action: cap_raw,
                        delay: LpvmVal::IntLit(0),
                        payload: None,
                        span: call_span.clone(),
                    });
                    return Ok(Expr::unit(call_span.clone()));
                };

                let call_id = self.call_counter;
                self.call_counter += 1;
                let fn_name = format!("__rxn_sched_{call_id}");
                let cap_ty = actq_type(&payload_ty);
                let mut ext_params = vec![
                    ProcParam::borrow("act", cap_ty, cap_span.clone()),
                    ProcParam::value("delay", PlainType::int(), delay_expr.span.clone()),
                ];
                let mut call_args = vec![
                    CallArg::Lens(LensExpr::var(format!("__act_{act_idx}"), cap_span)),
                    CallArg::Val(delay_expr),
                ];

                if let Some(pe) = payload_expr_opt {
                    ext_params.push(ProcParam::value("payload", payload_ty, pe.span.clone()));
                    call_args.push(CallArg::Val(pe));
                } else if !payload_ty.is_unit_erased() {
                    ext_params.push(ProcParam::value(
                        "payload",
                        payload_ty,
                        call_span.clone(),
                    ));
                }

                self.cap_externs.push(ExternProcDecl::plain(
                    fn_name.clone(),
                    ext_params,
                    PlainType::unit(),
                    call_span.clone(),
                ));
                self.cap_calls.insert(
                    fn_name.clone(),
                    CapabilityCallMeta {
                        kind: CapOpKind::Schedule(cap_raw),
                        span: call_span.clone(),
                    },
                );
                Ok(Expr::call(fn_name, call_args, call_span.clone()))
            }

            _ => unreachable!(),
        }
    }
}

fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn ty_mentions_shared_bytes(ty: &PlainType) -> bool {
    if is_shared_bytes_type(ty) {
        return true;
    }
    match ty {
        PlainType::Tensor(a, b) | PlainType::Sum(a, b) => {
            ty_mentions_shared_bytes(a) || ty_mentions_shared_bytes(b)
        }
        PlainType::Shared(inner) => ty_mentions_shared_bytes(inner),
        _ => false,
    }
}

fn surface_reactors_mention_shared_bytes(reactors: &[LoweredReactorDecl]) -> bool {
    reactors.iter().any(|r| {
        r.state
            .as_ref()
            .is_some_and(|s| ty_mentions_shared_bytes(&s.ty))
            || r.inputs.iter().any(|p| ty_mentions_shared_bytes(&p.ty))
            || r.outputs.iter().any(|p| ty_mentions_shared_bytes(&p.ty))
            || r.actions
                .iter()
                .any(|a| ty_mentions_shared_bytes(&a.payload_ty))
    })
}

/// Synthesizes a length-preserving `_id_Bytes(s: !Bytes) -> !Bytes` (`ensures len(result) == len(s)`)
/// helper when reactors transport `!Bytes`, so `OutShare(!Bytes)` `1`-to-`N` port fanout
/// preserves `len(pkt_i) == len(src)` across downstream reactions in `Oct_≠` (`specs/006` `POS-04`).
fn inject_contracted_bytes_id_helper(
    all_externs: &mut Vec<ExternProcDecl>,
    all_procs: &mut Vec<FlowProcDecl>,
    proc_contracts: &mut BTreeMap<String, ProcContracts>,
) {
    if all_procs.iter().any(|p| p.name == "_id_Bytes") {
        return;
    }
    let sp = Span::synthetic("_id_Bytes");
    let bytes_ty = PlainType::shared(PlainType::resource("Bytes"));
    let buf_ty = PlainType::resource("Buf");

    let has_zero_arg_alloc_buf = all_externs
        .iter()
        .any(|e| e.name == "alloc_buf" && e.params.is_empty());
    let alloc_callee = if !all_externs.iter().any(|e| e.name == "alloc_buf")
        && !all_procs.iter().any(|p| p.name == "alloc_buf")
    {
        all_externs.push(ExternProcDecl::plain(
            "alloc_buf",
            vec![],
            buf_ty.clone(),
            sp.clone(),
        ));
        Some("alloc_buf")
    } else if has_zero_arg_alloc_buf {
        Some("alloc_buf")
    } else {
        // User declared 1-arg `alloc_buf(seed: Int) -> Buf`; bail gracefully if incompatible.
        None
    };
    let Some(alloc_fn) = alloc_callee else {
        return;
    };

    if !all_externs.iter().any(|e| e.name == "append_bytes")
        && !all_procs.iter().any(|p| p.name == "append_bytes")
    {
        all_externs.push(ExternProcDecl::plain(
            "append_bytes",
            vec![
                ProcParam::borrow("b", buf_ty.clone(), sp.clone()),
                ProcParam::value("s", bytes_ty.clone(), sp.clone()),
            ],
            PlainType::unit(),
            sp.clone(),
        ));
    }
    if !all_externs.iter().any(|e| e.name == "freeze_buf")
        && !all_procs.iter().any(|p| p.name == "freeze_buf")
    {
        all_externs.push(ExternProcDecl::plain(
            "freeze_buf",
            vec![ProcParam::value("b", buf_ty, sp.clone())],
            bytes_ty.clone(),
            sp.clone(),
        ));
    }

    let body = Expr::let_in(
        "b",
        Expr::call(alloc_fn, vec![], sp.clone()),
        Expr::let_in(
            "_",
            Expr::call(
                "append_bytes",
                vec![
                    CallArg::Lens(LensExpr::var("b", sp.clone())),
                    CallArg::Val(Expr::var("s", sp.clone())),
                ],
                sp.clone(),
            ),
            Expr::call(
                "freeze_buf",
                vec![CallArg::Val(Expr::var("b", sp.clone()))],
                sp.clone(),
            ),
            sp.clone(),
        ),
        sp.clone(),
    );

    all_procs.push(FlowProcDecl::plain(
        "_id_Bytes",
        vec![ProcParam::value("s", bytes_ty, sp.clone())],
        PlainType::shared(PlainType::resource("Bytes")),
        body,
        sp,
    ));
    proc_contracts.insert(
        "_id_Bytes".to_string(),
        ProcContracts {
            requires: vec![],
            ensures: vec![RelAtom {
                op: CmpOp::Eq,
                lhs: LinTerm::Base(PosTerm::Measure {
                    measure: "len".to_string(),
                    reg: "result".to_string(),
                }),
                rhs: LinTerm::Base(PosTerm::Measure {
                    measure: "len".to_string(),
                    reg: "s".to_string(),
                }),
            }],
            decreases: None,
        },
    );
}

fn materialize_tail_scalar_lits(
    expr: &mut Expr,
    need_const_int: &mut Option<Span>,
    need_const_bool: &mut Option<Span>,
) {
    match &mut expr.kind {
        ExprKind::Int(c) => {
            let sp = expr.span.clone();
            if need_const_int.is_none() {
                *need_const_int = Some(sp.clone());
            }
            *expr = Expr::call(
                "const_int",
                vec![CallArg::Val(Expr::int(*c, sp.clone()))],
                sp,
            );
        }
        ExprKind::Bool(b) => {
            let sp = expr.span.clone();
            if need_const_bool.is_none() {
                *need_const_bool = Some(sp.clone());
            }
            *expr = Expr::call(
                "const_bool",
                vec![CallArg::Val(Expr::bool_lit(*b, sp.clone()))],
                sp,
            );
        }
        ExprKind::Let { value, body, .. } | ExprKind::LetPair { value, body, .. } => {
            materialize_nested_branch_tails(value, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(body, need_const_int, need_const_bool);
        }
        ExprKind::LetPairLens { scrutinee, body, .. } => {
            materialize_nested_branch_tails_in_lens(scrutinee, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(body, need_const_int, need_const_bool);
        }
        ExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            materialize_nested_branch_tails(cond, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(then_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(else_br, need_const_int, need_const_bool);
        }
        ExprKind::CaseSum {
            scrutinee,
            left_br,
            right_br,
            ..
        } => {
            materialize_nested_branch_tails(scrutinee, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(left_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(right_br, need_const_int, need_const_bool);
        }
        ExprKind::CaseSumLens {
            scrutinee,
            left_br,
            right_br,
            ..
        } => {
            materialize_nested_branch_tails_in_lens(scrutinee, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(left_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(right_br, need_const_int, need_const_bool);
        }
        _ => {
            materialize_nested_branch_tails(expr, need_const_int, need_const_bool);
        }
    }
}

fn materialize_nested_branch_tails(
    expr: &mut Expr,
    need_const_int: &mut Option<Span>,
    need_const_bool: &mut Option<Span>,
) {
    match &mut expr.kind {
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Bytes(_)
        | ExprKind::Var(_) => {}
        ExprKind::BinOp { lhs, rhs, .. } | ExprKind::Pair(lhs, rhs) => {
            materialize_nested_branch_tails(lhs, need_const_int, need_const_bool);
            materialize_nested_branch_tails(rhs, need_const_int, need_const_bool);
        }
        ExprKind::Assign { target, value } => {
            materialize_nested_branch_tails_in_lens(target, need_const_int, need_const_bool);
            materialize_nested_branch_tails(value, need_const_int, need_const_bool);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => {
                        materialize_nested_branch_tails(e, need_const_int, need_const_bool);
                    }
                    CallArg::Lens(u) => {
                        materialize_nested_branch_tails_in_lens(u, need_const_int, need_const_bool);
                    }
                }
            }
        }
        ExprKind::Let { value, body, .. } | ExprKind::LetPair { value, body, .. } => {
            materialize_nested_branch_tails(value, need_const_int, need_const_bool);
            materialize_nested_branch_tails(body, need_const_int, need_const_bool);
        }
        ExprKind::LetPairLens { scrutinee, body, .. } => {
            materialize_nested_branch_tails_in_lens(scrutinee, need_const_int, need_const_bool);
            materialize_nested_branch_tails(body, need_const_int, need_const_bool);
        }
        ExprKind::Inl { val, .. } | ExprKind::Inr { val, .. } | ExprKind::PromoteShared(val) => {
            materialize_nested_branch_tails(val, need_const_int, need_const_bool);
        }
        ExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            materialize_nested_branch_tails(cond, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(then_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(else_br, need_const_int, need_const_bool);
        }
        ExprKind::CaseSum {
            scrutinee,
            left_br,
            right_br,
            ..
        } => {
            materialize_nested_branch_tails(scrutinee, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(left_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(right_br, need_const_int, need_const_bool);
        }
        ExprKind::CaseSumLens {
            scrutinee,
            left_br,
            right_br,
            ..
        } => {
            materialize_nested_branch_tails_in_lens(scrutinee, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(left_br, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(right_br, need_const_int, need_const_bool);
        }
        ExprKind::Closure { body, .. } => {
            materialize_tail_scalar_lits(body, need_const_int, need_const_bool);
        }
        ExprKind::ApplyClosure { func, arg } => {
            materialize_nested_branch_tails(func, need_const_int, need_const_bool);
            match arg.as_mut() {
                CallArg::Val(e) => {
                    materialize_nested_branch_tails(e, need_const_int, need_const_bool);
                }
                CallArg::Lens(u) => {
                    materialize_nested_branch_tails_in_lens(u, need_const_int, need_const_bool);
                }
            }
        }
    }
}

fn materialize_nested_branch_tails_in_lens(
    lens: &mut LensExpr,
    need_const_int: &mut Option<Span>,
    need_const_bool: &mut Option<Span>,
) {
    match &mut lens.kind {
        LensExprKind::Var(_) => {}
        LensExprKind::Fst(inner) | LensExprKind::Snd(inner) => {
            materialize_nested_branch_tails_in_lens(inner, need_const_int, need_const_bool);
        }
        LensExprKind::LensLit {
            get_expr, put_body, ..
        } => {
            materialize_tail_scalar_lits(get_expr, need_const_int, need_const_bool);
            materialize_tail_scalar_lits(put_body, need_const_int, need_const_bool);
        }
        LensExprKind::CallLens { args, .. } => {
            for a in args {
                match a {
                    CallArg::Val(e) => {
                        materialize_nested_branch_tails(e, need_const_int, need_const_bool);
                    }
                    CallArg::Lens(u) => {
                        materialize_nested_branch_tails_in_lens(u, need_const_int, need_const_bool);
                    }
                }
            }
        }
        LensExprKind::LetPairLens {
            scrutinee, body, ..
        } => {
            materialize_nested_branch_tails_in_lens(scrutinee, need_const_int, need_const_bool);
            materialize_nested_branch_tails_in_lens(body, need_const_int, need_const_bool);
        }
        LensExprKind::IfLens {
            cond,
            then_lens,
            else_lens,
        } => {
            materialize_nested_branch_tails(cond, need_const_int, need_const_bool);
            materialize_nested_branch_tails_in_lens(then_lens, need_const_int, need_const_bool);
            materialize_nested_branch_tails_in_lens(else_lens, need_const_int, need_const_bool);
        }
    }
}
