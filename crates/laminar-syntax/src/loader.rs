//! Multi-file `.lam` module graph (`G_mod`) loader, root-confinement validator,
//! 3-color DFS cycle detector, direct-export visibility checker, and canonical
//! `ProgramUnit` linker (`specs/005-module-imports.md` §2–§4 & `specs/015-surface-adts.md` §5.1).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};

use laminar_core::{CmpOp, Diagnostic, LinTerm, PosTerm, ProcContracts, RelAtom, Span};
use laminar_pipeline::{compile_and_verify, CompileOptions, CompiledArtifact};

use crate::adt::{
    elaborate_adts, is_builtin_base_type, is_builtin_param_type, is_reserved_builtin_type,
    make_reserved_type_name_diag, TYPE_ARITY_MISMATCH_BLIND_SPOT, UNBOUND_TYPE_PARAM_BLIND_SPOT,
    UNKNOWN_TYPE_BLIND_SPOT,
};
use crate::elaborate::{elaborate_linked_surface, ParsedSurfaceProgram};
use crate::parser::parse_surface_program;
use crate::surface::{
    SurfaceCallArg, SurfaceEnumDecl, SurfaceExpr, SurfaceExprKind, SurfaceExternProcDecl,
    SurfaceFlowBody, SurfaceFlowProcDecl, SurfaceImportDecl, SurfaceLensExpr, SurfaceLensExprKind,
    SurfaceMatchPatKind, SurfaceMatchPatPayload, SurfaceParamType, SurfaceProcParam,
    SurfaceProgram, SurfaceReactorDecl, SurfaceRetType, SurfaceScrutinee, SurfaceStructDecl,
    SurfaceTrigger, SurfaceType, SurfaceTypeKind, SurfaceVariantInit, SurfaceVariantPayload,
    TopDeclKind,
};
use crate::{
    E_ADT_TYPE_ARITY_MISMATCH, E_ADT_UNBOUND_TYPE_PARAM, E_ADT_UNKNOWN_TYPE, E_IMPORT_COLLISION,
    E_IMPORT_CYCLE, E_IMPORT_EXTERN_MISMATCH, E_IMPORT_INVALID_PATH, E_IMPORT_NOT_FOUND,
    E_IMPORT_UNKNOWN_SYMBOL,
};

const INVALID_PATH_BLIND_SPOT: &str =
    "Confines module loading to `package_root` at compile time; does not sandbox host filesystem capabilities granted via `extern proc` at runtime.";
const NOT_FOUND_BLIND_SPOT: &str =
    "Checks target `.lam` file existence under `package_root` at compile time.";
const CYCLE_BLIND_SPOT: &str =
    "Verifies module-level import acyclicity (`G_mod`), not intra-module recursive procedure termination (`Stage 4` `decreases`) or reactor port causality (`γ_N`).";
const UNKNOWN_SYMBOL_BLIND_SPOT: &str =
    "Checks top-level symbol existence and direct-definition ownership, not call-site type or flow-lens compatibility (`Stage 2`).";
const COLLISION_BLIND_SPOT: &str =
    "Enforces per-file top-level name disjointness; local `let` variables inside procedure blocks may still lexically shadow top-level procedures (`specs/004` §3.4).";
const EXTERN_MISMATCH_BLIND_SPOT: &str =
    "Verifies cross-module consistency of `extern proc` declarations within `G_mod`, not soundness of the host implementation behind the foreign symbol.";

/// Loaded UTF-8 `.lam` module text paired with its canonical `package_root`-relative `ModuleId`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedSource {
    /// Canonical `package_root`-relative POSIX module path (e.g. `"pkg/codec.lam"`).
    pub canonical_id: String,
    /// Full UTF-8 source text of the module.
    pub source: String,
}

/// Categorized failure returned by [`SourceLoader::load_module`] (`specs/005` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceLoadError {
    /// Target `.lam` file does not exist or is a directory (`E-IMPORT-NOT-FOUND`).
    NotFound(String),
    /// Target resolves outside `package_root` (e.g., via symlink escape) (`E-IMPORT-INVALID-PATH`).
    EscapesRoot(String),
    /// Target file contains invalid UTF-8 bytes or non-UTF-8 canonical path (`E-IMPORT-INVALID-PATH`).
    InvalidPathOrUtf8(String),
}

/// Abstract module loader mapping a lexically normalized `package_root`-relative POSIX
/// candidate path (`"codec.lam"`, `"pkg/math.lam"`) to its canonical `ModuleId` and UTF-8 text.
pub trait SourceLoader: fmt::Debug {
    /// Loads a `.lam` source file at `normalized_rel_path` relative to `package_root`.
    fn load_module(&self, normalized_rel_path: &str) -> Result<LoadedSource, SourceLoadError>;
}

/// Deterministic in-memory [`SourceLoader`] backed by a virtual POSIX path map.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InMemoryLoader {
    files: BTreeMap<String, String>,
}

impl InMemoryLoader {
    /// Constructs an [`InMemoryLoader`] from a map of `package_root`-relative POSIX paths.
    pub fn new(files: BTreeMap<String, String>) -> Self {
        let mut normalized = BTreeMap::new();
        for (k, v) in files {
            normalized.insert(normalize_entry_rel(&k), v);
        }
        Self { files: normalized }
    }

    /// Constructs an [`InMemoryLoader`] from `(path, source)` pairs.
    pub fn from_files<I, K, V>(iter: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: Into<String>,
        V: Into<String>,
    {
        let mut files = BTreeMap::new();
        for (k, v) in iter {
            files.insert(normalize_entry_rel(&k.into()), v.into());
        }
        Self { files }
    }

    /// Inserts or replaces a virtual `.lam` module.
    pub fn insert(&mut self, rel_path: impl Into<String>, source: impl Into<String>) {
        self.files
            .insert(normalize_entry_rel(&rel_path.into()), source.into());
    }

    /// Borrows the underlying virtual file map.
    pub fn files(&self) -> &BTreeMap<String, String> {
        &self.files
    }
}

impl SourceLoader for InMemoryLoader {
    fn load_module(&self, normalized_rel_path: &str) -> Result<LoadedSource, SourceLoadError> {
        let key = normalize_entry_rel(normalized_rel_path);
        match self.files.get(&key) {
            Some(src) => Ok(LoadedSource {
                canonical_id: key,
                source: src.clone(),
            }),
            None => Err(SourceLoadError::NotFound(format!(
                "module `{key}` does not exist in virtual package"
            ))),
        }
    }
}

/// Host filesystem [`SourceLoader`] strictly confined to a canonical `package_root`
/// directory (`specs/005-module-imports.md` §2.1–§2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FsSourceLoader {
    package_root: PathBuf,
}

impl FsSourceLoader {
    /// Creates a host filesystem loader rooted at `package_root` (canonicalized via
    /// `std::fs::canonicalize`).
    pub fn new(package_root: impl AsRef<Path>) -> Result<Self, String> {
        let raw_root = package_root.as_ref();
        let canon_root = fs::canonicalize(raw_root)
            .map_err(|e| format!("cannot canonicalize `--package-root {}`: {e}", raw_root.display()))?;
        if !canon_root.is_dir() {
            return Err(format!(
                "`--package-root {}` is not a directory",
                raw_root.display()
            ));
        }
        Ok(Self {
            package_root: canon_root,
        })
    }

    /// Resolves CLI `<entry.lam>` and optional `--package-root <dir>` (`specs/005` §2.1),
    /// returning `(FsSourceLoader, entry_rel_posix)` or an unstructured `Exit Code 2` CLI
    /// error message when `<entry.lam>` is missing, unreadable, invalid UTF-8, or outside
    /// `package_root`.
    pub fn for_entry(
        entry_path: impl AsRef<Path>,
        explicit_package_root: Option<&Path>,
    ) -> Result<(Self, String), String> {
        let raw_entry = entry_path.as_ref();
        let canon_entry = fs::canonicalize(raw_entry)
            .map_err(|e| format!("cannot read `{}`: {e}", raw_entry.display()))?;
        if canon_entry.is_dir() {
            return Err(format!(
                "input path `{}` is a directory, expected `.lam` file",
                raw_entry.display()
            ));
        }
        // Validate `<entry.lam>` is readable valid UTF-8 up front (`Exit Code 2` boundary).
        let bytes = fs::read(&canon_entry)
            .map_err(|e| format!("cannot read `{}`: {e}", raw_entry.display()))?;
        let _ = String::from_utf8(bytes).map_err(|_| {
            format!(
                "input file `{}` contains invalid UTF-8 byte sequence",
                raw_entry.display()
            )
        })?;

        let canon_root = match explicit_package_root {
            Some(dir) => {
                let c = fs::canonicalize(dir).map_err(|e| {
                    format!("cannot access `--package-root {}`: {e}", dir.display())
                })?;
                if !c.is_dir() {
                    return Err(format!(
                        "`--package-root {}` is not a directory",
                        dir.display()
                    ));
                }
                c
            }
            None => canon_entry
                .parent()
                .map(Path::to_path_buf)
                .ok_or_else(|| {
                    format!(
                        "cannot determine parent directory of `{}`",
                        raw_entry.display()
                    )
                })?,
        };

        let rel = canon_entry.strip_prefix(&canon_root).map_err(|_| {
            format!(
                "entry file `{}` lies outside `--package-root {}`",
                canon_entry.display(),
                canon_root.display()
            )
        })?;
        let entry_rel = path_to_posix_rel(rel).ok_or_else(|| {
            format!(
                "entry file path `{}` contains non-UTF-8 path components",
                raw_entry.display()
            )
        })?;

        Ok((
            Self {
                package_root: canon_root,
            },
            entry_rel,
        ))
    }

    /// Returns the canonicalized `package_root` directory on the host filesystem.
    pub fn package_root(&self) -> &Path {
        &self.package_root
    }
}

impl SourceLoader for FsSourceLoader {
    fn load_module(&self, normalized_rel_path: &str) -> Result<LoadedSource, SourceLoadError> {
        let mut cand_fs = self.package_root.clone();
        for seg in normalized_rel_path.split('/') {
            if !seg.is_empty() {
                cand_fs.push(seg);
            }
        }

        if fs::symlink_metadata(&cand_fs).is_err() {
            return Err(SourceLoadError::NotFound(format!(
                "`{normalized_rel_path}` does not exist under `package_root`"
            )));
        }

        let canon_fs = fs::canonicalize(&cand_fs).map_err(|e| {
            SourceLoadError::NotFound(format!(
                "cannot resolve `{normalized_rel_path}` under `package_root`: {e}"
            ))
        })?;

        if canon_fs.is_dir() {
            return Err(SourceLoadError::NotFound(format!(
                "`{normalized_rel_path}` resolves to a directory rather than a `.lam` file"
            )));
        }

        let rel_canon = canon_fs.strip_prefix(&self.package_root).map_err(|_| {
            SourceLoadError::EscapesRoot(format!(
                "target `{normalized_rel_path}` resolves outside `package_root` via symlink"
            ))
        })?;

        let canonical_id = path_to_posix_rel(rel_canon).ok_or_else(|| {
            SourceLoadError::InvalidPathOrUtf8(format!(
                "canonical path for `{normalized_rel_path}` is not valid UTF-8"
            ))
        })?;

        let bytes = fs::read(&canon_fs).map_err(|e| {
            SourceLoadError::InvalidPathOrUtf8(format!(
                "cannot read `{normalized_rel_path}`: {e}"
            ))
        })?;
        let source = String::from_utf8(bytes).map_err(|_| {
            SourceLoadError::InvalidPathOrUtf8(format!(
                "module `{normalized_rel_path}` contains invalid UTF-8 bytes"
            ))
        })?;

        Ok(LoadedSource {
            canonical_id,
            source,
        })
    }
}

fn path_to_posix_rel(rel: &Path) -> Option<String> {
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(s) => parts.push(s.to_str()?),
            Component::CurDir => {}
            _ => return None,
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

/// Deduplicates and sorts diagnostics lexicographically by
/// `(location.file, location.start_line, location.start_col, code, violation)`
/// (`specs/004-surface-and-pipeline.md` §5.2 & `specs/005-module-imports.md` §2.3).
pub fn sort_diagnostics(diags: &mut Vec<Diagnostic>) {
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

/// Emits Stage-1 diagnostics when `elaborate_surface_program` is invoked directly
/// on a `SurfaceProgram` with unresolved `ImportDecl`s without a [`SourceLoader`].
pub(crate) fn reject_unloaded_imports(imports: &[SurfaceImportDecl]) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for imp in imports {
        let importer_id = normalize_single_file_id(&imp.path_span.file);
        match validate_and_resolve_import_path(&importer_id, &imp.path, &imp.path_span) {
            Err(d) => diags.push(*d),
            Ok(cand_id) => {
                if cand_id == importer_id {
                    let chain = [importer_id.clone(), cand_id.clone()];
                    diags.push(make_cycle_diagnostic(
                        &imp.path_span,
                        &importer_id,
                        &cand_id,
                        &chain,
                    ));
                } else {
                    diags.push(make_not_found_diagnostic(
                        &imp.path_span,
                        &imp.path,
                        &cand_id,
                    ));
                }
            }
        }
    }
    sort_diagnostics(&mut diags);
    diags
}

/// Normalizes a single-file caller's `file` label into a virtual `package_root`-relative
/// `ModuleId` (`specs/005` §2.3: `/srv/app/escape.lam` without `--package-root` -> `escape.lam`).
pub(crate) fn normalize_single_file_id(file: &str) -> String {
    let norm = file.replace('\\', "/");
    if norm.starts_with('/') || norm.contains("..") || (norm.len() >= 2 && norm.as_bytes()[1] == b':')
    {
        norm.rsplit('/').next().unwrap_or(file).to_string()
    } else {
        normalize_entry_rel(&norm)
    }
}

fn normalize_entry_rel(raw: &str) -> String {
    let mut stack = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            let _ = stack.pop();
        } else {
            stack.push(seg);
        }
    }
    if stack.is_empty() {
        raw.trim().to_string()
    } else {
        stack.join("/")
    }
}

// ============================================================================
// Stage 1a: `ValidImportPath` Validation & 3-Color DFS `G_mod` Loader
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DfsColor {
    Gray,
    Black,
}

fn is_mod_ident(seg: &str) -> bool {
    let mut chars = seg.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
}

/// Validates syntactic `ValidImportPath` well-formedness and lexical confinement
/// relative to `dir(importer_id)` (`specs/005-module-imports.md` §2.2).
fn validate_and_resolve_import_path(
    importer_id: &str,
    raw_path: &str,
    path_span: &Span,
) -> Result<String, Box<Diagnostic>> {
    let invalid = |violation: String, repairs: Vec<String>| -> Box<Diagnostic> {
        Box::new(
            Diagnostic::new(E_IMPORT_INVALID_PATH, path_span.clone(), violation)
                .with_repairs(repairs)
                .with_blind_spot(INVALID_PATH_BLIND_SPOT),
        )
    };

    if raw_path.is_empty() {
        return Err(invalid(
            "Import path `\"\"` is empty; expected a relative POSIX `.lam` module path."
                .to_string(),
            vec!["Provide a relative `.lam` module path such as `\"codec.lam\"`".to_string()],
        ));
    }

    let bytes = raw_path.as_bytes();
    if raw_path.starts_with('/')
        || (bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':')
    {
        return Err(invalid(
            format!(
                "Import path `\"{raw_path}\"` is absolute; `.lam` imports must be relative POSIX paths confined to `package_root`."
            ),
            vec![
                "Rewrite as a relative POSIX path inside `package_root` (e.g., `\"pkg/codec.lam\"`)"
                    .to_string(),
                "pass `--package-root <dir>` on the `laminar` CLI to set the enclosing package root"
                    .to_string(),
            ],
        ));
    }

    if raw_path.contains('\\') {
        let fixed = raw_path.replace('\\', "/");
        return Err(invalid(
            format!(
                "Import path `\"{raw_path}\"` contains backslash `\\`; `.lam` imports require portable POSIX `/` separators."
            ),
            vec![format!(
                "Replace `\\` with `/` in the import path: `import \"{fixed}\" exposing (...);`"
            )],
        ));
    }

    if raw_path.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(invalid(
            format!(
                "Import path `\"{raw_path}\"` contains whitespace or control characters."
            ),
            vec![
                "Rename the module path so every directory and filename stem matches `[A-Za-z][A-Za-z0-9_-]*`".to_string(),
            ],
        ));
    }

    let segs: Vec<&str> = raw_path.split('/').collect();
    if segs.iter().any(|s| s.is_empty()) {
        return Err(invalid(
            format!(
                "Import path `\"{raw_path}\"` contains empty path segments (`//` or trailing `/`)."
            ),
            vec!["Remove redundant `/` separators so the path ends with `<module>.lam`".to_string()],
        ));
    }

    let last_seg = *segs.last().expect("non-empty");
    let Some(stem) = last_seg.strip_suffix(".lam") else {
        return Err(invalid(
            format!(
                "Import path `\"{raw_path}\"` must end with the `.lam` file extension."
            ),
            vec![format!(
                "Append `.lam` to the target module path (e.g., `\"{raw_path}.lam\"`)"
            )],
        ));
    };

    if !is_mod_ident(stem) {
        return Err(invalid(
            format!(
                "Module filename stem `{stem}` in `\"{raw_path}\"` is invalid; module identifiers must match `[A-Za-z][A-Za-z0-9_-]*`."
            ),
            vec![
                "Start module stems with an ASCII letter `[A-Za-z]` followed only by `[A-Za-z0-9_-]`"
                    .to_string(),
            ],
        ));
    }

    for &dir_seg in &segs[..segs.len() - 1] {
        if dir_seg != "." && dir_seg != ".." && !is_mod_ident(dir_seg) {
            return Err(invalid(
                format!(
                    "Directory segment `{dir_seg}` in import path `\"{raw_path}\"` is invalid; segments must be `.`, `..`, or `[A-Za-z][A-Za-z0-9_-]*`."
                ),
                vec![
                    "Use only `.`, `..`, or `[A-Za-z][A-Za-z0-9_-]*` directory names in `.lam` import paths".to_string(),
                ],
            ));
        }
    }

    // Lexical confinement against `package_root`:
    let importer_segs: Vec<&str> = importer_id.split('/').collect();
    let mut comp_stack: Vec<&str> = if importer_segs.len() > 1 {
        importer_segs[..importer_segs.len() - 1].to_vec()
    } else {
        Vec::new()
    };

    for seg in segs {
        match seg {
            "." => {}
            ".." => {
                if comp_stack.pop().is_none() {
                    return Err(invalid(
                        format!(
                            "Import path `\"{raw_path}\"` resolved from `{importer_id}` escapes above `package_root`. All imported `.lam` modules must reside strictly inside `package_root`."
                        ),
                        vec![
                            "Move the target module inside `package_root` and update the relative POSIX import path".to_string(),
                            "pass `--package-root <ancestor_dir>` on the `laminar` CLI if both directories belong to the same multi-directory package".to_string(),
                        ],
                    ));
                }
            }
            other => comp_stack.push(other),
        }
    }

    Ok(comp_stack.join("/"))
}

fn make_not_found_diagnostic(path_span: &Span, raw_path: &str, resolved_id: &str) -> Diagnostic {
    Diagnostic::new(
        E_IMPORT_NOT_FOUND,
        path_span.clone(),
        format!(
            "Imported module `\"{raw_path}\"` (resolved to `{resolved_id}` under `package_root`) was not found."
        ),
    )
    .with_repairs([
        format!("Create `{resolved_id}` inside `package_root` or fix the relative path `\"{raw_path}\"`"),
        "verify `--package-root <dir>` points to the root directory of the package".to_string(),
    ])
    .with_blind_spot(NOT_FOUND_BLIND_SPOT)
}

fn make_cycle_diagnostic(
    path_span: &Span,
    from_mod: &str,
    target_mod: &str,
    chain: &[String],
) -> Diagnostic {
    let chain_str = chain.join(" -> ");
    Diagnostic::new(
        E_IMPORT_CYCLE,
        path_span.clone(),
        format!(
            "Cyclic module import detected: `{chain_str}` (`\"{target_mod}\"` is currently active on the import stack). Laminar package graphs must form a strict DAG (`G_mod`)."
        ),
    )
    .with_repairs([
        format!("Remove `import \"{target_mod}\" exposing (...);` from `{from_mod}`"),
        format!(
            "extract shared `struct`, `enum`, `proc`, or `reactor` declarations required by both `{from_mod}` and `{target_mod}` into a leaf module (e.g. `common.lam`) imported by both files"
        ),
    ])
    .with_blind_spot(CYCLE_BLIND_SPOT)
}

struct GraphLoader<'a> {
    loader: &'a dyn SourceLoader,
    color: BTreeMap<String, DfsColor>,
    /// Memoizes `cand_rel_path -> canonical_id` so diamond imports never re-read from `loader`.
    cand_to_canon: BTreeMap<String, String>,
    surfaces: BTreeMap<String, SurfaceProgram>,
    /// Resolved target `canonical_id` for `(importer_id, import_index)`.
    resolved_edges: BTreeMap<(String, usize), String>,
    dfs_stack: Vec<String>,
    topo_order: Vec<String>,
    diags: Vec<Diagnostic>,
}

impl<'a> GraphLoader<'a> {
    fn new(loader: &'a dyn SourceLoader) -> Self {
        Self {
            loader,
            color: BTreeMap::new(),
            cand_to_canon: BTreeMap::new(),
            surfaces: BTreeMap::new(),
            resolved_edges: BTreeMap::new(),
            dfs_stack: Vec::new(),
            topo_order: Vec::new(),
            diags: Vec::new(),
        }
    }

    fn visit(&mut self, module_id: String, source: String) {
        self.color.insert(module_id.clone(), DfsColor::Gray);

        let surface = match parse_surface_program(&module_id, &source) {
            Ok(s) => s,
            Err(mut parse_diags) => {
                self.diags.append(&mut parse_diags);
                self.color.insert(module_id, DfsColor::Black);
                return;
            }
        };

        let imports = surface.imports.clone();
        self.surfaces.insert(module_id.clone(), surface);

        for (imp_idx, imp) in imports.iter().enumerate() {
            let cand_id =
                match validate_and_resolve_import_path(&module_id, &imp.path, &imp.path_span) {
                    Ok(c) => c,
                    Err(d) => {
                        self.diags.push(*d);
                        continue;
                    }
                };

            let pre_known_canon = if self.color.contains_key(&cand_id) {
                Some(cand_id.clone())
            } else {
                self.cand_to_canon.get(&cand_id).cloned()
            };

            let (target_id, opt_fresh_source) = match pre_known_canon {
                Some(canon) => (canon, None),
                None => match self.loader.load_module(&cand_id) {
                    Ok(loaded) => {
                        self.cand_to_canon
                            .insert(cand_id.clone(), loaded.canonical_id.clone());
                        (loaded.canonical_id, Some(loaded.source))
                    }
                    Err(SourceLoadError::NotFound(_)) => {
                        self.diags
                            .push(make_not_found_diagnostic(&imp.path_span, &imp.path, &cand_id));
                        continue;
                    }
                    Err(SourceLoadError::EscapesRoot(_)) => {
                        self.diags.push(
                            Diagnostic::new(
                                E_IMPORT_INVALID_PATH,
                                imp.path_span.clone(),
                                format!(
                                    "Import path `\"{}\"` resolved from `{module_id}` escapes outside `package_root` via symbolic link.",
                                    imp.path
                                ),
                            )
                            .with_repairs([
                                "Replace the escaping symlink with a `.lam` file inside `package_root`".to_string(),
                                "pass `--package-root <ancestor_dir>` on the `laminar` CLI if both directories belong to the same package".to_string(),
                            ])
                            .with_blind_spot(INVALID_PATH_BLIND_SPOT),
                        );
                        continue;
                    }
                    Err(SourceLoadError::InvalidPathOrUtf8(detail)) => {
                        self.diags.push(
                            Diagnostic::new(
                                E_IMPORT_INVALID_PATH,
                                imp.path_span.clone(),
                                format!(
                                    "Imported module `\"{}\"` could not be loaded as valid UTF-8 inside `package_root` ({detail}).",
                                    imp.path
                                ),
                            )
                            .with_repair(format!(
                                "Ensure `{cand_id}` is a valid UTF-8 `.lam` file inside `package_root`"
                            ))
                            .with_blind_spot(INVALID_PATH_BLIND_SPOT),
                        );
                        continue;
                    }
                },
            };

            self.resolved_edges
                .insert((module_id.clone(), imp_idx), target_id.clone());

            match self.color.get(&target_id).copied() {
                None => {
                    let target_src = match opt_fresh_source {
                        Some(s) => s,
                        None => match self.loader.load_module(&target_id) {
                            Ok(l) => l.source,
                            Err(_) => continue,
                        },
                    };
                    self.dfs_stack.push(module_id.clone());
                    self.visit(target_id, target_src);
                    let _ = self.dfs_stack.pop();
                }
                Some(DfsColor::Gray) => {
                    let chain = self.extract_cycle_chain(&target_id, &module_id);
                    self.diags.push(make_cycle_diagnostic(
                        &imp.path_span,
                        &module_id,
                        &target_id,
                        &chain,
                    ));
                }
                Some(DfsColor::Black) => {}
            }
        }

        self.color.insert(module_id.clone(), DfsColor::Black);
        self.topo_order.push(module_id);
    }

    fn extract_cycle_chain(&self, target: &str, current: &str) -> Vec<String> {
        if current == target {
            return vec![target.to_string(), target.to_string()];
        }
        if let Some(pos) = self.dfs_stack.iter().position(|m| m == target) {
            let mut chain: Vec<String> = self.dfs_stack[pos..].to_vec();
            chain.push(current.to_string());
            chain.push(target.to_string());
            chain
        } else {
            vec![target.to_string(), current.to_string(), target.to_string()]
        }
    }
}

// ============================================================================
// Stage 1b: Visibility, Per-File Namespace, Mangling, and `ProgramUnit` Linker
// ============================================================================

#[derive(Clone, Debug)]
struct ExportDef {
    kind: TopDeclKind,
    origin_module: String,
    canonical_name: String,
}

#[derive(Clone, Debug)]
struct TopBinding {
    kind: TopDeclKind,
    origin_module: String,
    imported_from: Option<String>,
    canonical_name: String,
    bind_span: Span,
}

/// Computes `slug(stem)` per `specs/005-module-imports.md` §4.3:
/// `[A-Za-z0-9] -> c`, `'_' -> "_u"`, `'/' -> "_s"`, `'-' -> "_d"`.
pub fn mangle_module_stem_slug(stem: &str) -> String {
    let mut out = String::with_capacity(stem.len() + 4);
    for ch in stem.chars() {
        match ch {
            c if c.is_ascii_alphanumeric() => out.push(c),
            '_' => out.push_str("_u"),
            '/' => out.push_str("_s"),
            '-' => out.push_str("_d"),
            other => {
                let _ = fmt::Write::write_fmt(&mut out, format_args!("_x{:02x}", other as u32));
            }
        }
    }
    out
}

fn canonical_symbol_name(
    module_id: &str,
    entry_id: &str,
    kind: TopDeclKind,
    local_name: &str,
    v0_reserved: &BTreeSet<String>,
) -> String {
    if kind == TopDeclKind::ExternProc || module_id == entry_id {
        return local_name.to_string();
    }
    let stem = module_id.strip_suffix(".lam").unwrap_or(module_id);
    let slug = mangle_module_stem_slug(stem);
    let base = format!("{slug}__{local_name}");
    if !v0_reserved.contains(&base) {
        return base;
    }
    let mut n = 0usize;
    loop {
        let cand = format!("{slug}_{n}__{local_name}");
        if !v0_reserved.contains(&cand) {
            return cand;
        }
        n += 1;
    }
}

/// Computes the relative POSIX path from `dir(from_mod)` to `target_mod` for repair suggestions.
fn relative_posix_path(from_mod: &str, target_mod: &str) -> String {
    let from_segs: Vec<&str> = from_mod.split('/').collect();
    let from_dir = &from_segs[..from_segs.len().saturating_sub(1)];
    let target_segs: Vec<&str> = target_mod.split('/').collect();
    let target_dir = &target_segs[..target_segs.len().saturating_sub(1)];
    let target_file = *target_segs.last().expect("non-empty");

    let mut common = 0usize;
    while common < from_dir.len()
        && common < target_dir.len()
        && from_dir[common] == target_dir[common]
    {
        common += 1;
    }

    let mut rel_parts: Vec<&str> = vec![".."; from_dir.len() - common];
    for &seg in &target_dir[common..] {
        rel_parts.push(seg);
    }
    rel_parts.push(target_file);
    rel_parts.join("/")
}

fn kind_label(kind: TopDeclKind) -> &'static str {
    match kind {
        TopDeclKind::Struct => "struct",
        TopDeclKind::Enum => "enum",
        TopDeclKind::ExternProc => "extern proc",
        TopDeclKind::Proc => "proc",
        TopDeclKind::Reactor => "reactor",
    }
}

/// Loads `entry_rel` and its transitive `G_mod` DAG from `loader`, validates
/// visibility/collisions/extern α-equivalence, rewrites symbols to canonical
/// mangled names, runs Stage-1c ADT elaboration, and elaborates into [`ParsedSurfaceProgram`].
pub fn load_and_elaborate_package(
    entry_rel: &str,
    loader: &dyn SourceLoader,
    explicit_reactor: Option<&str>,
) -> Result<ParsedSurfaceProgram, Vec<Diagnostic>> {
    let norm_entry = normalize_entry_rel(entry_rel);
    let loaded_entry = loader.load_module(&norm_entry).map_err(|err| {
        let msg = match err {
            SourceLoadError::NotFound(m)
            | SourceLoadError::EscapesRoot(m)
            | SourceLoadError::InvalidPathOrUtf8(m) => m,
        };
        vec![Diagnostic::new(
            E_IMPORT_NOT_FOUND,
            Span::synthetic(norm_entry.clone()),
            format!("Cannot load entry module `{norm_entry}`: {msg}."),
        )
        .with_repair(format!(
            "Verify `{norm_entry}` exists inside `package_root` and contains valid UTF-8"
        ))]
    })?;

    let v0_id = loaded_entry.canonical_id.clone();
    let mut graph = GraphLoader::new(loader);
    graph
        .cand_to_canon
        .insert(norm_entry, loaded_entry.canonical_id.clone());
    graph.visit(loaded_entry.canonical_id, loaded_entry.source);

    if !graph.diags.is_empty() {
        sort_diagnostics(&mut graph.diags);
        return Err(graph.diags);
    }

    let topo_order = graph.topo_order;
    let is_multifile = topo_order.len() >= 2;

    // Collect `v_0`'s reserved unmangled top-level names so non-root mangling cannot collide.
    let mut v0_reserved = BTreeSet::new();
    if let Some(v0_surf) = graph.surfaces.get(&v0_id) {
        for td in &v0_surf.top_decls {
            v0_reserved.insert(td.name.clone());
            v0_reserved.insert(format!("{}_get", td.name));
            v0_reserved.insert(format!("{}_put", td.name));
        }
    }

    // First pass over `topo_order`: compute `Exports(v)` for every module `v`.
    let mut exports_by_mod: BTreeMap<String, BTreeMap<String, ExportDef>> = BTreeMap::new();
    for mod_id in &topo_order {
        let surf = graph.surfaces.get(mod_id).expect("parsed in topo_order");
        let mut mod_exports = BTreeMap::new();
        for td in &surf.top_decls {
            let canon =
                canonical_symbol_name(mod_id, &v0_id, td.kind, &td.name, &v0_reserved);
            mod_exports
                .entry(td.name.clone())
                .or_insert(ExportDef {
                    kind: td.kind,
                    origin_module: mod_id.clone(),
                    canonical_name: canon,
                });
        }
        exports_by_mod.insert(mod_id.clone(), mod_exports);
    }

    // Second pass in topological order: build `Env_top(u)`, check `E-IMPORT-UNKNOWN-SYMBOL`
    // and `E-IMPORT-COLLISION`.
    let mut env_top_by_mod: BTreeMap<String, BTreeMap<String, TopBinding>> = BTreeMap::new();
    let mut vis_diags = Vec::new();

    for mod_id in &topo_order {
        let surf = graph.surfaces.get(mod_id).expect("parsed");
        let mut env_u: BTreeMap<String, TopBinding> = BTreeMap::new();

        for (imp_idx, imp) in surf.imports.iter().enumerate() {
            let Some(target_id) = graph
                .resolved_edges
                .get(&(mod_id.clone(), imp_idx))
                .cloned()
            else {
                continue;
            };
            let target_exports = exports_by_mod.get(&target_id).expect("topological order");
            let target_env = env_top_by_mod.get(&target_id).expect("topological order");

            for item in &imp.exposing {
                let Some(exp_def) = target_exports.get(&item.name) else {
                    // Check whether `target_id` imported `item.name` transitively from `w`:
                    if let Some(trans_bind) = target_env.get(&item.name) {
                        let origin_w = &trans_bind.origin_module;
                        let rel_w = relative_posix_path(mod_id, origin_w);
                        let second_repair =
                            if matches!(trans_bind.kind, TopDeclKind::Struct | TopDeclKind::Enum) {
                                format!(
                                    "define a local wrapper type in `{target_id}` if `{target_id}` intends to expose its own abstraction"
                                )
                            } else {
                                format!(
                                    "define an explicit wrapper `proc` in `{target_id}` if `{target_id}` intends to expose that operation"
                                )
                            };
                        vis_diags.push(
                            Diagnostic::new(
                                E_IMPORT_UNKNOWN_SYMBOL,
                                item.span.clone(),
                                format!(
                                    "Symbol `{}` is not defined in `{target_id}`'s own top-level declarations (`{target_id}` imports `{}` from `{origin_w}`, and `.lam` modules do not implicitly re-export imports).",
                                    item.name, item.name
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Import `{0}` directly from its defining module: `import \"{rel_w}\" exposing ({0});`",
                                    item.name
                                ),
                                second_repair,
                            ])
                            .with_blind_spot(UNKNOWN_SYMBOL_BLIND_SPOT),
                        );
                    } else {
                        let avail: Vec<String> = target_exports
                            .keys()
                            .map(|k| format!("`{k}`"))
                            .collect();
                        if avail.is_empty() {
                            vis_diags.push(
                                Diagnostic::new(
                                    E_IMPORT_UNKNOWN_SYMBOL,
                                    item.span.clone(),
                                    format!(
                                        "Module `{target_id}` declares no top-level `struct`, `enum`, `proc`, `extern proc`, or `reactor` named `{}` (`{target_id}` has no top-level declarations).",
                                        item.name
                                    ),
                                )
                                .with_repair(format!(
                                    "Declare `struct {}`, `enum {}`, `proc {}(...)`, or `reactor {}` in `{target_id}`, or remove `{}` from `exposing (...)`",
                                    item.name, item.name, item.name, item.name, item.name
                                ))
                                .with_blind_spot(UNKNOWN_SYMBOL_BLIND_SPOT),
                            );
                        } else {
                            let avail_joined = avail.join(", ");
                            vis_diags.push(
                                Diagnostic::new(
                                    E_IMPORT_UNKNOWN_SYMBOL,
                                    item.span.clone(),
                                    format!(
                                        "Module `{target_id}` declares no top-level `struct`, `enum`, `proc`, `extern proc`, or `reactor` named `{}` (available in `{target_id}`: {avail_joined}).",
                                        item.name
                                    ),
                                )
                                .with_repairs([
                                    format!(
                                        "Replace `{}` in `exposing (...)` with an existing declaration from `{target_id}` ({avail_joined})",
                                        item.name
                                    ),
                                    format!(
                                        "declare `struct {}`, `enum {}`, or `proc {}(...)` in `{target_id}`",
                                        item.name, item.name, item.name
                                    ),
                                ])
                                .with_blind_spot(UNKNOWN_SYMBOL_BLIND_SPOT),
                            );
                        }
                    }
                    continue;
                };

                if let Some(prev) = env_u.get(&item.name) {
                    let prev_src = prev
                        .imported_from
                        .as_deref()
                        .unwrap_or(mod_id.as_str());
                    vis_diags.push(
                        Diagnostic::new(
                            E_IMPORT_COLLISION,
                            item.span.clone(),
                            format!(
                                "Imported symbol `{}` collides with `{}` already bound at `{}` (from `{prev_src}`). Every `.lam` file enforces a single disjoint top-level namespace.",
                                item.name, item.name, prev.bind_span
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Remove the duplicate `{}` entry from `import \"{}\" exposing (...);`",
                                item.name, imp.path
                            ),
                            format!(
                                "rename one of the colliding `{}` declarations in its defining module",
                                item.name
                            ),
                        ])
                        .with_blind_spot(COLLISION_BLIND_SPOT),
                    );
                    continue;
                }

                env_u.insert(
                    item.name.clone(),
                    TopBinding {
                        kind: exp_def.kind,
                        origin_module: exp_def.origin_module.clone(),
                        imported_from: Some(target_id.clone()),
                        canonical_name: exp_def.canonical_name.clone(),
                        bind_span: item.span.clone(),
                    },
                );
            }
        }

        // Insert `u`'s own `TopDecl*` declarations into `Env_top(u)`:
        for td in &surf.top_decls {
            if let Some(prev) = env_u.get(&td.name) {
                if let Some(ref from_mod) = prev.imported_from {
                    vis_diags.push(
                        Diagnostic::new(
                            E_IMPORT_COLLISION,
                            td.name_span.clone(),
                            format!(
                                "Local declaration `{}` collides with imported symbol `{}` bound earlier at `{}` (from `{from_mod}`). Every `.lam` file enforces a single disjoint top-level namespace.",
                                td.name, td.name, prev.bind_span
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Rename local declaration `{}` to a distinct identifier",
                                td.name
                            ),
                            format!(
                                "remove `{}` from `import \"{from_mod}\" exposing (...);` if the local definition replaces it",
                                td.name
                            ),
                        ])
                        .with_blind_spot(COLLISION_BLIND_SPOT),
                    );
                } else {
                    // Local-vs-local: any collision involving `struct`/`enum`, or cross-kind
                    // homonyms (`Reactor` vs `Proc`/`ExternProc`), fails with `E-IMPORT-COLLISION`,
                    // while duplicate `proc`s or duplicate `reactor`s pass through to Stage 2
                    // (`specs/005` §4.2 & `specs/015` §5.1).
                    let involves_adt = matches!(prev.kind, TopDeclKind::Struct | TopDeclKind::Enum)
                        || matches!(td.kind, TopDeclKind::Struct | TopDeclKind::Enum);
                    let prev_is_reactor = prev.kind == TopDeclKind::Reactor;
                    let new_is_reactor = td.kind == TopDeclKind::Reactor;
                    if involves_adt || prev_is_reactor != new_is_reactor {
                        vis_diags.push(
                            Diagnostic::new(
                                E_IMPORT_COLLISION,
                                td.name_span.clone(),
                                format!(
                                    "Local `{}` declaration `{}` collides with top-level `{}` `{}` declared earlier at `{}`. All top-level declarations share a single per-file namespace.",
                                    kind_label(td.kind),
                                    td.name,
                                    kind_label(prev.kind),
                                    td.name,
                                    prev.bind_span
                                ),
                            )
                            .with_repair(format!(
                                "Rename one of the `{}` declarations so top-level names are unique",
                                td.name
                            ))
                            .with_blind_spot(COLLISION_BLIND_SPOT),
                        );
                    }
                }
                continue;
            }

            let canon =
                canonical_symbol_name(mod_id, &v0_id, td.kind, &td.name, &v0_reserved);
            env_u.insert(
                td.name.clone(),
                TopBinding {
                    kind: td.kind,
                    origin_module: mod_id.clone(),
                    imported_from: None,
                    canonical_name: canon,
                    bind_span: td.name_span.clone(),
                },
            );
        }

        env_top_by_mod.insert(mod_id.clone(), env_u);
    }

    if !vis_diags.is_empty() {
        sort_diagnostics(&mut vis_diags);
        return Err(vis_diags);
    }

    // Third pass in topological order:
    // 1. Canonicalize `struct`/`enum` definitions and resolve all `SurfaceType`s per module
    // 2. Validate `extern proc` positional α-equivalence across modules (`E-IMPORT-EXTERN-MISMATCH`)
    // 3. Modularly resolve & rewrite all calls / lens calls / ADTs / child reactors inside each module `u`
    // 4. Assemble unified `SurfaceProgram`
    let mut seen_externs: BTreeMap<String, (String, SurfaceExternProcDecl, ProcContracts)> =
        BTreeMap::new();
    let mut merged_structs: Vec<SurfaceStructDecl> = Vec::new();
    let mut merged_enums: Vec<SurfaceEnumDecl> = Vec::new();
    let mut merged_externs: Vec<SurfaceExternProcDecl> = Vec::new();
    let mut merged_procs: Vec<SurfaceFlowProcDecl> = Vec::new();
    let mut merged_contracts: BTreeMap<String, ProcContracts> = BTreeMap::new();
    let mut merged_reactors: Vec<SurfaceReactorDecl> = Vec::new();
    let mut merged_synth_asserts: BTreeMap<String, SurfaceExternProcDecl> = BTreeMap::new();
    let mut link_diags: Vec<Diagnostic> = Vec::new();

    for mod_id in &topo_order {
        let mut surf = graph.surfaces.remove(mod_id).expect("present");
        let env_u = env_top_by_mod.get(mod_id).expect("present");

        let synth_names: BTreeSet<String> = surf
            .synthesized_asserts
            .iter()
            .map(|e| e.name.clone())
            .collect();

        // Check reserved built-in type names on `struct` and `enum` definitions first:
        for s in &surf.structs {
            if is_reserved_builtin_type(&s.display_name) {
                link_diags.push(make_reserved_type_name_diag(
                    &s.display_name,
                    "struct",
                    &s.name_span,
                ));
            }
        }
        for e in &surf.enums {
            if is_reserved_builtin_type(&e.display_name) {
                link_diags.push(make_reserved_type_name_diag(
                    &e.display_name,
                    "enum",
                    &e.name_span,
                ));
            }
        }

        let mut resolver = ModuleResolver {
            mod_id,
            env_u,
            synth_names: &synth_names,
            exports_by_mod: &exports_by_mod,
            active_type_params: BTreeSet::new(),
            active_adt_owner: None,
            diags: &mut link_diags,
        };

        // Resolve & canonicalize `u`'s `struct` declarations:
        for mut s_decl in surf.structs {
            let canon_name = env_u
                .get(&s_decl.name)
                .map(|b| b.canonical_name.clone())
                .unwrap_or_else(|| {
                    canonical_symbol_name(
                        mod_id,
                        &v0_id,
                        TopDeclKind::Struct,
                        &s_decl.name,
                        &v0_reserved,
                    )
                });
            s_decl.name = canon_name;
            resolver.set_adt_type_params("struct", &s_decl.display_name, &s_decl.type_params);
            for f in &mut s_decl.fields {
                resolver.resolve_type(&mut f.ty);
            }
            resolver.clear_adt_type_params();
            merged_structs.push(s_decl);
        }

        // Resolve & canonicalize `u`'s `enum` declarations:
        for mut e_decl in surf.enums {
            let canon_name = env_u
                .get(&e_decl.name)
                .map(|b| b.canonical_name.clone())
                .unwrap_or_else(|| {
                    canonical_symbol_name(
                        mod_id,
                        &v0_id,
                        TopDeclKind::Enum,
                        &e_decl.name,
                        &v0_reserved,
                    )
                });
            e_decl.name = canon_name;
            resolver.set_adt_type_params("enum", &e_decl.display_name, &e_decl.type_params);
            for v in &mut e_decl.variants {
                match &mut v.payload {
                    SurfaceVariantPayload::Unit => {}
                    SurfaceVariantPayload::Tuple(tys) => {
                        for ty in tys {
                            resolver.resolve_type(ty);
                        }
                    }
                    SurfaceVariantPayload::Struct(fields) => {
                        for f in fields {
                            resolver.resolve_type(&mut f.ty);
                        }
                    }
                }
            }
            resolver.clear_adt_type_params();
            merged_enums.push(e_decl);
        }

        // Resolve `extern proc` types BEFORE checking α-equivalence (`specs/015` §5.1 item 4):
        for mut ext in surf.externs {
            for p in &mut ext.params {
                resolver.resolve_param_type(&mut p.ty);
            }
            resolver.resolve_ret_type(&mut ext.ret);

            let ext_contracts = surf
                .proc_contracts
                .remove(&ext.name)
                .unwrap_or_default();

            if let Some((first_mod, first_ext, first_contracts)) = seen_externs.get(&ext.name) {
                if first_mod == mod_id {
                    merged_externs.push(ext);
                    continue;
                }
                if let Some(mismatch_reason) = check_extern_alpha_mismatch(
                    first_ext,
                    first_contracts,
                    &ext,
                    &ext_contracts,
                ) {
                    let rel_first = relative_posix_path(mod_id, first_mod);
                    resolver.diags.push(
                        Diagnostic::new(
                            E_IMPORT_EXTERN_MISMATCH,
                            ext.span.clone(),
                            format!(
                                "External declaration `extern proc {}` in `{mod_id}` conflicts with `extern proc {}` in `{}`: {mismatch_reason}.",
                                ext.name, ext.name, first_ext.span
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Import `{0}` from a single shared header module (`import \"{rel_first}\" exposing ({0});`) instead of redeclaring it",
                                ext.name
                            ),
                            format!(
                                "align both `extern proc {}` declarations to identical parameter/return types and `requires`/`ensures` contracts",
                                ext.name
                            ),
                        ])
                        .with_blind_spot(EXTERN_MISMATCH_BLIND_SPOT),
                    );
                }
            } else {
                if !ext_contracts.requires.is_empty()
                    || !ext_contracts.ensures.is_empty()
                    || ext_contracts.decreases.is_some()
                {
                    merged_contracts.insert(ext.name.clone(), ext_contracts.clone());
                }
                seen_externs.insert(
                    ext.name.clone(),
                    (mod_id.clone(), ext.clone(), ext_contracts),
                );
                merged_externs.push(ext);
            }
        }

        for sa in surf.synthesized_asserts {
            merged_synth_asserts.entry(sa.name.clone()).or_insert(sa);
        }

        // Resolve and mangle `u`'s `proc` declarations:
        for mut proc_decl in surf.procs {
            let old_name = proc_decl.name.clone();
            let canon_name = env_u
                .get(&old_name)
                .map(|b| b.canonical_name.clone())
                .unwrap_or_else(|| {
                    canonical_symbol_name(
                        mod_id,
                        &v0_id,
                        TopDeclKind::Proc,
                        &old_name,
                        &v0_reserved,
                    )
                });
            proc_decl.name = canon_name.clone();

            for p in &mut proc_decl.params {
                resolver.resolve_param_type(&mut p.ty);
            }
            resolver.resolve_ret_type(&mut proc_decl.ret);

            if let Some(c) = surf.proc_contracts.remove(&old_name) {
                merged_contracts.insert(canon_name, c);
            }

            let mut locals: BTreeSet<String> =
                proc_decl.params.iter().map(|p| p.name.clone()).collect();
            match &mut proc_decl.body {
                SurfaceFlowBody::Plain(expr) => {
                    resolver.resolve_expr(expr, &mut locals, false);
                }
                SurfaceFlowBody::Lens(lens) => {
                    resolver.resolve_lens(lens, &locals, false);
                }
            }
            merged_procs.push(proc_decl);
        }

        // Resolve and mangle `u`'s `reactor` declarations:
        for mut r_decl in surf.reactors {
            let old_r_name = r_decl.name.clone();
            let canon_r_name = env_u
                .get(&old_r_name)
                .map(|b| b.canonical_name.clone())
                .unwrap_or_else(|| {
                    canonical_symbol_name(
                        mod_id,
                        &v0_id,
                        TopDeclKind::Reactor,
                        &old_r_name,
                        &v0_reserved,
                    )
                });
            r_decl.name = canon_r_name;

            if let Some(ref mut st) = r_decl.state {
                resolver.resolve_type(&mut st.ty);
                if let Some(ref mut init_e) = st.init_expr {
                    let mut empty_locals = BTreeSet::new();
                    resolver.resolve_expr(init_e, &mut empty_locals, false);
                }
            }
            for p in &mut r_decl.inputs {
                resolver.resolve_type(&mut p.ty);
            }
            for p in &mut r_decl.outputs {
                resolver.resolve_type(&mut p.ty);
            }
            for a in &mut r_decl.actions {
                resolver.resolve_type(&mut a.payload_ty);
            }

            for child in &mut r_decl.children {
                match env_u.get(&child.reactor_name) {
                    Some(b) if b.kind == TopDeclKind::Reactor => {
                        child.reactor_name = b.canonical_name.clone();
                    }
                    Some(b) => {
                        resolver.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-UNKNOWN-DEF",
                                child.span.clone(),
                                format!(
                                    "Child `{}` in reactor `{old_r_name}` (`{mod_id}`) references `{}`, which is a `{}` rather than a `reactor`.",
                                    child.instance_name,
                                    child.reactor_name,
                                    kind_label(b.kind)
                                ),
                            )
                            .with_repair(format!(
                                "Instantiate a declared or imported `reactor` type for `child {} = <Reactor>;`",
                                child.instance_name
                            )),
                        );
                    }
                    None => {
                        let repairs = suggest_missing_symbol_repairs(
                            mod_id,
                            &child.reactor_name,
                            TopDeclKind::Reactor,
                            &exports_by_mod,
                        );
                        resolver.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-UNKNOWN-DEF",
                                child.span.clone(),
                                format!(
                                    "Child `{}` in reactor `{old_r_name}` instantiates unknown reactor `{}` (not declared or imported in `{mod_id}`).",
                                    child.instance_name, child.reactor_name
                                ),
                            )
                            .with_repairs(repairs),
                        );
                    }
                }
            }

            for rxn in &mut r_decl.reactions {
                if let Some((_, ref mut ft, _)) = rxn.state_clause {
                    resolver.resolve_type(&mut ft.before);
                    resolver.resolve_type(&mut ft.after);
                }
                for (_, opt_ty) in &mut rxn.sources {
                    if let Some(ty) = opt_ty {
                        resolver.resolve_type(ty);
                    }
                }
                for eff in &mut rxn.effects {
                    resolver.resolve_type(&mut eff.payload_ty);
                }
                for act in &mut rxn.actions {
                    resolver.resolve_type(&mut act.payload_ty);
                }

                let mut rxn_locals = BTreeSet::new();
                if let Some((ref st_var, _, _)) = rxn.state_clause {
                    rxn_locals.insert(st_var.clone());
                }
                for tb in &rxn.triggers {
                    if let SurfaceTrigger::Bound {
                        var: Some(ref v), ..
                    } = tb
                    {
                        if v != "_" {
                            rxn_locals.insert(v.clone());
                        }
                    }
                }
                for (sb, _) in &rxn.sources {
                    rxn_locals.insert(sb.param_reg.clone());
                }
                resolver.resolve_expr(&mut rxn.body, &mut rxn_locals, true);
            }

            merged_reactors.push(r_decl);
        }
    }

    if !link_diags.is_empty() {
        sort_diagnostics(&mut link_diags);
        return Err(link_diags);
    }

    let declared_ext_or_proc: BTreeSet<&str> = merged_externs
        .iter()
        .map(|e| e.name.as_str())
        .chain(merged_procs.iter().map(|p| p.name.as_str()))
        .collect();
    let synthesized_asserts: Vec<SurfaceExternProcDecl> = merged_synth_asserts
        .into_iter()
        .filter(|(name, _)| !declared_ext_or_proc.contains(name.as_str()))
        .map(|(_, decl)| decl)
        .collect();

    // Build `entry_proc_map`, `entry_reactor_map`, `v0_local_procs`, and default root reactor
    // from `v_0` (`specs/005` §4.4):
    let env_v0 = env_top_by_mod.get(&v0_id).expect("v_0 in topo_order");
    let exports_v0 = exports_by_mod.get(&v0_id).expect("v_0 in topo_order");

    let mut entry_proc_map = BTreeMap::new();
    let mut entry_reactor_map = BTreeMap::new();
    for (sym, bind) in env_v0 {
        match bind.kind {
            TopDeclKind::Proc => {
                entry_proc_map.insert(sym.clone(), bind.canonical_name.clone());
            }
            TopDeclKind::Reactor => {
                entry_reactor_map.insert(sym.clone(), bind.canonical_name.clone());
            }
            TopDeclKind::ExternProc | TopDeclKind::Struct | TopDeclKind::Enum => {}
        }
    }

    let mut v0_local_procs = Vec::new();
    let mut v0_last_local_reactor: Option<String> = None;
    for p in &merged_procs {
        if exports_v0.contains_key(&p.name) {
            v0_local_procs.push(p.name.clone());
        }
    }
    for r in &merged_reactors {
        if exports_v0.contains_key(&r.name) {
            v0_last_local_reactor = Some(r.name.clone());
        }
    }

    let selected_root_reactor: Option<String> = match explicit_reactor {
        Some(req_name) => match entry_reactor_map.get(req_name) {
            Some(canon) => Some(canon.clone()),
            None => {
                return Err(vec![Diagnostic::new(
                    "E-REACTOR-UNKNOWN-DEF",
                    Span::synthetic(v0_id.clone()),
                    format!(
                        "Requested root reactor `{req_name}` is not declared or imported in `{v0_id}`."
                    ),
                )
                .with_repair(format!(
                    "Declare `reactor {req_name} {{ ... }}` in `{v0_id}` or expose it via `import \"...\" exposing ({req_name});`"
                ))]);
            }
        },
        None => v0_last_local_reactor,
    };

    let merged_surface = SurfaceProgram {
        imports: Vec::new(),
        structs: merged_structs,
        enums: merged_enums,
        externs: merged_externs,
        procs: merged_procs,
        proc_contracts: merged_contracts,
        reactors: merged_reactors,
        top_decls: Vec::new(),
        synthesized_asserts,
    };

    // Stage 1c: validate & erase all nominal `struct`/`enum` ADTs into `LoweredSurfaceProgram`.
    let lowered_surface = elaborate_adts(merged_surface, true).map_err(|mut diags| {
        sort_diagnostics(&mut diags);
        diags
    })?;

    elaborate_linked_surface(
        lowered_surface,
        selected_root_reactor.as_deref(),
        is_multifile,
        &v0_local_procs,
        v0_id,
        entry_proc_map,
        entry_reactor_map,
    )
    .map_err(|mut diags| {
        sort_diagnostics(&mut diags);
        diags
    })
}

/// Loads, links, elaborates, compiles, verifies (`Oct_≠` + reactor `invariant`
/// initiation when `opts.verify_horn == true`), and translation-validates a
/// multi-file `.lam` package rooted at `entry_rel`.
pub fn compile_package(
    entry_rel: &str,
    loader: &dyn SourceLoader,
    opts: &CompileOptions,
    explicit_reactor: Option<&str>,
) -> Result<(ParsedSurfaceProgram, CompiledArtifact), Vec<Diagnostic>> {
    let parsed = load_and_elaborate_package(entry_rel, loader, explicit_reactor)?;
    let artifact = match compile_and_verify(&parsed.unit, opts) {
        Ok(art) => art,
        Err(mut diags) => {
            if opts.verify_horn && !parsed.initiation_diagnostics.is_empty() {
                diags.extend(parsed.initiation_diagnostics);
            }
            sort_diagnostics(&mut diags);
            return Err(diags);
        }
    };
    if opts.verify_horn && !parsed.initiation_diagnostics.is_empty() {
        let mut init_diags = parsed.initiation_diagnostics;
        sort_diagnostics(&mut init_diags);
        return Err(init_diags);
    }
    Ok((parsed, artifact))
}

// ============================================================================
// Per-Module AST Lexical Resolution (`Resolve(u, Env_top(u))`)
// ============================================================================

struct ModuleResolver<'a> {
    mod_id: &'a str,
    env_u: &'a BTreeMap<String, TopBinding>,
    synth_names: &'a BTreeSet<String>,
    exports_by_mod: &'a BTreeMap<String, BTreeMap<String, ExportDef>>,
    active_type_params: BTreeSet<String>,
    active_adt_owner: Option<(String, String, Vec<String>)>,
    diags: &'a mut Vec<Diagnostic>,
}

impl<'a> ModuleResolver<'a> {
    fn set_adt_type_params(
        &mut self,
        decl_kind: &str,
        display_name: &str,
        type_params: &[(String, Span)],
    ) {
        self.active_type_params = type_params.iter().map(|(n, _)| n.clone()).collect();
        if type_params.is_empty() {
            self.active_adt_owner = None;
        } else {
            let mut unique_ordered = Vec::new();
            let mut seen = BTreeSet::new();
            for (n, _) in type_params {
                if seen.insert(n.as_str()) {
                    unique_ordered.push(n.clone());
                }
            }
            self.active_adt_owner = Some((
                decl_kind.to_string(),
                display_name.to_string(),
                unique_ordered,
            ));
        }
    }

    fn clear_adt_type_params(&mut self) {
        self.active_type_params.clear();
        self.active_adt_owner = None;
    }
    fn resolve_param_type(&mut self, pty: &mut SurfaceParamType) {
        match pty {
            SurfaceParamType::Value(t) => self.resolve_type(t),
            SurfaceParamType::Flow(ft) => {
                self.resolve_type(&mut ft.before);
                self.resolve_type(&mut ft.after);
            }
        }
    }

    fn resolve_ret_type(&mut self, rty: &mut SurfaceRetType) {
        match rty {
            SurfaceRetType::Plain(t) => self.resolve_type(t),
            SurfaceRetType::Flow(ft) => {
                self.resolve_type(&mut ft.before);
                self.resolve_type(&mut ft.after);
            }
        }
    }

    fn resolve_type(&mut self, ty: &mut SurfaceType) {
        let sp = ty.span.clone();
        match &mut ty.kind {
            SurfaceTypeKind::Unit
            | SurfaceTypeKind::Empty
            | SurfaceTypeKind::Int
            | SurfaceTypeKind::Bool => {}
            SurfaceTypeKind::Maybe(inner) | SurfaceTypeKind::Shared(inner) => {
                self.resolve_type(inner);
            }
            SurfaceTypeKind::Tensor(l, r) | SurfaceTypeKind::Sum(l, r) => {
                self.resolve_type(l);
                self.resolve_type(r);
            }
            SurfaceTypeKind::Fn { params, ret } => {
                for p in params {
                    self.resolve_param_type(p);
                }
                self.resolve_ret_type(ret);
            }
            SurfaceTypeKind::Named(name) => {
                if self.active_type_params.contains(name.as_str()) {
                    return;
                }
                if is_builtin_base_type(name) {
                    return;
                }
                if is_builtin_param_type(name) || name == "Fn" {
                    let repair = if name == "Fn" {
                        "Write explicit closure type `Fn(ArgType, RetType)`".to_string()
                    } else {
                        format!("Supply a type argument to `{name}` (e.g., `{name}(Int)` or `{name}(Buf)`)")
                    };
                    self.diags.push(
                        Diagnostic::new(
                            E_ADT_UNKNOWN_TYPE,
                            sp,
                            format!(
                                "Built-in type `{name}` requires explicit type argument(s) and cannot be used bare."
                            ),
                        )
                        .with_repair(repair)
                        .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                    );
                    return;
                }
                match self.env_u.get(name.as_str()) {
                    Some(b) if matches!(b.kind, TopDeclKind::Struct | TopDeclKind::Enum) => {
                        *name = b.canonical_name.clone();
                    }
                    Some(b) => {
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_UNKNOWN_TYPE,
                                sp,
                                format!(
                                    "`{name}` in `{}` is a `{}` declaration rather than a `struct` or `enum` type.",
                                    self.mod_id,
                                    kind_label(b.kind)
                                ),
                            )
                            .with_repair(format!(
                                "Replace `{name}` with a built-in type or a declared/imported `struct` or `enum` type"
                            ))
                            .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                        );
                    }
                    None => {
                        if let Some((owner_kind, owner_name, owner_params)) =
                            &self.active_adt_owner
                        {
                            if !is_exported_adt_in_other_module(
                                self.mod_id,
                                name,
                                self.exports_by_mod,
                            ) {
                                let in_scope = owner_params
                                    .iter()
                                    .map(|p| format!("`{p}`"))
                                    .collect::<Vec<_>>()
                                    .join(", ");
                                let existing = owner_params.join(", ");
                                self.diags.push(
                                    Diagnostic::new(
                                        E_ADT_UNBOUND_TYPE_PARAM,
                                        sp,
                                        format!(
                                            "Unbound type parameter `{name}` in `{owner_kind} {owner_name}({existing})` (in-scope type parameters: {in_scope})."
                                        ),
                                    )
                                    .with_repairs([
                                        format!(
                                            "Add `{name}` to the type parameter list `{owner_kind} {owner_name}({existing}, {name}) {{ ... }}`"
                                        ),
                                        format!("declare or import concrete type `{name}`"),
                                    ])
                                    .with_blind_spot(UNBOUND_TYPE_PARAM_BLIND_SPOT),
                                );
                                return;
                            }
                        }
                        let repairs = suggest_missing_adt_repairs(
                            self.mod_id,
                            name,
                            None,
                            self.exports_by_mod,
                        );
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_UNKNOWN_TYPE,
                                sp,
                                format!(
                                    "Unknown type `{name}` in `{}` (not a built-in resource or declared/imported `struct`/`enum`).",
                                    self.mod_id
                                ),
                            )
                            .with_repairs(repairs)
                            .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                        );
                    }
                }
            }
            SurfaceTypeKind::NamedApp { name, args } => {
                for arg in args.iter_mut() {
                    self.resolve_type(arg);
                }
                if self.active_type_params.contains(name.as_str()) {
                    let arg_count = args.len();
                    self.diags.push(
                        Diagnostic::new(
                            E_ADT_TYPE_ARITY_MISMATCH,
                            sp,
                            format!(
                                "Type parameter `{name}` has kind `*` (0 type parameters) and cannot be applied to {arg_count} type argument(s)."
                            ),
                        )
                        .with_repair(format!("Use bare type parameter `{name}` without type arguments"))
                        .with_blind_spot(TYPE_ARITY_MISMATCH_BLIND_SPOT),
                    );
                    return;
                }
                if is_builtin_param_type(name) || is_builtin_base_type(name) {
                    return;
                }
                match self.env_u.get(name.as_str()) {
                    Some(b) if matches!(b.kind, TopDeclKind::Struct | TopDeclKind::Enum) => {
                        *name = b.canonical_name.clone();
                    }
                    Some(b) => {
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_UNKNOWN_TYPE,
                                sp,
                                format!(
                                    "`{name}` in `{}` is a `{}` declaration rather than a `struct` or `enum` type.",
                                    self.mod_id,
                                    kind_label(b.kind)
                                ),
                            )
                            .with_repair(format!(
                                "Replace `{name}` with a built-in type or a declared/imported `struct` or `enum` type"
                            ))
                            .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                        );
                    }
                    None => {
                        let repairs = suggest_missing_adt_repairs(
                            self.mod_id,
                            name,
                            None,
                            self.exports_by_mod,
                        );
                        self.diags.push(
                            Diagnostic::new(
                                E_ADT_UNKNOWN_TYPE,
                                sp,
                                format!(
                                    "Unknown type `{name}` in `{}` (not a built-in resource or declared/imported `struct`/`enum`).",
                                    self.mod_id
                                ),
                            )
                            .with_repairs(repairs)
                            .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                        );
                    }
                }
            }
        }
    }

    fn resolve_adt_name(
        &mut self,
        name: &mut String,
        name_span: &Span,
        expected: TopDeclKind,
    ) {
        let role = kind_label(expected);
        match self.env_u.get(name.as_str()) {
            Some(b) if b.kind == expected => {
                *name = b.canonical_name.clone();
            }
            Some(b) => {
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_UNKNOWN_TYPE,
                        name_span.clone(),
                        format!(
                            "Expected `{role}` type `{name}` in `{}`, but `{name}` is declared as a `{}`.",
                            self.mod_id,
                            kind_label(b.kind)
                        ),
                    )
                    .with_repair(format!("Use a declared or imported `{role}` name here"))
                    .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                );
            }
            None => {
                let repairs = suggest_missing_adt_repairs(
                    self.mod_id,
                    name,
                    Some(expected),
                    self.exports_by_mod,
                );
                self.diags.push(
                    Diagnostic::new(
                        E_ADT_UNKNOWN_TYPE,
                        name_span.clone(),
                        format!(
                            "Unknown `{role}` type `{name}` in `{}` (not declared or imported).",
                            self.mod_id
                        ),
                    )
                    .with_repairs(repairs)
                    .with_blind_spot(UNKNOWN_TYPE_BLIND_SPOT),
                );
            }
        }
    }

    fn resolve_expr(
        &mut self,
        expr: &mut SurfaceExpr,
        locals: &mut BTreeSet<String>,
        in_reaction: bool,
    ) {
        let sp = expr.span.clone();
        match &mut expr.kind {
            SurfaceExprKind::Unit
            | SurfaceExprKind::Int(_)
            | SurfaceExprKind::Bool(_)
            | SurfaceExprKind::Bytes(_)
            | SurfaceExprKind::Var(_) => {}

            SurfaceExprKind::BinOp { lhs, rhs, .. } | SurfaceExprKind::Pair(lhs, rhs) => {
                self.resolve_expr(lhs, locals, in_reaction);
                self.resolve_expr(rhs, locals, in_reaction);
            }

            SurfaceExprKind::Assign { target, value } => {
                self.resolve_expr(value, locals, in_reaction);
                self.resolve_lens(target, locals, in_reaction);
            }

            SurfaceExprKind::Call { callee, args } => {
                for arg in args {
                    self.resolve_call_arg(arg, locals, in_reaction);
                }

                if in_reaction && matches!(callee.as_str(), "send" | "omit" | "set" | "schedule") {
                    return;
                }
                if self.synth_names.contains(callee.as_str()) {
                    return;
                }
                if locals.contains(callee.as_str()) {
                    return;
                }

                match self.env_u.get(callee.as_str()) {
                    Some(b) if matches!(b.kind, TopDeclKind::Proc | TopDeclKind::ExternProc) => {
                        *callee = b.canonical_name.clone();
                    }
                    Some(b) => {
                        self.diags.push(
                            Diagnostic::new(
                                "E-FLOW-TYPE-MISMATCH",
                                sp,
                                format!(
                                    "Cannot call `{callee}` in `{}`: `{callee}` is a `{}` declaration rather than a procedure.",
                                    self.mod_id,
                                    kind_label(b.kind)
                                ),
                            )
                            .with_repair(format!(
                                "Invoke a declared or imported `proc` / `extern proc` instead of `{} {callee}`",
                                kind_label(b.kind)
                            )),
                        );
                    }
                    None => {
                        let repairs = suggest_missing_symbol_repairs(
                            self.mod_id,
                            callee,
                            TopDeclKind::Proc,
                            self.exports_by_mod,
                        );
                        self.diags.push(
                            Diagnostic::new(
                                "E-FLOW-TYPE-MISMATCH",
                                sp,
                                format!(
                                    "Call to undeclared procedure `{callee}` in `{}`.",
                                    self.mod_id
                                ),
                            )
                            .with_repairs(repairs),
                        );
                    }
                }
            }

            SurfaceExprKind::Let { name, value, body } => {
                self.resolve_expr(value, locals, in_reaction);
                let inserted = name != "_" && locals.insert(name.clone());
                self.resolve_expr(body, locals, in_reaction);
                if inserted {
                    locals.remove(name);
                }
            }

            SurfaceExprKind::LetPair {
                left,
                right,
                value,
                body,
            } => {
                self.resolve_expr(value, locals, in_reaction);
                let ins_l = left != "_" && locals.insert(left.clone());
                let ins_r = right != "_" && locals.insert(right.clone());
                self.resolve_expr(body, locals, in_reaction);
                if ins_l {
                    locals.remove(left);
                }
                if ins_r {
                    locals.remove(right);
                }
            }

            SurfaceExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                self.resolve_lens(scrutinee, locals, in_reaction);
                let ins_l = left != "_" && locals.insert(left.clone());
                let ins_r = right != "_" && locals.insert(right.clone());
                self.resolve_expr(body, locals, in_reaction);
                if ins_l {
                    locals.remove(left);
                }
                if ins_r {
                    locals.remove(right);
                }
            }

            SurfaceExprKind::LetStruct {
                struct_name,
                struct_span,
                type_args,
                fields,
                scrutinee,
                body,
                ..
            } => {
                match scrutinee {
                    SurfaceScrutinee::Val(e) => self.resolve_expr(e, locals, in_reaction),
                    SurfaceScrutinee::Lens(l) => self.resolve_lens(l, locals, in_reaction),
                }
                self.resolve_adt_name(struct_name, struct_span, TopDeclKind::Struct);
                for ta in type_args {
                    self.resolve_type(ta);
                }
                let mut inserted = Vec::new();
                for fp in fields {
                    if fp.binding != "_" && locals.insert(fp.binding.clone()) {
                        inserted.push(fp.binding.clone());
                    }
                }
                self.resolve_expr(body, locals, in_reaction);
                for b in inserted {
                    locals.remove(&b);
                }
            }

            SurfaceExprKind::Inl { val, right_ty } => {
                self.resolve_type(right_ty);
                self.resolve_expr(val, locals, in_reaction);
            }

            SurfaceExprKind::Inr { left_ty, val } => {
                self.resolve_type(left_ty);
                self.resolve_expr(val, locals, in_reaction);
            }

            SurfaceExprKind::PromoteShared(val) => {
                self.resolve_expr(val, locals, in_reaction);
            }

            SurfaceExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                self.resolve_expr(cond, locals, in_reaction);
                self.resolve_expr(then_br, locals, in_reaction);
                self.resolve_expr(else_br, locals, in_reaction);
            }

            SurfaceExprKind::CaseSum {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                self.resolve_expr(scrutinee, locals, in_reaction);
                let ins_l = left_var != "_" && locals.insert(left_var.clone());
                self.resolve_expr(left_br, locals, in_reaction);
                if ins_l {
                    locals.remove(left_var);
                }
                let ins_r = right_var != "_" && locals.insert(right_var.clone());
                self.resolve_expr(right_br, locals, in_reaction);
                if ins_r {
                    locals.remove(right_var);
                }
            }

            SurfaceExprKind::CaseSumLens {
                scrutinee,
                left_var,
                left_br,
                right_var,
                right_br,
            } => {
                self.resolve_lens(scrutinee, locals, in_reaction);
                let ins_l = left_var != "_" && locals.insert(left_var.clone());
                self.resolve_expr(left_br, locals, in_reaction);
                if ins_l {
                    locals.remove(left_var);
                }
                let ins_r = right_var != "_" && locals.insert(right_var.clone());
                self.resolve_expr(right_br, locals, in_reaction);
                if ins_r {
                    locals.remove(right_var);
                }
            }

            SurfaceExprKind::Match { scrutinee, arms } => {
                match scrutinee {
                    SurfaceScrutinee::Val(e) => self.resolve_expr(e, locals, in_reaction),
                    SurfaceScrutinee::Lens(l) => self.resolve_lens(l, locals, in_reaction),
                }
                for arm in arms {
                    let mut inserted = Vec::new();
                    if let SurfaceMatchPatKind::Variant {
                        enum_name,
                        enum_span,
                        type_args,
                        payload,
                        ..
                    } = &mut arm.pat.kind
                    {
                        self.resolve_adt_name(enum_name, enum_span, TopDeclKind::Enum);
                        for ta in type_args {
                            self.resolve_type(ta);
                        }
                        match payload.as_mut() {
                            SurfaceMatchPatPayload::Unit => {}
                            SurfaceMatchPatPayload::Tuple(binds) => {
                                for (b, _) in binds {
                                    if b != "_" && locals.insert(b.clone()) {
                                        inserted.push(b.clone());
                                    }
                                }
                            }
                            SurfaceMatchPatPayload::Struct { fields, .. } => {
                                for fp in fields {
                                    if fp.binding != "_" && locals.insert(fp.binding.clone()) {
                                        inserted.push(fp.binding.clone());
                                    }
                                }
                            }
                        }
                    }
                    self.resolve_expr(&mut arm.body, locals, in_reaction);
                    for b in inserted {
                        locals.remove(&b);
                    }
                }
            }

            SurfaceExprKind::StructLit {
                name,
                name_span,
                type_args,
                fields,
            } => {
                self.resolve_adt_name(name, name_span, TopDeclKind::Struct);
                for ta in type_args {
                    self.resolve_type(ta);
                }
                for f in fields {
                    self.resolve_expr(&mut f.value, locals, in_reaction);
                }
            }

            SurfaceExprKind::EnumLit {
                enum_name,
                enum_span,
                type_args,
                payload,
                ..
            } => {
                self.resolve_adt_name(enum_name, enum_span, TopDeclKind::Enum);
                for ta in type_args {
                    self.resolve_type(ta);
                }
                match payload {
                    SurfaceVariantInit::Unit => {}
                    SurfaceVariantInit::Tuple(args) => {
                        for a in args {
                            self.resolve_expr(a, locals, in_reaction);
                        }
                    }
                    SurfaceVariantInit::Struct(fields) => {
                        for f in fields {
                            self.resolve_expr(&mut f.value, locals, in_reaction);
                        }
                    }
                }
            }

            SurfaceExprKind::FieldAccess { target, .. } => {
                self.resolve_expr(target, locals, in_reaction);
            }

            SurfaceExprKind::Closure {
                param_name,
                param_ty,
                ret_ty,
                body,
            } => {
                self.resolve_param_type(param_ty);
                self.resolve_type(ret_ty);
                let ins = locals.insert(param_name.clone());
                self.resolve_expr(body, locals, in_reaction);
                if ins {
                    locals.remove(param_name);
                }
            }

            SurfaceExprKind::ApplyClosure { func, arg } => {
                self.resolve_expr(func, locals, in_reaction);
                self.resolve_call_arg(arg, locals, in_reaction);
            }
        }
    }

    fn resolve_call_arg(
        &mut self,
        arg: &mut SurfaceCallArg,
        locals: &mut BTreeSet<String>,
        in_reaction: bool,
    ) {
        match arg {
            SurfaceCallArg::Val(e) => self.resolve_expr(e, locals, in_reaction),
            SurfaceCallArg::Lens(u) => self.resolve_lens(u, locals, in_reaction),
        }
    }

    fn resolve_lens(
        &mut self,
        lens: &mut SurfaceLensExpr,
        locals: &BTreeSet<String>,
        in_reaction: bool,
    ) {
        let sp = lens.span.clone();
        match &mut lens.kind {
            SurfaceLensExprKind::Var(_) => {}
            SurfaceLensExprKind::Fst(inner)
            | SurfaceLensExprKind::Snd(inner)
            | SurfaceLensExprKind::FieldProj { base: inner, .. } => {
                self.resolve_lens(inner, locals, in_reaction);
            }
            SurfaceLensExprKind::LensLit {
                get_expr,
                put_var,
                put_ty,
                put_body,
            } => {
                self.resolve_type(put_ty);
                let mut g_loc = locals.clone();
                self.resolve_expr(get_expr, &mut g_loc, in_reaction);
                let mut p_loc = locals.clone();
                p_loc.insert(put_var.clone());
                self.resolve_expr(put_body, &mut p_loc, in_reaction);
            }
            SurfaceLensExprKind::CallLens { callee, args } => {
                let mut a_loc = locals.clone();
                for arg in args {
                    self.resolve_call_arg(arg, &mut a_loc, in_reaction);
                }
                match self.env_u.get(callee.as_str()) {
                    Some(b) if matches!(b.kind, TopDeclKind::Proc | TopDeclKind::ExternProc) => {
                        *callee = b.canonical_name.clone();
                    }
                    _ => {
                        let repairs = suggest_missing_symbol_repairs(
                            self.mod_id,
                            callee,
                            TopDeclKind::Proc,
                            self.exports_by_mod,
                        );
                        self.diags.push(
                            Diagnostic::new(
                                "E-FLOW-TYPE-MISMATCH",
                                sp,
                                format!(
                                    "Lens call to undeclared procedure `{callee}` in `{}`.",
                                    self.mod_id
                                ),
                            )
                            .with_repairs(repairs),
                        );
                    }
                }
            }
            SurfaceLensExprKind::LetPairLens {
                left,
                right,
                scrutinee,
                body,
            } => {
                self.resolve_lens(scrutinee, locals, in_reaction);
                let mut b_loc = locals.clone();
                b_loc.insert(left.clone());
                b_loc.insert(right.clone());
                self.resolve_lens(body, &b_loc, in_reaction);
            }
            SurfaceLensExprKind::IfLens {
                cond,
                then_lens,
                else_lens,
            } => {
                let mut c_loc = locals.clone();
                self.resolve_expr(cond, &mut c_loc, in_reaction);
                self.resolve_lens(then_lens, locals, in_reaction);
                self.resolve_lens(else_lens, locals, in_reaction);
            }
        }
    }
}

fn is_exported_adt_in_other_module(
    mod_id: &str,
    sym: &str,
    exports_by_mod: &BTreeMap<String, BTreeMap<String, ExportDef>>,
) -> bool {
    exports_by_mod.iter().any(|(other_mod, exps)| {
        other_mod != mod_id
            && exps
                .get(sym)
                .is_some_and(|ed| matches!(ed.kind, TopDeclKind::Struct | TopDeclKind::Enum))
    })
}

fn suggest_missing_adt_repairs(
    mod_id: &str,
    sym: &str,
    expected: Option<TopDeclKind>,
    exports_by_mod: &BTreeMap<String, BTreeMap<String, ExportDef>>,
) -> Vec<String> {
    let mut candidate_mods = Vec::new();
    for (other_mod, exps) in exports_by_mod {
        if other_mod == mod_id {
            continue;
        }
        if let Some(ed) = exps.get(sym) {
            let matches_kind = match expected {
                Some(k) => ed.kind == k,
                None => matches!(ed.kind, TopDeclKind::Struct | TopDeclKind::Enum),
            };
            if matches_kind {
                candidate_mods.push(relative_posix_path(mod_id, other_mod));
            }
        }
    }

    let decl_hint = match expected {
        Some(TopDeclKind::Struct) => format!("declare `struct {sym} {{ ... }}` in `{mod_id}`"),
        Some(TopDeclKind::Enum) => format!("declare `enum {sym} {{ ... }}` in `{mod_id}`"),
        _ => format!("declare `struct {sym} {{ ... }}` or `enum {sym} {{ ... }}` in `{mod_id}`"),
    };

    if let Some(rel_cand) = candidate_mods.first() {
        vec![
            format!(
                "Add `import \"{rel_cand}\" exposing ({sym});` to the header of `{mod_id}`"
            ),
            decl_hint,
        ]
    } else {
        vec![
            decl_hint,
            format!("import `{sym}` from its defining module via `import \"...\" exposing ({sym});`"),
        ]
    }
}

fn suggest_missing_symbol_repairs(
    mod_id: &str,
    sym: &str,
    expected_kind: TopDeclKind,
    exports_by_mod: &BTreeMap<String, BTreeMap<String, ExportDef>>,
) -> Vec<String> {
    let mut candidate_mods = Vec::new();
    for (other_mod, exps) in exports_by_mod {
        if other_mod == mod_id {
            continue;
        }
        if let Some(ed) = exps.get(sym) {
            let matches_kind = match expected_kind {
                TopDeclKind::Reactor => ed.kind == TopDeclKind::Reactor,
                TopDeclKind::Proc | TopDeclKind::ExternProc => {
                    matches!(ed.kind, TopDeclKind::Proc | TopDeclKind::ExternProc)
                }
                TopDeclKind::Struct => ed.kind == TopDeclKind::Struct,
                TopDeclKind::Enum => ed.kind == TopDeclKind::Enum,
            };
            if matches_kind {
                candidate_mods.push(relative_posix_path(mod_id, other_mod));
            }
        }
    }

    if let Some(rel_cand) = candidate_mods.first() {
        vec![
            format!(
                "Add `import \"{rel_cand}\" exposing ({sym});` to the header of `{mod_id}`"
            ),
            match expected_kind {
                TopDeclKind::Reactor => format!("declare `reactor {sym} {{ ... }}` in `{mod_id}`"),
                TopDeclKind::Proc | TopDeclKind::ExternProc => {
                    format!("declare `extern proc {sym}(...)` or `proc {sym}(...)` in `{mod_id}`")
                }
                TopDeclKind::Struct => format!("declare `struct {sym} {{ ... }}` in `{mod_id}`"),
                TopDeclKind::Enum => format!("declare `enum {sym} {{ ... }}` in `{mod_id}`"),
            },
        ]
    } else {
        match expected_kind {
            TopDeclKind::Reactor => vec![
                format!("Declare `reactor {sym} {{ ... }}` in `{mod_id}`"),
                format!("import `{sym}` from its defining module via `import \"...\" exposing ({sym});`"),
            ],
            TopDeclKind::Proc | TopDeclKind::ExternProc => vec![
                format!("Declare `extern proc {sym}(...)` or `proc {sym}(...)` in `{mod_id}`"),
                format!("import `{sym}` from its defining module via `import \"...\" exposing ({sym});`"),
            ],
            TopDeclKind::Struct => vec![
                format!("Declare `struct {sym} {{ ... }}` in `{mod_id}`"),
                format!("import `{sym}` from its defining module via `import \"...\" exposing ({sym});`"),
            ],
            TopDeclKind::Enum => vec![
                format!("Declare `enum {sym} {{ ... }}` in `{mod_id}`"),
                format!("import `{sym}` from its defining module via `import \"...\" exposing ({sym});`"),
            ],
        }
    }
}

// ============================================================================
// Positional `extern proc` α-Equivalence (`D_1 ≡_α D_2`, `specs/005` §4.3 & `specs/015` §5.1)
// ============================================================================

fn check_extern_alpha_mismatch(
    d1: &SurfaceExternProcDecl,
    c1: &ProcContracts,
    d2: &SurfaceExternProcDecl,
    c2: &ProcContracts,
) -> Option<String> {
    if d1.params.len() != d2.params.len() {
        return Some(format!(
            "expected {} parameter(s), found {}",
            d1.params.len(),
            d2.params.len()
        ));
    }
    for (idx, (p1, p2)) in d1.params.iter().zip(d2.params.iter()).enumerate() {
        if !p1.ty.eq_ignore_span(&p2.ty) {
            return Some(format!(
                "parameter {} (`$p_{idx}`) expected type `{}`, found `{}`",
                idx + 1,
                p1.ty,
                p2.ty
            ));
        }
    }
    if !d1.ret.eq_ignore_span(&d2.ret) {
        return Some(format!(
            "expected return type `{}`, found `{}`",
            d1.ret, d2.ret
        ));
    }

    let req1 = alpha_normalize_atoms(&c1.requires, &d1.params);
    let req2 = alpha_normalize_atoms(&c2.requires, &d2.params);
    if req1 != req2 {
        return Some(format!(
            "expected `requires` contract {}, found {}",
            format_alpha_clause(&req1),
            format_alpha_clause(&req2)
        ));
    }

    let ens1 = alpha_normalize_atoms(&c1.ensures, &d1.params);
    let ens2 = alpha_normalize_atoms(&c2.ensures, &d2.params);
    if ens1 != ens2 {
        return Some(format!(
            "expected `ensures` contract {}, found {}",
            format_alpha_clause(&ens1),
            format_alpha_clause(&ens2)
        ));
    }

    None
}

fn alpha_normalize_atoms(atoms: &[RelAtom], params: &[SurfaceProcParam]) -> Vec<RelAtom> {
    let mut subst: BTreeMap<String, String> = BTreeMap::new();
    for (j, p) in params.iter().enumerate() {
        subst.insert(p.name.clone(), format!("$p_{j}"));
    }
    for (j, p) in params.iter().enumerate() {
        let post_key = format!("{}_out", p.name);
        subst.entry(post_key).or_insert_with(|| format!("post($p_{j})"));
    }

    let map_reg = |r: &str| -> String {
        subst
            .get(r)
            .cloned()
            .unwrap_or_else(|| r.to_string())
    };
    let map_pos = |pt: &PosTerm| -> PosTerm {
        match pt {
            PosTerm::Const(c) => PosTerm::Const(*c),
            PosTerm::Var(v) => PosTerm::Var(map_reg(v)),
            PosTerm::Measure { measure, reg } => PosTerm::Measure {
                measure: measure.clone(),
                reg: map_reg(reg),
            },
        }
    };
    let map_lin = |lt: &LinTerm| -> LinTerm {
        match lt {
            LinTerm::Base(p) => LinTerm::Base(map_pos(p)),
            LinTerm::VarOffset { reg, offset } => LinTerm::VarOffset {
                reg: map_reg(reg),
                offset: *offset,
            },
            LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            } => LinTerm::MeasureOffset {
                measure: measure.clone(),
                reg: map_reg(reg),
                offset: *offset,
            },
        }
    };

    atoms
        .iter()
        .map(|a| RelAtom {
            op: a.op,
            lhs: map_lin(&a.lhs),
            rhs: map_lin(&a.rhs),
        })
        .collect()
}

fn format_alpha_clause(atoms: &[RelAtom]) -> String {
    if atoms.is_empty() {
        return "`true` (0 clauses)".to_string();
    }
    let joined = atoms
        .iter()
        .map(format_infix_atom)
        .collect::<Vec<_>>()
        .join(" && ");
    format!("`{joined}`")
}

fn format_infix_atom(atom: &RelAtom) -> String {
    let op_str = match atom.op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    };
    format!(
        "{} {op_str} {}",
        format_infix_lin(&atom.lhs),
        format_infix_lin(&atom.rhs)
    )
}

fn format_infix_lin(lt: &LinTerm) -> String {
    match lt {
        LinTerm::Base(PosTerm::Const(c)) => c.to_string(),
        LinTerm::Base(PosTerm::Var(v)) => v.clone(),
        LinTerm::Base(PosTerm::Measure { measure, reg }) => format!("{measure}({reg})"),
        LinTerm::VarOffset { reg, offset } => {
            if *offset >= 0 {
                format!("{reg} + {offset}")
            } else {
                format!("{reg} - {}", offset.unsigned_abs())
            }
        }
        LinTerm::MeasureOffset {
            measure,
            reg,
            offset,
        } => {
            if *offset >= 0 {
                format!("{measure}({reg}) + {offset}")
            } else {
                format!("{measure}({reg}) - {}", offset.unsigned_abs())
            }
        }
    }
}
