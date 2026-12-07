//! Zero-backtracking `LL(1)` recursive-descent parser for `.lam`
//! (`specs/004-surface-and-pipeline.md` §3, `specs/005-module-imports.md` §1,
//! and `specs/015-surface-adts.md` §2).

use std::collections::{BTreeMap, BTreeSet};

use laminar_core::{CmpOp, Diagnostic, LinTerm, PosTerm, ProcContracts, RelAtom, Span, VarExpr};
use laminar_flow::BinOp;
use laminar_reactor::{ChildDecl, Connection, PortRef, Priority, SourceBinding, SpacingPolicy};

use crate::lexer::{lex, Keyword, Token, TokenKind};
use crate::surface::{
    EffectMode, SurfaceActionCap, SurfaceActionDecl, SurfaceCallArg, SurfaceEffect,
    SurfaceEnumDecl, SurfaceExposeItem, SurfaceExpr, SurfaceExprKind, SurfaceExternProcDecl,
    SurfaceFieldDecl, SurfaceFieldInit, SurfaceFieldPat, SurfaceFlowBody, SurfaceFlowProcDecl,
    SurfaceFlowType, SurfaceImportDecl, SurfaceInvariant, SurfaceLensExpr, SurfaceLensExprKind,
    SurfaceMatchArm, SurfaceMatchPat, SurfaceMatchPatKind, SurfaceMatchPatPayload,
    SurfaceParamType, SurfacePortDecl, SurfaceProcParam, SurfaceProgram, SurfaceReactionDecl,
    SurfaceReactorDecl, SurfaceRetType, SurfaceScrutinee, SurfaceStateDecl, SurfaceStructDecl,
    SurfaceTopDeclMeta, SurfaceTrigger, SurfaceType, SurfaceVariantDecl, SurfaceVariantInit,
    SurfaceVariantPayload, TopDeclKind,
};
use crate::{E_PARSE_CURRIED_FN, E_PARSE_MISSING_TILDE, E_PARSE_UNEXPECTED_TOKEN};

const MISSING_TILDE_BLIND_SPOT: &str =
    "Enforces syntactic `~` lens markers at parse time, not flow-type compatibility (`Stage 2`).";
const CURRIED_FN_BLIND_SPOT: &str =
    "Rejects curried `->` type syntax (`T01`), not illegal borrow captures inside closure bodies (`E-FLOW-CLOSURE-BORROW`).";
const UNEXPECTED_TOKEN_BLIND_SPOT: &str =
    "Reports first `LL(1)` syntactic mismatch per parse path before semantic typing (`Stage 2`).";

type ParseResult<T> = Result<T, Box<Diagnostic>>;

/// Parses a UTF-8 `.lam` translation unit into [`SurfaceProgram`].
pub fn parse_surface_program(file: &str, source: &str) -> Result<SurfaceProgram, Vec<Diagnostic>> {
    let tokens = lex(file, source)?;
    let mut parser = Parser::new(source, tokens);
    parser.parse_program().map_err(|d| vec![*d])
}

#[derive(Clone, Copy)]
enum ContractTargetCtx<'a> {
    ProcPlain,
    ProcLens,
    ReactorInvariant,
    Extern(&'a SurfaceRetType),
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    /// Precomputed `O(n)` balanced-parenthesis jump table mapping each `LParen` token index
    /// to its matching `RParen` token index (`specs/019-generic-adts.md` §2.4).
    matching_rparen: Vec<Option<usize>>,
    pos: usize,
    needed_assert_ops: BTreeMap<String, Span>,
    needed_div_op: Option<Span>,
}

impl<'a> Parser<'a> {
    fn new(source: &'a str, tokens: Vec<Token>) -> Self {
        let mut matching_rparen = vec![None; tokens.len()];
        let mut lparen_stack: Vec<usize> = Vec::new();
        for (idx, tok) in tokens.iter().enumerate() {
            match tok.kind {
                TokenKind::LParen => lparen_stack.push(idx),
                TokenKind::RParen => {
                    if let Some(open_idx) = lparen_stack.pop() {
                        matching_rparen[open_idx] = Some(idx);
                    }
                }
                _ => {}
            }
        }
        Self {
            source,
            tokens,
            matching_rparen,
            pos: 0,
            needed_assert_ops: BTreeMap::new(),
            needed_div_op: None,
        }
    }

    fn peek_after_balanced_parens(&self, lparen_pos: usize) -> Option<&TokenKind> {
        let rp = self.matching_rparen.get(lparen_pos).copied().flatten()?;
        self.tokens.get(rp + 1).map(|t| &t.kind)
    }

    fn cur(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek(&self) -> &TokenKind {
        &self.cur().kind
    }

    fn peek_next(&self) -> &TokenKind {
        let idx = (self.pos + 1).min(self.tokens.len() - 1);
        &self.tokens[idx].kind
    }

    fn advance(&mut self) -> Token {
        let tok = self.cur().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn slice(&self, byte_start: usize, byte_end: usize) -> &str {
        self.source.get(byte_start..byte_end).unwrap_or("").trim()
    }

    fn unexpected(
        &self,
        expected: &str,
        repairs: impl IntoIterator<Item = String>,
    ) -> Box<Diagnostic> {
        let tok = self.cur();
        Box::new(
            Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                tok.span.clone(),
                format!("Expected {expected}, found {}.", tok.kind),
            )
            .with_repairs(repairs)
            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
        )
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> ParseResult<Token> {
        if self.peek() == expected {
            Ok(self.advance())
        } else {
            Err(self.unexpected(
                label,
                [format!("Insert {label} before {}", self.cur().kind)],
            ))
        }
    }

    fn expect_kw(&mut self, kw: Keyword) -> ParseResult<Token> {
        let target = TokenKind::Kw(kw);
        let label = format!("`{}`", kw.as_str());
        self.expect(&target, &label)
    }

    fn eat(&mut self, kind: &TokenKind) -> Option<Token> {
        if self.peek() == kind {
            Some(self.advance())
        } else {
            None
        }
    }

    fn eat_kw(&mut self, kw: Keyword) -> Option<Token> {
        if self.peek() == &TokenKind::Kw(kw) {
            Some(self.advance())
        } else {
            None
        }
    }

    fn peek_is_ident_or_proj(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Ident(_) | TokenKind::Kw(Keyword::Fst | Keyword::Snd)
        )
    }

    fn expect_ident(&mut self, role: &str) -> ParseResult<(String, Span)> {
        match self.peek().clone() {
            TokenKind::Ident(s) => {
                let tok = self.advance();
                Ok((s, tok.span))
            }
            // Contextual lens projection names `fst`/`snd` remain valid identifiers
            // outside `~fst(...)`/`~snd(...)` lens projection calls (e.g., `child snd = Sender;` in `POS-03`).
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd)) => {
                let tok = self.advance();
                Ok((kw.as_str().to_string(), tok.span))
            }
            TokenKind::Kw(kw) => Err(Box::new(Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                self.cur().span.clone(),
                format!(
                    "Expected {role}, found reserved keyword `{}`.",
                    kw.as_str()
                ),
            )
            .with_repair(format!(
                "Rename `{}` to a non-reserved identifier",
                kw.as_str()
            ))
            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT))),
            TokenKind::Underscore => Err(Box::new(Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                self.cur().span.clone(),
                format!("Expected {role}, found wildcard `_`."),
            )
            .with_repair(format!("Use a named identifier for {role} instead of `_`"))
            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT))),
            _ => Err(self.unexpected(
                role,
                [format!("Provide a valid identifier for {role}")],
            )),
        }
    }

    fn expect_bind_ident(&mut self, role: &str) -> ParseResult<(String, Span)> {
        if let Some(tok) = self.eat(&TokenKind::Underscore) {
            return Ok(("_".to_string(), tok.span));
        }
        self.expect_ident(role)
    }

    fn expect_int_u64(&mut self, role: &str) -> ParseResult<(u64, Span)> {
        match self.peek().clone() {
            TokenKind::IntLit(n) => {
                let tok = self.advance();
                Ok((n, tok.span))
            }
            _ => Err(self.unexpected(
                role,
                [format!("Provide a non-negative integer literal for {role}")],
            )),
        }
    }

    fn expect_int_i64(&mut self, role: &str) -> ParseResult<(i64, Span)> {
        let (raw, span) = self.expect_int_u64(role)?;
        i64::try_from(raw).map(|v| (v, span.clone())).map_err(|_| {
            Box::new(
                Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    span,
                    format!("Integer literal `{raw}` exceeds signed 64-bit `Int` maximum."),
                )
                .with_repair("Keep positive `Int` literals within `0..=9223372036854775807`")
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
            )
        })
    }

    // =========================================================================
    // §3.1 Compilation Unit & Top-Level Declarations
    // =========================================================================

    fn parse_program(&mut self) -> ParseResult<SurfaceProgram> {
        let mut imports = Vec::new();
        while self.peek() == &TokenKind::Kw(Keyword::Import) {
            imports.push(self.parse_import_decl()?);
        }

        let mut structs = Vec::new();
        let mut enums = Vec::new();
        let mut externs = Vec::new();
        let mut procs = Vec::new();
        let mut proc_contracts: BTreeMap<String, ProcContracts> = BTreeMap::new();
        let mut reactors = Vec::new();
        let mut top_decls = Vec::new();

        while self.peek() != &TokenKind::Eof {
            if self.peek() == &TokenKind::Kw(Keyword::Struct) {
                let s_decl = self.parse_struct_decl()?;
                top_decls.push(SurfaceTopDeclMeta {
                    kind: TopDeclKind::Struct,
                    name: s_decl.name.clone(),
                    name_span: s_decl.name_span.clone(),
                    decl_span: s_decl.span.clone(),
                });
                structs.push(s_decl);
                continue;
            }

            if self.peek() == &TokenKind::Kw(Keyword::Enum) {
                let e_decl = self.parse_enum_decl()?;
                top_decls.push(SurfaceTopDeclMeta {
                    kind: TopDeclKind::Enum,
                    name: e_decl.name.clone(),
                    name_span: e_decl.name_span.clone(),
                    decl_span: e_decl.span.clone(),
                });
                enums.push(e_decl);
                continue;
            }

            if self.peek() == &TokenKind::Kw(Keyword::Reactor) {
                let (r_decl, r_name_span) = self.parse_reactor_decl()?;
                top_decls.push(SurfaceTopDeclMeta {
                    kind: TopDeclKind::Reactor,
                    name: r_decl.name.clone(),
                    name_span: r_name_span,
                    decl_span: r_decl.span.clone(),
                });
                reactors.push(r_decl);
                continue;
            }

            let leading_raw = self.parse_raw_contract_clauses()?;

            match self.peek() {
                TokenKind::Kw(Keyword::Import) => {
                    let imp_tok = self.cur().clone();
                    return Err(Box::new(
                        Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            imp_tok.span,
                            "`import` declarations are only permitted in the file header before any top-level declarations.".to_string(),
                        )
                        .with_repair(
                            "Move `import \"...\" exposing (...);` to the file header above all `struct`, `enum`, `extern proc`, `proc`, and `reactor` declarations",
                        )
                        .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                    ));
                }
                TokenKind::Kw(Keyword::Extern) => {
                    let (ext, ext_name_span, contracts) = self.parse_extern_decl(leading_raw)?;
                    if !contracts.requires.is_empty()
                        || !contracts.ensures.is_empty()
                        || contracts.decreases.is_some()
                    {
                        proc_contracts.insert(ext.name.clone(), contracts);
                    }
                    top_decls.push(SurfaceTopDeclMeta {
                        kind: TopDeclKind::ExternProc,
                        name: ext.name.clone(),
                        name_span: ext_name_span,
                        decl_span: ext.span.clone(),
                    });
                    externs.push(ext);
                }
                TokenKind::Kw(Keyword::Proc) => {
                    let (decl, proc_name_span, contracts) = self.parse_proc_decl(leading_raw)?;
                    if !contracts.requires.is_empty()
                        || !contracts.ensures.is_empty()
                        || contracts.decreases.is_some()
                    {
                        proc_contracts.insert(decl.name.clone(), contracts);
                    }
                    top_decls.push(SurfaceTopDeclMeta {
                        kind: TopDeclKind::Proc,
                        name: decl.name.clone(),
                        name_span: proc_name_span,
                        decl_span: decl.span.clone(),
                    });
                    procs.push(decl);
                }
                _ => {
                    let expected = if leading_raw.is_empty() {
                        "`struct`, `enum`, `extern proc`, `proc`, contract clause (`requires`/`ensures`/`decreases`), or `reactor`"
                    } else {
                        "`extern proc` or `proc` declaration after contract clause(s)"
                    };
                    return Err(self.unexpected(
                        expected,
                        [
                            "Start top-level declarations with `struct Name { ... }`, `enum Name { ... }`, `proc name(...) -> Ret { ... }`, `extern proc name(...) -> Ret;`, or `reactor Name { ... }`".to_string(),
                        ],
                    ));
                }
            }
        }

        // Synthesize any `assert_<op>` or `div_int` intrinsics not already declared by the user.
        let declared_names: BTreeSet<&str> = externs
            .iter()
            .map(|e| e.name.as_str())
            .chain(procs.iter().map(|p| p.name.as_str()))
            .collect();
        let mut synthesized_asserts = Vec::new();
        for (op_name, sp) in &self.needed_assert_ops {
            if !declared_names.contains(op_name.as_str()) {
                synthesized_asserts.push(SurfaceExternProcDecl::plain(
                    op_name.clone(),
                    vec![
                        SurfaceProcParam::value("lhs", SurfaceType::int(sp.clone()), sp.clone()),
                        SurfaceProcParam::value("rhs", SurfaceType::int(sp.clone()), sp.clone()),
                    ],
                    SurfaceType::unit(sp.clone()),
                    sp.clone(),
                ));
            }
        }
        if let Some(ref sp) = self.needed_div_op {
            if !declared_names.contains("div_int") {
                synthesized_asserts.push(SurfaceExternProcDecl::plain(
                    "div_int",
                    vec![
                        SurfaceProcParam::value("lhs", SurfaceType::int(sp.clone()), sp.clone()),
                        SurfaceProcParam::value("rhs", SurfaceType::int(sp.clone()), sp.clone()),
                    ],
                    SurfaceType::int(sp.clone()),
                    sp.clone(),
                ));
            }
        }

        Ok(SurfaceProgram {
            imports,
            structs,
            enums,
            externs,
            procs,
            proc_contracts,
            reactors,
            top_decls,
            synthesized_asserts,
        })
    }

    fn parse_type_param_list(
        &mut self,
        decl_kind: &str,
        decl_name: &str,
    ) -> ParseResult<Vec<(String, Span)>> {
        if self.peek() == &TokenKind::RParen {
            return Err(Box::new(
                Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    self.cur().span.clone(),
                    format!(
                        "Empty type parameter list `()` is not permitted on `{decl_kind} {decl_name}`."
                    ),
                )
                .with_repairs([
                    format!(
                        "Omit `()` for a monomorphic `{decl_kind} {decl_name} {{ ... }}`"
                    ),
                    format!(
                        "supply at least one type parameter (e.g., `{decl_kind} {decl_name}(T) {{ ... }}`)"
                    ),
                ])
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
            ));
        }
        let mut type_params = Vec::new();
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            let (p_name, p_span) = self.expect_ident("type parameter name")?;
            type_params.push((p_name, p_span));
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let _ = self.expect(&TokenKind::RParen, "`)` closing type parameter list")?;
        Ok(type_params)
    }

    fn parse_type_arg_list(&mut self, owner: &str) -> ParseResult<(Vec<SurfaceType>, Span)> {
        if self.peek() == &TokenKind::RParen {
            return Err(Box::new(
                Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    self.cur().span.clone(),
                    format!("Empty type argument list `()` is not permitted on `{owner}`."),
                )
                .with_repairs([
                    format!("Omit `()` if `{owner}` is monomorphic"),
                    format!("supply at least one type argument (e.g., `{owner}(Int)`)"),
                ])
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
            ));
        }
        let mut args = Vec::new();
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            let (arg_ty, _) = self.parse_plain_type()?;
            if self.peek() == &TokenKind::Slash {
                return Err(Box::new(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        self.cur().span.clone(),
                        format!(
                            "Flow lens type `{arg_ty} / ...` cannot be nested inside type arguments of `{owner}(...)`."
                        ),
                    )
                    .with_repair(format!(
                        "Pass plain type arguments inside `{owner}(...)` and place `/` at parameter or return boundary (`x: {owner}(A) / {owner}(B)`)"
                    ))
                    .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                ));
            }
            self.reject_curried_arrow("type argument", &arg_ty.to_string())?;
            args.push(arg_ty);
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let rp = self.expect(&TokenKind::RParen, "`)` closing type argument list")?;
        Ok((args, rp.span))
    }

    fn parse_struct_decl(&mut self) -> ParseResult<SurfaceStructDecl> {
        let st_tok = self.expect_kw(Keyword::Struct)?;
        let (name, name_span) = self.expect_ident("struct type name")?;
        let type_params = if self.eat(&TokenKind::LParen).is_some() {
            self.parse_type_param_list("struct", &name)?
        } else {
            Vec::new()
        };
        let _ = self.expect(&TokenKind::LBrace, "`{` opening `struct` fields")?;
        let fields = self.parse_field_decl_list()?;
        let rb = self.expect(&TokenKind::RBrace, "`}` closing `struct` declaration")?;
        Ok(SurfaceStructDecl {
            display_name: name.clone(),
            name,
            name_span,
            type_params,
            fields,
            span: st_tok.span.merge(&rb.span),
        })
    }

    fn parse_field_decl_list(&mut self) -> ParseResult<Vec<SurfaceFieldDecl>> {
        let mut fields = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let (f_name, f_name_span) = self.expect_ident("field name")?;
            let _ = self.expect(&TokenKind::Colon, "`:` after field name")?;
            let (f_ty, f_ty_span) = self.parse_plain_type()?;
            self.reject_curried_arrow("struct field type", &f_ty.to_string())?;
            fields.push(SurfaceFieldDecl {
                name: f_name,
                name_span: f_name_span.clone(),
                ty: f_ty,
                span: f_name_span.merge(&f_ty_span),
            });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Ok(fields)
    }

    fn parse_enum_decl(&mut self) -> ParseResult<SurfaceEnumDecl> {
        let en_tok = self.expect_kw(Keyword::Enum)?;
        let (name, name_span) = self.expect_ident("enum type name")?;
        let type_params = if self.eat(&TokenKind::LParen).is_some() {
            self.parse_type_param_list("enum", &name)?
        } else {
            Vec::new()
        };
        let _ = self.expect(&TokenKind::LBrace, "`{` opening `enum` variants")?;
        let mut variants = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let (v_name, v_name_span) = self.expect_ident("enum variant name")?;
            let (payload, end_span) = if self.eat(&TokenKind::LParen).is_some() {
                let mut elem_tys = Vec::new();
                while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                    let (t, _) = self.parse_plain_type()?;
                    self.reject_curried_arrow("enum variant payload type", &t.to_string())?;
                    elem_tys.push(t);
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let rp = self.expect(&TokenKind::RParen, "`)` closing tuple variant payload")?;
                (SurfaceVariantPayload::Tuple(elem_tys), rp.span)
            } else if self.eat(&TokenKind::LBrace).is_some() {
                let v_fields = self.parse_field_decl_list()?;
                let rb = self.expect(&TokenKind::RBrace, "`}` closing struct variant payload")?;
                (SurfaceVariantPayload::Struct(v_fields), rb.span)
            } else {
                (SurfaceVariantPayload::Unit, v_name_span.clone())
            };
            variants.push(SurfaceVariantDecl {
                name: v_name,
                name_span: v_name_span.clone(),
                payload,
                span: v_name_span.merge(&end_span),
            });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let rb = self.expect(&TokenKind::RBrace, "`}` closing `enum` declaration")?;
        Ok(SurfaceEnumDecl {
            display_name: name.clone(),
            name,
            name_span,
            type_params,
            variants,
            span: en_tok.span.merge(&rb.span),
        })
    }

    fn parse_import_decl(&mut self) -> ParseResult<SurfaceImportDecl> {
        let imp_tok = self.expect_kw(Keyword::Import)?;
        let (path, path_span) = match self.peek().clone() {
            TokenKind::ImportPathLit(p) => {
                let tok = self.advance();
                (p, tok.span)
            }
            _ => {
                return Err(self.unexpected(
                    "quoted module path `\"path.lam\"` after `import`",
                    ["Write `import \"module.lam\" exposing (sym_1, sym_2);`".to_string()],
                ));
            }
        };
        let _ = self.expect_kw(Keyword::Exposing)?;
        let _ = self.expect(&TokenKind::LParen, "`(` after `exposing`")?;

        let mut exposing = Vec::new();
        loop {
            if self.peek() == &TokenKind::Star {
                let star_tok = self.advance();
                return Err(Box::new(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        star_tok.span,
                        "Wildcard glob `exposing (*)` is forbidden in `.lam` (`specs/005` §1.2)."
                            .to_string(),
                    )
                    .with_repair(format!(
                        "List each imported symbol explicitly in `import \"{path}\" exposing (sym_1, sym_2);`"
                    ))
                    .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                ));
            }
            if !exposing.is_empty() && self.peek() == &TokenKind::RParen {
                break;
            }
            let (sym_name, sym_span) = self.expect_ident("exposed symbol name in `exposing (...)`")?;
            exposing.push(SurfaceExposeItem {
                name: sym_name,
                span: sym_span,
            });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }

        let _ = self.expect(&TokenKind::RParen, "`)` closing `exposing (...)`")?;
        let semi = self.expect(&TokenKind::Semi, "`;` after `import` declaration")?;
        Ok(SurfaceImportDecl {
            path,
            path_span,
            exposing,
            span: imp_tok.span.merge(&semi.span),
        })
    }

    fn parse_extern_decl(
        &mut self,
        mut raw_clauses: Vec<RawContractClause>,
    ) -> ParseResult<(SurfaceExternProcDecl, Span, ProcContracts)> {
        let ext_tok = self.expect_kw(Keyword::Extern)?;
        let _ = self.expect_kw(Keyword::Proc)?;
        let (name, name_span) = self.expect_ident("external procedure name")?;
        let _ = self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.parse_param_list()?;
        let _ = self.expect(&TokenKind::RParen, "`)`")?;
        let _ = self.expect(&TokenKind::Arrow, "`->`")?;
        let ret = self.parse_ret_type_for_header(&name, &params)?;

        let trailing = self.parse_raw_contract_clauses()?;
        raw_clauses.extend(trailing);

        for clause in &raw_clauses {
            if matches!(clause, RawContractClause::Decreases(_, _)) {
                return Err(Box::new(Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    clause.span().clone(),
                    format!(
                        "`decreases` termination clause is not permitted on `extern proc {name}`."
                    ),
                )
                .with_repairs([
                    format!("Remove `decreases` from `extern proc {name}`"),
                    format!("replace `extern proc {name}` with a concrete `proc {name}(...) {{ ... }}` body"),
                ])
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
            }
        }

        let semi = self.expect(&TokenKind::Semi, "`;`")?;
        let span = ext_tok.span.merge(&semi.span);
        let contracts = Self::finalize_contracts(raw_clauses, ContractTargetCtx::Extern(&ret))?;
        let decl = SurfaceExternProcDecl {
            name,
            params,
            ret,
            span,
        };
        Ok((decl, name_span, contracts))
    }

    fn parse_proc_decl(
        &mut self,
        mut raw_clauses: Vec<RawContractClause>,
    ) -> ParseResult<(SurfaceFlowProcDecl, Span, ProcContracts)> {
        let proc_tok = self.expect_kw(Keyword::Proc)?;
        let (name, name_span) = self.expect_ident("procedure name")?;
        let _ = self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.parse_param_list()?;
        let _ = self.expect(&TokenKind::RParen, "`)`")?;
        let _ = self.expect(&TokenKind::Arrow, "`->`")?;
        let ret = self.parse_ret_type_for_header(&name, &params)?;

        // Also accept optional trailing contract clauses before `{` if written header-style.
        if matches!(
            self.peek(),
            TokenKind::Kw(Keyword::Requires | Keyword::Ensures | Keyword::Decreases)
        ) {
            raw_clauses.extend(self.parse_raw_contract_clauses()?);
        }

        let mut local_vars = BTreeSet::new();
        for p in &params {
            local_vars.insert(p.name.clone());
        }

        let (body, end_span, ctx_kind) = match &ret {
            SurfaceRetType::Plain(_) => {
                let (expr, blk_span) = self.parse_block(&local_vars)?;
                (
                    SurfaceFlowBody::Plain(expr),
                    blk_span,
                    ContractTargetCtx::ProcPlain,
                )
            }
            SurfaceRetType::Flow(_) => {
                let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
                let lens = self.parse_lens_expr(&local_vars)?;
                let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
                (
                    SurfaceFlowBody::Lens(lens),
                    lbrace.span.merge(&rbrace.span),
                    ContractTargetCtx::ProcLens,
                )
            }
        };

        let span = proc_tok.span.merge(&end_span);
        let contracts = Self::finalize_contracts(raw_clauses, ctx_kind)?;
        let decl = SurfaceFlowProcDecl {
            name,
            params,
            ret,
            body,
            span,
        };
        Ok((decl, name_span, contracts))
    }

    fn parse_param_list(&mut self) -> ParseResult<Vec<SurfaceProcParam>> {
        let mut params = Vec::new();
        let mut seen = BTreeSet::new();
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            let (p_name, p_span) = self.expect_ident("parameter name")?;
            let _ = self.expect(&TokenKind::Colon, "`:`")?;
            let (p_ty, ty_span) = self.parse_param_type("parameter type")?;
            let full_span = p_span.merge(&ty_span);
            if !seen.insert(p_name.clone()) {
                return Err(Box::new(Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    p_span,
                    format!("Duplicate parameter name `{p_name}` in procedure header."),
                )
                .with_repair(format!("Give each parameter a distinct identifier instead of repeating `{p_name}`"))
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
            }
            params.push(SurfaceProcParam::new(p_name, p_ty, full_span));
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Ok(params)
    }

    // =========================================================================
    // §3.2 Types (`SurfaceType`, `SurfaceFlowType`, `SurfaceParamType`, `SurfaceRetType`)
    // =========================================================================

    fn parse_ret_type_for_header(
        &mut self,
        proc_name: &str,
        params: &[SurfaceProcParam],
    ) -> ParseResult<SurfaceRetType> {
        let (before, s1) = self.parse_plain_type()?;
        let ret = if self.eat(&TokenKind::Slash).is_some() {
            let (after, s2) = self.parse_plain_type()?;
            SurfaceRetType::Flow(SurfaceFlowType::new(before, after, s1.merge(&s2)))
        } else {
            SurfaceRetType::Plain(before)
        };

        if self.peek() == &TokenKind::Arrow {
            let arrow_tok = self.advance();
            let rhs_preview = self
                .parse_ret_type_quiet()
                .unwrap_or_else(|| "Ret".to_string());
            let mut param_strs: Vec<String> = params
                .iter()
                .map(|p| format!("{}: {}", p.name, p.ty))
                .collect();
            let fresh_param = if params.iter().any(|p| p.name == "y") {
                "arg"
            } else {
                "y"
            };
            param_strs.push(format!("{fresh_param}: {ret}"));
            let uncurried = format!(
                "proc {proc_name}({}) -> {rhs_preview}",
                param_strs.join(", ")
            );
            return Err(Box::new(Diagnostic::new(
                E_PARSE_CURRIED_FN,
                arrow_tok.span,
                format!(
                    "Unexpected `->` in return type after `{ret}`: flow functions in Laminar do not curry (`T01`)."
                ),
            )
            .with_repairs([
                format!("Uncurry into a multi-parameter procedure header `{uncurried}`"),
                format!(
                    "write an explicit closure return type `-> Fn({ret}, {rhs_preview})` (or `-> !Fn({ret}, {rhs_preview})` when captures are `Unrestricted`)"
                ),
            ])
            .with_blind_spot(CURRIED_FN_BLIND_SPOT)));
        }

        Ok(ret)
    }

    fn parse_ret_type(&mut self, context: &str) -> ParseResult<(SurfaceRetType, Span)> {
        let (before, s1) = self.parse_plain_type()?;
        let (ret, span) = if self.eat(&TokenKind::Slash).is_some() {
            let (after, s2) = self.parse_plain_type()?;
            let sp = s1.merge(&s2);
            (
                SurfaceRetType::Flow(SurfaceFlowType::new(before, after, sp.clone())),
                sp,
            )
        } else {
            (SurfaceRetType::Plain(before), s1)
        };
        self.reject_curried_arrow(context, &ret.to_string())?;
        Ok((ret, span))
    }

    fn parse_param_type(&mut self, context: &str) -> ParseResult<(SurfaceParamType, Span)> {
        let (before, s1) = self.parse_plain_type()?;
        let (pty, span) = if self.eat(&TokenKind::Slash).is_some() {
            let (after, s2) = self.parse_plain_type()?;
            let sp = s1.merge(&s2);
            (
                SurfaceParamType::Flow(SurfaceFlowType::new(before, after, sp.clone())),
                sp,
            )
        } else {
            (SurfaceParamType::Value(before), s1)
        };
        self.reject_curried_arrow(context, &pty.to_string())?;
        Ok((pty, span))
    }

    fn parse_flow_type(&mut self, context: &str) -> ParseResult<(SurfaceFlowType, Span)> {
        let (before, s1) = self.parse_plain_type()?;
        let _ = self.expect(
            &TokenKind::Slash,
            "`/` in flow lens type `Before / After`",
        )?;
        let (after, s2) = self.parse_plain_type()?;
        let sp = s1.merge(&s2);
        let ft = SurfaceFlowType::new(before, after, sp.clone());
        self.reject_curried_arrow(context, &ft.to_string())?;
        Ok((ft, sp))
    }

    fn reject_curried_arrow(&mut self, context: &str, lhs_ty: &str) -> ParseResult<()> {
        if self.peek() == &TokenKind::Arrow {
            let arrow_tok = self.advance();
            let rhs_preview = self
                .parse_ret_type_quiet()
                .unwrap_or_else(|| "Ret".to_string());
            return Err(Box::new(Diagnostic::new(
                E_PARSE_CURRIED_FN,
                arrow_tok.span,
                format!(
                    "Unexpected `->` in {context} after `{lhs_ty}`: flow functions in Laminar do not curry (`T01`)."
                ),
            )
            .with_repairs([
                format!("Write explicit first-class closure type `Fn({lhs_ty}, {rhs_preview})` instead of `{lhs_ty} -> {rhs_preview}`"),
                "uncurry multi-argument procedures into flat parameter lists `(x: A, y: B)`".to_string(),
            ])
            .with_blind_spot(CURRIED_FN_BLIND_SPOT)));
        }
        Ok(())
    }

    fn parse_ret_type_quiet(&mut self) -> Option<String> {
        let saved = self.pos;
        let res = self.parse_plain_type().ok().map(|(t, _)| t.to_string());
        self.pos = saved;
        res
    }

    fn parse_plain_type(&mut self) -> ParseResult<(SurfaceType, Span)> {
        let (first, first_span) = self.parse_tensor_type()?;
        let mut items = vec![(first, first_span)];
        while matches!(self.peek(), TokenKind::Plus | TokenKind::SumSym) {
            let _ = self.advance();
            items.push(self.parse_tensor_type()?);
        }
        let mut iter = items.into_iter().rev();
        let (mut acc_ty, mut acc_span) = iter.next().expect("non-empty");
        for (lhs_ty, lhs_span) in iter {
            acc_span = lhs_span.merge(&acc_span);
            acc_ty = SurfaceType::sum(lhs_ty, acc_ty, acc_span.clone());
        }
        Ok((acc_ty, acc_span))
    }

    fn parse_tensor_type(&mut self) -> ParseResult<(SurfaceType, Span)> {
        let (first, first_span) = self.parse_prefix_type()?;
        let mut items = vec![(first, first_span)];
        while matches!(self.peek(), TokenKind::Star | TokenKind::TensorSym) {
            let _ = self.advance();
            items.push(self.parse_prefix_type()?);
        }
        let mut iter = items.into_iter().rev();
        let (mut acc_ty, mut acc_span) = iter.next().expect("non-empty");
        for (lhs_ty, lhs_span) in iter {
            acc_span = lhs_span.merge(&acc_span);
            acc_ty = SurfaceType::tensor(lhs_ty, acc_ty, acc_span.clone());
        }
        Ok((acc_ty, acc_span))
    }

    fn parse_prefix_type(&mut self) -> ParseResult<(SurfaceType, Span)> {
        if let Some(bang) = self.eat(&TokenKind::Bang) {
            let (inner, inner_span) = self.parse_prefix_type()?;
            let sp = bang.span.merge(&inner_span);
            return Ok((SurfaceType::shared(inner, sp.clone()), sp));
        }
        self.parse_atom_type()
    }

    fn parse_atom_type(&mut self) -> ParseResult<(SurfaceType, Span)> {
        match self.peek().clone() {
            TokenKind::IntLit(1) => {
                let tok = self.advance();
                let sp = tok.span;
                Ok((SurfaceType::unit(sp.clone()), sp))
            }
            TokenKind::IntLit(0) => {
                let tok = self.advance();
                let sp = tok.span;
                Ok((SurfaceType::empty(sp.clone()), sp))
            }
            TokenKind::Kw(Keyword::Int) => {
                let tok = self.advance();
                let sp = tok.span;
                Ok((SurfaceType::int(sp.clone()), sp))
            }
            TokenKind::Kw(Keyword::Bool) => {
                let tok = self.advance();
                let sp = tok.span;
                Ok((SurfaceType::bool_ty(sp.clone()), sp))
            }
            TokenKind::Kw(Keyword::Maybe) => {
                let start = self.advance().span;
                let _ = self.expect(&TokenKind::LParen, "`(` after `Maybe`")?;
                let (inner, _) = self.parse_plain_type()?;
                let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                let sp = start.merge(&end);
                Ok((SurfaceType::maybe(inner, sp.clone()), sp))
            }
            TokenKind::Ident(ref name) if name == "Fn" => {
                let start = self.advance().span;
                if self.eat(&TokenKind::LParen).is_none() {
                    return Ok((SurfaceType::named("Fn", start.clone()), start));
                }
                let params = self.parse_fn_param_spec()?;
                let _ = self.expect(&TokenKind::Comma, "`,` separating `Fn` parameters and return type")?;
                let (ret, _) = self.parse_ret_type("`Fn` return type")?;
                let end = self.expect(&TokenKind::RParen, "`)` closing `Fn(...)`")?.span;
                let sp = start.merge(&end);
                Ok((SurfaceType::func(params, ret, sp.clone()), sp))
            }
            TokenKind::Ident(name) => {
                let start = self.advance().span;
                if self.eat(&TokenKind::LParen).is_some() {
                    let (args, end) = self.parse_type_arg_list(&name)?;
                    let sp = start.merge(&end);
                    Ok((SurfaceType::named_app(name, args, sp.clone()), sp))
                } else {
                    Ok((SurfaceType::named(name, start.clone()), start))
                }
            }
            TokenKind::LParen => {
                let start = self.advance().span;
                let (mut inner, _) = self.parse_plain_type()?;
                if self.peek() == &TokenKind::Slash {
                    return Err(Box::new(Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        self.cur().span.clone(),
                        format!(
                            "Flow lens type `{inner} / ...` cannot be nested inside a plain type `( ... )`."
                        ),
                    )
                    .with_repair("Flow lenses `A / B` are only valid as top-level parameter types (`x: A / B`), procedure return types (`-> A / B`), or `Fn` parameters")
                    .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
                }
                let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                let sp = start.merge(&end);
                inner.span = sp.clone();
                Ok((inner, sp))
            }
            _ => Err(self.unexpected(
                "type (`1`, `0`, `Int`, `Bool`, `!T`, `Maybe(T)`, `Fn(...)`, resource, or `struct`/`enum` name)",
                ["Write an explicit Laminar type such as `Int`, `Bool`, `1`, `Buf`, `!Bytes`, `List(Buf)`, or a declared `struct`/`enum`".to_string()],
            )),
        }
    }

    /// Deterministic zero-backtracking `FnParamSpec` factorization (`specs/004` §3.2).
    fn parse_fn_param_spec(&mut self) -> ParseResult<Vec<SurfaceParamType>> {
        if self.peek() == &TokenKind::LParen && self.peek_next() == &TokenKind::RParen {
            let _ = self.advance();
            let _ = self.advance();
            return Ok(Vec::new());
        }

        if self.peek() == &TokenKind::LParen {
            let _ = self.advance();
            let (first_plain, s1) = self.parse_plain_type()?;

            if self.eat(&TokenKind::Slash).is_some() {
                let (after, s2) = self.parse_plain_type()?;
                let first_param =
                    SurfaceParamType::Flow(SurfaceFlowType::new(first_plain, after, s1.merge(&s2)));
                self.reject_curried_arrow("`Fn` parameter type", &first_param.to_string())?;
                if self.eat(&TokenKind::Comma).is_some() {
                    let mut params = vec![first_param];
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        let (pt, _) = self.parse_param_type("`Fn` parameter type")?;
                        params.push(pt);
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                    return Ok(params);
                }
                let _ = self.expect(&TokenKind::RParen, "`)`")?;
                return Ok(vec![first_param]);
            }

            if self.eat(&TokenKind::Comma).is_some() {
                self.reject_curried_arrow("`Fn` parameter type", &first_plain.to_string())?;
                let mut params = vec![SurfaceParamType::Value(first_plain)];
                while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                    let (pt, _) = self.parse_param_type("`Fn` parameter type")?;
                    params.push(pt);
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let _ = self.expect(&TokenKind::RParen, "`)`")?;
                return Ok(params);
            }

            // Parenthesized `AtomType` `(first_plain)` at the head of a single `ParamType`:
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            let mut tensor_items = vec![first_plain];
            while matches!(self.peek(), TokenKind::Star | TokenKind::TensorSym) {
                let _ = self.advance();
                tensor_items.push(self.parse_prefix_type()?.0);
            }
            let first_tensor = tensor_items
                .into_iter()
                .rev()
                .reduce(|acc, lhs| {
                    let sp = lhs.span.merge(&acc.span);
                    SurfaceType::tensor(lhs, acc, sp)
                })
                .expect("non-empty");

            let mut sum_items = vec![first_tensor];
            while matches!(self.peek(), TokenKind::Plus | TokenKind::SumSym) {
                let _ = self.advance();
                sum_items.push(self.parse_tensor_type()?.0);
            }
            let full_plain = sum_items
                .into_iter()
                .rev()
                .reduce(|acc, lhs| {
                    let sp = lhs.span.merge(&acc.span);
                    SurfaceType::sum(lhs, acc, sp)
                })
                .expect("non-empty");

            let single_param = if self.eat(&TokenKind::Slash).is_some() {
                let (after, s2) = self.parse_plain_type()?;
                let sp = full_plain.span.merge(&s2);
                SurfaceParamType::Flow(SurfaceFlowType::new(full_plain, after, sp))
            } else {
                SurfaceParamType::Value(full_plain)
            };
            self.reject_curried_arrow("`Fn` parameter type", &single_param.to_string())?;
            return Ok(vec![single_param]);
        }

        let (single, _) = self.parse_param_type("`Fn` parameter type")?;
        Ok(vec![single])
    }

    // =========================================================================
    // §3.3 Declarative Relational Contracts (`requires`, `ensures`, `decreases`, `invariant`)
    // =========================================================================

    fn parse_raw_contract_clauses(&mut self) -> ParseResult<Vec<RawContractClause>> {
        let mut clauses = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Kw(Keyword::Requires) => {
                    let kw = self.advance();
                    let atoms = self.parse_rel_formula()?;
                    clauses.push(RawContractClause::Requires(atoms, kw.span));
                }
                TokenKind::Kw(Keyword::Ensures) => {
                    let kw = self.advance();
                    let atoms = self.parse_rel_formula()?;
                    clauses.push(RawContractClause::Ensures(atoms, kw.span));
                }
                TokenKind::Kw(Keyword::Decreases) => {
                    let kw = self.advance();
                    let vexpr = self.parse_var_expr()?;
                    clauses.push(RawContractClause::Decreases(vexpr, kw.span));
                }
                _ => break,
            }
        }
        Ok(clauses)
    }

    fn finalize_contracts(
        clauses: Vec<RawContractClause>,
        ctx: ContractTargetCtx<'_>,
    ) -> ParseResult<ProcContracts> {
        let mut out = ProcContracts::default();
        for c in clauses {
            match c {
                RawContractClause::Requires(atoms, _) => {
                    for a in atoms {
                        out.requires.push(Self::map_rel_atom(a, ctx));
                    }
                }
                RawContractClause::Ensures(atoms, _) => {
                    for a in atoms {
                        out.ensures.push(Self::map_rel_atom(a, ctx));
                    }
                }
                RawContractClause::Decreases(v, sp) => {
                    if out.decreases.is_some() {
                        return Err(Box::new(Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            sp,
                            "Duplicate `decreases` clause on the same procedure.".to_string(),
                        )
                        .with_repair("Combine termination measures into a single `decreases` clause")
                        .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
                    }
                    out.decreases = Some(Self::map_var_expr(v, ctx));
                }
            }
        }
        Ok(out)
    }

    fn map_target_name(raw: &str, ctx: ContractTargetCtx<'_>) -> String {
        if raw == "result" {
            match ctx {
                ContractTargetCtx::ProcLens => "focus".to_string(),
                ContractTargetCtx::Extern(SurfaceRetType::Flow(_)) => "focus".to_string(),
                ContractTargetCtx::ProcPlain
                | ContractTargetCtx::ReactorInvariant
                | ContractTargetCtx::Extern(SurfaceRetType::Plain(_)) => "result".to_string(),
            }
        } else {
            raw.to_string()
        }
    }

    fn map_pos_term(pt: PosTerm, ctx: ContractTargetCtx<'_>) -> PosTerm {
        match pt {
            PosTerm::Const(c) => PosTerm::Const(c),
            PosTerm::Var(v) => PosTerm::Var(Self::map_target_name(&v, ctx)),
            PosTerm::Measure { measure, reg } => PosTerm::Measure {
                measure,
                reg: Self::map_target_name(&reg, ctx),
            },
        }
    }

    fn map_lin_term(lt: LinTerm, ctx: ContractTargetCtx<'_>) -> LinTerm {
        match lt {
            LinTerm::Base(p) => LinTerm::Base(Self::map_pos_term(p, ctx)),
            LinTerm::VarOffset { reg, offset } => LinTerm::VarOffset {
                reg: Self::map_target_name(&reg, ctx),
                offset,
            },
            LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            } => LinTerm::MeasureOffset {
                measure,
                reg: Self::map_target_name(&reg, ctx),
                offset,
            },
        }
    }

    fn map_rel_atom(a: RelAtom, ctx: ContractTargetCtx<'_>) -> RelAtom {
        RelAtom {
            op: a.op,
            lhs: Self::map_lin_term(a.lhs, ctx),
            rhs: Self::map_lin_term(a.rhs, ctx),
        }
    }

    fn map_var_expr(v: VarExpr, ctx: ContractTargetCtx<'_>) -> VarExpr {
        match v {
            VarExpr::Term(lt) => VarExpr::Term(Self::map_lin_term(lt, ctx)),
            VarExpr::Diff(a, b) => {
                VarExpr::Diff(Self::map_pos_term(a, ctx), Self::map_pos_term(b, ctx))
            }
        }
    }

    fn parse_rel_formula(&mut self) -> ParseResult<Vec<RelAtom>> {
        if let Some(tok) = self.eat(&TokenKind::BoolLit(true)) {
            let _ = tok;
            return Ok(Vec::new());
        }
        if let Some(tok) = self.eat(&TokenKind::BoolLit(false)) {
            let _ = tok;
            return Ok(vec![RelAtom {
                op: CmpOp::Lt,
                lhs: LinTerm::Base(PosTerm::Const(1)),
                rhs: LinTerm::Base(PosTerm::Const(0)),
            }]);
        }

        let mut atoms = vec![self.parse_rel_atom()?];
        while matches!(self.peek(), TokenKind::AmpAmp | TokenKind::AndSym) {
            let _ = self.advance();
            atoms.push(self.parse_rel_atom()?);
        }
        Ok(atoms)
    }

    fn parse_rel_atom(&mut self) -> ParseResult<RelAtom> {
        // Prefix canonical form `CmpOp(lhs, rhs)`:
        if let Some(op) = self.peek_cmp_op() {
            let _ = self.advance();
            let _ = self.expect(&TokenKind::LParen, "`(` after comparison operator")?;
            let lhs = self.parse_rel_lin_or_diff()?;
            let _ = self.expect(&TokenKind::Comma, "`,`")?;
            let rhs = self.parse_rel_lin_or_diff()?;
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            return self.normalize_rel_atom(op, lhs, rhs);
        }

        let lhs = self.parse_rel_lin_or_diff()?;
        let op = self.expect_cmp_op()?;
        let rhs = self.parse_rel_lin_or_diff()?;
        self.normalize_rel_atom(op, lhs, rhs)
    }

    fn normalize_rel_atom(
        &self,
        op: CmpOp,
        lhs: RelExprPiece,
        rhs: RelExprPiece,
    ) -> ParseResult<RelAtom> {
        match (lhs, rhs) {
            (RelExprPiece::Lin(l), RelExprPiece::Lin(r)) => Ok(RelAtom { op, lhs: l, rhs: r }),
            // `x - y <op> c` ==> `x <op> y + c` (`x <op> y` when `c == 0`)
            (
                RelExprPiece::VarDiff(x, y, _),
                RelExprPiece::Lin(LinTerm::Base(PosTerm::Const(c))),
            ) => {
                let norm_rhs = if c == 0 {
                    LinTerm::Base(PosTerm::Var(y))
                } else {
                    LinTerm::VarOffset { reg: y, offset: c }
                };
                Ok(RelAtom {
                    op,
                    lhs: LinTerm::Base(PosTerm::Var(x)),
                    rhs: norm_rhs,
                })
            }
            // `c <op> x - y` ==> `y + c <op> x`
            (
                RelExprPiece::Lin(LinTerm::Base(PosTerm::Const(c))),
                RelExprPiece::VarDiff(x, y, _),
            ) => {
                let norm_lhs = if c == 0 {
                    LinTerm::Base(PosTerm::Var(y))
                } else {
                    LinTerm::VarOffset { reg: y, offset: c }
                };
                Ok(RelAtom {
                    op,
                    lhs: norm_lhs,
                    rhs: LinTerm::Base(PosTerm::Var(x)),
                })
            }
            (RelExprPiece::VarDiff(_, _, sp), _) | (_, RelExprPiece::VarDiff(_, _, sp)) => {
                Err(Box::new(Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    sp,
                    "Difference `x - y` in `Oct_≠` contracts can only be compared against an integer constant `c` (`x - y == c`).".to_string(),
                )
                .with_repair("Compare two-variable differences against an integer constant (e.g., `x - y == 0` or `x <= y + c`)")
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)))
            }
        }
    }

    fn parse_rel_lin_or_diff(&mut self) -> ParseResult<RelExprPiece> {
        let (pos, start_span) = self.parse_pos_term()?;
        match self.peek() {
            TokenKind::Plus => {
                let _ = self.advance();
                let (off, _) = self.expect_int_i64("integer offset")?;
                Ok(RelExprPiece::Lin(Self::apply_offset(pos, off)))
            }
            TokenKind::Minus => {
                let _ = self.advance();
                if matches!(self.peek(), TokenKind::IntLit(_)) {
                    let (off, _) = self.expect_int_i64("integer offset")?;
                    Ok(RelExprPiece::Lin(Self::apply_offset(pos, -off)))
                } else if let PosTerm::Var(lhs_var) = pos {
                    let (rhs_var, end_span) = self.parse_qual_var()?;
                    Ok(RelExprPiece::VarDiff(
                        lhs_var,
                        rhs_var,
                        start_span.merge(&end_span),
                    ))
                } else {
                    Err(self.unexpected(
                        "integer constant offset after `-`",
                        ["Use an integer constant offset `term - c` or variable difference `x - y == c`".to_string()],
                    ))
                }
            }
            _ => Ok(RelExprPiece::Lin(LinTerm::Base(pos))),
        }
    }

    fn parse_var_expr(&mut self) -> ParseResult<VarExpr> {
        let (lhs, _) = self.parse_pos_term()?;
        match self.peek() {
            TokenKind::Plus => {
                let _ = self.advance();
                let (off, _) = self.expect_int_i64("integer offset")?;
                Ok(VarExpr::Term(Self::apply_offset(lhs, off)))
            }
            TokenKind::Minus => {
                let _ = self.advance();
                if matches!(self.peek(), TokenKind::IntLit(_)) {
                    let (off, _) = self.expect_int_i64("integer offset")?;
                    Ok(VarExpr::Term(Self::apply_offset(lhs, -off)))
                } else {
                    let (rhs, _) = self.parse_pos_term()?;
                    Ok(VarExpr::Diff(lhs, rhs))
                }
            }
            _ => Ok(VarExpr::Term(LinTerm::Base(lhs))),
        }
    }

    fn apply_offset(pos: PosTerm, offset: i64) -> LinTerm {
        if offset == 0 {
            return LinTerm::Base(pos);
        }
        match pos {
            PosTerm::Const(c) => LinTerm::Base(PosTerm::Const(c.saturating_add(offset))),
            PosTerm::Var(reg) => LinTerm::VarOffset { reg, offset },
            PosTerm::Measure { measure, reg } => LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            },
        }
    }

    fn parse_pos_term(&mut self) -> ParseResult<(PosTerm, Span)> {
        if let Some(minus) = self.eat(&TokenKind::Minus) {
            let (raw, end_sp) = self.expect_int_u64("integer constant after `-`")?;
            let val = if raw == 9_223_372_036_854_775_808 {
                i64::MIN
            } else {
                let signed = i64::try_from(raw).map_err(|_| {
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        minus.span.merge(&end_sp),
                        format!("Negative integer literal `-{raw}` overflows 64-bit `Int`."),
                    )
                    .with_repair("Keep `Int` constants within signed 64-bit bounds")
                    .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)
                })?;
                -signed
            };
            return Ok((PosTerm::Const(val), minus.span.merge(&end_sp)));
        }

        if matches!(self.peek(), TokenKind::IntLit(_)) {
            let (c, sp) = self.expect_int_i64("integer constant")?;
            return Ok((PosTerm::Const(c), sp));
        }

        if let Some(res_tok) = self.eat_kw(Keyword::Result) {
            return Ok((PosTerm::Var("result".to_string()), res_tok.span));
        }

        if let Some(post_tok) = self.eat_kw(Keyword::Post) {
            let _ = self.expect(&TokenKind::LParen, "`(` after `post`")?;
            let (p_name, _) = self.expect_ident("parameter name inside `post(...)`")?;
            let rp = self.expect(&TokenKind::RParen, "`)`")?;
            return Ok((
                PosTerm::Var(format!("{p_name}_out")),
                post_tok.span.merge(&rp.span),
            ));
        }

        if self.peek_is_ident_or_proj() {
            if self.peek_next() == &TokenKind::LParen {
                let (measure, m_sp) = self.expect_ident("measure name")?;
                let _ = self.expect(&TokenKind::LParen, "`(`")?;
                let target = self.parse_contract_target()?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                return Ok((
                    PosTerm::Measure {
                        measure,
                        reg: target,
                    },
                    m_sp.merge(&rp.span),
                ));
            }
            let (qv, sp) = self.parse_qual_var()?;
            return Ok((PosTerm::Var(qv), sp));
        }

        Err(self.unexpected(
            "contract term (`c`, `x`, `result`, `post(x)`, or `len(x)`)",
            ["Write a linear octagonal contract term such as `0`, `i`, `len(b)`, `result`, or `post(b)`".to_string()],
        ))
    }

    fn parse_contract_target(&mut self) -> ParseResult<String> {
        if self.eat_kw(Keyword::Result).is_some() {
            return Ok("result".to_string());
        }
        if self.eat_kw(Keyword::Post).is_some() {
            let _ = self.expect(&TokenKind::LParen, "`(` after `post`")?;
            let (p_name, _) = self.expect_ident("parameter name inside `post(...)`")?;
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            return Ok(format!("{p_name}_out"));
        }
        let (qv, _) = self.parse_qual_var()?;
        Ok(qv)
    }

    fn parse_qual_var(&mut self) -> ParseResult<(String, Span)> {
        let (first, mut span) = self.expect_ident("variable name")?;
        let mut parts = vec![first];
        while self.eat(&TokenKind::Dot).is_some() {
            let (seg, seg_sp) = self.expect_ident("qualified member name")?;
            span = span.merge(&seg_sp);
            parts.push(seg);
        }
        Ok((parts.join("."), span))
    }

    fn peek_cmp_op(&self) -> Option<CmpOp> {
        match self.peek() {
            TokenKind::EqEq => Some(CmpOp::Eq),
            TokenKind::BangEq => Some(CmpOp::Ne),
            TokenKind::Lt => Some(CmpOp::Lt),
            TokenKind::LtEq => Some(CmpOp::Le),
            TokenKind::Gt => Some(CmpOp::Gt),
            TokenKind::GtEq => Some(CmpOp::Ge),
            _ => None,
        }
    }

    fn expect_cmp_op(&mut self) -> ParseResult<CmpOp> {
        if let Some(op) = self.peek_cmp_op() {
            let _ = self.advance();
            Ok(op)
        } else {
            Err(self.unexpected(
                "comparison operator (`==`, `!=`, `<`, `<=`, `>`, `>=`)",
                ["Use one of `==`, `!=`, `<`, `<=`, `>`, or `>=`".to_string()],
            ))
        }
    }

    // =========================================================================
    // §3.4 Value Expressions, Statement Blocks, ADTs, and Flow Lenses
    // =========================================================================

    fn parse_block(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<(SurfaceExpr, Span)> {
        let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
        let mut scoped_vars = local_vars.clone();
        let body = self.parse_block_items(&mut scoped_vars)?;
        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
        let full_span = lbrace.span.merge(&rbrace.span);
        Ok((body, full_span))
    }

    fn parse_block_items(&mut self, local_vars: &mut BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        if self.peek() == &TokenKind::RBrace {
            return Ok(SurfaceExpr::unit(self.cur().span.clone()));
        }

        if self.peek() == &TokenKind::Kw(Keyword::Let) {
            let let_tok = self.advance();
            if self.eat(&TokenKind::LParen).is_some() {
                let (left, _) = self.expect_bind_ident("left pair binding")?;
                let _ = self.expect(&TokenKind::Comma, "`,`")?;
                let (right, _) = self.expect_bind_ident("right pair binding")?;
                let _ = self.expect(&TokenKind::RParen, "`)`")?;
                let _ = self.expect(&TokenKind::Eq, "`=`")?;

                if self.peek() == &TokenKind::Tilde {
                    let scrut = self.parse_lens_ref(local_vars)?;
                    self.expect_stmt_sep()?;
                    if left != "_" {
                        local_vars.insert(left.clone());
                    }
                    if right != "_" {
                        local_vars.insert(right.clone());
                    }
                    let rest = self.parse_block_items(local_vars)?;
                    let sp = let_tok.span.merge(&rest.span);
                    return Ok(SurfaceExpr::let_pair_lens(left, right, scrut, rest, sp));
                }

                let val = self.parse_expr(local_vars)?;
                self.expect_stmt_sep()?;
                if left != "_" {
                    local_vars.insert(left.clone());
                }
                if right != "_" {
                    local_vars.insert(right.clone());
                }
                let rest = self.parse_block_items(local_vars)?;
                let sp = let_tok.span.merge(&rest.span);
                return Ok(SurfaceExpr::let_pair(left, right, val, rest, sp));
            }

            if self.peek_is_ident_or_proj()
                && matches!(self.peek_next(), TokenKind::LBrace | TokenKind::LParen)
            {
                let (struct_name, struct_span) = self.expect_ident("struct name")?;
                let type_args = if self.eat(&TokenKind::LParen).is_some() {
                    self.parse_type_arg_list(&struct_name)?.0
                } else {
                    Vec::new()
                };
                let _ = self.expect(&TokenKind::LBrace, "`{` opening struct pattern")?;
                let (fields, has_rest, rest_span) = self.parse_field_pat_list()?;
                let _ = self.expect(&TokenKind::RBrace, "`}` closing struct pattern")?;
                let _ = self.expect(&TokenKind::Eq, "`=`")?;
                let scrutinee = if self.peek() == &TokenKind::Tilde {
                    SurfaceScrutinee::Lens(Box::new(self.parse_lens_ref(local_vars)?))
                } else {
                    SurfaceScrutinee::Val(Box::new(self.parse_expr(local_vars)?))
                };
                self.expect_stmt_sep()?;
                for fp in &fields {
                    if fp.binding != "_" {
                        local_vars.insert(fp.binding.clone());
                    }
                }
                let rest = self.parse_block_items(local_vars)?;
                let sp = let_tok.span.merge(&rest.span);
                return Ok(SurfaceExpr::new(
                    SurfaceExprKind::LetStruct {
                        struct_name,
                        struct_span,
                        type_args,
                        fields,
                        has_rest,
                        rest_span,
                        scrutinee,
                        body: Box::new(rest),
                    },
                    sp,
                ));
            }

            let (name, _) = self.expect_bind_ident("variable binding")?;
            let _ = self.expect(&TokenKind::Eq, "`=`")?;
            let val = self.parse_expr(local_vars)?;
            self.expect_stmt_sep()?;
            if name != "_" {
                local_vars.insert(name.clone());
            }
            let rest = self.parse_block_items(local_vars)?;
            let sp = let_tok.span.merge(&rest.span);
            return Ok(SurfaceExpr::let_in(name, val, rest, sp));
        }

        if self.peek() == &TokenKind::Kw(Keyword::Assert) {
            let kw = self.advance();
            let lhs = self.parse_add_expr(local_vars, true)?;
            let op = self.expect_cmp_op()?;
            let rhs = self.parse_add_expr(local_vars, true)?;
            let semi = self.expect(&TokenKind::Semi, "`;` after `assert`")?;
            let call_span = kw.span.merge(&semi.span);
            let assert_call = self.make_assert_call(op, lhs, rhs, call_span.clone());
            let rest = self.parse_block_items(local_vars)?;
            let sp = call_span.merge(&rest.span);
            return Ok(SurfaceExpr::let_in("_", assert_call, rest, sp));
        }

        if self.peek() == &TokenKind::Kw(Keyword::AssertCmp) {
            let kw = self.advance();
            let op = self.expect_cmp_op()?;
            let _ = self.expect(&TokenKind::LParen, "`(` after `assert_cmp` operator")?;
            let lhs = self.parse_expr(local_vars)?;
            let _ = self.expect(&TokenKind::Comma, "`,`")?;
            let rhs = self.parse_expr(local_vars)?;
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            let semi = self.expect(&TokenKind::Semi, "`;` after `assert_cmp(...)`")?;
            let call_span = kw.span.merge(&semi.span);
            let assert_call = self.make_assert_call(op, lhs, rhs, call_span.clone());
            let rest = self.parse_block_items(local_vars)?;
            let sp = call_span.merge(&rest.span);
            return Ok(SurfaceExpr::let_in("_", assert_call, rest, sp));
        }

        let expr = self.parse_expr(local_vars)?;
        if let Some(semi) = self.eat(&TokenKind::Semi) {
            let rest = self.parse_block_items(local_vars)?;
            let sp = expr.span.merge(&semi.span).merge(&rest.span);
            return Ok(SurfaceExpr::let_in("_", expr, rest, sp));
        }

        // Braced `if` / `case` / `match` items followed by further block items without a trailing `;`:
        if self.peek() != &TokenKind::RBrace
            && matches!(
                expr.kind,
                SurfaceExprKind::If { .. }
                    | SurfaceExprKind::CaseSum { .. }
                    | SurfaceExprKind::CaseSumLens { .. }
                    | SurfaceExprKind::Match { .. }
            )
        {
            let rest = self.parse_block_items(local_vars)?;
            let sp = expr.span.merge(&rest.span);
            return Ok(SurfaceExpr::let_in("_", expr, rest, sp));
        }

        Ok(expr)
    }

    fn expect_stmt_sep(&mut self) -> ParseResult<()> {
        if self.eat(&TokenKind::Semi).is_some() || self.eat_kw(Keyword::In).is_some() {
            Ok(())
        } else {
            Err(self.unexpected(
                "`;` after statement",
                [format!("Insert `;` before {}", self.cur().kind)],
            ))
        }
    }

    fn make_assert_call(
        &mut self,
        op: CmpOp,
        lhs: SurfaceExpr,
        rhs: SurfaceExpr,
        span: Span,
    ) -> SurfaceExpr {
        let callee = match op {
            CmpOp::Eq => "assert_eq",
            CmpOp::Ne => "assert_ne",
            CmpOp::Lt => "assert_lt",
            CmpOp::Le => "assert_le",
            CmpOp::Gt => "assert_gt",
            CmpOp::Ge => "assert_ge",
        };
        self.needed_assert_ops
            .entry(callee.to_string())
            .or_insert_with(|| span.clone());
        SurfaceExpr::call(
            callee,
            vec![SurfaceCallArg::Val(lhs), SurfaceCallArg::Val(rhs)],
            span,
        )
    }

    fn parse_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        self.parse_expr_with(local_vars, true)
    }

    fn parse_expr_no_struct_lit(
        &mut self,
        local_vars: &BTreeSet<String>,
    ) -> ParseResult<SurfaceExpr> {
        self.parse_expr_with(local_vars, false)
    }

    fn parse_expr_with(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        if self.peek() == &TokenKind::Tilde {
            let target = self.parse_lens_ref(local_vars)?;
            let _ = self.expect(
                &TokenKind::ColonEq,
                "`:=` after `~` lens in value expression position",
            )?;
            let value = self.parse_expr_with(local_vars, allow_struct_lit)?;
            let sp = target.span.merge(&value.span);
            return Ok(SurfaceExpr::assign(target, value, sp));
        }

        let lhs_byte_start = self.cur().byte_start;
        let lhs = self.parse_or_expr(local_vars, allow_struct_lit)?;
        let lhs_byte_end = self.tokens[self.pos.saturating_sub(1)].byte_end;

        if self.peek() == &TokenKind::ColonEq {
            let _ = self.advance();
            let rhs_start = self.cur().byte_start;
            let rhs_res = self.parse_expr_with(local_vars, allow_struct_lit);
            let rhs_end = self.tokens[self.pos.saturating_sub(1)].byte_end;
            let lhs_src = self.slice(lhs_byte_start, lhs_byte_end);
            let rhs_src = if rhs_res.is_ok() && rhs_end >= rhs_start {
                self.slice(rhs_start, rhs_end)
            } else {
                "<expr>"
            };
            let semi_suffix = if self.peek() == &TokenKind::Semi {
                ";"
            } else {
                ""
            };
            return Err(Box::new(Diagnostic::new(
                E_PARSE_MISSING_TILDE,
                lhs.span,
                format!(
                    "Lens assignment `:=` requires an explicit `~` flow-lens target, found value expression `{lhs_src}`."
                ),
            )
            .with_repairs([
                format!(
                    "Prefix the assignment target with `~`: `~{lhs_src} := {rhs_src}{semi_suffix}`"
                ),
                format!(
                    "use `let {lhs_src} = {rhs_src};` if binding a new local shadow variable instead of updating a lens"
                ),
            ])
            .with_blind_spot(MISSING_TILDE_BLIND_SPOT)));
        }

        Ok(lhs)
    }

    fn parse_or_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let mut lhs = self.parse_and_expr(local_vars, allow_struct_lit)?;
        while self.eat(&TokenKind::PipePipe).is_some() {
            let rhs = self.parse_and_expr(local_vars, allow_struct_lit)?;
            let sp = lhs.span.merge(&rhs.span);
            lhs = SurfaceExpr::bin_op(BinOp::Or, lhs, rhs, sp);
        }
        Ok(lhs)
    }

    fn parse_and_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let mut lhs = self.parse_cmp_expr(local_vars, allow_struct_lit)?;
        while self.eat(&TokenKind::AmpAmp).is_some() {
            let rhs = self.parse_cmp_expr(local_vars, allow_struct_lit)?;
            let sp = lhs.span.merge(&rhs.span);
            lhs = SurfaceExpr::bin_op(BinOp::And, lhs, rhs, sp);
        }
        Ok(lhs)
    }

    fn parse_cmp_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let lhs = self.parse_add_expr(local_vars, allow_struct_lit)?;
        let bin = match self.peek() {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::LtEq => Some(BinOp::Le),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::GtEq => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = bin {
            let _ = self.advance();
            let rhs = self.parse_add_expr(local_vars, allow_struct_lit)?;
            let sp = lhs.span.merge(&rhs.span);
            Ok(SurfaceExpr::bin_op(op, lhs, rhs, sp))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let mut lhs = self.parse_mul_expr(local_vars, allow_struct_lit)?;
        loop {
            let op = match self.peek() {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                _ => None,
            };
            let Some(bin) = op else { break };
            let _ = self.advance();
            let rhs = self.parse_mul_expr(local_vars, allow_struct_lit)?;
            let sp = lhs.span.merge(&rhs.span);
            lhs = SurfaceExpr::bin_op(bin, lhs, rhs, sp);
        }
        Ok(lhs)
    }

    fn parse_mul_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let mut lhs = self.parse_prefix_expr(local_vars, allow_struct_lit)?;
        loop {
            if self.eat(&TokenKind::Star).is_some() {
                let rhs = self.parse_prefix_expr(local_vars, allow_struct_lit)?;
                let sp = lhs.span.merge(&rhs.span);
                lhs = SurfaceExpr::bin_op(BinOp::Mul, lhs, rhs, sp);
            } else if self.eat(&TokenKind::Slash).is_some() {
                let rhs = self.parse_prefix_expr(local_vars, allow_struct_lit)?;
                let sp = lhs.span.merge(&rhs.span);
                if self.needed_div_op.is_none() {
                    self.needed_div_op = Some(sp.clone());
                }
                lhs = SurfaceExpr::call(
                    "div_int",
                    vec![SurfaceCallArg::Val(lhs), SurfaceCallArg::Val(rhs)],
                    sp,
                );
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_prefix_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        if let Some(bang) = self.eat(&TokenKind::Bang) {
            let inner = self.parse_prefix_expr(local_vars, allow_struct_lit)?;
            let sp = bang.span.merge(&inner.span);
            return Ok(SurfaceExpr::promote_shared(inner, sp));
        }

        if let Some(minus) = self.eat(&TokenKind::Minus) {
            if let TokenKind::IntLit(raw) = self.peek().clone() {
                let lit_tok = self.advance();
                let sp = minus.span.merge(&lit_tok.span);
                let signed = if raw == 9_223_372_036_854_775_808 {
                    i64::MIN
                } else {
                    let v = i64::try_from(raw).map_err(|_| {
                        Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            sp.clone(),
                            format!("Negative integer literal `-{raw}` overflows 64-bit `Int`."),
                        )
                        .with_repair("Keep `Int` constants within signed 64-bit bounds")
                        .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)
                    })?;
                    -v
                };
                return Ok(SurfaceExpr::int(signed, sp));
            }
            let inner = self.parse_prefix_expr(local_vars, allow_struct_lit)?;
            let sp = minus.span.merge(&inner.span);
            return Ok(SurfaceExpr::bin_op(
                BinOp::Sub,
                SurfaceExpr::int(0, minus.span),
                inner,
                sp,
            ));
        }

        self.parse_postfix_expr(local_vars, allow_struct_lit)
    }

    fn parse_postfix_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let mut expr = self.parse_primary_expr(local_vars, allow_struct_lit)?;
        while self.eat(&TokenKind::Dot).is_some() {
            let (field, field_span) = self.expect_ident("field name after `.`")?;
            let sp = expr.span.merge(&field_span);
            expr = SurfaceExpr::new(
                SurfaceExprKind::FieldAccess {
                    target: Box::new(expr),
                    field,
                    field_span,
                },
                sp,
            );
        }
        Ok(expr)
    }

    fn parse_primary_expr(
        &mut self,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        match self.peek().clone() {
            // Missing `~` traps on lens-only keywords in value position:
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd))
                if self.peek_next() == &TokenKind::LParen =>
            {
                let tok = self.advance();
                let kw_str = kw.as_str();
                Err(Box::new(Diagnostic::new(
                    E_PARSE_MISSING_TILDE,
                    tok.span,
                    format!(
                        "Lens construct `{kw_str}` cannot appear as a bare value expression without a leading `~` sigil."
                    ),
                )
                .with_repairs([
                    format!("Prefix `{kw_str}` with `~` (e.g., `~{kw_str}(...)`) when passing a borrow lens or assigning via `:=`"),
                    "use `let (a, b) = pair;` to destructure an owned pair value".to_string(),
                ])
                .with_blind_spot(MISSING_TILDE_BLIND_SPOT)))
            }
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd)) => {
                let tok = self.advance();
                Ok(SurfaceExpr::var(kw.as_str(), tok.span))
            }
            TokenKind::Kw(Keyword::Lens) => {
                let tok = self.advance();
                Err(Box::new(Diagnostic::new(
                    E_PARSE_MISSING_TILDE,
                    tok.span,
                    "Lens construct `lens` cannot appear as a bare value expression without a leading `~` sigil.".to_string(),
                )
                .with_repairs([
                    "Wrap the split lens literal with `~`: `~(lens (v: T) <- get { put })`".to_string(),
                ])
                .with_blind_spot(MISSING_TILDE_BLIND_SPOT)))
            }

            TokenKind::LParen => {
                let lp = self.advance();
                if let Some(rp) = self.eat(&TokenKind::RParen) {
                    return Ok(SurfaceExpr::unit(lp.span.merge(&rp.span)));
                }
                // Inside `(...)`, struct literals are always unambiguous (`allow_struct_lit = true`).
                let first = self.parse_expr(local_vars)?;
                if self.eat(&TokenKind::Comma).is_some() {
                    let mut elems = vec![first];
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        elems.push(self.parse_expr(local_vars)?);
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let rp = self.expect(&TokenKind::RParen, "`)`")?;
                    let full_sp = lp.span.merge(&rp.span);
                    let mut it = elems.into_iter().rev();
                    let mut acc = it.next().expect("at least 1");
                    for e in it {
                        let sp = e.span.merge(&acc.span);
                        acc = SurfaceExpr::pair(e, acc, sp);
                    }
                    acc.span = full_sp;
                    Ok(acc)
                } else {
                    let rp = self.expect(&TokenKind::RParen, "`)`")?;
                    let mut grouped = first;
                    grouped.span = lp.span.merge(&rp.span);
                    Ok(grouped)
                }
            }

            TokenKind::IntLit(_) => {
                let (v, sp) = self.expect_int_i64("integer literal")?;
                Ok(SurfaceExpr::int(v, sp))
            }

            TokenKind::BoolLit(b) => {
                let tok = self.advance();
                Ok(SurfaceExpr::bool_lit(b, tok.span))
            }

            TokenKind::ByteLit(bytes) => {
                let tok = self.advance();
                Ok(SurfaceExpr::bytes(bytes, tok.span))
            }

            TokenKind::ImportPathLit(raw) => {
                let tok = self.advance();
                Err(Box::new(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        tok.span,
                        format!(
                            "Unprefixed string literal `\"{raw}\"` is reserved for `import \"...\"` module paths and cannot be used as a value expression."
                        ),
                    )
                    .with_repair("Prefix the literal with b to form an immutable !Bytes slice: b\"...\"")
                    .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                ))
            }

            TokenKind::Kw(Keyword::If) => self.parse_if_expr(local_vars),
            TokenKind::Kw(Keyword::Case) => self.parse_case_expr(local_vars),
            TokenKind::Kw(Keyword::Match) => self.parse_match_expr(local_vars),
            TokenKind::Kw(Keyword::Fn) => self.parse_closure_expr(local_vars),

            // Inline `let ... in body` in expression position (`specs/001` & `specs/015` compatibility):
            TokenKind::Kw(Keyword::Let) => {
                let let_tok = self.advance();
                let mut scoped = local_vars.clone();
                if self.eat(&TokenKind::LParen).is_some() {
                    let (left, _) = self.expect_bind_ident("left pair binding")?;
                    let _ = self.expect(&TokenKind::Comma, "`,`")?;
                    let (right, _) = self.expect_bind_ident("right pair binding")?;
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                    let _ = self.expect(&TokenKind::Eq, "`=`")?;
                    if self.peek() == &TokenKind::Tilde {
                        let scrut = self.parse_lens_ref(&scoped)?;
                        let _ = self.expect_kw(Keyword::In)?;
                        if left != "_" {
                            scoped.insert(left.clone());
                        }
                        if right != "_" {
                            scoped.insert(right.clone());
                        }
                        let body = self.parse_expr_with(&scoped, allow_struct_lit)?;
                        let sp = let_tok.span.merge(&body.span);
                        return Ok(SurfaceExpr::let_pair_lens(left, right, scrut, body, sp));
                    }
                    let val = self.parse_expr(&scoped)?;
                    let _ = self.expect_kw(Keyword::In)?;
                    if left != "_" {
                        scoped.insert(left.clone());
                    }
                    if right != "_" {
                        scoped.insert(right.clone());
                    }
                    let body = self.parse_expr_with(&scoped, allow_struct_lit)?;
                    let sp = let_tok.span.merge(&body.span);
                    return Ok(SurfaceExpr::let_pair(left, right, val, body, sp));
                }
                if self.peek_is_ident_or_proj()
                    && matches!(self.peek_next(), TokenKind::LBrace | TokenKind::LParen)
                {
                    let (struct_name, struct_span) = self.expect_ident("struct name")?;
                    let type_args = if self.eat(&TokenKind::LParen).is_some() {
                        self.parse_type_arg_list(&struct_name)?.0
                    } else {
                        Vec::new()
                    };
                    let _ = self.expect(&TokenKind::LBrace, "`{` opening struct pattern")?;
                    let (fields, has_rest, rest_span) = self.parse_field_pat_list()?;
                    let _ = self.expect(&TokenKind::RBrace, "`}` closing struct pattern")?;
                    let _ = self.expect(&TokenKind::Eq, "`=`")?;
                    let scrutinee = if self.peek() == &TokenKind::Tilde {
                        SurfaceScrutinee::Lens(Box::new(self.parse_lens_ref(&scoped)?))
                    } else {
                        SurfaceScrutinee::Val(Box::new(self.parse_expr(&scoped)?))
                    };
                    let _ = self.expect_kw(Keyword::In)?;
                    for fp in &fields {
                        if fp.binding != "_" {
                            scoped.insert(fp.binding.clone());
                        }
                    }
                    let body = self.parse_expr_with(&scoped, allow_struct_lit)?;
                    let sp = let_tok.span.merge(&body.span);
                    return Ok(SurfaceExpr::new(
                        SurfaceExprKind::LetStruct {
                            struct_name,
                            struct_span,
                            type_args,
                            fields,
                            has_rest,
                            rest_span,
                            scrutinee,
                            body: Box::new(body),
                        },
                        sp,
                    ));
                }
                let (name, _) = self.expect_bind_ident("variable binding")?;
                let _ = self.expect(&TokenKind::Eq, "`=`")?;
                let val = self.parse_expr(&scoped)?;
                let _ = self.expect_kw(Keyword::In)?;
                if name != "_" {
                    scoped.insert(name.clone());
                }
                let body = self.parse_expr_with(&scoped, allow_struct_lit)?;
                let sp = let_tok.span.merge(&body.span);
                Ok(SurfaceExpr::let_in(name, val, body, sp))
            }

            TokenKind::Kw(Keyword::Inl) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LBracket, "`[` after `inl` (`inl[RightType](val)`)")?;
                let (right_ty, _) = self.parse_plain_type()?;
                let _ = self.expect(&TokenKind::RBracket, "`]`")?;
                let _ = self.expect(&TokenKind::LParen, "`(`")?;
                let val = if self.peek() == &TokenKind::RParen {
                    SurfaceExpr::unit(self.cur().span.clone())
                } else {
                    self.parse_expr(local_vars)?
                };
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                Ok(SurfaceExpr::inl(val, right_ty, kw.span.merge(&rp.span)))
            }

            TokenKind::Kw(Keyword::Inr) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LBracket, "`[` after `inr` (`inr[LeftType](val)`)")?;
                let (left_ty, _) = self.parse_plain_type()?;
                let _ = self.expect(&TokenKind::RBracket, "`]`")?;
                let _ = self.expect(&TokenKind::LParen, "`(`")?;
                let val = if self.peek() == &TokenKind::RParen {
                    SurfaceExpr::unit(self.cur().span.clone())
                } else {
                    self.parse_expr(local_vars)?
                };
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                Ok(SurfaceExpr::inr(left_ty, val, kw.span.merge(&rp.span)))
            }

            TokenKind::Kw(Keyword::None) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LBracket, "`[` after `none` (`none[PayloadType]`)")?;
                let (right_ty, _) = self.parse_plain_type()?;
                let rb = self.expect(&TokenKind::RBracket, "`]`")?;
                let sp = kw.span.merge(&rb.span);
                Ok(SurfaceExpr::inl(
                    SurfaceExpr::unit(sp.clone()),
                    right_ty,
                    sp,
                ))
            }

            TokenKind::Kw(Keyword::Some) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LParen, "`(` after `some`")?;
                let val = self.parse_expr(local_vars)?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                let sp = kw.span.merge(&rp.span);
                Ok(SurfaceExpr::inr(
                    SurfaceType::unit(kw.span),
                    val,
                    sp,
                ))
            }

            TokenKind::Kw(Keyword::Apply) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LParen, "`(` after `apply`")?;
                let func = self.parse_expr(local_vars)?;
                let _ = self.expect(&TokenKind::Comma, "`,`")?;
                let arg = self.parse_call_arg(local_vars)?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                Ok(SurfaceExpr::apply_closure(
                    func,
                    arg,
                    kw.span.merge(&rp.span),
                ))
            }

            TokenKind::Ident(name) => {
                let id_tok = self.advance();
                if self.eat(&TokenKind::ColonColon).is_some() {
                    self.parse_enum_lit_after_colons(
                        name,
                        id_tok.span,
                        Vec::new(),
                        local_vars,
                        allow_struct_lit,
                    )
                } else if allow_struct_lit && self.eat(&TokenKind::LBrace).is_some() {
                    let fields = self.parse_field_init_list(local_vars)?;
                    let rb = self.expect(&TokenKind::RBrace, "`}` closing struct literal")?;
                    let sp = id_tok.span.merge(&rb.span);
                    Ok(SurfaceExpr::new(
                        SurfaceExprKind::StructLit {
                            name,
                            name_span: id_tok.span,
                            type_args: Vec::new(),
                            fields,
                        },
                        sp,
                    ))
                } else if self.peek() == &TokenKind::LParen {
                    let after = self.peek_after_balanced_parens(self.pos).cloned();
                    if after == Some(TokenKind::ColonColon) {
                        let _ = self.advance();
                        let (type_args, _) = self.parse_type_arg_list(&name)?;
                        let _ = self.expect(
                            &TokenKind::ColonColon,
                            "`::` after generic enum type arguments",
                        )?;
                        self.parse_enum_lit_after_colons(
                            name,
                            id_tok.span,
                            type_args,
                            local_vars,
                            allow_struct_lit,
                        )
                    } else if allow_struct_lit && after == Some(TokenKind::LBrace) {
                        let _ = self.advance();
                        let (type_args, _) = self.parse_type_arg_list(&name)?;
                        let _ = self.expect(&TokenKind::LBrace, "`{` opening struct literal")?;
                        let fields = self.parse_field_init_list(local_vars)?;
                        let rb = self.expect(&TokenKind::RBrace, "`}` closing struct literal")?;
                        let sp = id_tok.span.merge(&rb.span);
                        Ok(SurfaceExpr::new(
                            SurfaceExprKind::StructLit {
                                name,
                                name_span: id_tok.span,
                                type_args,
                                fields,
                            },
                            sp,
                        ))
                    } else {
                        let _ = self.advance();
                        let mut args = self.parse_call_arg_list(local_vars)?;
                        let rp = self.expect(&TokenKind::RParen, "`)`")?;
                        let sp = id_tok.span.merge(&rp.span);
                        if local_vars.contains(&name) && args.len() == 1 {
                            let arg = args.remove(0);
                            Ok(SurfaceExpr::apply_closure(
                                SurfaceExpr::var(name, id_tok.span),
                                arg,
                                sp,
                            ))
                        } else {
                            Ok(SurfaceExpr::call(name, args, sp))
                        }
                    }
                } else {
                    Ok(SurfaceExpr::var(name, id_tok.span))
                }
            }

            TokenKind::LBrace => Ok(self.parse_block(local_vars)?.0),

            TokenKind::Tilde => Err(Box::new(Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                self.cur().span.clone(),
                "Flow lens `~...` cannot be used directly as a plain value expression unless assigned via `:=` or passed as a call argument.".to_string(),
            )
            .with_repairs([
                "Remove `~` if moving/copying the value directly".to_string(),
                "use `~target := value` to assign through the lens or pass `~x` to a procedure expecting a flow borrow parameter".to_string(),
            ])
            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT))),

            _ => Err(self.unexpected(
                "expression",
                ["Write a value expression (`x`, `42`, `f(x)`, `Struct { ... }`, `Enum::Variant`, `match ... { ... }`, `if ... { ... } else { ... }`, or `{ ... }`)".to_string()],
            )),
        }
    }

    fn parse_enum_lit_after_colons(
        &mut self,
        enum_name: String,
        enum_span: Span,
        type_args: Vec<SurfaceType>,
        local_vars: &BTreeSet<String>,
        allow_struct_lit: bool,
    ) -> ParseResult<SurfaceExpr> {
        let (variant_name, variant_span) = self.expect_ident("enum variant name after `::`")?;
        let (payload, end_span) = if self.eat(&TokenKind::LParen).is_some() {
            let mut args = Vec::new();
            while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                args.push(self.parse_expr(local_vars)?);
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let rp = self.expect(&TokenKind::RParen, "`)` closing variant arguments")?;
            (SurfaceVariantInit::Tuple(args), rp.span)
        } else if allow_struct_lit && self.eat(&TokenKind::LBrace).is_some() {
            let fields = self.parse_field_init_list(local_vars)?;
            let rb = self.expect(&TokenKind::RBrace, "`}` closing struct variant literal")?;
            (SurfaceVariantInit::Struct(fields), rb.span)
        } else {
            (SurfaceVariantInit::Unit, variant_span.clone())
        };
        let sp = enum_span.merge(&end_span);
        Ok(SurfaceExpr::new(
            SurfaceExprKind::EnumLit {
                enum_name,
                enum_span,
                type_args,
                variant_name,
                variant_span,
                payload,
            },
            sp,
        ))
    }

    fn parse_field_init_list(
        &mut self,
        local_vars: &BTreeSet<String>,
    ) -> ParseResult<Vec<SurfaceFieldInit>> {
        let mut fields = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let (f_name, f_name_span) = self.expect_ident("field name")?;
            let (value, span) = if self.eat(&TokenKind::Colon).is_some() {
                let v = self.parse_expr(local_vars)?;
                let sp = f_name_span.merge(&v.span);
                (v, sp)
            } else {
                let v = SurfaceExpr::var(f_name.clone(), f_name_span.clone());
                (v, f_name_span.clone())
            };
            fields.push(SurfaceFieldInit {
                name: f_name,
                name_span: f_name_span,
                value,
                span,
            });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Ok(fields)
    }

    fn parse_field_pat_list(
        &mut self,
    ) -> ParseResult<(Vec<SurfaceFieldPat>, bool, Option<Span>)> {
        let mut fields = Vec::new();
        if let Some(dd) = self.eat(&TokenKind::DotDot) {
            let _ = self.eat(&TokenKind::Comma);
            return Ok((fields, true, Some(dd.span)));
        }
        let mut has_rest = false;
        let mut rest_span = None;
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let (field_name, field_span) = self.expect_ident("field name in pattern")?;
            let (binding, binding_span) = if self.eat(&TokenKind::Colon).is_some() {
                self.expect_bind_ident("field binding variable")?
            } else {
                (field_name.clone(), field_span.clone())
            };
            let sp = field_span.merge(&binding_span);
            fields.push(SurfaceFieldPat {
                field_name,
                field_span,
                binding,
                binding_span,
                span: sp,
            });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
            if self.peek() == &TokenKind::RBrace {
                break;
            }
            if let Some(dd) = self.eat(&TokenKind::DotDot) {
                has_rest = true;
                rest_span = Some(dd.span);
                let _ = self.eat(&TokenKind::Comma);
                break;
            }
        }
        Ok((fields, has_rest, rest_span))
    }

    fn parse_if_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        let if_tok = self.expect_kw(Keyword::If)?;
        let cond = self.parse_expr_no_struct_lit(local_vars)?;
        let _ = self.eat_kw(Keyword::Then);
        let (then_br, then_sp) = self.parse_block(local_vars)?;
        let else_br = if self.eat_kw(Keyword::Else).is_some() {
            if self.peek() == &TokenKind::Kw(Keyword::If) {
                self.parse_if_expr(local_vars)?
            } else {
                self.parse_block(local_vars)?.0
            }
        } else {
            SurfaceExpr::unit(Span::point(&then_sp.file, then_sp.end_line, then_sp.end_col))
        };
        let sp = if_tok.span.merge(&else_br.span);
        Ok(SurfaceExpr::if_expr(cond, then_br, else_br, sp))
    }

    fn parse_case_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        let case_tok = self.expect_kw(Keyword::Case)?;
        let scrutinee_is_lens = self.peek() == &TokenKind::Tilde;
        let lens_scrut = if scrutinee_is_lens {
            Some(self.parse_lens_ref(local_vars)?)
        } else {
            None
        };
        let val_scrut = if !scrutinee_is_lens {
            Some(self.parse_expr_no_struct_lit(local_vars)?)
        } else {
            None
        };

        let _ = self.eat_kw(Keyword::Of);
        let _ = self.expect(&TokenKind::LBrace, "`{` opening `case` arms")?;

        let (left_var, left_br, right_var, right_br) = if self.eat_kw(Keyword::None).is_some() {
            let _ = self.expect(&TokenKind::FatArrow, "`=>` after `none`")?;
            let l_expr = self.parse_expr(local_vars)?;
            let _ = self.expect(&TokenKind::Comma, "`,` separating `none` and `some` arms")?;
            let _ = self.expect_kw(Keyword::Some)?;
            let _ = self.expect(&TokenKind::LParen, "`(` after `some`")?;
            let (r_var, _) = self.expect_bind_ident("`some` pattern variable")?;
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            let _ = self.expect(&TokenKind::FatArrow, "`=>`")?;
            let mut r_scope = local_vars.clone();
            if r_var != "_" {
                r_scope.insert(r_var.clone());
            }
            let r_expr = self.parse_expr(&r_scope)?;
            let _ = self.eat(&TokenKind::Comma);
            ("_".to_string(), l_expr, r_var, r_expr)
        } else {
            let _ = self.expect_kw(Keyword::Inl)?;
            let _ = self.expect(&TokenKind::LParen, "`(` after `inl`")?;
            let l_var = if self.peek() == &TokenKind::RParen {
                "_".to_string()
            } else {
                self.expect_bind_ident("`inl` pattern variable")?.0
            };
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            let _ = self.expect(&TokenKind::FatArrow, "`=>`")?;
            let mut l_scope = local_vars.clone();
            if l_var != "_" {
                l_scope.insert(l_var.clone());
            }
            let l_expr = self.parse_expr(&l_scope)?;
            let sep_ok =
                self.eat(&TokenKind::Comma).is_some() || self.eat(&TokenKind::Pipe).is_some();
            if !sep_ok {
                return Err(self.unexpected(
                    "`,` separating `inl(...)` and `inr(...)` arms",
                    ["Insert `,` before `inr(...) => ...`".to_string()],
                ));
            }
            let _ = self.expect_kw(Keyword::Inr)?;
            let _ = self.expect(&TokenKind::LParen, "`(` after `inr`")?;
            let r_var = if self.peek() == &TokenKind::RParen {
                "_".to_string()
            } else {
                self.expect_bind_ident("`inr` pattern variable")?.0
            };
            let _ = self.expect(&TokenKind::RParen, "`)`")?;
            let _ = self.expect(&TokenKind::FatArrow, "`=>`")?;
            let mut r_scope = local_vars.clone();
            if r_var != "_" {
                r_scope.insert(r_var.clone());
            }
            let r_expr = self.parse_expr(&r_scope)?;
            let _ = self.eat(&TokenKind::Comma);
            (l_var, l_expr, r_var, r_expr)
        };

        let rb = self.expect(&TokenKind::RBrace, "`}` closing `case`")?;
        let sp = case_tok.span.merge(&rb.span);
        if let Some(ls) = lens_scrut {
            Ok(SurfaceExpr::case_sum_lens(
                ls, left_var, left_br, right_var, right_br, sp,
            ))
        } else {
            Ok(SurfaceExpr::case_sum(
                val_scrut.expect("value scrutinee"),
                left_var,
                left_br,
                right_var,
                right_br,
                sp,
            ))
        }
    }

    fn parse_match_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        let match_tok = self.expect_kw(Keyword::Match)?;
        let scrutinee = if self.peek() == &TokenKind::Tilde {
            SurfaceScrutinee::Lens(Box::new(self.parse_lens_ref(local_vars)?))
        } else {
            SurfaceScrutinee::Val(Box::new(self.parse_expr_no_struct_lit(local_vars)?))
        };

        let _ = self.expect(&TokenKind::LBrace, "`{` opening `match` arms")?;
        let mut arms = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let pat = self.parse_match_pat()?;
            let _ = self.expect(&TokenKind::FatArrow, "`=>` after `match` arm pattern")?;
            let mut arm_scope = local_vars.clone();
            Self::insert_match_pat_locals(&pat, &mut arm_scope);
            let body_starts_with_brace = self.peek() == &TokenKind::LBrace;
            let body = self.parse_expr(&arm_scope)?;
            let arm_span = pat.span.merge(&body.span);
            arms.push(SurfaceMatchArm {
                pat,
                body,
                span: arm_span,
            });
            if self.eat(&TokenKind::Comma).is_none()
                && (!body_starts_with_brace || self.peek() == &TokenKind::RBrace)
            {
                break;
            }
        }

        let rb = self.expect(&TokenKind::RBrace, "`}` closing `match` expression")?;
        let sp = match_tok.span.merge(&rb.span);
        Ok(SurfaceExpr::new(
            SurfaceExprKind::Match { scrutinee, arms },
            sp,
        ))
    }

    fn parse_match_pat(&mut self) -> ParseResult<SurfaceMatchPat> {
        if let Some(us) = self.eat(&TokenKind::Underscore) {
            return Ok(SurfaceMatchPat {
                kind: SurfaceMatchPatKind::Wildcard,
                span: us.span,
            });
        }

        let (enum_name, enum_span) = self.expect_ident("enum type name or `_` in `match` arm")?;
        let type_args = if self.eat(&TokenKind::LParen).is_some() {
            self.parse_type_arg_list(&enum_name)?.0
        } else {
            Vec::new()
        };
        let _ = self.expect(&TokenKind::ColonColon, "`::` in `Enum::Variant` pattern")?;
        let (variant_name, variant_span) = self.expect_ident("enum variant name after `::`")?;

        let (payload, end_span) = if self.eat(&TokenKind::LParen).is_some() {
            let mut bindings = Vec::new();
            while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                bindings.push(self.expect_bind_ident("variant payload binding")?);
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let rp = self.expect(&TokenKind::RParen, "`)` closing tuple variant pattern")?;
            (SurfaceMatchPatPayload::Tuple(bindings), rp.span)
        } else if self.eat(&TokenKind::LBrace).is_some() {
            let (fields, has_rest, rest_span) = self.parse_field_pat_list()?;
            let rb = self.expect(&TokenKind::RBrace, "`}` closing struct variant pattern")?;
            (
                SurfaceMatchPatPayload::Struct {
                    fields,
                    has_rest,
                    rest_span,
                },
                rb.span,
            )
        } else {
            (SurfaceMatchPatPayload::Unit, variant_span.clone())
        };

        let sp = enum_span.merge(&end_span);
        Ok(SurfaceMatchPat {
            kind: SurfaceMatchPatKind::Variant {
                enum_name,
                enum_span,
                type_args,
                variant_name,
                variant_span,
                payload: Box::new(payload),
            },
            span: sp,
        })
    }

    fn insert_match_pat_locals(pat: &SurfaceMatchPat, scope: &mut BTreeSet<String>) {
        if let SurfaceMatchPatKind::Variant { payload, .. } = &pat.kind {
            match payload.as_ref() {
                SurfaceMatchPatPayload::Unit => {}
                SurfaceMatchPatPayload::Tuple(bindings) => {
                    for (b, _) in bindings {
                        if b != "_" {
                            scope.insert(b.clone());
                        }
                    }
                }
                SurfaceMatchPatPayload::Struct { fields, .. } => {
                    for fp in fields {
                        if fp.binding != "_" {
                            scope.insert(fp.binding.clone());
                        }
                    }
                }
            }
        }
    }

    fn parse_closure_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceExpr> {
        let fn_tok = self.expect_kw(Keyword::Fn)?;
        let _ = self.expect(&TokenKind::LParen, "`(` after `fn`")?;
        let (param_name, _) = self.expect_ident("closure parameter name")?;
        let _ = self.expect(&TokenKind::Colon, "`:`")?;
        let (param_ty, _) = self.parse_param_type("closure parameter type")?;
        let _ = self.expect(&TokenKind::RParen, "`)`")?;
        let _ = self.expect(&TokenKind::Arrow, "`->`")?;
        let (ret_ty, _) = self.parse_plain_type()?;
        self.reject_curried_arrow("closure return type", &ret_ty.to_string())?;

        let mut scoped = local_vars.clone();
        scoped.insert(param_name.clone());
        let (body, blk_span) = self.parse_block(&scoped)?;
        Ok(SurfaceExpr::closure(
            param_name,
            param_ty,
            ret_ty,
            body,
            fn_tok.span.merge(&blk_span),
        ))
    }

    fn parse_call_arg_list(
        &mut self,
        local_vars: &BTreeSet<String>,
    ) -> ParseResult<Vec<SurfaceCallArg>> {
        let mut args = Vec::new();
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            args.push(self.parse_call_arg(local_vars)?);
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Ok(args)
    }

    fn parse_call_arg(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceCallArg> {
        if self.peek() == &TokenKind::Tilde {
            Ok(SurfaceCallArg::Lens(self.parse_lens_ref(local_vars)?))
        } else {
            Ok(SurfaceCallArg::Val(self.parse_expr(local_vars)?))
        }
    }

    fn parse_lens_ref(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceLensExpr> {
        let tilde = self.expect(&TokenKind::Tilde, "`~` lens sigil")?;
        let mut base = self.parse_lens_base(local_vars)?;
        base.span = tilde.span.merge(&base.span);
        while self.eat(&TokenKind::Dot).is_some() {
            let (field, field_span) = self.expect_ident("field or child port name")?;
            let sp = base.span.merge(&field_span);
            base = SurfaceLensExpr::field_proj(base, field, field_span, sp);
        }
        Ok(base)
    }

    fn parse_lens_base(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceLensExpr> {
        match self.peek().clone() {
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd))
                if self.peek_next() == &TokenKind::LParen =>
            {
                let start = self.advance().span;
                let _ = self.expect(&TokenKind::LParen, "`(`")?;
                if self.peek() != &TokenKind::Tilde {
                    return Err(Box::new(Diagnostic::new(
                        E_PARSE_MISSING_TILDE,
                        self.cur().span.clone(),
                        format!(
                            "`{}` requires a `~` flow-lens argument, found {}.",
                            kw.as_str(),
                            self.cur().kind
                        ),
                    )
                    .with_repair(format!(
                        "Prefix the inner lens argument with `~`: `~{}(~pair)`",
                        kw.as_str()
                    ))
                    .with_blind_spot(MISSING_TILDE_BLIND_SPOT)));
                }
                let inner = self.parse_lens_ref(local_vars)?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                let sp = start.merge(&rp.span);
                if kw == Keyword::Fst {
                    Ok(SurfaceLensExpr::fst(inner, sp))
                } else {
                    Ok(SurfaceLensExpr::snd(inner, sp))
                }
            }
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd)) => {
                let id_tok = self.advance();
                Ok(SurfaceLensExpr::var(kw.as_str(), id_tok.span))
            }
            TokenKind::Ident(name) => {
                let id_tok = self.advance();
                if self.eat(&TokenKind::LParen).is_some() {
                    let args = self.parse_call_arg_list(local_vars)?;
                    let rp = self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(SurfaceLensExpr::call_lens(
                        name,
                        args,
                        id_tok.span.merge(&rp.span),
                    ))
                } else {
                    Ok(SurfaceLensExpr::var(name, id_tok.span))
                }
            }
            TokenKind::LParen => {
                let lp = self.advance();
                let inner = self.parse_lens_expr(local_vars)?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                Ok(SurfaceLensExpr {
                    kind: inner.kind,
                    span: lp.span.merge(&rp.span),
                })
            }
            _ => Err(self.unexpected(
                "lens target after `~` (`x`, `fst(~p)`, `snd(~p)`, `f(...)`, or `(lens ...)`)",
                ["Write a variable or lens expression after `~` (e.g., `~b`, `~f.body`, `~fst(~p)`, or `~nth_buf(~xs, i)`)".to_string()],
            )),
        }
    }

    fn parse_lens_expr(&mut self, local_vars: &BTreeSet<String>) -> ParseResult<SurfaceLensExpr> {
        match self.peek().clone() {
            TokenKind::Tilde => self.parse_lens_ref(local_vars),
            TokenKind::Kw(kw @ (Keyword::Fst | Keyword::Snd)) => {
                let start = self.advance().span;
                let _ = self.expect(&TokenKind::LParen, "`(`")?;
                if self.peek() != &TokenKind::Tilde {
                    return Err(Box::new(Diagnostic::new(
                        E_PARSE_MISSING_TILDE,
                        self.cur().span.clone(),
                        format!(
                            "`{}` requires a `~` flow-lens argument, found {}.",
                            kw.as_str(),
                            self.cur().kind
                        ),
                    )
                    .with_repair(format!(
                        "Prefix the inner lens argument with `~`: `{}(~pair)`",
                        kw.as_str()
                    ))
                    .with_blind_spot(MISSING_TILDE_BLIND_SPOT)));
                }
                let inner = self.parse_lens_ref(local_vars)?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                let sp = start.merge(&rp.span);
                if kw == Keyword::Fst {
                    Ok(SurfaceLensExpr::fst(inner, sp))
                } else {
                    Ok(SurfaceLensExpr::snd(inner, sp))
                }
            }
            TokenKind::Kw(Keyword::Lens) => {
                let kw = self.advance();
                let _ = self.expect(&TokenKind::LParen, "`(` after `lens`")?;
                let (put_var, _) = self.expect_ident("lens put variable")?;
                let _ = self.expect(&TokenKind::Colon, "`:`")?;
                let (put_ty, _) = self.parse_plain_type()?;
                let _ = self.expect(&TokenKind::RParen, "`)`")?;
                let _ = self.expect(&TokenKind::LeftArrow, "`<-` in `lens (v: T) <- get_expr`")?;
                let get_expr = self.parse_expr_no_struct_lit(local_vars)?;
                let mut put_scope = local_vars.clone();
                put_scope.insert(put_var.clone());
                let put_body = if self.eat_kw(Keyword::In).is_some() {
                    self.parse_expr(&put_scope)?
                } else {
                    self.parse_block(&put_scope)?.0
                };
                let sp = kw.span.merge(&put_body.span);
                Ok(SurfaceLensExpr::lens_lit(
                    get_expr, put_var, put_ty, put_body, sp,
                ))
            }
            TokenKind::Kw(Keyword::Let) => {
                let let_tok = self.advance();
                let _ = self.expect(&TokenKind::LParen, "`(` after `let` in lens destructuring")?;
                let (left, _) = self.expect_ident("left lens pair variable")?;
                let _ = self.expect(&TokenKind::Comma, "`,`")?;
                let (right, _) = self.expect_ident("right lens pair variable")?;
                let _ = self.expect(&TokenKind::RParen, "`)`")?;
                let _ = self.expect(&TokenKind::Eq, "`=`")?;
                if self.peek() != &TokenKind::Tilde {
                    return Err(Box::new(Diagnostic::new(
                        E_PARSE_MISSING_TILDE,
                        self.cur().span.clone(),
                        "Pair destructuring inside a lens body requires a `~` lens scrutinee.".to_string(),
                    )
                    .with_repair("Prefix the destructured lens scrutinee with `~`: `let (h, t) = ~pair; ...`")
                    .with_blind_spot(MISSING_TILDE_BLIND_SPOT)));
                }
                let scrut = self.parse_lens_ref(local_vars)?;
                self.expect_stmt_sep()?;
                let mut next_locals = local_vars.clone();
                next_locals.insert(left.clone());
                next_locals.insert(right.clone());
                let body = self.parse_lens_expr(&next_locals)?;
                let sp = let_tok.span.merge(&body.span);
                Ok(SurfaceLensExpr {
                    kind: SurfaceLensExprKind::LetPairLens {
                        left,
                        right,
                        scrutinee: Box::new(scrut),
                        body: Box::new(body),
                    },
                    span: sp,
                })
            }
            TokenKind::Kw(Keyword::If) => {
                let if_tok = self.expect_kw(Keyword::If)?;
                let cond = self.parse_expr_no_struct_lit(local_vars)?;
                let _ = self.eat_kw(Keyword::Then);
                let then_lens = if self.eat(&TokenKind::LBrace).is_some() {
                    let l = self.parse_lens_expr(local_vars)?;
                    let _ = self.expect(&TokenKind::RBrace, "`}`")?;
                    l
                } else {
                    self.parse_lens_expr(local_vars)?
                };
                let _ = self.expect_kw(Keyword::Else)?;
                let else_lens = if self.eat(&TokenKind::LBrace).is_some() {
                    let l = self.parse_lens_expr(local_vars)?;
                    let _ = self.expect(&TokenKind::RBrace, "`}`")?;
                    l
                } else {
                    self.parse_lens_expr(local_vars)?
                };
                let sp = if_tok.span.merge(&else_lens.span);
                Ok(SurfaceLensExpr::if_lens(cond, then_lens, else_lens, sp))
            }
            _ => Err(Box::new(Diagnostic::new(
                E_PARSE_MISSING_TILDE,
                self.cur().span.clone(),
                format!(
                    "Expected flow lens expression (`~x`, `lens (...) <- ...`, `let (a, b) = ~...`, or `if ... {{ ~a }} else {{ ~b }}`), found {}.",
                    self.cur().kind
                ),
            )
            .with_repair("Prefix returned or borrowed lens targets with `~` (e.g., `~h` or `~nth_buf(~t, i - 1)`)")
            .with_blind_spot(MISSING_TILDE_BLIND_SPOT))),
        }
    }

    // =========================================================================
    // §3.5 Reactor & Reaction Declarations (`Reactor⁰`)
    // =========================================================================

    fn parse_reactor_decl(&mut self) -> ParseResult<(SurfaceReactorDecl, Span)> {
        let r_tok = self.expect_kw(Keyword::Reactor)?;
        let (name, name_span) = self.expect_ident("reactor name")?;
        let _ = self.expect(&TokenKind::LBrace, "`{`")?;

        let mut state: Option<SurfaceStateDecl> = None;
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut actions = Vec::new();
        let mut children = Vec::new();
        let mut connections = Vec::new();
        let mut invariants = Vec::new();
        let mut decreases: Option<(VarExpr, Span)> = None;
        let mut reactions = Vec::new();

        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            match self.peek() {
                TokenKind::Kw(Keyword::State) => {
                    let st_tok = self.advance();
                    if state.is_some() {
                        return Err(Box::new(Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            st_tok.span,
                            format!("Reactor `{name}` declares multiple `state` fields (`Reactor⁰` uses a single carrier `state s : T;`)."),
                        )
                        .with_repair("Combine multiple state components into a `struct` or product type `state s : A * B;`")
                        .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
                    }
                    let (s_name, _) = self.expect_ident("state variable name")?;
                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                    let (s_ty, _) = self.parse_plain_type()?;
                    self.reject_curried_arrow("reactor state type", &s_ty.to_string())?;
                    let init_expr = if self.eat(&TokenKind::Eq).is_some() {
                        Some(self.parse_expr(&BTreeSet::new())?)
                    } else {
                        None
                    };
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    state = Some(SurfaceStateDecl {
                        name: s_name,
                        ty: s_ty,
                        init_expr,
                        span: st_tok.span.merge(&semi.span),
                    });
                }
                TokenKind::Kw(Keyword::Input) => {
                    let kw = self.advance();
                    let (p_name, _) = self.expect_ident("input port name")?;
                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                    let (p_ty, _) = self.parse_plain_type()?;
                    self.reject_curried_arrow("input port type", &p_ty.to_string())?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    inputs.push(SurfacePortDecl {
                        name: p_name,
                        ty: p_ty,
                        span: kw.span.merge(&semi.span),
                    });
                }
                TokenKind::Kw(Keyword::Output) => {
                    let kw = self.advance();
                    let (p_name, _) = self.expect_ident("output port name")?;
                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                    let (p_ty, _) = self.parse_plain_type()?;
                    self.reject_curried_arrow("output port type", &p_ty.to_string())?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    outputs.push(SurfacePortDecl {
                        name: p_name,
                        ty: p_ty,
                        span: kw.span.merge(&semi.span),
                    });
                }
                TokenKind::Kw(Keyword::Logical | Keyword::Physical) => {
                    let is_logical = self.peek() == &TokenKind::Kw(Keyword::Logical);
                    let orig_tok = self.advance();
                    let _ = self.expect_kw(Keyword::Action)?;
                    let (a_name, _) = self.expect_ident("action name")?;
                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                    let (a_ty, _) = self.parse_plain_type()?;
                    self.reject_curried_arrow("action payload type", &a_ty.to_string())?;

                    let mut min_delay = 0u64;
                    let mut min_spacing = 0u64;
                    let mut policy = SpacingPolicy::Defer;
                    let mut capacity: Option<usize> = None;
                    let mut seen_min_delay = false;
                    let mut seen_min_spacing = false;
                    let mut seen_policy = false;
                    let mut seen_capacity = false;

                    if self.eat(&TokenKind::LBracket).is_some() {
                        while self.peek() != &TokenKind::RBracket && self.peek() != &TokenKind::Eof
                        {
                            match self.peek() {
                                TokenKind::Kw(Keyword::MinDelay) => {
                                    let attr_tok = self.advance();
                                    if seen_min_delay {
                                        return Err(Box::new(
                                            Diagnostic::new(
                                                E_PARSE_UNEXPECTED_TOKEN,
                                                attr_tok.span,
                                                format!("Duplicate `min_delay` attribute on action `{a_name}`."),
                                            )
                                            .with_repair("Specify `min_delay` at most once inside `[ ... ]`")
                                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                                        ));
                                    }
                                    seen_min_delay = true;
                                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                                    min_delay = self.expect_int_u64("`min_delay`")?.0;
                                }
                                TokenKind::Kw(Keyword::MinSpacing) => {
                                    let attr_tok = self.advance();
                                    if seen_min_spacing {
                                        return Err(Box::new(
                                            Diagnostic::new(
                                                E_PARSE_UNEXPECTED_TOKEN,
                                                attr_tok.span,
                                                format!("Duplicate `min_spacing` attribute on action `{a_name}`."),
                                            )
                                            .with_repair("Specify `min_spacing` at most once inside `[ ... ]`")
                                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                                        ));
                                    }
                                    seen_min_spacing = true;
                                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                                    min_spacing = self.expect_int_u64("`min_spacing`")?.0;
                                }
                                TokenKind::Kw(Keyword::Policy) => {
                                    let attr_tok = self.advance();
                                    if seen_policy {
                                        return Err(Box::new(
                                            Diagnostic::new(
                                                E_PARSE_UNEXPECTED_TOKEN,
                                                attr_tok.span,
                                                format!("Duplicate `policy` attribute on action `{a_name}`."),
                                            )
                                            .with_repair("Specify `policy` at most once inside `[ ... ]`")
                                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                                        ));
                                    }
                                    seen_policy = true;
                                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                                    policy = match self.peek() {
                                        TokenKind::Kw(Keyword::Defer) => {
                                            let _ = self.advance();
                                            SpacingPolicy::Defer
                                        }
                                        TokenKind::Kw(Keyword::Drop) => {
                                            let _ = self.advance();
                                            SpacingPolicy::Drop
                                        }
                                        TokenKind::Kw(Keyword::Replace) => {
                                            let _ = self.advance();
                                            SpacingPolicy::Replace
                                        }
                                        _ => {
                                            return Err(self.unexpected(
                                                "spacing policy (`Defer`, `Drop`, or `Replace`)",
                                                ["Specify `policy: Defer`, `policy: Drop`, or `policy: Replace`".to_string()],
                                            ));
                                        }
                                    };
                                }
                                TokenKind::Ident(s) if s == "capacity" => {
                                    let attr_tok = self.advance();
                                    if seen_capacity {
                                        return Err(Box::new(
                                            Diagnostic::new(
                                                E_PARSE_UNEXPECTED_TOKEN,
                                                attr_tok.span,
                                                format!("Duplicate `capacity` attribute on action `{a_name}`."),
                                            )
                                            .with_repair("Specify `capacity` at most once inside `[ ... ]`")
                                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                                        ));
                                    }
                                    seen_capacity = true;
                                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                                    let (raw_cap, cap_sp) = self.expect_int_u64("`capacity`")?;
                                    let cap_usize = usize::try_from(raw_cap).map_err(|_| {
                                        Box::new(
                                            Diagnostic::new(
                                                E_PARSE_UNEXPECTED_TOKEN,
                                                cap_sp,
                                                format!("Action capacity `{raw_cap}` exceeds platform `usize` range."),
                                            )
                                            .with_repair("Specify a bounded positive queue capacity such as `capacity: 64`")
                                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                                        )
                                    })?;
                                    capacity = Some(cap_usize);
                                }
                                _ => {
                                    return Err(self.unexpected(
                                        "action attribute (`min_delay`, `min_spacing`, `policy`, or `capacity`)",
                                        ["Use `[min_delay: 0, min_spacing: 0, policy: Defer, capacity: 64]`".to_string()],
                                    ));
                                }
                            }
                            if self.eat(&TokenKind::Comma).is_none() {
                                break;
                            }
                        }
                        let _ = self.expect(&TokenKind::RBracket, "`]`")?;
                    }

                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    let sp = orig_tok.span.merge(&semi.span);
                    actions.push(SurfaceActionDecl {
                        name: a_name,
                        is_logical,
                        payload_ty: a_ty,
                        min_delay,
                        min_spacing,
                        policy,
                        capacity,
                        span: sp,
                    });
                }
                TokenKind::Kw(Keyword::Child) => {
                    let kw = self.advance();
                    let (inst_name, _) = self.expect_ident("child instance name")?;
                    let _ = self.expect(&TokenKind::Eq, "`=`")?;
                    let (reactor_ty, _) = self.expect_ident("child reactor type")?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    children.push(ChildDecl::new(
                        inst_name,
                        reactor_ty,
                        kw.span.merge(&semi.span),
                    ));
                }
                TokenKind::Kw(Keyword::Connect) => {
                    let kw = self.advance();
                    let (src, _) = self.parse_port_ref()?;
                    let _ = self.expect(&TokenKind::Arrow, "`->` in `connect src -> dst;`")?;
                    let (dst, _) = self.parse_port_ref()?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    connections.push(Connection::new(src, dst, kw.span.merge(&semi.span)));
                }
                TokenKind::Kw(Keyword::Invariant) => {
                    let kw = self.advance();
                    let raw_atoms = self.parse_rel_formula()?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    let mapped: Vec<RelAtom> = raw_atoms
                        .into_iter()
                        .map(|a| Self::map_rel_atom(a, ContractTargetCtx::ReactorInvariant))
                        .collect();
                    invariants.push(SurfaceInvariant {
                        atoms: mapped,
                        span: kw.span.merge(&semi.span),
                    });
                }
                TokenKind::Kw(Keyword::Decreases) => {
                    let kw = self.advance();
                    if decreases.is_some() {
                        return Err(Box::new(
                            Diagnostic::new(
                                E_PARSE_UNEXPECTED_TOKEN,
                                kw.span,
                                format!("Duplicate `decreases` clause on reactor `{name}`."),
                            )
                            .with_repair(
                                "Combine termination measures into a single `decreases` clause",
                            )
                            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT),
                        ));
                    }
                    let raw_vexpr = self.parse_var_expr()?;
                    let semi = self.expect(&TokenKind::Semi, "`;`")?;
                    let mapped = Self::map_var_expr(raw_vexpr, ContractTargetCtx::ReactorInvariant);
                    decreases = Some((mapped, kw.span.merge(&semi.span)));
                }
                TokenKind::Kw(Keyword::Reaction) => {
                    reactions.push(self.parse_reaction_decl()?);
                }
                _ => {
                    return Err(self.unexpected(
                        "reactor member (`state`, `input`, `output`, `logical action`, `physical action`, `child`, `connect`, `invariant`, `decreases`, or `reaction`)",
                        [format!("Close `reactor {name}` with `}}` or add a valid reactor member declaration")],
                    ));
                }
            }
        }

        let rb = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((
            SurfaceReactorDecl {
                name,
                state,
                inputs,
                outputs,
                actions,
                children,
                connections,
                invariants,
                decreases,
                reactions,
                span: r_tok.span.merge(&rb.span),
            },
            name_span,
        ))
    }

    fn parse_port_ref(&mut self) -> ParseResult<(PortRef, Span)> {
        let (first, s1) = self.expect_ident("port or child name")?;
        if self.eat(&TokenKind::Dot).is_some() {
            let (port, s2) = self.expect_ident("port name")?;
            Ok((PortRef::child(first, port), s1.merge(&s2)))
        } else {
            Ok((PortRef::local(first), s1))
        }
    }

    fn parse_reaction_decl(&mut self) -> ParseResult<SurfaceReactionDecl> {
        let rxn_tok = self.expect_kw(Keyword::Reaction)?;
        let (name, _) = self.expect_ident("reaction name")?;

        let priority = if self.eat_kw(Keyword::Stateless).is_some() {
            Priority::Stateless
        } else if self.eat_kw(Keyword::Priority).is_some() {
            let (raw_k, sp) = self.expect_int_u64("reaction priority")?;
            let k = u32::try_from(raw_k).map_err(|_| {
                Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    sp,
                    format!("Reaction priority `{raw_k}` exceeds 32-bit range."),
                )
                .with_repair("Use a small positive integer priority `1`, `2`, `3`, ...")
                .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)
            })?;
            Priority::Ordered(k)
        } else {
            return Err(self.unexpected(
                "`priority <k>` or `stateless` after reaction name",
                [format!(
                    "Specify `reaction {name} priority 1 (...) -> 1` or `reaction {name} stateless (...) -> 1`"
                )],
            ));
        };

        let _ = self.expect(&TokenKind::LParen, "`(` opening reaction clauses")?;

        let mut state_clause = None;
        let mut triggers = Vec::new();
        let mut sources = Vec::new();
        let mut effects = Vec::new();
        let mut actions = Vec::new();

        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            match self.peek() {
                TokenKind::Kw(Keyword::State) => {
                    let kw = self.advance();
                    let _ = self.expect(&TokenKind::Colon, "`:` after `state`")?;
                    let (st_var, _) = self.expect_ident("reaction state variable")?;
                    let _ = self.expect(&TokenKind::Colon, "`:`")?;
                    let (ft, ft_sp) = self.parse_flow_type("reaction `state` flow type")?;
                    state_clause = Some((st_var, ft, kw.span.merge(&ft_sp)));
                }
                TokenKind::Kw(Keyword::Triggers) => {
                    let _ = self.advance();
                    let _ = self.expect(&TokenKind::Colon, "`:` after `triggers`")?;
                    let _ = self.expect(&TokenKind::LParen, "`(`")?;
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        triggers.push(self.parse_trig_binding()?);
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                }
                TokenKind::Kw(Keyword::Sources) => {
                    let _ = self.advance();
                    let _ = self.expect(&TokenKind::Colon, "`:` after `sources`")?;
                    let _ = self.expect(&TokenKind::LParen, "`(`")?;
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        let (v_name, s1) = self.expect_ident("source binding variable")?;
                        let _ = self.expect(&TokenKind::Colon, "`:`")?;
                        let (port, mut s2) = self.parse_port_ref()?;
                        let mut annot_ty = None;
                        if self.eat(&TokenKind::Colon).is_some() {
                            let _ = self.expect_kw(Keyword::Maybe)?;
                            let _ = self.expect(&TokenKind::LParen, "`(`")?;
                            let (pt, _) = self.parse_plain_type()?;
                            s2 = self.expect(&TokenKind::RParen, "`)`")?.span;
                            annot_ty = Some(pt);
                        }
                        sources.push((SourceBinding::new(v_name, port, s1.merge(&s2)), annot_ty));
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                }
                TokenKind::Kw(Keyword::Effects) => {
                    let _ = self.advance();
                    let _ = self.expect(&TokenKind::Colon, "`:` after `effects`")?;
                    let _ = self.expect(&TokenKind::LParen, "`(`")?;
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        let (port, s1) = self.parse_port_ref()?;
                        let _ = self.expect(&TokenKind::Colon, "`:`")?;
                        let mode = match self.peek() {
                            TokenKind::Kw(Keyword::OutLin) => {
                                let _ = self.advance();
                                EffectMode::OutLin
                            }
                            TokenKind::Kw(Keyword::OutShare) => {
                                let _ = self.advance();
                                EffectMode::OutShare
                            }
                            _ => {
                                return Err(self.unexpected(
                                    "`OutLin(T)` or `OutShare(T)` in `effects`",
                                    [format!("Annotate `{port}` as `{port} : OutLin(T)` or `{port} : OutShare(T)`")],
                                ));
                            }
                        };
                        let _ = self.expect(&TokenKind::LParen, "`(`")?;
                        let (payload_ty, _) = self.parse_plain_type()?;
                        let rp = self.expect(&TokenKind::RParen, "`)`")?;
                        effects.push(SurfaceEffect {
                            port,
                            mode,
                            payload_ty,
                            span: s1.merge(&rp.span),
                        });
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                }
                TokenKind::Kw(Keyword::Actions) => {
                    let _ = self.advance();
                    let _ = self.expect(&TokenKind::Colon, "`:` after `actions`")?;
                    let _ = self.expect(&TokenKind::LParen, "`(`")?;
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        let (act_name, s1) = self.expect_ident("action name")?;
                        let _ = self.expect(&TokenKind::Colon, "`:`")?;
                        let _ = self.expect_kw(Keyword::ActCap)?;
                        let _ = self.expect(&TokenKind::LParen, "`(`")?;
                        let (payload_ty, _) = self.parse_plain_type()?;
                        let rp = self.expect(&TokenKind::RParen, "`)`")?;
                        actions.push(SurfaceActionCap {
                            action: act_name,
                            payload_ty,
                            span: s1.merge(&rp.span),
                        });
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let _ = self.expect(&TokenKind::RParen, "`)`")?;
                }
                _ => {
                    return Err(self.unexpected(
                        "reaction clause (`state`, `triggers`, `sources`, `effects`, or `actions`)",
                        ["Specify `triggers: (...)` and optional `state`, `sources`, `effects`, `actions` clauses".to_string()],
                    ));
                }
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }

        let _ = self.expect(&TokenKind::RParen, "`)` closing reaction clauses")?;
        let _ = self.expect(&TokenKind::Arrow, "`->`")?;
        let (ret_ty, ret_sp) = self.parse_plain_type()?;
        self.reject_curried_arrow("reaction return type", &ret_ty.to_string())?;
        if !ret_ty.is_unit() {
            return Err(Box::new(Diagnostic::new(
                E_PARSE_UNEXPECTED_TOKEN,
                ret_sp,
                format!("Reaction `{name}` must return unit `1`, found `{ret_ty}`."),
            )
            .with_repair(format!("Change reaction `{name}` return type to `-> 1`"))
            .with_blind_spot(UNEXPECTED_TOKEN_BLIND_SPOT)));
        }

        let mut rxn_locals = BTreeSet::new();
        if let Some((ref st_var, _, _)) = state_clause {
            rxn_locals.insert(st_var.clone());
        }
        for tb in &triggers {
            if let SurfaceTrigger::Bound {
                var: Some(ref v), ..
            } = tb
            {
                if v != "_" {
                    rxn_locals.insert(v.clone());
                }
            }
        }
        for (sb, _) in &sources {
            rxn_locals.insert(sb.param_reg.clone());
        }

        let (body, blk_span) = self.parse_block(&rxn_locals)?;
        Ok(SurfaceReactionDecl {
            name,
            priority,
            state_clause,
            triggers,
            sources,
            effects,
            actions,
            body,
            span: rxn_tok.span.merge(&blk_span),
        })
    }

    fn parse_trig_binding(&mut self) -> ParseResult<SurfaceTrigger> {
        if let Some(tok) = self.eat_kw(Keyword::Startup) {
            return Ok(SurfaceTrigger::Startup(tok.span));
        }
        if let Some(tok) = self.eat_kw(Keyword::Shutdown) {
            return Ok(SurfaceTrigger::Shutdown(tok.span));
        }

        // Lookahead for `BindIdent ":" PortRef`:
        if matches!(self.peek(), TokenKind::Ident(_) | TokenKind::Underscore)
            && self.peek_next() == &TokenKind::Colon
        {
            let (bind_var, s1) = self.expect_bind_ident("trigger payload variable")?;
            let _ = self.expect(&TokenKind::Colon, "`:`")?;
            let (target, s2) = self.parse_port_ref()?;
            let var_opt = if bind_var == "_" {
                None
            } else {
                Some(bind_var)
            };
            return Ok(SurfaceTrigger::Bound {
                var: var_opt,
                target,
                span: s1.merge(&s2),
            });
        }

        let (target, sp) = self.parse_port_ref()?;
        Ok(SurfaceTrigger::Bound {
            var: None,
            target,
            span: sp,
        })
    }
}

#[derive(Clone, Debug)]
enum RawContractClause {
    Requires(Vec<RelAtom>, Span),
    Ensures(Vec<RelAtom>, Span),
    Decreases(VarExpr, Span),
}

impl RawContractClause {
    fn span(&self) -> &Span {
        match self {
            Self::Requires(_, s) | Self::Ensures(_, s) | Self::Decreases(_, s) => s,
        }
    }
}

#[derive(Clone, Debug)]
enum RelExprPiece {
    Lin(LinTerm),
    VarDiff(String, String, Span),
}
