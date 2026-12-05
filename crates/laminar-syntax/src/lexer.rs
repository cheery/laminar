//! Stateless UTF-8 `.lam` lexer with exact 1-based Unicode scalar (`char`)
//! [`Span`] coordinates (`specs/004-surface-and-pipeline.md` §2).

use std::fmt;

use laminar_core::{Diagnostic, Span};

use crate::E_PARSE_UNEXPECTED_TOKEN;

/// Reserved keywords of `.lam` (`specs/004-surface-and-pipeline.md` §2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keyword {
    ActCap,
    Action,
    Actions,
    Apply,
    Assert,
    AssertCmp,
    Bool,
    Case,
    Child,
    Connect,
    Decreases,
    Defer,
    Drop,
    Effects,
    Else,
    Ensures,
    Extern,
    Fn,
    Fst,
    If,
    In,
    Inl,
    Input,
    Inr,
    Int,
    Invariant,
    Lens,
    Let,
    Logical,
    Maybe,
    MinDelay,
    MinSpacing,
    None,
    Of,
    OutLin,
    OutShare,
    Output,
    Physical,
    Policy,
    Post,
    Priority,
    Proc,
    Reactor,
    Reaction,
    Replace,
    Requires,
    Result,
    Shutdown,
    Snd,
    Some,
    Sources,
    Startup,
    State,
    Stateless,
    Then,
    Triggers,
}

impl Keyword {
    /// Parses an exact case-sensitive reserved keyword (excluding `true`/`false`,
    /// which map directly to [`TokenKind::BoolLit`]).
    pub fn from_ident(s: &str) -> Option<Self> {
        match s {
            "ActCap" => Some(Self::ActCap),
            "action" => Some(Self::Action),
            "actions" => Some(Self::Actions),
            "apply" => Some(Self::Apply),
            "assert" => Some(Self::Assert),
            "assert_cmp" => Some(Self::AssertCmp),
            "Bool" => Some(Self::Bool),
            "case" => Some(Self::Case),
            "child" => Some(Self::Child),
            "connect" => Some(Self::Connect),
            "decreases" => Some(Self::Decreases),
            "Defer" => Some(Self::Defer),
            "Drop" => Some(Self::Drop),
            "effects" => Some(Self::Effects),
            "else" => Some(Self::Else),
            "ensures" => Some(Self::Ensures),
            "extern" => Some(Self::Extern),
            "fn" => Some(Self::Fn),
            "fst" => Some(Self::Fst),
            "if" => Some(Self::If),
            "in" => Some(Self::In),
            "inl" => Some(Self::Inl),
            "input" => Some(Self::Input),
            "inr" => Some(Self::Inr),
            "Int" => Some(Self::Int),
            "invariant" => Some(Self::Invariant),
            "lens" => Some(Self::Lens),
            "let" => Some(Self::Let),
            "logical" => Some(Self::Logical),
            "Maybe" => Some(Self::Maybe),
            "min_delay" => Some(Self::MinDelay),
            "min_spacing" => Some(Self::MinSpacing),
            "none" => Some(Self::None),
            "of" => Some(Self::Of),
            "OutLin" => Some(Self::OutLin),
            "OutShare" => Some(Self::OutShare),
            "output" => Some(Self::Output),
            "physical" => Some(Self::Physical),
            "policy" => Some(Self::Policy),
            "post" => Some(Self::Post),
            "priority" => Some(Self::Priority),
            "proc" => Some(Self::Proc),
            "reactor" => Some(Self::Reactor),
            "reaction" => Some(Self::Reaction),
            "Replace" => Some(Self::Replace),
            "requires" => Some(Self::Requires),
            "result" => Some(Self::Result),
            "shutdown" => Some(Self::Shutdown),
            "snd" => Some(Self::Snd),
            "some" => Some(Self::Some),
            "sources" => Some(Self::Sources),
            "startup" => Some(Self::Startup),
            "state" => Some(Self::State),
            "stateless" => Some(Self::Stateless),
            "then" => Some(Self::Then),
            "triggers" => Some(Self::Triggers),
            _ => None,
        }
    }

    /// Canonical source spelling of this keyword.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ActCap => "ActCap",
            Self::Action => "action",
            Self::Actions => "actions",
            Self::Apply => "apply",
            Self::Assert => "assert",
            Self::AssertCmp => "assert_cmp",
            Self::Bool => "Bool",
            Self::Case => "case",
            Self::Child => "child",
            Self::Connect => "connect",
            Self::Decreases => "decreases",
            Self::Defer => "Defer",
            Self::Drop => "Drop",
            Self::Effects => "effects",
            Self::Else => "else",
            Self::Ensures => "ensures",
            Self::Extern => "extern",
            Self::Fn => "fn",
            Self::Fst => "fst",
            Self::If => "if",
            Self::In => "in",
            Self::Inl => "inl",
            Self::Input => "input",
            Self::Inr => "inr",
            Self::Int => "Int",
            Self::Invariant => "invariant",
            Self::Lens => "lens",
            Self::Let => "let",
            Self::Logical => "logical",
            Self::Maybe => "Maybe",
            Self::MinDelay => "min_delay",
            Self::MinSpacing => "min_spacing",
            Self::None => "none",
            Self::Of => "of",
            Self::OutLin => "OutLin",
            Self::OutShare => "OutShare",
            Self::Output => "output",
            Self::Physical => "physical",
            Self::Policy => "policy",
            Self::Post => "post",
            Self::Priority => "priority",
            Self::Proc => "proc",
            Self::Reactor => "reactor",
            Self::Reaction => "reaction",
            Self::Replace => "Replace",
            Self::Requires => "requires",
            Self::Result => "result",
            Self::Shutdown => "shutdown",
            Self::Snd => "snd",
            Self::Some => "some",
            Self::Sources => "sources",
            Self::Startup => "startup",
            Self::State => "state",
            Self::Stateless => "stateless",
            Self::Then => "then",
            Self::Triggers => "triggers",
        }
    }
}

/// Lexical token categories of `.lam` (`specs/004-surface-and-pipeline.md` §2.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Kw(Keyword),
    Underscore,
    Ident(String),
    IntLit(u64),
    BoolLit(bool),
    // Two-character operators:
    Arrow,     // ->
    LeftArrow, // <-
    FatArrow,  // =>
    ColonEq,   // :=
    EqEq,      // ==
    BangEq,    // !=
    LtEq,      // <=
    GtEq,      // >=
    AmpAmp,    // &&
    PipePipe,  // ||
    // Single-character delimiters & operators:
    LParen,    // (
    RParen,    // )
    LBrace,    // {
    RBrace,    // }
    LBracket,  // [
    RBracket,  // ]
    Comma,     // ,
    Semi,      // ;
    Colon,     // :
    Dot,       // .
    Tilde,     // ~
    Bang,      // !
    Plus,      // +
    Minus,     // -
    Star,      // *
    Slash,     // /
    Lt,        // <
    Gt,        // >
    Eq,        // =
    Pipe,      // |
    // Mathematical Unicode synonyms:
    TensorSym, // ⊗
    SumSym,    // ⊕
    AndSym,    // ∧
    Eof,
}

impl fmt::Display for TokenKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kw(kw) => write!(f, "`{}`", kw.as_str()),
            Self::Underscore => f.write_str("`_`"),
            Self::Ident(s) => write!(f, "identifier `{s}`"),
            Self::IntLit(n) => write!(f, "integer literal `{n}`"),
            Self::BoolLit(b) => write!(f, "`{b}`"),
            Self::Arrow => f.write_str("`->`"),
            Self::LeftArrow => f.write_str("`<-`"),
            Self::FatArrow => f.write_str("`=>`"),
            Self::ColonEq => f.write_str("`:=`"),
            Self::EqEq => f.write_str("`==`"),
            Self::BangEq => f.write_str("`!=`"),
            Self::LtEq => f.write_str("`<=`"),
            Self::GtEq => f.write_str("`>=`"),
            Self::AmpAmp => f.write_str("`&&`"),
            Self::PipePipe => f.write_str("`||`"),
            Self::LParen => f.write_str("`(`"),
            Self::RParen => f.write_str("`)`"),
            Self::LBrace => f.write_str("`{`"),
            Self::RBrace => f.write_str("`}`"),
            Self::LBracket => f.write_str("`[`"),
            Self::RBracket => f.write_str("`]`"),
            Self::Comma => f.write_str("`,`"),
            Self::Semi => f.write_str("`;`"),
            Self::Colon => f.write_str("`:`"),
            Self::Dot => f.write_str("`.`"),
            Self::Tilde => f.write_str("`~`"),
            Self::Bang => f.write_str("`!`"),
            Self::Plus => f.write_str("`+`"),
            Self::Minus => f.write_str("`-`"),
            Self::Star => f.write_str("`*`"),
            Self::Slash => f.write_str("`/`"),
            Self::Lt => f.write_str("`<`"),
            Self::Gt => f.write_str("`>`"),
            Self::Eq => f.write_str("`=`"),
            Self::Pipe => f.write_str("`|`"),
            Self::TensorSym => f.write_str("`⊗`"),
            Self::SumSym => f.write_str("`⊕`"),
            Self::AndSym => f.write_str("`∧`"),
            Self::Eof => f.write_str("end of file"),
        }
    }
}

/// Spanned lexical token with original source slice coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub byte_start: usize,
    pub byte_end: usize,
}

struct CharCursor<'a> {
    file: &'a str,
    src: &'a str,
    byte_pos: usize,
    line: u32,
    col: u32,
}

impl<'a> CharCursor<'a> {
    fn new(file: &'a str, src: &'a str) -> Self {
        Self {
            file,
            src,
            byte_pos: 0,
            line: 1,
            col: 1,
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.byte_pos..].chars().next()
    }

    fn peek_second(&self) -> Option<char> {
        let mut it = self.src[self.byte_pos..].chars();
        let _ = it.next()?;
        it.next()
    }

    fn advance(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.byte_pos += ch.len_utf8();
        if ch == '\r' {
            if self.peek() == Some('\n') {
                self.byte_pos += 1;
            }
            self.line += 1;
            self.col = 1;
            Some('\n')
        } else if ch == '\n' {
            self.line += 1;
            self.col = 1;
            Some('\n')
        } else {
            self.col += 1;
            Some(ch)
        }
    }

    fn span_from(&self, start_line: u32, start_col: u32) -> Span {
        Span::new(self.file, start_line, start_col, self.line, self.col)
    }

    fn point_span(&self) -> Span {
        Span::point(self.file, self.line, self.col)
    }
}

/// Lexes UTF-8 `.lam` `source` into a flat sequence of [`Token`]s terminated by
/// [`TokenKind::Eof`].
pub fn lex(file: &str, source: &str) -> Result<Vec<Token>, Vec<Diagnostic>> {
    let mut cur = CharCursor::new(file, source);
    let mut tokens = Vec::new();
    let mut diags = Vec::new();

    while let Some(ch) = cur.peek() {
        // 1. Whitespace:
        if matches!(ch, ' ' | '\t' | '\r' | '\n') {
            let _ = cur.advance();
            continue;
        }

        // 2. Line comments `// ...`:
        if ch == '/' && cur.peek_second() == Some('/') {
            let _ = cur.advance();
            let _ = cur.advance();
            while let Some(c) = cur.peek() {
                if c == '\n' || c == '\r' {
                    break;
                }
                let _ = cur.advance();
            }
            continue;
        }

        let start_byte = cur.byte_pos;
        let start_line = cur.line;
        let start_col = cur.col;

        // 3. Identifiers, `_`, `true`/`false`, and reserved keywords:
        if ch.is_ascii_alphabetic() || ch == '_' {
            let _ = cur.advance();
            while let Some(nxt) = cur.peek() {
                if nxt.is_ascii_alphanumeric() || nxt == '_' {
                    let _ = cur.advance();
                } else {
                    break;
                }
            }
            let end_byte = cur.byte_pos;
            let span = cur.span_from(start_line, start_col);
            let slice = &source[start_byte..end_byte];
            let kind = match slice {
                "_" => TokenKind::Underscore,
                "true" => TokenKind::BoolLit(true),
                "false" => TokenKind::BoolLit(false),
                _ => {
                    if let Some(kw) = Keyword::from_ident(slice) {
                        TokenKind::Kw(kw)
                    } else {
                        TokenKind::Ident(slice.to_string())
                    }
                }
            };
            tokens.push(Token {
                kind,
                span,
                byte_start: start_byte,
                byte_end: end_byte,
            });
            continue;
        }

        // 4. Unsigned decimal integer literals `0 | [1-9][0-9]*`:
        if ch.is_ascii_digit() {
            let _ = cur.advance();
            while let Some(nxt) = cur.peek() {
                if nxt.is_ascii_digit() {
                    let _ = cur.advance();
                } else {
                    break;
                }
            }
            let end_byte = cur.byte_pos;
            let span = cur.span_from(start_line, start_col);
            let slice = &source[start_byte..end_byte];
            if slice.len() > 1 && slice.starts_with('0') {
                diags.push(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        span,
                        format!("Leading zero in integer literal `{slice}` is not permitted."),
                    )
                    .with_repair(format!(
                        "Remove leading zeros from integer literal `{}`",
                        slice.trim_start_matches('0').max("0")
                    )),
                );
                continue;
            }
            match slice.parse::<u64>() {
                Ok(val) => tokens.push(Token {
                    kind: TokenKind::IntLit(val),
                    span,
                    byte_start: start_byte,
                    byte_end: end_byte,
                }),
                Err(_) => {
                    diags.push(
                        Diagnostic::new(
                            E_PARSE_UNEXPECTED_TOKEN,
                            span,
                            format!("Integer literal `{slice}` overflows 64-bit unsigned range."),
                        )
                        .with_repair("Use a 64-bit integer constant within `0..=9223372036854775807`"),
                    );
                }
            }
            continue;
        }

        // 5. Operators, delimiters, and Unicode mathematical synonyms:
        let second = cur.peek_second();
        let two_char = match (ch, second) {
            ('-', Some('>')) => Some(TokenKind::Arrow),
            ('<', Some('-')) => Some(TokenKind::LeftArrow),
            ('=', Some('>')) => Some(TokenKind::FatArrow),
            (':', Some('=')) => Some(TokenKind::ColonEq),
            ('=', Some('=')) => Some(TokenKind::EqEq),
            ('!', Some('=')) => Some(TokenKind::BangEq),
            ('<', Some('=')) => Some(TokenKind::LtEq),
            ('>', Some('=')) => Some(TokenKind::GtEq),
            ('&', Some('&')) => Some(TokenKind::AmpAmp),
            ('|', Some('|')) => Some(TokenKind::PipePipe),
            _ => None,
        };

        if let Some(kind) = two_char {
            let _ = cur.advance();
            let _ = cur.advance();
            let end_byte = cur.byte_pos;
            let span = cur.span_from(start_line, start_col);
            tokens.push(Token {
                kind,
                span,
                byte_start: start_byte,
                byte_end: end_byte,
            });
            continue;
        }

        let single = match ch {
            '(' => Some(TokenKind::LParen),
            ')' => Some(TokenKind::RParen),
            '{' => Some(TokenKind::LBrace),
            '}' => Some(TokenKind::RBrace),
            '[' => Some(TokenKind::LBracket),
            ']' => Some(TokenKind::RBracket),
            ',' => Some(TokenKind::Comma),
            ';' => Some(TokenKind::Semi),
            ':' => Some(TokenKind::Colon),
            '.' => Some(TokenKind::Dot),
            '~' => Some(TokenKind::Tilde),
            '!' => Some(TokenKind::Bang),
            '+' => Some(TokenKind::Plus),
            '-' => Some(TokenKind::Minus),
            '*' => Some(TokenKind::Star),
            '/' => Some(TokenKind::Slash),
            '<' => Some(TokenKind::Lt),
            '>' => Some(TokenKind::Gt),
            '=' => Some(TokenKind::Eq),
            '|' => Some(TokenKind::Pipe),
            '⊗' => Some(TokenKind::TensorSym),
            '⊕' => Some(TokenKind::SumSym),
            '∧' => Some(TokenKind::AndSym),
            _ => None,
        };

        let _ = cur.advance();
        let end_byte = cur.byte_pos;
        let span = cur.span_from(start_line, start_col);

        if let Some(kind) = single {
            tokens.push(Token {
                kind,
                span,
                byte_start: start_byte,
                byte_end: end_byte,
            });
        } else {
            diags.push(
                Diagnostic::new(
                    E_PARSE_UNEXPECTED_TOKEN,
                    span,
                    format!("Unexpected character `{ch}` in `.lam` source."),
                )
                .with_repairs([
                    format!("Remove invalid character `{ch}`"),
                    "use pure ASCII operators (`*`, `+`, `&&`, `->`, `:=`, `~`) or supported math synonyms (`⊗`, `⊕`, `∧`)".to_string(),
                ]),
            );
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let eof_span = cur.point_span();
    tokens.push(Token {
        kind: TokenKind::Eof,
        span: eof_span,
        byte_start: source.len(),
        byte_end: source.len(),
    });
    Ok(tokens)
}
