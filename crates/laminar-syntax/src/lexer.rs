//! Stateless UTF-8 `.lam` lexer with exact 1-based Unicode scalar (`char`)
//! [`Span`] coordinates (`specs/004-surface-and-pipeline.md` §2,
//! `specs/005-module-imports.md` §1.1, and `specs/006-byte-literals.md` §1).

use std::fmt::{self, Write as _};

use laminar_core::{Diagnostic, Span};

use crate::{
    E_LEX_INVALID_BYTE_ESCAPE, E_LEX_NON_ASCII_BYTES, E_LEX_UNTERMINATED_BYTES,
    E_PARSE_UNEXPECTED_TOKEN,
};

const NON_ASCII_BYTES_BLIND_SPOT: &str =
    "Validates lexical byte-literal syntax and 1-to-1 octet encoding, not downstream protocol schema semantics.";
const INVALID_BYTE_ESCAPE_BLIND_SPOT: &str =
    "Validates lexical escape well-formedness, not `Oct_≠` slice index bounds (`Stage 4`).";
const UNTERMINATED_BYTES_BLIND_SPOT: &str =
    "Rejects raw line breaks and missing closing quotes at lex time, not protocol framing invariants.";

/// Reserved keywords of `.lam` (`specs/004-surface-and-pipeline.md` §2.2 &
/// `specs/005-module-imports.md` §1.1).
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
    Enum,
    Exposing,
    Extern,
    Fn,
    Fst,
    If,
    Import,
    In,
    Inl,
    Input,
    Inr,
    Int,
    Invariant,
    Lens,
    Let,
    Logical,
    Match,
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
    Struct,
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
            "enum" => Some(Self::Enum),
            "exposing" => Some(Self::Exposing),
            "extern" => Some(Self::Extern),
            "fn" => Some(Self::Fn),
            "fst" => Some(Self::Fst),
            "if" => Some(Self::If),
            "import" => Some(Self::Import),
            "in" => Some(Self::In),
            "inl" => Some(Self::Inl),
            "input" => Some(Self::Input),
            "inr" => Some(Self::Inr),
            "Int" => Some(Self::Int),
            "invariant" => Some(Self::Invariant),
            "lens" => Some(Self::Lens),
            "let" => Some(Self::Let),
            "logical" => Some(Self::Logical),
            "match" => Some(Self::Match),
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
            "struct" => Some(Self::Struct),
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
            Self::Enum => "enum",
            Self::Exposing => "exposing",
            Self::Extern => "extern",
            Self::Fn => "fn",
            Self::Fst => "fst",
            Self::If => "if",
            Self::Import => "import",
            Self::In => "in",
            Self::Inl => "inl",
            Self::Input => "input",
            Self::Inr => "inr",
            Self::Int => "Int",
            Self::Invariant => "invariant",
            Self::Lens => "lens",
            Self::Let => "let",
            Self::Logical => "logical",
            Self::Match => "match",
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
            Self::Struct => "struct",
            Self::Then => "then",
            Self::Triggers => "triggers",
        }
    }
}

/// Lexical token categories of `.lam` (`specs/004-surface-and-pipeline.md` §2.2,
/// `specs/005-module-imports.md` §1.1, and `specs/006-byte-literals.md` §1.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Kw(Keyword),
    Underscore,
    Ident(String),
    IntLit(u64),
    BoolLit(bool),
    /// Immutable byte-slice literal `b"..."` decoded into raw octets (`specs/006` §1).
    ByteLit(Vec<u8>),
    /// Unprefixed double-quoted module path literal `"..."` (`specs/005` §1.1).
    ImportPathLit(String),
    // Two-character operators:
    Arrow,      // ->
    LeftArrow,  // <-
    FatArrow,   // =>
    ColonEq,    // :=
    ColonColon, // ::
    DotDot,     // ..
    EqEq,       // ==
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
            Self::ByteLit(bytes) => write!(f, "byte literal `{}`", format_byte_lit(bytes)),
            Self::ImportPathLit(s) => write!(f, "string literal `\"{s}\"`"),
            Self::Arrow => f.write_str("`->`"),
            Self::LeftArrow => f.write_str("`<-`"),
            Self::FatArrow => f.write_str("`=>`"),
            Self::ColonEq => f.write_str("`:=`"),
            Self::ColonColon => f.write_str("`::`"),
            Self::DotDot => f.write_str("`..`"),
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

/// Formats raw octets in canonical `b"..."` `.lam` / `LPVM_L` notation (`specs/006` §3.1).
fn format_byte_lit(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() + 3);
    out.push_str("b\"");
    for &b in bytes {
        match b {
            0x0A => out.push_str("\\n"),
            0x0D => out.push_str("\\r"),
            0x09 => out.push_str("\\t"),
            0x00 => out.push_str("\\0"),
            0x5C => out.push_str("\\\\"),
            0x22 => out.push_str("\\\""),
            0x20..=0x7E => out.push(b as char),
            other => {
                let _ = write!(out, "\\x{other:02x}");
            }
        }
    }
    out.push('"');
    out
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

/// Decodes a standalone `b"..."` byte-slice literal string according to the
/// exact octet table of `specs/006-byte-literals.md` §1.2 (reusable by CLI
/// `--arg 'b"..."'` parsing).
pub fn decode_byte_literal_str(raw: &str) -> Result<Vec<u8>, String> {
    let s = raw.trim();
    if !s.starts_with("b\"") {
        return Err(format!(
            "expected byte literal starting with `b\"`, found `{s}`"
        ));
    }
    let body = &s[2..];
    let mut chars = body.chars().peekable();
    let mut out = Vec::new();
    let mut closed = false;

    while let Some(ch) = chars.next() {
        match ch {
            '"' => {
                if chars.peek().is_some() {
                    return Err(format!(
                        "unexpected trailing characters after closing `\"` in byte literal `{s}`"
                    ));
                }
                closed = true;
                break;
            }
            '\r' | '\n' => {
                return Err(
                    "raw newlines are forbidden inside `b\"...\"`; use `\\n` or `\\r\\n`"
                        .to_string(),
                );
            }
            '\\' => {
                let Some(esc) = chars.next() else {
                    return Err(format!("unterminated `\\` escape in byte literal `{s}`"));
                };
                match esc {
                    'n' => out.push(0x0A),
                    'r' => out.push(0x0D),
                    't' => out.push(0x09),
                    '0' => out.push(0x00),
                    '\\' => out.push(0x5C),
                    '"' => out.push(0x22),
                    'x' => {
                        let h1 = chars.next().ok_or_else(|| {
                            "incomplete `\\x` byte escape (expected two hex digits `\\xHH`)"
                                .to_string()
                        })?;
                        let h2 = chars.next().ok_or_else(|| {
                            format!(
                                "incomplete `\\x{h1}` byte escape (expected two hex digits `\\xHH`)"
                            )
                        })?;
                        let (Some(v1), Some(v2)) = (hex_val(h1), hex_val(h2)) else {
                            return Err(format!(
                                "invalid byte escape `\\x{h1}{h2}` (`\\x` requires two `[0-9A-Fa-f]` digits)"
                            ));
                        };
                        out.push((v1 << 4) | v2);
                    }
                    other => {
                        return Err(format!(
                            "invalid byte escape `\\{other}` (supported: `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\\"`, `\\xHH`)"
                        ));
                    }
                }
            }
            c if ('\x20'..='\x7E').contains(&c) => {
                out.push(c as u8);
            }
            c if (c as u32) > 0x7F => {
                return Err(format!(
                    "non-ASCII character `{c}` (`U+{:04X}`) in `b\"...\"`; encode UTF-8 octets via `\\xHH`",
                    c as u32
                ));
            }
            c => {
                return Err(format!(
                    "raw ASCII control character `0x{:02X}` in `b\"...\"`; use `\\t`, `\\0`, or `\\x{:02x}`",
                    c as u32, c as u32
                ));
            }
        }
    }

    if !closed {
        return Err(format!(
            "unterminated byte literal `{s}` (missing closing `\"`)"
        ));
    }
    Ok(out)
}

const fn hex_val(ch: char) -> Option<u8> {
    match ch {
        '0'..='9' => Some((ch as u8) - b'0'),
        'a'..='f' => Some((ch as u8) - b'a' + 10),
        'A'..='F' => Some((ch as u8) - b'A' + 10),
        _ => None,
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

        // 3a. Immutable byte-slice literals `b"..."` (`specs/006` §1.1):
        //     Strictly two-character `(Some('b'), Some('"'))` with zero whitespace;
        //     `b` in all other contexts (`b: Buf`, `b,`, `buf`, `B"..."`) falls through
        //     to identifier scanning below.
        if ch == 'b' && cur.peek_second() == Some('"') {
            lex_byte_lit(
                &mut cur,
                source,
                start_byte,
                start_line,
                start_col,
                &mut tokens,
                &mut diags,
            );
            continue;
        }

        // 3b. Unprefixed double-quoted module import path literals `"..."` (`specs/005` §1.1):
        if ch == '"' {
            lex_import_path_lit(
                &mut cur,
                source,
                start_byte,
                start_line,
                start_col,
                &mut tokens,
                &mut diags,
            );
            continue;
        }

        // 3c. Identifiers, `_`, `true`/`false`, and reserved keywords:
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
                        .with_repair(
                            "Use a 64-bit integer constant within `0..=9223372036854775807`",
                        ),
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
            (':', Some(':')) => Some(TokenKind::ColonColon),
            ('.', Some('.')) => Some(TokenKind::DotDot),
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

/// Scans a `b"..."` byte literal starting at `b"` (`specs/006-byte-literals.md` §1).
fn lex_byte_lit(
    cur: &mut CharCursor<'_>,
    source: &str,
    start_byte: usize,
    start_line: u32,
    start_col: u32,
    tokens: &mut Vec<Token>,
    diags: &mut Vec<Diagnostic>,
) {
    // Consume `b` and opening `"`:
    let _ = cur.advance();
    let _ = cur.advance();

    let mut octets = Vec::new();
    let mut had_elem_error = false;

    loop {
        match cur.peek() {
            None | Some('\r' | '\n') => {
                // If we already emitted an inner element/escape diagnostic on this line,
                // avoid piling on a duplicate cascading diagnostic unless no error fired yet.
                if !had_elem_error {
                    let span = cur.span_from(start_line, start_col);
                    let raw_prefix = &source[start_byte..cur.byte_pos];
                    let reason = if cur.peek().is_some() {
                        "line break"
                    } else {
                        "end of file"
                    };
                    diags.push(
                        Diagnostic::new(
                            E_LEX_UNTERMINATED_BYTES,
                            span,
                            format!(
                                "Unterminated byte literal `{raw_prefix}` before {reason}; raw newlines inside `b\"...\"` are forbidden so `LF`/`CRLF` normalization cannot alter wire payload lengths."
                            ),
                        )
                        .with_repair(format!(
                            "Close the literal with `\"` on line {start_line} and encode line breaks explicitly via `\\n` or `\\r\\n` (e.g., `{raw_prefix}\\r\\n\"`)"
                        ))
                        .with_blind_spot(UNTERMINATED_BYTES_BLIND_SPOT),
                    );
                }
                // Suppress cascading false `"` token if the author wrote a raw multiline
                // byte literal `b"...\n..."` closed before any statement/block delimiter.
                skip_multiline_stray_close_quote(cur, source);
                return;
            }

            Some('"') => {
                let _ = cur.advance();
                let end_byte = cur.byte_pos;
                let span = cur.span_from(start_line, start_col);
                if !had_elem_error {
                    tokens.push(Token {
                        kind: TokenKind::ByteLit(octets),
                        span,
                        byte_start: start_byte,
                        byte_end: end_byte,
                    });
                }
                return;
            }

            Some('\\') => {
                let esc_line = cur.line;
                let esc_col = cur.col;
                let esc_byte_start = cur.byte_pos;
                let _ = cur.advance(); // consume `\`

                match cur.peek() {
                    None | Some('\r' | '\n') => {
                        // Trailing `\` right before newline/EOF leaves the byte literal unterminated.
                        continue;
                    }
                    Some('n') => {
                        let _ = cur.advance();
                        octets.push(0x0A);
                    }
                    Some('r') => {
                        let _ = cur.advance();
                        octets.push(0x0D);
                    }
                    Some('t') => {
                        let _ = cur.advance();
                        octets.push(0x09);
                    }
                    Some('0') => {
                        let _ = cur.advance();
                        octets.push(0x00);
                    }
                    Some('\\') => {
                        let _ = cur.advance();
                        octets.push(0x5C);
                    }
                    Some('"') => {
                        let _ = cur.advance();
                        octets.push(0x22);
                    }
                    Some('x') => {
                        let _ = cur.advance(); // consume `x`
                        // Inspect up to two characters without consuming a closing `"`, `\r`, or `\n`.
                        let c1 = match cur.peek() {
                            Some(c) if !matches!(c, '"' | '\r' | '\n') => {
                                let _ = cur.advance();
                                Some(c)
                            }
                            _ => None,
                        };
                        let c2 = if c1.is_some() {
                            match cur.peek() {
                                Some(c) if !matches!(c, '"' | '\r' | '\n') => {
                                    let _ = cur.advance();
                                    Some(c)
                                }
                                _ => None,
                            }
                        } else {
                            None
                        };

                        match (c1.and_then(hex_val), c2.and_then(hex_val)) {
                            (Some(v1), Some(v2)) => {
                                octets.push((v1 << 4) | v2);
                            }
                            _ => {
                                had_elem_error = true;
                                let esc_span = cur.span_from(esc_line, esc_col);
                                let raw_seq = &source[esc_byte_start..cur.byte_pos];
                                let escaped_slash = format!("\\{raw_seq}");
                                diags.push(
                                    Diagnostic::new(
                                        E_LEX_INVALID_BYTE_ESCAPE,
                                        esc_span,
                                        format!(
                                            "Invalid byte escape `{raw_seq}` inside `b\"...\"`: `\\x` requires exactly two hexadecimal digits (`[0-9A-Fa-f]`)."
                                        ),
                                    )
                                    .with_repairs([
                                        format!(
                                            "Replace `{raw_seq}` with a valid two-digit hexadecimal escape `\\x00`..`\\xff` (e.g., `\\x0f`)"
                                        ),
                                        format!("escape a literal backslash as `{escaped_slash}`"),
                                    ])
                                    .with_blind_spot(INVALID_BYTE_ESCAPE_BLIND_SPOT),
                                );
                            }
                        }
                    }
                    Some(other) => {
                        had_elem_error = true;
                        let _ = cur.advance();
                        // If `\u{...}` was written, consume `{...}` up to `}` so `{`/`}` inside
                        // `b"\u{00}"` doesn't confuse surrounding diagnostics.
                        if other == 'u' && cur.peek() == Some('{') {
                            let _ = cur.advance();
                            while let Some(c) = cur.peek() {
                                if matches!(c, '"' | '\r' | '\n') {
                                    break;
                                }
                                let _ = cur.advance();
                                if c == '}' {
                                    break;
                                }
                            }
                        }
                        let esc_span = cur.span_from(esc_line, esc_col);
                        let raw_seq = &source[esc_byte_start..cur.byte_pos];
                        diags.push(
                            Diagnostic::new(
                                E_LEX_INVALID_BYTE_ESCAPE,
                                esc_span,
                                format!(
                                    "Invalid byte escape `{raw_seq}` inside `b\"...\"`; supported escapes are `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\\"`, and `\\xHH`."
                                ),
                            )
                            .with_repairs([
                                format!(
                                    "Replace `{raw_seq}` with one of `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\\"`, or two-digit hexadecimal `\\xHH`"
                                ),
                                format!("escape a literal backslash as `\\{raw_seq}`"),
                            ])
                            .with_blind_spot(INVALID_BYTE_ESCAPE_BLIND_SPOT),
                        );
                    }
                }
            }

            Some(c) if ('\x20'..='\x7E').contains(&c) => {
                let _ = cur.advance();
                octets.push(c as u8);
            }

            Some(c) => {
                had_elem_error = true;
                let char_line = cur.line;
                let char_col = cur.col;
                let _ = cur.advance();
                let char_span = cur.span_from(char_line, char_col);

                if (c as u32) > 0x7F {
                    let mut utf8_buf = [0u8; 4];
                    let encoded = c.encode_utf8(&mut utf8_buf);
                    let mut hex_esc = String::with_capacity(encoded.len() * 4);
                    for &b in encoded.as_bytes() {
                        let _ = write!(hex_esc, "\\x{b:02x}");
                    }
                    diags.push(
                        Diagnostic::new(
                            E_LEX_NON_ASCII_BYTES,
                            char_span,
                            format!(
                                "Byte literal `b\"...\"` contains non-ASCII character `{c}` (`U+{:04X}`); `ByteLit` permits only printable 7-bit ASCII (`0x20..=0x7E`) and explicit `\\` byte escapes.",
                                c as u32
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Encode the UTF-8 octets of `{c}` explicitly using hex escapes: `b\"{hex_esc}\"`"
                            ),
                            "replace with 7-bit printable ASCII bytes".to_string(),
                        ])
                        .with_blind_spot(NON_ASCII_BYTES_BLIND_SPOT),
                    );
                } else {
                    let suggested = match c {
                        '\t' => "\\t".to_string(),
                        '\0' => "\\0".to_string(),
                        _ => format!("\\x{:02x}", c as u32),
                    };
                    diags.push(
                        Diagnostic::new(
                            E_LEX_NON_ASCII_BYTES,
                            char_span,
                            format!(
                                "Byte literal `b\"...\"` contains raw ASCII control character `0x{:02X}`; `ByteLit` permits only printable 7-bit ASCII (`0x20..=0x7E`) and explicit `\\` byte escapes.",
                                c as u32
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Encode control character `0x{:02X}` explicitly as `{suggested}`",
                                c as u32
                            ),
                            "remove the raw control character from `b\"...\"`".to_string(),
                        ])
                        .with_blind_spot(NON_ASCII_BYTES_BLIND_SPOT),
                    );
                }
            }
        }
    }
}

/// Lookahead recovery after `E-LEX-UNTERMINATED-BYTES` at a line break:
/// if the author wrote a raw multiline literal such as `b"HTTP/1.1\n  "`, advance
/// through the matching stray closing `"` so it does not trigger a second false
/// unterminated-quote diagnostic on the next line.
fn skip_multiline_stray_close_quote(cur: &mut CharCursor<'_>, source: &str) {
    let rest = &source[cur.byte_pos..];
    let mut prev = '\0';
    let mut found_close_offset: Option<usize> = None;

    for (off, ch) in rest.char_indices() {
        if prev == '\\' {
            prev = '\0';
            continue;
        }
        if matches!(ch, ';' | '{' | '}' | '(' | ')') {
            break;
        }
        if ch == '"' {
            // Do not mistake a subsequent `b"` literal on a later line for our closing quote!
            if prev == 'b' {
                break;
            }
            found_close_offset = Some(off + ch.len_utf8());
            break;
        }
        prev = ch;
    }

    if let Some(rel_end) = found_close_offset {
        let target_byte = cur.byte_pos + rel_end;
        while cur.byte_pos < target_byte {
            if cur.advance().is_none() {
                break;
            }
        }
    }
}

/// Scans an unprefixed `"..."` `ImportPathLit` token with zero backslash escape
/// rewriting (`specs/005-module-imports.md` §1.1).
fn lex_import_path_lit(
    cur: &mut CharCursor<'_>,
    source: &str,
    start_byte: usize,
    start_line: u32,
    start_col: u32,
    tokens: &mut Vec<Token>,
    diags: &mut Vec<Diagnostic>,
) {
    let _ = cur.advance(); // consume opening `"`
    let content_start = cur.byte_pos;

    loop {
        match cur.peek() {
            Some('"') => {
                let content_end = cur.byte_pos;
                let raw_path = source[content_start..content_end].to_string();
                let _ = cur.advance(); // consume closing `"`
                let end_byte = cur.byte_pos;
                let span = cur.span_from(start_line, start_col);
                tokens.push(Token {
                    kind: TokenKind::ImportPathLit(raw_path),
                    span,
                    byte_start: start_byte,
                    byte_end: end_byte,
                });
                return;
            }
            Some('\0') => {
                let nul_line = cur.line;
                let nul_col = cur.col;
                let _ = cur.advance();
                let nul_span = cur.span_from(nul_line, nul_col);
                // Consume remainder up to `"` or line break to suppress cascading errors.
                while let Some(c) = cur.peek() {
                    if c == '\r' || c == '\n' {
                        break;
                    }
                    let _ = cur.advance();
                    if c == '"' {
                        break;
                    }
                }
                diags.push(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        nul_span,
                        "NUL character (`U+0000`) is forbidden inside `\"...\"` string literals."
                            .to_string(),
                    )
                    .with_repairs([
                        "Remove `U+0000` from the `import \"...\"` module path".to_string(),
                        "use `b\"\\0\"` if constructing an immutable `!Bytes` slice containing a zero byte".to_string(),
                    ]),
                );
                return;
            }
            None | Some('\r' | '\n') => {
                let span = cur.span_from(start_line, start_col);
                let raw_prefix = &source[start_byte..cur.byte_pos];
                diags.push(
                    Diagnostic::new(
                        E_PARSE_UNEXPECTED_TOKEN,
                        span,
                        format!("Unterminated string literal `{raw_prefix}`."),
                    )
                    .with_repairs([
                        format!("Close `{raw_prefix}\"` on line {start_line}"),
                        "prefix byte-slice constants with `b`: `b\"...\"`".to_string(),
                    ]),
                );
                return;
            }
            Some(_) => {
                let _ = cur.advance();
            }
        }
    }
}
