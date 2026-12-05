//! Canonical Structured Repair Diagnostics (`specs/000-spec-standard.md` §2).
//!
//! Renders compiler and verifier rejections deterministically as either compact
//! human/LLM text blocks (`format_block`) or machine-patchable JSON-Lines
//! (`to_json_line`, discharging `OQ-000-1`).

use std::fmt::{self, Write};

use crate::span::Span;

/// Structured compiler or verifier error record with concrete repair actions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    pub code: String,
    pub location: Span,
    pub violation: String,
    pub repair: Vec<String>,
    pub blind_spot: Option<String>,
}

impl Diagnostic {
    /// Creates a new diagnostic without repair actions or a blind-spot note yet.
    pub fn new(
        code: impl Into<String>,
        location: Span,
        violation: impl Into<String>,
    ) -> Self {
        Self {
            code: code.into(),
            location,
            violation: violation.into(),
            repair: Vec::new(),
            blind_spot: None,
        }
    }

    /// Appends a concrete local repair action.
    pub fn with_repair(mut self, action: impl Into<String>) -> Self {
        self.repair.push(action.into());
        self
    }

    /// Replaces the repair list with an iterator of concrete repair actions.
    pub fn with_repairs<I, S>(mut self, actions: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.repair = actions.into_iter().map(Into::into).collect();
        self
    }

    /// Attaches an explicit `blind_spot` note stating what passing this check does not guarantee.
    pub fn with_blind_spot(mut self, blind_spot: impl Into<String>) -> Self {
        self.blind_spot = Some(blind_spot.into());
        self
    }

    /// Formats the diagnostic in Laminar's canonical multi-line repair layout:
    ///
    /// ```text
    /// FAIL [code] file:line:col
    ///   violation:  ...
    ///   repair:     ...
    ///   blind_spot: ...
    /// ```
    pub fn format_block(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "FAIL [{}] {}", self.code, self.location);
        let _ = writeln!(out, "  violation:  {}", self.violation);
        let _ = write!(out, "  repair:     {}", format_repairs(&self.repair));
        if let Some(blind_spot) = &self.blind_spot {
            let _ = write!(out, "\n  blind_spot: {}", blind_spot);
        }
        out
    }

    /// Serializes the diagnostic as a deterministic single-line RFC 8259 JSON object
    /// suitable for JSON-Lines (`--diagnostics=json`) agent repair loops.
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(256);
        out.push_str("{\"code\":");
        push_json_str(&mut out, &self.code);
        out.push_str(",\"location\":{\"file\":");
        push_json_str(&mut out, &self.location.file);
        let _ = write!(
            out,
            ",\"start_line\":{},\"start_col\":{},\"end_line\":{},\"end_col\":{}}}",
            self.location.start_line,
            self.location.start_col,
            self.location.end_line,
            self.location.end_col
        );
        out.push_str(",\"violation\":");
        push_json_str(&mut out, &self.violation);
        out.push_str(",\"repair\":[");
        for (idx, item) in self.repair.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            push_json_str(&mut out, item);
        }
        out.push_str("],\"blind_spot\":");
        match &self.blind_spot {
            Some(bs) => push_json_str(&mut out, bs),
            None => out.push_str("null"),
        }
        out.push('}');
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_block())
    }
}

fn format_repairs(repairs: &[String]) -> String {
    match repairs.len() {
        0 => "none".to_string(),
        1 => repairs[0].clone(),
        n => {
            let mut out = String::new();
            for (idx, item) in repairs.iter().enumerate() {
                if idx > 0 {
                    if idx + 1 == n {
                        out.push_str("; OR ");
                    } else {
                        out.push_str("; ");
                    }
                }
                let _ = write!(out, "({}) {}", idx + 1, item);
            }
            out
        }
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::Diagnostic;
    use crate::span::Span;

    #[test]
    fn format_block_renders_multiple_repairs_and_optional_blind_spot() {
        let diag_no_bs = Diagnostic::new(
            "E-FLOW-USE-AFTER-CONSUME",
            Span::new("example.lam", 2, 34, 2, 41),
            "Variable `h` is dead (`h†`) at `close h`; consumed earlier at `example.lam:2:27`.",
        )
        .with_repairs([
            "Change `count_lines_owned` signature to `Handle / Handle` and pass `~h`",
            "remove `close h` if `count_lines_owned` already closes `h`",
        ]);

        assert_eq!(
            diag_no_bs.format_block(),
            concat!(
                "FAIL [E-FLOW-USE-AFTER-CONSUME] example.lam:2:34\n",
                "  violation:  Variable `h` is dead (`h†`) at `close h`; consumed earlier at `example.lam:2:27`.\n",
                "  repair:     (1) Change `count_lines_owned` signature to `Handle / Handle` and pass `~h`; OR (2) remove `close h` if `count_lines_owned` already closes `h`"
            )
        );

        let diag_with_bs = diag_no_bs
            .clone()
            .with_blind_spot("Checks terminating control-flow paths, not general recursion termination.");
        assert_eq!(
            diag_with_bs.to_string(),
            concat!(
                "FAIL [E-FLOW-USE-AFTER-CONSUME] example.lam:2:34\n",
                "  violation:  Variable `h` is dead (`h†`) at `close h`; consumed earlier at `example.lam:2:27`.\n",
                "  repair:     (1) Change `count_lines_owned` signature to `Handle / Handle` and pass `~h`; OR (2) remove `close h` if `count_lines_owned` already closes `h`\n",
                "  blind_spot: Checks terminating control-flow paths, not general recursion termination."
            )
        );
    }

    #[test]
    fn format_block_renders_three_repairs_with_canonical_oxford_or() {
        let diag = Diagnostic::new(
            "E-FLOW-BRANCH-MISMATCH",
            Span::point("branch.lam", 2, 3),
            "Linear variable `h` has state `h†` in `then` branch, but remains live in `else` branch.",
        )
        .with_repairs([
            "Consume `h` in the `else` branch",
            "use a non-destructive lens `~h` in the `then` branch",
            "return a sum `1 ⊕ Handle` encoding conditional ownership",
        ]);

        assert!(diag.format_block().ends_with(
            "  repair:     (1) Consume `h` in the `else` branch; (2) use a non-destructive lens `~h` in the `then` branch; OR (3) return a sum `1 ⊕ Handle` encoding conditional ownership"
        ));
    }

    #[test]
    fn to_json_line_escapes_quotes_slashes_newlines_and_control_chars() {
        let diag = Diagnostic::new(
            "E-TEST-ESCAPE",
            Span::new("dir\\test\"file.lam", 10, 4, 10, 12),
            "Line 1\nLine 2\r\t\"quoted\" and \u{0007} bell",
        )
        .with_repair("Replace \"bad\"\nwith\\good")
        .with_blind_spot("Blind\tspot");

        let json = diag.to_json_line();
        assert!(!json.contains('\n'));
        assert!(!json.contains('\r'));
        assert!(!json.contains('\t'));
        assert_eq!(
            json,
            concat!(
                "{\"code\":\"E-TEST-ESCAPE\",",
                "\"location\":{\"file\":\"dir\\\\test\\\"file.lam\",\"start_line\":10,\"start_col\":4,\"end_line\":10,\"end_col\":12},",
                "\"violation\":\"Line 1\\nLine 2\\r\\t\\\"quoted\\\" and \\u0007 bell\",",
                "\"repair\":[\"Replace \\\"bad\\\"\\nwith\\\\good\"],",
                "\"blind_spot\":\"Blind\\tspot\"}"
            )
        );

        let diag_null_bs = Diagnostic::new("E-NULL", Span::synthetic("mem.lam"), "msg");
        assert!(diag_null_bs.to_json_line().ends_with(",\"repair\":[],\"blind_spot\":null}"));
    }
}
