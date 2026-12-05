//! Source file spans for AST nodes, IR locations, and structured diagnostics.

use std::fmt;

/// Half-open or inclusive 1-based source range within a repository/source file.
///
/// Formats deterministically via [`fmt::Display`] as `file:start_line:start_col`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub file: String,
    pub start_line: u32,
    pub start_col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl Span {
    /// Constructs a full source span with explicit start and end line/column coordinates.
    pub fn new(
        file: impl Into<String>,
        start_line: u32,
        start_col: u32,
        end_line: u32,
        end_col: u32,
    ) -> Self {
        Self {
            file: file.into(),
            start_line,
            start_col,
            end_line,
            end_col,
        }
    }

    /// Constructs a single-point span (`end_line == start_line`, `end_col == start_col`).
    pub fn point(file: impl Into<String>, line: u32, col: u32) -> Self {
        Self::new(file, line, col, line, col)
    }

    /// Constructs a synthetic span at `1:1` for compiler-generated entities or tests.
    pub fn synthetic(label: impl Into<String>) -> Self {
        Self::point(label, 1, 1)
    }

    /// Combines two spans in the same file into the minimal bounding span.
    ///
    /// If the spans belong to different files, returns a clone of `self`.
    pub fn merge(&self, other: &Self) -> Self {
        if self.file != other.file {
            return self.clone();
        }
        let (start_line, start_col) =
            if (self.start_line, self.start_col) <= (other.start_line, other.start_col) {
                (self.start_line, self.start_col)
            } else {
                (other.start_line, other.start_col)
            };
        let (end_line, end_col) =
            if (self.end_line, self.end_col) >= (other.end_line, other.end_col) {
                (self.end_line, self.end_col)
            } else {
                (other.end_line, other.end_col)
            };
        Self {
            file: self.file.clone(),
            start_line,
            start_col,
            end_line,
            end_col,
        }
    }
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.start_line, self.start_col)
    }
}

#[cfg(test)]
mod tests {
    use super::Span;

    #[test]
    fn span_display_formats_file_line_col() {
        let span = Span::new("example.lam", 2, 34, 2, 41);
        assert_eq!(span.to_string(), "example.lam:2:34");

        let pt = Span::point("self_merge.lam", 3, 18);
        assert_eq!(pt.to_string(), "self_merge.lam:3:18");
    }

    #[test]
    fn span_merge_computes_bounding_range_within_same_file() {
        let a = Span::new("prog.lam", 4, 10, 4, 15);
        let b = Span::new("prog.lam", 2, 3, 3, 8);
        let merged = a.merge(&b);
        assert_eq!(merged, Span::new("prog.lam", 2, 3, 4, 15));

        let other_file = Span::point("other.lam", 1, 1);
        assert_eq!(a.merge(&other_file), a);
    }
}
