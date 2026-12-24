//! Configurable 2-space / 4-space `CanonFmt` configuration and 4-space entry points
//! (`docs/TODO.md §1.2`).
//!
//! Provides a zero-allocation `Copy` [`CanonFmtConfig`] alongside ergonomic
//! [`format_source_4space`] / [`format_source_with_config`] / [`format_module_4space`] /
//! [`format_module_with_config`] / [`canon4`] entry points while keeping the default
//! `zedc fmt` width at 2 spaces until the Rust-freeze repo-wide flip commit.
//!
//! Mirrored in lockstep by `zed/selfhost/syntax/fmt_indent4.zed`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;

use crate::ast::{AstArena, DeclId, SyntaxMode};

use super::doc::{
    CANON_INDENT_WIDTH, CANON_INDENT_WIDTH_2, CANON_INDENT_WIDTH_4, CANON_LINE_WIDTH, IndentWidth,
    format_module_canonical_with_indent, format_source_canonical_with_options_and_indent,
};
use super::{CanonicalFormatError, CanonicalFormatOutput, FormatOptions};

/// Zero-allocation configuration for canonical `CanonFmt` formatting.
///
/// Mirrors `zed/selfhost/syntax/fmt_indent4.zed::CanonFmtConfig`.
/// Default remains 2 spaces ([`Self::TWO_SPACE`]) pre-freeze; switching the
/// repo-wide default at Rust freeze is a single-line change in [`Default`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonFmtConfig {
    /// Spaces per indentation level (`2` or `4`).
    pub indent_spaces: usize,
    /// Target line width in Unicode scalar columns (default `110`).
    pub max_col: usize,
    /// Surface syntax polarity (`SyntaxMode::DotAssign` or `SyntaxMode::Legacy`).
    pub mode: SyntaxMode,
}

impl Default for CanonFmtConfig {
    fn default() -> Self {
        Self::FOUR_SPACE
    }
}

impl CanonFmtConfig {
    /// Explicit 2-space canonical configuration (`2` spaces, `110` cols, `#dotAssign`).
    pub const TWO_SPACE: Self = Self {
        indent_spaces: CANON_INDENT_WIDTH_2,
        max_col: CANON_LINE_WIDTH,
        mode: SyntaxMode::DotAssign,
    };

    /// Canonical 4-space configuration (`4` spaces, `110` cols, `#dotAssign`).
    pub const FOUR_SPACE: Self = Self {
        indent_spaces: CANON_INDENT_WIDTH,
        max_col: CANON_LINE_WIDTH,
        mode: SyntaxMode::DotAssign,
    };

    /// Returns the 2-space canonical configuration (`#dotAssign`, 110 columns).
    #[must_use]
    pub const fn two_space() -> Self {
        Self::TWO_SPACE
    }

    /// Returns the 4-space canonical configuration (`#dotAssign`, 110 columns).
    #[must_use]
    pub const fn four_space() -> Self {
        Self::FOUR_SPACE
    }

    /// Constructs a validated [`CanonFmtConfig`] (`indent_spaces` must be `2` or `4`,
    /// `max_col` must be `> 0`).
    pub const fn new(indent_spaces: usize, max_col: usize) -> Result<Self, &'static str> {
        if indent_spaces != CANON_INDENT_WIDTH_2 && indent_spaces != CANON_INDENT_WIDTH_4 {
            return Err("unsupported indent_spaces (expected 2 or 4)");
        }
        if max_col == 0 {
            return Err("max_col must be > 0");
        }
        Ok(Self {
            indent_spaces,
            max_col,
            mode: SyntaxMode::DotAssign,
        })
    }

    /// Returns a copy of `self` with explicit [`SyntaxMode`].
    #[must_use]
    pub const fn with_mode(mut self, mode: SyntaxMode) -> Self {
        self.mode = mode;
        self
    }

    /// Returns a copy of `self` with explicit `max_col` (falling back to `110` if `0`).
    #[must_use]
    pub const fn with_max_col(mut self, max_col: usize) -> Self {
        self.max_col = if max_col > 0 {
            max_col
        } else {
            CANON_LINE_WIDTH
        };
        self
    }

    /// Validates and returns the [`IndentWidth`] for `self.indent_spaces`.
    pub const fn indent_width(self) -> Result<IndentWidth, &'static str> {
        match IndentWidth::from_spaces(self.indent_spaces) {
            Some(w) => Ok(w),
            None => Err("unsupported indent_spaces (expected 2 or 4)"),
        }
    }

    /// Returns the effective [`IndentWidth`] (`2` -> [`IndentWidth::Two`], otherwise [`IndentWidth::Four`]).
    #[must_use]
    pub const fn effective_indent_width(self) -> IndentWidth {
        match self.indent_spaces {
            CANON_INDENT_WIDTH_2 => IndentWidth::Two,
            _ => IndentWidth::Four,
        }
    }

    /// Returns the effective column limit (`self.max_col` if `> 0`, else `CANON_LINE_WIDTH`).
    #[must_use]
    pub const fn effective_max_col(self) -> usize {
        if self.max_col > 0 {
            self.max_col
        } else {
            CANON_LINE_WIDTH
        }
    }

    /// Converts `self` into [`FormatOptions`] with `mode` and `effective_max_col()`.
    #[must_use]
    pub const fn to_format_options(self) -> FormatOptions {
        FormatOptions {
            mode: self.mode,
            line_width: self.effective_max_col(),
        }
    }

    /// Scales a base-width (`2`-space) nest step into `self.effective_indent_width()`.
    #[must_use]
    pub const fn scale_indent(self, raw_indent: usize) -> usize {
        self.effective_indent_width().scale_indent(raw_indent)
    }

    /// Parses `--indent <2|4>`, `--indent=<2|4>`, `--max-col <N>`, and `--max-col=<N>` CLI flags,
    /// defaulting to [`Self::TWO_SPACE`] (2 spaces, 110 columns).
    pub fn from_cli_args(args: &[&str]) -> Result<Self, &'static str> {
        let mut cfg = Self::default();
        let mut it = args.iter().copied();
        while let Some(arg) = it.next() {
            if let Some(val) = arg.strip_prefix("--indent=") {
                cfg.indent_spaces = parse_indent_str(val)?;
            } else if arg == "--indent" {
                let val = it.next().ok_or("missing value after --indent")?;
                cfg.indent_spaces = parse_indent_str(val)?;
            } else if let Some(val) = arg.strip_prefix("--max-col=") {
                cfg.max_col = parse_max_col_str(val)?;
            } else if arg == "--max-col" {
                let val = it.next().ok_or("missing value after --max-col")?;
                cfg.max_col = parse_max_col_str(val)?;
            }
        }
        Ok(cfg)
    }
}

fn parse_indent_str(val: &str) -> Result<usize, &'static str> {
    match val {
        "2" => Ok(CANON_INDENT_WIDTH_2),
        "4" => Ok(CANON_INDENT_WIDTH_4),
        _ => Err("unsupported --indent width (expected 2 or 4)"),
    }
}

fn parse_max_col_str(val: &str) -> Result<usize, &'static str> {
    let parsed = val
        .parse::<usize>()
        .map_err(|_| "invalid --max-col value (expected positive integer)")?;
    if parsed == 0 {
        return Err("invalid --max-col value (must be > 0)");
    }
    Ok(parsed)
}

/// Canonically formats `source` with 4-space indentation at 110 columns (`#dotAssign`),
/// preserving packed top-level imports and proving fail-closed AST + comment-anchor equivalence.
pub fn format_source_4space(
    file: FileId,
    source: &str,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    format_source_with_config(file, source, CanonFmtConfig::FOUR_SPACE)
}

/// Canonically formats `source` under explicit [`CanonFmtConfig`], proving fail-closed
/// structural AST equality and comment-anchor preservation.
pub fn format_source_with_config(
    file: FileId,
    source: &str,
    config: CanonFmtConfig,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    format_source_canonical_with_options_and_indent(
        file,
        source,
        config.to_format_options(),
        config.effective_indent_width(),
    )
}

/// Formats a parsed module canonically with 4-space indentation at 110 columns.
#[must_use]
pub fn format_module_4space(arena: &AstArena, interner: &Interner, decls: &[DeclId]) -> String {
    format_module_canonical_with_indent(arena, interner, decls, IndentWidth::Four)
}

/// Formats a parsed module canonically under explicit [`CanonFmtConfig`].
#[must_use]
pub fn format_module_with_config(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    config: CanonFmtConfig,
) -> String {
    let mut opts = config.to_format_options();
    opts.line_width = config
        .effective_indent_width()
        .encode_render_width(opts.line_width);
    let empty_trivia = super::trivia::SourceTrivia::default();
    super::canon::build_and_render_with_options(arena, interner, decls, &empty_trivia, opts).0
}

/// Convenience 4-space canonical formatter returning formatted text directly,
/// mirroring `zed/selfhost/syntax/fmt_indent4.zed::canon4`.
pub fn canon4(source: &str) -> Result<String, CanonicalFormatError> {
    format_source_4space(FileId(0), source).map(|out| out.formatted)
}

/// Returns the maximum Unicode scalar column width across all LF-separated lines in `text`,
/// mirroring `zed/selfhost/syntax/fmt_indent4.zed::canon4_max_line_cols`.
#[must_use]
pub fn canon4_max_line_cols(text: &str) -> usize {
    text.split('\n')
        .map(|line| line.chars().count())
        .max()
        .unwrap_or(0)
}

/// Returns `true` iff consecutive top-level `import` declarations in `text` have zero blank
/// lines between them (supporting wrapped multiline `import ... { ... };` items),
/// mirroring `zed/selfhost/syntax/fmt_indent4.zed::canon4_imports_packed`.
#[must_use]
pub fn canon4_imports_packed(text: &str) -> bool {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Idle,
        InImport,
        AfterBlank,
    }
    let mut state = State::Idle;
    for line in text.split('\n') {
        if line.is_empty() {
            if state == State::InImport {
                state = State::AfterBlank;
            }
        } else if line.starts_with("import ") {
            if state == State::AfterBlank {
                return false;
            }
            state = State::InImport;
        } else if state == State::InImport {
            let b0 = line.as_bytes().first().copied().unwrap_or(0);
            state = if b0 == b' ' || b0 == b'}' {
                State::InImport
            } else {
                State::Idle
            };
        } else {
            state = State::Idle;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use zed_intern::Interner;
    use zed_span::FileId;

    use super::*;
    use crate::ast_eq::check_modules_structurally_equal_with_mode;
    use crate::format::format_source_canonical;
    use crate::parser::parse_module_with_mode;

    type TestRes = Result<(), Box<dyn Error>>;

    fn assert_canon4_idempotent_and_ast_eq(src: &str) -> Result<String, Box<dyn Error>> {
        let fid = FileId(0);
        let pass1 = format_source_4space(fid, src)?;
        let pass2 = format_source_4space(fid, &pass1.formatted)?;
        assert!(
            !pass2.changed,
            "canon4 not idempotent:\n{}",
            pass1.formatted
        );
        assert_eq!(pass2.formatted, pass1.formatted);
        assert_eq!(canon4(src)?, pass1.formatted);

        let mut it_a = Interner::new();
        let mut it_b = Interner::new();
        let pa = parse_module_with_mode(fid, src, &mut it_a, SyntaxMode::DotAssign);
        let pb = parse_module_with_mode(fid, &pass1.formatted, &mut it_b, SyntaxMode::DotAssign);
        assert!(pa.errors.is_empty(), "orig parse errors: {:?}", pa.errors);
        assert!(pb.errors.is_empty(), "fmt parse errors: {:?}", pb.errors);
        check_modules_structurally_equal_with_mode(
            &pa.arena,
            &it_a,
            &pa.top_decls,
            &pb.arena,
            &it_b,
            &pb.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|m| format!("AST mismatch: {m:?}"))?;
        Ok(pass1.formatted)
    }

    #[test]
    fn config_constructors_builders_and_cli_parsing() {
        assert_eq!(CanonFmtConfig::default(), CanonFmtConfig::FOUR_SPACE);
        assert_eq!(CanonFmtConfig::two_space(), CanonFmtConfig::TWO_SPACE);
        assert_eq!(CanonFmtConfig::four_space(), CanonFmtConfig::FOUR_SPACE);
        assert_eq!(CanonFmtConfig::FOUR_SPACE.indent_spaces, 4);
        assert_eq!(CanonFmtConfig::FOUR_SPACE.max_col, 110);
        let (f4, f2) = (CanonFmtConfig::FOUR_SPACE, CanonFmtConfig::TWO_SPACE);
        assert_eq!(f4.indent_width(), Ok(IndentWidth::Four));
        assert_eq!(f2.indent_width(), Ok(IndentWidth::Two));
        assert_eq!((f4.scale_indent(4), f2.scale_indent(4)), (4, 2));
        let custom = f4.with_max_col(80).with_mode(SyntaxMode::Legacy);
        assert_eq!(CanonFmtConfig::new(4, 80), Ok(f4.with_max_col(80)));
        assert_eq!(custom.indent_spaces, 4);
        assert_eq!(custom.max_col, 80);
        assert_eq!(custom.mode, SyntaxMode::Legacy);
        assert_eq!(custom.with_max_col(0).max_col, CANON_LINE_WIDTH);
        assert_eq!(custom.with_max_col(72).max_col, 72);

        let bad_manual = CanonFmtConfig {
            indent_spaces: 3,
            max_col: 0,
            mode: SyntaxMode::DotAssign,
        };
        assert!(bad_manual.indent_width().is_err());
        assert_eq!(bad_manual.effective_indent_width(), IndentWidth::Four);
        assert_eq!(bad_manual.effective_max_col(), CANON_LINE_WIDTH);
        assert!(CanonFmtConfig::new(3, 110).is_err());
        assert!(CanonFmtConfig::new(4, 0).is_err());

        assert_eq!(CanonFmtConfig::from_cli_args(&[]), Ok(f4));
        assert_eq!(
            CanonFmtConfig::from_cli_args(&["--check", "--indent", "4", "--max-col", "96"]),
            CanonFmtConfig::new(4, 96)
        );
        assert_eq!(
            CanonFmtConfig::from_cli_args(&["--indent=4", "--max-col=88"]),
            CanonFmtConfig::new(4, 88)
        );
        assert_eq!(CanonFmtConfig::from_cli_args(&["--indent=2"]), Ok(f2));
        assert!(CanonFmtConfig::from_cli_args(&["--indent"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--indent", "3"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--indent=3"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--max-col"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--max-col", "0"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--max-col=0"]).is_err());
        assert!(CanonFmtConfig::from_cli_args(&["--max-col=abc"]).is_err());
    }

    #[test]
    fn canon4_preserves_constructs_imports_wrapping_and_default_2space() -> TestRes {
        let src = r#"//! Multi-line module docstring describing the 4-space canonical engine.
//! Second line of module documentation for round-trip verification.

import alpha.one.{a, b};


import beta.two.{c, d};

/// Auto-total constant map with `#atom` keys (wraps > 110 cols into 4-space indent).
TAG_CODES = {
  #alpha -> 1,
  #beta -> 2,
  #gamma -> 3,
  #delta -> 4,
  #epsilon -> 5,
  #zeta -> 6,
  #eta -> 7,
  #theta -> 8,
  #iota -> 9,
};

/// Bijective map (`K <-> V`) with `#atom` tags (wraps > 110 cols into 4-space indent).
TOKEN_BI: (#plus | #minus | #star | #slash | #percent | #caret) <-> Utf8String = {
  #plus <-> "plus_op",
  #minus <-> "minus_op",
  #star <-> "star_op",
  #slash <-> "slash_op",
  #percent <-> "percent_op",
  #caret <-> "caret_op",
};

/// Point record for update & construction tests.
///
/// Second paragraph verifying multi-line docstring preservation.
struct Point { x: int, y: int, label: Utf8String }

/// Exercises blocks, nested match/if/for/loop, records, and dot-assign chains.
process_all(xs: [int], p: Point) -> int {
  updated = p with { x = p.x + 1, y = p.y + 2 };
  doubled = for v in xs {
    if v > 0 {
      v * 2
    } else {
      0
    }
  };
  total = loop i {
    initial .acc = updated.x + updated.y;
    while i < doubled.len;
    item = doubled[i] else #outOfBounds -> 0;
    acc' = match item {
      0 -> acc,
      n -> acc + n,
    };
  }.acc;
  total + TAG_CODES[#alpha]
}
"#;
        let out4 = assert_canon4_idempotent_and_ast_eq(src)?;
        assert!(canon4_imports_packed(&out4));
        assert!(canon4_max_line_cols(&out4) <= CANON_LINE_WIDTH);
        assert!(out4.contains("import alpha.one.{a, b};\nimport beta.two.{c, d};\n\n"));
        assert!(out4.contains("\n    #alpha -> 1,\n"));
        assert!(out4.contains("\n    #plus <-> \"plus_op\",\n"));
        assert!(out4.contains("\n    updated = p with { x = p.x + 1, y = p.y + 2 };\n"));
        assert!(out4.contains("\n        initial .acc = updated.x + updated.y;\n"));
        assert!(
            out4.contains(
                "///\n/// Second paragraph verifying multi-line docstring preservation.\n"
            )
        );

        // Default formatter emits canonical 4-space indentation; explicit 2-space still works.
        let out_def = format_source_canonical(FileId(0), src)?;
        assert_eq!(out_def.formatted, out4);
        assert_eq!(
            format_source_with_config(FileId(0), src, CanonFmtConfig::default())?.formatted,
            out4
        );
        let out2 = format_source_with_config(FileId(0), src, CanonFmtConfig::TWO_SPACE)?;
        assert!(out2.formatted.contains("\n  #alpha -> 1,\n"));

        // Module-level APIs (`format_module_4space` and `format_module_with_config`).
        let mut it = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
        assert!(parsed.errors.is_empty());
        let m4 = format_module_4space(&parsed.arena, &it, &parsed.top_decls);
        let mc = format_module_with_config(
            &parsed.arena,
            &it,
            &parsed.top_decls,
            CanonFmtConfig::FOUR_SPACE,
        );
        assert_eq!(m4, mc);
        assert!(m4.contains("\n    #alpha -> 1,\n"));

        // Packed-imports predicate edge cases (wrapped multiline import + broken blank line).
        assert!(canon4_imports_packed(
            "import a.b.{\n    foo,\n    bar,\n};\nimport c.d.{baz};\n\nf() -> int = 0;\n"
        ));
        assert!(canon4_imports_packed(
            "import a.b.{foo};\nf() -> int = 0;\n"
        ));
        assert!(!canon4_imports_packed(
            "import a.b.{foo};\n\nimport c.d.{bar};\n\nf() -> int = 0;\n"
        ));
        Ok(())
    }
}
