//! Stage 1 `O(|P|)` pattern lexer implementing Ch. VI.6 §6.1–6.2.
//!
//! Enforces self-delimited `${...}` modifiers (`E_PAT_UNBRACED_MODIFIER`),
//! strict global `$` symbol uniqueness (`E_PAT_DUPLICATE_SYMBOL`), reserved
//! `$match` rejection (`E_PAT_RESERVED_SYMBOL`), string-interpolation hole
//! recursion, and quantifier/kind validation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::lex_util::{
    find_matching_brace, is_ident_cont, parse_braced_inner, skip_block_comment, skip_line_comment,
};
use super::{AstMatchRequest, PatError, SlotConstraint, SlotKind};

/// Cardinality quantifier on a metavariable slot (Ch. VI.6 §6.2.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotQuant {
    /// Minimum matched elements.
    pub min: usize,
    /// Inclusive maximum matched elements (`None` = unbounded).
    pub max: Option<usize>,
    /// True if this slot is variadic (`...`, `*`, `+`, `{...}`).
    pub variadic: bool,
    /// True if this slot is an optional `?` clause (`0..=1`, non-variadic).
    pub optional: bool,
}

impl SlotQuant {
    /// Single required node (`1..=1`).
    #[must_use]
    pub const fn single() -> Self {
        Self {
            min: 1,
            max: Some(1),
            variadic: false,
            optional: false,
        }
    }

    /// Optional clause (`?` = `0..=1`).
    #[must_use]
    pub const fn optional_one() -> Self {
        Self {
            min: 0,
            max: Some(1),
            variadic: false,
            optional: true,
        }
    }

    /// Unbounded variadic (`$...name` or `*` = `0..`).
    #[must_use]
    pub const fn variadic_any() -> Self {
        Self {
            min: 0,
            max: None,
            variadic: true,
            optional: false,
        }
    }
}

/// Metadata for a single introduced metavariable slot.
#[derive(Clone, Debug)]
pub struct SlotSpec {
    /// Dense slot index (`0..N`).
    pub id: u32,
    /// Symbol name without leading `$` (`"_"` for anonymous wildcard).
    pub name: String,
    /// True when anonymous (`$_`, `${_:kind}`, `$...`).
    pub anonymous: bool,
    /// Explicit inline or constraint-merged `SlotKind`.
    pub kind: Option<SlotKind>,
    /// Cardinality quantifier.
    pub quant: SlotQuant,
    /// Trailing prime `'` (`$x'` or `${x:ident}'`).
    pub primed: bool,
    /// Byte span in the pattern source where this slot was declared.
    pub span: (usize, usize),
    /// Synthetic Zed identifier injected for surface parsing.
    pub synthetic_ident: String,
}

/// Kind of token emitted by [`lex_pattern`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatTokenKind {
    /// Atomic metavariable slot referencing `SlotSpec.id`.
    MetaSlot(u32),
    /// Raw Zed source chunk (identifiers, punctuation, literals, keywords).
    Raw(String),
}

/// Token in the lexed pattern stream.
#[derive(Clone, Debug)]
pub struct PatToken {
    /// Token payload.
    pub kind: PatTokenKind,
    /// Byte span in pattern source.
    pub span: (usize, usize),
}

/// Result of Stage-1 pattern lexing.
#[derive(Clone, Debug)]
pub struct LexedPattern {
    /// Lexed token stream.
    pub tokens: Vec<PatToken>,
    /// All slot specifications in declaration order.
    pub slots: Vec<SlotSpec>,
    /// Declared named symbols -> `(slot_id, span)` for uniqueness checks.
    pub declared: BTreeMap<String, (u32, (usize, usize))>,
}

/// Lexes a pattern (and validates global uniqueness across `signature` and `slots[*].type`).
pub fn lex_pattern(
    src: &str,
    constraints: &BTreeMap<String, SlotConstraint>,
    extra_sources: &[&str],
    where_syms: &[(&str, &str)],
) -> Result<LexedPattern, PatError> {
    let mut lx = Lexer::new(src, constraints);
    lx.lex_all(0, src.len())?;
    for extra in extra_sources {
        lx.scan_extra_slots(extra)?;
    }
    for key in constraints.keys() {
        let norm = AstMatchRequest::norm_sym_key(key);
        if norm == "match" {
            return Err(PatError::new(
                "E_PAT_RESERVED_SYMBOL",
                "reserved symbol `$match` cannot be constrained in `slots`",
            ));
        }
        if !lx.declared.contains_key(&norm) {
            return Err(PatError::new(
                "E_PAT_UNKNOWN_SYMBOL",
                format!("`slots` references undeclared symbol `${norm}`"),
            ));
        }
    }
    for (a, b) in where_syms {
        for sym in [*a, *b] {
            let norm = AstMatchRequest::norm_sym_key(sym);
            if norm != "match" && !lx.declared.contains_key(&norm) {
                return Err(PatError::new(
                    "E_PAT_UNKNOWN_SYMBOL",
                    format!("`where` references undeclared symbol `${norm}`"),
                ));
            }
        }
    }
    Ok(LexedPattern {
        tokens: lx.tokens,
        slots: lx.slots,
        declared: lx.declared,
    })
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    constraints: &'a BTreeMap<String, SlotConstraint>,
    tokens: Vec<PatToken>,
    slots: Vec<SlotSpec>,
    declared: BTreeMap<String, (u32, (usize, usize))>,
    raw_buf: String,
    raw_start: usize,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str, constraints: &'a BTreeMap<String, SlotConstraint>) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            constraints,
            tokens: Vec::new(),
            slots: Vec::new(),
            declared: BTreeMap::new(),
            raw_buf: String::new(),
            raw_start: 0,
        }
    }

    fn flush_raw(&mut self, end: usize) {
        if !self.raw_buf.is_empty() {
            let text = std::mem::take(&mut self.raw_buf);
            self.tokens.push(PatToken {
                kind: PatTokenKind::Raw(text),
                span: (self.raw_start, end),
            });
        }
    }

    fn push_raw_char(&mut self, pos: usize, ch: char) {
        if self.raw_buf.is_empty() {
            self.raw_start = pos;
        }
        self.raw_buf.push(ch);
    }

    fn lex_all(&mut self, start: usize, end: usize) -> Result<(), PatError> {
        let mut i = start;
        while i < end {
            let b = self.bytes[i];
            if b == b'/' && i + 1 < end && self.bytes[i + 1] == b'/' {
                i = skip_line_comment(self.bytes, i, end);
                continue;
            }
            if b == b'/' && i + 1 < end && self.bytes[i + 1] == b'*' {
                i = skip_block_comment(self.bytes, i, end);
                continue;
            }
            if b == b'"' {
                i = self.lex_string_literal(i, end)?;
                continue;
            }
            if b == b'$' {
                self.flush_raw(i);
                i = self.lex_meta_slot(i, end)?;
                continue;
            }
            let ch = self.src[i..end].chars().next().unwrap_or('\0');
            self.push_raw_char(i, ch);
            i += ch.len_utf8();
        }
        self.flush_raw(end);
        Ok(())
    }

    fn lex_string_literal(&mut self, start: usize, end: usize) -> Result<usize, PatError> {
        let triple = start + 2 < end && &self.bytes[start..start + 3] == b"\"\"\"";
        let quote_len = if triple { 3 } else { 1 };
        for k in 0..quote_len {
            self.push_raw_char(start + k, '"');
        }
        let mut i = start + quote_len;
        while i < end {
            if self.bytes[i] == b'\\' && i + 1 < end {
                let ch1 = self.src[i..end].chars().next().unwrap_or('\\');
                self.push_raw_char(i, ch1);
                i += 1;
                let ch2 = self.src[i..end].chars().next().unwrap_or('\0');
                self.push_raw_char(i, ch2);
                i += ch2.len_utf8();
                continue;
            }
            if self.bytes[i] == b'$' && i + 1 < end && self.bytes[i + 1] == b'{' {
                let hole_end = find_matching_brace(self.bytes, i + 1, end).ok_or_else(|| {
                    PatError::new(
                        "E_PAT_SYNTAX",
                        "unterminated `${...}` string interpolation hole",
                    )
                    .with_span(i, end)
                })?;
                self.push_raw_char(i, '$');
                self.push_raw_char(i + 1, '{');
                self.flush_raw(i + 2);
                self.lex_all(i + 2, hole_end)?;
                self.push_raw_char(hole_end, '}');
                i = hole_end + 1;
                continue;
            }
            if triple && i + 2 < end && &self.bytes[i..i + 3] == b"\"\"\"" {
                for k in 0..3 {
                    self.push_raw_char(i + k, '"');
                }
                return Ok(i + 3);
            }
            if !triple && self.bytes[i] == b'"' {
                self.push_raw_char(i, '"');
                return Ok(i + 1);
            }
            let ch = self.src[i..end].chars().next().unwrap_or('\0');
            self.push_raw_char(i, ch);
            i += ch.len_utf8();
        }
        Err(
            PatError::new("E_PAT_SYNTAX", "unterminated string literal in pattern")
                .with_span(start, end),
        )
    }

    fn lex_meta_slot(&mut self, start: usize, end: usize) -> Result<usize, PatError> {
        if start + 1 < end && self.bytes[start + 1] == b'{' {
            self.lex_braced_slot(start, end)
        } else {
            self.lex_bare_slot(start, end)
        }
    }

    fn lex_bare_slot(&mut self, start: usize, end: usize) -> Result<usize, PatError> {
        let mut i = start + 1;
        let has_dots = i + 2 < end && &self.bytes[i..i + 3] == b"...";
        if has_dots {
            i += 3;
        }
        let name_start = i;
        let name = if i < end && self.bytes[i] == b'_' {
            i += 1;
            if i < end && is_ident_cont(self.bytes[i]) {
                return Err(PatError::new(
                    "E_PAT_SYNTAX",
                    "slot names cannot start with `_` unless anonymous `$_`",
                )
                .with_span(start, i + 1));
            }
            "_".to_owned()
        } else if i < end && self.bytes[i].is_ascii_alphabetic() {
            i += 1;
            while i < end && is_ident_cont(self.bytes[i]) {
                i += 1;
            }
            self.src[name_start..i].to_owned()
        } else if has_dots {
            "_".to_owned()
        } else {
            return Err(
                PatError::new("E_PAT_SYNTAX", "expected slot name after `$`").with_span(start, i),
            );
        };
        let primed = if i < end && self.bytes[i] == b'\'' {
            i += 1;
            true
        } else {
            false
        };
        // Normative E_PAT_UNBRACED_MODIFIER: bare `$name` immediately followed by `{`, `?`, `*`, `+`
        // (Note: `?.` is safe navigation `$x?.field`, NOT a `?` modifier; `...` is allowed before `$`, not after)
        if i < end && matches!(self.bytes[i], b'{' | b'?' | b'*' | b'+') {
            let next_is_dot = self.bytes[i] == b'?' && i + 1 < end && self.bytes[i + 1] == b'.';
            if !next_is_dot {
                let bad_ch = self.bytes[i] as char;
                let sug = format!("${{{}{name}{bad_ch}}}", if has_dots { "..." } else { "" });
                return Err(PatError::new(
                    "E_PAT_UNBRACED_MODIFIER",
                    format!(
                        "unbraced modifier `{bad_ch}` immediately after `${name}` collides with Zed syntax"
                    ),
                )
                .with_span(start, i + 1)
                .with_suggestion(format!("enclose slot modifiers in braces: `{sug}`")));
            }
        }
        let quant = if has_dots {
            SlotQuant::variadic_any()
        } else {
            SlotQuant::single()
        };
        let id = self.register_slot(name, None, quant, primed, (start, i))?;
        self.tokens.push(PatToken {
            kind: PatTokenKind::MetaSlot(id),
            span: (start, i),
        });
        Ok(i)
    }

    fn lex_braced_slot(&mut self, start: usize, end: usize) -> Result<usize, PatError> {
        let close = find_matching_brace(self.bytes, start + 1, end).ok_or_else(|| {
            PatError::new("E_PAT_SYNTAX", "unterminated `${...}` metavariable slot")
                .with_span(start, end)
        })?;
        let inner = self.src[start + 2..close].trim();
        let (name, kind, quant) = parse_braced_inner(inner, (start, close + 1))?;
        let mut after = close + 1;
        let primed = if after < end && self.bytes[after] == b'\'' {
            after += 1;
            true
        } else {
            false
        };
        let id = self.register_slot(name, kind, quant, primed, (start, after))?;
        self.tokens.push(PatToken {
            kind: PatTokenKind::MetaSlot(id),
            span: (start, after),
        });
        Ok(after)
    }

    fn register_slot(
        &mut self,
        name: String,
        inline_kind: Option<SlotKind>,
        mut quant: SlotQuant,
        mut primed: bool,
        span: (usize, usize),
    ) -> Result<u32, PatError> {
        if name == "match" {
            return Err(PatError::new(
                "E_PAT_RESERVED_SYMBOL",
                "`$match` is reserved for the root matched AST fragment and cannot be declared",
            )
            .with_span(span.0, span.1)
            .with_suggestion("rename the slot (e.g. `$m` or `$node`)"));
        }
        let anonymous = name == "_";
        if !anonymous && let Some((_, prev_span)) = self.declared.get(&name) {
            return Err(PatError::new(
                "E_PAT_DUPLICATE_SYMBOL",
                format!("duplicate named metavariable `${name}` in pattern"),
            )
            .with_span(span.0, span.1)
            .with_second_span(prev_span.0, prev_span.1)
            .with_suggestion(format!(
                "use distinct names `${name}_1` and `${name}_2` with `where: [{{\"same_symbol\": [\"${name}_1\", \"${name}_2\"]}}]`"
            )));
        }
        let mut kind = inline_kind;
        if !anonymous && let Some(c) = self.constraints.get(&name) {
            if let Some(ck) = c.kind {
                if let Some(ik) = inline_kind
                    && ik != ck
                {
                    return Err(PatError::new(
                        "E_PAT_KIND_MISMATCH",
                        format!("conflicting slot kinds on `${name}`: inline `{ik:?}` vs constraint `{ck:?}`"),
                    )
                    .with_span(span.0, span.1));
                }
                kind = Some(ck);
            }
            if let Some(lo) = c.min {
                quant.min = lo;
                quant.variadic = true;
            }
            if let Some(hi) = c.max {
                quant.max = Some(hi);
                quant.variadic = true;
            }
            if c.primed == Some(true) {
                primed = true;
            }
        }
        if let Some(mx) = quant.max
            && quant.min > mx
        {
            return Err(PatError::new(
                "E_PAT_SYNTAX",
                format!(
                    "invalid quantifier bounds on `${name}`: min {} > max {mx}",
                    quant.min
                ),
            )
            .with_span(span.0, span.1));
        }
        let id = u32::try_from(self.slots.len()).unwrap_or(u32::MAX);
        let synthetic_ident = format!("__zpat_s_{id}__");
        if !anonymous {
            self.declared.insert(name.clone(), (id, span));
        }
        self.slots.push(SlotSpec {
            id,
            name,
            anonymous,
            kind,
            quant,
            primed,
            span,
            synthetic_ident,
        });
        Ok(id)
    }

    fn scan_extra_slots(&mut self, extra: &str) -> Result<(), PatError> {
        let mut sub = Lexer::new(extra, self.constraints);
        sub.declared.clone_from(&self.declared);
        sub.lex_all(0, extra.len())?;
        self.declared = sub.declared;
        Ok(())
    }
}
