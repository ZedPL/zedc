//! Braced slot parser, quantifier parser, and lexical trivia helpers.

#![forbid(unsafe_code)]

use super::pattern_lex::SlotQuant;
use super::{PatError, SlotKind};

pub(super) fn parse_braced_inner(
    inner: &str,
    span: (usize, usize),
) -> Result<(String, Option<SlotKind>, SlotQuant), PatError> {
    let mut rest = inner;
    let has_dots = if let Some(r) = rest.strip_prefix("...") {
        rest = r;
        true
    } else {
        false
    };
    let name_end = rest
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .unwrap_or(rest.len());
    let name = &rest[..name_end];
    if name.is_empty() || (name.starts_with('_') && name != "_") {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            format!("invalid slot name in `${{{inner}}}`"),
        )
        .with_span(span.0, span.1));
    }
    rest = &rest[name_end..];
    let kind = if let Some(after_colon) = rest.strip_prefix(':') {
        let k_end = after_colon
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(after_colon.len());
        let k_str = &after_colon[..k_end];
        let parsed = SlotKind::parse(k_str).ok_or_else(|| {
            PatError::new(
                "E_PAT_KIND_MISMATCH",
                format!("unknown slot kind `{k_str}`"),
            )
            .with_span(span.0, span.1)
        })?;
        rest = &after_colon[k_end..];
        Some(parsed)
    } else {
        None
    };
    let quant = parse_quantifier(rest.trim(), has_dots, span)?;
    Ok((name.to_owned(), kind, quant))
}

fn parse_quantifier(q: &str, has_dots: bool, span: (usize, usize)) -> Result<SlotQuant, PatError> {
    if q.is_empty() {
        return Ok(if has_dots {
            SlotQuant::variadic_any()
        } else {
            SlotQuant::single()
        });
    }
    if q == "?" {
        return Ok(SlotQuant::optional_one());
    }
    if q == "*" {
        return Ok(SlotQuant::variadic_any());
    }
    if q == "+" {
        return Ok(SlotQuant {
            min: 1,
            max: None,
            variadic: true,
            optional: false,
        });
    }
    if let Some(body) = q.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        let (min, max) = parse_brace_bounds(body.trim(), span)?;
        return Ok(SlotQuant {
            min,
            max,
            variadic: true,
            optional: false,
        });
    }
    Err(
        PatError::new("E_PAT_SYNTAX", format!("invalid slot quantifier `{q}`"))
            .with_span(span.0, span.1),
    )
}

fn parse_brace_bounds(
    body: &str,
    span: (usize, usize),
) -> Result<(usize, Option<usize>), PatError> {
    if let Some((a, b)) = body.split_once("..=") {
        let lo = if a.trim().is_empty() {
            0
        } else {
            parse_uint(a, span)?
        };
        let hi = parse_uint(b, span)?;
        if lo > hi {
            return Err(
                PatError::new("E_PAT_SYNTAX", format!("invalid range `{body}`"))
                    .with_span(span.0, span.1),
            );
        }
        return Ok((lo, Some(hi)));
    }
    if let Some((a, b)) = body.split_once("..") {
        let lo = if a.trim().is_empty() {
            0
        } else {
            parse_uint(a, span)?
        };
        if b.trim().is_empty() {
            return Ok((lo, None));
        }
        let hi_excl = parse_uint(b, span)?;
        if lo >= hi_excl {
            return Err(
                PatError::new("E_PAT_SYNTAX", format!("invalid half-open range `{body}`"))
                    .with_span(span.0, span.1),
            );
        }
        return Ok((lo, Some(hi_excl - 1)));
    }
    let exact = parse_uint(body, span)?;
    Ok((exact, Some(exact)))
}

fn parse_uint(s: &str, span: (usize, usize)) -> Result<usize, PatError> {
    s.trim().parse::<usize>().map_err(|_| {
        PatError::new(
            "E_PAT_SYNTAX",
            format!("expected non-negative integer, found `{s}`"),
        )
        .with_span(span.0, span.1)
    })
}

pub(super) fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(super) fn skip_line_comment(bytes: &[u8], start: usize, end: usize) -> usize {
    let mut i = start + 2;
    while i < end && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

pub(super) fn skip_block_comment(bytes: &[u8], start: usize, end: usize) -> usize {
    let mut i = start + 2;
    let mut depth = 1usize;
    while i + 1 < end && depth > 0 {
        if bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

pub(super) fn find_matching_brace(bytes: &[u8], open: usize, end: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open;
    while i < end {
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}
