//! Precomputed `O(L)` line/scalar/UTF-16 index and linear-time pattern matcher.

#![forbid(unsafe_code)]

use super::{CaptureRecord, LspPos};

/// Precomputed `O(L)` line/scalar/UTF-16 index for `O(log L)` `CaptureRecord` coordinates.
pub struct LineIndex {
    line_byte_starts: Vec<usize>,
    line_char_starts: Vec<usize>,
}

impl LineIndex {
    /// Builds a `LineIndex` in a single `O(bytes)` pass over `source`.
    #[must_use]
    pub fn new(source: &str) -> Self {
        let mut line_byte_starts = vec![0usize];
        let mut line_char_starts = vec![0usize];
        let mut char_idx = 0usize;
        for (byte_idx, ch) in source.char_indices() {
            char_idx += 1;
            if ch == '\n' {
                line_byte_starts.push(byte_idx + 1);
                line_char_starts.push(char_idx);
            }
        }
        Self {
            line_byte_starts,
            line_char_starts,
        }
    }

    /// Computes `(line_1based, col_scalar_0based, char_offset_0based, LspPos)` in `O(log L)`.
    #[must_use]
    pub fn locate(&self, source: &str, byte_off: usize) -> (u32, u32, usize, LspPos) {
        let clamped = byte_off.min(source.len());
        let line_idx = match self.line_byte_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_byte_starts[line_idx];
        let prefix = source.get(line_start..clamped).unwrap_or("");
        let col_scalar = prefix.chars().count();
        let col_utf16: usize = prefix.chars().map(char::len_utf16).sum();
        let char_offset = self.line_char_starts[line_idx] + col_scalar;
        (
            u32::try_from(line_idx + 1).unwrap_or(u32::MAX),
            u32::try_from(col_scalar).unwrap_or(u32::MAX),
            char_offset,
            LspPos {
                line: u32::try_from(line_idx).unwrap_or(u32::MAX),
                character: u32::try_from(col_utf16).unwrap_or(u32::MAX),
            },
        )
    }

    /// Builds a [`CaptureRecord`] for byte span `[start, end)` in `source`.
    #[must_use]
    pub fn capture_record(
        &self,
        source: &str,
        file: &str,
        uri: &str,
        start: usize,
        end: usize,
        ast_kind: impl Into<String>,
    ) -> CaptureRecord {
        let s = start.min(source.len());
        let e = end.clamp(s, source.len());
        let (line, col, char_offset, lsp_start) = self.locate(source, s);
        let (end_line, end_col, end_char_offset, lsp_end) = self.locate(source, e);
        CaptureRecord {
            file: file.to_owned(),
            uri: uri.to_owned(),
            line,
            col,
            end_line,
            end_col,
            char_offset,
            end_char_offset,
            byte_offset: s,
            end_byte_offset: e,
            lsp_start,
            lsp_end,
            span: source.get(s..e).unwrap_or("").to_owned(),
            ast_kind: ast_kind.into(),
            enclosing_symbol: None,
            file_hash: None,
            inferred_type: None,
            inferred: None,
            def_location: None,
            present: None,
            matched_count: None,
            elements: None,
        }
    }
}

/// Linear-time glob/substring/charset matcher (zero external regex dependencies).
#[must_use]
pub fn match_simple_pattern(pattern: &str, text: &str) -> bool {
    let anchored_start = pattern.starts_with('^');
    let anchored_end = pattern.ends_with('$');
    let mut core = pattern;
    if anchored_start {
        core = &core[1..];
    }
    if anchored_end && !core.is_empty() {
        core = &core[..core.len() - 1];
    }
    let norm = core.replace(".*", "*").replace('.', "?");
    let has_wild = norm.contains('*') || norm.contains('?') || norm.contains('[');
    if !has_wild && !anchored_start && !anchored_end {
        return text.contains(&norm);
    }
    let full = match (anchored_start, anchored_end) {
        (true, true) => norm,
        (true, false) => format!("{norm}*"),
        (false, true) => format!("*{norm}"),
        (false, false) => format!("*{norm}*"),
    };
    let p: Vec<char> = full.chars().collect();
    let t: Vec<char> = text.chars().collect();
    glob_dp(&p, &t)
}

fn glob_dp(pat: &[char], txt: &[char]) -> bool {
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star_p, mut star_t) = (None, 0usize);
    while ti < txt.len() {
        if pi < pat.len() && pat[pi] == '*' {
            star_p = Some(pi);
            star_t = ti;
            pi += 1;
        } else if pi < pat.len()
            && pat[pi] == '['
            && let Some((next_p, matched)) = match_charset(pat, pi, txt[ti])
        {
            if matched {
                pi = next_p;
                ti += 1;
            } else if let Some(sp) = star_p {
                pi = sp + 1;
                star_t += 1;
                ti = star_t;
            } else {
                return false;
            }
        } else if pi < pat.len() && (pat[pi] == '?' || pat[pi] == txt[ti]) {
            pi += 1;
            ti += 1;
        } else if let Some(sp) = star_p {
            pi = sp + 1;
            star_t += 1;
            ti = star_t;
        } else {
            return false;
        }
    }
    while pi < pat.len() && pat[pi] == '*' {
        pi += 1;
    }
    pi == pat.len()
}

fn match_charset(pat: &[char], start: usize, ch: char) -> Option<(usize, bool)> {
    let mut i = start + 1;
    let negate = pat.get(i) == Some(&'^') || pat.get(i) == Some(&'!');
    if negate {
        i += 1;
    }
    let mut hit = false;
    while i < pat.len() && pat[i] != ']' {
        if i + 2 < pat.len() && pat[i + 1] == '-' && pat[i + 2] != ']' {
            if ch >= pat[i] && ch <= pat[i + 2] {
                hit = true;
            }
            i += 3;
        } else {
            if ch == pat[i] {
                hit = true;
            }
            i += 1;
        }
    }
    if i < pat.len() && pat[i] == ']' {
        Some((i + 1, if negate { !hit } else { hit }))
    } else {
        None
    }
}
