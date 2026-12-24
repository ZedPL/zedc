//! Banned-prose hygiene scanner for `xtask check-dag` (`RUST_STANDARDS.md`).
//!
//! Scans Rust source files across every workspace crate (`src/`, `tests/`,
//! `benches/`, `examples/`) in a single iterative lexical pass, inspecting only
//! comments, doc comments, string literals, and `#[test]` function names while
//! ignoring ordinary Rust code identifiers (such as `LogicGate` or
//! `let gate = Barrier::new(2)`).

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use crate::hygiene::skip_char_or_lifetime;
use crate::hygiene_docs::{is_banned_brand_token, is_banned_model_token};

/// Scans all workspace crates' Rust source files and rejects banned prose terms
/// in comments, doc comments, diagnostics, string literals, and test titles.
pub(crate) fn check_banned_prose(members: &[(String, PathBuf)]) -> Result<()> {
    for (pkg, crate_dir) in members {
        for path in collect_crate_rs_files(crate_dir)? {
            if is_scanner_self_file(pkg, crate_dir, &path) {
                continue;
            }
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            let check_brand = path
                .strip_prefix(crate_dir)
                .is_ok_and(|rel| rel.starts_with("src"));
            if let Some((line, term)) = find_banned_prose_opts(&text, check_brand) {
                bail!(
                    "banned prose term `{term}` in crate `{pkg}` at {}:{line}",
                    path.display(),
                );
            }
        }
    }
    Ok(())
}

fn is_scanner_self_file(pkg: &str, crate_dir: &Path, path: &Path) -> bool {
    let Some(r) = path.strip_prefix(crate_dir).ok().and_then(Path::to_str) else {
        return false;
    };
    matches!(
        (pkg, r),
        (
            "zedc",
            "src/mcp_access_notice.rs"
                | "src/mcp_install.rs"
                | "src/mcp_install_fmt.rs"
                | "src/mcp_install_tests.rs"
        ) | (
            "xtask",
            "src/hygiene_docs.rs" | "src/hygiene_prose.rs" | "src/hygiene_prose_tests.rs"
        )
    )
}

fn collect_crate_rs_files(crate_dir: &Path) -> Result<Vec<PathBuf>> {
    let (mut out, mut stack) = (Vec::new(), Vec::new());
    for sub in ["src", "tests", "benches", "examples"] {
        let dir = crate_dir.join(sub);
        if dir.is_dir() {
            stack.push(dir);
        }
    }
    while let Some(dir) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&dir) else {
            bail!("failed to read directory {}", dir.display());
        };
        let mut entries = Vec::new();
        for e in rd {
            let e = e?;
            let ft = e.file_type()?;
            entries.push((e.path(), ft.is_dir(), ft.is_file()));
        }
        entries.sort();
        for (path, is_dir, is_file) in entries {
            if is_dir {
                stack.push(path);
            } else if is_file && path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

#[cfg(test)]
pub(crate) fn find_banned_prose(src: &str) -> Option<(usize, &'static str)> {
    find_banned_prose_opts(src, true)
}

fn find_banned_prose_opts(src: &str, check_brand: bool) -> Option<(usize, &'static str)> {
    let mut state = ScanState {
        src,
        bytes: src.as_bytes(),
        i: 0,
        line: 1,
        saw_test_attr: false,
        check_brand,
        comment_tokens: Vec::new(),
    };
    while state.i < state.bytes.len() {
        if let Some(hit) = state.step() {
            return Some(hit);
        }
    }
    None
}

struct ScanState<'a> {
    src: &'a str,
    bytes: &'a [u8],
    i: usize,
    line: usize,
    saw_test_attr: bool,
    check_brand: bool,
    comment_tokens: Vec<(String, usize)>,
}

impl ScanState<'_> {
    fn step(&mut self) -> Option<(usize, &'static str)> {
        let i = self.i;
        match self.bytes[i] {
            b' ' | b'\t' | b'\r' => self.i += 1,
            b'\n' => {
                self.line += 1;
                self.i += 1;
            }
            b'/' if self.bytes.get(i + 1) == Some(&b'/') => return self.scan_line_comment(),
            b'/' if self.bytes.get(i + 1) == Some(&b'*') => {
                self.comment_tokens.clear();
                let (end, added, inner) = scan_block_comment(self.src, i + 2);
                let hit = scan_prose_str(inner, self.line, self.check_brand);
                (self.i, self.line) = (end, self.line + added);
                return hit;
            }
            b'"' => return self.scan_quoted(i + 1),
            b'r' if starts_raw_string(self.bytes, i) => return self.scan_raw(i),
            b'b' | b'c' if self.bytes.get(i + 1) == Some(&b'"') => return self.scan_quoted(i + 2),
            b'b' | b'c'
                if self.bytes.get(i + 1) == Some(&b'r') && starts_raw_string(self.bytes, i + 1) =>
            {
                return self.scan_raw(i + 1);
            }
            b'\'' => {
                self.comment_tokens.clear();
                self.i = skip_char_or_lifetime(self.src, i);
            }
            b'#' if let Some((b_idx, ws_nl)) = skip_hash_to_bracket(self.bytes, i + 1) => {
                self.comment_tokens.clear();
                let (end, added, attr_hit, is_test) =
                    scan_attribute(self.src, b_idx + 1, self.line + ws_nl, self.check_brand);
                (self.i, self.line) = (end, self.line + ws_nl + added);
                self.saw_test_attr |= is_test;
                return attr_hit;
            }
            _ => return self.scan_code_char(),
        }
        None
    }

    fn scan_line_comment(&mut self) -> Option<(usize, &'static str)> {
        let start = self.i + 2;
        let end = scan_line_end(self.bytes, start);
        tokenize_prose(&self.src[start..end], self.line, &mut self.comment_tokens);
        self.i = end;
        check_prose_tokens(&self.comment_tokens, self.check_brand)
    }

    fn scan_quoted(&mut self, start: usize) -> Option<(usize, &'static str)> {
        self.comment_tokens.clear();
        let (end, added, inner) = scan_quoted_string(self.src, start);
        let hit = scan_prose_str(inner, self.line, self.check_brand);
        (self.i, self.line) = (end, self.line + added);
        hit
    }
    fn scan_raw(&mut self, start: usize) -> Option<(usize, &'static str)> {
        self.comment_tokens.clear();
        let (end, added, inner) = scan_raw_string(self.src, start);
        let hit = scan_prose_str(inner, self.line, self.check_brand);
        (self.i, self.line) = (end, self.line + added);
        hit
    }

    fn scan_code_char(&mut self) -> Option<(usize, &'static str)> {
        self.comment_tokens.clear();
        let ch = self.src[self.i..].chars().next()?;
        if !is_ident_start(ch) {
            if matches!(ch, ';' | '{' | '}') {
                self.saw_test_attr = false;
            }
            self.i += ch.len_utf8();
            return None;
        }
        let end = scan_ident_end(self.src, self.i + ch.len_utf8());
        let ident = &self.src[self.i..end];
        if self.saw_test_attr && ident == "fn" {
            self.saw_test_attr = false;
            if let Some((name, name_line, after)) = read_next_ident(self.src, end, self.line) {
                (self.i, self.line) = (after, name_line);
                return scan_prose_str(name, name_line, self.check_brand);
            }
        } else if self.saw_test_attr && !is_fn_prefix_kw(ident) {
            self.saw_test_attr = false;
        }
        self.i = end;
        None
    }
}

fn is_fn_prefix_kw(ident: &str) -> bool {
    matches!(
        ident,
        "pub" | "crate" | "super" | "in" | "async" | "unsafe" | "const" | "extern"
    )
}

fn read_next_ident(src: &str, mut i: usize, mut line: usize) -> Option<(&str, usize, usize)> {
    let bytes = src.as_bytes();
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' => i += 1,
            b'\n' => {
                line += 1;
                i += 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => i = scan_line_end(bytes, i + 2),
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let (end, added, _) = scan_block_comment(src, i + 2);
                (i, line) = (end, line + added);
            }
            _ => break,
        }
    }
    if bytes.get(i..i + 2) == Some(b"r#") {
        i += 2;
    }
    let ch = src[i..].chars().next()?;
    let end = is_ident_start(ch).then(|| scan_ident_end(src, i + ch.len_utf8()))?;
    Some((&src[i..end], line, end))
}

fn scan_attribute(
    src: &str,
    mut i: usize,
    start_line: usize,
    cb: bool,
) -> (usize, usize, Option<(usize, &'static str)>, bool) {
    let bytes = src.as_bytes();
    let (mut depth, mut added, mut code_body, mut hit) = (1usize, 0usize, String::new(), None);
    while i < bytes.len() && depth > 0 {
        match bytes[i] {
            b'\n' => (added, i) = (added + 1, i + 1),
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                let end = scan_line_end(bytes, i + 2);
                hit = hit.or_else(|| scan_prose_str(&src[i + 2..end], start_line + added, cb));
                i = end;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let (end, lines, inner) = scan_block_comment(src, i + 2);
                hit = hit.or_else(|| scan_prose_str(inner, start_line + added, cb));
                (i, added) = (end, added + lines);
            }
            b'\'' => i = skip_char_or_lifetime(src, i),
            b'"' => {
                let (end, lines, inner) = scan_quoted_string(src, i + 1);
                hit = hit.or_else(|| scan_prose_str(inner, start_line + added, cb));
                (i, added) = (end, added + lines);
            }
            b'r' if starts_raw_string(bytes, i) => {
                let (end, lines, inner) = scan_raw_string(src, i);
                hit = hit.or_else(|| scan_prose_str(inner, start_line + added, cb));
                (i, added) = (end, added + lines);
            }
            b'[' => (depth, i) = (depth + 1, i + 1),
            b']' => (depth, i) = (depth - 1, i + 1),
            b => {
                if depth == 1 && !b.is_ascii_whitespace() {
                    code_body.push(char::from(b));
                }
                i += 1;
            }
        }
    }
    let is_test = code_body == "test"
        || code_body
            .rsplit_once("::")
            .is_some_and(|(_, t)| t == "test");
    (i, added, hit, is_test)
}

fn scan_prose_str(text: &str, start_line: usize, cb: bool) -> Option<(usize, &'static str)> {
    let mut tokens = Vec::new();
    tokenize_prose(text, start_line, &mut tokens);
    check_prose_tokens(&tokens, cb)
}

fn tokenize_prose(text: &str, start_line: usize, out: &mut Vec<(String, usize)>) {
    let mut line = start_line;
    let mut cur = String::new();
    let mut cur_line = start_line;
    for ch in text.chars() {
        if ch == '\n' {
            flush_token(&mut cur, cur_line, out);
            line += 1;
            continue;
        }
        if ch.is_ascii_alphanumeric() || ch == '.' || ch == '%' {
            if cur.is_empty() {
                cur_line = line;
            }
            cur.push(ch.to_ascii_lowercase());
        } else {
            flush_token(&mut cur, cur_line, out);
        }
    }
    flush_token(&mut cur, cur_line, out);
}

fn flush_token(cur: &mut String, line: usize, out: &mut Vec<(String, usize)>) {
    let trimmed = cur.trim_matches('.');
    if !trimmed.is_empty() {
        out.push((trimmed.to_owned(), line));
    }
    cur.clear();
}

const BANNED_SINGLE_WORDS: &[(&str, &str)] = &[
    ("golden", "golden"),
    ("seam", "seam"),
    ("seams", "seam"),
    ("leverage", "leverage"),
    ("leverages", "leverage"),
    ("leveraging", "leverage"),
    ("leveraged", "leverage"),
    ("guardrail", "guardrail"),
    ("guardrails", "guardrail"),
];

const GATE_PREFIX_WORDS: &str = concat!(
    "test tests check checks coverage scaling pmu perf performance verification verify ci ",
    "release merge quality hard soft pass passing fail failing audit review stage phase ",
    "wave ring build lint clippy hygiene parity safety soundness bench benchmark regression ",
    "acceptance conformance final mandatory blocking preflight milestone"
);

fn is_gate_prefix(word: &str) -> bool {
    GATE_PREFIX_WORDS.split(' ').any(|p| p == word)
}

const GATE_SUFFIX_QUALIFIERS: &[&str] = &[
    "pass", "passed", "passing", "fail", "failed", "failing", "check", "checks", "reject",
    "rejects", "rejected", "catch", "catches", "caught", "enforce", "enforces", "enforced",
    "block", "blocks", "blocked",
];

fn is_ratio_or_percent_token(tok: &str) -> bool {
    let bytes = tok.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_digit() && matches!(bytes[bytes.len() - 1], b'x' | b'%')
}

fn is_numbered_gate_token(tok: &str) -> bool {
    tok.strip_prefix("gate")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

fn check_prose_tokens(tokens: &[(String, usize)], cb: bool) -> Option<(usize, &'static str)> {
    for idx in 0..tokens.len() {
        let (word, line) = (&tokens[idx].0, tokens[idx].1);
        if let Some((_, label)) = BANNED_SINGLE_WORDS.iter().find(|&&(p, _)| word == p) {
            return Some((line, label));
        }
        if is_banned_model_token(word) {
            return Some((line, "AI model name"));
        }
        if cb && word.split('.').any(is_banned_brand_token) {
            return Some((line, "legacy brand (use zedpl)"));
        }
        let next = |off: usize| tokens.get(idx + off).map(|(w, _)| w.as_str());
        if word == "russian" && matches!(next(1), Some("doll" | "dolls")) {
            return Some((line, "Russian doll"));
        }
        if word == "single"
            && next(1) == Some("source")
            && next(2) == Some("of")
            && next(3) == Some("truth")
        {
            return Some((line, "single source of truth"));
        }
        if is_numbered_gate_token(word) {
            return Some((line, "milestone gate"));
        }
        if word == "gate" || word == "gates" {
            let prev_hit = idx > 0
                && (is_gate_prefix(&tokens[idx - 1].0)
                    || is_ratio_or_percent_token(&tokens[idx - 1].0));
            let next_hit = next(1).is_some_and(|w| {
                w.bytes().next().is_some_and(|b| b.is_ascii_digit())
                    || GATE_SUFFIX_QUALIFIERS.contains(&w)
            });
            if prev_hit || next_hit {
                return Some((line, "milestone gate"));
            }
        }
    }
    None
}

fn scan_line_end(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn scan_block_comment(src: &str, start: usize) -> (usize, usize, &str) {
    let (bytes, mut i, mut depth, mut lines) = (src.as_bytes(), start, 1usize, 0usize);
    while i < bytes.len() && depth > 0 {
        if bytes.get(i..i + 2) == Some(b"/*") {
            (depth, i) = (depth + 1, i + 2);
        } else if bytes.get(i..i + 2) == Some(b"*/") {
            (depth, i) = (depth - 1, i + 2);
        } else {
            lines += usize::from(bytes[i] == b'\n');
            i += 1;
        }
    }
    let body_end = if depth == 0 { i.saturating_sub(2) } else { i };
    (i, lines, &src[start..body_end])
}

fn scan_quoted_string(src: &str, start: usize) -> (usize, usize, &str) {
    let (bytes, mut i, mut lines) = (src.as_bytes(), start, 0usize);
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            lines += usize::from(bytes.get(i + 1) == Some(&b'\n'));
            i = (i + 2).min(bytes.len());
        } else if bytes[i] == b'"' {
            return (i + 1, lines, &src[start..i]);
        } else {
            lines += usize::from(bytes[i] == b'\n');
            i += 1;
        }
    }
    (i, lines, &src[start..i])
}

fn skip_hashes(bytes: &[u8], mut j: usize) -> usize {
    while bytes.get(j) == Some(&b'#') {
        j += 1;
    }
    j
}

fn starts_raw_string(bytes: &[u8], i: usize) -> bool {
    bytes.get(skip_hashes(bytes, i + 1)) == Some(&b'"')
}

fn scan_raw_string(src: &str, i: usize) -> (usize, usize, &str) {
    let bytes = src.as_bytes();
    let j = skip_hashes(bytes, i + 1);
    let (hashes, start, mut lines) = (j - (i + 1), j + 1, 0usize);
    let mut j = start;
    while j < bytes.len() {
        if bytes[j] == b'"'
            && bytes
                .get(j + 1..j + 1 + hashes)
                .is_some_and(|s| s.iter().all(|&b| b == b'#'))
        {
            return (j + 1 + hashes, lines, &src[start..j]);
        }
        lines += usize::from(bytes[j] == b'\n');
        j += 1;
    }
    (j, lines, &src[start..j])
}

fn skip_hash_to_bracket(bytes: &[u8], mut j: usize) -> Option<(usize, usize)> {
    let mut nl = 0usize;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        nl += usize::from(bytes[j] == b'\n');
        j += 1;
    }
    (bytes.get(j) == Some(&b'[')).then_some((j, nl))
}
fn is_ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn scan_ident_end(src: &str, mut i: usize) -> usize {
    while let Some(c) = src[i..]
        .chars()
        .next()
        .filter(|&c| c.is_alphanumeric() || c == '_')
    {
        i += c.len_utf8();
    }
    i
}
