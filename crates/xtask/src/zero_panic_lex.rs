//! Minimal `O(N)` comment/string-aware Zed lexer for `zero_panic_gate`.

#![forbid(unsafe_code)]

/// Token tags: `b'I'`=Ident, `b'A'`=Atom, `b'>'`=Arrow, `b'?'`=Other, else literal punct byte.
#[derive(Clone, Copy)]
pub(super) struct Tok(
    pub(super) u8,
    pub(super) usize,
    pub(super) usize,
    pub(super) usize,
);

fn skip_string(b: &[u8], mut i: usize, line: &mut usize) -> usize {
    let (n, tri) = (b.len(), i + 2 < b.len() && b[i..i + 3] == *b"\"\"\"");
    i += if tri { 3 } else { 1 };
    while i < n {
        if b[i] == b'\\' && i + 1 < n {
            *line += usize::from(tri && b[i + 1] == b'\n');
            i += 2;
        } else if (tri && i + 2 < n && b[i..i + 3] == *b"\"\"\"") || (!tri && b[i] == b'"') {
            return i + if tri { 3 } else { 1 };
        } else if !tri && b[i] == b'\n' {
            return i;
        } else {
            *line += usize::from(b[i] == b'\n');
            i += 1;
        }
    }
    i
}

fn lex_one(b: &[u8], i: usize, line: usize) -> (Tok, usize) {
    let (n, c) = (b.len(), b[i]);
    let id0 = |x: u8| x.is_ascii_alphabetic() || x == b'_';
    let idc = |x: u8| x.is_ascii_alphanumeric() || x == b'_';
    let scan = |mut e: usize, prime: bool| {
        while e < n && idc(b[e]) {
            e += 1;
        }
        e + usize::from(prime && e < n && b[e] == b'\'')
    };
    if c == b'#' && i + 1 < n && id0(b[i + 1]) {
        if b[i + 1] == b'_' && (i + 2 >= n || !idc(b[i + 2])) {
            return (Tok(b'?', i, i + 2, line), i + 2);
        }
        let e = scan(i + 2, true);
        return (Tok(b'A', i, e, line), e);
    }
    if id0(c) {
        let e = scan(i + 1, true);
        return (Tok(b'I', i, e, line), e);
    }
    if c.is_ascii_digit() {
        let e = scan(i + 1, false);
        return (Tok(b'?', i, e, line), e);
    }
    if c == b'-' && i + 1 < n && b[i + 1] == b'>' {
        let (k, w) = if i + 2 < n && b[i + 2] == b'?' {
            (b'?', 3)
        } else {
            (b'>', 2)
        };
        return (Tok(k, i, i + w, line), i + w);
    }
    let k = if matches!(
        c,
        b'(' | b')' | b'{' | b'}' | b'.' | b',' | b'!' | b'@' | b';'
    ) {
        c
    } else {
        b'?'
    };
    (Tok(k, i, i + 1, line), i + 1)
}

pub(super) fn lex_zed(src: &str) -> Vec<Tok> {
    let (b, n) = (src.as_bytes(), src.len());
    let (mut toks, mut i, mut line) = (Vec::with_capacity(n / 6 + 8), 0usize, 1usize);
    while i < n {
        if matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
            line += usize::from(b[i] == b'\n');
            i += 1;
        } else if i + 1 < n && b[i..i + 2] == *b"//" {
            i += 2;
            while i < n && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < n && b[i..i + 2] == *b"/*" {
            let (mut d, mut j) = (1usize, i + 2);
            while j < n && d > 0 {
                if j + 1 < n && (b[j..j + 2] == *b"/*" || b[j..j + 2] == *b"*/") {
                    d = if b[j] == b'/' { d + 1 } else { d - 1 };
                    j += 2;
                } else {
                    line += usize::from(b[j] == b'\n');
                    j += 1;
                }
            }
            i = j;
        } else if b[i] == b'"' {
            i = skip_string(b, i, &mut line);
        } else {
            let (tok, ni) = lex_one(b, i, line);
            toks.push(tok);
            i = ni;
        }
    }
    toks
}

/// Finds the matching closing `}` for an opening `{` token at `open`.
pub(super) fn matching_brace(toks: &[Tok], open: usize) -> Option<usize> {
    let (mut depth, mut i) = (1usize, open + 1);
    while i < toks.len() {
        depth = match toks[i].0 {
            b'{' => depth + 1,
            b'}' => depth - 1,
            _ => depth,
        };
        if depth == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Returns all 1-based line numbers containing a retired legacy brand token (`zedpl` is canonical).
pub(super) fn find_legacy_brand_lines(src: &str) -> Vec<usize> {
    let (mut out, mut cur) = (Vec::new(), String::new());
    for (idx, line) in src.lines().enumerate() {
        cur.clear();
        for ch in line.chars().chain(std::iter::once(' ')) {
            if ch.is_ascii_alphanumeric() {
                cur.push(ch.to_ascii_lowercase());
            } else if !cur.is_empty() {
                if crate::hygiene_docs::is_banned_brand_token(&cur) {
                    out.push(idx + 1);
                }
                cur.clear();
            }
        }
    }
    out
}
