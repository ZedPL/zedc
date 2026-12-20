//! Top-level item classification and header/body splitting helpers for
//! [`super::outline_scan`].

#![forbid(unsafe_code)]

use crate::outline_scan::{
    OutlineCursor, OutlineError, OutlineErrorKind, OutlineItem, OutlineItemKind, RelSpan, StrFrame,
};

pub(super) fn build_outline_item(
    bytes: &[u8],
    start: usize,
    end: usize,
    eq_pos: Option<usize>,
    first_brace: Option<usize>,
    saw_paren: bool,
    saw_colon: bool,
) -> OutlineItem {
    let slice = &bytes[start..end];
    let (kind, name_rel) = classify_head(slice, eq_pos, saw_paren, saw_colon);
    let len = (end - start) as u32;
    let (header_rel, body_rel) = split_header_body(slice, start, end, kind, eq_pos, first_brace);
    OutlineItem {
        kind,
        base_offset: start as u32,
        len,
        name_rel,
        header_rel,
        body_rel,
    }
}

fn classify_head(
    slice: &[u8],
    eq_pos: Option<usize>,
    saw_paren: bool,
    saw_colon: bool,
) -> (OutlineItemKind, RelSpan) {
    let mut i = skip_leading_annots(slice);
    let had_annot = i > 0;
    i = skip_ws_and_comments(slice, i);
    if had_annot && slice.get(i) == Some(&b';') {
        let name = first_ident_after(slice, 1);
        return (OutlineItemKind::UnitAnnot, name);
    }
    let (first_word, after_first) = scan_word(slice, i);
    let (kw_span, after_kw) =
        if &slice[first_word.start as usize..first_word.end as usize] == b"local" {
            let next_i = skip_ws_and_comments(slice, after_first);
            scan_word(slice, next_i)
        } else {
            (first_word, after_first)
        };
    let word = &slice[kw_span.start as usize..kw_span.end as usize];
    let after_kw_ws = skip_ws_and_comments(slice, after_kw);
    let next_byte = slice.get(after_kw_ws).copied();
    let has_fn_sig = matches!(next_byte, Some(b'(' | b'[' | b'.'));
    let next_name = first_ident_after(slice, after_kw);
    match word {
        b"import" => (OutlineItemKind::Import, next_name),
        b"struct" => (OutlineItemKind::Struct, next_name),
        b"type" => (OutlineItemKind::TypeAlias, next_name),
        b"interface" => (OutlineItemKind::Interface, next_name),
        b"law" => (OutlineItemKind::Law, next_name),
        b"proof" => (OutlineItemKind::Proof, next_name),
        _ if !kw_span.is_empty()
            && (has_fn_sig || (saw_paren && next_byte != Some(b':')))
            && eq_pos.is_some() =>
        {
            (OutlineItemKind::Function, kw_span)
        }
        _ if !kw_span.is_empty() && (eq_pos.is_some() || saw_colon) => {
            (OutlineItemKind::Binding, kw_span)
        }
        _ => (OutlineItemKind::Other, kw_span),
    }
}

fn split_header_body(
    slice: &[u8],
    start: usize,
    end: usize,
    kind: OutlineItemKind,
    eq_pos: Option<usize>,
    first_brace: Option<usize>,
) -> (RelSpan, Option<RelSpan>) {
    let split_abs = match kind {
        OutlineItemKind::Struct
        | OutlineItemKind::Interface
        | OutlineItemKind::Law
        | OutlineItemKind::Proof => first_brace.or(eq_pos),
        OutlineItemKind::Function | OutlineItemKind::Binding | OutlineItemKind::TypeAlias => eq_pos,
        _ => None,
    };
    let Some(abs) = split_abs else {
        return (RelSpan::new(0, (end - start) as u32), None);
    };
    let rel_split = (abs - start) as u32;
    let body_start = if slice.get(rel_split as usize) == Some(&b'=') {
        skip_ws_and_comments(slice, rel_split as usize + 1) as u32
    } else {
        rel_split
    };
    let mut body_end = (end - start) as u32;
    if body_end > body_start && slice.get((body_end - 1) as usize) == Some(&b';') {
        body_end -= 1;
    }
    let header_end = trim_trailing_ws(slice, rel_split as usize) as u32;
    (
        RelSpan::new(0, header_end),
        Some(RelSpan::new(body_start, body_end)),
    )
}

fn skip_leading_annots(slice: &[u8]) -> usize {
    let mut i = 0;
    loop {
        i = skip_ws_and_comments(slice, i);
        if slice.get(i) != Some(&b'@') {
            break;
        }
        i += 1;
        while i < slice.len() && is_ident_cont(slice[i]) {
            i += 1;
        }
        i = skip_ws_and_comments(slice, i);
        if slice.get(i) == Some(&b'(') {
            i = skip_balanced_parens(slice, i);
        }
    }
    i
}

fn skip_balanced_parens(slice: &[u8], mut i: usize) -> usize {
    let mut depth = 0u32;
    while i < slice.len() {
        match slice[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    i
}

fn skip_ws_and_comments(slice: &[u8], mut i: usize) -> usize {
    while i < slice.len() {
        let b = slice[i];
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            i += 1;
        } else if b == b'/' && slice.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < slice.len() && !matches!(slice[i], b'\n' | b'\r') {
                i += 1;
            }
        } else if b == b'/' && slice.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut d = 1u32;
            while i < slice.len() && d > 0 {
                if slice[i] == b'/' && slice.get(i + 1) == Some(&b'*') {
                    d += 1;
                    i += 2;
                } else if slice[i] == b'*' && slice.get(i + 1) == Some(&b'/') {
                    d -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
        } else {
            break;
        }
    }
    i
}

fn trim_trailing_ws(slice: &[u8], mut end: usize) -> usize {
    while end > 0 && matches!(slice[end - 1], b' ' | b'\t' | b'\r' | b'\n') {
        end -= 1;
    }
    end
}

fn scan_word(slice: &[u8], start: usize) -> (RelSpan, usize) {
    let mut i = start;
    if i < slice.len() && is_ident_start(slice[i]) {
        i += 1;
        while i < slice.len() && is_ident_cont(slice[i]) {
            i += 1;
        }
    }
    (RelSpan::new(start as u32, i as u32), i)
}

fn first_ident_after(slice: &[u8], pos: usize) -> RelSpan {
    let i = skip_ws_and_comments(slice, pos);
    scan_word(slice, i).0
}

#[inline]
const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
const fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

impl OutlineCursor<'_> {
    pub(super) fn skip_trivia(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else if b == b'/' && self.peek(1) == Some(b'/') {
                self.skip_line_comment();
            } else if b == b'/' && self.peek(1) == Some(b'*') {
                self.skip_block_comment();
            } else {
                break;
            }
        }
    }

    pub(super) fn skip_line_comment(&mut self) {
        self.pos += 2;
        while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\n' | b'\r') {
            self.pos += 1;
        }
    }

    pub(super) fn skip_block_comment(&mut self) {
        let start = self.pos as u32;
        self.pos += 2;
        let mut depth = 1u32;
        while self.pos < self.bytes.len() && depth > 0 {
            let b = self.bytes[self.pos];
            if b == b'/' && self.peek(1) == Some(b'*') {
                depth += 1;
                self.pos += 2;
            } else if b == b'*' && self.peek(1) == Some(b'/') {
                depth -= 1;
                self.pos += 2;
            } else {
                self.pos += 1;
            }
        }
        if depth > 0 {
            self.out.errors.push(OutlineError {
                kind: OutlineErrorKind::UnterminatedBlockComment,
                offset: start,
            });
        }
    }

    pub(super) fn skip_string(&mut self) {
        let start = self.pos as u32;
        self.out.str_stack.clear();
        let triple = self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"');
        self.pos += if triple { 3 } else { 1 };
        self.out.str_stack.push(StrFrame {
            triple,
            hole_braces: 0,
        });

        while self.pos < self.bytes.len() && !self.out.str_stack.is_empty() {
            let top = *self.out.str_stack.last().unwrap_or(&StrFrame {
                triple: false,
                hole_braces: 0,
            });
            if top.hole_braces > 0 {
                self.step_string_hole();
            } else if !self.step_string_body(top.triple) {
                break;
            }
        }

        if !self.out.str_stack.is_empty() {
            self.out.str_stack.clear();
            self.out.errors.push(OutlineError {
                kind: OutlineErrorKind::UnterminatedString,
                offset: start,
            });
        }
    }

    fn step_string_body(&mut self, triple: bool) -> bool {
        let b = self.bytes[self.pos];
        if triple && b == b'"' && self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"') {
            self.pos += 3;
            self.out.str_stack.pop();
            return true;
        }
        if !triple && b == b'"' {
            self.pos += 1;
            self.out.str_stack.pop();
            return true;
        }
        if !triple && matches!(b, b'\n' | b'\r') {
            return false;
        }
        if b == b'\\' {
            self.pos = (self.pos + 2).min(self.bytes.len());
            return true;
        }
        if b == b'$' && self.peek(1) == Some(b'{') {
            self.pos += 2;
            if let Some(frame) = self.out.str_stack.last_mut() {
                frame.hole_braces = 1;
            }
            return true;
        }
        self.pos += 1;
        true
    }

    fn step_string_hole(&mut self) {
        let b = self.bytes[self.pos];
        match b {
            b'{' => {
                if let Some(f) = self.out.str_stack.last_mut() {
                    f.hole_braces += 1;
                }
                self.pos += 1;
            }
            b'}' => {
                if let Some(f) = self.out.str_stack.last_mut() {
                    f.hole_braces -= 1;
                }
                self.pos += 1;
            }
            b'"' => {
                let inner_triple = self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"');
                self.pos += if inner_triple { 3 } else { 1 };
                self.out.str_stack.push(StrFrame {
                    triple: inner_triple,
                    hole_braces: 0,
                });
            }
            b'/' if self.peek(1) == Some(b'/') => self.skip_line_comment(),
            b'/' if self.peek(1) == Some(b'*') => self.skip_block_comment(),
            _ => self.pos += 1,
        }
    }
}
