//! Standalone, zero-unsafe, strictly `O(N)` brace/delimiter-balanced outline
//! scanner (`body-skip`) with item-relative span indexing.
//!
//! Scans top-level Zed declarations without building an AST, token vector, or
//! interner table. Every item's header, name, and body spans are stored as
//! [`RelSpan`] byte offsets relative to the item's `base_offset`, so editing
//! an upstream item shifts downstream `base_offset`s without perturbing any
//! downstream item-relative span.

#![forbid(unsafe_code)]

#[path = "outline_scan_head.rs"]
mod head;

use zed_span::{BytePos, FileId, Span};

use head::build_outline_item;

/// Maximum source size accepted by [`scan_outline_into`] (`u32::MAX - 1` bytes).
pub const MAX_OUTLINE_BYTES: usize = zed_span::MAX_SOURCE_LEN;

/// Half-open byte span `[start, end)` relative to an owning item's `base_offset`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelSpan {
    /// Inclusive byte offset from the start of the owning top-level item.
    pub start: u32,
    /// Exclusive byte offset from the start of the owning top-level item.
    pub end: u32,
}

impl RelSpan {
    /// Creates an item-relative span `[start, end)`, clamping `end >= start`.
    #[must_use]
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {
        let clamped_end = if end < start { start } else { end };
        Self {
            start,
            end: clamped_end,
        }
    }

    /// Returns the byte length of this relative span.
    #[must_use]
    #[inline]
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    /// Returns `true` when this span covers zero bytes.
    #[must_use]
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }

    /// Materializes a file-relative [`Span`] by adding `item_base` in `O(1)`.
    #[must_use]
    #[inline]
    pub const fn to_file_span(self, file: FileId, item_base: u32) -> Span {
        let s = item_base.saturating_add(self.start);
        let e = item_base.saturating_add(self.end);
        Span::new(file, BytePos(s), BytePos(e))
    }

    /// Projects a file-relative [`Span`] into item-relative coordinates if
    /// `span.start.0 >= item_base`.
    #[must_use]
    #[inline]
    pub const fn from_file_span(span: Span, item_base: u32) -> Option<Self> {
        if span.start.0 < item_base || span.end.0 < item_base {
            return None;
        }
        Some(Self::new(span.start.0 - item_base, span.end.0 - item_base))
    }

    /// Slices the corresponding substring out of `item_source`, if in bounds.
    #[must_use]
    #[inline]
    pub fn slice(self, item_source: &str) -> Option<&str> {
        item_source.get(self.start as usize..self.end as usize)
    }
}

/// Coarse top-level declaration kind identified by the outline scanner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum OutlineItemKind {
    /// `import ...;`
    Import = 1,
    /// `struct Name ...`
    Struct = 2,
    /// `type Name = ...;`
    TypeAlias = 3,
    /// `interface Name ...`
    Interface = 4,
    /// `law ...`
    Law = 5,
    /// `proof ...`
    Proof = 6,
    /// Function or method definition (`name(...) ... = ...;`).
    Function = 7,
    /// Value binding (`name = ...;` or `name: T = ...;`).
    Binding = 8,
    /// Standalone unit annotation (`@annot(...);`).
    UnitAnnot = 9,
    /// Any other top-level declaration or expression statement.
    Other = 10,
}

impl OutlineItemKind {
    /// Returns a stable 1-byte discriminant for content hashing.
    #[must_use]
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }
}

/// One top-level item discovered by [`scan_outline_into`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OutlineItem {
    /// Coarse declaration kind.
    pub kind: OutlineItemKind,
    /// File-relative byte offset where this item starts.
    pub base_offset: u32,
    /// Byte length of this item slice in the source text.
    pub len: u32,
    /// Item-relative span of the primary identifier (empty if unnamed).
    pub name_rel: RelSpan,
    /// Item-relative span of the signature/header preceding any `=` / `{` body.
    pub header_rel: RelSpan,
    /// Item-relative span of the skipped body (after `=` or `{`), if present.
    pub body_rel: Option<RelSpan>,
}

impl OutlineItem {
    /// Returns the full item slice from `source`.
    #[must_use]
    #[inline]
    pub fn item_slice<'a>(&self, source: &'a str) -> &'a str {
        let s = self.base_offset as usize;
        let e = s.saturating_add(self.len as usize);
        source.get(s..e).unwrap_or("")
    }

    /// Returns the item's identifier text from `source`.
    #[must_use]
    #[inline]
    pub fn name_str<'a>(&self, source: &'a str) -> &'a str {
        self.name_rel.slice(self.item_slice(source)).unwrap_or("")
    }

    /// Returns the item's header text from `source`.
    #[must_use]
    #[inline]
    pub fn header_str<'a>(&self, source: &'a str) -> &'a str {
        self.header_rel.slice(self.item_slice(source)).unwrap_or("")
    }

    /// Returns the item's body text from `source`, if a body span was found.
    #[must_use]
    #[inline]
    pub fn body_str<'a>(&self, source: &'a str) -> Option<&'a str> {
        let rel = self.body_rel?;
        rel.slice(self.item_slice(source))
    }

    /// Materializes the item's full file-relative [`Span`].
    #[must_use]
    #[inline]
    pub const fn file_span(&self, file: FileId) -> Span {
        RelSpan::new(0, self.len).to_file_span(file, self.base_offset)
    }
}

/// Fail-closed lexical or delimiter balance error detected during outline scanning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OutlineErrorKind {
    /// Source exceeds [`MAX_OUTLINE_BYTES`].
    SourceTooLarge,
    /// Closing delimiter (`}`, `)`, `]`) without a matching opener.
    UnmatchedClose(u8),
    /// Opening delimiter (`{`, `(`, `[`) unclosed at EOF.
    UnclosedDelimiter(u8),
    /// String literal (`"..."` or `"""..."""`) reached EOF or unescaped newline.
    UnterminatedString,
    /// Nested block comment (`/* ... */`) reached EOF while still open.
    UnterminatedBlockComment,
}

/// Positioned error emitted by [`scan_outline_into`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OutlineError {
    /// Specific failure reason.
    pub kind: OutlineErrorKind,
    /// File-relative byte offset where the error began.
    pub offset: u32,
}

/// Reusable output buffer for [`scan_outline_into`].
///
/// Reusing a single `OutlineScan` across repeated scans avoids all heap
/// allocations once `items`, `errors`, and internal delimiter scratch reach
/// steady-state capacity.
#[derive(Clone, Debug, Default)]
pub struct OutlineScan {
    /// Top-level items in source order.
    pub items: Vec<OutlineItem>,
    /// Fail-closed balance/lexical errors encountered during the scan.
    pub errors: Vec<OutlineError>,
    /// Total UTF-8 bytes scanned.
    pub bytes_scanned: usize,
    delim_stack: Vec<(u8, u32)>,
    str_stack: Vec<StrFrame>,
}

impl OutlineScan {
    /// Allocates an empty reusable scan buffer with capacity for `items_cap` items.
    #[must_use]
    pub fn with_capacity(items_cap: usize) -> Self {
        Self {
            items: Vec::with_capacity(items_cap),
            errors: Vec::new(),
            bytes_scanned: 0,
            delim_stack: Vec::with_capacity(32),
            str_stack: Vec::with_capacity(8),
        }
    }

    /// Clears recorded items and errors while preserving all backing capacity.
    pub fn clear(&mut self) {
        self.items.clear();
        self.errors.clear();
        self.bytes_scanned = 0;
        self.delim_stack.clear();
        self.str_stack.clear();
    }

    /// Returns `true` when the scan completed with balanced delimiters and no errors.
    #[must_use]
    #[inline]
    pub fn is_balanced(&self) -> bool {
        self.errors.is_empty()
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct StrFrame {
    pub(super) triple: bool,
    pub(super) hole_braces: u32,
}

/// Convenience wrapper allocating a fresh [`OutlineScan`] and scanning `source`.
#[must_use]
pub fn scan_outline(source: &str) -> OutlineScan {
    let mut out = OutlineScan::with_capacity((source.len() / 64).max(4));
    scan_outline_into(source, &mut out);
    out
}

/// Scans `source` in a single strictly `O(N)` byte pass, populating `out`.
///
/// Preserves existing heap capacity in `out` so repeated calls on same-sized
/// buffers perform zero heap allocations.
pub fn scan_outline_into(source: &str, out: &mut OutlineScan) {
    scan_outline_into_bounded(source, out, MAX_OUTLINE_BYTES);
}

pub(crate) fn scan_outline_into_bounded(source: &str, out: &mut OutlineScan, max_bytes: usize) {
    out.clear();
    if source.len() > max_bytes {
        out.errors.push(OutlineError {
            kind: OutlineErrorKind::SourceTooLarge,
            offset: 0,
        });
        return;
    }
    let bytes = source.as_bytes();
    out.bytes_scanned = bytes.len();
    let pos = if source.starts_with('\u{FEFF}') { 3 } else { 0 };
    let mut cursor = OutlineCursor { bytes, pos, out };
    cursor.run();
}

pub(super) struct OutlineCursor<'a> {
    pub(super) bytes: &'a [u8],
    pub(super) pos: usize,
    pub(super) out: &'a mut OutlineScan,
}

impl OutlineCursor<'_> {
    fn run(&mut self) {
        while self.pos < self.bytes.len() {
            self.skip_trivia();
            if self.pos >= self.bytes.len() {
                break;
            }
            self.scan_one_item();
        }
    }

    fn scan_one_item(&mut self) {
        let start = self.pos;
        let mut eq_pos: Option<usize> = None;
        let mut first_brace: Option<usize> = None;
        let mut saw_paren = false;
        let mut saw_colon = false;

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'/' && self.peek(1) == Some(b'/') {
                self.skip_line_comment();
                continue;
            }
            if b == b'/' && self.peek(1) == Some(b'*') {
                self.skip_block_comment();
                continue;
            }
            if b == b'"' {
                self.skip_string();
                continue;
            }
            if self.step_delimiter(b, &mut first_brace, &mut saw_paren) {
                continue;
            }
            if self.out.delim_stack.is_empty() {
                if b == b';' {
                    self.pos += 1;
                    break;
                }
                if b == b'='
                    && eq_pos.is_none()
                    && self.peek(1) != Some(b'=')
                    && self.peek(1) != Some(b'>')
                    && self.prev_byte() != Some(b'!')
                    && self.prev_byte() != Some(b'<')
                    && self.prev_byte() != Some(b'>')
                {
                    eq_pos = Some(self.pos);
                } else if b == b':' && eq_pos.is_none() {
                    saw_colon = true;
                }
            }
            self.pos += 1;
        }

        while let Some((open, off)) = self.out.delim_stack.pop() {
            self.out.errors.push(OutlineError {
                kind: OutlineErrorKind::UnclosedDelimiter(open),
                offset: off,
            });
        }

        let end = self.pos;
        let item = build_outline_item(
            self.bytes,
            start,
            end,
            eq_pos,
            first_brace,
            saw_paren,
            saw_colon,
        );
        self.out.items.push(item);
    }

    fn step_delimiter(
        &mut self,
        b: u8,
        first_brace: &mut Option<usize>,
        saw_paren: &mut bool,
    ) -> bool {
        match b {
            b'{' | b'(' | b'[' => {
                if self.out.delim_stack.is_empty() {
                    if b == b'{' && first_brace.is_none() {
                        *first_brace = Some(self.pos);
                    } else if b == b'(' {
                        *saw_paren = true;
                    }
                }
                self.out.delim_stack.push((b, self.pos as u32));
                self.pos += 1;
                true
            }
            b'}' | b')' | b']' => {
                let expected = matching_open(b);
                if let Some(&(top, _)) = self.out.delim_stack.last()
                    && top == expected
                {
                    self.out.delim_stack.pop();
                } else {
                    self.out.errors.push(OutlineError {
                        kind: OutlineErrorKind::UnmatchedClose(b),
                        offset: self.pos as u32,
                    });
                }
                self.pos += 1;
                true
            }
            _ => false,
        }
    }

    #[inline]
    pub(super) fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    #[inline]
    fn prev_byte(&self) -> Option<u8> {
        self.pos
            .checked_sub(1)
            .and_then(|i| self.bytes.get(i).copied())
    }
}

#[inline]
const fn matching_open(close: u8) -> u8 {
    match close {
        b'}' => b'{',
        b')' => b'(',
        _ => b'[',
    }
}

#[cfg(test)]
#[path = "outline_scan_tests.rs"]
mod tests;
