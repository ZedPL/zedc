//! Deterministic SplitMix64 PRNG, curated 1..=4-byte UTF-8 corpus, and program
//! descriptor for the Wave 35 UTF-8 slices, string interpolation, and `ReadFacet`
//! views differential fuzzer.

use std::fmt::Write;

/// Deterministic 64-bit SplitMix64 PRNG (zero external RNG dependencies).
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

/// Curated 1-byte ASCII scalars safe inside Zed string literals.
const UTF8_1B: &[char] = &[
    'a', 'Z', '0', '9', '_', '-', ':', '/', 'x', 'Q', 'm', '!', ' ',
];

/// Curated 2-byte UTF-8 scalars (Latin-1, Greek, Cyrillic, Hebrew).
const UTF8_2B: &[char] = &[
    '\u{00E9}', '\u{00F1}', '\u{00FC}', '\u{00DF}', '\u{03A9}', '\u{03BB}', '\u{0416}', '\u{044F}',
    '\u{05D0}', '\u{00C5}',
];

/// Curated 3-byte UTF-8 scalars (Euro, Hangul, CJK, arrows, combining marks, ligatures).
const UTF8_3B: &[char] = &[
    '\u{20AC}', '\u{D55C}', '\u{AE00}', '\u{4E2D}', '\u{6587}', '\u{2192}', '\u{2603}', '\u{FB01}',
    '\u{FF21}', '\u{1EC7}',
];

/// Curated 4-byte UTF-8 astral scalars (Emoji, Gothic, Mathematical, Musical).
const UTF8_4B: &[char] = &[
    '\u{1F600}',
    '\u{1F680}',
    '\u{1F3B5}',
    '\u{1F9E0}',
    '\u{10348}',
    '\u{1D11E}',
    '\u{1F4A1}',
    '\u{1F525}',
];

/// Curated combining/normalizable snippets for UAX #15 `::nfc`/`::nfd`/`::nfkc`/`::nfkd`.
const NORM_SNIPPETS: &[&str] = &[
    "cafe\u{0301}",
    "caf\u{00E9}",
    "a\u{0323}\u{0302}",
    "a\u{0302}\u{0323}",
    "\u{D55C}\u{AE00}",
    "\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}",
    "\u{FB01}le",
    "\u{212B}ngstr\u{00F6}m",
    "\u{FF21}\u{FF22}\u{FF23}",
    "e\u{0301}\u{1F600}\u{20AC}",
];

impl SeedRng {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range_u64(&mut self, lo: u64, hi_incl: u64) -> u64 {
        if hi_incl <= lo {
            return lo;
        }
        let span = hi_incl - lo + 1;
        lo + (self.next_u64() % span)
    }

    pub fn range_usize(&mut self, lo: usize, hi_incl: usize) -> usize {
        self.range_u64(lo as u64, hi_incl as u64) as usize
    }

    pub fn range_i64(&mut self, lo: i64, hi_incl: i64) -> i64 {
        if hi_incl <= lo {
            return lo;
        }
        let span = (hi_incl as i128 - lo as i128 + 1) as u64;
        (lo as i128 + (self.next_u64() % span) as i128) as i64
    }

    /// Picks a Unicode scalar of the requested UTF-8 byte width (`1..=4`).
    pub fn pick_utf8_char(&mut self, width: u8) -> char {
        let pool = match width {
            1 => UTF8_1B,
            2 => UTF8_2B,
            3 => UTF8_3B,
            _ => UTF8_4B,
        };
        let idx = (self.next_u64() as usize) % pool.len();
        pool[idx]
    }

    /// Generates a mixed 1..=4-byte UTF-8 string with `len` codepoints.
    pub fn mixed_utf8_string(&mut self, len: usize) -> String {
        let mut out = String::with_capacity(len * 3);
        for _ in 0..len {
            let width = ((self.next_u64() % 4) + 1) as u8;
            out.push(self.pick_utf8_char(width));
        }
        out
    }

    /// Generates a string containing at least one 1-, 2-, 3-, and 4-byte codepoint
    /// plus `extra` random mixed codepoints.
    pub fn all_widths_utf8(&mut self, extra: usize) -> String {
        let mut chars = Vec::with_capacity(4 + extra);
        for w in 1_u8..=4 {
            chars.push(self.pick_utf8_char(w));
        }
        for _ in 0..extra {
            let w = ((self.next_u64() % 4) + 1) as u8;
            chars.push(self.pick_utf8_char(w));
        }
        for i in (1..chars.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            chars.swap(i, j);
        }
        chars.into_iter().collect()
    }

    /// Generates a mixed 1..=4-byte UTF-8 string with length in `lo..=hi`.
    pub fn mixed_utf8_range(&mut self, lo: usize, hi: usize) -> String {
        let len = self.range_usize(lo, hi);
        self.mixed_utf8_string(len)
    }

    /// Generates an all-widths UTF-8 string with `extra` in `lo..=hi`.
    pub fn all_widths_utf8_range(&mut self, lo: usize, hi: usize) -> String {
        let extra = self.range_usize(lo, hi);
        self.all_widths_utf8(extra)
    }

    /// Picks a UAX #15 normalizable UTF-8 snippet.
    pub fn pick_norm_snippet(&mut self) -> &'static str {
        let idx = (self.next_u64() as usize) % NORM_SNIPPETS.len();
        NORM_SNIPPETS[idx]
    }
}

/// Encodes a Rust `&str` as a valid Zed string literal using `\u{XXXX}` for
/// non-ASCII codepoints so source stays pure ASCII while decoding to exact UTF-8.
pub fn zed_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() * 2 + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '$' => out.push_str("\\$"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            c => {
                let _ = write!(out, "\\u{{{:04X}}}", c as u32);
            }
        }
    }
    out.push('"');
    out
}

/// Encodes a Rust `&str` with raw multi-byte UTF-8 characters preserved verbatim
/// (still escaping `"`, `\`, `$`, and ASCII controls) to exercise raw UTF-8 lexing.
pub fn zed_raw_utf8_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '$' => out.push_str("\\$"),
            c if c.is_ascii_control() => {
                let _ = write!(out, "\\u{{{:04X}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// One generated adversarial Zed program for Wave 35 differential verification.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
}
