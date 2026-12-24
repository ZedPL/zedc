//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 34
//! `Bytes`/`Vec`/`String`/`Record` mutation, loop peeling, and `@fuel` fuzzer.

/// Deterministic 64-bit SplitMix64 PRNG (zero external RNG dependencies).
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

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

    pub fn int_vec(&mut self, len: usize, lo: i64, hi_incl: i64) -> Vec<i64> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.range_i64(lo, hi_incl));
        }
        out
    }

    /// Generates a vector of `lo_len..=hi_len` bytes in `0..=255`.
    pub fn byte_vec_range(&mut self, lo_len: usize, hi_len: usize) -> Vec<u8> {
        let len = self.range_usize(lo_len, hi_len);
        self.byte_vec(len)
    }

    /// Generates a vector of `lo_len..=hi_len` integers in `lo_val..=hi_val`.
    pub fn int_vec_range(
        &mut self,
        lo_len: usize,
        hi_len: usize,
        lo_val: i64,
        hi_val: i64,
    ) -> Vec<i64> {
        let len = self.range_usize(lo_len, hi_len);
        self.int_vec(len, lo_val, hi_val)
    }

    pub fn byte_vec(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.range_u64(32, 126) as u8);
        }
        out
    }

    pub fn ascii_word(&mut self, len: usize) -> String {
        const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789";
        let mut out = String::with_capacity(len);
        for _ in 0..len {
            let idx = (self.next_u64() as usize) % ALPHABET.len();
            out.push(ALPHABET[idx] as char);
        }
        out
    }

    pub fn ascii_word_range(&mut self, lo: usize, hi: usize) -> String {
        let len = self.range_usize(lo, hi);
        self.ascii_word(len)
    }
}

/// One generated adversarial Zed program for 4-way differential verification.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
}

/// Formats an integer slice as a Zed array literal `[a, b, ...]`.
pub fn fmt_int_arr(vals: &[i64]) -> String {
    let mut out = String::with_capacity(vals.len() * 5 + 4);
    out.push('[');
    for (idx, v) in vals.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&v.to_string());
    }
    out.push(']');
    out
}

/// Formats a byte slice as a Zed `Bytes(b0, b1, ...)` constructor literal.
pub fn fmt_bytes_lit(vals: &[u8]) -> String {
    let mut out = String::with_capacity(vals.len() * 4 + 8);
    out.push_str("Bytes(");
    for (idx, b) in vals.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&b.to_string());
    }
    out.push(')');
    out
}
