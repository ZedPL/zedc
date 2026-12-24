//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 17
//! `OutcomeDisjointRestitution` & Perceus reuse adversarial fuzzer.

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
        let span = (hi_incl - lo) as u64 + 1;
        lo + (self.next_u64() % span) as i64
    }

    pub fn int_vec(&mut self, len: usize, lo: i64, hi_incl: i64) -> Vec<i64> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.range_i64(lo, hi_incl));
        }
        out
    }

    pub fn bytes_vec(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push((self.next_u64() & 0xFF) as u8);
        }
        out
    }
}

/// One generated adversarial Zed program paired with its category and RC-plan assertions.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub min_restitute: usize,
    pub min_dismantle: usize,
    pub audit_elf_deep: bool,
}

/// Formats an integer slice as a Zed array literal `[a, b, ...]`.
pub fn fmt_int_vec(vals: &[i64]) -> String {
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

/// Formats a byte slice as a Zed `Bytes(...)` constructor literal.
pub fn fmt_bytes_lit(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 5 + 8);
    out.push_str("Bytes(");
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&b.to_string());
    }
    out.push(')');
    out
}

/// Formats `(k, v)` pairs as a Zed `Map((k0, v0), ...)` constructor literal.
pub fn fmt_map_lit(pairs: &[(i64, i64)]) -> String {
    let mut out = String::with_capacity(pairs.len() * 10 + 8);
    out.push_str("Map(");
    for (idx, (k, v)) in pairs.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({k}, {v})"));
    }
    out.push(')');
    out
}
