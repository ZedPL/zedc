//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 19 DBSP / EventLoop / Sim WAL fuzzer.

/// Deterministic 64-bit SplitMix64 PRNG (zero external RNG dependencies).
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new deterministic PRNG from a 64-bit seed.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances the SplitMix64 state and returns the next 64-bit value.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Returns a uniform integer in `[lo, hi_incl]`.
    pub fn range_u64(&mut self, lo: u64, hi_incl: u64) -> u64 {
        if hi_incl <= lo {
            return lo;
        }
        let span = hi_incl - lo + 1;
        lo + (self.next_u64() % span)
    }

    /// Returns a uniform `usize` in `[lo, hi_incl]`.
    pub fn range_usize(&mut self, lo: usize, hi_incl: usize) -> usize {
        self.range_u64(lo as u64, hi_incl as u64) as usize
    }

    /// Returns a uniform signed `i64` in `[lo, hi_incl]`.
    pub fn range_i64(&mut self, lo: i64, hi_incl: i64) -> i64 {
        if hi_incl <= lo {
            return lo;
        }
        let span = (hi_incl as i128 - lo as i128 + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    /// Returns a pseudo-random boolean with 50/50 probability.
    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// One generated adversarial Zed program paired with its category metadata.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
}

/// Formats an integer slice as a Zed `[int]` array literal.
pub fn fmt_int_vec(vals: &[i64]) -> String {
    let mut out = String::with_capacity(vals.len() * 4 + 2);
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

/// Formats `(key, val, weight)` triples as a Zed `zset([...])` literal.
pub fn fmt_zset_triples(entries: &[(i64, i64, i64)]) -> String {
    let mut out = String::with_capacity(entries.len() * 14 + 8);
    out.push_str("zset([");
    for (idx, &(k, v, w)) in entries.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({k}, {v}, {w})"));
    }
    out.push_str("])");
    out
}
