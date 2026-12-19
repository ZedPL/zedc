//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 25
//! `LabeledUf` (`x = y + c`) & Domain BCE adversarial fuzzer.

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

    pub fn coin(&mut self, num: u64, den: u64) -> bool {
        (self.next_u64() % den.max(1)) < num
    }

    pub fn int_vec(&mut self, len: usize, lo: i64, hi_incl: i64) -> Vec<i64> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.range_i64(lo, hi_incl));
        }
        out
    }

    /// Picks an adversarial `i64` boundary or small offset value.
    pub fn pick_i64_edge(&mut self) -> i64 {
        const EDGES: &[i64] = &[
            i64::MIN,
            i64::MIN + 1,
            i64::MIN / 2,
            -1_000_000,
            -3,
            -1,
            0,
            1,
            3,
            1_000_000,
            i64::MAX / 2,
            i64::MAX - 1,
            i64::MAX,
        ];
        EDGES[(self.next_u64() as usize) % EDGES.len()]
    }

    /// Picks an adversarial `i128` boundary value to stress checked overflow guards.
    pub fn pick_i128_edge(&mut self) -> i128 {
        const EDGES: &[i128] = &[
            i128::MIN,
            i128::MIN + 1,
            i128::MIN / 2,
            i64::MIN as i128,
            -17,
            -1,
            0,
            1,
            17,
            i64::MAX as i128,
            i128::MAX / 2,
            i128::MAX - 1,
            i128::MAX,
        ];
        EDGES[(self.next_u64() as usize) % EDGES.len()]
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
