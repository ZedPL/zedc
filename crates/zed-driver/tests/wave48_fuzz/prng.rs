//! Deterministic `SplitMix64` PRNG and shared fuzz-case descriptors for Wave 48.

/// Deterministic 64-bit `SplitMix64` PRNG for reproducible fuzzing across runs.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new generator seeded with `seed`.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances the generator and returns the next pseudo-random `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Returns a uniform-ish `usize` in `[0, bound)`.
    pub fn range_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }

    /// Returns a signed `i64` in `[lo, hi]` (inclusive).
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi as i128 - lo as i128 + 1) as u128;
        let off = (self.next_u64() as u128) % span;
        (lo as i128 + off as i128) as i64
    }

    /// Returns `true` with probability `num / den`.
    pub fn chance(&mut self, num: usize, den: usize) -> bool {
        self.range_usize(den) < num
    }

    /// Picks one element uniformly from a non-empty slice.
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        let idx = self.range_usize(items.len());
        &items[idx]
    }
}

/// A standalone Zed fuzz program verified through the 4-way differential oracle.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub category: &'static str,
    pub tag: String,
    pub source: String,
    pub expected_canonical: Option<String>,
    pub audit_elf_deep: bool,
}
