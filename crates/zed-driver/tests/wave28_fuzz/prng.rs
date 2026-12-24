//! Deterministic xorshift64* PRNG and case container for Wave 28 adversarial
//! 4-way differential fuzzing.

#![forbid(unsafe_code)]

/// Master deterministic seed for Wave 28 elaboration & closure fuzzing.
pub const MASTER_SEED: u64 = 0x5741_5645_3238_454C;

/// A generated executable Zed program case with metadata.
#[derive(Clone, Debug)]
pub struct FuzzCase {
    pub name: String,
    pub family: &'static str,
    pub source: String,
}

/// Deterministic xorshift64* PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    /// Creates a new PRNG seeded with `seed` (mapping zero to a fixed nonzero state).
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        let s = if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        };
        Self { state: s }
    }

    /// Returns the next pseudorandom `u64`.
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Returns a uniform integer in `0..upper` (or `0` when `upper == 0`).
    pub fn range_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    /// Returns a signed integer in `[lo, hi]` inclusive.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = u64::try_from(hi - lo + 1).unwrap_or(1);
        lo + i64::try_from(self.next_u64() % span).unwrap_or(0)
    }

    /// Returns a pseudorandom boolean.
    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}
