//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 31
//! BiMap, Auto-Total Constant Map & Tuple-Key Lowering fuzzer.

/// Deterministic SplitMix64 PRNG for reproducible fuzz program generation.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new generator seeded with `seed`.
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances the SplitMix64 state and returns the next 64-bit word.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform `usize` in `[lo, hi]` inclusive.
    pub fn range_usize(&mut self, lo: usize, hi: usize) -> usize {
        debug_assert!(lo <= hi);
        let span = (hi - lo) as u64 + 1;
        lo + (self.next_u64() % span) as usize
    }

    /// Uniform `i64` in `[lo, hi]` inclusive.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        debug_assert!(lo <= hi);
        let span = (hi as i128 - lo as i128 + 1) as u128;
        let off = (self.next_u64() as u128 % span) as i128;
        (lo as i128 + off) as i64
    }

    /// Generates a deterministic lowercase ASCII identifier of length `len`.
    pub fn ascii_word(&mut self, len: usize) -> String {
        const ALPHABET: &[u8] = b"abcdefghjkmnpqrstuvwxyz";
        let mut s = String::with_capacity(len);
        for _ in 0..len {
            let idx = (self.next_u64() as usize) % ALPHABET.len();
            s.push(ALPHABET[idx] as char);
        }
        s
    }
}

/// One generated adversarial Zed program for 4-way differential & poisoned-heap verification.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
}
