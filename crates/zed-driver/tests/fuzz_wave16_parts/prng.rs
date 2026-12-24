//! Deterministic SplitMix64 PRNG and generated program descriptor for Wave 16.

/// Deterministic SplitMix64 generator for reproducible seeded fuzz cases.
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range_usize(&mut self, lo: usize, hi_excl: usize) -> usize {
        lo + (self.next_u64() as usize) % (hi_excl - lo)
    }

    pub fn range_i64(&mut self, lo: i64, hi_incl: i64) -> i64 {
        let span = (hi_incl - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.range_usize(0, items.len())]
    }

    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// One generated Wave 16 differential fuzz case.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub category: &'static str,
    pub tag: String,
    pub source: String,
    pub audit_elf_deep: bool,
}
