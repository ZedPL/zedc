//! Deterministic PRNG and program descriptors for Wave 22 Stage0 vs. Stage1 differential fuzzing.

/// Deterministic SplitMix64 PRNG so every fuzz seed is 100% reproducible across runs.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new generator from a 64-bit seed.
    pub fn new(seed: u64) -> Self {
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

    /// Returns a signed integer in `[lo, hi]` inclusive.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        debug_assert!(lo <= hi);
        let span = (hi as i128 - lo as i128 + 1) as u64;
        lo.wrapping_add((self.next_u64() % span) as i64)
    }
}

/// One additional module file for a multi-module Zed workspace program.
#[derive(Clone, Debug)]
pub struct ModuleFile {
    pub rel_path: String,
    pub source: String,
}

/// One generated valid Zed program for 5-way Stage0 + Stage1 differential verification.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub category: &'static str,
    pub tag: String,
    pub source: String,
    pub extra_modules: Vec<ModuleFile>,
    pub audit_elf_deep: bool,
    pub stage1_parity: bool,
}

impl FuzzProgram {
    /// Creates a single-file program verified across all 4 Stage0 tiers + Stage1 native ELF.
    pub fn single(category: &'static str, tag: String, source: String, idx: usize) -> Self {
        Self {
            category,
            tag,
            source,
            extra_modules: Vec::new(),
            audit_elf_deep: idx % 10 == 0,
            stage1_parity: true,
        }
    }

    /// Creates a multi-module workspace program verified across all 4 Stage0 tiers + Stage1.
    pub fn multi_module(
        category: &'static str,
        tag: String,
        main_source: String,
        extra_modules: Vec<ModuleFile>,
        idx: usize,
    ) -> Self {
        Self {
            category,
            tag,
            source: main_source,
            extra_modules,
            audit_elf_deep: idx % 10 == 0,
            stage1_parity: true,
        }
    }
}
