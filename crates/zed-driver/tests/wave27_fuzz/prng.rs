//! Deterministic SplitMix64 PRNG and input-perturbation helpers for Wave 27
//! `CanonFmt` (`--indent 2` & `--indent 4`) structure-aware AST fuzzing.

#![forbid(unsafe_code)]

/// Master deterministic seed for reproducible Wave 27 fuzz runs.
pub const MASTER_SEED: u64 = 0x5741_5645_3237_464D;

/// A single generated Zed program case for `CanonFmt` fuzzing.
#[derive(Clone, Debug)]
pub struct FuzzCase {
    /// Human-readable identifier for diagnostics.
    pub name: String,
    /// Valid Zed source text (possibly perturbed with messy whitespace/indent).
    pub source: String,
    /// Whether every atomic token fits well inside 110 columns (so formatted output
    /// MUST satisfy `max_line_cols <= 110`).
    pub expect_max_110: bool,
    /// Whether this program has a standalone `main()` suitable for 4-way execution.
    pub executable: bool,
}

/// Deterministic SplitMix64 PRNG.
#[derive(Clone, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    /// Creates a new PRNG seeded with `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Generates the next pseudo-random `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Generates a uniform-ish `usize` in `0..upper` (returns `0` if `upper == 0`).
    pub fn gen_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    /// Generates an `i64` in `[lo, hi]` inclusive.
    pub fn gen_i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi - lo) as u64 + 1;
        lo + (self.next_u64() % span) as i64
    }

    /// Generates a boolean with `pct` percent chance of `true`.
    pub fn chance(&mut self, pct: usize) -> bool {
        self.gen_usize(100) < pct
    }

    /// Picks one element from a non-empty slice.
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.gen_usize(items.len())]
    }
}

/// Applies deterministic layout perturbations (extra indentation, blank lines,
/// trailing spaces, CRLF) without changing tokens or comment anchors.
#[must_use]
pub fn perturb_whitespace(src: &str, rng: &mut Rng) -> String {
    let mode = rng.gen_usize(5);
    let mut out = String::with_capacity(src.len() + 64);
    for (idx, line) in src.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if mode == 1 {
                out.push_str("\n\n");
            } else {
                out.push('\n');
            }
            continue;
        }
        match mode {
            0 => {
                // Strip leading indentation to test re-indentation from column 0.
                out.push_str(trimmed);
            }
            1 => {
                // Over-indent with arbitrary odd/large spaces.
                let pad = (idx % 5) * 3 + 1;
                for _ in 0..pad {
                    out.push(' ');
                }
                out.push_str(trimmed);
            }
            2 => {
                // Keep original indent + trailing spaces + CRLF.
                out.push_str(line);
                out.push_str("   \r");
            }
            3 => {
                // Alternate 1-space and 6-space indentation.
                let pad = if idx % 2 == 0 { 1 } else { 6 };
                for _ in 0..pad {
                    out.push(' ');
                }
                out.push_str(trimmed);
            }
            _ => {
                // Unchanged baseline.
                out.push_str(line);
            }
        }
        out.push('\n');
    }
    out
}
