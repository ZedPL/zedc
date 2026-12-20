//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 39
//! built-in AD (`jvp`/`vjp`/`grad`/`hvp`), Revolve checkpointing, and kinks fuzzer.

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

    /// Generates a well-conditioned dyadic rational `f64` in `[lo_eighths/8, hi_eighths/8]`.
    pub fn eighth_f64(&mut self, lo_eighths: i64, hi_eighths: i64) -> f64 {
        (self.range_i64(lo_eighths, hi_eighths) as f64) * 0.125
    }

    /// Generates a non-zero dyadic rational `f64` with `|v| >= min_abs_eighths/8`.
    pub fn nonzero_eighth_f64(&mut self, min_abs_eighths: i64, max_abs_eighths: i64) -> f64 {
        let mag = self.range_i64(min_abs_eighths.max(1), max_abs_eighths.max(1));
        let sign = if (self.next_u64() & 1) == 0 {
            1.0
        } else {
            -1.0
        };
        sign * (mag as f64) * 0.125
    }
}

/// Optional host-side Rust finite-difference oracle probe against exported JIT functions.
#[derive(Clone, Debug)]
pub struct FdOracleSpec {
    pub primal_fn: &'static str,
    pub grad_fn: &'static str,
    pub hvp_fn: Option<&'static str>,
    pub x0: f64,
    pub v0: f64,
    pub step_h: f64,
    pub grad_tol: f64,
    pub hvp_tol: f64,
}

/// One generated adversarial Zed AD program paired with parity and oracle expectations.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub expected_canonical: &'static str,
    pub audit_elf_deep: bool,
    pub fd_probe: Option<FdOracleSpec>,
}

/// Formats an `f64` as a clean Zed floating-point literal with decimal point.
pub fn fmt_f64(v: f64) -> String {
    let s = format!("{v:.6}");
    let trimmed = s.trim_end_matches('0');
    if trimmed.ends_with('.') {
        format!("{trimmed}0")
    } else {
        trimmed.to_string()
    }
}
