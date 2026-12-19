//! Deterministic `SplitMix64` PRNG and program specification types for Wave 40
//! Adversarial 120-Program Reverse-Mode AD (`vjp`/`grad`/`jvp`) Differential Fuzzer.

/// Deterministic `SplitMix64` PRNG so every Wave 40 run is 100% reproducible.
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new PRNG seeded with `seed`.
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Generates the next `u64` value.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform `usize` in `0..upper` (panics if `upper == 0`).
    pub fn range_usize(&mut self, upper: usize) -> usize {
        assert!(upper > 0, "range_usize upper bound must be > 0");
        (self.next_u64() as usize) % upper
    }

    /// Uniform `i64` in `lo..=hi`.
    pub fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        assert!(lo <= hi, "range_i64 requires lo <= hi");
        let span = (hi - lo) as u64 + 1;
        lo + (self.next_u64() % span) as i64
    }

    /// Deterministic non-zero smooth float in `[-1.25, 1.25]` avoiding exact `0.0`
    /// and branch kink thresholds (steps of `0.125` shifted by `0.07`).
    pub fn smooth_f64(&mut self) -> f64 {
        let k = self.range_i64(-8, 8);
        let sign = if k < 0 { -1.0 } else { 1.0 };
        let mag = (k.unsigned_abs() as f64) * 0.125 + 0.17;
        sign * mag
    }

    /// Deterministic positive coefficient in `[0.25, 1.50]`.
    pub fn pos_coeff(&mut self) -> f64 {
        let k = self.range_usize(10);
        0.25 + (k as f64) * 0.125
    }

    /// Deterministic tangent/cotangent probe value in `[-1.4, 1.4]` (non-zero).
    pub fn probe_f64(&mut self) -> f64 {
        let k = self.range_i64(-6, 6);
        let sign = if k < 0 { -1.0 } else { 1.0 };
        sign * ((k.unsigned_abs() as f64) * 0.18 + 0.23)
    }

    /// Formats an `f64` with explicit decimal point for Zed literals.
    pub fn fmt_f64(v: f64) -> String {
        let s = format!("{v:.6}");
        if s.contains('.') { s } else { format!("{s}.0") }
    }
}

/// Finite-difference & transpose-identity probe specification for a Wave 40 program.
#[derive(Clone, Debug)]
pub enum FdSpec {
    /// Primal signature `primal(x: f64, y: f64) -> f64`.
    Scalar2 {
        x: f64,
        y: f64,
        dx: f64,
        dy: f64,
        u: f64,
    },
    /// Primal signature `primal(xs: [f64], s: f64) -> f64`.
    ArrScalar {
        xs: Vec<f64>,
        s: f64,
        dxs: Vec<f64>,
        ds: f64,
        u: f64,
    },
}

/// One generated Wave 40 adversarial AD program.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub fd_spec: FdSpec,
    pub fd_tol: f64,
    pub audit_elf_deep: bool,
    pub middle_end_debug: bool,
}
