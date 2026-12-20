//! Deterministic xorshift64* PRNG and program descriptor for Wave 33 fuzzing.

/// One generated Zed program to verify through the 4-way differential & poisoned-heap harness.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub category: &'static str,
    pub tag: String,
    pub source: String,
    pub audit_elf_deep: bool,
}

/// Deterministic xorshift64* PRNG (no external crate dependencies).
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    /// Creates a new deterministic PRNG from a non-zero seed.
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            },
        }
    }

    /// Returns the next 64-bit pseudo-random integer.
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Returns a uniform-ish integer in `[0, upper)`.
    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    /// Returns a signed integer in `[lo, hi]` inclusive.
    pub fn gen_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi - lo) as u64 + 1;
        lo + (self.next_u64() % span) as i64
    }

    /// Returns a pseudo-random boolean.
    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    /// Generates a vector of `len` signed integers in `[lo, hi]`.
    pub fn gen_i64_vec(&mut self, len: usize, lo: i64, hi: i64) -> Vec<i64> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.gen_i64(lo, hi));
        }
        out
    }
}

/// Formats a slice of `i64` as a Zed array literal `[a, b, c]`.
pub fn fmt_int_arr(vals: &[i64]) -> String {
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&v.to_string());
    }
    out.push(']');
    out
}

/// Formats a slice of `bool` as a Zed array literal `[true, false]`.
pub fn fmt_bool_arr(vals: &[bool]) -> String {
    let mut out = String::from("[");
    for (i, &b) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(if b { "true" } else { "false" });
    }
    out.push(']');
    out
}

/// Formats `(k, v)` pairs for a Zed `Map((k1, v1), ...)` constructor.
pub fn fmt_map_entries(pairs: &[(i64, i64)]) -> String {
    let mut out = String::new();
    for (i, (k, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({k}, {v})"));
    }
    out
}
