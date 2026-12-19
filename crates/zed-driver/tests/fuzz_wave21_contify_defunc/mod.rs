//! Wave 21 Adversarial 160-Program 4-Way Differential Fuzzer corpus attacking:
//! 1. `contify_scc` mutual recursion with `Return` inside nested `Gamma`/`ElseHandle`,
//! 2. `closure_defunc` multi-variant switches with asymmetric capture counts (`0, 1, 2, 3, 5`),
//! 3. `vmap_batch_lift` 2D/3D nests with affine `Sub`/`Add`/`Shl` and non-affine `BitXor` indices,
//! 4. `MayFailPure` `#divByZero` & `BigInt` overflow values pushed into `ArrayPush`/`FlatI64`,
//! 5. forged `AliasClass::Unique` sanitization under `promote_reuse_owned_params` + `rec_fuse`,
//! 6. combined multi-pass kitchen-sink interactions across all 5 surfaces.

pub mod gen_closure_defunc;
pub mod gen_contify_scc;
pub mod gen_kitchen_sink;
pub mod gen_mayfail_flat_push;
pub mod gen_rc_alias_rec_fuse;
pub mod gen_vmap_batch_lift;
pub mod oracle;

/// A single deterministic, self-contained adversarial Zed program.
#[derive(Clone, Debug)]
pub struct FuzzCase {
    pub seed: u64,
    pub family: &'static str,
    pub name: String,
    pub source: String,
}

/// Deterministic `SplitMix64` PRNG for reproducible fuzz program synthesis.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn i64_range(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        if hi_inclusive <= lo {
            return lo;
        }
        let span = u64::try_from(hi_inclusive - lo)
            .unwrap_or(0)
            .saturating_add(1);
        let off = self.next_u64() % span;
        lo.saturating_add(i64::try_from(off).unwrap_or(0))
    }

    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Builds the full 160-program Wave 21 adversarial corpus across all 6 families.
#[must_use]
pub fn generate_full_corpus(base_seed: u64) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(160);
    out.extend(gen_contify_scc::generate(base_seed ^ 0x2101_0001, 28));
    out.extend(gen_closure_defunc::generate(base_seed ^ 0x2102_0002, 28));
    out.extend(gen_vmap_batch_lift::generate(base_seed ^ 0x2103_0003, 28));
    out.extend(gen_mayfail_flat_push::generate(base_seed ^ 0x2104_0004, 28));
    out.extend(gen_rc_alias_rec_fuse::generate(base_seed ^ 0x2105_0005, 28));
    out.extend(gen_kitchen_sink::generate(base_seed ^ 0x2106_0006, 20));
    out
}
