//! SMT & Differential Fuzz Wave 16:
//! 1. Stacked UMP M1-M4 (`cross_fn_fuse`, `sm_fuse`, `rec_fuse`, `slp_vec`,
//!    range/where/map/fold deforestation) with aliased & uniquely-owned
//!    arrays/maps/strings/records under `ZED_RT_ASSERT_UNIQUE=1`.
//! 2. BigInt exactness across `i61` small-int boundary transitions
//!    (`+/-(2^60 - 1)`, `+/-2^60`, `+/-2^62`, `+/-2^63`, `+/-2^128`).
//! 3. Unicode `::chars`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd` ReadFacet invariants
//!    and `BiMap` `.inv` round-trips.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) plus
//!    Core-0 Hardware-PMU `1x -> 8x` scaling and fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "fuzz_wave16_parts/gen_bigint.rs"]
mod gen_bigint;
#[path = "fuzz_wave16_parts/gen_ump_m1_m4.rs"]
mod gen_ump_m1_m4;
#[path = "fuzz_wave16_parts/gen_unicode_bimap.rs"]
mod gen_unicode_bimap;
#[path = "fuzz_wave16_parts/harness.rs"]
mod harness;
#[path = "fuzz_wave16_parts/pmu_bench.rs"]
mod pmu_bench;
#[path = "fuzz_wave16_parts/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1601;

#[test]
fn wave16_cat1_ump_m1_m4_cross_sm_aliased_unique_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_ump_m1_m4::generate_ump_m1_m4_programs(&mut rng);
    assert_eq!(progs.len(), 16);
    verify_batch("cat1_ump_m1_m4", &progs)?;
    Ok(())
}

#[test]
fn wave16_cat2_rec_fuse_slp_vec_range_where_map_fold_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_ump_m1_m4::generate_rec_slp_range_programs(&mut rng);
    assert_eq!(progs.len(), 16);
    verify_batch("cat2_rec_slp_range", &progs)?;
    Ok(())
}

#[test]
fn wave16_cat3_bigint_i61_boundary_transitions_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_bigint::generate_bigint_boundary_programs(&mut rng);
    assert_eq!(progs.len(), 16);
    verify_batch("cat3_bigint_i61", &progs)?;
    Ok(())
}

#[test]
fn wave16_cat4_unicode_readfacets_invariants_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_unicode_bimap::generate_unicode_facet_programs(&mut rng);
    assert_eq!(progs.len(), 16);
    verify_batch("cat4_unicode_facets", &progs)?;
    Ok(())
}

#[test]
fn wave16_cat5_bimap_inv_roundtrips_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_unicode_bimap::generate_bimap_inv_programs(&mut rng);
    assert_eq!(progs.len(), 16);
    verify_batch("cat5_bimap_inv", &progs)?;
    Ok(())
}

#[test]
fn wave16_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
