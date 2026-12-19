//! Wave 35 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! UTF-8 Codepoints, Multi-Byte Slices, String Interpolation & `ReadFacet` Views
//! (`::u8`, `::codepoints`, `::chars`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd`),
//! plus Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave35_fuzz/gen_interp_facets.rs"]
mod gen_interp_facets;
#[path = "wave35_fuzz/gen_norm_aliased.rs"]
mod gen_norm_aliased;
#[path = "wave35_fuzz/gen_utf8_slices.rs"]
mod gen_utf8_slices;
#[path = "wave35_fuzz/harness.rs"]
mod harness;
#[path = "wave35_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave35_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3501;

#[test]
fn wave35_cat1_multibyte_utf8_codepoints_and_indexing_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_utf8_slices::generate_codepoints_and_indexing_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_multibyte_utf8_codepoints_and_indexing", &progs)?;
    Ok(())
}

#[test]
fn wave35_cat2_multibyte_slices_and_concat_ropes_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_utf8_slices::generate_slices_and_concat_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_multibyte_slices_and_concat_ropes", &progs)?;
    Ok(())
}

#[test]
fn wave35_cat3_string_interp_multibyte_and_nested_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_interp_facets::generate_string_interp_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_string_interp_multibyte_and_nested", &progs)?;
    Ok(())
}

#[test]
fn wave35_cat4_readfacet_u8_codepoints_chars_views_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_interp_facets::generate_readfacet_views_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_readfacet_u8_codepoints_chars_views", &progs)?;
    Ok(())
}

#[test]
fn wave35_cat5_readfacet_unicode_norm_and_slices_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_norm_aliased::generate_unicode_norm_slice_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_readfacet_unicode_norm_and_slices", &progs)?;
    Ok(())
}

#[test]
fn wave35_cat6_split_case_trim_aliased_rc_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_norm_aliased::generate_split_case_aliased_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_split_case_trim_aliased_rc", &progs)?;
    Ok(())
}

#[test]
fn wave35_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
