//! Wave 38 Adversarial 120-Program Differential Fuzzer:
//! Incremental `.zedi` Export-Hash Cutoff & Multi-Module Diamond Import DAGs
//! + Core-0 Hardware-PMU `1x -> 8x` `O(edited_units)` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies 120 deterministic seeded multi-module diamond mutation programs across 6
//! categories (body-only edits, signature edits, constant/atom edits, re-export chains,
//! stacked diamonds with `PerSymbolQuery`, and adversarial `$ZED_CACHE_DIR` eviction/corruption)
//! for 0-drift `zedc fmt`, 0-warning `zedc check --dot-assign`, cold-build == warm-incremental-build
//! bit-identical ZIR/JIT/AOT outputs, 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs),
//! `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`), and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave38_fuzz/gen_body_sig.rs"]
mod gen_body_sig;
#[path = "wave38_fuzz/gen_const_reexport.rs"]
mod gen_const_reexport;
#[path = "wave38_fuzz/gen_persym_cache.rs"]
mod gen_persym_cache;
#[path = "wave38_fuzz/harness.rs"]
mod harness;
#[path = "wave38_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave38_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3801;

#[test]
fn wave38_cat1_body_only_edits_20_diamonds_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let cases = gen_body_sig::generate_cat1_body_only_edits(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat1_body_only_cutoff", &cases)?;
    Ok(())
}

#[test]
fn wave38_cat2_signature_edits_20_diamonds_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let cases = gen_body_sig::generate_cat2_signature_edits(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat2_signature_edits", &cases)?;
    Ok(())
}

#[test]
fn wave38_cat3_const_atom_edits_20_diamonds_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let cases = gen_const_reexport::generate_cat3_const_atom_edits(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat3_const_atom_edits", &cases)?;
    Ok(())
}

#[test]
fn wave38_cat4_reexport_chains_20_diamonds_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let cases = gen_const_reexport::generate_cat4_reexport_chains(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat4_reexport_chains", &cases)?;
    Ok(())
}

#[test]
fn wave38_cat5_stacked_diamonds_persym_20_programs_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let cases = gen_persym_cache::generate_cat5_stacked_diamond_persym(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat5_stacked_diamond_persym", &cases)?;
    Ok(())
}

#[test]
fn wave38_cat6_adversarial_disk_cache_20_diamonds_cold_warm_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let cases = gen_persym_cache::generate_cat6_cache_adversarial(&mut rng);
    assert_eq!(cases.len(), 20);
    let _ = verify_batch("cat6_cache_adversarial", &cases)?;
    Ok(())
}

#[test]
fn wave38_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
