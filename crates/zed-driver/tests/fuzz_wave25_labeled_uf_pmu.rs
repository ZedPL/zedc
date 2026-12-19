//! Wave 25 Adversarial Differential & PMU Fuzzer: PLDI 2025 `LabeledUf` (`x = y + c`)
//! & Domain BCE (`zed-check` / `zed-opt`).
//!
//! Covers:
//! - Deterministic seed-driven property + `DiffGraph` differential fuzzing of `LabeledUf`:
//!   long offset chains `x_i = x_{i-1} + c_i`, contradictory cycles & bound conflicts,
//!   `i64::MIN`/`i64::MAX` & `i128::MIN`/`i128::MAX` overflow saturation boundaries,
//!   path-compression aliasing, and `meet`/`join` lattice soundness.
//! - 80 end-to-end Zed programs exercising offset-based array indexing, Gamma/Theta BCE,
//!   `ArraySet` recurrences, fail-closed `#outOfBounds` handlers, and reverse/edge indexing
//!   with 100% 4-way bit-exact parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//!   `ZED_RT_ASSERT_UNIQUE=1`, `unique_poison_trips() == 0`, `live_objects() == 0`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`O(n alpha(n))` zero-alloc chain/BCE,
//!   `O(1)` compressed query, `O(n alpha(n))` allocating `join`, Post-PE JIT BCE loop)
//!   and fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "wave25_fuzz/gen_bce_programs.rs"]
mod gen_bce_programs;
#[path = "wave25_fuzz/harness.rs"]
mod harness;
#[path = "wave25_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave25_fuzz/prng.rs"]
mod prng;
#[path = "wave25_fuzz/prop_oracle.rs"]
mod prop_oracle;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_2501;

#[test]
fn wave25_prop1_long_offset_chains_diff_graph_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    prop_oracle::fuzz_long_offset_chains(&mut rng, 40)
}

#[test]
fn wave25_prop2_contradictory_cycles_and_bound_conflicts() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    prop_oracle::fuzz_contradictory_cycles_and_bounds(&mut rng, 40)
}

#[test]
fn wave25_prop3_i64_i128_overflow_saturation_boundaries() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    prop_oracle::fuzz_overflow_saturation_boundaries(&mut rng, 64)
}

#[test]
fn wave25_prop4_path_compression_aliasing_and_lattice_soundness() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    prop_oracle::fuzz_aliasing_compression_and_lattice(&mut rng, 40)
}

#[test]
fn wave25_cat1_offset_chain_bce_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_bce_programs::generate_offset_chain_bce_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_offset_chain_bce", &progs)?;
    Ok(())
}

#[test]
fn wave25_cat2_guarded_zip_arrayset_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_bce_programs::generate_guarded_zip_and_arrayset_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_guarded_zip_arrayset", &progs)?;
    Ok(())
}

#[test]
fn wave25_cat3_fail_closed_oob_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_bce_programs::generate_fail_closed_oob_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_fail_closed_oob", &progs)?;
    Ok(())
}

#[test]
fn wave25_cat4_reverse_and_i64_edges_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_bce_programs::generate_reverse_and_i64_edge_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_reverse_and_i64_edges", &progs)?;
    Ok(())
}

#[test]
fn wave25_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
