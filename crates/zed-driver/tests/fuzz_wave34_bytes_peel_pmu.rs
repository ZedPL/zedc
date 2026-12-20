//! Wave 34 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! `Bytes`/`Vec`/`String`/`Record` Mutations, Counted-Loop Peeling Edge Cases
//! (`0`-iter / `1`-iter / multi-iter / early-exit), Nested `@fuel(k)` Bounds,
//! `@noalloc` / `@cryptosafe` Functions, and `else #outOfBounds` Recovery,
//! plus Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave34_fuzz/gen_bytes_vec_str.rs"]
mod gen_bytes_vec_str;
#[path = "wave34_fuzz/gen_noalloc_oob.rs"]
mod gen_noalloc_oob;
#[path = "wave34_fuzz/gen_peel_fuel.rs"]
mod gen_peel_fuel;
#[path = "wave34_fuzz/harness.rs"]
mod harness;
#[path = "wave34_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave34_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3401;

#[test]
fn wave34_cat1_unique_vs_shared_bytes_vec_str_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_bytes_vec_str::generate_unique_vs_shared_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_unique_vs_shared_bytes_vec_str", &progs)?;
    Ok(())
}

#[test]
fn wave34_cat2_counted_loop_peeling_0_1_multi_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_bytes_vec_str::generate_counted_loop_peel_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_counted_loop_peeling_0_1_multi", &progs)?;
    Ok(())
}

#[test]
fn wave34_cat3_early_exit_loop_mutations_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_peel_fuel::generate_early_exit_loop_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_early_exit_loop_mutations", &progs)?;
    Ok(())
}

#[test]
fn wave34_cat4_nested_loops_under_fuel_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_peel_fuel::generate_nested_fuel_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_nested_loops_under_fuel", &progs)?;
    Ok(())
}

#[test]
fn wave34_cat5_noalloc_cryptosafe_edge_cases_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_noalloc_oob::generate_noalloc_cryptosafe_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_noalloc_cryptosafe_edge_cases", &progs)?;
    Ok(())
}

#[test]
fn wave34_cat6_oob_recovery_mixed_stress_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_noalloc_oob::generate_oob_recovery_mixed_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_oob_recovery_mixed_stress", &progs)?;
    Ok(())
}

#[test]
fn wave34_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
