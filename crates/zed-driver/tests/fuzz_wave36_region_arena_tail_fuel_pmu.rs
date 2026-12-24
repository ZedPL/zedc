//! Wave 36 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! `RegionArena` allocations inside functions with direct `return_call`, indirect
//! closure `return_call_indirect`, self-tail loops, `@fuel` exhaustion inside nested
//! `Theta`/`Apply`, `ElseHandle` restitution, and `Gamma` merges + Core-0 Hardware-PMU
//! `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT (po=false & po=true) == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`,
//! `live_objects() == 0`, and `arena_live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave36_fuzz/gen_else_gamma.rs"]
mod gen_else_gamma;
#[path = "wave36_fuzz/gen_loops_fuel.rs"]
mod gen_loops_fuel;
#[path = "wave36_fuzz/gen_tail_calls.rs"]
mod gen_tail_calls;
#[path = "wave36_fuzz/harness.rs"]
mod harness;
#[path = "wave36_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave36_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3601;

#[test]
fn wave36_cat1_direct_return_call_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_tail_calls::generate_direct_return_call_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_direct_return_call_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_cat2_indirect_return_call_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_tail_calls::generate_indirect_return_call_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_indirect_return_call_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_cat3_self_tail_and_theta_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_loops_fuel::generate_self_tail_and_theta_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_self_tail_and_theta_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_cat4_fuel_exhaustion_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_loops_fuel::generate_fuel_exhaustion_arena_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_fuel_exhaustion_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_cat5_else_handle_restitution_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_else_gamma::generate_else_handle_arena_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_else_handle_restitution_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_cat6_gamma_merge_multi_region_arena_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_else_gamma::generate_gamma_merge_arena_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_gamma_merge_multi_region_arena", &progs)?;
    Ok(())
}

#[test]
fn wave36_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
