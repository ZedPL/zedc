//! Wave 32 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! `@fuel(n)` Step Accounting (Bug #12 regression barrier across counted `Theta`
//! loops, mutual-recursion SCCs, and mixed fueled/unfueled callers), `@cryptosafe`
//! constant-time branches/masks, `@noalloc`/`@stack` bounded functions, and
//! `else #fuelExhausted` recovery with refcounted values + Core-0 Hardware-PMU
//! `1x -> 8x` scaling & fail-closed negative controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//! symbols, `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and
//! `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave32_fuzz/gen_fuel_loops_scc.rs"]
mod gen_fuel_loops_scc;
#[path = "wave32_fuzz/gen_mixed_crypto.rs"]
mod gen_mixed_crypto;
#[path = "wave32_fuzz/gen_noalloc_recovery.rs"]
mod gen_noalloc_recovery;
#[path = "wave32_fuzz/harness.rs"]
mod harness;
#[path = "wave32_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave32_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3201;

#[test]
fn wave32_cat1_fuel_counted_theta_loops_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_fuel_loops_scc::generate_fuel_counted_theta_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_fuel_counted_theta_loops", &progs)?;
    Ok(())
}

#[test]
fn wave32_cat2_fuel_mutual_recursion_scc_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_fuel_loops_scc::generate_fuel_mutual_scc_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_fuel_mutual_recursion_scc", &progs)?;
    Ok(())
}

#[test]
fn wave32_cat3_fuel_mixed_fueled_unfueled_callers_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_mixed_crypto::generate_mixed_fueled_unfueled_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_fuel_mixed_fueled_unfueled", &progs)?;
    Ok(())
}

#[test]
fn wave32_cat4_cryptosafe_ct_branches_masks_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_mixed_crypto::generate_cryptosafe_ct_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_cryptosafe_ct_branches_masks", &progs)?;
    Ok(())
}

#[test]
fn wave32_cat5_noalloc_stack_bounded_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_noalloc_recovery::generate_noalloc_stack_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_noalloc_stack_bounded", &progs)?;
    Ok(())
}

#[test]
fn wave32_cat6_fuel_exhausted_refcounted_recovery_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_noalloc_recovery::generate_fuel_rc_recovery_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_fuel_exhausted_rc_recovery", &progs)?;
    Ok(())
}

#[test]
fn wave32_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
