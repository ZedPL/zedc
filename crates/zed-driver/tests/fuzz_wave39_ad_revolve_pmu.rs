//! Wave 39 Adversarial 120-Program 4-Way Differential Fuzzer:
//! Built-In AD (`jvp`, `vjp`, `grad`, `hvp`), Revolve Checkpointing & Piecewise Kinks
//! + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies all 120 deterministic seeded programs under `ZED_RT_ASSERT_UNIQUE=1` for
//! 4-way bit-exact parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `0` compiler symbols, `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`,
//! `live_objects() == 0`, and analytical-vs-finite-difference oracle agreement.

#![forbid(unsafe_code)]

#[path = "wave39_fuzz/gen_revolve_vec.rs"]
mod gen_revolve_vec;
#[path = "wave39_fuzz/gen_smooth_kinks.rs"]
mod gen_smooth_kinks;
#[path = "wave39_fuzz/harness.rs"]
mod harness;
#[path = "wave39_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave39_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3901;

#[test]
fn wave39_cat1_smooth_scalar_jvp_vjp_grad_hvp_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_smooth_kinks::generate_smooth_scalar_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_smooth_scalar_jvp_vjp_grad_hvp", &progs)?;
    Ok(())
}

#[test]
fn wave39_cat2_piecewise_kinks_abs_minmax_branch_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_smooth_kinks::generate_piecewise_kink_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_piecewise_kinks_abs_minmax_branch", &progs)?;
    Ok(())
}

#[test]
fn wave39_cat3_dead_kink_elision_and_zero_subgrad_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_smooth_kinks::generate_dead_kink_and_zero_subgrad_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_dead_kink_elision_and_zero_subgrad", &progs)?;
    Ok(())
}

#[test]
fn wave39_cat4_revolve_checkpointed_theta_loops_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_revolve_vec::generate_revolve_theta_loop_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_revolve_checkpointed_theta_loops", &progs)?;
    Ok(())
}

#[test]
fn wave39_cat5_vector_record_closure_ad_transpose_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_revolve_vec::generate_vector_record_ad_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_vector_record_closure_ad_transpose", &progs)?;
    Ok(())
}

#[test]
fn wave39_cat6_nested_higher_order_kinked_revolve_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_revolve_vec::generate_higher_order_kinked_revolve_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_nested_higher_order_kinked_revolve", &progs)?;
    Ok(())
}

#[test]
fn wave39_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
