//! Wave 40 Adversarial 120-Program Differential Fuzzer:
//! Reverse-Mode AD `vjp`/`grad`/`jvp` Through `Gamma` + `ElseHandle` + `ArraySet` + `Theta`,
//! `bget`/`bset` patterns, and neural-network layer kernels.
//!
//! Verifies all 120 deterministic seeded programs against:
//! - Central finite differences `(f(x + h) - f(x - h)) / (2h)` and `<u, jvp> == <vjp, v>`
//! - 4-way bit-exact parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `0` debug bytes, `0` RPATHs)
//! - `ZED_RT_ASSERT_UNIQUE=1` poisoned heap (`unique_poison_trips() == 0`, `live_objects() == 0`)
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "wave40_fuzz/fd_oracle.rs"]
mod fd_oracle;
#[path = "wave40_fuzz/gen_else_arrayset.rs"]
mod gen_else_arrayset;
#[path = "wave40_fuzz/gen_nn_combined.rs"]
mod gen_nn_combined;
#[path = "wave40_fuzz/gen_theta_gamma.rs"]
mod gen_theta_gamma;
#[path = "wave40_fuzz/harness.rs"]
mod harness;
#[path = "wave40_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave40_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_4001;

#[test]
fn wave40_cat1_dense_theta_loops_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_theta_gamma::generate_dense_theta_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_dense_theta_loops", &progs)?;
    Ok(())
}

#[test]
fn wave40_cat2_gamma_branches_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_theta_gamma::generate_gamma_branch_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_gamma_branches", &progs)?;
    Ok(())
}

#[test]
fn wave40_cat3_else_handle_arrayset_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_else_arrayset::generate_else_arrayset_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_else_handle_arrayset", &progs)?;
    Ok(())
}

#[test]
fn wave40_cat4_bget_bset_patterns_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_else_arrayset::generate_bget_bset_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_bget_bset_patterns", &progs)?;
    Ok(())
}

#[test]
fn wave40_cat5_nn_layer_kernels_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_nn_combined::generate_nn_kernel_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_nn_layer_kernels", &progs)?;
    Ok(())
}

#[test]
fn wave40_cat6_adversarial_combined_20_programs_ad_fd_4way() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_nn_combined::generate_adversarial_combined_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_adversarial_combined", &progs)?;
    Ok(())
}

#[test]
fn wave40_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
