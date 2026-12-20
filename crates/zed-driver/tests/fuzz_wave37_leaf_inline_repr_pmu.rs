//! Wave 37 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! `leaf_inline` `ValueRepr` Boundaries (`Mixed`/`UnboxedScalar`/`HeapRc`/`NichedPtr`),
//! Polymorphic Calls, Union Returns (`int | #none`, `Utf8String | #err`),
//! `Apply`/`Gamma`/`Theta` Boundaries, Nested Small-Leaf Chains, plus Core-0
//! Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave37_fuzz/gen_repr_transitions.rs"]
mod gen_repr_transitions;
#[path = "wave37_fuzz/gen_theta_chains.rs"]
mod gen_theta_chains;
#[path = "wave37_fuzz/gen_union_gamma.rs"]
mod gen_union_gamma;
#[path = "wave37_fuzz/harness.rs"]
mod harness;
#[path = "wave37_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave37_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3701;

#[test]
fn wave37_cat1_mixed_scalar_heaprc_poly_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_repr_transitions::generate_mixed_scalar_heaprc_poly_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_mixed_scalar_heaprc_poly", &progs)?;
    Ok(())
}

#[test]
fn wave37_cat2_niched_ptr_str_err_unions_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_repr_transitions::generate_niched_ptr_union_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_niched_ptr_str_err_unions", &progs)?;
    Ok(())
}

#[test]
fn wave37_cat3_int_none_scalar_unions_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_union_gamma::generate_int_none_scalar_union_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_int_none_scalar_unions", &progs)?;
    Ok(())
}

#[test]
fn wave37_cat4_apply_gamma_boundaries_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_union_gamma::generate_apply_gamma_boundary_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_apply_gamma_boundaries", &progs)?;
    Ok(())
}

#[test]
fn wave37_cat5_theta_loop_boundaries_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_theta_chains::generate_theta_loop_boundary_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_theta_loop_boundaries", &progs)?;
    Ok(())
}

#[test]
fn wave37_cat6_nested_small_leaf_chains_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_theta_chains::generate_nested_small_leaf_chain_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_nested_small_leaf_chains", &progs)?;
    Ok(())
}

#[test]
fn wave37_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
