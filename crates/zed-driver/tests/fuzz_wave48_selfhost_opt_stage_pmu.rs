//! Wave 48 Adversarial Differential Fuzzer for Pure-Zed Selfhost `opt` & `stage` Mirrors:
//! 152 deterministic seeded PRNG instances (`>= 120` required) across 5 categories:
//! - Cat 1 (32 instances): `zed/selfhost/opt/egraph/**` union-find congruence & extraction cost tie-breaking
//! - Cat 2 (32 instances): `zed/selfhost/stage/eval_ops.zed` + `opt/gamma_const_fold.zed` overflow/div-zero/mod
//! - Cat 3 (32 instances): `zed/selfhost/opt/loop_unroll.zed` counted loop unroll/peel bounds
//! - Cat 4 (32 instances): `zed/selfhost/stage/{bta,spec,spec_dedup,eval_cache}` PE BTA & dedup
//! - Cat 5 (24 instances): Standalone end-to-end Zed programs exercising live `opt` + `stage`
//!
//! Plus Core-0 Hardware-PMU `1x -> 8x` scaling (`small_n >= 64`) & fail-closed negative controls.
//!
//! Every category verifies 4-way bit-exact parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` DWARF debug bytes, `0` RPATHs) under
//! `ZED_RT_ASSERT_UNIQUE=1` with `unique_poison_trips() == 0` and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave48_fuzz/gen_const_fold.rs"]
mod gen_const_fold;
#[path = "wave48_fuzz/gen_e2e_programs.rs"]
mod gen_e2e_programs;
#[path = "wave48_fuzz/gen_egraph.rs"]
mod gen_egraph;
#[path = "wave48_fuzz/gen_loop_unroll.rs"]
mod gen_loop_unroll;
#[path = "wave48_fuzz/gen_stage_bta_dedup.rs"]
mod gen_stage_bta_dedup;
#[path = "wave48_fuzz/harness.rs"]
mod harness;
#[path = "wave48_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave48_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::TestRes;
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_4801;

#[test]
fn wave48_cat1_egraph_congruence_and_extract_tiebreak_32_instances() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    gen_egraph::run_egraph_fuzz_32(&mut rng)
}

#[test]
fn wave48_cat2_const_fold_overflow_divzero_mod_gamma_32_instances() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    gen_const_fold::run_const_fold_fuzz_32(&mut rng)
}

#[test]
fn wave48_cat3_loop_unroll_peel_bounds_32_instances() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    gen_loop_unroll::run_loop_unroll_fuzz_32(&mut rng)
}

#[test]
fn wave48_cat4_pe_bta_spec_mask_dedup_32_instances() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    gen_stage_bta_dedup::run_stage_bta_dedup_fuzz_32(&mut rng)
}

#[test]
fn wave48_cat5_end_to_end_opt_stage_programs_24_instances() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    gen_e2e_programs::run_e2e_opt_stage_fuzz_24(&mut rng)
}

#[test]
fn wave48_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
