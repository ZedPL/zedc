//! Wave 22 Adversarial 160-Program Differential Fuzzer: Stage0 (Rust) vs. Stage1
//! (Pure-Zed `zed/selfhost/stage1_driver`) Execution Parity + Core-0 Hardware-PMU `1x -> 8x`
//! Scaling & Fail-Closed Negative Controls.
//!
//! Generates 160 deterministic valid Zed programs across 8 categories (20 each) covering
//! arithmetic, records, tuples, ADTs, `match`, `else`, loops, closures, `Array`/`Map`/`BiMap`,
//! `.where`/`.foldl`, `inst*.method()`, and multi-module workspaces, asserting bit-identical
//! execution across `zed-kernel`, Pre-PE JIT, Post-PE JIT, stripped AOT ELF (`< 1 MB`), AND
//! native `stage1_driver` x86-64 ELF (`ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`).

#![forbid(unsafe_code)]

#[path = "fuzz_wave22_stage0_stage1/gen_adts_loops.rs"]
mod gen_adts_loops;
#[path = "fuzz_wave22_stage0_stage1/gen_arith_records.rs"]
mod gen_arith_records;
#[path = "fuzz_wave22_stage0_stage1/gen_closures_collections.rs"]
mod gen_closures_collections;
#[path = "fuzz_wave22_stage0_stage1/gen_methods_modules.rs"]
mod gen_methods_modules;
#[path = "fuzz_wave22_stage0_stage1/harness.rs"]
mod harness;
#[path = "fuzz_wave22_stage0_stage1/pmu_bench.rs"]
mod pmu_bench;
#[path = "fuzz_wave22_stage0_stage1/prng.rs"]
mod prng;
#[path = "fuzz_wave22_stage0_stage1/stage1_runner.rs"]
mod stage1_runner;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_2201;

#[test]
fn wave22_cat1_arith_ctrl_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_arith_records::generate_arith_ctrl_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_arith_ctrl", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat2_records_tuples_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_arith_records::generate_records_tuples_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_records_tuples", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat3_adts_match_else_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_adts_loops::generate_adts_match_else_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_adts_match_else", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat4_loops_comprehensions_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_adts_loops::generate_loops_comprehensions_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_loops_comprehensions", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat5_closures_hof_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_closures_collections::generate_closures_hof_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_closures_hof", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat6_collections_bimap_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_closures_collections::generate_collections_bimap_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_collections_bimap", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat7_methods_inst_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_methods_modules::generate_methods_inst_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_methods_inst", &progs)?;
    Ok(())
}

#[test]
fn wave22_cat8_modules_20_programs_5way_stage0_stage1_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_methods_modules::generate_modules_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_modules", &progs)?;
    Ok(())
}

#[test]
fn wave22_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
