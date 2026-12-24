//! Wave 19 Adversarial 160-Program 4-Way Fuzzer:
//! - DBSP `DbspPlanHandle` (`stage` / `prepare` / `commit` / `rollback`)
//! - 2D Bilinear `nested_fix` (cyclic edge+seed waves & `#boundary` recovery)
//! - `EventLoop` / `LoopGroup` / `BiChannel` hysteresis backpressure & handover
//! - `zedc sim` torn-write WAL fault injection (`open_resources() == 0 && live_objects() == 0`)
//! + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATH, `live_objects() == 0`, and `unique_poison_trips() == 0`.

#![forbid(unsafe_code)]

#[path = "fuzz_wave19_dbsp_sim/gen_dbsp_plan.rs"]
mod gen_dbsp_plan;
#[path = "fuzz_wave19_dbsp_sim/gen_eventloop.rs"]
mod gen_eventloop;
#[path = "fuzz_wave19_dbsp_sim/gen_nested_fix.rs"]
mod gen_nested_fix;
#[path = "fuzz_wave19_dbsp_sim/gen_sim_wal.rs"]
mod gen_sim_wal;
#[path = "fuzz_wave19_dbsp_sim/harness.rs"]
mod harness;
#[path = "fuzz_wave19_dbsp_sim/pmu_bench.rs"]
mod pmu_bench;
#[path = "fuzz_wave19_dbsp_sim/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1901;

#[test]
fn wave19_cat1_dbsp_plan_prepare_commit_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    gen_dbsp_plan::verify_runtime_plan_prepare_commit(&mut rng)?;
    let progs = gen_dbsp_plan::generate_dbsp_prepare_commit_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_dbsp_plan_prepare_commit", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat2_dbsp_plan_rollback_abort_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    gen_dbsp_plan::verify_runtime_plan_rollback_abort(&mut rng)?;
    let progs = gen_dbsp_plan::generate_dbsp_rollback_abort_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_dbsp_plan_rollback_abort", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat3_nested_fix_2d_bilinear_cycles_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    gen_nested_fix::verify_runtime_nested_fix_bilinear(&mut rng)?;
    let progs = gen_nested_fix::generate_nested_fix_cyclic_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_nested_fix_2d_bilinear_cycles", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat4_nested_fix_fuel_boundary_retract_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_nested_fix::generate_nested_fix_boundary_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_nested_fix_fuel_boundary_retract", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat5_eventloop_hysteresis_backpressure_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_eventloop::generate_eventloop_backpressure_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_eventloop_hysteresis_backpressure", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat6_loopgroup_bichannel_handover_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_eventloop::generate_loopgroup_bichannel_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_loopgroup_bichannel_handover", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat7_sim_wal_torn_write_recovery_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    gen_sim_wal::verify_runtime_sim_wal_faults(&mut rng)?;
    let progs = gen_sim_wal::generate_sim_wal_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_sim_wal_torn_write_recovery", &progs)?;
    Ok(())
}

#[test]
fn wave19_cat8_composed_dbsp_loop_wal_sink_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_sim_wal::generate_composed_kitchen_sink_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_composed_dbsp_loop_wal_sink", &progs)?;
    Ok(())
}

#[test]
fn wave19_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
