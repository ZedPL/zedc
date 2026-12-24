//! Wave 17 Adversarial 160-Program 4-Way Fuzzer: `OutcomeDisjointRestitution`
//! (`xs.set(i, v) else #outOfBounds -> xs`, shared vs unique `xs`, nested loops,
//! `Map`/`BiMap`/`Bytes`/`Array` mutations) + Core-0 Hardware-PMU `1x -> 8x` Scaling
//! & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//! symbols, `0` debug bytes, `live_objects() == 0`, and `unique_poison_trips() == 0`.

#![forbid(unsafe_code)]

#[path = "fuzz_wave17_restitution/gen_array_loops.rs"]
mod gen_array_loops;
#[path = "fuzz_wave17_restitution/gen_bytes_mixed.rs"]
mod gen_bytes_mixed;
#[path = "fuzz_wave17_restitution/gen_map_bimap.rs"]
mod gen_map_bimap;
#[path = "fuzz_wave17_restitution/gen_nested_records.rs"]
mod gen_nested_records;
#[path = "fuzz_wave17_restitution/harness.rs"]
mod harness;
#[path = "fuzz_wave17_restitution/pmu_bench.rs"]
mod pmu_bench;
#[path = "fuzz_wave17_restitution/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1701;

#[test]
fn wave17_cat1_unique_array_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_array_loops::generate_unique_array_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_unique_array_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat2_shared_array_aliasing_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_array_loops::generate_shared_array_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_shared_array_aliasing", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat3_nested_loops_pipelines_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_nested_records::generate_nested_loop_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_nested_loops_pipelines", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat4_record_tuple_dismantle_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_nested_records::generate_record_dismantle_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_record_tuple_dismantle", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat5_map_checked_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_map_bimap::generate_map_restitute_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_map_checked_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat6_bimap_inv_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_map_bimap::generate_bimap_restitute_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_bimap_inv_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat7_bytes_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_bytes_mixed::generate_bytes_restitute_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_bytes_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave17_cat8_kitchen_sink_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_bytes_mixed::generate_kitchen_sink_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_kitchen_sink_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave17_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
