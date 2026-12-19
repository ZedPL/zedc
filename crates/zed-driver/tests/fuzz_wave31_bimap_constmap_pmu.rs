//! Wave 31 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! BiMaps (`K <-> V`, `.inv`, collision overwrite, `.inv` UFCS constant folding),
//! Auto-Total Singleton Constant Maps (`{ #a -> 1, ... }`), Nested Record/Tuple-Key
//! Maps, Duplicate-Key Last-Write-Wins Overwrites, and Mixed `RC=1`/`RC=2` Map Loops,
//! plus Core-0 Hardware-PMU `1x -> 8x` Checks & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//! symbols, `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and
//! `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave31_fuzz/gen_bimap.rs"]
mod gen_bimap;
#[path = "wave31_fuzz/gen_constmap_tuple.rs"]
mod gen_constmap_tuple;
#[path = "wave31_fuzz/gen_dup_rc_loops.rs"]
mod gen_dup_rc_loops;
#[path = "wave31_fuzz/harness.rs"]
mod harness;
#[path = "wave31_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave31_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3101;

#[test]
fn wave31_cat1_bimap_inv_ufcs_fold_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_bimap::generate_bimap_inv_ufcs_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_bimap_inv_ufcs_fold", &progs)?;
    Ok(())
}

#[test]
fn wave31_cat2_bimap_collision_overwrite_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_bimap::generate_bimap_collision_overwrite_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_bimap_collision_overwrite", &progs)?;
    Ok(())
}

#[test]
fn wave31_cat3_auto_total_const_maps_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_constmap_tuple::generate_auto_total_constmap_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_auto_total_const_maps", &progs)?;
    Ok(())
}

#[test]
fn wave31_cat4_nested_record_tuple_keys_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_constmap_tuple::generate_nested_record_tuple_key_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_nested_record_tuple_keys", &progs)?;
    Ok(())
}

#[test]
fn wave31_cat5_dup_key_last_write_wins_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_dup_rc_loops::generate_dup_key_last_write_wins_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_dup_key_last_write_wins", &progs)?;
    Ok(())
}

#[test]
fn wave31_cat6_mixed_rc1_rc2_map_loops_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_dup_rc_loops::generate_mixed_rc1_rc2_map_loop_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_mixed_rc1_rc2_map_loops", &progs)?;
    Ok(())
}

#[test]
fn wave31_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
