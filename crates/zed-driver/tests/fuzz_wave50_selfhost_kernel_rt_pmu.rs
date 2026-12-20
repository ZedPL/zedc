//! Wave 50 Adversarial Differential Fuzzer for Pure-Zed Selfhost `kernel` & `rt` Collections:
//! - `zed/selfhost/kernel/`: `pseq`, `coll_part_win_*`, and `eval_lite` evaluator
//! - `zed/selfhost/rt/` & `zed/selfhost/hash/`: `FlatMap`, `PMap`, `PVec`, `Rope`, `Pam`, `ZSet`,
//!   `FastHashMap` (with heavy tombstone churn), and `SmallStr`/`SmallBytes` boundaries
//! - `>= 120` deterministic seeded-PRNG workloads checked against independent Rust oracles under
//!   `ZED_RT_ASSERT_UNIQUE=1` (`live_objects() == 0`, `unique_poison_trips() == 0`)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`small_n >= 64`) + fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "wave50_fuzz/fuzz_kernel.rs"]
mod fuzz_kernel;
#[path = "wave50_fuzz/fuzz_rt_maps.rs"]
mod fuzz_rt_maps;
#[path = "wave50_fuzz/fuzz_rt_pam_zset.rs"]
mod fuzz_rt_pam_zset;
#[path = "wave50_fuzz/fuzz_rt_persist.rs"]
mod fuzz_rt_persist;
#[path = "wave50_fuzz/harness.rs"]
mod harness;
#[path = "wave50_fuzz/parity_and_pmu.rs"]
mod parity_and_pmu;

use zed_benchkit::CountingAllocator;

use harness::TestRes;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave50_01_kernel_pseq_coll_part_win_eval_differential_fuzz() -> TestRes {
    fuzz_kernel::run_kernel_differential_fuzz()
}

#[test]
fn wave50_02_rt_flat_map_fast_hash_tombstone_small_word_fuzz() -> TestRes {
    fuzz_rt_maps::run_rt_maps_and_small_word_fuzz()
}

#[test]
fn wave50_03_rt_pmap_pvec_rope_differential_fuzz() -> TestRes {
    fuzz_rt_persist::run_rt_persist_differential_fuzz()
}

#[test]
fn wave50_04_rt_pam_zset_differential_fuzz() -> TestRes {
    fuzz_rt_pam_zset::run_rt_pam_zset_differential_fuzz()
}

#[test]
fn wave50_05_four_way_stripped_elf_parity_and_zero_leaks() -> TestRes {
    parity_and_pmu::verify_four_way_stripped_elf_parity()
}

#[test]
fn wave50_06_core0_pmu_scaling_and_fail_closed_negative_controls() -> TestRes {
    parity_and_pmu::run_core0_pmu_scaling_and_negative_controls()
}
