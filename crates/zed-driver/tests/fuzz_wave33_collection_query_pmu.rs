//! Wave 33 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! `03-03 §3.4.1` Collection Quantifiers, `.where`/`.whereMap`, `for ... where match`,
//! `.find`/`.findLast`/`.findMap`, `.min`/`.max`/`.minBy`/`.maxBy`/`.topK`,
//! `.partition`, `.takeWhile`/`.dropWhile`/`.span`, `.windows`/`.chunks`/`.distinct`/`.frequencies`,
//! Parallel `&&&`/`|||`, and Empty/1-Elem/Aliased `RC=2` Edge Cases + Core-0 Hardware-PMU
//! `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave33_fuzz/gen_aliased_edges.rs"]
mod gen_aliased_edges;
#[path = "wave33_fuzz/gen_find_extrema.rs"]
mod gen_find_extrema;
#[path = "wave33_fuzz/gen_par_bool_queries.rs"]
mod gen_par_bool_queries;
#[path = "wave33_fuzz/gen_partition_while.rs"]
mod gen_partition_while;
#[path = "wave33_fuzz/gen_where_quantifiers.rs"]
mod gen_where_quantifiers;
#[path = "wave33_fuzz/gen_windows_distinct.rs"]
mod gen_windows_distinct;
#[path = "wave33_fuzz/harness.rs"]
mod harness;
#[path = "wave33_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave33_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3301;

#[test]
fn wave33_cat1_where_wheremap_quantifiers_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_where_quantifiers::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_where_wheremap_quantifiers", &progs)?;
    Ok(())
}

#[test]
fn wave33_cat2_find_extrema_topk_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_find_extrema::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_find_extrema_topk", &progs)?;
    Ok(())
}

#[test]
fn wave33_cat3_partition_takewhile_dropwhile_span_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_partition_while::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_partition_takewhile_dropwhile_span", &progs)?;
    Ok(())
}

#[test]
fn wave33_cat4_windows_chunks_distinct_frequencies_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_windows_distinct::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_windows_chunks_distinct_frequencies", &progs)?;
    Ok(())
}

#[test]
fn wave33_cat5_parallel_bool_and_quantifiers_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_par_bool_queries::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_parallel_bool_and_quantifiers", &progs)?;
    Ok(())
}

#[test]
fn wave33_cat6_empty_singleton_aliased_rc2_edges_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_aliased_edges::generate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_empty_singleton_aliased_rc2_edges", &progs)?;
    Ok(())
}

#[test]
fn wave33_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
