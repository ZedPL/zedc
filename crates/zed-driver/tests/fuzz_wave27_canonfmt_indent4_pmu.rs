//! Wave 27 Structure-Aware AST Fuzzer: `CanonFmt` 2-Space & 4-Space Idempotence,
//! Lossless AST Preservation, 110-Column Wrapping, 4-Way Execution Equivalence,
//! and Core-0 Hardware-PMU `1x -> 8x` `O(n)` Scaling + Fail-Closed Negative Controls.
//!
//! Run Core-0 hardware PMU verification with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test fuzz_wave27_canonfmt_indent4_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

#[path = "wave27_fuzz/gen_control.rs"]
mod gen_control;
#[path = "wave27_fuzz/gen_syntax.rs"]
mod gen_syntax;
#[path = "wave27_fuzz/oracle.rs"]
mod oracle;
#[path = "wave27_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave27_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use crate::oracle::{TestRes, verify_4way_formatted_equivalence, verify_format_batch};
use crate::prng::{MASTER_SEED, Rng};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave27_01_f1_deep_closures_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x01);
    let cases = gen_control::gen_family1_closures(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f1_closures", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_02_f2_deep_match_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x02);
    let cases = gen_control::gen_family2_match(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f2_match", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_03_f3_deep_loops_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x03);
    let cases = gen_control::gen_family3_loops(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f3_loops", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_04_f4_for_where_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x04);
    let cases = gen_control::gen_family4_for_where(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f4_for_where", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_05_f5_bimap_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x05);
    let cases = gen_syntax::gen_family5_bimap(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f5_bimap", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_06_f6_struct_grammar_canonfmt_idempotence_and_ast_eq() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x06);
    let cases = gen_syntax::gen_family6_struct_grammar(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f6_struct_grammar", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_07_f7_packed_imports_and_comments_110col_reflow() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x07);
    let cases = gen_syntax::gen_family7_imports_and_comments(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f7_imports_comments", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_08_f8_long_ufcs_chains_and_110col_wrapping() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x08);
    let cases = gen_syntax::gen_family8_ufcs_and_110col(&mut rng, 20);
    assert_eq!(cases.len(), 20);
    let stats = verify_format_batch("f8_ufcs_110col", &cases)?;
    assert_eq!(stats.cases, 20);
    Ok(())
}

#[test]
fn wave27_09_four_way_execution_equivalence_of_formatted_outputs() -> TestRes {
    let mut rng1 = Rng::new(MASTER_SEED ^ 0x11);
    let mut rng2 = Rng::new(MASTER_SEED ^ 0x12);
    let mut rng3 = Rng::new(MASTER_SEED ^ 0x13);
    let mut rng4 = Rng::new(MASTER_SEED ^ 0x14);
    let mut rng5 = Rng::new(MASTER_SEED ^ 0x15);
    let mut rng8 = Rng::new(MASTER_SEED ^ 0x18);

    let representatives = [
        gen_control::gen_family1_closures(&mut rng1, 1).remove(0),
        gen_control::gen_family2_match(&mut rng2, 1).remove(0),
        gen_control::gen_family3_loops(&mut rng3, 1).remove(0),
        gen_control::gen_family4_for_where(&mut rng4, 1).remove(0),
        gen_syntax::gen_family5_bimap(&mut rng5, 1).remove(0),
        gen_syntax::gen_family8_ufcs_and_110col(&mut rng8, 1).remove(0),
    ];

    for case in &representatives {
        verify_4way_formatted_equivalence(case)?;
    }
    eprintln!(
        "[fuzz_wave27_canonfmt_indent4_pmu] 4-way execution equivalence PASS ({} formatted families: orig == canon2 == canon4 across kernel/Pre-PE/Post-PE/stripped AOT ELF)",
        representatives.len()
    );
    Ok(())
}

#[test]
fn wave27_10_pmu_linear_scaling_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
