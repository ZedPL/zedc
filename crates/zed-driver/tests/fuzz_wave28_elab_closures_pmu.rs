//! Wave 28 Adversarial 4-Way Fuzzer: `RemapReducerKind::CustomFn` (`as`/`into`)
//! & Block-Local `Decl::Method` Closures.
//!
//! Stresses the newly closed `ElabError::UnsupportedExpr` elaboration paths
//! (`crates/zed-check/src/elab/{closure_helpers,lower_as_into,lower_as_into_kernel}.rs`,
//! `lower_as_into_fold_custom.rs`, and `lower_local_decl/local_method.rs`) across:
//! - Family 1: Surface `as`/`into` remaps with `RemapReducerKind::CustomFn`
//!   (1/2/3-level nested maps, colliding keys, inline & capturing reducers, empty/singleton).
//! - Family 2: Direct `check_as_into_source` + `lower_as_into_to_zir_and_kernel`
//!   kernel `eval_on` vs JIT differential parity + fail-closed `ElabError` controls.
//! - Family 3: Nested block-local `Decl::Method` declarations capturing outer
//!   heap/scalar/mutable-loop bindings, param shadowing, and self/mutual-rec SCCs.
//! - Family 4: Generic/union payloads and exception/`else` exits combined with
//!   `CustomFn` remaps and block-local `Decl::Method` closures.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.
//!
//! Run Core-0 hardware PMU verification with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test fuzz_wave28_elab_closures_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

#[path = "wave28_fuzz/gen_as_into_api.rs"]
mod gen_as_into_api;
#[path = "wave28_fuzz/gen_local_methods.rs"]
mod gen_local_methods;
#[path = "wave28_fuzz/gen_remap.rs"]
mod gen_remap;
#[path = "wave28_fuzz/gen_unions_else.rs"]
mod gen_unions_else;
#[path = "wave28_fuzz/oracle.rs"]
mod oracle;
#[path = "wave28_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave28_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use crate::oracle::{TestRes, verify_batch_4way};
use crate::prng::{MASTER_SEED, Rng};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave28_01_f1_custom_fn_remap_4way_parity() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x01);
    let cases = gen_remap::gen_family1_custom_fn_remaps(&mut rng, 15);
    assert_eq!(cases.len(), 15);
    let stats = verify_batch_4way("f1_custom_fn_remap", &cases, 5)?;
    assert_eq!(stats.cases, 15);
    assert!(stats.audited_elfs >= 3);
    Ok(())
}

#[test]
fn wave28_02_f2_as_into_api_kernel_vs_jit_and_neg_controls() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x02);
    gen_as_into_api::run_as_into_api_fuzz_and_neg_controls(&mut rng, 20)
}

#[test]
fn wave28_03_f3_local_methods_captures_and_scc_4way_parity() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x03);
    let cases = gen_local_methods::gen_family3_local_methods(&mut rng, 15);
    assert_eq!(cases.len(), 15);
    let stats = verify_batch_4way("f3_local_methods", &cases, 5)?;
    assert_eq!(stats.cases, 15);
    assert!(stats.audited_elfs >= 3);
    Ok(())
}

#[test]
fn wave28_04_f4_generic_unions_else_and_remap_4way_parity() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x04);
    let cases = gen_unions_else::gen_family4_unions_and_else(&mut rng, 12);
    assert_eq!(cases.len(), 12);
    let stats = verify_batch_4way("f4_unions_else", &cases, 4)?;
    assert_eq!(stats.cases, 12);
    assert!(stats.audited_elfs >= 3);
    Ok(())
}

#[test]
fn wave28_05_pmu_linear_scaling_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}

#[test]
fn wave28_06_local_decl_edge_coverage() -> TestRes {
    let src = "\
main() -> int = {
    @pure base: int = 10;
    struct LocalBox { v: int }
    local_hole(x: int) -> ? = x + base;
    @checked bad_local() = #err;
    any_ret(v: any) = v;
    @pure ack_local = out::ch <- 1;
    _ = (any_ret(1), ack_local);
    b = LocalBox(v: local_hole(5));
    b.v
};
";
    let mut interner = zed_intern::Interner::new();
    let (parsed, _resolved, typed) =
        zed_check::check_module_source(zed_span::FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::typed_holes::E_TYPED_HOLE),
        "expected E_TYPED_HOLE on local_hole, got: {:?}",
        typed.diags
    );
    Ok(())
}
