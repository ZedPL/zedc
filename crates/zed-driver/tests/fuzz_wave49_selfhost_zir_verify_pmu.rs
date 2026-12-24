//! Wave 49 Adversarial Differential Fuzzer for Pure-Zed Selfhost `zir` & `verify` Mirrors:
//! `memory_plan_classify`, `memory_plan_check`, `memory_plan_arena_check`, `rc_verify`, and
//! `verify_combined` (`verify_combined_cert` + `verify_combined_trace`).
//!
//! Exercises 120 deterministic seeded ZIR graphs + adversarial tampered placement/RC/combined
//! certificates with bit-for-bit Rust (`zed-zir` + `zed-verify`) oracle agreement, 4-way
//! differential parity (`< 1 MB` stripped AOT ELF, `ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "wave49_fuzz/gen_zir.rs"]
mod gen_zir;
#[path = "wave49_fuzz/harness.rs"]
mod harness;
#[path = "wave49_fuzz/oracle.rs"]
mod oracle;
#[path = "wave49_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave49_fuzz/prng.rs"]
mod prng;
#[path = "wave49_fuzz/selfhost_pmu_probe.rs"]
mod selfhost_pmu_probe;
#[path = "wave49_fuzz/selfhost_probe.rs"]
mod selfhost_probe;

use std::cell::RefCell;

use zed_benchkit::CountingAllocator;
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, MiddleEndLevel};

use harness::{
    StagedSelfhost, TestRes, audit_staged_4way_and_elf, compile_staged_jit, verify_probe_hygiene,
};
use prng::SeedRng;
use selfhost_pmu_probe::PROBE_FOURWAY_SRC;
use selfhost_probe::PROBE_ORACLE_SRC;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_4901;

struct SharedOracle {
    unit: CompiledUnit,
    jit: JitModule,
}

thread_local! {
    static SHARED_ORACLE: RefCell<Option<SharedOracle>> = const { RefCell::new(None) };
}

fn with_shared_oracle<R>(
    f: impl FnOnce(&CompiledUnit, &JitModule) -> Result<R, Box<dyn std::error::Error>>,
) -> Result<R, Box<dyn std::error::Error>> {
    SHARED_ORACLE.with(|cell| {
        if cell.borrow().is_none() {
            verify_probe_hygiene("w49_oracle_probe.zed", PROBE_ORACLE_SRC)?;
            let staged = StagedSelfhost::new("oracle", "w49_oracle_probe.zed", PROBE_ORACLE_SRC)?;
            let (unit, jit) =
                compile_staged_jit(&staged, "w49_oracle_probe.zed", MiddleEndLevel::Off)?;
            *cell.borrow_mut() = Some(SharedOracle { unit, jit });
        }
        let guard = cell.borrow();
        let o = guard
            .as_ref()
            .ok_or("failed to initialize shared Wave 49 oracle")?;
        f(&o.unit, &o.jit)
    })
}

#[test]
fn wave49_cat1_memory_plan_classify_24_graphs_oracle_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let cases = gen_zir::gen_cat1_classify_graphs(&mut rng)?;
    assert_eq!(cases.len(), 24);
    with_shared_oracle(|u, j| oracle::run_cat1_classify_oracle(u, j, &cases))
}

#[test]
fn wave49_cat2_memory_plan_cert_forgery_24_graphs_oracle_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let cases = gen_zir::gen_cat2_mem_plan_cert_graphs(&mut rng)?;
    assert_eq!(cases.len(), 24);
    with_shared_oracle(|u, j| oracle::run_cat2_mem_plan_cert_oracle(u, j, &cases))
}

#[test]
fn wave49_cat3_memory_plan_arena_escape_24_graphs_oracle_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let cases = gen_zir::gen_cat3_arena_escape_graphs(&mut rng)?;
    assert_eq!(cases.len(), 24);
    with_shared_oracle(|u, j| oracle::run_cat3_arena_escape_oracle(u, j, &cases))
}

#[test]
fn wave49_cat4_rc_verify_adversarial_tampering_24_graphs_oracle_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let cases = gen_zir::gen_cat4_rc_verify_graphs(&mut rng)?;
    assert_eq!(cases.len(), 24);
    with_shared_oracle(|u, j| oracle::run_cat4_rc_tamper_oracle(u, j, &cases))
}

#[test]
fn wave49_cat5_verify_combined_cert_24_graphs_oracle_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let cases = gen_zir::gen_cat5_combined_cert_graphs(&mut rng)?;
    assert_eq!(cases.len(), 24);
    with_shared_oracle(|u, j| oracle::run_cat5_combined_cert_oracle(u, j, &cases))
}

fn drop_shared_oracle() {
    SHARED_ORACLE.with(|cell| {
        *cell.borrow_mut() = None;
    });
}

#[test]
fn wave49_cat6_four_way_parity_under_1mb_stripped_elf_and_poisoned_heap() -> TestRes {
    drop_shared_oracle();
    verify_probe_hygiene("w49_fourway_probe.zed", PROBE_FOURWAY_SRC)?;
    let staged = StagedSelfhost::new("fourway", "w49_fourway_probe.zed", PROBE_FOURWAY_SRC)?;
    audit_staged_4way_and_elf(&staged, "w49_fourway_probe.zed", "int:42")
}

#[test]
fn wave49_cat7_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
