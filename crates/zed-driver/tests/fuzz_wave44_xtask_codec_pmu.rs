//! Wave 44 Adversarial Differential Rust-vs-Zed Fuzzer for `zed/tooling/zed_xtask`
//! (JSON parser & coverage check, Lean comment/string/interpolation lexer, MathJax/GFM checker,
//! Plan DAG validator, FIPS 180-4 SHA-256), 4-way `< 1 MB` stripped ELF parity, and Core-0
//! Hardware-PMU `1x -> 8x` scaling with fail-closed negative controls.

#![forbid(unsafe_code)]
#![expect(
    dead_code,
    reason = "wave44 oracle re-includes shared xtask helper modules"
)]

#[path = "wave44_fuzz/rust_oracle.rs"]
mod anyhow;

#[path = "wave44_fuzz/xtask_cov_json.rs"]
pub(crate) mod cov_json;
#[path = "../../xtask/src/gfm_width.rs"]
pub(crate) mod gfm_width;
#[path = "../../xtask/src/lean_gate_lex.rs"]
pub(crate) mod lean_gate_lex;
#[path = "../../xtask/src/lean_gate_sha256.rs"]
pub(crate) mod lean_gate_sha256;
#[path = "../../xtask/src/mathjax.rs"]
pub(crate) mod mathjax;
#[path = "../../xtask/src/mathjax_gfm.rs"]
pub(crate) mod mathjax_gfm;
#[path = "wave44_fuzz/xtask_plan_dag.rs"]
pub(crate) mod plan_dag;
#[path = "wave44_fuzz/xtask_plan_dag_validate.rs"]
pub(crate) mod plan_dag_validate;

pub(crate) use anyhow::verify_acyclic;

#[path = "wave44_fuzz/fuzz_json_cov.rs"]
mod fuzz_json_cov;
#[path = "wave44_fuzz/fuzz_lean_sha.rs"]
mod fuzz_lean_sha;
#[path = "wave44_fuzz/fuzz_mathjax_dag.rs"]
mod fuzz_mathjax_dag;
#[path = "wave44_fuzz/parity_and_pmu.rs"]
mod parity_and_pmu;
#[path = "wave44_fuzz/zed_harness.rs"]
mod zed_harness;

use zed_benchkit::CountingAllocator;

use zed_harness::TestRes;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave44_01_json_parser_and_cov_threshold_differential_parity() -> TestRes {
    fuzz_json_cov::run_json_and_cov_differential_fuzz()
}

#[test]
fn wave44_02_lean_lexer_comments_strings_interp_differential_parity() -> TestRes {
    fuzz_lean_sha::run_lean_lexer_differential_fuzz()
}

#[test]
fn wave44_03_mathjax_gfm_tables_fences_differential_parity() -> TestRes {
    fuzz_mathjax_dag::run_mathjax_differential_fuzz()
}

#[test]
fn wave44_04_plan_dag_cycles_deps_dups_differential_parity() -> TestRes {
    fuzz_mathjax_dag::run_plan_dag_differential_fuzz()
}

#[test]
fn wave44_05_sha256_block_boundaries_and_fuzz_differential_parity() -> TestRes {
    fuzz_lean_sha::run_sha256_differential_fuzz()
}

#[test]
fn wave44_06_four_way_stripped_elf_parity_and_zero_leaks() -> TestRes {
    parity_and_pmu::verify_four_way_stripped_elf_parity()
}

#[test]
fn wave44_07_core0_pmu_scaling_all_5_subsystems_and_negative_controls() -> TestRes {
    parity_and_pmu::run_core0_pmu_scaling_and_negative_controls()
}
