//! Wave 29 Adversarial Protocol & Edit Fuzzer: `zedc mcp` (19 Tools + Resources/Prompts),
//! `zedc lsp` Incremental Edits & UTF-8/UTF-16 Boundaries, `zedc` CLI Switch Validation
//! against `docs/CLI_REFERENCE.md`, 4-Way Differential Parity, and Core-0 Hardware-PMU
//! `1x -> 8x` Scaling with Fail-Closed Negative Controls.

#![forbid(unsafe_code)]

#[path = "wave29_fuzz/cli_fuzz.rs"]
mod cli_fuzz;
#[path = "wave29_fuzz/lsp_fuzz.rs"]
mod lsp_fuzz;
#[path = "wave29_fuzz/mcp_fuzz.rs"]
mod mcp_fuzz;
#[path = "wave29_fuzz/parity_and_pmu.rs"]
mod parity_and_pmu;
#[path = "wave29_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use crate::prng::TestRes;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave29_01_mcp_malformed_frames_and_confinement() -> TestRes {
    mcp_fuzz::fuzz_mcp_malformed_and_confinement()
}

#[test]
fn wave29_02_mcp_all_resources_and_unknown_uris() -> TestRes {
    mcp_fuzz::fuzz_mcp_resources_and_unknown_uris()
}

#[test]
fn wave29_03_mcp_all_5_prompts_and_invalid_args() -> TestRes {
    mcp_fuzz::fuzz_mcp_all_5_prompts()
}

#[test]
fn wave29_04_mcp_all_19_tools_and_adversarial_args() -> TestRes {
    mcp_fuzz::fuzz_mcp_all_19_tools()
}

#[test]
fn wave29_05_lsp_incremental_edits_utf8_and_queries() -> TestRes {
    lsp_fuzz::fuzz_lsp_incremental_edits_and_utf8()
}

#[test]
fn wave29_06_lsp_malformed_frames_and_shutdown_gate() -> TestRes {
    lsp_fuzz::fuzz_lsp_malformed_and_shutdown()
}

#[test]
fn wave29_07_cli_switches_against_reference_doc() -> TestRes {
    cli_fuzz::validate_cli_against_reference()
}

#[test]
fn wave29_08_cli_adversarial_flags_and_shorthands() -> TestRes {
    cli_fuzz::fuzz_cli_adversarial_flags()
}

#[test]
fn wave29_09_4way_differential_parity_and_zero_leaks() -> TestRes {
    parity_and_pmu::verify_4way_parity_and_zero_leaks()
}

#[test]
fn wave29_10_core0_pmu_scaling_and_negative_controls() -> TestRes {
    parity_and_pmu::run_pmu_scaling_and_negative_controls()
}
