//! Wave 52 Self-Hosting Compiler Static-Totality & Zero-Panic Verification Audit:
//! 1. Static totality & diagnostics sweep across 18 `zed/selfhost/*` + 7 `zed/backend/*`
//!    representative module roots with fail-closed regression upper-bounds and lowered
//!    ZIR potential-panic/OOB/ElseHandle/unreachable scanning.
//! 2. Repository-wide hygiene audit (`OVER_500 = 0`, zero hardcoded user-home paths, zero executable
//!    `.filter(` calls, `zedc fmt --check` idempotence on clean selfhost subtrees).
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`) on selfhost totality/bounds-proof micro-kernels.
//! 4. Core-0 Hardware-PMU `1x -> 8x` scaling (`RetiredInstructions` & heap bytes) on the
//!    selfhost ZIR totality scanner + clean-subtree check + `O(1)` kernel, plus fail-closed
//!    negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

#[path = "audit_selfhost_zero_panic/hygiene.rs"]
mod hygiene;
#[path = "audit_selfhost_zero_panic/pmu_bench.rs"]
mod pmu_bench;
#[path = "audit_selfhost_zero_panic/scanner.rs"]
mod scanner;
#[path = "audit_selfhost_zero_panic/zir_audit.rs"]
mod zir_audit;

use std::error::Error;

use zed_benchkit::CountingAllocator;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn static_totality_and_diagnostics_sweep_selfhost_and_backend() -> TestRes {
    let root = scanner::repo_root();
    let results = scanner::run_full_sweep(&root);
    assert_eq!(results.len(), scanner::MODULE_TARGETS.len());
    if std::env::var_os("ZED_AUDIT_DUMP_INVENTORY").is_some() {
        eprintln!("{}", scanner::render_inventory_markdown(&results));
        for r in &results {
            for d in &r.diag_sites {
                eprintln!(
                    "DIAG|{}|{:?}|{}|{}:{}:{}|{}",
                    r.target.group, d.severity, d.code, d.file, d.line, d.col, d.headline
                );
            }
            for f in &r.residual_findings {
                eprintln!(
                    "ZIR|{}|{}|{}|{}:{}:{}|{}",
                    r.target.group,
                    f.kind.tag(),
                    f.func,
                    f.file,
                    f.line,
                    f.col,
                    f.detail
                );
            }
        }
    }
    scanner::assert_sweep_bounds(&results)?;
    Ok(())
}

#[test]
fn hygiene_and_canonical_fmt_idempotence_selfhost_and_backend() -> TestRes {
    let root = scanner::repo_root();
    let summary = hygiene::audit_selfhost_and_backend_hygiene(&root)?;
    assert!(
        summary.selfhost_files >= 5000 && summary.backend_files >= 300,
        "unexpected file counts: selfhost={}, backend={}",
        summary.selfhost_files,
        summary.backend_files
    );
    assert!(
        summary.over_500_files.is_empty(),
        "OVER_500 != 0: {:?}",
        summary.over_500_files
    );
    assert!(
        summary.home_path_hits.is_empty(),
        "hardcoded user-home paths found: {:?}",
        summary.home_path_hits
    );
    assert!(
        summary.filter_code_hits.is_empty(),
        "executable .filter( calls found: {:?}",
        summary.filter_code_hits
    );
    let (checked, drift) = hygiene::audit_clean_subtrees_fmt_check(&root)?;
    assert!(
        checked >= 350,
        "expected >= 350 clean-subtree files, got {checked}"
    );
    assert!(
        drift.is_empty(),
        "zedc fmt --check drift on clean selfhost subtrees ({} files):\n{}",
        drift.len(),
        drift.join("\n")
    );
    eprintln!(
        "[hygiene] selfhost={} backend={} over_500=0 max_loc={} ({}) \
         home_hits=0 filter_code_hits=0 filter_doc_hits={} fmt_checked={}",
        summary.selfhost_files,
        summary.backend_files,
        summary.max_loc_seen,
        summary.max_loc_file,
        summary.filter_string_doc_hits.len(),
        checked
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_selfhost_totality_kernels() -> TestRes {
    pmu_bench::verify_four_way_zero_panic_kernel(
        "selfhost_hash_totality",
        pmu_bench::HASH_TOTALITY_KERNEL,
        pmu_bench::expected_hash_mix(64),
    )?;
    pmu_bench::verify_four_way_zero_panic_kernel(
        "selfhost_syntax_totality",
        pmu_bench::SYNTAX_TOTALITY_KERNEL,
        pmu_bench::expected_ident_count(128),
    )?;
    Ok(())
}

#[test]
fn pmu_scaling_zir_scanner_clean_check_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
