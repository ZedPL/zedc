//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/errors_diags_repair/**`):
//! - Hygiene (`ZERO_BYTE=0`, `OVER_500=0`, `OVER_110=0`, `STALE_FILTER=0`, zero host paths).
//! - `CanonFmt(DotAssign)` 0-drift & idempotence + zero-warning `compile_workspace_file` & `zedc test`.
//! - `expect-reject:` codes, `expect-span:` line/column accuracy, `expect-repair:` repair menus,
//!   and deterministic `expect-order:` multi-error recovery across all 10 diagnostic categories.
//! - Offline `zed_diag` catalog, `RepairSafety`, `TargetBlocker`, and `DiagnosticFixPlan` contracts.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
//! - Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

mod port_suite_errors_diags_repair {
    pub mod helpers;
}

use std::fmt::Write as _;
use std::fs;

use port_suite_errors_diags_repair::helpers::{
    TestRes, assert_scaling, audit_source_4way_and_stripped_elf, check_line_hygiene,
    compile_jit_source, repo_root, run_jit_pmu_kernel, suite_dir, verify_positive_file,
    verify_reject_file,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_diag::{
    DiagDoc, DiagnosticFixPlan, RepairOption, RepairSafety, TargetBlocker, TargetBlockerStage,
    all_rules, lookup_rule, render_json, render_json_batch, render_plain, render_plain_batch,
};
use zed_driver::{
    CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode, discover_zed_files,
};
use zed_span::{BytePos, SourceMap, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_multi_error_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 52);
    for i in 0..n {
        match i % 4 {
            0 => {
                let _ = writeln!(out, "bad_syn_{i}(x: int -> int = (x + );");
            }
            1 => {
                let _ = writeln!(out, "bad_res_{i}(x: int) -> int = missing_{i} + x;");
            }
            2 => {
                let _ = writeln!(out, "bad_ty_{i}(x: int) -> bool = x + {i};");
            }
            _ => {
                let _ = writeln!(out, "ok_fn_{i}(x: int) -> int = x + {i};");
            }
        }
    }
    out
}

fn build_diag_batch(n: usize) -> (SourceMap, Vec<DiagDoc>) {
    let mut src = String::with_capacity(n * 42);
    let mut offsets = Vec::with_capacity(n);
    for i in 0..n {
        offsets.push(src.len() as u32);
        let _ = writeln!(src, "item_{i}(x: int) -> int = 10 / x;");
    }
    let mut sm = SourceMap::new();
    let fid = sm
        .add_file("diag_batch.zed", src)
        .unwrap_or_else(|e| unreachable!("add_file failed: {e:?}"));
    let mut diags = Vec::with_capacity(n);
    for (i, &off) in offsets.iter().enumerate() {
        let sp = Span::new(fid, BytePos(off + 26), BytePos(off + 32));
        let repair = RepairOption::single(sp, "(10 / x) else #divByZero -> 0", "handle #divByZero")
            .with_safety(RepairSafety::LocalControlOrFallback);
        let doc = DiagDoc::error("E_UNHANDLED_FAILURE", sp, "unhandled `#divByZero`")
            .with_primary_label(sp, "divisor may be zero")
            .with_repair(repair);
        if i % 4 == 0 {
            let sec = Span::new(fid, BytePos(off), BytePos(off + 6));
            diags.push(doc.with_secondary_label(sec, "in this function"));
        } else {
            diags.push(doc);
        }
    }
    (sm, diags)
}

#[test]
fn port_suite_hygiene_fmt_tests_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let files = discover_zed_files(&suite_dir())?;
    assert!(files.len() >= 35, "expected >= 35 .zed files");

    let (mut positive_count, mut reject_count, mut total_cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        check_line_hygiene(rel, &text);
        if path.components().any(|c| c.as_os_str() == "reject") {
            verify_reject_file(path, rel, &text)?;
            reject_count += 1;
        } else {
            total_cases += verify_positive_file(path, rel, &text)?;
            positive_count += 1;
        }
    }
    assert_eq!((positive_count, reject_count), (6, 29));
    assert!(total_cases >= 18, "expected >= 18 cases, got {total_cases}");
    eprintln!(
        "[port_err_diag_hygiene] {positive_count} positive ({total_cases} cases) + {reject_count} reject"
    );
    Ok(())
}

#[test]
fn port_suite_diag_catalog_spans_and_repair_contracts() -> TestRes {
    assert_eq!(RepairSafety::ALL.len(), 7);
    for pair in RepairSafety::ALL.windows(2) {
        assert!(pair[0] < pair[1], "RepairSafety tiers must be ordered");
    }
    let rules = all_rules();
    assert!(rules.len() >= 79);
    for pair in rules.windows(2) {
        assert!(pair[0].code < pair[1].code, "catalog must be sorted");
    }
    for code in [
        "E_SYN_UNEXPECTED_TOKEN",
        "E_RES_UNRESOLVED",
        "E_TYPE_MISMATCH",
        "E_WHERE_REFINEMENT_UNPROVED",
        "E_TOTAL_UNPROVED_TERMINATION",
        "E_CONCURRENT_EXTERNAL_EFFECT",
        "E_UNCONSUMED_RESOURCE",
        "E_TAINT_SINK_VIOLATION",
        "E_FUEL_SCC_MISMATCH",
        "E_COST_MEMORY_CONTRACT",
        "E_UNHANDLED_FAILURE",
    ] {
        assert!(lookup_rule(code).is_some(), "missing catalog rule {code}");
    }

    let mut sm = SourceMap::new();
    let f0 = sm.add_file_raw("repair.zed", "f(x: int) -> int = 10 / x;\n")?;
    let sp = Span::new(f0, BytePos(19), BytePos(25));
    let doc = DiagDoc::error("E_UNHANDLED_FAILURE", sp, "unhandled `#divByZero`")
        .with_active_constraint("x: int")
        .with_repair(
            RepairOption::single(sp, "(10 / x) else #divByZero -> 0", "handle locally")
                .with_safety(RepairSafety::LocalControlOrFallback),
        )
        .with_repair(
            RepairOption::single(sp, "int | #divByZero", "widen return type")
                .with_safety(RepairSafety::ApiChanging),
        );
    assert!(render_plain(&doc, &sm).contains("repair.zed:1:20"));
    assert!(render_json(&doc, &sm).contains(r#""safety":"local-control-or-fallback""#));

    let fmt_plan =
        DiagnosticFixPlan::from_diagnostics(std::slice::from_ref(&doc), RepairSafety::FormatOnly);
    assert_eq!(fmt_plan.entries.len(), 0);
    assert_eq!(fmt_plan.skipped_repairs, 2);
    let local_plan = DiagnosticFixPlan::from_diagnostics(
        std::slice::from_ref(&doc),
        RepairSafety::LocalControlOrFallback,
    );
    assert_eq!(local_plan.entries.len(), 1);
    assert_eq!(local_plan.skipped_repairs, 1);

    let tb = TargetBlocker::new(
        "#gpu",
        "cranelift",
        TargetBlockerStage::Buildability,
        "stdio",
    )
    .with_required_mode("--target cpu");
    assert!(render_plain(&tb.to_diag(sp), &sm).contains("required=--target cpu"));
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let dir = suite_dir();
    let cases = [
        (
            "t01_syntax_resolve_clean",
            "t01_syntax_resolve_clean.zed",
            "int:4",
        ),
        (
            "t02_types_refinements_totality",
            "t02_types_refinements_totality.zed",
            "int:4",
        ),
        (
            "t03_effects_ownership_taint",
            "t03_effects_ownership_taint.zed",
            "int:3",
        ),
        (
            "t04_fuel_cost_contracts",
            "t04_fuel_cost_contracts.zed",
            "int:3",
        ),
        (
            "t05_diag_span_order_model",
            "t05_diag_span_order_model.zed",
            "int:3",
        ),
        (
            "t06_pmu_scaling_kernels",
            "t06_pmu_scaling_kernels.zed",
            "int:1",
        ),
    ];
    for (label, file, want) in cases {
        let src = fs::read_to_string(dir.join(file))?;
        audit_source_4way_and_stripped_elf(label, &src, want)?;
    }
    Ok(())
}

#[test]
fn pmu_scaling_diags_recovery_and_exec() -> TestRes {
    let rec_rep = check_scaling_allocating(
        "port_err_diag_multi_error_recovery",
        32,
        3,
        build_multi_error_source,
        |src| {
            let cfg = CompileConfig {
                use_prelude: false,
                ..CompileConfig::default()
            };
            if let Ok(unit) = compile_source_with_mode("rec.zed", src, cfg, SyntaxMode::DotAssign) {
                keep(&unit.render_diagnostics(DiagFormat::Plain).len());
            }
        },
    )?;
    assert_scaling(
        &rec_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let batch_rep = check_scaling_allocating(
        "port_err_diag_render_plain_json_fixplan",
        128,
        5,
        build_diag_batch,
        |(sm, diags)| {
            let p = render_plain_batch(diags, sm).len();
            let j = render_json_batch(diags, sm).len();
            let fp = DiagnosticFixPlan::from_diagnostics(diags, RepairSafety::ApiChanging)
                .render_plain(sm)
                .len();
            keep(&(p + j + fp));
        },
    )?;
    assert_scaling(
        &batch_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let src = fs::read_to_string(suite_dir().join("t06_pmu_scaling_kernels.zed"))?;
    let (unit, jit) = compile_jit_source("t06_pmu_scaling_kernels", &src)?;
    let kernels = [
        (
            "bench_zero_o1_safety_classify",
            "port_err_diag_exec_o1_safety_classify",
            1024,
            5,
            BytesExpectation::ExpectZero,
            1.5,
            1.0,
        ),
        (
            "bench_zero_on_diag_scan",
            "port_err_diag_exec_on_diag_scan",
            1024,
            5,
            BytesExpectation::ExpectZero,
            PREFERRED_RATIO,
            1.0,
        ),
        (
            "bench_alloc_on_diag_batch",
            "port_err_diag_exec_alloc_diag_batch",
            256,
            5,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            9.5,
        ),
    ];
    for spec in kernels {
        run_jit_pmu_kernel(&unit, &jit, spec)?;
    }
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "port_err_diag_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling_allocating(
        "port_err_diag_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "port_err_diag_neg_ctrl_missing_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            keep(&acc);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        zero_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
