//! Pure-Zed `zed-stage` S0 PE, BTA, `@decides`, spec-dedup & const-map test port harness
//! (`zed/tests/port_rust_suites/stage_pe_spec_dedup/**`):
//! - Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero host paths, `CanonFmt(DotAssign)`
//!   0-drift), `compile_workspace_file` (0 warnings, `max_check_executions == 1`),
//!   `run_tests_file_with_mode`, and `expect-reject:` negative diagnostic checks.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs), exact `FuelLimits` via `compile_with_fuel`,
//!   poisoned-heap uniqueness oracle (`unique_poison_trips() == 0`, `live_objects() == 0`), and
//!   real `zed-stage` telemetry (spec-dedup, `@decides` wiring, const-map ZIR folding, `@cryptosafe`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) via `residual_module.funcs`
//!   + `call_func_owned` + fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "port_suite_stage_pe_spec_dedup/helpers.rs"]
mod helpers;

use std::cell::RefCell;
use std::fs;

use helpers::{
    TestRes, assert_pmu, audit_four_way_elf_and_poison, call_fid_i64, compile_bench_jit,
    count_fn_map_prims, extract_expect_reject, is_reject_path, repo_root, resolve_residual_func,
    run_pmu_negative_controls, suite_dir, verify_file_hygiene,
};
use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, RunConfig, compile_source_with_mode,
    compile_workspace_file, discover_zed_files, run_tests_file_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const POSITIVE_PARITY_CASES: &[(&str, &str)] = &[
    ("s0_pe_bta_dce_test.zed", "int:466"),
    ("spec_dedup_determinism_test.zed", "int:614"),
    ("decides_theories_test.zed", "int:96"),
    ("const_map_fold_test.zed", "int:446"),
    ("cryptosafe_fuel_isolation_test.zed", "int:1286"),
    ("stage_pe_pmu_bench.zed", "int:1003"),
];

#[test]
fn test_01_hygiene_canon_fmt_zedc_test_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let manifest = fs::read_to_string(suite_dir().join("zed.manifest"))?;
    assert!(manifest.contains("version ="), "invalid zed.manifest");

    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(
        all_files.len(),
        14,
        "expected 6 positive + 8 reject .zed files"
    );

    let (mut pos, mut rej, mut total_cases) = (0usize, 0usize, 0usize);
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        if is_reject_path(path) {
            let expected = extract_expect_reject(&fs::read_to_string(path)?)
                .ok_or_else(|| format!("missing expect-reject in {}", path.display()))?;
            assert!(cw.has_errors(), "{}: expected `{expected}`", path.display());
            let codes: Vec<&str> = cw
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.as_str())
                .collect();
            assert!(
                codes.contains(&expected.as_str()),
                "{}: expected `{expected}`, got {codes:?}",
                path.display()
            );
            rej += 1;
        } else {
            assert!(
                !cw.has_errors(),
                "{}: {}",
                path.display(),
                cw.render_diagnostics(DiagFormat::Plain)
            );
            let warns = cw
                .diagnostics
                .as_slice()
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .count();
            assert_eq!(warns, 0, "{}: unexpected warnings", path.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let report = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
            assert_eq!(report.failed, 0, "{}: {:?}", path.display(), report.cases);
            assert!(report.passed >= 1, "{}: no test cases", path.display());
            total_cases += report.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (POSITIVE_PARITY_CASES.len(), 8));
    assert!(
        total_cases >= 120,
        "expected >= 120 test cases, got {total_cases}"
    );
    eprintln!("[port-stage-pe-hygiene] pos={pos}, rej={rej}, cases={total_cases}, drift=0");
    Ok(())
}

#[test]
fn test_02_four_way_parity_stage_telemetry_and_under_1mb_elf() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in POSITIVE_PARITY_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        let unit = audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
        if file == "spec_dedup_determinism_test.zed" {
            let d1 = &unit.staged.spec_dedup;
            assert!(
                d1.duplicates_eliminated >= 1,
                "expected spec-dedup duplicates eliminated >= 1, got {}",
                d1.duplicates_eliminated
            );
            let unit2 =
                compile_source_with_mode("dedup_det_2", &src, CompileConfig::default(), DotAssign)?;
            let d2 = &unit2.staged.spec_dedup;
            assert_eq!(d1.duplicates_eliminated, d2.duplicates_eliminated);
            assert_eq!(d1.clones_before, d2.clones_before);
            assert_eq!(d1.shared_after, d2.shared_after);
        }
        if file == "decides_theories_test.zed" {
            let dec = unit
                .staged
                .staging
                .decides
                .as_deref()
                .ok_or("missing DecidesWireSummary")?;
            assert_eq!(dec.registered_normalizers.len(), 4);
            assert!(!dec.sealed_chains.is_empty());
        }
        if file == "const_map_fold_test.zed" {
            let mut interner = unit.interner.clone();
            let mut cache = zed_stage::MixResidualCache::default();
            let mixed = zed_stage::mix_staged_unit(
                &unit.staged,
                &mut interner,
                zed_stage::MixConfig::default(),
                &mut cache,
            )?
            .ok_or("missing mixed residual ZIR")?;
            let mm = &mixed.residual.residual_module;
            let find_fn = |nm: &str| {
                mm.funcs
                    .iter_enumerated()
                    .find(|(_, f)| interner.resolve(f.name) == Some(nm))
                    .map(|(fid, _)| fid)
                    .ok_or_else(|| format!("missing mixed function `{nm}`"))
            };
            assert_eq!(count_fn_map_prims(mm, find_fn("fold_full_pipeline")?), 0);
            assert_eq!(count_fn_map_prims(mm, find_fn("fold_all_scalar_keys")?), 0);
        }
        if file == "cryptosafe_fuel_isolation_test.zed" {
            for e in unit.staged.spec_dedup.table.shared_entries() {
                if let Some(fid) = unit.staged.spec_dedup.zir_func(e.id)
                    && let Some(res) = unit.residual()
                    && let Some(f) = res.residual_module.funcs.get(fid)
                    && let Some(nm) = unit.interner.resolve(f.name)
                    && nm.starts_with("cs_")
                {
                    assert!(
                        e.surviving_params.contains(&0),
                        "secret param 0 pruned in {nm}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_bench_jit()?;
    let f_o1 = resolve_residual_func(&unit, "bench_o1_const_map_lut")?;
    let f_pe = resolve_residual_func(&unit, "bench_linear_zero_alloc_pe_loop")?;
    let f_cs = resolve_residual_func(&unit, "bench_linear_zero_alloc_cryptosafe")?;
    let f_arr = resolve_residual_func(&unit, "bench_linear_alloc_spec_array")?;

    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);

    let rep_o1 = check_scaling(
        "port_stage_o1_const_map_lut",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_fid_i64(&jit, f_o1, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);

    let rep_pe = check_scaling(
        "port_stage_linear_zero_alloc_pe_loop",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_fid_i64(&jit, f_pe, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_pe, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);

    let rep_cs = check_scaling(
        "port_stage_linear_zero_alloc_cryptosafe",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_fid_i64(&jit, f_cs, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_cs, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(rt_cell.borrow().heap.live_objects(), 0);
    assert_eq!(rt_cell.borrow().heap.unique_poison_trips(), 0);

    let rep_arr = check_scaling_fresh(
        "port_stage_linear_alloc_spec_array",
        256,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (rt, OwnedWord::int(n as i64))
        },
        |(mut rt, arg)| {
            let v = call_fid_i64(&jit, f_arr, &mut rt, &arg);
            debug_assert_eq!(rt.heap.live_objects(), 0);
            debug_assert_eq!(rt.heap.unique_poison_trips(), 0);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep_arr,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    let rep_compile = check_scaling_allocating(
        "port_stage_compile_spec_dedup",
        8,
        64,
        |n| {
            let mut s = String::from("h(k: int, x: int) -> int = k * x + 1;\n");
            for i in 0..n {
                s.push_str(&format!("c{i}(x: int) -> int = h(3, x);\n"));
            }
            s.push_str("main() -> int = c0(5);\n");
            s
        },
        |src| {
            let u = compile_source_with_mode(
                "dedup_scale.zed",
                src,
                CompileConfig::default(),
                DotAssign,
            );
            assert!(u.is_ok(), "compile failed: {u:?}");
            if let Ok(unit) = u {
                assert!(!unit.has_errors());
                keep(&unit.staged.spec_dedup.duplicates_eliminated);
            }
        },
    )?;
    assert_pmu(
        &rep_compile,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    run_pmu_negative_controls(&rep_pe)
}
