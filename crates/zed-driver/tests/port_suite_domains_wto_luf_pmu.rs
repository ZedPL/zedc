//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/domains_wto_luf/**`):
//! - Hygiene (`ZERO_BYTE=0`, `OVER_500=0`, `OVER_110=0`, `STALE_FILTER=0`, zero host paths).
//! - `CanonFmt(DotAssign)` 0-drift & idempotence (`canon(canon(x)) == canon(x)`).
//! - Zero-warning `compile_workspace_file`, `run_tests_file_with_mode`, and `expect-reject:`.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `0` DWARF bytes, `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! - Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, discover_zed_files, inspect_elf64, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/domains_wto_luf")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_dom_wto_luf_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split("expect-reject:").nth(1))
        .map(str::trim)
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

fn check_line_hygiene(rel: &Path, text: &str) {
    let p = rel.display();
    assert!(!text.is_empty(), "ZERO_BYTE: {p}");
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {p}");
    for (idx, line) in lines.iter().enumerate() {
        let ln = idx + 1;
        assert!(line.chars().count() <= 110, "OVER_110: {p}:{ln}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {p}:{ln}");
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "legacy brand {p}:{ln}"
        );
        assert!(
            !line.contains(concat!("/", "home", "/")),
            "home path {p}:{ln}"
        );
    }
}

fn compile_jit_source(label: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn resolve_func_id(unit: &CompiledUnit, fn_name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(id, f)| (unit.interner.resolve(f.name) == Some(fn_name)).then_some(id))
        .ok_or_else(|| format!("missing residual function `{fn_name}`").into())
}

fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: Pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: Post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF mismatch");

    let (unit, jit) = compile_jit_source(label, src)?;
    let main_id = resolve_func_id(&unit, "main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_func_owned(main_id, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "{label}: leak/poison"
    );

    let elf_path = temp_elf_path(label);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{label}: ELF >= 1 MB"
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: nonzero DWARF");
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()), "{label}: RPATH");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_dom_wto_luf_4way] {label}: 4-way={want}, elf={} B, live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_dom_wto_luf_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {:?} failed for `{}`",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

type KernelTuple = (
    &'static str,
    &'static str,
    usize,
    usize,
    BytesExpectation,
    f64,
);

fn run_jit_pmu_kernel(unit: &CompiledUnit, jit: &JitModule, spec: KernelTuple) -> TestRes {
    let (fn_name, bench_name, small, large, bytes, max_bytes) = spec;
    let fid = resolve_func_id(unit, fn_name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let arg = OwnedWord::int(n as i64);
        let res = jit.call_func_owned(fid, ctx, &[&arg]);
        assert!(res.is_ok(), "{fn_name} failed: {res:?}");
        if let Ok(out) = res {
            let bits = out.payload_bits();
            assert!(ctx.heap.release(out).is_ok());
            keep(&bits);
        }
    };
    let rep = match bytes {
        BytesExpectation::ExpectZero => {
            check_scaling(bench_name, small, large, |n| n, |&n| run_once(n, &mut ctx))?
        }
        BytesExpectation::MustAllocate => check_scaling_fresh(
            bench_name,
            small,
            large,
            |n| {
                let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
                c.heap.set_assert_unique_poison(true);
                (c, n)
            },
            |(mut fresh_ctx, n)| {
                run_once(n, &mut fresh_ctx);
                assert_eq!(
                    (
                        fresh_ctx.heap.live_objects(),
                        fresh_ctx.heap.unique_poison_trips()
                    ),
                    (0, 0)
                );
            },
        )?,
    };
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_scaling(&rep, bytes, PREFERRED_RATIO, max_bytes);
    Ok(())
}

fn verify_positive_file(path: &Path, rel: &Path, text: &str) -> Result<usize, Box<dyn Error>> {
    let c1 = format_source_canonical_with_mode(FileId(0), text, SyntaxMode::DotAssign)?;
    assert_eq!(c1.formatted, text, "FMT_DRIFT: {}", rel.display());
    let c2 = format_source_canonical_with_mode(FileId(1), &c1.formatted, SyntaxMode::DotAssign)?;
    assert!(!c2.changed, "FMT_NON_IDEMPOTENT: {}", rel.display());
    assert_eq!(c2.formatted, c1.formatted);

    let cw = compile_workspace_file(
        path,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "{}:\n{}",
        rel.display(),
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let warns = cw
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    assert_eq!(warns, 0, "{}: warnings found", rel.display());
    assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
    let rep = run_tests_file_with_mode(path, &RunConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
    assert!(rep.passed >= 1, "{}: 0 passed", rel.display());
    Ok(rep.passed)
}

fn verify_reject_file(rel: &Path, text: &str) -> TestRes {
    let c1 = format_source_canonical_with_mode(FileId(0), text, SyntaxMode::DotAssign)?;
    assert_eq!(c1.formatted, text, "FMT_DRIFT: {}", rel.display());
    let want = extract_expect_reject(text)
        .ok_or_else(|| format!("{}: missing expect-reject", rel.display()))?;
    let unit = compile_source_with_mode(
        &rel.display().to_string(),
        text,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(unit.has_errors(), "{}: expected `{want}`", rel.display());
    let diag = unit.render_diagnostics(DiagFormat::Plain);
    assert!(
        diag.contains(&want),
        "{}: want `{want}`, got:\n{diag}",
        rel.display()
    );
    Ok(())
}

#[test]
fn port_suite_hygiene_fmt_tests_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let files = discover_zed_files(&suite_dir())?;
    assert!(files.len() >= 15, "expected >= 15 .zed files");

    let (mut positive_count, mut reject_count, mut total_cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        check_line_hygiene(rel, &text);
        if path.components().any(|c| c.as_os_str() == "reject") {
            verify_reject_file(rel, &text)?;
            reject_count += 1;
        } else {
            total_cases += verify_positive_file(path, rel, &text)?;
            positive_count += 1;
        }
    }
    assert_eq!((positive_count, reject_count), (5, 10));
    assert!(total_cases >= 50, "expected >= 50 cases, got {total_cases}");
    eprintln!(
        "[port_dom_wto_luf_hygiene] {positive_count} positive ({total_cases} cases) + {reject_count} reject"
    );
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let dir = suite_dir();
    let cases = [
        (
            "t01_labeled_uf_offsets",
            "t01_labeled_uf_offsets.zed",
            "int:5",
        ),
        (
            "t02_bourdoncle_wto_loops",
            "t02_bourdoncle_wto_loops.zed",
            "int:5",
        ),
        (
            "t03_octagon_diff_congruence",
            "t03_octagon_diff_congruence.zed",
            "int:4",
        ),
        (
            "t04_bitrange_interval_transfers",
            "t04_bitrange_interval_transfers.zed",
            "int:4",
        ),
        (
            "t05_pmu_scaling_kernels",
            "t05_pmu_scaling_kernels.zed",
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
fn pmu_scaling_compile_and_exec_domains_wto_luf() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_dom_wto_luf_compile",
        8,
        64,
        |n| {
            let mut src = String::from("type Odd = (x: int where x mod 2 == 1);\n");
            for i in 1..=n {
                src.push_str(&format!(
                    "@ensure(a + 3 >= 3)\nf{i}(a: int[0..=50], b: int[1..=7]) -> int[0..=255] {{ m = bitAnd(a + b, 15); bitOr(shl(m, 4), shr(a, 2)) }}\n"
                ));
            }
            src
        },
        |src| {
            let unit = compile_source_with_mode(
                "pmu_dom_compile_gen.zed",
                src,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            );
            assert!(unit.is_ok(), "compile failed: {unit:?}");
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                keep(&u.metrics().max_check_executions);
            }
        },
    )?;
    assert_scaling(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let src = fs::read_to_string(suite_dir().join("t05_pmu_scaling_kernels.zed"))?;
    let (unit, jit) = compile_jit_source("t05_pmu_scaling_kernels", &src)?;
    let kernels = [
        (
            "bench_zero_luf_offset_chain",
            "port_exec_zero_luf_offset_chain",
            512,
            4096,
            BytesExpectation::ExpectZero,
            1.0,
        ),
        (
            "bench_zero_wto_bitrange_loop",
            "port_exec_zero_wto_bitrange_loop",
            512,
            4096,
            BytesExpectation::ExpectZero,
            1.0,
        ),
        (
            "bench_alloc_luf_table",
            "port_exec_alloc_luf_table",
            256,
            2048,
            BytesExpectation::MustAllocate,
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
        "port_dom_wto_luf_neg_ctrl_quadratic",
        64,
        512,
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
        "port_dom_wto_luf_neg_ctrl_unexpected_alloc",
        128,
        1024,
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
        "port_dom_wto_luf_neg_ctrl_expected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            keep(&acc);
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
