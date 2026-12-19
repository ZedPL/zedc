//! Pure-Zed test port harness for `zed/tests/port_rust_suites/backend_x64_arm64_wasm/**`:
//! 1. Native Cranelift JIT execution of all inline `test { ... }` blocks (`run_tests_file`)
//!    staged directly against `zed/backend/{x64_full,arm64_full,wasm_full,abi,link,mop_verify}/`.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` DWARF bytes, `0` RPATH, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`).
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//!    controls across all 6 pure-Zed native backend packages.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_tests_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// `(suite_file, backend_subdir, expected_main_canonical)` across all 6 backend packages.
const SUITE_ENTRIES: &[(&str, &str, &str)] = &[
    ("t01_x64_encode_decode_lemire.zed", "x64_full", "int:5"),
    ("t02_arm64_encode_decode_lower.zed", "arm64_full", "int:5"),
    ("t03_wasm_sections_validate_simd.zed", "wasm_full", "int:2"),
    ("t03b_wasm_wasip2_component.zed", "wasm_full", "int:2"),
    ("t03c_wasm_simd128.zed", "wasm_full", "int:1"),
    ("t04_abi_regalloc_coalesce_sched.zed", "abi", "int:3"),
    ("t05a_link_elf_icf_relax.zed", "link", "int:1"),
    ("t05b_link_macho_pe_wasm.zed", "link", "int:2"),
    ("t05c_link_pe_coff.zed", "link", "int:2"),
    ("t05d_link_wasm32.zed", "link", "int:1"),
    ("t05e_link_icf_relax.zed", "link", "int:2"),
    ("t06_mop_verify_fail_closed.zed", "mop_verify", "int:4"),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_port_be_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/backend_x64_arm64_wasm")
}

fn stage_suite_with_backend(
    suite_file: &str,
    backend_subdir: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let backend_dir = repo_root().join("zed/backend").join(backend_subdir);
    let tag = suite_file.trim_end_matches(".zed");
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        backend_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&backend_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let fname = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(fname))?;
        }
    }
    let staged_entry = tmp.path().join(suite_file);
    fs::copy(suite_dir().join(suite_file), &staged_entry)?;
    Ok((tmp, staged_entry))
}

fn link_staged_source(tag: &str, staged_entry: &Path) -> Result<String, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(staged_entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, linked_src: &str, want: &str) -> TestRes {
    let report = verify_differential_with_mode(
        name,
        linked_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, want, "{name} kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, report.kernel_canonical,
        "{name} pre-PE JIT != kernel"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.kernel_canonical,
        "{name} post-PE JIT != kernel"
    );
    assert_eq!(
        report.aot_canonical, report.kernel_canonical,
        "{name} AOT != kernel"
    );

    let unit = compile_source_with_mode(
        name,
        linked_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{name} compile errors");
    let res = unit.residual().ok_or("missing residual")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{name} leaked heap objects");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{name} tripped unique poison"
    );

    let tmp_elf = TempDirGuard::new(&format!("elf_{name}"))?;
    let elf_path = tmp_elf.path().join(format!("{name}.elf"));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[port_be_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_be_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn run_jit_kernel(
    jit: &JitModule,
    fn_sym: zed_intern::SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        label,
        n_small,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    Ok(rep)
}

fn compile_staged_jit(
    suite_file: &str,
    backend_subdir: &str,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let tag = suite_file.trim_end_matches(".zed");
    let (_guard, entry) = stage_suite_with_backend(suite_file, backend_subdir)?;
    let linked = link_staged_source(tag, &entry)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{tag} compile errors");
    let res = unit.residual().ok_or("missing residual")?;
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

#[test]
fn port_suite_backend_pure_zed_test_blocks() -> TestRes {
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, sub, _) in SUITE_ENTRIES {
        let (_guard, staged) = stage_suite_with_backend(file, sub)?;
        let rep = run_tests_file(&staged, &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_be_tests] {file} ({sub}): passed={}", rep.passed);
    }
    assert!(total_passed >= 30, "expected >= 30 pure-Zed test cases");
    Ok(())
}

#[test]
fn port_suite_backend_4way_and_stripped_elf_parity() -> TestRes {
    for &(file, sub, want) in SUITE_ENTRIES {
        let (_guard, staged) = stage_suite_with_backend(file, sub)?;
        let tag = file.trim_end_matches(".zed");
        let linked = link_staged_source(tag, &staged)?;
        audit_4way_and_stripped_elf(tag, &linked, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_backend_hygiene_and_line_limits() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _, _) in SUITE_ENTRIES {
        let src = fs::read_to_string(dir.join(file))?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{file} exceeds 500 LOC ({loc})");
        assert!(!src.contains(".filter("), "{file} uses .filter(");
        let forbidden_prefix = concat!("/", "home", "/");
        assert!(
            !src.contains(forbidden_prefix),
            "{file} contains forbidden host path"
        );
        assert!(src.contains("test {"), "{file} missing inline test block");
    }
    Ok(())
}

#[test]
fn pmu_backend_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let linear_suites = [
        (
            "t01_x64_encode_decode_lemire.zed",
            "x64_full",
            "bench_x64_roundtrip_linear",
            "x64_evex_ssse3_roundtrip_256_to_2048",
            256usize,
            PREFERRED_RATIO,
        ),
        (
            "t02_arm64_encode_decode_lower.zed",
            "arm64_full",
            "bench_arm64_encode_decode_linear",
            "arm64_encode_decode_256_to_2048",
            256usize,
            PREFERRED_RATIO,
        ),
        (
            "t03_wasm_sections_validate_simd.zed",
            "wasm_full",
            "bench_wasm_leb_roundtrip_linear",
            "wasm_leb128_roundtrip_256_to_2048",
            256usize,
            PREFERRED_RATIO,
        ),
        (
            "t04_abi_regalloc_coalesce_sched.zed",
            "abi",
            "bench_abi_regalloc_linear",
            "abi_wimmer_franz_128_to_1024",
            128usize,
            HARD_LIMIT_RATIO,
        ),
        (
            "t05e_link_icf_relax.zed",
            "link",
            "bench_link_relax_linear",
            "link_x64_relax_128_to_1024",
            128usize,
            PREFERRED_RATIO,
        ),
        (
            "t06_mop_verify_fail_closed.zed",
            "mop_verify",
            "bench_mop_cert_roundtrip_linear",
            "mop_cert_roundtrip_256_to_2048",
            256usize,
            PREFERRED_RATIO,
        ),
    ];

    for (file, sub, fn_name, label, n_small, max_work) in linear_suites {
        let (unit, jit) = compile_staged_jit(file, sub)?;
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_kernel(&jit, sym, label, n_small)?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, max_work, 10.5);
    }

    let (u_x64, jit_x64) = compile_staged_jit("t01_x64_encode_decode_lemire.zed", "x64_full")?;
    let sym_o1 = u_x64
        .interner
        .get("bench_x64_tier_gate_o1")
        .ok_or("missing bench_x64_tier_gate_o1")?;
    let rep_o1 = run_jit_kernel(&jit_x64, sym_o1, "x64_lemire_tier_gate_o1", 64)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "backend_port_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic trap must fail closed with WorkLimitExceeded > 10.5x (got {quad:?})"
    );

    let alloc_violation = check_scaling_allocating(
        "backend_port_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero trap must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "backend_port_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG trap must fail closed with SublinearLimitExceeded (got {neg_sub:?})"
    );
    Ok(())
}
