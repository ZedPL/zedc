//! Pure-Zed selfhost backend test harness (`zed/tests/port_selfhost_backends/*.zed`):
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero host paths, `CanonFmt(DotAssign)`
//!    0-drift) and native JIT execution of all inline `test { ... }` blocks staged directly against
//!    `zed/backend/{x64_full,arm64_full,wasm_full,link,abi}/`.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` DWARF bytes, `0` RPATHs, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`) + fail-closed ELF security negative controls.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`, `small_n >= 64`) +
//!    fail-closed negative controls across all 5 pure-Zed selfhost backend packages.

#![forbid(unsafe_code)]

use std::cell::RefCell;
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
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, discover_zed_files,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_selfhost_backends";

/// `(suite_file, backend_subdir, expected_main_canonical)` across all 5 backend packages.
const SUITE_ENTRIES: &[(&str, &str, &str)] = &[
    ("sb01_x64_encode_decode_lemire.zed", "x64_full", "int:5"),
    ("sb02_x64_superopt_branch_relax.zed", "x64_full", "int:4"),
    (
        "sb03_arm64_encode_decode_bitmask.zed",
        "arm64_full",
        "int:4",
    ),
    ("sb04_arm64_superopt_ccmp_fuse.zed", "arm64_full", "int:3"),
    (
        "sb05_wasm_leb128_sections_validate.zed",
        "wasm_full",
        "int:3",
    ),
    ("sb06_wasm_superopt_simd128.zed", "wasm_full", "int:3"),
    ("sb07_link_elf64_macho64.zed", "link", "int:4"),
    ("sb08_link_pe_wasm_icf_relax.zed", "link", "int:2"),
    ("sb09_abi_specs_call_lower_seh.zed", "abi", "int:3"),
    ("sb10_abi_regalloc_coalesce_sched.zed", "abi", "int:4"),
    ("sb08b_link_icf_relax.zed", "link", "int:2"),
];

/// `(suite_idx, fn_name, small_n, max_work_ratio)` for linear allocating PMU scaling.
const LINEAR_PMU_SUITES: &[(usize, &str, usize, f64)] = &[
    (0, "bench_x64_roundtrip_linear", 256, PREFERRED_RATIO),
    (1, "bench_x64_branch_relax_linear", 128, PREFERRED_RATIO),
    (2, "bench_arm64_roundtrip_linear", 256, PREFERRED_RATIO),
    (3, "bench_arm64_ccmp_linear", 256, PREFERRED_RATIO),
    (4, "bench_wasm_leb_linear", 256, PREFERRED_RATIO),
    (5, "bench_wasm_simd_emit_linear", 256, PREFERRED_RATIO),
    (6, "bench_link_sha256_linear", 256, PREFERRED_RATIO),
    (10, "bench_link_a64_relax_linear", 128, PREFERRED_RATIO),
    (9, "bench_abi_regalloc_linear", 128, HARD_LIMIT_RATIO),
];

/// `(suite_idx, fn_name)` for `O(1)` zero-allocation PMU scaling.
const O1_PMU_SUITES: &[(usize, &str)] = &[
    (0, "bench_x64_tier_gate_o1"),
    (2, "bench_arm64_dit_probe_o1"),
    (8, "bench_abi_spec_o1"),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_port_sb_{tag}_{}_{seq}", std::process::id()));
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
    repo_root().join(SUITE_REL)
}

fn stage_suite_with_backend(
    suite_file: &str,
    backend_subdir: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let backend_dir = repo_root().join("zed/backend").join(backend_subdir);
    let tmp = TempDirGuard::new(suite_file.trim_end_matches(".zed"))?;
    fs::copy(
        backend_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&backend_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(
                &p,
                tmp.path().join(p.file_name().ok_or("missing file name")?),
            )?;
        }
    }
    let staged_entry = tmp.path().join(suite_file);
    fs::copy(suite_dir().join(suite_file), &staged_entry)?;
    Ok((tmp, staged_entry))
}

fn link_staged_source(tag: &str, staged_entry: &Path) -> Result<String, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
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

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty file: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    let forbidden_home = concat!("/", "home", "/");
    for (idx, line) in lines.iter().enumerate() {
        let loc = format!("{}:{}", rel.display(), idx + 1);
        assert!(line.chars().count() <= 110, "OVER_110: {loc}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {loc}");
        assert!(!line.contains(forbidden_home), "HOST_PATH: {loc}");
    }
    assert!(
        src.contains("test {"),
        "missing test block: {}",
        rel.display()
    );
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt error: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(())
}

fn audit_4way_elf_and_poison(
    name: &str,
    linked_src: &str,
    want: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let rep = verify_differential_with_mode(name, linked_src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{name} kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, want,
        "{name} pre-PE JIT != kernel"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{name} post-PE JIT != kernel"
    );
    assert_eq!(rep.aot_canonical, want, "{name} AOT != kernel");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(name, linked_src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "{name} compile errors");
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    for (stage, module, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            module,
            rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{name} ({stage}) canonical mismatch");
        assert_eq!(rt.heap.live_objects(), 0, "{name} ({stage}) leaked heap");
        assert_eq!(rt.heap.unique_poison_trips(), 0, "{name} ({stage}) poison");
    }

    let tmp_elf = TempDirGuard::new(&format!("elf_{name}"))?;
    let mut bcfg = BuildConfig::new(tmp_elf.path().join(format!("{name}.elf")));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{name} debug bytes != 0");
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port_sb_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(bytes)
}

fn verify_elf_security_negative_controls(stripped_bytes: &[u8]) {
    assert!(check_standalone_elf(stripped_bytes, COMPILER_SYMBOL_DENYLIST, Some(16)).is_err());
    assert!(
        check_standalone_elf(
            stripped_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(stripped_bytes.len() as u64),
        )
        .is_err()
    );
    assert!(check_standalone_elf(b"not-an-elf", COMPILER_SYMBOL_DENYLIST, None).is_err());
}

fn compile_staged_jit(
    suite_file: &str,
    backend_subdir: &str,
) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let tag = suite_file.trim_end_matches(".zed");
    let (_guard, entry) = stage_suite_with_backend(suite_file, backend_subdir)?;
    let linked = link_staged_source(tag, &entry)?;
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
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

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_sb_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

fn run_jit_alloc_kernel(
    jit: &JitModule,
    fn_sym: SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        label,
        n_small,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (ctx, OwnedWord::int(n as i64))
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

fn run_jit_zero_alloc_o1_kernel(
    jit: &JitModule,
    fn_sym: SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);
    let rep = check_scaling(
        label,
        n_small,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut rt = rt_cell.borrow_mut();
            let mut ans = 0_i64;
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut rt, &[arg]) {
                ans = out
                    .as_ref(&rt.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                let _ = rt.heap.release(out);
            }
            black_box(ans)
        },
    )?;
    assert_eq!(rt_cell.borrow().heap.live_objects(), 0);
    assert_eq!(rt_cell.borrow().heap.unique_poison_trips(), 0);
    Ok(rep)
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "selfhost_be_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_v = check_scaling_allocating(
        "selfhost_be_neg_expect_zero_trap",
        64,
        3,
        |n| n,
        |&n| keep(&vec![1_u64; n].len()),
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "selfhost_be_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_tests() -> TestRes {
    let root = repo_root();
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let discovered = discover_zed_files(&dir)?;
    assert_eq!(discovered.len(), SUITE_ENTRIES.len());
    for path in &discovered {
        verify_file_hygiene(&root, path)?;
    }
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, sub, _) in SUITE_ENTRIES {
        let (_guard, staged) = stage_suite_with_backend(file, sub)?;
        let rep = run_tests_file_with_mode(&staged, &cfg, DotAssign)?;
        assert_eq!(rep.failed, 0, "{file} failed: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_sb_tests] {file} ({sub}): passed={}", rep.passed);
    }
    assert!(total_passed >= 35, "expected >= 35 pure-Zed test cases");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    for &(file, sub, want) in SUITE_ENTRIES {
        let (_guard, staged) = stage_suite_with_backend(file, sub)?;
        let tag = file.trim_end_matches(".zed");
        let linked = link_staged_source(tag, &staged)?;
        let bytes = audit_4way_elf_and_poison(tag, &linked, want)?;
        if file == "sb01_x64_encode_decode_lemire.zed" {
            verify_elf_security_negative_controls(&bytes);
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    for &(idx, fn_name, n_small, max_work) in LINEAR_PMU_SUITES {
        let (file, sub, _) = SUITE_ENTRIES[idx];
        let (unit, jit) = compile_staged_jit(file, sub)?;
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let label = format!("sb_{fn_name}_{n_small}_to_{}", n_small * 8);
        let rep = run_jit_alloc_kernel(&jit, sym, &label, n_small)?;
        assert_scaling(
            &rep,
            BytesExpectation::MustAllocate,
            max_work,
            HARD_LIMIT_RATIO,
        );
    }
    for &(idx, fn_name) in O1_PMU_SUITES {
        let (file, sub, _) = SUITE_ENTRIES[idx];
        let (unit, jit) = compile_staged_jit(file, sub)?;
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_zero_alloc_o1_kernel(&jit, sym, fn_name, 64)?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    }
    verify_negative_controls()
}
