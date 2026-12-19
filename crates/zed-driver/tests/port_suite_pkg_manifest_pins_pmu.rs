//! Pure-Zed test port harness for `zed/tests/port_rust_suites/pkg_manifest_pins/**`:
//! 1. Native Cranelift JIT execution of all inline `test { ... }` blocks (`run_tests_file`).
//! 2. Direct Rust oracle agreement against `zed_resolve` (`parse_manifest`, `Capability`,
//!    `PinFile`, `hash_package_byte_entries`, `canonical_import_cycles`) and `zed_driver`
//!    (`derive_manifest_runtime_policy`).
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! 4. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//!    controls for pin parsing, Tarjan chain traversal, grant lattice checks, and `O(1)` cap checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, derive_manifest_runtime_policy, inspect_elf64,
    run_tests_file, verify_differential_with_mode,
};
use zed_intern::StringInterner;
use zed_resolve::{
    ByteEntryKind, Capability, ImportSpec, ImportTarget, MANIFEST_KEYS, PackageByteEntry, PinFile,
    PinKind, UnitGraph, canonical_import_cycles, hash_package_byte_entries, parse_manifest,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{FileId, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_FILES: &[(&str, &str)] = &[
    ("t01_manifest_keys_and_caps.zed", "int:5"),
    ("t02_pins_lockfile_and_hash.zed", "int:4"),
    ("t03_capability_grants_and_lattice.zed", "int:5"),
    ("t04_tarjan_cycle_diagnostics.zed", "int:3"),
    ("t05_pkg_manifest_pins_scaling_kernels.zed", "int:4"),
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/port_rust_suites/pkg_manifest_pins")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_pkg_mp_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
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

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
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

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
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
        "[port_pkg_mp_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_pkg_mp_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

#[test]
fn port_suite_pkg_manifest_pins_pure_zed_test_blocks() -> TestRes {
    let dir = suite_dir();
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, _) in SUITE_FILES {
        let path = dir.join(file);
        let rep = run_tests_file(&path, &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_pkg_mp_tests] {file}: passed={}", rep.passed);
    }
    assert!(
        total_passed >= 70,
        "expected >= 70 pure-Zed test cases, got {total_passed}"
    );
    Ok(())
}

#[test]
fn port_suite_pkg_manifest_pins_rust_oracle_agreement() -> TestRes {
    assert_eq!(MANIFEST_KEYS.len(), 7);
    let alias_cases = [
        ("clock", "port(Clock)"),
        ("rand", "port(Random)"),
        ("proc", "port(Process)"),
        ("net", "port(Socket)"),
        ("fs", "port(Files)"),
        ("pmu", "port(Pmu)"),
        ("bench", "port(Pmu)"),
        ("stdio", "stdio"),
        ("foreign(sqlite)", "foreign(sqlite)"),
        ("store(postgres)", "store(postgres)"),
        ("port(MainArgs)", "port(MainArgs)"),
    ];
    for (raw, want) in alias_cases {
        let cap = Capability::parse(raw)?;
        assert_eq!(cap.canonical().to_string(), want);
    }
    assert!(Capability::parse("").is_err());
    assert!(Capability::parse("port()").is_err());
    assert!(Capability::parse("foreign(bad-lib)").is_err());

    let manifest_src = concat!(
        "version = \"0.1.0\";\n",
        "compiler = \"0.1.0\";\n",
        "grants = \"vendor.geo: fs, clock;\";\n",
        "options = \"fast, max_steps_50000, max_wall_ms_250, max_heap_bytes_65536, max_stack_depth_64\";\n",
    );
    let manifest = parse_manifest(FileId(1), manifest_src).map_err(|e| format!("{e:?}"))?;
    assert!(
        manifest
            .granted_for_unit(&["vendor".into(), "geo".into(), "shapes".into()])
            .contains(&Capability::Named("fs".into()))
    );
    assert!(
        manifest
            .granted_for_unit(&["vendor".into(), "geo2".into()])
            .is_empty()
    );
    let policy = derive_manifest_runtime_policy(
        &manifest,
        &[vec!["vendor".into(), "geo".into()]],
        &suite_dir(),
    );
    assert!(policy.from_manifest);
    assert!(policy.port_caps.clock);
    assert_eq!(policy.main_limits.max_steps, Some(50_000));
    assert_eq!(policy.main_limits.max_wall_ns, Some(250_000_000));
    assert_eq!(policy.main_limits.max_heap_bytes, Some(65_536));
    assert_eq!(policy.main_limits.max_stack_depth, Some(64));
    assert!(parse_manifest(FileId(2), "bogus = \"1\";\n").is_err());

    let h1 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let h2 = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    let h3 = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";
    let pins_txt =
        format!("unit {h1} vendor.geo\nbytes {h2} vendor\nfuture-kind {h3} custom.key\n");
    let mut pf = PinFile::parse(FileId(3), &pins_txt).map_err(|e| format!("{e:?}"))?;
    pf.sort_canonical();
    assert_eq!(pf.entries.len(), 3);
    assert_eq!(pf.entries[0].kind, PinKind::Bytes);
    assert_eq!(pf.entries[1].kind, PinKind::Unknown("future-kind".into()));
    assert_eq!(pf.entries[2].kind, PinKind::Unit);
    assert!(PinFile::parse(FileId(4), &format!("unit {h1} math\nunit {h2} math\n")).is_err());
    assert!(PinFile::parse(FileId(5), &format!("unit {h1} math\n\n")).is_err());
    assert!(PinFile::parse(FileId(6), &format!("unit {} math\n", h1.to_uppercase())).is_err());

    let ea = PackageByteEntry {
        rel_path: "a.zed".into(),
        kind: ByteEntryKind::File,
        content: b"x = 1;".to_vec(),
    };
    let eb = PackageByteEntry {
        rel_path: "b.zed".into(),
        kind: ByteEntryKind::File,
        content: b"y = 2;".to_vec(),
    };
    let eb_tamper = PackageByteEntry {
        rel_path: "b.zed".into(),
        kind: ByteEntryKind::File,
        content: b"y = 3;".to_vec(),
    };
    assert_eq!(
        hash_package_byte_entries(&[ea.clone(), eb.clone()]),
        hash_package_byte_entries(&[eb, ea.clone()])
    );
    assert_ne!(
        hash_package_byte_entries(&[ea.clone(), eb_tamper]),
        hash_package_byte_entries(&[ea])
    );

    let mut it = StringInterner::new();
    let p_primed = vec![it.intern("a'"), it.intern("b")];
    let p_plain = vec![it.intern("a"), it.intern("c")];
    let mut g = UnitGraph::new();
    let u0 = g.add_unit(p_primed.clone());
    let u1 = g.add_unit(p_plain.clone());
    g.add_import(
        u0,
        ImportSpec {
            path: p_plain,
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
    );
    g.add_import(
        u1,
        ImportSpec {
            path: p_primed,
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
    );
    let reps = canonical_import_cycles(&g, &it);
    assert_eq!(reps.len(), 1);
    assert_eq!(reps[0].format_chain(&it), "a.c -> a'.b -> a.c");
    Ok(())
}

#[test]
fn port_suite_pkg_manifest_pins_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let tag = file.trim_end_matches(".zed");
        audit_4way_and_stripped_elf(tag, &src, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_pkg_manifest_pins_hygiene_and_line_limits() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _) in SUITE_FILES {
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
fn pmu_pkg_manifest_pins_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join("t05_pkg_manifest_pins_scaling_kernels.zed"))?;
    let unit = compile_source_with_mode(
        "t05_pkg_manifest_pins_scaling_kernels",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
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

    let alloc_linear_cases = [
        (
            "bench_alloc_pins_parse_linear",
            "pkg_pins_parse_256_to_2048",
            256,
        ),
        (
            "bench_alloc_tarjan_chain_linear",
            "pkg_tarjan_chain_256_to_2048",
            256,
        ),
    ];
    for (fn_name, label, n_small) in alloc_linear_cases {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_kernel(&jit, sym, label, n_small)?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    }

    let sym_zero_lin = unit
        .interner
        .get("bench_zero_grant_lattice_linear")
        .ok_or("missing bench_zero_grant_lattice_linear")?;
    let rep_zero_lin = run_jit_kernel(&jit, sym_zero_lin, "pkg_grant_lattice_256_to_2048", 256)?;
    assert_scaling(
        &rep_zero_lin,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.5,
    );

    let sym_o1 = unit
        .interner
        .get("bench_zero_cap_lookup_o1")
        .ok_or("missing bench_zero_cap_lookup_o1")?;
    let rep_o1 = run_jit_kernel(&jit, sym_o1, "pkg_cap_lookup_o1", 64)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "pkg_mp_neg_quadratic_trap",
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
        "pkg_mp_neg_expect_zero_trap",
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
        "pkg_mp_neg_sublinear_lcg_trap",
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
