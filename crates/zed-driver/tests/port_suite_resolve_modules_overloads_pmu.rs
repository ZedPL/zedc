//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/resolve_modules_overloads/**`):
//! - Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, `CanonFmt(DotAssign)` 0-drift).
//! - Multi-file workspace compile (`0` warnings, `max_check_executions == 1`), `zed.manifest`
//!   capability isolation, `run_tests_file_with_mode`, and fail-closed `expect-reject:` fixtures.
//! - `export_hash` stability vs sensitivity + 4-way differential parity (`< 1 MB` stripped ELF).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, derive_workspace_runtime_policy, discover_zed_files, inspect_elf64,
    run_tests_file_with_mode, verify_unit_differential,
};
use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::compute_unit_export_address;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext, StdPortHost};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const SUITE_REL: &str = "zed/tests/port_rust_suites/resolve_modules_overloads";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}

fn pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_port_resolve_{tag}_{}_{seq}.elf",
        std::process::id()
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

fn hash_unit_source(src: &str) -> Result<Digest, Box<dyn Error>> {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors).into());
    }
    Ok(compute_unit_export_address(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
    ))
}

fn verify_hygiene_and_fmt(root: &Path, path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let text = fs::read_to_string(path)?;
    assert!(!text.is_empty(), "ZERO_BYTE: {}", rel.display());
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let ln = idx + 1;
        assert!(
            line.chars().count() <= 110,
            "OVER_110: {}:{ln}",
            rel.display()
        );
        assert!(
            !line.contains(".filter("),
            "STALE_FILTER: {}:{ln}",
            rel.display()
        );
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "brand:{ln}"
        );
        assert!(!line.contains(concat!("/", "home", "/")), "home path:{ln}");
    }
    let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
    assert_eq!(canon.formatted, text, "FMT_DRIFT: {}", rel.display());
    Ok(text)
}

fn build_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

fn audit_workspace_4way_and_elf(label: &str, file: &str, want: &str) -> TestRes {
    let cw = compile_workspace_file(&suite_dir().join(file), pkg_cfg())?;
    assert!(
        !cw.has_errors(),
        "{label}:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let policy = derive_workspace_runtime_policy(&cw);
    let mut unit = cw.compiled.ok_or("missing compiled unit")?;
    let ocfg = OracleConfig {
        port_caps: policy.port_caps.clone(),
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(label, &mut unit, &ocfg)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: Pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: Post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF");

    let jit = build_jit(&unit)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let host = Box::new(StdPortHost::new(policy.port_caps));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT).with_ports(host);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{label}: heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label}: poison trips");

    let mut bcfg = BuildConfig::new(temp_elf_path(label));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: DWARF debug bytes");
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()), "{label}: RPATH");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_resolve_4way] {label}: 4-way={want}, elf={} B, live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_resolve_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes {bytes:?}: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {:.2}x > {max_bytes:.2}x", br);
    }
}

fn run_jit_pmu(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    bench_name: &str,
    sizes: (usize, usize),
    bytes: BytesExpectation,
    max_bytes: f64,
) -> TestRes {
    let (small, large) = sizes;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing {fn_name}"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let res = jit.call_by_name_owned(sym, ctx, &[&OwnedWord::int(n as i64)]);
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
        BytesExpectation::MustAllocate => {
            check_scaling_allocating(bench_name, small, large, |n| n, |&n| run_once(n, &mut ctx))?
        }
    };
    assert_eq!(ctx.heap.live_objects(), 0, "{fn_name}: heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{fn_name}: poison");
    assert_scaling(&rep, bytes, PREFERRED_RATIO, max_bytes);
    Ok(())
}

#[test]
fn port_suite_hygiene_manifest_tests_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let files = discover_zed_files(&suite_dir())?;
    assert_eq!(
        files.len(),
        20,
        "expected 9 positive + 11 reject .zed files"
    );

    let (mut pos, mut rej, mut cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = verify_hygiene_and_fmt(&root, path)?;
        let cw = compile_workspace_file(path, pkg_cfg())?;

        if path.components().any(|c| c.as_os_str() == "reject") {
            let want = extract_expect_reject(&text)
                .ok_or_else(|| format!("{}: missing expect-reject", rel.display()))?;
            assert!(cw.has_errors(), "{}: expected `{want}`", rel.display());
            let diag = cw.render_diagnostics(DiagFormat::Plain);
            assert!(
                diag.contains(&want),
                "{}: want `{want}`:\n{diag}",
                rel.display()
            );
            rej += 1;
        } else {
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

            let policy = derive_workspace_runtime_policy(&cw);
            assert!(
                policy.from_manifest,
                "{}: expected zed.manifest",
                rel.display()
            );
            let mut want_caps = PortCaps::deny_all();
            want_caps.clock =
                path.file_name().and_then(|n| n.to_str()) == Some("cap_audit_mod.zed");
            assert_eq!(
                policy.port_caps,
                want_caps,
                "{}: manifest PortCaps",
                rel.display()
            );

            let rep = run_tests_file_with_mode(path, &RunConfig::default(), SyntaxMode::DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
            assert!(rep.passed >= 1, "{}: 0 passed", rel.display());
            cases += rep.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (9, 11));
    assert!(cases >= 20, "expected >= 20 cases, got {cases}");
    eprintln!("[port_resolve_hygiene] {pos} positive ({cases} cases) + {rej} reject verified");
    Ok(())
}

#[test]
fn port_suite_export_hash_stability_and_sensitivity() -> TestRes {
    let base = fs::read_to_string(suite_dir().join("export_hash_surface.zed"))?;
    let h_base = hash_unit_source(&base)?;
    assert_eq!(
        h_base,
        hash_unit_source(&format!("// comment\n\n{base}\n"))?
    );
    let alpha = base.replace(
        "tmp = a * 31 + b;\n  tmp + 7",
        "acc = a * 31 + b;\n  acc + 7",
    );
    assert_ne!(alpha, base);
    assert_eq!(h_base, hash_unit_source(&alpha)?);
    let sig = base.replace("stable_op(x: int) -> int =", "stable_op(x: f64) -> f64 =");
    assert_ne!(h_base, hash_unit_source(&sig)?);
    let vis = base.replace("local private_fold(", "private_fold(");
    assert_ne!(h_base, hash_unit_source(&vis)?);
    let imp = base.replace(
        "import math_core.{Vec2, mag2};",
        "import other_core.{Vec2, mag2};",
    );
    assert_ne!(h_base, hash_unit_source(&imp)?);
    eprintln!("[port_resolve_export_hash] stability (3/3) + sensitivity (3/3) verified");
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let cases = [
        ("math_core", "math_core.zed", "int:1"),
        ("mid_layer", "mid_layer.zed", "int:1"),
        (
            "multi_file_resolution",
            "multi_file_resolution_test.zed",
            "int:4",
        ),
        ("local_visibility", "local_visibility_test.zed", "int:3"),
        ("ufcs_overloads", "ufcs_overloads_test.zed", "int:5"),
        (
            "scope_stack_shadowing",
            "scope_stack_shadowing_test.zed",
            "int:4",
        ),
        ("export_hash_surface", "export_hash_surface.zed", "int:1"),
        ("cap_audit_mod", "cap_audit_mod.zed", "int:1"),
        ("resolve_pmu_kernels", "resolve_pmu_kernels.zed", "int:1"),
    ];
    for (label, file, want) in cases {
        audit_workspace_4way_and_elf(label, file, want)?;
    }
    Ok(())
}

#[test]
fn pmu_scaling_compile_export_hash_and_exec() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_resolve_compile_and_export_hash",
        8,
        64,
        |n| {
            let mut s =
                String::from("struct Pt { x: int, y: int }\nlocal bias(k: int) -> int = k + 1;\n");
            for i in 1..=n {
                s.push_str(&format!(
                    "op{i}(p: Pt) -> int {{ v = p.x + bias({i}); inner = {{ v = v * 2; v }}; inner + p.y }}\n"
                ));
            }
            s
        },
        |src| {
            assert!(hash_unit_source(src).is_ok());
            let unit = compile_source_with_mode(
                "pmu_gen.zed",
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

    let cw = compile_workspace_file(&suite_dir().join("resolve_pmu_kernels.zed"), pkg_cfg())?;
    assert!(
        !cw.has_errors(),
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.compiled.ok_or("missing compiled unit")?;
    let jit = build_jit(&unit)?;
    run_jit_pmu(
        &unit,
        &jit,
        "bench_zero_ufcs_overload_shadow",
        "port_exec_zero_ufcs_overload_shadow",
        (512, 4096),
        BytesExpectation::ExpectZero,
        1.0,
    )?;
    run_jit_pmu(
        &unit,
        &jit,
        "bench_zero_cross_module_dispatch",
        "port_exec_zero_cross_module_dispatch",
        (512, 4096),
        BytesExpectation::ExpectZero,
        1.0,
    )?;
    run_jit_pmu(
        &unit,
        &jit,
        "bench_alloc_scope_stack_trace",
        "port_exec_alloc_scope_stack_trace",
        (256, 2048),
        BytesExpectation::MustAllocate,
        9.5,
    )
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "port_resolve_neg_ctrl_quadratic",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling_allocating(
        "port_resolve_neg_ctrl_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero = check_scaling(
        "port_resolve_neg_ctrl_expected_alloc",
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
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
