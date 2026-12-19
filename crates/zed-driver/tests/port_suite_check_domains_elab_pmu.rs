//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/check_domains_elab/**`):
//! - Hygiene (`ZERO_BYTE=0`, `OVER_500=0`, `OVER_110=0`, `STALE_FILTER=0`, `CanonFmt` 0-drift).
//! - Zero-warning compile + `run_tests_file_with_mode` (`0` failures) + `expect-reject:` fixtures.
//! - Direct `zed/selfhost/{domains,check}/**` parity vs Rust `zed-domains` & `zed-check`.
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `live=0`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + negative controls.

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
use zed_domains::{LabeledUf, UnionOutcome, VarId};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    OracleReport, PackageConfig, RunConfig, SyntaxMode::DotAssign, build_aot,
    compile_source_with_mode, compile_workspace_file, discover_zed_files, inspect_elf64,
    run_tests_file_with_mode, verify_differential_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_FILE: &str = "selfhost_domains_check_parity.zed";
const SELFHOST_DEPS: &str = "\
domains/bound.zed domains/consts.zed domains/core_ds.zed domains/core_num.zed \
domains/core_uf_heap.zed domains/core_wto.zed domains/core_wto_dfs.zed domains/congruence.zed \
domains/finite_set.zed domains/interval.zed domains/interval_bits.zed domains/interval_ops.zed \
domains/product.zed domains/product_ops.zed domains/refusal.zed domains/shapes/errors.zed \
domains/shapes/expr.zed domains/shapes/ext_dom.zed domains/shapes/size_expr.zed \
domains/shapes/offset_uf.zed domains/units/ext_num.zed types/bimap.zed check/bimap.zed";

fn root_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_port_cde_{tag}_{}_{seq}{ext}",
        std::process::id()
    ))
}

fn compile_dot(label: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    Ok(compile_source_with_mode(
        label,
        src,
        CompileConfig::default(),
        DotAssign,
    )?)
}

fn jit_from_unit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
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

fn audit_unit_elf_and_heap(label: &str, unit: &CompiledUnit) -> TestRes {
    let jit = jit_from_unit(unit)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "{label}"
    );

    let elf_path = temp_path(label, ".elf");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{label}: >= 1 MB"
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: debug bytes");
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()), "{label}: rpath");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_cde_4way] {label}: elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_4way(label: &str, r: &OracleReport, want: &str) {
    let vals = [
        &r.kernel_canonical,
        &r.jit_pre_pe_canonical,
        &r.jit_post_pe_canonical,
        &r.aot_canonical,
    ];
    assert!(
        r.max_check_executions == 1 && vals.iter().all(|v| v.as_str() == want),
        "{label}: {vals:?}"
    );
}

struct StagedSelfhost(PathBuf);
impl StagedSelfhost {
    fn new() -> Result<Self, Box<dyn Error>> {
        let root = temp_path("selfhost", "");
        fs::create_dir_all(&root)?;
        let suite = root_dir().join("zed/tests/port_rust_suites/check_domains_elab");
        fs::copy(suite.join("zed.manifest"), root.join("zed.manifest"))?;
        fs::copy(suite.join(SELFHOST_FILE), root.join(SELFHOST_FILE))?;
        let sh = root_dir().join("zed/selfhost");
        for rel in SELFHOST_DEPS.split_whitespace() {
            let dst = root.join(rel);
            fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
            fs::copy(sh.join(rel), dst)?;
        }
        Ok(Self(root))
    }
}
impl Drop for StagedSelfhost {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_scaling(r: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    eprintln!(
        "[port_cde_pmu] {} ({:?}): work={:.2}x bytes={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
    assert!(
        r.assert_bytes(bytes).is_ok() && r.work_ratio <= max_w,
        "{r:?}"
    );
    assert!(r.bytes_ratio.is_none_or(|b| b <= max_b), "{r:?}");
}

fn run_jit_pmu(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    bench: &str,
    small: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing {fn_name}"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let run_once = |n: usize, c: &mut RtContext| {
        let w = jit
            .call_by_name_owned(sym, c, &[&OwnedWord::int(n as i64)])
            .ok();
        assert!(w.is_some(), "{fn_name} failed");
        if let Some(word) = w {
            let bits = word.payload_bits();
            assert!(c.heap.release(word).is_ok());
            keep(&bits);
        }
    };
    let rep = match bytes {
        BytesExpectation::ExpectZero => {
            check_scaling(bench, small, 5, |n| n, |&n| run_once(n, &mut ctx))?
        }
        BytesExpectation::MustAllocate => check_scaling_fresh(
            bench,
            small,
            5,
            |n| (RtContext::new(DEFAULT_STACK_LIMIT), n),
            |(mut fresh, n)| {
                run_once(n, &mut fresh);
                assert_eq!(
                    (fresh.heap.live_objects(), fresh.heap.unique_poison_trips()),
                    (0, 0)
                );
            },
        )?,
    };
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "{fn_name}"
    );
    let max_b = if matches!(bytes, BytesExpectation::ExpectZero) {
        1.0
    } else {
        9.5
    };
    assert_scaling(&rep, bytes, PREFERRED_RATIO, max_b);
    Ok(())
}

fn check_file_hygiene(rel: &Path, text: &str) {
    let lines: Vec<&str> = text.lines().collect();
    assert!(
        !text.is_empty() && lines.len() <= 500,
        "SIZE: {}",
        rel.display()
    );
    for (idx, line) in lines.iter().enumerate() {
        let bad = line.chars().count() > 110
            || line.contains(".filter(")
            || line.to_ascii_lowercase().contains(concat!("zed", "lang"))
            || line.contains(concat!("/", "home", "/"));
        assert!(!bad, "HYGIENE: {}:{}", rel.display(), idx + 1);
    }
}

#[test]
fn port_suite_hygiene_tests_and_reject_fixtures() -> TestRes {
    let root = root_dir();
    let dir = root_dir().join("zed/tests/port_rust_suites/check_domains_elab");
    assert!(!fs::read_to_string(dir.join("zed.manifest"))?.is_empty());
    let files = discover_zed_files(&dir)?;
    assert_eq!(
        files.len(),
        17,
        "expected 7 positive + 10 reject .zed files"
    );

    let (mut pos, mut rej, mut cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        check_file_hygiene(rel, &text);
        let canon = format_source_canonical_with_mode(FileId(0), &text, DotAssign)?;
        assert_eq!(canon.formatted, text, "FMT_DRIFT: {}", rel.display());

        if path.components().any(|c| c.as_os_str() == "reject") {
            let want = text
                .lines()
                .take(12)
                .filter_map(|l| l.split("expect-reject:").nth(1))
                .map(str::trim)
                .find(|c| !c.is_empty())
                .ok_or("missing expect-reject")?;
            let unit = compile_dot(&rel.display().to_string(), &text)?;
            let diag = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                unit.has_errors() && diag.contains(want),
                "{}: want {want}\n{diag}",
                rel.display()
            );
            rej += 1;
        } else if path.file_name().and_then(|s| s.to_str()) == Some(SELFHOST_FILE) {
            pos += 1;
        } else {
            let cfg = PackageConfig {
                syntax_mode: DotAssign,
                ..PackageConfig::default()
            };
            let cw = compile_workspace_file(path, cfg)?;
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
            assert_eq!(warns, 0, "{}: warnings", rel.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
            assert!(rep.passed >= 1, "{}: 0 passed", rel.display());
            cases += rep.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (7, 10));
    assert!(cases >= 75, "expected >= 75 cases, got {cases}");
    eprintln!("[port_cde_hygiene] {pos} positive ({cases} cases) + {rej} reject verified");
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let dir = root_dir().join("zed/tests/port_rust_suites/check_domains_elab");
    for file in [
        "bidir_infer_flow_narrow.zed",
        "caps_crypto_fuel_units.zed",
        "bimap_injectivity_totality.zed",
        "fptaylor_approx_bounds.zed",
        "domains_wto_luf_bits.zed",
        "pmu_scaling_kernels.zed",
    ] {
        let label = file.trim_end_matches(".zed");
        let src = fs::read_to_string(dir.join(file))?;
        let rep = verify_differential_with_mode(label, &src, &OracleConfig::default(), DotAssign)?;
        assert_4way(label, &rep, "int:1");
        audit_unit_elf_and_heap(label, &compile_dot(label, &src)?)?;
    }

    let mut uf = LabeledUf::new(3);
    assert!(matches!(
        uf.union_offset(VarId(1), VarId(0), 7),
        UnionOutcome::Merged
    ));
    assert!(matches!(
        uf.union_offset(VarId(2), VarId(1), 5),
        UnionOutcome::Merged
    ));
    assert_eq!(uf.diff(VarId(2), VarId(0)), Some(12));
    assert!(matches!(
        uf.union_offset(VarId(2), VarId(0), 12),
        UnionOutcome::Redundant
    ));
    assert!(matches!(
        uf.union_offset(VarId(2), VarId(0), 99),
        UnionOutcome::Contradiction(_)
    ));

    let staged = StagedSelfhost::new()?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(&staged.0.join(SELFHOST_FILE), cfg)?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing selfhost compiled unit")?;
    let rep = verify_unit_differential(
        "selfhost_domains_check_parity",
        &mut unit,
        &OracleConfig::default(),
    )?;
    assert_4way("selfhost_domains_check_parity", &rep, "int:1");
    audit_unit_elf_and_heap("selfhost_domains_check_parity", &unit)
}

#[test]
fn pmu_scaling_compile_and_exec_check_domains_elab() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_check_domains_elab_compile",
        8,
        3,
        |n| {
            let mut src = String::from("type Op = #a | #b;\n");
            for i in 1..=n {
                src.push_str(&format!(
                    "f{i}(x: int[0..=64], op: Op) -> int = x div (match op {{ #a -> 1, #b -> 2 }});\n"
                ));
            }
            src
        },
        |src| {
            let u = compile_dot("pmu_gen.zed", src);
            assert!(u.as_ref().is_ok_and(|c| !c.has_errors()));
            if let Ok(c) = u {
                keep(&c.metrics().max_check_executions);
            }
        },
    )?;
    assert_scaling(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let luf_rep = check_scaling_allocating(
        "port_rust_labeled_uf_chain",
        256,
        5,
        |n| n,
        |&n| {
            let mut uf = LabeledUf::new(n);
            for i in 1..n {
                let _ = uf.union_offset(VarId(i as u32), VarId((i - 1) as u32), 3);
            }
            keep(&uf.diff(VarId((n - 1) as u32), VarId(0)));
        },
    )?;
    assert_scaling(
        &luf_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let src = fs::read_to_string(
        root_dir()
            .join("zed/tests/port_rust_suites/check_domains_elab")
            .join("pmu_scaling_kernels.zed"),
    )?;
    let unit = compile_dot("pmu_kernels", &src)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit = jit_from_unit(&unit)?;
    for (fn_name, bench, small, exp) in [
        (
            "bench_zero_bidir_narrow_bimap",
            "port_exec_zero_bidir_bimap",
            512,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_zero_domains_bits_cong",
            "port_exec_zero_domains_bits",
            512,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_alloc_luf_offset_chain",
            "port_exec_alloc_luf_chain",
            256,
            BytesExpectation::MustAllocate,
        ),
    ] {
        run_jit_pmu(&unit, &jit, fn_name, bench, small, exp)?;
    }
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "port_cde_neg_quad",
        64,
        5,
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
        "port_cde_neg_alloc",
        128,
        5,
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
        "port_cde_neg_zero",
        128,
        5,
        |n| n,
        |&n| {
            let acc = (0..n as u64).fold(0u64, |a, i| a.wrapping_add(black_box(i)));
            keep(&acc);
        },
    )?;
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
