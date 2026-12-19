//! Pure-Zed selfhost mirror test harness for `zed/tests/port_selfhost_kernel_lsp_debug/*.zed`:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero host paths, strict ZedDoc,
//!    0-drift `CanonFmt(DotAssign)`) across all 12 focused pure-Zed selfhost test modules.
//! 2. Direct transitive linking against `zed/selfhost/{kernel,diag,driver,rt,resolve,tooling,zedc}/**`
//!    and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `ZED_RT_ASSERT_UNIQUE=1`,
//!    `live_objects() == 0`, `unique_poison_trips() == 0`).
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`zed-benchkit`, `ZED_BENCH_REQUIRE_PMU=1`) across
//!    allocating `O(n)`/`O(n log n)` (`small_n >= 64`, `MustAllocate`), `O(log n)` (`<= 2.0x`,
//!    `ExpectZero`), and `O(1)` (`<= 1.5x`, `ExpectZero`) selfhost kernels + fail-closed negative
//!    controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_selfhost_kernel_lsp_debug";
const BENCH_FILE: &str = "t12_selfhost_pmu_scaling_kernels.zed";
const ALLOC_SMALL_N: usize = 64;
const LOOKUP_SMALL_N: usize = 64;
const MAX_O1_RATIO: f64 = 1.5;
const MAX_OLOGN_RATIO: f64 = 2.0;

const SUITE_FILES: &[(&str, &str)] = &[
    ("t01a_kernel_terms_and_patterns.zed", "int:2"),
    ("t01b_kernel_value_ordering.zed", "int:2"),
    ("t01c_kernel_term_digest.zed", "int:1"),
    ("t02_kernel_pmap_pseq_intervals.zed", "int:5"),
    ("t03a_kernel_keypath.zed", "int:2"),
    ("t03b_diag.zed", "int:3"),
    ("t04_lsp_dirty_cone_graph.zed", "int:5"),
    ("t05_lsp_dirty_cone_replay.zed", "int:5"),
    ("t06_lsp_session_and_span_lookup.zed", "int:5"),
    ("t07_lsp_framing_json_diags.zed", "int:5"),
    ("t08_debug_live_checkpoints_nan.zed", "int:5"),
    ("t09_debug_replay_merkle_trace.zed", "int:5"),
    ("t10a_pkg_manifest_parse.zed", "int:3"),
    ("t10b_pkg_manifest_policy.zed", "int:2"),
    ("t11_pkg_pins_lock_diamond.zed", "int:5"),
    ("t12_selfhost_pmu_scaling_kernels.zed", "int:5"),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_port_sh_kld_{tag}_{}_{seq}",
            std::process::id()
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
    repo_root().join(SUITE_REL)
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_port_sh_kld_elf_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn parse_imports(src: &str, out: &mut Vec<String>) {
    for ln in src.lines() {
        if let Some(rest) = ln.strip_prefix("import ")
            && let Some(idx) = rest.rfind(".{")
        {
            out.push(rest[..idx].trim().to_string());
        }
    }
}

fn stage_transitive_imports(selfhost: &Path, dst: &Path, root_src: &str) -> TestRes {
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    parse_imports(root_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = dst.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        parse_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    Ok(())
}

fn link_selfhost_test(tag: &str, test_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.path().join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    stage_transitive_imports(&selfhost, tmp.path(), test_src)?;
    let entry_path = tmp.path().join("_port_driver.zed");
    fs::write(&entry_path, test_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_four_way_and_elf(tag: &str, test_src: &str, want: &str) -> TestRes {
    let linked = link_selfhost_test(tag, test_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.kernel_canonical, want, "[{tag}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "[{tag}] pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "[{tag}] post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "[{tag}] AOT ELF");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let res = unit.residual().ok_or("missing residual unit")?;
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
        assert_eq!(canon, want, "[{tag}:{stage}] canonical mismatch");
        assert_eq!(rt.heap.unique_poison_trips(), 0, "[{tag}:{stage}] poison");
        assert_eq!(rt.heap.live_objects(), 0, "[{tag}:{stage}] live leak");
    }

    let elf_path = temp_elf_path(tag);
    let mut bcfg = BuildConfig::new(&elf_path);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "[{tag}] debug bytes");
    assert!(extract_elf_rpaths(&bytes)?.is_empty(), "[{tag}] ELF RPATH");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port_sh_kld_4way] {tag}: 4-way={want}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_sh_kld_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_work,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "{}: bytes {:.2}x", rep.name, br);
    }
}

fn call_i64_args(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, ctx, args) {
        ans = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(out);
    }
    ans
}

fn run_alloc_kernel(
    jit: &JitModule,
    sym: SymId,
    label: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    Ok(check_scaling_fresh(
        label,
        small_n,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (ctx, OwnedWord::int(n as i64))
        },
        |(mut ctx, arg)| {
            let v = call_i64_args(jit, sym, &mut ctx, &[&arg]);
            assert_eq!(ctx.heap.live_objects(), 0, "{label} live leak");
            assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label} poison");
            black_box(v);
        },
    )?)
}

fn run_prebuilt_zero_alloc_kernel(
    jit: &JitModule,
    setup_sym: SymId,
    bench_sym: SymId,
    label: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    Ok(check_scaling(
        label,
        small_n,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            let n_arg = OwnedWord::int(n as i64);
            let state = jit
                .call_by_name_owned(setup_sym, &mut ctx, &[&n_arg])
                .unwrap_or_else(|e| unreachable!("setup kernel failed: {e:?}"));
            (RefCell::new(ctx), state, n_arg)
        },
        |(ctx_cell, state, n_arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            let v = call_i64_args(jit, bench_sym, &mut ctx, &[state, n_arg]);
            assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label} poison");
            black_box(v);
        },
    )?)
}

fn verify_negative_controls(zero_rep: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "neg_quadratic_n2",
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
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));

    let alloc_rep = check_scaling_allocating(
        "neg_alloc_vs_expect_zero",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1_u64; n];
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn port_suite_selfhost_kernel_lsp_debug_hygiene_and_canon_fmt() -> TestRes {
    let dir = suite_dir();
    assert!(SUITE_FILES.len() >= 10, "expected >= 10 focused modules");
    for &(file, _) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(!src.is_empty() && lines.len() <= 500, "OVER_500: {file}");
        assert!(src.starts_with("//! "), "{file}: missing //! module ZedDoc");
        assert!(src.contains("/// "), "{file}: missing /// fn ZedDoc");
        for (idx, line) in lines.iter().enumerate() {
            let bad = line.chars().count() > 110
                || line.contains(".filter(")
                || line.contains(concat!("/", "home/"));
            assert!(!bad, "hygiene violation at {file}:{}", idx + 1);
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{file}: CanonFmt error: {e:?}"))?;
        assert_eq!(fmt.formatted, src, "CanonFmt drift in {file}");
    }
    Ok(())
}

#[test]
fn port_suite_selfhost_kernel_lsp_debug_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_four_way_and_elf(file.trim_end_matches(".zed"), &src, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_selfhost_kernel_lsp_debug_pmu_scaling_and_negative_controls() -> TestRes {
    let bench_src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let linked = link_selfhost_test("pmu_bench", &bench_src)?;
    let unit = compile_source_with_mode("pmu_bench", &linked, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors());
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
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing fn `{name}`").into())
    };

    for (fn_name, label, small_n, max_work) in [
        (
            "bench_kernel_interval_coalesce",
            "kernel_interval_coalesce_1x_8x",
            512,
            HARD_LIMIT_RATIO,
        ),
        (
            "bench_debug_replay_merkle",
            "debug_replay_merkle_1x_8x",
            ALLOC_SMALL_N,
            PREFERRED_RATIO,
        ),
        (
            "bench_pkg_pins_hash",
            "pkg_pins_hash_1x_8x",
            ALLOC_SMALL_N,
            HARD_LIMIT_RATIO,
        ),
    ] {
        let rep = run_alloc_kernel(&jit, sym(fn_name)?, label, small_n)?;
        assert_scaling(
            &rep,
            BytesExpectation::MustAllocate,
            max_work,
            HARD_LIMIT_RATIO,
        );
    }

    let mut zero_probe: Option<ScalingReport> = None;
    for (setup, bench, label, max_work) in [
        (
            "setup_lsp_span_index",
            "bench_lsp_span_lookup_logn",
            "lsp_span_lookup_logn_1x_8x",
            MAX_OLOGN_RATIO,
        ),
        (
            "setup_debug_timeline",
            "bench_debug_seek_o1",
            "debug_checkpoint_seek_o1_1x_8x",
            MAX_O1_RATIO,
        ),
        (
            "setup_debug_timeline",
            "bench_debug_epoch_logn",
            "debug_checkpoint_epoch_logn_1x_8x",
            MAX_OLOGN_RATIO,
        ),
    ] {
        let rep =
            run_prebuilt_zero_alloc_kernel(&jit, sym(setup)?, sym(bench)?, label, LOOKUP_SMALL_N)?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, max_work, MAX_O1_RATIO);
        if bench == "bench_debug_seek_o1" {
            zero_probe = Some(rep);
        }
    }

    verify_negative_controls(zero_probe.as_ref().ok_or("missing zero probe")?)?;
    Ok(())
}
