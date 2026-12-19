//! Pure-Zed `zed_xtask` parity, hygiene, strict ZedDoc, 4-way `< 1 MB` stripped AOT ELF,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling verification suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode, build_aot,
    compile_workspace_file, format_source_with_mode, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn xtask_dir() -> PathBuf {
    repo_root().join("zed/tooling/zed_xtask")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_xtask_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|de| de.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let mut in_fn: Option<(&str, usize)> = None;
    let mut depth: i32 = 0;
    for (idx, line) in lines.iter().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if in_fn.is_none() {
            let candidate = trimmed
                .strip_prefix("local ")
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            if let Some(open_paren) = candidate.find('(') {
                let name = &candidate[..open_paren];
                let valid_ident = !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !matches!(name, "if" | "while" | "match" | "loop" | "import" | "type");
                if valid_ident && trimmed.contains("->") && trimmed.contains('{') {
                    let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
                    if delta > 0 {
                        in_fn = Some((name, lineno));
                        depth = delta;
                    }
                }
            }
        } else if let Some((name, start)) = in_fn {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                let flen = lineno - start + 1;
                if flen > 80 && !name.starts_with("test_") {
                    return Err(format!("{rel}:{start}: fn `{name}` is {flen} LOC (> 80)").into());
                }
                in_fn = None;
            }
        }
    }
    Ok(())
}

struct JitSuite {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitSuite {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let entry = xtask_dir().join("audit_parity_entry.zed");
        let ws = compile_workspace_file(&entry, PackageConfig::default())?;
        let unit = ws.compiled.ok_or("missing compiled unit")?;
        assert!(!unit.has_errors(), "compile errors in zed_xtask");
        let res = unit.residual().ok_or("missing residual module")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, fn_name: &str) -> Result<zed_intern::SymId, Box<dyn Error>> {
        self.interner
            .get(fn_name)
            .ok_or_else(|| format!("missing entry `{fn_name}`").into())
    }
}

struct RtIntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl RtIntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn eval_jit_int(
    jit: &JitModule,
    sym: zed_intern::SymId,
    ctx: &mut RtContext,
    arg: &OwnedWord,
) -> i64 {
    let Ok(out) = jit.call_by_name_owned(sym, ctx, &[arg]) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    val
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[xtask_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[xtask_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < 10.5,
            "bytes ratio {br:.2}x >= 10.5x hard cap for `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn zed_xtask_hygiene_canonfmt_and_strict_zeddoc() -> TestRes {
    let root = repo_root().canonicalize()?;
    let dir = xtask_dir();
    let mut files = Vec::new();
    collect_zed_files(&dir, &mut files)?;
    assert!(
        files.len() >= 18,
        "expected >= 18 .zed files in zed_xtask, found {}",
        files.len()
    );

    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        strict_links: true,
        ..DocSiteConfig::default()
    };
    let mut doc_modules = Vec::new();
    for path in &files {
        let rel = path
            .strip_prefix(&root)?
            .to_str()
            .ok_or("non-utf8 path")?
            .to_owned();
        let src = fs::read_to_string(path)?;
        assert!(!src.is_empty(), "ZERO_BYTE violation: {rel}");
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500 violation: {rel} has {} lines",
            lines.len()
        );
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "OVER_110 violation: {rel}:{} has {} cols",
                i + 1,
                line.chars().count()
            );
            assert!(
                !line.contains(".filter("),
                "STALE_FILTER violation: {rel}:{}",
                i + 1
            );
        }
        check_prod_fn_len(&rel, &lines)?;
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("CanonFmt parse error in {rel}: {e}"))?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");

        let mod_name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or("missing stem")?;
        let dm = extract_doc_module_source("zed_xtask", mod_name, &rel, &src, cfg)?;
        doc_modules.push(dm);
    }

    let ws = DocWorkspace::from_modules(doc_modules);
    let doc_report = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    if !doc_report.errors.is_empty() {
        let rendered: Vec<String> = doc_report.errors.iter().map(format_doc_issue).collect();
        return Err(format!("strict ZedDoc issues:\n{}", rendered.join("\n")).into());
    }
    eprintln!(
        "[xtask_hygiene] PASS: {} files, OVER_500=0, OVER_110=0, STALE_FILTER=0, CanonFmt=0 drift, ZedDoc items={} links={}",
        files.len(),
        doc_report.items,
        doc_report.links_checked
    );
    Ok(())
}

#[test]
fn zed_xtask_four_way_parity_and_stripped_elf() -> TestRes {
    // 1. Full 5-subsystem self-check via JIT under ZED_RT_ASSERT_UNIQUE=1 (0 leaks, 0 poisons).
    let entry = xtask_dir().join("audit_parity_entry.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(0));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );

    // 2. Per-subsystem 4-way differential parity + stripped < 1 MB standalone ELF checks.
    let sub_drivers: [(&str, &str); 3] = [
        (
            "xtask_dag_4way",
            "import plan_dag_validate.{check_plan_dag_text};\nmain() -> int {\n  s = \"## Items by level\\n| Level | ID | Title | Ring | Size | Needs | Unlocks |\\n|---|---|---|---|---|---|---|\\n| 0 | A | Done: R | R0 | S | none | - |\\n\";\n  match check_plan_dag_text(s) { #ok(r) -> if r.total == 1 then 0 else 1, #err(_) -> 2 }\n}\n",
        ),
        (
            "xtask_lean_4way",
            "import lean_gate_sha256.{sha256_str};\nmain() -> int = if sha256_str(\"abc\").byte_len == 64 then 0 else 1;\n",
        ),
        (
            "xtask_cov_hyg_4way",
            "import cov.{meets_min_coverage};\nimport hygiene.{find_forbidden_interior_mutability};\nmain() -> int = if meets_min_coverage(19, 20) && !meets_min_coverage(949, 1000) && (match find_forbidden_interior_mutability(\"pub fn f() {}\") { #none -> true, _ -> false }) then 0 else 1;\n",
        ),
    ];
    for (tag, drv_src) in sub_drivers {
        let tmp_dir = std::env::temp_dir().join(format!("zed_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir)?;
        for ent in fs::read_dir(xtask_dir())? {
            let p = ent?.path();
            if p.is_file() {
                fs::copy(&p, tmp_dir.join(p.file_name().ok_or("fname")?))?;
            }
        }
        let drv = tmp_dir.join("drv.zed");
        fs::write(&drv, drv_src)?;
        let sws = compile_workspace_file(&drv, PackageConfig::default())?;
        let mut su = sws.compiled.ok_or("missing sub unit")?;
        let _ = fs::remove_dir_all(&tmp_dir);
        let report = verify_unit_differential(tag, &mut su, &OracleConfig::default())?;
        assert_eq!(report.max_check_executions, 1);
        assert_eq!(
            (
                report.kernel_canonical.as_str(),
                report.jit_pre_pe_canonical.as_str(),
                report.jit_post_pe_canonical.as_str(),
                report.aot_canonical.as_str()
            ),
            ("int:0", "int:0", "int:0", "int:0")
        );
        let elf_path = temp_elf_path(tag);
        let built = build_aot(&su, &BuildConfig::new(&elf_path))?;
        let bytes = fs::read(&built.binary.path)?;
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(audit.debug_bytes == 0 && extract_elf_rpaths(&bytes) == Ok(Vec::new()));
        assert!(inspect_elf64(&bytes)?.text_bytes > 0);
        let run = Command::new(&built.binary.path).output()?;
        let _ = fs::remove_file(&built.binary.path);
        assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:0");
        eprintln!(
            "[xtask_4way] {tag}: 4-way=int:0, stripped_elf={} B (< 1 MB)",
            bytes.len()
        );
    }
    Ok(())
}

#[test]
fn zed_xtask_cli_binary_builds_and_runs_self_check() -> TestRes {
    let entry = xtask_dir().join("main.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "compile diagnostics in main.zed"
    );

    let root = repo_root().canonicalize()?;
    let elf_path = temp_elf_path("cli");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = false;
    cfg.port_caps = zed_driver::default_cli_caps();
    cfg.port_caps
        .read_paths
        .insert(root.join("verify/lean").to_string_lossy().into_owned());
    cfg.output_mode = zed_driver::AotOutputMode::ExitCode;
    let built = build_aot(&unit, &cfg)?;
    let _ = Command::new("strip")
        .arg("--strip-all")
        .arg(&built.binary.path)
        .status();
    let bytes = fs::read(&built.binary.path)?;
    let cli_budget = 4 * 1024 * 1024;
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(cli_budget))?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));

    let out = Command::new(&built.binary.path)
        .arg("--self-check")
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zed_xtask --self-check failed: stdout={stdout} stderr={stderr}"
    );
    assert!(
        stdout.contains("zed_xtask --self-check OK"),
        "unexpected stdout: {stdout}"
    );

    let lean_out = Command::new(&built.binary.path)
        .arg(concat!("check-lean-", "gate"))
        .arg(root.join("verify/lean/ZedVerify.lean"))
        .arg(root.join("verify/lean/baseline.lock"))
        .output()?;
    let _ = fs::remove_file(&built.binary.path);
    let lean_stdout = String::from_utf8_lossy(&lean_out.stdout);
    let lean_stderr = String::from_utf8_lossy(&lean_out.stderr);
    assert!(
        lean_out.status.success(),
        "zed_xtask lean baseline verification failed on real repo: stdout={lean_stdout} stderr={lean_stderr}"
    );
    assert!(
        lean_stdout.contains("zed_xtask check-lean-"),
        "unexpected lean stdout: {lean_stdout}"
    );
    eprintln!("[xtask_cli] {lean_stdout}");
    Ok(())
}

fn run_linear_bench(
    suite: &JitSuite,
    fn_name: &str,
    small_n: usize,
    want_small: i64,
    want_large: i64,
) -> TestRes {
    let sym = suite.sym(fn_name)?;
    let rep = check_scaling(fn_name, small_n, 3, RtIntFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let v = eval_jit_int(&suite.jit, sym, &mut ctx, &fx.arg);
        assert!(
            v == want_small || v == want_large,
            "unexpected result {v} for `{fn_name}` (expected {want_small} or {want_large})"
        );
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
        black_box(v)
    })?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn zed_xtask_pmu_linear_scaling_and_negative_controls() -> TestRes {
    let suite = JitSuite::compile()?;
    run_linear_bench(&suite, "bench_sha256_linear", 16, 64, 64)?;
    run_linear_bench(&suite, "bench_mathjax_linear", 16, 32, 256)?;
    run_linear_bench(&suite, "bench_lean_lex_linear", 16, 16 * 39, 128 * 39)?;
    run_linear_bench(&suite, "bench_hygiene_linear", 16, 0, 0)?;
    run_linear_bench(&suite, "bench_cov_json_linear", 64, 64, 512)?;

    // Fail-closed O(n^2) negative control: 1x -> 8x quadratic loop must fail WorkLimitExceeded.
    let quad = check_scaling(
        "xtask_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail with WorkLimitExceeded, got: {quad:?}"
    );

    let rep = check_scaling(
        "xtask_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "unexpected allocation negative control must fail, got: {alloc_err:?}"
    );
    Ok(())
}
