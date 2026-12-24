//! Shared helpers for `port_suite_errors_diags_repair_pmu`:
//! hygiene, `expect-reject:`/`expect-span:`/`expect-repair:`/`expect-order:` verifiers,
//! 4-way differential parity + stripped `< 1 MB` ELF audit, and JIT PMU kernel runner.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, PREFERRED_RATIO, ScalingReport, check_scaling, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    check_standalone_elf,
};
use zed_diag::{DiagnosticFixPlan, RepairSafety, Severity};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, format_word_canonical, inspect_elf64, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/errors_diags_repair")
}

pub fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_err_diag_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

pub fn extract_header(src: &str, key: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split(key).nth(1))
        .map(str::trim)
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

pub fn check_line_hygiene(rel: &Path, text: &str) {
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

pub fn verify_positive_file(path: &Path, rel: &Path, text: &str) -> Result<usize, Box<dyn Error>> {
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

pub fn verify_reject_file(path: &Path, rel: &Path, text: &str) -> TestRes {
    let want = extract_header(text, "expect-reject:")
        .ok_or_else(|| format!("{}: missing expect-reject:", rel.display()))?;
    let label = rel.display().to_string();
    let cfg = CompileConfig::default();
    let u1 = compile_source_with_mode(&label, text, cfg, SyntaxMode::DotAssign)?;
    let (plain1, plain2, json1, json2, diags, sources) = if u1.has_errors() {
        let u2 = compile_source_with_mode(&label, text, cfg, SyntaxMode::DotAssign)?;
        (
            u1.render_diagnostics(DiagFormat::Plain),
            u2.render_diagnostics(DiagFormat::Plain),
            u1.render_diagnostics(DiagFormat::Json),
            u2.render_diagnostics(DiagFormat::Json),
            u1.diagnostics,
            u1.sources,
        )
    } else {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let w1 = compile_workspace_file(path, pkg)?;
        let w2 = compile_workspace_file(path, pkg)?;
        assert!(w1.has_errors(), "{label}: expected `{want}`");
        (
            w1.render_diagnostics(DiagFormat::Plain),
            w2.render_diagnostics(DiagFormat::Plain),
            w1.render_diagnostics(DiagFormat::Json),
            w2.render_diagnostics(DiagFormat::Json),
            w1.diagnostics,
            u1.sources,
        )
    };
    assert_eq!(plain1, plain2, "{label}: nondeterministic plain diag");
    assert_eq!(json1, json2, "{label}: nondeterministic JSON diag");

    assert!(
        plain1.contains(&want),
        "{label}: want `{want}`, got:\n{plain1}"
    );

    if let Some(span_spec) = extract_header(text, "expect-span:") {
        let needle = format!("{label}:{span_spec}");
        assert!(
            plain1.contains(&needle),
            "{label}: expected span `{needle}`, got:\n{plain1}"
        );
    }

    if let Some(repair_spec) = extract_header(text, "expect-repair:") {
        let has_repair = diags.as_slice().iter().any(|d| !d.repairs.is_empty());
        assert!(has_repair, "{label}: expected repair menu, got:\n{plain1}");
        let plan = DiagnosticFixPlan::from_diagnostics(diags.as_slice(), RepairSafety::ProofWaiver);
        assert!(
            !plan.entries.is_empty(),
            "{label}: expected non-empty DiagnosticFixPlan"
        );
        if repair_spec != "any" {
            let rendered_plan = plan.render_plain(&sources);
            assert!(
                rendered_plan.contains(&repair_spec) || plain1.contains(&repair_spec),
                "{label}: expected repair containing `{repair_spec}`, got:\n{rendered_plan}\n{plain1}"
            );
        }
    }

    if let Some(order_spec) = extract_header(text, "expect-order:") {
        let expected_codes: Vec<&str> = order_spec.split(',').map(str::trim).collect();
        let actual_codes: Vec<&str> = diags.as_slice().iter().map(|d| d.code.0).collect();
        let mut cursor = 0usize;
        for code in &expected_codes {
            let found = actual_codes[cursor..].iter().position(|c| c == code);
            assert!(
                found.is_some(),
                "{label}: expected ordered code `{code}` after idx {cursor}; actual={actual_codes:?}"
            );
            cursor += found.unwrap_or(0) + 1;
        }
    }
    Ok(())
}

pub fn compile_jit_source(
    label: &str,
    src: &str,
) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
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

pub fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: Pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: Post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF mismatch");

    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let mut fuel_by_name = BTreeMap::new();
    for &def_id in unit.staged.rec_effects.defs.keys() {
        if let Some(lim) = unit
            .staged
            .typed
            .termination_verdict(def_id)
            .and_then(|v| v.fuel_limit)
            && let Some(f) = elab
                .func_ids
                .get(def_id)
                .and_then(|&fid| elab.module.funcs.get(fid))
        {
            fuel_by_name.insert(f.name, lim);
        }
    }
    let mut fl = FuelLimits::new();
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if let Some(&lim) = fuel_by_name.get(&f.name) {
            fl.insert(fid, lim);
        }
    }
    let jit = if fl.is_empty() {
        JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?
    } else {
        let scc = FuelSccPlan::build(&res.residual_module, &fl);
        let fl = fl.with_scc_plan(&scc);
        JitModule::compile_with_fuel(&res.residual_module, &res.residual_rc_plan, jcfg, &fl)?
    };

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut ctx)?;
    let canon = format_word_canonical(&ctx, out.as_ref(&ctx.heap)?);
    assert_eq!(canon, want, "{label}: JIT canonical mismatch");
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "{label}: heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label}: unique poison");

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
    assert_eq!(audit.debug_bytes, 0, "{label}: nonzero DWARF debug bytes");
    assert_eq!(
        extract_elf_rpaths(&bytes),
        Ok(Vec::new()),
        "{label}: unexpected RPATH"
    );
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_err_diag_4way] {label}: 4-way={want}, elf={} B, live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

pub fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_err_diag_pmu] {} ({:?}): work={:.2}x, bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {:?} failed for `{}`: {rep:?}",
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

pub type KernelTuple = (
    &'static str,
    &'static str,
    usize,
    usize,
    BytesExpectation,
    f64,
    f64,
);

pub fn run_jit_pmu_kernel(unit: &CompiledUnit, jit: &JitModule, spec: KernelTuple) -> TestRes {
    let (fn_name, bench_name, small, runs, bytes, max_work, max_bytes) = spec;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing {fn_name}"))?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(id, f)| (f.name == sym).then_some(id))
        .ok_or_else(|| format!("missing residual func {fn_name}"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let out = jit
            .call_func_owned(fid, ctx, &[&OwnedWord::int(n as i64)])
            .unwrap_or_else(|e| unreachable!("{fn_name} failed: {e:?}"));
        let bits = out.payload_bits();
        assert!(ctx.heap.release(out).is_ok());
        keep(&bits);
    };
    let rep = match bytes {
        BytesExpectation::ExpectZero => {
            check_scaling(bench_name, small, runs, |n| n, |&n| run_once(n, &mut ctx))?
        }
        BytesExpectation::MustAllocate => check_scaling_fresh(
            bench_name,
            small,
            runs,
            |n| (RtContext::new(DEFAULT_STACK_LIMIT), n),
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
    let cap = if max_work > 0.0 {
        max_work
    } else {
        PREFERRED_RATIO
    };
    assert_scaling(&rep, bytes, cap, max_bytes);
    Ok(())
}
