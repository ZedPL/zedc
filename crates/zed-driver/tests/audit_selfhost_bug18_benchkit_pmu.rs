//! Closure audit for Bug #18 (`DiscardReindexCommutation`) selfhost mirror & pure-Zed `zed/selfhost/benchkit/`:
//! hygiene/CanonFmt, lockstep check, 4-way `< 1 MB` stripped ELF parity, and Core-0 PMU scaling + negative controls.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper subset")]
mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use ump_pure_zed_backends_support::{TempDirGuard, link_and_compile_dot, repo_root};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, build_aot, compile_source_with_mode, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

const TOUCHED_ZED_FILES: &[&str] = &[
    "zed/selfhost/opt/laws/group_a2_comm.zed",
    "zed/selfhost/verify/law_replay/group_a2_ext.zed",
    "zed/selfhost/verify/law_replay/group_d2.zed",
    "zed/selfhost/benchkit/mod.zed",
    "zed/selfhost/benchkit/alloc.zed",
    "zed/selfhost/benchkit/pmu.zed",
    "zed/selfhost/benchkit/measure.zed",
    "zed/selfhost/benchkit/throughput.zed",
    "zed/selfhost/benchkit/scaling.zed",
    "zed/selfhost/benchkit/tests.zed",
];

fn parse_imports(src: &str, out: &mut Vec<String>) {
    for ln in src.lines() {
        if let Some(rest) = ln.strip_prefix("import ")
            && let Some(idx) = rest.rfind(".{")
        {
            out.push(rest[..idx].trim().to_string());
        }
    }
}

fn stage_selfhost_driver(
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let selfhost = repo_root().join("zed/selfhost");
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        selfhost.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    parse_imports(driver_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = tmp.path().join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        parse_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    let entry = tmp.path().join("_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[{tag}] 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, rpath=0, syms=0",
        audit.total_bytes,
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let fid = mixed
        .residual
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("entry `{entry_name}` not found"))?;
    let jit = JitModule::compile(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[selfhost_bug18_benchkit_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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
        rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x out of [{min_ratio}, {HARD_LIMIT_RATIO})",
        rep.name,
        rep.work_ratio,
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[selfhost_bug18_benchkit_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO}x",
            rep.name, rep.work_ratio
        );
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    Ok(())
}

#[test]
fn t01_hygiene_and_canon_fmt_bug18_and_benchkit() -> TestRes {
    let root = repo_root();
    for rel in TOUCHED_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{rel} has {} LOC (> 500)", lines.len());
        for (idx, line) in lines.iter().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", idx + 1);
            assert!(
                !line.contains(".filter("),
                "{rel}:{} uses .filter(",
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home/")),
                "{rel}:{} leaks host path",
                idx + 1
            );
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "{rel}:{}",
                idx + 1
            );
        }
        let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("fmt failed for {rel}: {e}"))?;
        assert_eq!(
            src, formatted.formatted,
            "{rel} is not canonically formatted"
        );
        let (mut i1, mut i2) = (zed_intern::Interner::new(), zed_intern::Interner::new());
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        let p2 = parse_module_with_mode(FileId(0), &formatted.formatted, &mut i2, DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse errors");
        assert!(
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                DotAssign,
            )
            .is_ok(),
            "{rel} AST drift under CanonFmt"
        );
    }
    let opt_src = fs::read_to_string(root.join("zed/selfhost/opt/laws/group_a2_comm.zed"))?;
    let ver_src = fs::read_to_string(root.join("zed/selfhost/verify/law_replay/group_a2_ext.zed"))?;
    assert!(opt_src.contains("discard_side_fact(edge_fact_of(m1, f_val))"));
    assert!(opt_src.contains("bug18_discard_carrier_ok("));
    assert!(ver_src.contains("discard_side_fact(fact_at(s1.module, f_val))"));
    assert!(ver_src.contains("bug18_replay_carrier_ok("));
    eprintln!(
        "[t01_hygiene_and_canon_fmt] {}/{} PASS (OVER_500=0, OVER_110=0)",
        TOUCHED_ZED_FILES.len(),
        TOUCHED_ZED_FILES.len()
    );
    Ok(())
}

#[test]
fn t02_bug18_selfhost_lockstep_and_four_way_carrier_parity() -> TestRes {
    let root = repo_root();
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for rel in [
        "zed/selfhost/opt/laws/group_a2_comm.zed",
        "zed/selfhost/verify/law_replay/group_a2_ext.zed",
    ] {
        let ws = load_workspace_from_file(&root.join(rel), &cfg)?;
        assert!(
            !ws.has_errors() && ws.diagnostics.warning_count() == 0,
            "[{rel}] workspace diagnostics:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
    }
    let drv = r#"
import zir.facts.{EdgeFact, edge_fact_typed};

discard_side_fact_mirror(fact: EdgeFact) -> EdgeFact {
  ty2 = match fact.ty {
    #range(v) -> #map(#int, v),
    #array(v) -> #map(#int, v),
    other -> other,
  };
  alias2 = if fact.alias is #unique then #shared else fact.alias;
  fact with { ty = ty2, alias = alias2 }
}

check_carrier(is_range: bool, forged: bool) -> bool {
  src_ty = if is_range then #range(#int) else #array(#int);
  src_fact = edge_fact_typed(src_ty) with { alias = #unique };
  commuted = if forged then src_fact else discard_side_fact_mirror(src_fact);
  ty_ok = match commuted.ty { #map(#int, #int) -> true, _ -> false };
  ty_ok && commuted.alias is #shared
}

main() -> int = if check_carrier(true, false)
  && check_carrier(false, false)
  && !check_carrier(true, true)
  && !check_carrier(false, true) then 18 else -1;
"#;
    let (_tmp, entry) = stage_selfhost_driver("bug18_carrier_4way", drv)?;
    let (linked, cu) = link_and_compile_dot("bug18_carrier_4way", &entry)?;
    verify_four_way_unit("bug18_carrier_4way", &linked, &cu, "int:18")
}

#[test]
fn t03_four_way_parity_selfhost_benchkit_under_1mb() -> TestRes {
    let drv = r#"
import benchkit.tests.{
  benchkit_linear_workload,
  verify_benchkit_subsystems,
  verify_expectations_case,
};

main() -> int {
  ex_ok = verify_expectations_case(0)
    && verify_expectations_case(1)
    && verify_expectations_case(2)
    && verify_expectations_case(3)
    && verify_expectations_case(4)
    && verify_expectations_case(5);
  sub_ok = verify_benchkit_subsystems();
  lin_ok = benchkit_linear_workload(16) == 16;
  if ex_ok && sub_ok && lin_ok then 808 else -1
}
"#;
    let (_tmp, entry) = stage_selfhost_driver("benchkit_4way", drv)?;
    let (linked, cu) = link_and_compile_dot("benchkit_4way", &entry)?;
    verify_four_way_unit("benchkit_4way", &linked, &cu, "int:808")
}

fn call_jit_i64(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &RefCell<RtContext>,
    arg: &OwnedWord,
) -> i64 {
    let mut rt = ctx.borrow_mut();
    let v = jit
        .call_func_owned(fid, &mut rt, &[black_box(arg)])
        .map_or(0, |w| {
            let x = w.as_int().unwrap_or(0);
            let _ = rt.heap.release(w);
            x
        });
    assert_eq!(rt.heap.live_objects(), 0);
    assert_eq!(rt.heap.unique_poison_trips(), 0);
    keep(&v);
    v
}

#[test]
fn t04_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let drv = r#"
import benchkit.alloc.{byte_delta};
import benchkit.pmu.{is_exited_thread_errno};
import benchkit.tests.{benchkit_linear_workload};

run_o1(n: int[0..]) -> int = byte_delta(n, n + 64) + if is_exited_thread_errno(3) then 1 else 0;
run_lin(n: int[0..]) -> int = benchkit_linear_workload(n);
main() -> int = run_o1(1) + run_lin(8);
"#;
    let (_tmp, entry) = stage_selfhost_driver("benchkit_pmu", drv)?;
    let (linked, _) = link_and_compile_dot("benchkit_pmu", &entry)?;
    let (o1_jit, fn_o1) = compile_jit_fn("benchkit_o1_jit", &linked, "run_o1")?;
    let (lin_jit, fn_lin) = compile_jit_fn("benchkit_lin_jit", &linked, "run_lin")?;

    let o1_rep = check_scaling(
        "selfhost_benchkit_expectation_o1",
        64,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| call_jit_i64(&o1_jit, fn_o1, ctx, arg),
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let lin_rep = check_scaling(
        "selfhost_benchkit_eval_linear",
        64,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| call_jit_i64(&lin_jit, fn_lin, ctx, arg),
    )?;
    assert_pmu_linear(&lin_rep, 4.0)?;
    lin_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    run_negative_controls()
}

fn run_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "selfhost_benchkit_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "selfhost_benchkit_neg_unexpected_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push((i as u64).wrapping_mul(3).wrapping_add(1));
            }
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    let neg_zero = check_scaling(
        "selfhost_benchkit_neg_zero_bytes_and_sublinear",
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
            s
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        neg_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
