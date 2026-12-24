//! Pure-Zed Selfhost `zed/selfhost/{opt,stage}/` Test Suite Harness:
//! hygiene, `CanonFmt(DotAssign)` 0-drift, inline `test` blocks across 12 modules,
//! 4-way differential parity with `< 1 MB` stripped AOT ELF (`live=0`, `poison=0`),
//! and Core-0 hardware-PMU `1x -> 8x` scaling with fail-closed negative controls.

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
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_selfhost_opt_stage";
const BENCH_FILE: &str = "t12_opt_stage_pmu_kernels.zed";
const SELFHOST_PKGS: [&str; 15] = [
    "opt", "stage", "zir", "verify", "ds", "hash", "intern", "num", "span", "resolve", "types",
    "domains", "diag", "syntax", "kernel",
];

const SUITE_CASES: &[(&str, &str)] = &[
    (
        "t01_egraph_core_rebuild.zed",
        "test_hashcons_and_canonical_digest,test_union_and_congruence_rebuild,test_secret_propagation_and_negative_controls",
    ),
    (
        "t02_egraph_extract_ematch.zed",
        "test_ematch_and_rule_guards,test_weak_term_acyclicity_gate,test_cost_based_acyclic_extraction",
    ),
    (
        "t03_algebraic_laws.zed",
        "test_law_schedule_and_masks,test_law_stats_port_policy_and_cryptosafe,test_op_mask_disjoint_bits",
    ),
    (
        "t04_const_fold_gamma.zed",
        "test_fact_and_arm_resolution,test_fold_const_gamma_and_pred,test_cryptosafe_gamma_not_folded",
    ),
    (
        "t05_loop_unroll_peel.zed",
        "test_counted_loop_unroll_discovery,test_loop_unroll_negative_controls",
    ),
    (
        "t06_contify_scc.zed",
        "test_contify_scc_acyclic_and_cert,test_contify_scc_tampered_cert_rejected",
    ),
    (
        "t07_sroa_closure_defunc.zed",
        "test_closure_defunc_decisions_and_negatives,test_loop_record_sroa_invariants",
    ),
    (
        "t08_ad_vjp_revolve.zed",
        "test_revolve_plan_and_simulation,test_ad_configs_strategy_and_negatives",
    ),
    (
        "t09_stage_bta_mix.zed",
        "test_bta_lattice_and_spec_mask,test_mix_residual_cache_l1_l2_and_negatives",
    ),
    (
        "t10_stage_residualize.zed",
        "test_build_residual_zir_and_rc_verify,test_tree_shake_and_budget_negative",
    ),
    (
        "t11_stage_spec_dedup.zed",
        "test_canonical_spec_hash_and_sensitivity,test_early_cutoff_and_spec_keys",
    ),
    ("t12_opt_stage_pmu_kernels.zed", "test_pmu_kernels_smoke"),
];

const FOURWAY_PROBE_SRC: &str = concat!(
    "import opt.ad_opt.revolve.{plan_revolve, revolve_beta, revolve_num_forward_steps, simulate_revolve_plan};\n",
    "import opt.closure_defunc.{test_closure_defunc_mirror};\n",
    "import opt.loop_record_sroa.{RecordField, loop_record_sroa_report_empty, plan_direct_record_sroa};\n",
    "import stage.core_arr.{sat_add_u64, sat_sub_u64};\n",
    "main() -> int {\n",
    "  ok_rev = revolve_beta(4, 2) == 15 && revolve_num_forward_steps(10, 4) > 0 && match plan_revolve(10, 4) {\n",
    "    #invalidZir(_) -> false, #jvpError(_) -> false, #vjpError(_) -> false,\n",
    "    #invalidRevolveBudget(_, _) -> false, #invalidRevolveSchedule(_) -> false,\n",
    "    p -> match simulate_revolve_plan(p) {\n",
    "      #invalidZir(_) -> false, #jvpError(_) -> false, #vjpError(_) -> false,\n",
    "      #invalidRevolveBudget(_, _) -> false, #invalidRevolveSchedule(_) -> false,\n",
    "      r -> r.steps_differentiated == 10 && r.exact_reverse_order,\n",
    "    },\n",
    "  };\n",
    "  f1 = [RecordField(key: 1, val_id: 10, repr: #unboxedScalar)];\n",
    "  p = plan_direct_record_sroa(false, f1, [#recordGet(1, 10, #unboxedScalar, false)]);\n",
    "  ok_sroa = test_closure_defunc_mirror() && loop_record_sroa_report_empty().gammas_split == 0 && p.eliminated_make;\n",
    "  if ok_rev && ok_sroa && sat_add_u64(19, 23) == 42 && sat_sub_u64(3, 9) == 0 { 42 } else { 0 }\n}\n",
);

struct StagedSuite(PathBuf);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn dot_pkg_cfg(middle_end: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        middle_end,
        ..Default::default()
    }
}

impl StagedSuite {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-port-os-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        let suite = repo_root().join(SUITE_REL);
        fs::copy(suite.join("zed.manifest"), root.join("zed.manifest"))?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            copy_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        copy_tree(&suite, &suite, &root)?;
        Ok(Self(root))
    }
}

impl Drop for StagedSuite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_tree(base: &Path, dir: &Path, dst_root: &Path) -> TestRes {
    for src in discover_zed_files(dir)? {
        let dst = dst_root.join(src.strip_prefix(base)?);
        fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
        if fs::hard_link(&src, &dst).is_err() {
            fs::copy(&src, &dst)?;
        }
    }
    Ok(())
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(!src.is_empty() && lines.len() <= 500, "{}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let bad = line.chars().count() > 110
            || line.contains(".filter(")
            || line.contains(concat!("/", "home/"));
        assert!(!bad, "hygiene {}:{}", rel.display(), idx + 1);
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(())
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

fn audit_staged_4way_and_elf(staged: &StagedSuite, file: &str, want: &str) -> TestRes {
    let label = file.trim_end_matches(".zed");
    let ws = compile_workspace_file(&staged.0.join(file), dot_pkg_cfg(MiddleEndLevel::Release))?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want, "{label}: 4-way mismatch");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: {}",
        rep.aot_size_bytes
    );
    let (elab, res) = (
        unit.elaborated().ok_or("no elab")?,
        unit.residual().ok_or("no res")?,
    );
    for (module, rc_plan) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(module, rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), want);
        rt.heap.release(out)?;
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_name = format!("zed_port_os_{label}_{}_{seq}.elf", std::process::id());
    let mut bcfg = BuildConfig::new(std::env::temp_dir().join(elf_name));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    assert!(check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(1)).is_err());
    eprintln!(
        "[4way+elf] {label}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn call_i64(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn compile_bench(staged: &StagedSuite) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let ws = compile_workspace_file(&staged.0.join(BENCH_FILE), dot_pkg_cfg(MiddleEndLevel::Off))?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws.compiled.ok_or("missing bench unit")?;
    let res = unit.residual().ok_or("missing bench residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    Ok((unit, jit))
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_w
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_b,
            "{}: bytes {:.2}x > {:.2}x",
            rep.name,
            br,
            max_b
        );
    }
    eprintln!(
        "[pmu] {}: work={:.2}x bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
}

fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "neg_opt_stage_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let bad = check_scaling_allocating(
        "neg_opt_stage_alloc",
        128,
        5,
        |n| n,
        |&n| keep(&vec![1_u64; n]),
    )?;
    assert!(matches!(
        bad.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zlin.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    let sub = check_scaling(
        "neg_opt_stage_sublinear",
        256,
        5,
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
        sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_test_blocks() -> TestRes {
    let root = repo_root();
    let dir = root.join(SUITE_REL);
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let files = discover_zed_files(&dir)?;
    assert_eq!(files.len(), 12, "expected 12 .zed files");
    for path in &files {
        verify_file_hygiene(&root, path)?;
    }
    let staged = StagedSuite::new("hygiene")?;
    let mut total = 0usize;
    for &(file, fns) in SUITE_CASES {
        let cw = compile_workspace_file(&staged.0.join(file), dot_pkg_cfg(MiddleEndLevel::Off))?;
        assert!(
            !cw.has_errors(),
            "{file}:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0, "{file}: warnings");
        let unit = cw.require_compiled()?;
        assert_eq!(unit.metrics().max_check_executions, 1);
        let elab = unit.elaborated().ok_or("no elab")?;
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg(unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        for fn_name in fns.split(',') {
            let sym = unit
                .interner
                .get(fn_name)
                .ok_or_else(|| format!("{file}: missing `{fn_name}`"))?;
            let out = jit.call_by_name_owned(sym, &mut rt, &[])?;
            assert_eq!(
                format_word_canonical(&rt, out.as_ref(&rt.heap)?),
                "bool:true",
                "{file}::{fn_name}"
            );
            rt.heap.release(out)?;
            total += 1;
        }
        let main_out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(
            format_word_canonical(&rt, main_out.as_ref(&rt.heap)?),
            "int:42"
        );
        rt.heap.release(main_out)?;
        assert_eq!(
            (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
            (0, 0),
            "{file}: leak/poison"
        );
    }
    assert_eq!(total, 27, "expected 27 pure-Zed test cases");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    let staged = StagedSuite::new("fourway")?;
    audit_staged_4way_and_elf(&staged, "t07_sroa_closure_defunc.zed", "int:42")?;
    let probe = "fourway_opt_stage_probe.zed";
    fs::write(staged.0.join(probe), FOURWAY_PROBE_SRC)?;
    audit_staged_4way_and_elf(&staged, probe, "int:42")
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let staged = StagedSuite::new("pmu")?;
    let (unit, jit) = compile_bench(&staged)?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);
    let run_z = |name, f, n0| -> Result<ScalingReport, Box<dyn Error>> {
        let s = sym(f)?;
        Ok(check_scaling(
            name,
            n0,
            5,
            |n| OwnedWord::int(n as i64),
            |a| black_box(call_i64(&jit, s, &mut rt.borrow_mut(), a)),
        )?)
    };
    assert_pmu(
        &run_z("port_os_law_mask_o1", "bench_o1_law_mask_zero_alloc", 512)?,
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    );
    let r_zl = run_z(
        "port_os_revolve_zlin",
        "bench_linear_revolve_steps_zero_alloc",
        2_048,
    )?;
    assert_pmu(&r_zl, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(
        (
            rt.borrow().heap.live_objects(),
            rt.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );

    for (fn_name, n_small) in [
        ("bench_linear_egraph_add_find_alloc", 64),
        ("bench_linear_spec_dedup_hash_alloc", 64),
    ] {
        let s = sym(fn_name)?;
        let setup = |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (c, OwnedWord::int(n as i64))
        };
        let body = |(mut c, a): (RtContext, OwnedWord)| {
            let v = call_i64(&jit, s, &mut c, &a);
            debug_assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        };
        let rep = check_scaling_fresh(fn_name, n_small, 5, setup, body)?;
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        );
    }
    run_pmu_negative_controls(&r_zl)
}
