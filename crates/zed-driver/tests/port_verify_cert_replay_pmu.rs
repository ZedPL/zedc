//! Pure-Zed `zed-verify` (`cert_replay`, `law_replay`, `fuse_check`, `farkas`, `domain_fact`)
//! Port Harness (`zed/tests/port_verify_cert_replay/**`):
//! hygiene, `CanonFmt(DotAssign)` 0-drift, inline `test` blocks, 4-way `< 1 MB` stripped AOT ELF
//! parity (`live=0`, `poison=0`), Rust `zed-verify` differential parity on valid certificates and
//! every tampered rejection class, and Core-0 PMU `1x -> 8x` scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

mod port_verify_cert_replay_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use port_verify_cert_replay_support::{
    ORACLE_PROBE_BODY, ORACLE_PROBE_IMPORTS, build_and_verify_rust_oracle,
    run_pmu_negative_controls,
};
use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    run_workspace_jit, verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_verify_cert_replay";
const SELFHOST_PKGS: [&str; 7] = ["verify", "zir", "span", "hash", "ds", "intern", "num"];
const BENCH_FILE: &str = "t05_pmu_scaling_kernels.zed";
const SUITE_CASES: &[(&str, &str, &[&str])] = &[
    (
        "t01_farkas_domain_fact.zed",
        "int:42",
        &[
            "test_farkas_valid_conclusions",
            "test_farkas_structural_rejections",
            "test_farkas_semantic_rejections",
            "test_domain_fact_valid_bindings",
            "test_domain_fact_tampered_rejections",
        ],
    ),
    (
        "t02_law_replay.zed",
        "int:42",
        &[
            "test_law_replay_valid_paths",
            "test_law_replay_corrupted_hashes",
            "test_law_replay_forged_unique_and_matched",
            "test_law_replay_context_policies",
        ],
    ),
    (
        "t03_fuse_check.zed",
        "int:42",
        &[
            "test_fuse_check_valid_and_unique",
            "test_fuse_check_forged_unique_and_impure_barrier",
            "test_fuse_check_corrupted_hashes_and_sets",
            "test_fuse_check_export_binding_mismatch",
        ],
    ),
    (
        "t04_cert_replay_combined.zed",
        "int:42",
        &[
            "test_combined_valid_cert_and_trace",
            "test_combined_corrupted_hashes_and_chain",
            "test_combined_all_tampered_classes",
        ],
    ),
    (
        "t05_pmu_scaling_kernels.zed",
        "int:42",
        &["test_pmu_kernels_smoke"],
    ),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_cfg(level: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        middle_end: level,
        ..Default::default()
    }
}

struct StagedSuite {
    root: PathBuf,
}

impl StagedSuite {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir_name = format!("zed-port-vcr-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(dir_name);
        fs::create_dir_all(&root)?;
        let suite = repo_root().join(SUITE_REL);
        fs::copy(suite.join("zed.manifest"), root.join("zed.manifest"))?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            copy_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        copy_tree(&suite, &suite, &root)?;
        Ok(Self { root })
    }
}

impl Drop for StagedSuite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_tree(base: &Path, dir: &Path, dst_root: &Path) -> TestRes {
    for src in discover_zed_files(dir)? {
        let dst = dst_root.join(src.strip_prefix(base)?);
        fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
        fs::copy(&src, &dst)?;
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
    let ws = compile_workspace_file(
        &staged.root.join(file),
        dot_pkg_cfg(MiddleEndLevel::Release),
    )?;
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
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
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
    let elf_name = format!("zed_port_vcr_{label}_{}_{seq}.elf", std::process::id());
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
    eprintln!(
        "[4way+elf] {label}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn bytes_lit(bs: &[u8]) -> String {
    let s = bs.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    format!("[{s}]")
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
    let ws = compile_workspace_file(
        &staged.root.join(BENCH_FILE),
        dot_pkg_cfg(MiddleEndLevel::Off),
    )?;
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
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {:.2}x", rep.name, br);
    }
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_test_blocks() -> TestRes {
    let root = repo_root();
    let dir = root.join(SUITE_REL);
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let files = discover_zed_files(&dir)?;
    assert_eq!(files.len(), 7, "expected 7 .zed files");
    for path in &files {
        verify_file_hygiene(&root, path)?;
    }
    let staged = StagedSuite::new("hygiene")?;
    let mut total = 0usize;
    for &(file, want, fns) in SUITE_CASES {
        let cw = compile_workspace_file(&staged.root.join(file), dot_pkg_cfg(MiddleEndLevel::Off))?;
        assert!(
            !cw.has_errors(),
            "{}",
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
        for &fn_name in fns {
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
        assert_eq!(format_word_canonical(&rt, main_out.as_ref(&rt.heap)?), want);
        rt.heap.release(main_out)?;
        assert_eq!(
            (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
            (0, 0),
            "{file}: heap leak/poison"
        );
    }
    assert_eq!(total, 17, "expected 17 pure-Zed test cases");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    let staged = StagedSuite::new("fourway")?;
    let probe = staged.root.join("fourway_probe.zed");
    fs::write(
        &probe,
        concat!(
            "import farkas_fixtures.{mk_farkas_entails_goal, mk_farkas_gomory_cut, mk_farkas_infeasible};\n",
            "import verify.cert.{algebra_law_number};\n",
            "import verify.farkas.{verify_farkas};\n",
            "import verify.law_replay.error.{port_policy_tag};\n",
            "main() -> int {\n",
            "  w1 = mk_farkas_infeasible();\n",
            "  w2 = mk_farkas_entails_goal();\n",
            "  w3 = mk_farkas_gomory_cut();\n",
            "  ok1 = match verify_farkas(w1.problem, w1.cert) { #ok(#infeasible) -> true, _ -> false };\n",
            "  ok2 = match verify_farkas(w2.problem, w2.cert) { #ok(#entailsGoal) -> true, _ -> false };\n",
            "  ok3 = match verify_farkas(w3.problem, w3.cert) { #ok(#infeasible) -> true, _ -> false };\n",
            "  ok4 = algebra_law_number(#deadPruning) == 11 && port_policy_tag(#distinctKeys) == 3;\n",
            "  if ok1 && ok2 && ok3 && ok4 { 42 } else { 0 }\n}\n",
        ),
    )?;
    audit_staged_4way_and_elf(&staged, "fourway_probe.zed", "int:42")
}

#[test]
fn test_03_rust_oracle_differential_parity_valid_and_tampered() -> TestRes {
    let ob = build_and_verify_rust_oracle()?;
    let src = format!(
        concat!(
            "{}main() -> int {{\n",
            "  b_before = {};\n  b_after = {};\n  b_cert = {};\n",
            "  b_uniq = {};\n  b_imp = {};\n  b_eb = {};\n  b_ea = {};\n{}",
        ),
        ORACLE_PROBE_IMPORTS,
        bytes_lit(&ob.before_prune),
        bytes_lit(&ob.after_prune),
        bytes_lit(&ob.valid_mixed_cert),
        bytes_lit(&ob.forged_unique_mod),
        bytes_lit(&ob.impure_port_mod),
        bytes_lit(&ob.export_before_mod),
        bytes_lit(&ob.export_after_mod),
        ORACLE_PROBE_BODY,
    );
    let staged = StagedSuite::new("oracle")?;
    let probe = staged.root.join("oracle_probe.zed");
    fs::write(&probe, &src)?;
    let out = run_workspace_jit(
        &probe,
        dot_pkg_cfg(MiddleEndLevel::Off),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!((out.live_objects, out.surface.as_str()), (0, "42"));
    Ok(())
}

fn compile_guard_bench(staged: &StagedSuite) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let probe = staged.root.join("guard_bench_probe.zed");
    fs::write(
        &probe,
        concat!(
            "import verify.cert.{algebra_law_number};\n",
            "import verify.law_replay.error.{port_policy_tag};\n",
            "bench_verify_guards_o1(n: int) -> int {\n",
            "  tag = port_policy_tag(#distinctKeys) + algebra_law_number(#deadPruning);\n",
            "  if n >= 0 { tag } else { 0 }\n}\n",
            "bench_verify_guards_zero_linear(n: int) -> int = loop i {\n",
            "  initial .acc = 0;\n  while i < n;\n",
            "  acc' = acc + port_policy_tag(#interchangeable) + algebra_law_number(#identityReindex) + i mod 4;\n",
            "}.acc;\n",
            "main() -> int = bench_verify_guards_o1(1) + bench_verify_guards_zero_linear(4);\n",
        ),
    )?;
    let ws = compile_workspace_file(&probe, dot_pkg_cfg(MiddleEndLevel::Release))?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws.compiled.ok_or("missing guard bench unit")?;
    let res = unit.residual().ok_or("missing guard bench residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    Ok((unit, jit))
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let staged = StagedSuite::new("pmu")?;
    let (g_unit, g_jit) = compile_guard_bench(&staged)?;
    let g_sym = |n: &str| {
        g_unit
            .interner
            .get(n)
            .ok_or_else(|| format!("missing `{n}`"))
    };
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);
    let run_z = |name, f, n0| -> Result<ScalingReport, Box<dyn Error>> {
        let s = g_sym(f)?;
        Ok(check_scaling(
            name,
            n0,
            5,
            |n| OwnedWord::int(n as i64),
            |a| black_box(call_i64(&g_jit, s, &mut rt.borrow_mut(), a)),
        )?)
    };
    assert_pmu(
        &run_z("port_vcr_guards_o1", "bench_verify_guards_o1", 512)?,
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    );
    let r_zl = run_z(
        "port_vcr_guards_zlin",
        "bench_verify_guards_zero_linear",
        2_048,
    )?;
    assert_pmu(&r_zl, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(rt.borrow().heap.live_objects(), 0);
    assert_eq!(rt.borrow().heap.unique_poison_trips(), 0);

    let (unit, jit) = compile_bench(&staged)?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));

    for (fn_name, n_small) in [
        ("bench_farkas_chain_linear", 128),
        ("bench_domain_fact_linear", 32),
        ("bench_combined_cert_linear", 32),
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
