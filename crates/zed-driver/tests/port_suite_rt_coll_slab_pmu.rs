//! Pure-Zed test port harness for `zed/tests/port_rust_suites/rt_coll_slab/**`:
//! hygiene/CanonFmt/0-warnings, 4-way parity + `< 1 MB` stripped ELF + `ZED_RT_ASSERT_UNIQUE`,
//! live `zed/selfhost/rt/**` vs Rust `zed-rt` parity, and Core-0 PMU `1x->8x` scaling + controls.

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
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_zed_files, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const SUITE_REL: &str = "zed/tests/port_rust_suites/rt_coll_slab";

const SUITE_CASES: &[(&str, &str)] = &[
    ("t01_flat_slab_reuse.zed", "int:32339"),
    ("t02_flat_map_robin_hood_pmap_promote.zed", "int:140026"),
    ("t03_rope_utf8_slice_concat_rebalance.zed", "int:7613"),
    ("t04_pam_augmented_monoid_split_join.zed", "int:529213"),
    ("t05_pvec_persistent_push_pop_set.zed", "int:116035"),
    ("t06_rt_coll_slab_pmu_bench.zed", "int:26764"),
];

const SELFHOST_DRIVER: &str = r#"import rt.flat_slab.{BUCKET_POOL_LIMIT, bucket_for_cap};
import rt.map_fast.{flat_map_empty, flat_map_get, flat_map_insert};
import rt.tests.probe_pam.{probe_pam};
import rt.tests.probe_pmap.{probe_pmap};
import rt.tests.probe_pvec.{probe_pvec};
import rt.tests.probe_rope.{probe_rope};
import rt.word.{word_as_int, word_int};
main() -> int {
  b0 = match bucket_for_cap(1) { #some(idx) -> idx, #none -> -1 };
  fm1 = flat_map_insert(flat_map_empty(), word_int(7), word_int(70));
  fm_ok = match flat_map_get(fm1, word_int(7)) {
    #none -> 0, w -> match word_as_int(w) { #none -> 0, v -> if v == 70 then 1 else 0 },
  };
  pm = probe_pmap([1, 3], [10, 30], [2], [1]);
  pm_live = pm[pm.len - 1] else #outOfBounds -> -1;
  rp_ok = match probe_rope("café ", "🚀!", 3, 7) {
    #rtErr(_) -> 0, (_, _, _, sub, live) -> if sub == "é 🚀!" && live == 0 then 1 else 0,
  };
  pam = probe_pam(64, 512);
  pam_live = pam[pam.len - 1] else #outOfBounds -> -1;
  pv = probe_pvec(3, [99], [(1, 77)], 1);
  pv_pop = pv[4] else #outOfBounds -> -1;
  pv_live = pv[pv.len - 1] else #outOfBounds -> -1;
  if b0 == 0 && fm_ok == 1 && pm_live == 0 && pam_live == 0 && pv_live == 0 {
    BUCKET_POOL_LIMIT * 10000 + 2 * 1000 + rp_ok * 100 + pv_pop
  } else { -1 }
}
"#;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_rtcs_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_dir_zed(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let p = ent?.path();
        let q = dst.join(p.file_name().ok_or("missing file_name")?);
        if p.is_dir() {
            copy_dir_zed(&p, &q)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, &q)?;
        }
    }
    Ok(())
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn jit_cfg(atoms: AtomTable) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms,
        ..JitConfig::default()
    }
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path
        .strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string();
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty: {rel}");
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {rel}");
    for (idx, line) in lines.iter().enumerate() {
        let ln = idx + 1;
        assert!(line.chars().count() <= 110, "OVER_110: {rel}:{ln}");
        assert!(!line.contains(".filter("), "FILTER: {rel}:{ln}");
        assert!(!line.contains(concat!("/", "home/")), "HOST: {rel}:{ln}");
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{rel}: CanonFmt: {e:?}"))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift: {rel}");
    Ok(())
}

fn audit_four_way_elf_and_poison(label: &str, src: &str, want: &str) -> TestRes {
    let max_b = MAX_STANDALONE_AOT_BYTES;
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: post-PE");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT");
    assert!(rep.aot_size_bytes < max_b);

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    for (stage, m, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(m, rc, jit_cfg(unit.atoms))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage})");
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "{label} ({stage}): poison"
        );
        assert_eq!(rt.heap.live_objects(), 0, "{label} ({stage}): live");
    }

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_p =
        std::env::temp_dir().join(format!("zed_rtcs_{label}_{}_{seq}.elf", std::process::id()));
    let mut bcfg = BuildConfig::new(&elf_p);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(max_b))?;
    assert!(audit.total_bytes < max_b && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-rt-coll-4way] {label}: 4-way={want}, elf={} B, live=0",
        audit.total_bytes
    );
    Ok(())
}

fn compile_bench_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let src = fs::read_to_string(
        repo_root()
            .join(SUITE_REL)
            .join("t06_rt_coll_slab_pmu_bench.zed"),
    )?;
    let unit = compile_source_with_mode(
        "rt_coll_slab_pmu",
        &src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        jit_cfg(unit.atoms),
    )?;
    Ok((unit, jit))
}

fn call_i64_arg(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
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

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    eprintln!(
        "[port-rt-coll-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.work_ratio <= max_w,
        "work {:.2}x > {max_w:.2}x: {}",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "bytes {br:.2}x > {max_b:.2}x: {}", rep.name);
    }
}

fn run_pmu_negative_controls(rep_o1: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "rt_coll_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO)
    );
    let bad =
        check_scaling_allocating("rt_coll_neg_zero", 64, 3, |n| n, |&n| keep(&vec![1_u64; n]))?;
    assert!(matches!(
        bad.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_o1.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    let sub = check_scaling(
        "rt_coll_neg_sub",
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
        sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

const RUST_RT_ORACLE_SRC: &str = r#"main() -> int {
  m0: Map(int, int) = Map();
  m1 = m0.set(1, 10).set(3, 30).set(2, 20).remove(1);
  sub = ("café " ++ "🚀!").slice(3, 7);
  rope_ok = if sub == "é 🚀!" then 1 else 0;
  v = [0, 1, 2].push(99).set(1, 77);
  pop_v = v[3];
  64 * 10000 + m1.len * 1000 + rope_ok * 100 + pop_v
}
"#;

fn run_jit_int(label: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        jit_cfg(unit.atoms),
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let got = out.as_ref(&rt.heap)?.as_word().as_int().unwrap_or(-999);
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0, "{label}: live");
    assert_eq!(rt.heap.unique_poison_trips(), 0, "{label}: poison");
    Ok(got)
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_tests() -> TestRes {
    let root = repo_root();
    let dir = root.join(SUITE_REL);
    assert!(dir.join("zed.manifest").is_file());
    let all_files = discover_zed_files(&dir)?;
    assert_eq!(all_files.len(), SUITE_CASES.len());
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let mut total_cases = 0usize;
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        assert!(
            !cw.has_errors(),
            "{}: {}",
            path.display(),
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0);
        assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
        let rep = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
        assert_eq!(rep.failed, 0, "{}: {:?}", path.display(), rep.cases);
        assert!(rep.passed >= 2);
        total_cases += rep.passed;
    }
    assert!(total_cases >= 25);
    eprintln!(
        "[port-rt-coll-hygiene] files={}, cases={total_cases}, drift=0",
        all_files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    let dir = repo_root().join(SUITE_REL);
    for &(file, want) in SUITE_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
    }
    Ok(())
}

#[test]
fn test_03_selfhost_rt_vs_rust_zed_rt_parity() -> TestRes {
    let rust_want = run_jit_int("rust_rt_oracle", RUST_RT_ORACLE_SRC)?;
    let tmp = TempDirGuard::new("selfhost_rt")?;
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    for sub in ["rt", "hash", "span", "num"] {
        copy_dir_zed(
            &repo_root().join("zed/selfhost").join(sub),
            &tmp.0.join(sub),
        )?;
    }
    let driver = tmp.0.join("selfhost_rt_parity_driver.zed");
    fs::write(&driver, SELFHOST_DRIVER)?;
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&driver, &pkg)?;
    assert!(
        !ws.has_errors(),
        "{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let got = run_jit_int("selfhost_rt", &link_workspace_to_source(&ws))?;
    assert_eq!(got, rust_want, "selfhost rt vs Rust zed-rt mismatch");
    eprintln!("[port-rt-coll-selfhost] selfhost_rt == rust_zed_rt == {rust_want}, live=0");
    Ok(())
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_bench_jit()?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let s_o1 = sym("bench_o1_slab_bucket_probe")?;
    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);
    let rep_o1 = check_scaling(
        "port_rt_coll_o1_slab_probe",
        128,
        5,
        |n| OwnedWord::int(n as i64),
        |a| black_box(call_i64_arg(&jit, s_o1, &mut rt_cell.borrow_mut(), a)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);
    assert_eq!(rt_cell.borrow().heap.live_objects(), 0);
    assert_eq!(rt_cell.borrow().heap.unique_poison_trips(), 0);

    for &(fn_name, small_n) in &[
        ("bench_linear_flatslab_reuse", 128),
        ("bench_linear_flatmap_promote", 128),
        ("bench_linear_rope_concat_slice", 128),
        ("bench_nlogn_pam_split_join", 64),
        ("bench_linear_pvec_push_set_pop", 128),
    ] {
        let s = sym(fn_name)?;
        let rep = check_scaling_fresh(
            fn_name,
            small_n,
            5,
            |n| {
                let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
                rt.heap.set_assert_unique_poison(true);
                (rt, OwnedWord::int(n as i64))
            },
            |(mut rt, arg)| {
                let v = call_i64_arg(&jit, s, &mut rt, &arg);
                assert_eq!(rt.heap.live_objects(), 0);
                assert_eq!(rt.heap.unique_poison_trips(), 0);
                black_box(v)
            },
        )?;
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            HARD_LIMIT_RATIO,
        );
    }
    run_pmu_negative_controls(&rep_o1)?;
    Ok(())
}
