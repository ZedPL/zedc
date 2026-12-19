//! Idiomatic zero-magic, constant-map/BiMap & docstring audit for `zed/selfhost/check/` (Part 3: q-z):
//! `OVER_500 = 0`, `OVER_110 = 0`, 0-drift `CanonFmt(DotAssign)`, 4-way differential parity
//! (`< 1 MB` stripped AOT ELF, `0` compiler symbols/DWARF/RPATH, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files,
    format_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_chk_p3_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_selfhost_driver(
    tag: &str,
    rel_files: &[&str],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    let sh = repo_root().join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), dir.0.join("zed.manifest"))?;
    for &rel in rel_files {
        let src = sh.join(rel);
        let dst = dir.0.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::copy(&src, &dst)?;
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::int(n);
        self.jit
            .call_func_owned(fid, ctx, &[&arg])
            .map_err(|e| format!("setup failed: {e:?}").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

fn run_alloc_pmu(u: &JitBench, (mk_fn, run_fn, tag): (&str, &str, &str), n1: usize) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_in = u.build(f_mk, &mut check_ctx, n1 as i64)?;
    let _ = u.call_w(f_run, &mut check_ctx, &check_in);
    check_ctx.heap.release(check_in)?;
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let inp = u
                .build(f_mk, &mut c, n as i64)
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, inp)
        },
        |(mut c, inp)| {
            let v = u.call_w(f_run, &mut c, &inp);
            let _ = c.heap.release(inp);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

fn is_qz_child(path: &Path, check_root: &Path) -> bool {
    path.strip_prefix(check_root)
        .ok()
        .and_then(|rel| rel.components().next())
        .and_then(|c| c.as_os_str().to_str())
        .and_then(|s| s.chars().next())
        .is_some_and(|ch| ('q'..='z').contains(&ch.to_ascii_lowercase()))
}

#[test]
fn test_01_hygiene_loc_cols_fmt_across_qz_slice() -> TestRes {
    let root = repo_root();
    let check_root = root.join("zed/selfhost/check");
    let mut count = 0usize;
    for path in discover_zed_files(&check_root)? {
        if !is_qz_child(&path, &check_root) {
            continue;
        }
        let src = fs::read_to_string(&path)?;
        let rel = path.strip_prefix(&root)?.to_string_lossy().to_string();
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        assert!(
            !src.contains(concat!("/", "home", "/")),
            "{rel}: contains host home path"
        );
        for (i, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: exceeds 110 cols",
                i + 1
            );
        }
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
        count += 1;
    }
    assert!(count >= 300, "expected >= 300 q-z check files, got {count}");
    Ok(())
}

const CORE_FILES: &[&str] = &[
    "ds/bit_ops.zed",
    "ds/id.zed",
    "intern/error.zed",
    "intern/interner.zed",
    "span/types.zed",
    "check/shared_s1/arr.zed",
    "check/s5a_core/arr.zed",
    "check/taint/lattice_a.zed",
    "check/taint/param_mask.zed",
    "check/theories/expr.zed",
];

#[test]
fn test_02_four_way_bimap_and_taint_bits_parity_and_elf() -> TestRes {
    let src = link_selfhost_driver(
        "idiom_p3_bimap",
        CORE_FILES,
        r#"
import check.s5a_core.arr.{s5a_edit_distance_small};
import check.taint.lattice_a.{max_taint_labels, taint_set_bit, taint_set_eq, taint_set_is_clean};
import check.taint.param_mask.{param_mask_contains, param_mask_single};
import check.theories.expr.{theory_binop_tag, theory_unop_tag};

main() -> int {
  u_sum = theory_unop_tag(#neg) + theory_unop_tag(#not) + theory_unop_tag(#abs);
  b_sum = theory_binop_tag(#add) + theory_binop_tag(#mul) + theory_binop_tag(#implies);
  t0 = taint_set_bit(0);
  t60 = taint_set_bit(60);
  t125 = taint_set_bit(125);
  t_oob = taint_set_bit(128);
  pm = param_mask_single(65);
  d_ok = s5a_edit_distance_small("alpha", "alhpa") == 2 && s5a_edit_distance_small("a", "abcd") == 3;
  ok1 = u_sum == 3 && b_sum == 15;
  ok2 = max_taint_labels() == 128 && !taint_set_is_clean(t0) && !taint_set_is_clean(t60)
    && !taint_set_is_clean(t125) && taint_set_is_clean(t_oob) && !taint_set_eq(t0, t60);
  ok3 = param_mask_contains(pm, 65) && !param_mask_contains(pm, 64) && d_ok;
  if ok1 && ok2 && ok3 then 5301 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_p3_bimap", &src, "int:5301")
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_selfhost_driver(
        "pmu_p3_core",
        CORE_FILES,
        r#"
import check.s5a_core.arr.{s5a_edit_distance_small};
import check.taint.lattice_a.{taint_set_bit, taint_set_is_clean};
import check.taint.param_mask.{param_mask_contains, param_mask_single};
import check.theories.expr.{theory_binop_tag, theory_unop_tag};

bench_o1_bimap(n: int) -> int {
  seed = n mod 128;
  loop i {
    initial .acc = 0;
    while i < 256;
    b = taint_set_bit((seed + i) mod 128);
    acc' = acc + theory_binop_tag(#implies) + theory_unop_tag(#abs)
      + if taint_set_is_clean(b) then 0 else 1;
  }.acc
}

mk_indices(n: int) -> [int] = loop i {
  initial .out: [int] = [];
  while i < n;
  out' = out.push(60 + (i mod 64));
}.out;

run_param_masks(xs: [int]) -> int = loop i {
  initial .acc = 0;
  while i < xs.len;
  idx = xs[i] else #outOfBounds -> 0;
  pm = param_mask_single(idx);
  acc' = acc + if param_mask_contains(pm, idx) then 1 else 0;
}.acc;

mk_words(n: int) -> [Utf8String] = loop i {
  initial .out: [Utf8String] = [];
  while i < n;
  out' = out.push(if i mod 2 == 0 then "alpha" else "alhpa");
}.out;

run_edit_dist(ws: [Utf8String]) -> int = loop i {
  initial .acc = 0;
  while i < ws.len;
  w = ws[i] else #outOfBounds -> "";
  acc' = acc + s5a_edit_distance_small(w, "alpha");
}.acc;
"#,
    )?;
    let bench = JitBench::compile("pmu_p3_core", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = bench.fid("bench_o1_bimap")?;
    let r_o1 = check_scaling(
        "p3_bimap_taint_o1",
        64,
        5,
        |n| n as i64,
        |&n| bench.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;
    run_alloc_pmu(
        &bench,
        ("mk_indices", "run_param_masks", "p3_param_mask_o_n"),
        64,
    )?;
    run_alloc_pmu(
        &bench,
        ("mk_words", "run_edit_dist", "p3_edit_dist_o_n"),
        64,
    )
}

#[test]
fn test_04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as i64)
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let lin = check_scaling(
        "neg_linear_not_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..(n * 16) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    let sub = check_scaling(
        "neg_sub_not_linear",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut x = (n as u64)
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            for _ in 0..128 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(x as i64)
        },
    )?;
    assert!(
        sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}
