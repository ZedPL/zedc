//! Idiomatic zero-magic audit for `zed/selfhost/opt/*.zed` (excluding `egraph/`):
//! hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 RC=2 `.set` fallbacks, 0 `CanonFmt`
//! drift), 4-way differential parity (`< 1 MB` stripped AOT ELF, `debug_bytes == 0`, 0 compiler
//! symbols, 0 RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`), and Core-0 PMU
//! `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_opt_id_{tag}_{}_{id}", std::process::id()));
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

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_opt_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "zir", "opt"] {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("_driver.zed");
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
        "[4way+elf] {tag}: {} ({} B)",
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
        let v = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        v
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU] {} ({:?}): w={:.2}x, b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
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
    let mut c0 = RtContext::new(DEFAULT_STACK_LIMIT);
    let in0 = u.build(f_mk, &mut c0, n1 as i64)?;
    let _ = u.call_w(f_run, &mut c0, &in0);
    c0.heap.release(in0)?;
    assert_eq!(c0.heap.live_objects(), 0);
    assert_eq!(c0.heap.unique_poison_trips(), 0);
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

fn has_rc2_set_fallback(src: &str) -> bool {
    let ls: Vec<&str> = src.lines().collect();
    ls.iter().enumerate().any(|(i, l)| {
        let t = l.trim();
        if t.starts_with("//") || !t.contains(".set(") {
            return false;
        }
        let w = format!("{t} {}", ls.get(i + 1).map(|s| s.trim()).unwrap_or(""));
        let lhs = w
            .split(".set(")
            .next()
            .unwrap_or("")
            .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("");
        !lhs.is_empty() && w.contains("else #outOfBounds ->") && w.ends_with(&format!("-> {lhs}"))
    })
}

#[test]
fn test_01_hygiene_zero_magic_loc_rc1_and_format() -> TestRes {
    let opt_dir = repo_root().join("zed/selfhost/opt");
    let mut entries: Vec<PathBuf> = fs::read_dir(&opt_dir)?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("zed"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "no opt/*.zed files found");
    for p in &entries {
        let rel = p.strip_prefix(repo_root())?.display().to_string();
        let src = fs::read_to_string(p)?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        assert!(!has_rc2_set_fallback(&src), "{rel}: RC=2 `.set` fallback");
        for (i, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{}: > 110 cols", i + 1);
        }
        let fmt =
            format_source_canonical_with_mode(zed_span::FileId(0), &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
    }
    for stem in [
        "bv_peephole",
        "cross_fn_fuse",
        "rec_fuse_analyze_effects",
        "quant_gemm_fuse",
        "intrinsic_vec",
        "inline_small",
        "fold_plan_exec_neumaier",
        "vmap_batch_lift",
        "online_reduce_fuse",
        "loop_record_sroa",
        "theta_unpack_state",
    ] {
        let rel = format!("zed/selfhost/opt/{stem}.zed");
        let src = fs::read_to_string(repo_root().join(&rel))?;
        let mut in_body = false;
        for (idx, line) in src.lines().enumerate() {
            let t = line.trim();
            if t.starts_with("struct ")
                || (t.contains('(') && t.contains("->") && !t.starts_with("//"))
            {
                in_body = true;
            }
            if in_body && !t.starts_with("//") {
                assert!(!t.contains("is int["), "{rel}:{}: raw `is int[`", idx + 1);
            }
        }
    }
    Ok(())
}

#[test]
fn test_02_four_way_core_opt_parity_and_elf() -> TestRes {
    let src = link_opt_driver(
        "idiom_opt_core",
        r#"
import opt.bv_peephole.{bvp_is_well_formed, bvp_lean_theorem, bvp_lhs_eval, bvp_rhs_eval};
import opt.bv_peephole.{bvp_select_div_const_refined, bvp_select_mul_const_shift_sub};
import opt.bv_peephole.{bvp_select_rem_const_refined};
import opt.cross_fn_fuse.{test_cross_fn_fuse};
import opt.fold_plan_exec_neumaier.{finalize_neumaier, neumaier_f64_tree_finish_pair};
import opt.fold_plan_exec_neumaier.{neumaier_f64_tree_new, neumaier_f64_tree_push};
import opt.inline_small.{inline_small_default_config};
import opt.loop_record_sroa.{MAX_RECORD_SROA_FIELDS, MAX_SROA_PASSES};
import opt.theta_unpack_state.{shape_is_valid};

main() -> int {
  ok_bv = match bvp_select_mul_const_shift_sub(5) {
    #mulLea(s) -> s == 2 && bvp_is_well_formed(#mulLea(shift: s))
      && bvp_lhs_eval(#mulLea(shift: s), 17, 0, false) == bvp_rhs_eval(#mulLea(shift: s), 17, 0, false)
      && bvp_lean_theorem(#mulLea(shift: s)) == "peep_mul_lea5",
    _ -> false,
  };
  r_d = bvp_select_div_const_refined(#euclid, 16, true, false);
  ok_div = match r_d { #divEuclidPow2Sar(k) -> k == 4, _ -> false };
  r_r = bvp_select_rem_const_refined(#signedTrunc, 8, true, false);
  ok_rem = match r_r { #sRemPow2NonNeg(k) -> k == 3, _ -> false };
  t1 = neumaier_f64_tree_push(neumaier_f64_tree_push(neumaier_f64_tree_new(), 1.5), 2.5);
  fp = neumaier_f64_tree_finish_pair(t1);
  cfg = inline_small_default_config();
  ok_rest = fp.has_pair && finalize_neumaier(fp.pair) == 4.0 && cfg.max_callee_nodes == 48
    && cfg.max_gamma_nodes == 4 && cfg.max_caller_growth == 2048
    && MAX_RECORD_SROA_FIELDS == 16 && MAX_SROA_PASSES == 4 && shape_is_valid(#record([10, 20]));
  if ok_bv && ok_div && ok_rem && ok_rest && test_cross_fn_fuse() then 4201 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_opt_core", &src, "int:4201")
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_opt_driver(
        "pmu_opt_core",
        r#"
import opt.bv_peephole.{bvp_rhs_eval, bvp_select_mul_const_shift_sub};
import opt.cross_fn_fuse.{FoldConsumerSpec, RangeProducerSpec};
import opt.cross_fn_fuse.{hoist_range_producer_to_fold, hoist_stateful_integrate_then_diff};
import opt.fold_plan_exec_neumaier.{finalize_neumaier, neumaier_f64_tree_finish_pair};
import opt.fold_plan_exec_neumaier.{neumaier_f64_tree_new, neumaier_f64_tree_push};

bench_bv_o1(n: int) -> int {
  base = n mod 64;
  loop i {
    initial .acc = 0;
    while i < 256;
    v = match bvp_select_mul_const_shift_sub((base + i) mod 16) {
      #none -> 0,
      rule -> match bvp_rhs_eval(rule, i + 1, 3, true) { #illFormed -> 0, x -> x },
    };
    acc' = acc + (v mod 17 else #divByZero -> 0);
  }.acc
}
bench_hoist_zero_ram(n: int) -> int = hoist_range_producer_to_fold(
  RangeProducerSpec(limit: n * 16, scale: 3, bias: 2, keep_even: true),
  FoldConsumerSpec(init_acc: 1, weight: 2, add_index: true),
);
mk_vec(n: int) -> [int] = loop i {
  initial .o: [int] = [];
  while i < n * 4;
  o' = o.push((i * 7 + 3) mod 19);
}.o;
run_stateful_hoist(xs: [int]) -> int = hoist_stateful_integrate_then_diff(xs).len;
run_neumaier(xs: [int]) -> int {
  t = loop i {
    initial .tr = neumaier_f64_tree_new();
    while i < xs.len;
    tr' = neumaier_f64_tree_push(tr, 1.0);
  }.tr;
  fp = neumaier_f64_tree_finish_pair(t);
  if fp.has_pair && finalize_neumaier(fp.pair) > 0.0 then xs.len else 0
}
"#,
    )?;
    let u = JitBench::compile("pmu_opt_core", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u.fid("bench_bv_o1")?;
    let r_o1 = check_scaling(
        "opt_bv_peephole_o1",
        64,
        5,
        |n| n as i64,
        |&n| u.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let f_hoist = u.fid("bench_hoist_zero_ram")?;
    let r_hoist = check_scaling(
        "opt_hoist_zero_ram_o_n",
        64,
        5,
        |n| n as i64,
        |&n| u.call_n(f_hoist, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_hoist,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    run_alloc_pmu(
        &u,
        ("mk_vec", "run_stateful_hoist", "opt_cross_fn_stateful_o_n"),
        64,
    )?;
    run_alloc_pmu(&u, ("mk_vec", "run_neumaier", "opt_neumaier_tree_o_n"), 64)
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
    Ok(())
}
