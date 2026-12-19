//! Pre-v0.0.1 pure-Zed selfhost deep closure audit for `zed/selfhost/opt/` Part A (`a*..l*`):
//! - Audits all 10 newly implemented/upgraded Part A modules (`fast_div_const`, `demanded_bits`,
//!   `dead_arg_elim`, `cse_record_len`, `gamma_hoist_sink`, `gamma_const_fold`, `loop_unroll`,
//!   `bounds_elim`, `certify_inline_sroa`, `assoc_tre`) plus Part A hygiene (`<= 500` LOC, `<= 110` cols,
//!   0 `.filter(`, 0 home-dir paths, 0 `CanonFmt(DotAssign)` drift).
//! - Proves 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`,
//!   `< 1 MB`, `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` and
//!   `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`).
//! - Proves Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
);

const PART_A_NEW_MODULES: &[&str] = &[
    "zed/selfhost/opt/deep_part_a_kernels.zed",
    "zed/selfhost/opt/fast_div_const.zed",
    "zed/selfhost/opt/demanded_bits.zed",
    "zed/selfhost/opt/dead_arg_elim.zed",
    "zed/selfhost/opt/cse_record_len.zed",
    "zed/selfhost/opt/gamma_hoist_sink.zed",
    "zed/selfhost/opt/gamma_const_fold.zed",
    "zed/selfhost/opt/loop_unroll.zed",
    "zed/selfhost/opt/bounds_elim.zed",
    "zed/selfhost/opt/certify_inline_sroa.zed",
    "zed/selfhost/opt/assoc_tre.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_opt_a_deep_{tag}_{}_{seq}", std::process::id()));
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

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in [
        "hash", "num", "span", "ds", "intern", "zir", "verify", "opt",
    ] {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut fids = Vec::with_capacity(names.len());
    for &fn_name in names {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{fn_name}`"))?,
        );
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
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
        rep.bytes_large,
    );
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: PMU required",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const DEEP_PARITY_SRC: &str = r#"
import opt.deep_part_a_kernels.{
  IdxInterval,
  assoc_tre_eval_1level_sum,
  assoc_tre_monoid_tag_eligible,
  bounds_elim_changed,
  bounds_elim_report_empty,
  bounds_interval_in_range,
  certify_within_growth_cap,
  compute_fast_div_const_plan,
  dead_arg_live_count,
  fast_div_eval_div,
  fast_div_eval_mod,
  gamma_prim_tag_is_total_pure,
  kb_from_bounds,
  kb_meet,
  kb_transfer_bitop,
  loop_unroll_default_config,
  proj_key_pack,
  static_gamma_arm,
};

main() -> int {
  p7 = compute_fast_div_const_plan(1000, 7);
  b0 = match p7 {
    #some(plan) -> fast_div_eval_div(plan, 100) == 14
      && fast_div_eval_mod(plan, 100, 7) == 2,
    #none -> false,
  };
  k1 = kb_from_bounds(0, 7);
  k2 = kb_from_bounds(0, 3);
  km = kb_meet(k1, k2);
  kt = kb_transfer_bitop(#bitAnd, km, k2);
  b1 = kt.zeros != 0 && kt.ones == 0;
  b2 = dead_arg_live_count(21, 5) == 3 && dead_arg_live_count(0, 4) == 0;
  b3 = proj_key_pack(#recordGet(12), 3) != proj_key_pack(#recordGet(12), 4)
    && proj_key_pack(#arrayLen, 3) != proj_key_pack(#strLen, 3);
  b4 = gamma_prim_tag_is_total_pure(0) && !gamma_prim_tag_is_total_pure(99);
  b5 = static_gamma_arm(#boolVal(true), 2) == 1
    && static_gamma_arm(#boolVal(false), 2) == 0;
  cfg_u = loop_unroll_default_config();
  b6 = cfg_u.enabled && cfg_u.max_body_nodes == 24 && cfg_u.max_unroll4_nodes == 12;
  iv_ok = IdxInterval(ok: true, lo: 0, hi: 9);
  iv_bad = IdxInterval(ok: true, lo: 0, hi: 10);
  b7 = !bounds_elim_changed(bounds_elim_report_empty())
    && bounds_interval_in_range(iv_ok, 10)
    && !bounds_interval_in_range(iv_bad, 10);
  b8 = certify_within_growth_cap(100, 100, 35) && !certify_within_growth_cap(100, 100, 36);
  b9 = assoc_tre_monoid_tag_eligible(0) && !assoc_tre_monoid_tag_eligible(9)
    && assoc_tre_eval_1level_sum(5, 10) == 25;
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    + (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)
    + (if b9 then 512 else 0)
}
"#;

const DEEP_PMU_SRC: &str = r#"
import opt.deep_part_a_kernels.{
  IdxInterval,
  KnownBits,
  assoc_tre_monoid_tag_eligible,
  bounds_interval_in_range,
  certify_within_growth_cap,
  compute_fast_div_const_plan,
  dead_arg_live_count,
  fast_div_eval_div,
  fast_div_eval_mod,
  gamma_prim_tag_is_total_pure,
  kb_from_bounds,
  kb_meet,
  kb_transfer_bitop,
  proj_key_pack,
  static_gamma_arm,
};

bench_deep_part_a_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  d = 3 + bitAnd(i, 7);
  x = i + 17;
  dv = match compute_fast_div_const_plan(x + 1, d) {
    #some(pl) -> fast_div_eval_div(pl, x) + fast_div_eval_mod(pl, x, d),
    #none -> 0,
  };
  pk = bitAnd(proj_key_pack(#recordGet(bitAnd(i, 3)), i), 255);
  ga = static_gamma_arm(#boolVal(bitAnd(i, 1) == 1), 2);
  br = if bounds_interval_in_range(IdxInterval(ok: true, lo: 0, hi: bitAnd(i, 7)), 8) then 1 else 0;
  gc = if certify_within_growth_cap(100, 100, bitAnd(i, 31)) then 1 else 0;
  gp = if gamma_prim_tag_is_total_pure(bitAnd(i, 15)) then 1 else 0;
  da = dead_arg_live_count(i, 8);
  at = if assoc_tre_monoid_tag_eligible(bitAnd(i, 7)) then 1 else 0;
  acc' = acc + bitAnd(dv + pk + ga + br + gc + gp + da + at, 255);
}.acc;

bench_deep_part_a_alloc_linear(n: int) -> int {
  kbs: [KnownBits] = for i in 0..<n {
    kb_from_bounds(0, bitAnd(i, 15))
  };
  rev: [int] = for i in 0..<kbs.len {
    k = kbs[kbs.len - 1 - i] else #outOfBounds -> kb_from_bounds(0, 1);
    bitAnd(kb_transfer_bitop(#bitAnd, kb_meet(k, k), k).zeros, 255)
  };
  loop i {
    initial .acc = 0;
    while i < rev.len;
    v = rev[i] else #outOfBounds -> 0;
    acc' = acc + v;
  }.acc
}

main() -> int = bench_deep_part_a_zero_alloc(8);
"#;

#[test]
fn selfhost_opt_part_a_deep_hygiene_and_exports() -> TestRes {
    let root = repo_root();
    for rel in PART_A_NEW_MODULES {
        let path = root.join(rel);
        let text = fs::read_to_string(&path)?;
        let lines: Vec<&str> = text.lines().collect();
        assert!(
            (150..=500).contains(&lines.len()),
            "{rel}: LOC {}",
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", idx + 1);
            assert!(!line.contains(".filter("), "{rel}:{} .filter(", idx + 1);
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{rel}:{} home path",
                idx + 1
            );
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "{rel}:{} brand",
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(canon.formatted, text, "{rel}: CanonFmt(DotAssign) drift");
    }
    eprintln!(
        "[opt_part_a_deep_hygiene] {} new/upgraded Part A modules verified: 0 issues",
        PART_A_NEW_MODULES.len()
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_a_deep_4way_parity_and_elf() -> TestRes {
    let linked = link_selfhost_entry("opt_part_a_deep_4way", DEEP_PARITY_SRC)?;
    let mut unit = compile_source_with_mode(
        "opt_part_a_deep_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep =
        verify_unit_differential("opt_part_a_deep_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:1023"), "mismatch: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "leak or poison trip after main()"
    );
    let tmp = TempDirGuard::new("opt_part_a_deep_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("opt_part_a_deep_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    eprintln!(
        "[4way+elf] selfhost_opt_part_a_deep: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_a_deep_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "opt_part_a_deep_pmu",
        DEEP_PMU_SRC,
        &[
            "bench_deep_part_a_zero_alloc",
            "bench_deep_part_a_alloc_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "opt_part_a_deep_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_alloc = check_scaling_allocating(
        "opt_part_a_deep_alloc_linear",
        512,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[1], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_alloc,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // Fail-closed negative controls: O(n^2) work, O(1) LCG work, and bytes expectation mismatch.
    let neg_quad = check_scaling(
        "neg_ctrl_deep_quadratic",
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
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_sub = check_scaling(
        "neg_ctrl_deep_sublinear",
        256,
        3,
        |n| n,
        |&_n| {
            let s = (0..64u64).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1)
            });
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
