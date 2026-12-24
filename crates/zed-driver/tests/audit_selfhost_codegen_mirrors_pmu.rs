//! Audit & parity suite for upgraded thin/model-only pure-Zed codegen mirrors across
//! `zed/selfhost/codegen/**/*.zed` (`docs/TODO.md §9`):
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero silent swallowers, preserved
//!    `//! Mirrors:`) and `CanonFmt(DotAssign)` 0-drift across all 18 upgraded modules.
//! 2. Rust <-> Zed behavioral parity & 4-way differential parity (`< 1 MB` stripped ELF, `0`
//!    compiler/debug/RPATH symbols, `ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`).
//! 3. Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x` preferred / `< 10.5x` hard cap,
//!    `BytesExpectation::{MustAllocate, ExpectZero}`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const UPGRADED_CODEGEN_MIRRORS: &[&str] = &[
    "zed/selfhost/codegen/ssa_o15b_push.zed",
    "zed/selfhost/codegen/ssa_o15b_fast.zed",
    "zed/selfhost/codegen/ssa_theta_fast_loop.zed",
    "zed/selfhost/codegen/ssa_flat_header_licm.zed",
    "zed/selfhost/codegen/quant_simd/ir_lut_base3.zed",
    "zed/selfhost/codegen/ssa_fast_loop_opt_simd.zed",
    "zed/selfhost/codegen/quant_simd/ir_bits_i8.zed",
    "zed/selfhost/codegen/ssa_str_scan.zed",
    "zed/selfhost/codegen/quant_simd/ir_lut.zed",
    "zed/selfhost/codegen/ssa_loop_prealloc.zed",
    "zed/selfhost/codegen/approx_math/ir_bilinear.zed",
    "zed/selfhost/codegen/ssa_fast_loop_opt_emit.zed",
    "zed/selfhost/codegen/ssa_flat_mut_licm.zed",
    "zed/selfhost/codegen/ssa_niche_pair.zed",
    "zed/selfhost/codegen/ssa_theta_dispatch.zed",
    "zed/selfhost/codegen/ssa_flat_mut_bce.zed",
    "zed/selfhost/codegen/ssa_flat_else.zed",
    "zed/selfhost/codegen/ssa_str_licm.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_codegen_mirrors_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import {
            if t.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        if t.starts_with("import ") {
            if !t.ends_with(';') {
                in_import = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut combined = String::new();
    for rel in rel_paths {
        combined.push_str(&strip_imports(&fs::read_to_string(root.join(rel))?));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_source_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{tag}] poison trip");

    let mut cfg = BuildConfig::new(temp_elf_path(tag));
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[codegen_4way] {tag}: 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        elf_bytes.len()
    );
    Ok(())
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[codegen_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work {:.2}x > 10.5x",
        rep.work_ratio
    );
    Ok(())
}

fn run_pmu_linear_bench(
    bench_name: &str,
    rel_paths: &[&str],
    driver: &str,
    entry_fn: &str,
    n_small: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let src = load_bundle(rel_paths, driver)?;
    let unit = compile_source_with_mode(
        bench_name,
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(entry_fn))
        .map(|(id, _)| id)
        .ok_or("missing bench entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let rep = check_scaling(bench_name, n_small, 5, IntFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let base_live = ctx.heap.live_objects();
        let out = jit
            .call_func_owned(fid, &mut ctx, &[&fx.arg])
            .unwrap_or_else(|_| OwnedWord::int(-1));
        let val = out.as_int().unwrap_or(-1);
        let _ = ctx.heap.release(out);
        assert!(val > 0);
        assert_eq!(ctx.heap.live_objects(), base_live);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
        black_box(val)
    })?;
    assert_pmu_linear(&rep, bytes)
}

/// 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero silent swallowers, preserved
///    `//! Mirrors:`) and `CanonFmt(DotAssign)` 0-drift across all 18 upgraded codegen mirrors.
#[test]
fn upgraded_codegen_mirrors_hygiene_and_canon_fmt() -> TestRes {
    let root = repo_root();
    let forbidden = [
        ".filter(",
        "else #outOfBounds",
        "else #notFound",
        "else #divByZero",
        "else _ ->",
    ];
    for rel in UPGRADED_CODEGEN_MIRRORS {
        let text = fs::read_to_string(root.join(rel))?;
        let line_count = text.lines().count();
        assert!(line_count <= 500, "{rel}: {line_count} lines (> 500)");
        assert!(text.contains("//! Mirrors:"), "{rel}: missing //! Mirrors:");
        for (idx, line) in text.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{}: {cols} cols (> 110)", idx + 1);
            for pat in forbidden {
                assert!(!line.contains(pat), "{rel}:{}: forbidden `{pat}`", idx + 1);
            }
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: CanonFmt failed: {e:?}"))?;
        assert_eq!(canon.formatted, text, "{rel}: not CanonFmt 0-drift");
    }
    eprintln!(
        "[codegen_hygiene] checked={}, over_500=0, over_110=0, zero_panic_violations=0, fmt_drift=0",
        UPGRADED_CODEGEN_MIRRORS.len()
    );
    Ok(())
}

/// 2. Rust <-> Zed behavioral parity and 4-way differential parity (`< 1 MB` stripped ELF)
///    for upgraded `ssa_str_scan.zed` and `ssa_niche_pair.zed`.
#[test]
fn rust_zed_str_scan_and_niche_pair_parity_four_way_elf() -> TestRes {
    let sentinel = 7i64;
    let atom_other = (11i64 << 1) | 1;
    let rust_bytes: Vec<i64> = (0..40)
        .map(|i| match i {
            21 => 34,
            35 => 92,
            _ => 65 + (i % 26),
        })
        .collect();
    let is_json_esc = |b: i64| b < 32 || b == 34 || b == 92;
    let rust_first = rust_bytes
        .iter()
        .position(|&b| is_json_esc(b))
        .unwrap_or(rust_bytes.len()) as i64;
    let rust_count = rust_bytes.iter().filter(|&&b| is_json_esc(b)).count() as i64;
    let expected = rust_first + rust_count + atom_other + sentinel + 24;

    let driver = r#"
main() -> int {
  bs = for i in 0..<40 {
    if i == 21 then 34 else if i == 35 then 92 else 65 + (i mod 26)
  };
  p_ref = scan_first_special_ref(bs, 0, #jsonPlain);
  p_simd = scan_first_special_tiered(bs, 0, #jsonPlain, true);
  p_swar = scan_first_special_tiered(bs, 0, #jsonPlain, false);
  cnt = count_special_bytes(bs, #jsonPlain, true);
  plan = plan_byte_scan(40, true);
  a0 = niched_atom_const(7, 7);
  a1 = niched_atom_const(11, 7);
  dec0 = match niched_decode_atom(a0, 7) { #some(x) -> x, #none -> -1 };
  rc_inc = match eval_niched_inc_rc(64, 3) { #inlineUpdate(n) -> n, _ -> -1 };
  rc_dec = match eval_niched_dec_rc(64, 3) { #inlineUpdate(n) -> n, _ -> -1 };
  if p_ref == p_simd
    && p_ref == p_swar
    && plan.simd_iters == 2
    && plan.swar_iters == 1
    && plan.scalar_tail == 0
    && a0 == 0
    && !niched_is_heap_ptr(a1)
    && niched_is_heap_ptr(64)
    && rc_inc == 4
    && rc_dec == 2 {
    p_simd + cnt + a1 + dec0 + niched_pair_node_bytes()
  } else {
    -1
  }
}
"#;
    let src = load_bundle(
        &[
            "zed/selfhost/codegen/ssa_str_scan.zed",
            "zed/selfhost/codegen/ssa_niche_pair.zed",
        ],
        driver,
    )?;
    audit_source_four_way_and_aot(&src, "codegen_str_scan_niche_pair", expected)
}

/// 3. Rust <-> Zed behavioral parity and 4-way differential parity (`< 1 MB` stripped ELF)
///    for upgraded `ssa_fast_loop_opt_simd.zed` and exact bilinear algebra parity.
#[test]
fn rust_zed_simd_and_bilinear_parity_four_way_elf() -> TestRes {
    let (re, im) = (7 * 5 - 3 * (-2), 7 * (-2) + 3 * 5);
    let (c00, c01, c10, c11) = (2 * 5 + 3 * 7, 2 * 6 + 3 * 8, 4 * 5 + 7, 4 * 6 + 8);
    let expected = re + im + c00 + c01 + c10 + c11 + 2;

    let driver = r#"
main() -> int {
  spec = LoopF64x2PairSpec(
    pred_count: 2,
    all_preds_jump: true,
    has_vec_backedge: true,
    body_packs_pair: true,
  );
  promos = plan_f64x2_promotions(6, [(0, 1), (2, 3), (1, 4)], spec);
  esc = eval_dual_escape_gt(12, 3, 10);
  fold = plan_dual_escape_fold(
    DualEscapeSpec(
      same_vec: true,
      same_cc: true,
      same_const_bits: true,
      mid1_single_pred: true,
      mid2_single_pred: true,
    ),
  );
  m1 = 7 * 5;
  m2 = 3 * (-2);
  m3 = (7 + 3) * (5 + (-2));
  re = m1 - m2;
  im = m3 - m1 - m2;
  s1 = 4 + 1;
  s2 = s1 - 2;
  s3 = 2 - 4;
  s4 = 3 - s2;
  t1 = 6 - 5;
  t2 = 8 - t1;
  t3 = 8 - 6;
  t4 = t2 - 7;
  p1 = 2 * 5;
  p2 = 3 * 7;
  p3 = s4 * 8;
  p4 = 1 * t4;
  p5 = s1 * t1;
  p6 = s2 * t2;
  p7 = s3 * t3;
  u1 = p1 + p2;
  u2 = p1 + p6;
  u3 = u2 + p7;
  u5 = u2 + p5 + p3;
  u6 = u3 - p4;
  u7 = u3 + p5;
  if promos.len == 2 && esc == #onlyLane0 && fold.eligible && fold.pruned_branches == 2 {
    re + im + u1 + u5 + u6 + u7 + promos.len
  } else {
    -1
  }
}
"#;
    let src = load_bundle(&["zed/selfhost/codegen/ssa_fast_loop_opt_simd.zed"], driver)?;
    audit_source_four_way_and_aot(&src, "codegen_simd_bilinear_parity", expected)
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` linear scaling (`MustAllocate`) on `ssa_str_scan.zed`.
#[test]
fn pmu_scaling_str_scan_alloc_linear() -> TestRes {
    let driver = r#"
bench_str_scan_linear(n: int) -> int {
  bs = for i in 0..<n {
    if (i mod 31) == 17 then 34 else 65 + (i mod 26)
  };
  count_special_bytes(bs, #jsonPlain, true) + scan_plain_prefix_len(bs, 0, #jsonPlain)
}
main() -> int = bench_str_scan_linear(64);
"#;
    run_pmu_linear_bench(
        "codegen_str_scan_tiered_linear",
        &["zed/selfhost/codegen/ssa_str_scan.zed"],
        driver,
        "bench_str_scan_linear",
        512,
        BytesExpectation::MustAllocate,
    )
}

/// 5. Core-0 Hardware-PMU `1x -> 8x` zero-alloc linear scaling (`ExpectZero`) on `ssa_niche_pair`.
#[test]
fn pmu_scaling_niche_pair_zero_alloc_linear() -> TestRes {
    let driver = r#"
bench_niche_pair_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  raw = niched_atom_const(i mod 16, 7);
  dec = match niched_decode_atom(raw, 7) { #some(x) -> x, #none -> 0 };
  rc1 = match eval_niched_inc_rc(64, (i mod 8) + 1) { #inlineUpdate(v) -> v, _ -> 0 };
  rc2 = match eval_niched_dec_rc(64, (i mod 8) + 2) { #inlineUpdate(v) -> v, _ -> 0 };
  acc' = acc + dec + rc1 + rc2;
}.acc;
main() -> int = bench_niche_pair_zero_alloc(16);
"#;
    run_pmu_linear_bench(
        "codegen_niche_pair_zero_alloc_linear",
        &["zed/selfhost/codegen/ssa_niche_pair.zed"],
        driver,
        "bench_niche_pair_zero_alloc",
        2048,
        BytesExpectation::ExpectZero,
    )
}

/// 6. Fail-closed negative controls proving `UnexpectedAllocation` and `WorkLimitExceeded` catch
///    regressions.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "codegen_neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "codegen_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
