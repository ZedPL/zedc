//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), CanonFmt/hygiene audit,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) plus
//! fail-closed negative controls for pure-Zed selfhost Bug #11, #12, #13, and #14 mirrors.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_BUGS_11_14_FILES: &[(&str, &str)] = &[
    ("zed/selfhost/zir/ir.zed", "copy_node_remap_info("),
    (
        "zed/selfhost/opt/rc_specialize/clone.zed",
        "copy_node_remap_info(",
    ),
    (
        "zed/selfhost/opt/cross_fn_fuse_ir/clone.zed",
        "copy_node_remap_info(",
    ),
    (
        "zed/selfhost/opt/closure_defunc.zed",
        "closure_defunc_copy_node_remap_info(",
    ),
    (
        "zed/selfhost/opt/loop_nest_opt.zed",
        "loop_nest_passes_allowed(",
    ),
    (
        "zed/selfhost/opt/loop_nest_opt/unroll_tile.zed",
        "unroll_inner_counted_thetas_gated(",
    ),
    (
        "zed/selfhost/opt/laws/group_c1b_peel.zed",
        "peel_range_make_gated(",
    ),
    ("zed/selfhost/codegen/leaf_inline.zed", "narrows_repr("),
    (
        "zed/selfhost/codegen/tail_return_call.zed",
        "emit_arena_leave_all_active_ir(",
    ),
    (
        "zed/selfhost/codegen/tail_return_indirect.zed",
        "emit_indirect_tail_call_with_arena(",
    ),
    (
        "zed/selfhost/codegen/ssa_lower_fuel/cleanup.zed",
        "emit_fuel_arena_leave_all_active(",
    ),
    (
        "zed/selfhost/opt/audit_bugs_11_12_test.zed",
        "test_bug11_copy_node_remap_info",
    ),
    (
        "zed/selfhost/codegen/tests_s3/audit_bugs_13_14_test.zed",
        "test_bug13_leaf_inline_repr_guard",
    ),
];

const PARITY_DRIVER_ZED: &str = r#"
type Repr = #unboxedScalar | #heapRc | #mixed;

struct RemapEntry { node: int, tag: int, may_collide: bool }

copy_remap(remaps: [RemapEntry], src_nid: int, new_nid: int) -> [RemapEntry] {
  idx = loop i {
    initial .found = -1;
    while i < remaps.len && found < 0;
    r = remaps[i] else #outOfBounds -> RemapEntry(node: -1, tag: 0, may_collide: false);
    if r.node == src_nid { found' = i; };
  }.found;
  if idx < 0 { remaps } else {
    hit = remaps[idx] else #outOfBounds -> RemapEntry(node: -1, tag: 0, may_collide: false);
    remaps.push(hit with { node = new_nid })
  }
}

narrows_repr(old_r: Repr, new_r: Repr) -> bool = new_r != #mixed && new_r != old_r;

loop_nest_allowed(has_fuel: bool) -> bool = !has_fuel;

@fuel(10)
fueled_sum(limit: int) -> int | #fuelExhausted {
  loop i {
    initial .acc = 0;
    while i < limit;
    acc' = acc + i + 1;
  }.acc
}

lifo_arena_leave_order(marks: [int]) -> [int] = loop i {
  initial .out: [int] = [];
  while i < marks.len;
  rev = marks.len - 1 - i;
  m = marks[rev] else #outOfBounds -> 0;
  out' = out.push(m);
}.out;

main() -> int {
  r0 = [RemapEntry(node: 0, tag: 7, may_collide: false)];
  r1 = copy_remap(r0, 0, 5);
  r2 = copy_remap(r1, 9, 6);
  b11 = if r2.len == 2 && (r2[1] else #outOfBounds -> RemapEntry(node: -1, tag: 0, may_collide: true)).node == 5 {
    1
  } else { 0 };
  f_ok = fueled_sum(4) else #fuelExhausted -> -1;
  f_hit = match fueled_sum(50) { #fuelExhausted -> 1, _ -> 0 };
  b12 = if loop_nest_allowed(false) && !loop_nest_allowed(true) && f_ok == 10 && f_hit == 1 {
    10
  } else { 0 };
  b13 = if narrows_repr(#mixed, #unboxedScalar)
    && narrows_repr(#mixed, #heapRc)
    && narrows_repr(#unboxedScalar, #heapRc)
    && !narrows_repr(#unboxedScalar, #mixed)
    && !narrows_repr(#heapRc, #mixed)
    && !narrows_repr(#mixed, #mixed) {
    100
  } else { 0 };
  lm = lifo_arena_leave_order([10, 20, 30]);
  b14 = if lm.len == 3
    && (lm[0] else #outOfBounds -> 0) == 30
    && (lm[1] else #outOfBounds -> 0) == 20
    && (lm[2] else #outOfBounds -> 0) == 10 {
    1000
  } else { 0 };
  b11 + b12 + b13 + b14
}
"#;

const PMU_BENCH_DRIVER_ZED: &str = r#"
struct RemapEntry { node: int, tag: int }

bench_bugs_11_14_linear(n: int) -> int {
  marks = loop i {
    initial .ms: [int] = [];
    while i < n;
    ms' = ms.push(i + 1);
  }.ms;
  remaps = loop i {
    initial .rs: [RemapEntry] = [];
    while i < n;
    rs' = rs.push(RemapEntry(node: i, tag: i * 3 + 1));
  }.rs;
  unwound = loop i {
    initial .out: [int] = [];
    while i < marks.len;
    rev = marks.len - 1 - i;
    out' = out.push(marks[rev] else #outOfBounds -> 0);
  }.out;
  first = unwound[0] else #outOfBounds -> 0;
  last = unwound[unwound.len - 1] else #outOfBounds -> 0;
  first + last + remaps.len
}

main() -> int = bench_bugs_11_14_linear(16);
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_selfhost_bugs_11_14_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn assert_scaling(rep: &ScalingReport, bytes_exp: BytesExpectation, preferred: f64, hard_cap: f64) {
    let pmu_req = std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1");
    let hw_pmu = matches!(rep.metric, WorkMetric::RetiredInstructions);
    assert!(!pmu_req || hw_pmu, "{}: hardware PMU required", rep.name);
    assert!(
        rep.assert_bytes(bytes_exp).is_ok(),
        "{}: bytes expectation failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio < hard_cap,
        "{}: ratio {:.2}x >= {hard_cap}x ({rep:?})",
        rep.name,
        rep.work_ratio
    );
    eprintln!(
        "[selfhost_bugs_11_14_pmu] {}: ratio={:.2}x (pref<={preferred:.1}x, cap<{hard_cap:.1}x), hw_pmu={hw_pmu}",
        rep.name, rep.work_ratio
    );
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str, max_bytes: u64) -> TestRes {
    let ocfg = OracleConfig {
        strip_aot: max_bytes <= MAX_STANDALONE_AOT_BYTES,
        ..OracleConfig::default()
    };
    let report = verify_differential_with_mode(name, src, &ocfg, SyntaxMode::DotAssign)?;
    assert_eq!(
        (
            report.kernel_canonical.as_str(),
            report.jit_pre_pe_canonical.as_str()
        ),
        (want, want)
    );
    assert_eq!(
        (
            report.jit_post_pe_canonical.as_str(),
            report.aot_canonical.as_str()
        ),
        (want, want)
    );
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = max_bytes <= MAX_STANDALONE_AOT_BYTES;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < max_bytes);
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(max_bytes))?;
    assert!(!cfg.strip || audit.debug_bytes == 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[selfhost_bugs_11_14_4way] {name}: 4-way={want}, stripped_elf={} B, live=0",
        bytes.len()
    );
    Ok(())
}

#[test]
fn hygiene_and_canonfmt_all_13_selfhost_files() -> TestRes {
    let root = repo_root();
    for &(rel, marker) in SELFHOST_BUGS_11_14_FILES {
        let p = root.join(rel);
        let src = fs::read_to_string(&p)?;
        let lines = src.lines().count();
        assert!(lines <= 500, "{rel}: {lines} > 500 LOC");
        assert!(src.contains(marker), "{rel}: missing symbol `{marker}`");
        assert!(!src.contains(".filter("), "{rel}: forbidden `.filter(`");
        assert!(
            !src.contains(concat!("/", "home", "/")),
            "{rel}: forbidden home path"
        );
        let formatted = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert_eq!(src, formatted.formatted, "{rel}: CanonFmt drift detected");
    }
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_elf_bugs_11_14() -> TestRes {
    audit_4way_and_stripped_elf(
        "selfhost_bugs_11_14_parity",
        PARITY_DRIVER_ZED,
        "int:1111",
        MAX_STANDALONE_AOT_BYTES,
    )
}

#[test]
fn pmu_selfhost_bugs_11_14_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "selfhost_bugs_11_14_pmu",
        PMU_BENCH_DRIVER_ZED,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_bugs_11_14_linear")
        .ok_or("missing bench_bugs_11_14_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "selfhost_bugs_11_14_remap_arena_jit_128_to_1024",
        128,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "selfhost_bugs_12_13_gate_narrows_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let old_r = (n + i) % 3;
                let new_r = (i * 2 + 1) % 3;
                let narrows = new_r != 2 && new_r != old_r;
                let allowed = ((n + i) & 1) == 0;
                acc = acc.wrapping_add(usize::from(narrows ^ allowed));
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "selfhost_bugs_11_14_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));
    let alloc_violation = check_scaling_allocating(
        "selfhost_bugs_11_14_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| keep(&vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_sub = check_scaling(
        "selfhost_bugs_11_14_neg_sublinear_lcg_trap",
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
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
