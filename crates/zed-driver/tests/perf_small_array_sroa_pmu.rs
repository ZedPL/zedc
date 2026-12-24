//! Non-Escaping Small `ArrayMake` SROA: 4-way `< 1 MB` stripped ELF parity,
//! soundness barriers (`#outOfBounds`, escaping/dynamic index, `@cryptosafe`),
//! Core-0 Hardware-PMU `1x -> 8x` scaling (`0 -> 0 B` on scalar tuple loops,
//! large heap + instruction reduction on `flatMap`), and all 3 fail-closed
//! negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::MiddleEndLevel::{Off, Release as Rel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

const SRC_SUM_PAIRS: &str = r#"
sum_pairs(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  p = [i, i * 2];
  a = p[0];
  b = p[1];
  acc' = acc + a + b + p.len;
}.acc;
main() -> int { sum_pairs(25) }
"#;

const SRC_DESTRUCT_4: &str = r#"
sum_quads(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  q = [i, i + 1, i + 2, i + 3];
  v0 = q[0];
  v2 = q[2];
  v3 = q[3];
  acc' = acc + v0 + v2 + v3 + q.len;
}.acc;
main() -> int { sum_quads(20) }
"#;

const SRC_COUNTED_THETA: &str = r#"
sum_small_inner(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  t = [i, i + 1, i + 2];
  sub = loop j {
    initial .s = 0;
    while j < 3;
    v = t[j];
    s' = s + v;
  }.s;
  acc' = acc + sub;
}.acc;
main() -> int { sum_small_inner(20) }
"#;

const SRC_FLATMAP_PAIRS: &str = r#"
flatmap_pairs_sum(n: int) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i);
  }.a;
  ys = xs.flatMap(x -> [x, x + 1]);
  loop i {
    initial .s = 0;
    while i < ys.len;
    v = ys[i];
    s' = s + v;
  }.s
}
main() -> int { flatmap_pairs_sum(25) }
"#;

const SRC_OOB_SEMANTICS: &str = r#"
check_oob(x: int) -> int {
  a = [x, x + 10, x + 20];
  ok = a[1];
  hi = a[5] else #outOfBounds -> -99;
  lo = a[-1] else #outOfBounds -> -77;
  ok + hi + lo + a.len
}
main() -> int { check_oob(7) }
"#;

const SRC_ESCAPE_AND_DYN: &str = r#"
local make_pair(x: int) -> [int] = [x, x + 5, x + 10];
run_dyn(n: int) -> int {
  arr = make_pair(n);
  idx = n - (n / 3) * 3;
  v = arr[idx] else #outOfBounds -> -1;
  v + arr.len
}
main() -> int { run_dyn(10) }
"#;

const SRC_CRYPTOSAFE_BARRIER: &str = r#"
@cryptosafe
crypto_arr(n: int[1..=32]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  p = [i, i + 1];
  v = p[0];
  acc' = acc + v;
}.acc;
main() -> int { crypto_arr(10) }
"#;

fn count_array_makes_in_func(
    module: &ZirModule,
    func_name: &str,
    interner: &zed_intern::Interner,
) -> usize {
    let Some(sym) = interner.get(func_name) else {
        return usize::MAX;
    };
    let Some((_, func)) = module.funcs.iter_enumerated().find(|(_, f)| f.name == sym) else {
        return usize::MAX;
    };
    let mut stack = vec![func.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if node.kind == NodeKind::Prim(PrimOp::ArrayMake) {
                count += 1;
            }
            match node.kind {
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    count
}

fn compile_jit(
    tag: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
) -> Result<(JitModule, zed_intern::SymId, zed_intern::SymId, usize), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let makes = count_array_makes_in_func(&res.residual_module, fn_name, &unit.interner);
    let sym = unit.interner.get(fn_name).ok_or("missing target symbol")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym, main_sym, makes))
}

fn assert_4way_parity_and_bound(
    tag: &str,
    src: &str,
    target_fn: &str,
    max_array_makes: usize,
    expected: i64,
) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"), "[{tag}]");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let (jit, _, main_sym, makes) = compile_jit(tag, src, target_fn, Rel)?;
    assert!(
        makes <= max_array_makes,
        "[{tag}] {makes} > {max_array_makes} ArrayMake"
    );
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak in JIT");
    assert_eq!(val, Some(expected), "[{tag}] JIT value mismatch");
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[small_array_sroa_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn run_jit_pmu_scaling(
    tag: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
    fresh_ctx: bool,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (jit, sym, _, _) = compile_jit(tag, src, fn_name, level)?;
    let report = check_scaling(tag, 1_000, 5, RtFixture::new, |fx| {
        let mut fresh = fresh_ctx.then(|| RtContext::new(DEFAULT_STACK_LIMIT));
        let mut slot = (!fresh_ctx).then(|| fx.ctx.borrow_mut());
        let Some(ctx) = fresh.as_mut().or(slot.as_deref_mut()) else {
            return 0;
        };
        let arg = OwnedWord::int(fx.n);
        let out = match jit.call_by_name_owned(sym, ctx, &[&arg]) {
            Ok(v) => v,
            Err(e) => {
                assert_eq!(format!("{e}"), "", "{tag}: JIT call failed");
                return 0;
            }
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak");
        black_box(v.cast_unsigned())
    })?;
    Ok(report)
}

fn run_jit_heap_allocs(
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
    n: i64,
) -> Result<u64, Box<dyn Error>> {
    let (jit, sym, _, _) = compile_jit("heap_check", src, fn_name, level)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(n);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
    let allocs = ctx.heap.stats().total_allocs;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in heap check");
    Ok(allocs)
}

#[test]
fn small_array_sroa_4way_differential_parity_all_workloads() -> TestRes {
    let cases = [
        ("sum_pairs", SRC_SUM_PAIRS, "sum_pairs", 0, 950),
        ("destruct_4", SRC_DESTRUCT_4, "sum_quads", 0, 750),
        (
            "counted_theta",
            SRC_COUNTED_THETA,
            "sum_small_inner",
            0,
            630,
        ),
        (
            "flatmap_pairs",
            SRC_FLATMAP_PAIRS,
            "flatmap_pairs_sum",
            3,
            625,
        ),
    ];
    for (tag, src, f, max_m, exp) in cases {
        assert_4way_parity_and_bound(tag, src, f, max_m, exp)?;
    }
    Ok(())
}

#[test]
fn small_array_sroa_soundness_barriers() -> TestRes {
    for (tag, src, exp) in [
        ("oob_semantics", SRC_OOB_SEMANTICS, "int:-156"),
        ("escape_dyn", SRC_ESCAPE_AND_DYN, "int:18"),
        ("crypto_arr", SRC_CRYPTOSAFE_BARRIER, "int:45"),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, exp, "[{tag}]");
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    }
    let (_, _, _, crypto_makes) =
        compile_jit("crypto_arr", SRC_CRYPTOSAFE_BARRIER, "crypto_arr", Rel)?;
    assert!(
        crypto_makes >= 1,
        "@cryptosafe loop must preserve ArrayMake barrier"
    );
    Ok(())
}

#[test]
fn pmu_small_array_sroa_zero_alloc_and_flatmap_scaling() -> TestRes {
    for (tag, src, fn_name) in [
        ("sroa_sum_pairs_0B_1k_to_8k", SRC_SUM_PAIRS, "sum_pairs"),
        ("sroa_destruct_4_0B_1k_to_8k", SRC_DESTRUCT_4, "sum_quads"),
        (
            "sroa_counted_theta_0B_1k_to_8k",
            SRC_COUNTED_THETA,
            "sum_small_inner",
        ),
    ] {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, Rel, false)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }
    let r_pairs_rel =
        run_jit_pmu_scaling("sroa_pairs_rel", SRC_SUM_PAIRS, "sum_pairs", Rel, false)?;
    let r_pairs_off =
        run_jit_pmu_scaling("sroa_pairs_off", SRC_SUM_PAIRS, "sum_pairs", Off, false)?;
    let off_allocs = run_jit_heap_allocs(SRC_SUM_PAIRS, "sum_pairs", Off, 1_000)?;
    let rel_allocs = run_jit_heap_allocs(SRC_SUM_PAIRS, "sum_pairs", Rel, 1_000)?;
    eprintln!(
        "[small_array_sroa_pmu] sum_pairs Rel vs Off @8k: work={} vs {} ({:.2}x), allocs@1k={} vs {}",
        r_pairs_rel.work_large,
        r_pairs_off.work_large,
        r_pairs_off.work_large as f64 / r_pairs_rel.work_large.max(1) as f64,
        rel_allocs,
        off_allocs
    );
    assert_eq!(rel_allocs, 0);
    assert!(off_allocs >= 1_000);
    assert!(r_pairs_rel.work_large * 4 < r_pairs_off.work_large);

    let (fm_src, fm_fn) = (SRC_FLATMAP_PAIRS, "flatmap_pairs_sum");
    let r_fm_rel = run_jit_pmu_scaling("sroa_flatmap_rel", fm_src, fm_fn, Rel, true)?;
    let r_fm_off = run_jit_pmu_scaling("sroa_flatmap_off", fm_src, fm_fn, Off, true)?;
    r_fm_rel.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&r_fm_rel, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    let fm_off = run_jit_heap_allocs(SRC_FLATMAP_PAIRS, "flatmap_pairs_sum", Off, 1_000)?;
    let fm_rel = run_jit_heap_allocs(SRC_FLATMAP_PAIRS, "flatmap_pairs_sum", Rel, 1_000)?;
    eprintln!(
        "[sroa_pmu] flatmap Rel/Off @8k: work={} vs {} ({:.2}x), allocs={} vs {} ({:.1}x)",
        r_fm_rel.work_large,
        r_fm_off.work_large,
        r_fm_off.work_large as f64 / r_fm_rel.work_large.max(1) as f64,
        fm_rel,
        fm_off,
        fm_off as f64 / fm_rel.max(1) as f64
    );
    assert!(fm_rel * 10 < fm_off);
    assert!(r_fm_rel.work_large * 2 < r_fm_off.work_large);
    Ok(())
}

#[test]
fn pmu_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 20.0));

    let alloc_rep = check_scaling(
        "neg_ctrl_alloc",
        64,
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

    let sub_rep = check_scaling(
        "neg_ctrl_sublinear_lcg",
        1_000,
        5,
        |n| n,
        |&n| {
            let mut s = (n as u64).wrapping_mul(6364136223846793005).wrapping_add(1);
            for _ in 0..16 {
                s = black_box(
                    s.wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407),
                );
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { work_ratio, .. }) if work_ratio < 2.0
    ));
    Ok(())
}
