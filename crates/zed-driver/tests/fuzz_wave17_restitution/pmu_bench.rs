//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks for Wave 17 `OutcomeDisjointRestitution`
//! & Perceus reuse:
//! 1. `ExpectZero` unique `Vec(int)` `xs.set(i, v) else #outOfBounds -> xs` in-place reuse loop
//!    (`call_func_move` + `check_scaling_fresh`, zero heap allocation during measured window).
//! 2. `MustAllocate` shared (`rc >= 2`) `Vec(int)` COW clone `1x -> 8x` linear scaling.
//! 3. `O(1)` `ExpectZero` out-of-bounds restitution on `N` vs `8N` vector (`<= 1.5x` work).
//! 4. `Map` checked update restitution `1x -> 8x` linear loop.
//! 5. Fail-closed negative controls proving every gate (`O(n^2)`, `ExpectZero`, `MustAllocate`,
//!    and invalid Zed program) can fail.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitArg, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, verify_program_4way};
use super::prng::FuzzProgram;

const SRC_PMU_RESTITUTE: &str = r#"
make_vec(n: int[0..=100000]) -> Vec(int) = for i in 0..<n { i * 3 + 1 };

bench_unique_set_restitute(xs: Vec(int), n: int[0..=200000]) -> int = {
  fin = loop i {
    initial .cur = xs;
    while i < n;
    idx = (i mod 20) - 2;
    cur' = cur.set(idx, i * 7 + 1) else #outOfBounds -> cur;
  }.cur;
  a = fin[0] else #outOfBounds -> 0;
  b = fin[15] else #outOfBounds -> 0;
  a + b
};

bench_oob_restitute_o1(xs: Vec(int)) -> int = {
  kept = xs.set(-1, 999) else #outOfBounds -> xs;
  kept2 = kept.set(kept.len + 5, 888) else #outOfBounds -> kept;
  a = kept2[0] else #outOfBounds -> 0;
  b = kept2[kept2.len - 1] else #outOfBounds -> 0;
  a + b + kept2.len
};

local empty_snaps() -> Vec(Vec(int)) = [];

local set_or_keep(xs: Vec(int), idx: int, v: int) -> Vec(int) =
  xs.set(idx, v) else #outOfBounds -> xs;

bench_shared_cow_linear(orig: Vec(int), n: int[0..=50000]) -> int = {
  st = loop i {
    initial .acc = 0;
    initial .snaps = empty_snaps();
    while i < n;
    idx = (i mod 36) - 2;
    cow = set_or_keep(orig, idx, i * 5 + 1);
    v = cow[0] else #outOfBounds -> 0;
    acc' = acc + v;
    snaps' = snaps.push(cow);
  };
  o = orig[0] else #outOfBounds -> 0;
  st.acc + o + st.snaps.len
};

local map_upd_checked(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m { m.set(k, v) } else { #notFound };

bench_map_restitute_linear(n: int[0..=50000]) -> int = {
  fin = loop i {
    initial .m = Map((0, 1), (1, 2), (2, 3), (3, 4));
    while i < n;
    k = i mod 8;
    m' = map_upd_checked(m, k, i * 3 + 1) else #notFound -> m;
  }.m;
  v0 = fin[0] else #notFound -> 0;
  v3 = fin[3] else #notFound -> 0;
  v0 + v3
};

main() -> int =
  bench_unique_set_restitute(make_vec(16), 32)
    + bench_oob_restitute_o1(make_vec(16))
    + bench_shared_cow_linear(make_vec(32), 16)
    + bench_map_restitute_linear(16);
"#;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn compile_pmu_module(
    name: &str,
    src: &str,
) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU restitution compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    assert!(
        res.residual_rc_plan.restitute_count() >= 3,
        "expected >= 3 Restitute ops in PMU module, got {}",
        res.residual_rc_plan.restitute_count()
    );
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn check_pmu_metric(rep: &ScalingReport) {
    if std::env::var(zed_benchkit::REQUIRE_PMU_ENV).as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: Option<BytesExpectation>,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    check_pmu_metric(rep);
    if let Some(exp) = bytes_exp {
        rep.assert_bytes(exp)?;
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn bench_unique_expect_zero(
    jit: &JitModule,
    f_mk: FuncId,
    f_uniq: FuncId,
    ctx: &RefCell<RtContext>,
) -> Result<ScalingReport, Box<dyn Error>> {
    let small_n = 1024usize;
    let vec_len = OwnedWord::int(16);
    let r = check_scaling_fresh(
        "wave17_unique_restitute_inplace_zero_alloc",
        small_n,
        5,
        |n| {
            let mut rt = ctx.borrow_mut();
            let xs = match jit.call_func_owned(f_mk, &mut rt, &[&vec_len]) {
                Ok(w) => w,
                Err(_) => OwnedWord::unit(),
            };
            (xs, OwnedWord::int(n as i64))
        },
        |(xs, n_arg)| {
            let mut rt = ctx.borrow_mut();
            let mut args = [JitArg::Move(xs), JitArg::Borrow(&n_arg)];
            let out = jit.call_func_move(f_uniq, &mut rt, &mut args);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_eq!(ctx.borrow().heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r,
        Some(BytesExpectation::ExpectZero),
        LINEAR_CAP,
        LINEAR_CAP,
    )?;
    Ok(r)
}

fn bench_oob_o1_expect_zero(
    jit: &JitModule,
    f_mk: FuncId,
    f_o1: FuncId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let r_o1 = check_scaling_fresh(
        "wave17_oob_restitute_o1_zero_alloc",
        1024,
        5,
        |n| {
            let mut rt = ctx.borrow_mut();
            let n_word = OwnedWord::int(n as i64);
            match jit.call_func_owned(f_mk, &mut rt, &[&n_word]) {
                Ok(w) => w,
                Err(_) => OwnedWord::unit(),
            }
        },
        |xs| {
            let mut rt = ctx.borrow_mut();
            let mut args = [JitArg::Move(xs)];
            let out = jit.call_func_move(f_o1, &mut rt, &mut args);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_eq!(ctx.borrow().heap.unique_poison_trips(), 0);
    eprintln!(
        "[PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        r_o1.name,
        r_o1.metric,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    check_pmu_metric(&r_o1);
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_o1.work_ratio <= 1.5,
        "O(1) OOB restitution work ratio {:.2}x > 1.5x",
        r_o1.work_ratio
    );
    Ok(())
}

fn bench_shared_cow_must_allocate(
    jit: &JitModule,
    f_mk: FuncId,
    f_cow: FuncId,
) -> Result<ScalingReport, Box<dyn Error>> {
    let small_n = 256usize;
    let vec_len = OwnedWord::int(32);
    let r_cow = check_scaling_fresh(
        "wave17_shared_cow_restitute_linear",
        small_n,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            let orig = match jit.call_func_owned(f_mk, &mut rt, &[&vec_len]) {
                Ok(w) => w,
                Err(_) => OwnedWord::unit(),
            };
            (rt, orig, OwnedWord::int(n as i64))
        },
        |(mut rt, orig, n_arg)| {
            let out = jit.call_func_owned(f_cow, &mut rt, &[&orig, &n_arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            let _ = rt.heap.release(orig);
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            black_box(val)
        },
    )?;
    log_and_assert_linear(
        &r_cow,
        Some(BytesExpectation::MustAllocate),
        LINEAR_CAP,
        HARD_LIMIT_RATIO,
    )?;
    Ok(r_cow)
}

/// Runs all Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, interner) = compile_pmu_module("wave17_pmu_restitute.zed", SRC_PMU_RESTITUTE)?;
    let f_mk = lookup_fn(&jit, &interner, "make_vec")?;
    let f_uniq = lookup_fn(&jit, &interner, "bench_unique_set_restitute")?;
    let f_o1 = lookup_fn(&jit, &interner, "bench_oob_restitute_o1")?;
    let f_cow = lookup_fn(&jit, &interner, "bench_shared_cow_linear")?;
    let f_map = lookup_fn(&jit, &interner, "bench_map_restitute_linear")?;

    let mut rt_init = RtContext::new(DEFAULT_STACK_LIMIT);
    rt_init.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt_init);

    // 1. ExpectZero: unique Vec(int) `xs.set(idx, v) else #outOfBounds -> xs` in-place reuse.
    let r_zero = bench_unique_expect_zero(&jit, f_mk, f_uniq, &ctx)?;

    // 2. O(1) ExpectZero: OOB restitution on N vs 8N vector (`<= 1.5x`).
    bench_oob_o1_expect_zero(&jit, f_mk, f_o1, &ctx)?;

    // 3. MustAllocate: shared (`rc >= 2`) Vec COW `1x -> 8x` linear cloning.
    let r_cow = bench_shared_cow_must_allocate(&jit, f_mk, f_cow)?;

    // 4. Linear `Map` checked update restitution loop.
    let _r_map = bench_map_linear(&jit, f_map, &ctx, 512)?;

    run_negative_controls(&r_zero, &r_cow)
}

fn bench_map_linear(
    jit: &JitModule,
    func: FuncId,
    ctx: &RefCell<RtContext>,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let report = check_scaling(
        "wave17_map_checked_restitute_linear",
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            let mut rt = ctx.borrow_mut();
            let out = jit.call_func_owned(func, &mut rt, &[arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.borrow().heap.unique_poison_trips(), 0);
    log_and_assert_linear(&report, None, HARD_LIMIT_RATIO, HARD_LIMIT_RATIO)?;
    Ok(report)
}

fn run_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    // Negative control 1: synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave17_neg_ctrl_quadratic",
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
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {neg_quad:?}"
    );

    // Negative control 2: MustAllocate report MUST fail ExpectZero; ExpectZero MUST fail MustAllocate.
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating COW workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "zero-alloc unique Perceus reuse workload unexpectedly passed MustAllocate"
    );

    // Negative control 3: invalid Zed source MUST fail closed in 4-way verifier.
    let bad_prog = FuzzProgram {
        tag: "wave17_neg_ctrl_bad_restitute".to_owned(),
        category: "neg_ctrl",
        source: "main() -> int = [1, 2].set(\"bad_idx\", 3) else #outOfBounds -> 0;".to_owned(),
        min_restitute: 0,
        min_dismantle: 0,
        audit_elf_deep: false,
    };
    assert!(
        verify_program_4way(&bad_prog).is_err(),
        "invalid restitution type program unexpectedly passed 4-way verifier"
    );

    eprintln!("[wave17-neg-ctrl] 4/4 fail-closed negative controls verified PASS");
    Ok(())
}
