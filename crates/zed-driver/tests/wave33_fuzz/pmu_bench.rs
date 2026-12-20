//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for `03-03 §3.4.1` collection queries (`.where`/`.whereMap`/`.count`/`.any`/`.all`/`.none`,
//! `.partition`/`.takeWhile`/`.dropWhile`/`.span`, `.windows`/`.chunks`/`.distinct`/`.frequencies`,
//! `.find`/`.findLast`/`.findMap`/`.minBy`/`.maxBy`/`.topK`, and `O(1)` `&&&`/`|||` short-circuit)
//! with `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`, `live_objects() == 0`),
//! `call_func_owned` via `residual_module.funcs`, `atoms: unit.atoms`, and fail-closed
//! negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    WorkMetric, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::TestRes;

const ALLOC_SMALL_N: usize = 256;
const O1_SMALL_N: usize = 128;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
build_arr(n: int) -> [int] =
    for i in 0..<n { ((i * 37 + 11) mod 97) - 30 };

bench_where_quantifiers(n: int) -> int = {
    xs = build_arr(n);
    w = xs.where(v -> v > 0);
    wm = xs.whereMap(v -> if (v mod 3) == 0 { v * 2 + 1 } else { #none });
    c = xs.count(v -> v >= 10);
    a = if xs.any(v -> v > 50) { 1 } else { 0 };
    b = if xs.all(v -> v > -100) { 1 } else { 0 };
    d = if xs.none(v -> v > 999) { 1 } else { 0 };
    w.len + wm.fold(0, (acc, x) -> acc + x) + c + a + b + d
};

bench_partition_while_span(n: int) -> int = {
    xs = build_arr(n);
    (p_yes, p_no) = xs.partition(v -> v >= 0);
    tw = xs.takeWhile(v -> v < 60);
    dw = xs.dropWhile(v -> v < 60);
    (sp_a, sp_b) = xs.span(v -> v < 60);
    p_yes.len + p_no.len + tw.len + dw.len + sp_a.len + sp_b.len
};

bench_windows_distinct_freq(n: int) -> int = {
    xs = build_arr(n);
    ws = xs.windows(3);
    cs = xs.chunks(4);
    ds = xs.distinct;
    fr = xs.frequencies;
    fsum = fr.fold(0, (acc, c) -> acc + c);
    ws.len + cs.len + ds.len + fsum
};

bench_find_extrema_topk(n: int) -> int = {
    xs = build_arr(n);
    f1 = xs.find(v -> v > 40) else { #none -> -1 };
    f2 = xs.findLast(v -> v > 40) else { #none -> -2 };
    fm = xs.findMap(v -> if v > 45 { v * 2 } else { #none }) else { #none -> -3 };
    mby = xs.minBy(v -> 100 - v) else { #empty -> -4 };
    xby = xs.maxBy(v -> 100 - v) else { #empty -> -5 };
    tk = xs.topK(4, by: v -> v);
    f1 + f2 + fm + mby + xby + tk.fold(0, (acc, x) -> acc + x)
};

heavy_scan(n: int) -> bool = {
    tot = loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + (i mod 7);
    }.acc;
    tot > 0
};

bench_parbool_short_circuit_o1(n: int) -> int = {
    a = false &&& heavy_scan(n);
    b = true ||| heavy_scan(n);
    (if a { 1 } else { 0 }) + (if b { 2 } else { 0 })
};

inner_quad(j: int, acc: int) -> int =
    if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
    if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
    bench_where_quantifiers(16)
    + bench_partition_while_span(16)
    + bench_windows_distinct_freq(16)
    + bench_find_extrema_topk(16)
    + bench_parbool_short_circuit_o1(16)
    + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave33_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 33 PMU workload compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let mut fids = Vec::with_capacity(names.len());
    for name in names {
        let sym = unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == sym)
            .map(|(fid, _)| fid)
            .ok_or_else(|| format!("missing FuncId for `{name}` in residual_module.funcs"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, fids))
}

fn verify_ctx_clean(label: &str, rt: &RtContext) -> TestRes {
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "{label}: ZED_RT_ASSERT_UNIQUE tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!("{label}: live_objects() == {}", rt.heap.live_objects()).into());
    }
    Ok(())
}

fn assert_pmu_metric(rep: &ScalingReport) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some()
        && rep.metric != WorkMetric::RetiredInstructions
    {
        return Err(format!(
            "{}: expected RetiredInstructions PMU metric, got {:?}",
            rep.name, rep.metric
        )
        .into());
    }
    Ok(())
}

fn run_linear_alloc_bench(name: &str, jit: &JitModule, fid: FuncId) -> TestRes {
    let rep = check_scaling_fresh(
        name,
        ALLOC_SMALL_N,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (RefCell::new(rt), OwnedWord::int(n as i64))
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let out = jit.call_func_owned(fid, &mut rt, &[black_box(&arg)]);
            assert!(out.is_ok(), "{name}: call_func_owned failed: {out:?}");
            if let Ok(w) = out {
                black_box(&w);
                assert!(rt.heap.release(w).is_ok());
            }
            assert!(verify_ctx_clean(name, &rt).is_ok());
        },
    )?;
    assert_pmu_metric(&rep)?;
    eprintln!(
        "[wave33-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)
        .map_err(|e| format!("{name}: MustAllocate failed: {e}"))?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{name}: Linear work check failed: {e}"))?;
    if rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{name}: work_ratio {:.2}x >= hard cap {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[wave33-pmu] note: {name} {:.2}x > preferred {PREFERRED_RATIO:.1}x (< {HARD_LIMIT_RATIO:.1}x cap)",
            rep.work_ratio
        );
    }
    Ok(())
}

fn run_o1_short_circuit_bench(name: &str, jit: &JitModule, fid: FuncId) -> TestRes {
    let rep = check_scaling(
        name,
        O1_SMALL_N,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            let args: Vec<OwnedWord> = (0..64i64).map(|i| OwnedWord::int(n as i64 + i)).collect();
            (RefCell::new(rt), args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = jit.call_func_owned(fid, &mut rt, &[black_box(arg)]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = rt.heap.release(w);
                }
            }
            black_box(acc);
            assert!(verify_ctx_clean(name, &rt).is_ok());
        },
    )?;
    assert_pmu_metric(&rep)?;
    eprintln!(
        "[wave33-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)
        .map_err(|e| format!("{name}: ExpectZero failed: {e}"))?;
    if rep.work_ratio > O1_MAX_RATIO {
        return Err(format!(
            "{name}: O(1) work_ratio {:.2}x > {O1_MAX_RATIO:.1}x",
            rep.work_ratio
        )
        .into());
    }
    Ok(())
}

/// Runs all Wave 33 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_where_quantifiers",
            "bench_partition_while_span",
            "bench_windows_distinct_freq",
            "bench_find_extrema_topk",
            "bench_parbool_short_circuit_o1",
            "bench_neg_zed_quadratic",
        ],
    )?;

    run_linear_alloc_bench("wave33_where_wheremap_count_linear", &jit, fids[0])?;
    run_linear_alloc_bench("wave33_partition_span_while_linear", &jit, fids[1])?;
    run_linear_alloc_bench("wave33_windows_chunks_distinct_freq_linear", &jit, fids[2])?;
    run_linear_alloc_bench("wave33_find_extrema_topk_linear", &jit, fids[3])?;
    run_o1_short_circuit_bench("wave33_parbool_short_circuit_o1", &jit, fids[4])?;

    run_work_negative_controls(&jit, fids[5])?;
    run_alloc_and_syntax_negative_controls()
}

fn run_work_negative_controls(jit: &JitModule, zed_quad_fid: FuncId) -> TestRes {
    // 1. Compiled Zed O(n^2) loop MUST fail 1x -> 8x check.
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);
    let zed_quad_res = check_scaling(
        "wave33_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut r = ctx.borrow_mut();
            if let Ok(w) = jit.call_func_owned(zed_quad_fid, &mut r, &[black_box(arg)]) {
                black_box(&w);
                let _ = r.heap.release(w);
            }
        },
    );
    verify_ctx_clean("wave33_neg_zed_quadratic", &ctx.borrow())?;
    if let Ok(rep) = zed_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed loop ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 2. Rust O(n^2) loop negative control.
    let quad_res = check_scaling(
        "wave33_neg_rust_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s);
        },
    );
    if let Ok(rep) = quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_rust_quad failed: ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 3. Constant-work LCG must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave33_neg_sub_lcg",
        ALLOC_SMALL_N,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..512_usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    if sub_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
        .is_ok()
    {
        return Err(format!(
            "neg_sub_lcg failed: constant LCG passed Linear(3.0): {:.2}x",
            sub_rep.work_ratio
        )
        .into());
    }
    Ok(())
}

fn run_alloc_and_syntax_negative_controls() -> TestRes {
    // 4. Allocation polarity negative controls.
    let alloc_rep = check_scaling_allocating(
        "wave33_neg_expect_zero_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_alloc failed: allocating closure passed ExpectZero".into());
    }

    let zero_rep = check_scaling(
        "wave33_neg_must_alloc_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s);
        },
    )?;
    if zero_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_zero failed: zero-alloc closure passed MustAllocate".into());
    }

    // 5. Invalid Zed source rejection.
    let bad_unit = compile_source_with_mode(
        "wave33_neg_invalid.zed",
        "main() -> int = undefined_wave33_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
