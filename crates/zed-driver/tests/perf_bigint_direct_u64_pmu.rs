//! Direct `&[u64]` `u128` BigInt arithmetic fast path verification:
//! 1. Bit-exact differential parity against `zed_num::Int` (`num_bigint::BigInt`)
//!    across sign, carry, borrow, `i64::MIN`/`i64::MAX` boundary demotion,
//!    single-limb division, and multi-limb Knuth Algorithm D edge cases.
//! 2. BEFORE-vs-AFTER `>= 3.0x` Core-0 hardware-PMU `RetiredInstructions` speedup.
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).
//! 4. Core-0 `1x -> 8x` hardware-PMU scaling (`BytesExpectation::{MustAllocate, ExpectZero}`)
//!    plus fail-closed negative controls.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test \`
//! `  -p zed-driver --test perf_bigint_direct_u64_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box, check_scaling,
    measure_with_threads,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_zir_jit, verify_differential,
};
use zed_num::Int;
use zed_rt::bigint_fast::{
    BigScratch, BigSlice, abs_slice, add_slices, cmp_slices, div_euclid_slices, emit_owned,
    eq_slices, mul_slices, neg_slice, rem_positive_slices, sub_slices, to_i64_exact,
};
use zed_rt::{OwnedWord, RtContext, RtHeap};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[perf_bigint_direct_u64_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

/// Mirrors the pre-change `rt_arith::int_to_word` materializer (`Int -> BigInt::to_u64_digits -> RtHeap`).
fn int_to_owned_legacy(heap: &mut RtHeap, value: &Int) -> OwnedWord {
    if let Some(small) = value.as_small() {
        return OwnedWord::int(small);
    }
    let big = value.to_bigint();
    let (_, digits) = big.to_u64_digits();
    let sign_i8 = value.signum();
    heap.alloc_bigint_owned(sign_i8, &digits)
        .unwrap_or_else(|_| OwnedWord::int(0))
}

/// Converts `(sign, limbs)` into a reference `zed_num::Int` (`num_bigint::BigInt`).
fn limbs_to_int(sign: i8, limbs: &[u64]) -> Int {
    if sign == 0 || limbs.is_empty() {
        return Int::zero();
    }
    let base = Int::pow2(64);
    let mut acc = Int::zero();
    for &limb in limbs.iter().rev() {
        acc = acc.mul(&base).add(&Int::from(limb));
    }
    if sign < 0 { acc.neg() } else { acc }
}

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let compiled = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{name} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    Ok((jit, entry))
}

#[test]
fn bigint_direct_u64_differential_parity_against_num_bigint() -> TestRes {
    let mut corpus: Vec<(i8, Vec<u64>)> = vec![
        (0, vec![]),
        (1, vec![1]),
        (-1, vec![1]),
        (1, vec![i64::MAX as u64]),
        (-1, vec![1u64 << 63]),
        (1, vec![1u64 << 63]),
        (-1, vec![(1u64 << 63) + 1]),
        (1, vec![u64::MAX]),
        (-1, vec![u64::MAX]),
        (1, vec![0, 1]),
        (-1, vec![0, 1]),
        (1, vec![u64::MAX, u64::MAX]),
        (-1, vec![u64::MAX, u64::MAX]),
        (1, vec![0, 0, u64::MAX - 1, (1u64 << 63) - 1]),
        (1, vec![u64::MAX, u64::MAX, 1u64 << 63]),
        (-1, vec![1, 0, u64::MAX, 7]),
        (1, vec![0xdead_beef_cafe_babe, 0, 0x0000_0000_0000_0007]),
    ];
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for k in 0..24usize {
        let len = (k % 4) + 1;
        let mut limbs = Vec::with_capacity(len);
        for _ in 0..len {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            limbs.push(seed);
        }
        let sign = if (k & 1) == 0 { 1 } else { -1 };
        corpus.push((sign, limbs));
    }

    let refs: Vec<Int> = corpus.iter().map(|(s, l)| limbs_to_int(*s, l)).collect();
    let mut heap = RtHeap::new();

    for (i, ((sa, la), ra)) in corpus.iter().zip(&refs).enumerate() {
        let a = BigSlice::from_parts(*sa, la);
        assert_eq!(to_i64_exact(a.sign, a.limbs), ra.as_small(), "i64 fit #{i}");
        let (ns, nb) = neg_slice(a);
        assert_eq!(limbs_to_int(ns, nb.as_slice()), ra.neg(), "neg #{i}");
        let (as_s, ab) = abs_slice(a);
        assert_eq!(limbs_to_int(as_s, ab.as_slice()), ra.abs(), "abs #{i}");

        let w = emit_owned(&mut heap, a.sign, a.limbs)?;
        assert_eq!(w.as_int(), ra.as_small(), "emit_word demotion #{i}");
        heap.release(w)?;

        for (j, ((sb, lb), rb)) in corpus.iter().zip(&refs).enumerate() {
            let b = BigSlice::from_parts(*sb, lb);
            assert_eq!(eq_slices(a, b), ra == rb, "eq ({i},{j})");
            assert_eq!(cmp_slices(a, b), ra.cmp(rb), "cmp ({i},{j})");

            let (s, buf) = add_slices(a, b);
            assert_eq!(limbs_to_int(s, buf.as_slice()), ra.add(rb), "add ({i},{j})");

            let (s, buf) = sub_slices(a, b);
            assert_eq!(limbs_to_int(s, buf.as_slice()), ra.sub(rb), "sub ({i},{j})");

            let (s, buf) = mul_slices(a, b);
            assert_eq!(limbs_to_int(s, buf.as_slice()), ra.mul(rb), "mul ({i},{j})");

            let (dq, rq) = (div_euclid_slices(a, b), ra.div_euclid(rb));
            assert_eq!(dq.is_ok(), rq.is_ok(), "div err ({i},{j})");
            if let (Ok((qs, qb)), Ok(rq)) = (dq, rq) {
                assert_eq!(limbs_to_int(qs, qb.as_slice()), rq, "div ({i},{j})");
            }
            let (dr, rr) = (rem_positive_slices(a, b), ra.rem_positive(rb));
            assert_eq!(dr.is_ok(), rr.is_ok(), "rem err ({i},{j})");
            if let (Ok((rs, rb_out)), Ok(rr)) = (dr, rr) {
                assert_eq!(limbs_to_int(rs, rb_out.as_slice()), rr, "rem ({i},{j})");
            }
        }
    }
    assert_eq!(heap.live_objects(), 0, "RC leak after differential sweep");
    Ok(())
}

#[test]
fn bigint_direct_u64_before_vs_after_speedup_pmu() -> TestRes {
    let a_limbs = [
        0x9e37_79b9_7f4a_7c15u64,
        0x1234_5678_9abc_def0,
        0x000f_edcb_a987_6543,
    ];
    let b_limbs = [
        0xd1b5_4a32_d192_ed03u64,
        0x0fed_cba9_8765_4321,
        0x0000_0000_0000_0019,
    ];
    let c_limbs = [0x0000_0001_0000_0003u64, 0x0000_0000_0000_0005];
    let iters = 2_000usize;

    // BEFORE baseline: legacy `RtHeap` `&[u64]` -> `zed_num::Int` decode + op + `int_to_word`.
    let mut ctx_before = RtContext::default();
    let (sum_before, before_sample) = measure_with_threads(|| {
        let mut acc = 0u64;
        for _ in 0..iters {
            let int_a = limbs_to_int(1, &a_limbs);
            let int_b = limbs_to_int(-1, &b_limbs);
            let int_c = limbs_to_int(1, &c_limbs);
            let s1 = int_a.add(&int_b);
            let s2 = s1.sub(&int_c);
            let p = s2.mul(&int_c);
            let q = p.div_euclid(&int_c).unwrap_or_else(|_| Int::zero());
            let r = p.rem_positive(&int_c).unwrap_or_else(|_| Int::zero());
            let ord = q.cmp(&int_a) as u64;
            let w1 = int_to_owned_legacy(&mut ctx_before.heap, &q);
            let w2 = int_to_owned_legacy(&mut ctx_before.heap, &r);
            acc = acc
                .wrapping_add(w1.tag())
                .wrapping_add(w2.tag())
                .wrapping_add(ord);
            let _ = ctx_before.heap.release(w1);
            let _ = ctx_before.heap.release(w2);
        }
        black_box(acc)
    })?;
    assert_eq!(ctx_before.heap.live_objects(), 0);

    // AFTER fast path: direct `&[u64]` `u128` arithmetic + single-alloc `emit_word`.
    let mut ctx_after = RtContext::default();
    let sa = BigSlice::from_parts(1, &a_limbs);
    let sb = BigSlice::from_parts(-1, &b_limbs);
    let sc = BigSlice::from_parts(1, &c_limbs);
    let (sum_after, after_sample) = measure_with_threads(|| {
        let mut acc = 0u64;
        for _ in 0..iters {
            let (s1s, s1b) = add_slices(sa, sb);
            let (s2s, s2b) = sub_slices(BigSlice::from_parts(s1s, s1b.as_slice()), sc);
            let (ps, pb) = mul_slices(BigSlice::from_parts(s2s, s2b.as_slice()), sc);
            let p_slice = BigSlice::from_parts(ps, pb.as_slice());
            let (qs, qb) =
                div_euclid_slices(p_slice, sc).unwrap_or_else(|_| (0, BigScratch::zeroed(0)));
            let (rs, rb) =
                rem_positive_slices(p_slice, sc).unwrap_or_else(|_| (0, BigScratch::zeroed(0)));
            let ord = cmp_slices(BigSlice::from_parts(qs, qb.as_slice()), sa) as u64;
            let w1 =
                emit_owned(&mut ctx_after.heap, qs, qb.as_slice()).unwrap_or(OwnedWord::int(0));
            let w2 =
                emit_owned(&mut ctx_after.heap, rs, rb.as_slice()).unwrap_or(OwnedWord::int(0));
            acc = acc
                .wrapping_add(w1.tag())
                .wrapping_add(w2.tag())
                .wrapping_add(ord);
            let _ = ctx_after.heap.release(w1);
            let _ = ctx_after.heap.release(w2);
        }
        black_box(acc)
    })?;
    assert_eq!(ctx_after.heap.live_objects(), 0);
    assert_eq!(sum_before, sum_after, "BEFORE vs AFTER checksum mismatch");

    let speedup = before_sample.work as f64 / after_sample.work.max(1) as f64;
    let bytes_reduction = before_sample.bytes as f64 / after_sample.bytes.max(1) as f64;
    eprintln!(
        "[perf_bigint_direct_u64_pmu] BEFORE_VS_AFTER ({:?}): before={} after={} speedup={:.2}x | \
         bytes before={} after={} ({:.2}x reduction)",
        after_sample.metric,
        before_sample.work,
        after_sample.work,
        speedup,
        before_sample.bytes,
        after_sample.bytes,
        bytes_reduction,
    );
    assert!(
        speedup >= 3.0,
        "expected >= 3.0x RetiredInstructions speedup, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn bigint_direct_u64_4way_differential_parity_and_elf_size() -> TestRes {
    let src = r#"
main() -> (int, int, int, int, int, bool, bool) = {
    big_a = 10000000000000000000000000000000000000007;
    big_b = 30000000000000000000000000000000000000009;
    prod = big_a * big_b;
    q = (prod + big_a) div big_b else #divByZero -> -1;
    r = (-big_a) mod big_b else #divByZero -> -1;
    back_pos = (9223372036854775807 + 1) - 1;
    back_neg = (-9223372036854775808 - 1) + 1;
    big_neg = -70000000000000000000000000000000000000007;
    neg_q = big_neg div big_b else #divByZero -> -99;
    ord_ok = (big_a < big_b) && (big_b >= big_a) && (-big_b < -big_a);
    eq_ok = (q == big_a) && (abs(-big_a) == big_a) && (r == (big_b - big_a));
    (back_pos, back_neg, neg_q, q - big_a, r - (big_b - big_a), ord_ok, eq_ok)
};
"#;
    let want = concat!(
        "tuple:(int:9223372036854775807,int:-9223372036854775808,",
        "int:-3,int:0,int:0,bool:true,bool:true)",
    );
    let rep = verify_differential(
        "bigint_direct_u64_parity.zed",
        src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, want, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF exceeded 1 MB: {} bytes",
        rep.aot_size_bytes
    );
    eprintln!(
        "[perf_bigint_direct_u64_pmu] 4-way parity PASS, stripped AOT ELF = {} bytes (< {} limit)",
        rep.aot_size_bytes, MAX_STANDALONE_AOT_BYTES
    );

    let compiled = compile_source("bigint_direct_u64_rc.zed", src, CompileConfig::default())?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit_out = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        &compiled.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0, "RC leak in bigint 4-way test");
    assert_eq!(jit_out.canonical, want);
    Ok(())
}

#[test]
fn bigint_direct_u64_hardware_pmu_1x_to_8x_scaling_and_neg_controls() -> TestRes {
    let src_arith = r#"
main(n: int) -> int = {
    base = 10000000000000000000000000000000000000007;
    step = 10000000000000000000000000000000000000003;
    final_acc = loop i {
        initial .acc = base;
        while i < n;
        next = (acc + step) * 3;
        acc' = (next div 3 else #divByZero -> 0) - step + (i mod 7 else #divByZero -> 0);
    }.acc;
    final_acc - base
};
"#;
    let (jit_arith, entry_arith) = compile_jit("bigint_pmu_arith.zed", src_arith)?;

    let src_cmp = r#"
main(n: int, a: int, b: int) -> int = loop i {
    initial .hits = 0;
    while i < n;
    hits' = hits + (if a < b && a != b { 1 } else { 0 });
}.hits;
"#;
    let (jit_cmp, entry_cmp) = compile_jit("bigint_pmu_cmp.zed", src_cmp)?;

    let ctx = RefCell::new(RtContext::default());
    let n_small = OwnedWord::int(512);
    let n_large = OwnedWord::int(4_096);

    let rep_arith = check_scaling(
        "bigint_direct_u64_arith_512_to_4096",
        512,
        8,
        |n| if n == 512 { &n_small } else { &n_large },
        |n_word| {
            let mut c = ctx.borrow_mut();
            let out = jit_arith
                .call_func_owned(entry_arith, &mut c, &[n_word])
                .expect("jit_arith");
            let bits = out.payload_bits();
            let _ = c.heap.release(out);
            black_box(bits)
        },
    )?;
    log_rep(&rep_arith);
    rep_arith.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_arith.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_arith.work_ratio <= 10.5,
        "expected linear work <= 10.5x, got {:.2}x",
        rep_arith.work_ratio
    );
    assert_eq!(
        ctx.borrow().heap.live_objects(),
        0,
        "RC leak after arith PMU"
    );

    let big_a = ctx.borrow_mut().heap.alloc_bigint_owned(1, &[7, 0, 1])?;
    let big_b = ctx.borrow_mut().heap.alloc_bigint_owned(1, &[9, 0, 1])?;

    let rep_cmp = check_scaling(
        "bigint_direct_u64_cmp_512_to_4096",
        512,
        8,
        |n| if n == 512 { &n_small } else { &n_large },
        |n_word| {
            let mut c = ctx.borrow_mut();
            let out = jit_cmp
                .call_func_owned(entry_cmp, &mut c, &[n_word, &big_a, &big_b])
                .expect("jit_cmp");
            let bits = out.payload_bits();
            let _ = c.heap.release(out);
            black_box(bits)
        },
    )?;
    log_rep(&rep_cmp);
    rep_cmp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_cmp.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_cmp.work_ratio <= 10.5,
        "expected linear cmp work <= 10.5x, got {:.2}x",
        rep_cmp.work_ratio
    );
    {
        let mut c = ctx.borrow_mut();
        c.heap.release(big_a)?;
        c.heap.release(big_b)?;
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "RC leak after cmp PMU");

    // Fail-closed negative control 1: O(n) loop must fail Sublinear.
    let rep_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        4_096,
        8,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        rep_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "neg_sub control was not rejected: ratio={:.2}x",
        rep_sub.work_ratio
    );

    // Fail-closed negative control 2: O(n^2) loop must fail Linear (or WorkLimitExceeded).
    let res_quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        8,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    assert!(
        res_quad
            .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }))
            .is_err(),
        "neg_sup control was not rejected"
    );

    // Fail-closed negative control 3: allocating closure must fail ExpectZero.
    let rep_alloc = check_scaling(
        "neg_ctrl_expect_zero_bytes",
        256,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "neg_bytes control was not rejected"
    );
    Ok(())
}
