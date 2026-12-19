#![forbid(unsafe_code)]

//! Core-0 Hardware-PMU `1x -> 8x` scaling (`RetiredInstructions` + heap bytes) and
//! all 3 fail-closed negative controls for Wave 42:
//! 1. Constant `BiMap.inv` `O(1)` lookup -> `<= 1.5x` work, **`0 B` `ExpectZero`**.
//! 2. Constant `BiMap.inv` in `Theta` loop + `else` + `match` -> `O(n)`, `0 B` `ExpectZero`.
//! 3. Counted `Theta` loop with `ArrayGet` inside `else #outOfBounds` -> `O(n)`, `0 B`.
//! 4. `s with { field = ... }` RC=2 CoW allocating loop -> `O(n)` linear, `MustAllocate`.
//! 5. All 3 fail-closed negative controls (quadratic, unexpected alloc, sublinear LCG).

use std::cell::RefCell;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::{TestRes, compile_jit_entry};

const PMU_RUNS: usize = 5;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PMU_WAVE42_SRC: &str = r#"
struct CounterRec { x: int, y: int, xs: [int] }

local OPCODES: (#add | #sub | #mul | #div) <-> (101 | 102 | 103 | 104) = {
  #add <-> 101,
  #sub <-> 102,
  #mul <-> 103,
  #div <-> 104
};

bench_bimap_inv_o1(n: int) -> int {
  code = 101 + (n mod 5);
  tag = OPCODES.inv[code] else #outOfBounds -> #add;
  match tag {
    #add -> OPCODES[#add] + 1,
    #sub -> OPCODES[#sub] + 2,
    #mul -> OPCODES[#mul] + 3,
    #div -> OPCODES[#div] + 4
  }
}

bench_bimap_inv_theta_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  code = 101 + (i mod 5);
  tag = OPCODES.inv[code] else #outOfBounds -> #sub;
  w = match tag {
    #add -> OPCODES[#add],
    #sub -> OPCODES[#sub],
    #mul -> OPCODES[#mul],
    #div -> OPCODES[#div]
  };
  acc' = acc + w;
}.acc;

bench_theta_arrayget_else_oob(n: int) -> int {
  arr = [11, 22, 33, 44];
  fb = [3, 6, 9];
  loop i {
    initial .acc = 0;
    while i < n;
    ix = (i mod 6) - 1;
    v = arr[ix] else #outOfBounds -> (fb[i mod 4] else #outOfBounds -> 1);
    acc' = acc + v;
  }.acc
}

bench_struct_with_rc2_alloc(n: int) -> int {
  base = CounterRec(x: 10, y: 20, xs: [1, 2, 3, 4]);
  st = loop i {
    initial .acc = 0;
    initial .grow = [0];
    while i < n;
    upd = base with { x = base.x + i };
    acc' = acc + upd.x + base.y;
    grow' = grow.push(upd.x);
  };
  st.acc + st.grow.len
}

main() -> int = bench_bimap_inv_o1(7)
  + bench_bimap_inv_theta_loop(8)
  + bench_theta_arrayget_else_oob(8)
  + bench_struct_with_rc2_alloc(8);
"#;

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    work: WorkExpectation,
    cap: f64,
) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[wave42_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        rep.work_ratio <= cap,
        "{}: work_ratio {:.2}x > {:.2}x cap",
        rep.name,
        rep.work_ratio,
        cap
    );
    rep.assert_work(work)?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn run_positive_scaling() -> TestRes {
    let (o1_jit, o1_fid) = compile_jit_entry("w42_pmu_o1", PMU_WAVE42_SRC, "bench_bimap_inv_o1")?;
    let (bi_jit, bi_fid) =
        compile_jit_entry("w42_pmu_bi", PMU_WAVE42_SRC, "bench_bimap_inv_theta_loop")?;
    let (arr_jit, arr_fid) = compile_jit_entry(
        "w42_pmu_arr",
        PMU_WAVE42_SRC,
        "bench_theta_arrayget_else_oob",
    )?;
    let (rc2_jit, rc2_fid) =
        compile_jit_entry("w42_pmu_rc2", PMU_WAVE42_SRC, "bench_struct_with_rc2_alloc")?;

    // 1. Constant BiMap.inv O(1) lookup: <= 1.5x work, 0 B ExpectZero.
    let o1_rep = check_scaling(
        "wave42_bimap_inv_o1_0B",
        128,
        PMU_RUNS,
        |n| {
            let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            let args: Vec<OwnedWord> = (0..64i64).map(|i| OwnedWord::int(n as i64 + i)).collect();
            (ctx, args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = o1_jit.call_func_owned(o1_fid, &mut rt, &[black_box(arg)]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = rt.heap.release(w);
                }
            }
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&acc);
            acc
        },
    )?;
    assert_pmu_report(
        &o1_rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        1.5,
    )?;

    // 2. Constant BiMap.inv in counted Theta loop: O(n) linear, 0 B ExpectZero.
    let bi_rep = check_scaling(
        "wave42_bimap_inv_theta_0B_256_to_2048",
        256,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let v = bi_jit
                .call_func_owned(bi_fid, &mut rt, &[black_box(arg)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_report(
        &bi_rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        LINEAR_WORK_CAP,
    )?;

    // 3. Counted Theta loop with ArrayGet inside else #outOfBounds: O(n), 0 B ExpectZero.
    let arr_rep = check_scaling(
        "wave42_theta_arrayget_else_0B_256_to_2048",
        256,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let v = arr_jit
                .call_func_owned(arr_fid, &mut rt, &[black_box(arg)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_report(
        &arr_rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        LINEAR_WORK_CAP,
    )?;

    // 4. Struct-with RC=2 allocating loop: O(n), MustAllocate.
    let rc2_rep = check_scaling(
        "wave42_struct_with_rc2_alloc_128_to_1024",
        128,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let v = rc2_jit
                .call_func_owned(rc2_fid, &mut rt, &[black_box(arg)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_report(
        &rc2_rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        LINEAR_WORK_CAP,
    )?;
    Ok(())
}

fn run_negative_controls() -> TestRes {
    // 1. Quadratic work must fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave42_neg_ctrl_quadratic",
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
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    // 2. Allocating closure under ExpectZero must fail closed with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "wave42_neg_ctrl_unexpected_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push((i as u64).wrapping_mul(3).wrapping_add(1));
            }
            keep(&v);
            v.len()
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // 3. Linear LCG work under Sublinear { max_ratio: 1.5 } must fail closed.
    let neg_sub = check_scaling(
        "wave42_neg_ctrl_sublinear_lcg",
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
            s
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    eprintln!("[wave42_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}

pub fn run_pmu_suite() -> TestRes {
    run_positive_scaling()?;
    run_negative_controls()
}
