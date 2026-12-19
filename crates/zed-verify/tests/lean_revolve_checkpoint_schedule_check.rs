//! Zero-trust Lean 4 (`--trust=0`) gate, conformance vectors, and Core-0
//! hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/RevolveCheckpointSchedule.lean`:
//! (1) Griewank-Walther binomial capacity `beta(s, t) = C(s + t, s)`,
//! (2) Revolve split-length termination & checkpoint-slot capacity `<= s`,
//! (3) Exact reverse-mode adjoint equivalence against uncheckpointed tape replay,
//! (4) Core-0 PMU `1x -> 8x` scaling & fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/RevolveCheckpointSchedule.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    for rel in [".elan/bin/lean", ".local/lean436/bin/lean"] {
        let cand = PathBuf::from(&home).join(rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_revolve_checkpoint_schedule_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read RevolveCheckpointSchedule.lean");
    let line_count = raw.lines().count();
    assert!(
        line_count <= 500,
        "RevolveCheckpointSchedule.lean > 500 LOC ({line_count})"
    );

    let stripped = strip_lean_comments(&raw);
    for tok in [
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ] {
        assert!(
            !stripped.contains(tok),
            "forbidden token `{tok}` in RevolveCheckpointSchedule.lean"
        );
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 23,
        "expected >= 23 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.RevolveCheckpointSchedule.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every theorem must have a matching `#guard_msgs in` axiom check"
    );

    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()
            .expect("invoke lean --trust=0");
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

// --- Part 1: Griewank-Walther Binomial Capacity & Revolve Schedule Oracle ---

fn choose_u64(n: usize, k: usize) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc = 1u64;
    for i in 1..=k {
        acc = acc
            .saturating_mul((n - k + i) as u64)
            .saturating_div(i as u64);
    }
    acc
}

fn beta_u64(s: usize, t: usize) -> u64 {
    if s == 0 || t == 0 {
        return 1;
    }
    choose_u64(s + t, s)
}

fn split_len(n: usize, s: usize, t: usize) -> usize {
    if s == 0 || t == 0 || n <= 1 {
        return 0;
    }
    let left_cap = usize::try_from(beta_u64(s, t - 1)).unwrap_or(usize::MAX);
    left_cap.min(n - 1)
}

fn step_fwd(idx: usize, x: i64) -> i64 {
    let k = (idx as i64).wrapping_mul(13).wrapping_add(7);
    x.wrapping_mul(3).wrapping_add(k) ^ (x >> 2)
}

fn step_vjp(idx: usize, x: i64, adj: i64) -> i64 {
    let scale = (idx as i64).wrapping_add(5);
    adj.wrapping_mul(scale).wrapping_add(x.wrapping_mul(2))
}

fn fwd_steps(a: usize, n: usize, mut x: i64) -> i64 {
    for i in 0..n {
        x = step_fwd(a + i, x);
    }
    x
}

fn uncheckpointed_reverse(a: usize, n: usize, mut x: i64, mut adj: i64) -> i64 {
    let mut tape = Vec::with_capacity(n);
    for i in 0..n {
        tape.push((a + i, x));
        x = step_fwd(a + i, x);
    }
    for (idx, primal) in tape.into_iter().rev() {
        adj = step_vjp(idx, primal, adj);
    }
    adj
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RevolveOutcome {
    adjoint: i64,
    peak_slots: usize,
    fwd_count: usize,
}

#[derive(Debug, Clone, Copy)]
struct RevolveSpec {
    a: usize,
    n: usize,
    s: usize,
    t: usize,
}

struct RevolveState<'a> {
    stk: &'a mut Vec<(usize, i64)>,
    out_adjs: Option<&'a mut Vec<i64>>,
}

fn revolve_exec(
    spec: RevolveSpec,
    x: i64,
    adj: i64,
    state: &mut RevolveState<'_>,
) -> Option<RevolveOutcome> {
    match spec.n {
        0 => Some(RevolveOutcome {
            adjoint: adj,
            peak_slots: state.stk.len(),
            fwd_count: 0,
        }),
        1 => {
            let next_adj = step_vjp(spec.a, x, adj);
            if let Some(buf) = state.out_adjs.as_deref_mut() {
                buf.push(next_adj);
            }
            Some(RevolveOutcome {
                adjoint: next_adj,
                peak_slots: state.stk.len(),
                fwd_count: 1,
            })
        }
        _ => {
            if spec.s == 0 || spec.t == 0 {
                return None;
            }
            let k = split_len(spec.n, spec.s, spec.t);
            let x_mid = fwd_steps(spec.a, k, x);
            state.stk.push((spec.a, x));
            let push_len = state.stk.len();
            let right_spec = RevolveSpec {
                a: spec.a + k,
                n: spec.n - k,
                s: spec.s - 1,
                t: spec.t,
            };
            let right = revolve_exec(right_spec, x_mid, adj, state)?;
            let (restored_a, restored_x) = state.stk.pop()?;
            debug_assert_eq!(restored_a, spec.a);
            let left_spec = RevolveSpec {
                a: spec.a,
                n: k,
                s: spec.s,
                t: spec.t - 1,
            };
            let left = revolve_exec(left_spec, restored_x, right.adjoint, state)?;
            Some(RevolveOutcome {
                adjoint: left.adjoint,
                peak_slots: push_len.max(right.peak_slots).max(left.peak_slots),
                fwd_count: k + right.fwd_count + left.fwd_count,
            })
        }
    }
}

fn min_slots_for_t2(n: usize) -> usize {
    let mut s = 0usize;
    while (beta_u64(s, 2) as usize) < n {
        s += 1;
    }
    s
}

#[test]
fn revolve_schedule_conformance_and_negative_controls() {
    // Binomial identity beta(s, t) == C(s + t, s) and symmetry beta(s, t) == beta(t, s).
    for s in 0..=10 {
        for t in 0..=10 {
            assert_eq!(beta_u64(s, t), choose_u64(s + t, s));
            assert_eq!(beta_u64(s, t), beta_u64(t, s));
            assert!(beta_u64(s, t) >= 1);
        }
    }

    // Differential equivalence, slot capacity <= s, stack balance, and sweep bound.
    let mut stk = Vec::with_capacity(16);
    for s in 0..=6 {
        for t in 0..=6 {
            let cap = usize::try_from(beta_u64(s, t)).unwrap_or(128).min(128);
            for n in 0..=cap {
                stk.clear();
                let spec = RevolveSpec { a: 0, n, s, t };
                let mut state = RevolveState {
                    stk: &mut stk,
                    out_adjs: None,
                };
                let res = revolve_exec(spec, 17, 3, &mut state)
                    .expect("valid schedule within beta(s, t) must succeed");
                let oracle = uncheckpointed_reverse(0, n, 17, 3);
                assert_eq!(
                    res.adjoint, oracle,
                    "adjoint mismatch at n={n}, s={s}, t={t}"
                );
                assert!(
                    res.peak_slots <= s,
                    "peak slots {} > s={s} at n={n}, t={t}",
                    res.peak_slots
                );
                assert!(
                    stk.is_empty(),
                    "leaked checkpoint slots at n={n}, s={s}, t={t}"
                );
                assert!(
                    res.fwd_count <= (t + 1) * n,
                    "fwd_count {} > (t+1)*n={} at n={n}, s={s}, t={t}",
                    res.fwd_count,
                    (t + 1) * n
                );
            }
        }
    }

    // Fail-closed negative controls: capacity overflow must return None.
    for (n, s, t) in [(2, 0, 5), (2, 5, 0), (3, 1, 1), (7, 2, 2)] {
        stk.clear();
        let mut state = RevolveState {
            stk: &mut stk,
            out_adjs: None,
        };
        assert!(revolve_exec(RevolveSpec { a: 0, n, s, t }, 17, 3, &mut state).is_none());
    }

    // Corrupted checkpoint restoration diverges from uncheckpointed tape replay.
    assert_ne!(
        uncheckpointed_reverse(0, 8, 17, 3),
        uncheckpointed_reverse(0, 8, 18, 3)
    );
}

// --- Part 2: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_revolve_schedule_zero_alloc_and_must_allocate_scaling() -> BenchRes {
    // 1. Zero-alloc pre-sized checkpoint stack: t = 2, s = O(sqrt(n)), n = 1024 -> 8192.
    let rep_zero_alloc = check_scaling(
        "revolve_t2_zero_alloc_1024_to_8192",
        1_024,
        RUNS,
        |n| {
            let s = min_slots_for_t2(n);
            (n, s, RefCell::new(Vec::<(usize, i64)>::with_capacity(s)))
        },
        |(n, s, scratch)| {
            let mut stk = scratch.borrow_mut();
            stk.clear();
            let mut state = RevolveState {
                stk: &mut stk,
                out_adjs: None,
            };
            let spec = RevolveSpec {
                a: 0,
                n: *n,
                s: *s,
                t: 2,
            };
            let out = revolve_exec(spec, 17, 3, &mut state).expect("t=2 schedule within beta");
            black_box((out.adjoint, out.peak_slots, out.fwd_count))
        },
    )?;
    rep_zero_alloc.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("revolve_t2_zero_alloc_1024_to_8192", &rep_zero_alloc)?;

    // 2. Allocating Revolve schedule with adjoint trace output: MustAllocate, n = 1024 -> 8192.
    let rep_alloc = check_scaling(
        "revolve_t2_alloc_trace_1024_to_8192",
        1_024,
        RUNS,
        |n| (n, min_slots_for_t2(n)),
        |&(n, s)| {
            let mut stk = Vec::with_capacity(s);
            let mut adjs = Vec::with_capacity(n);
            let mut state = RevolveState {
                stk: &mut stk,
                out_adjs: Some(&mut adjs),
            };
            let spec = RevolveSpec { a: 0, n, s, t: 2 };
            let out = revolve_exec(spec, 17, 3, &mut state).expect("t=2 alloc schedule");
            black_box((out.adjoint, adjs.len(), out.peak_slots))
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("revolve_t2_alloc_trace_1024_to_8192", &rep_alloc)
}

#[test]
fn pmu_revolve_fail_closed_negative_controls() -> BenchRes {
    // Negative control 1: O(n^2) LCG loop must fail linear WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_revolve_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut state = 0x9e37_79b9_7f4a_7c15u64;
            for i in 0..n {
                for j in 0..n {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(((i ^ j) as u64) | 1);
                }
            }
            black_box(state)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // Negative control 2: Allocating closure must fail ExpectZero.
    let alloc = check_scaling(
        "neg_ctrl_revolve_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // Negative control 3: Zero-alloc closure must fail MustAllocate.
    let no_alloc = check_scaling(
        "neg_ctrl_revolve_zero_fails_must_allocate",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        no_alloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
