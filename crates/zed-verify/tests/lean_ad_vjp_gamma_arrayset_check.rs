//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror,
//! and Core-0 hardware-PMU `1x -> 8x` verification for
//! `verify/lean/ZedVerify/AdVjpGammaArraySetSound.lean`
//! (`crates/zed-zir/src/ad_vjp/{array_ops,ctrl_flow,ctrl_pb}.rs`).

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    error::Error,
    path::{Path, PathBuf},
    process::Command,
};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/AdVjpGammaArraySetSound.lean")
}

fn find_lean_binary() -> Option<(PathBuf, Option<PathBuf>)> {
    if let Some(bin) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && bin.is_file()
    {
        return Some((bin, None));
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some((PathBuf::from("lean"), None));
    }
    let shared_elan = PathBuf::from("/working_dir/.elan");
    if shared_elan.join("bin/lean").is_file() {
        return Some((shared_elan.join("bin/lean"), Some(shared_elan)));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".local/lean436/bin/lean",
        ".elan/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|c| c.is_file())
    .map(|p| (p, None))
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

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_lean_comments(src);
    let mut hits = Vec::new();
    const BAD: &str = "sorry admit axiom unsafe opaque native_decide sorryAx Lean.ofReduceBool Lean.trustCompiler debug.skipKernelTC";
    for tok in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        for b in BAD.split_whitespace() {
            if tok == b || tok.strip_suffix(b).is_some_and(|p| p.ends_with('.')) {
                hits.push(b);
            }
        }
    }
    for pat in ["@[implemented_by", "@[extern", "partial def"] {
        if s.contains(pat) {
            hits.push(pat);
        }
    }
    hits
}

#[test]
fn lean_ad_vjp_gamma_arrayset_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem b : False := by sorry",
        "axiom f : False",
        "partial def s := s",
        "@[implemented_by f] def g := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty());
    }
    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(name) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.AdVjpGammaArraySetSound.{name}"));
        }
        if let Some(pos) = t.find("#print axioms ")
            && let Some(name) = t[pos + "#print axioms ".len()..].split_whitespace().next()
        {
            guards.insert(name.to_owned());
        }
    }
    assert!(theorems.len() >= 34, "expected >= 34 theorems");
    assert_eq!(theorems, guards, "missing #print axioms guard");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let (lean, elan) = find_lean_binary().ok_or("lean 4 binary not found")?;
    let mut cmd = Command::new(&lean);
    if let Some(eh) = elan {
        cmd.env("ELAN_HOME", eh);
    }
    let out = cmd
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}

// --- Part 1: 1-to-1 Executable Mirror of Guarded Gamma + ElseHandle ArraySet & RC=1 bset ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum OobHandler {
    Empty,
    Passthrough,
    ConstArr(Vec<i64>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RcArr(usize, Vec<i64>);

const fn in_bounds(len: usize, i: i64) -> bool {
    i >= 0 && (i as usize) < len
}

fn eval_else_handle(h: &OobHandler, xs: &[i64], i: i64, v: i64) -> Vec<i64> {
    if in_bounds(xs.len(), i) {
        let mut out = xs.to_vec();
        out[i as usize] = v;
        return out;
    }
    match h {
        OobHandler::Empty => Vec::new(),
        OobHandler::Passthrough => xs.to_vec(),
        OobHandler::ConstArr(fb) => fb.clone(),
    }
}

fn eval_guarded_gamma(h: &OobHandler, xs: &[i64], i: i64, v: i64) -> Vec<i64> {
    if !in_bounds(xs.len(), i) {
        return xs.to_vec();
    }
    eval_else_handle(h, xs, i, v)
}

fn vjp_set_in_bounds(k: usize, dout: &[i64]) -> (Vec<i64>, i64) {
    if dout.is_empty() {
        return (Vec::new(), 0);
    }
    let mut dxs = dout.to_vec();
    let dv = dxs.get(k).copied().unwrap_or(0);
    if k < dxs.len() {
        dxs[k] = 0;
    }
    (dxs, dv)
}

fn vjp_else_handle(h: &OobHandler, xs: &[i64], i: i64, dout: &[i64]) -> (Vec<i64>, i64) {
    if in_bounds(xs.len(), i) {
        vjp_set_in_bounds(i as usize, dout)
    } else {
        match h {
            OobHandler::Empty | OobHandler::ConstArr(_) => (vec![0; xs.len()], 0),
            OobHandler::Passthrough => (dout.to_vec(), 0),
        }
    }
}

fn vjp_guarded_gamma(h: &OobHandler, xs: &[i64], i: i64, dout: &[i64]) -> (Vec<i64>, i64) {
    if !in_bounds(xs.len(), i) {
        return (dout.to_vec(), 0);
    }
    vjp_else_handle(h, xs, i, dout)
}

fn bset_rc(mut cell: RcArr, i: i64, v: i64) -> (RcArr, bool) {
    if !in_bounds(cell.1.len(), i) {
        return (cell, false);
    }
    if cell.0 == 1 {
        cell.1[i as usize] = v;
        return (cell, true);
    }
    let mut copy = cell.1.clone();
    copy[i as usize] = v;
    (RcArr(1, copy), false)
}

fn dot(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b.iter()).map(|(&x, &y)| x * y).sum()
}

fn jvp_loop(xs: &[i64], dxs: &[i64], steps: &[(i64, i64)], dvs: &[i64]) -> Vec<i64> {
    let (mut cur, mut dcur) = (xs.to_vec(), dxs.to_vec());
    for (&(i, v), &dv) in steps.iter().zip(dvs.iter()) {
        if in_bounds(cur.len(), i) {
            cur[i as usize] = v;
            dcur[i as usize] = dv;
        }
    }
    dcur
}

fn eval_loop(h: &OobHandler, xs: &[i64], steps: &[(i64, i64)]) -> Vec<i64> {
    let mut cur = xs.to_vec();
    for &(i, v) in steps {
        cur = eval_guarded_gamma(h, &cur, i, v);
    }
    cur
}

fn vjp_loop(
    h: &OobHandler,
    xs: &[i64],
    steps: &[(i64, i64)],
    dout: &[i64],
) -> (Vec<i64>, Vec<i64>) {
    let mut tape = Vec::with_capacity(steps.len());
    let mut cur = xs.to_vec();
    for &(i, v) in steps {
        tape.push(cur.clone());
        cur = eval_guarded_gamma(h, &cur, i, v);
    }
    let (mut dcur, mut dvs) = (dout.to_vec(), vec![0i64; steps.len()]);
    for k in (0..steps.len()).rev() {
        let (dprev, dv) = vjp_guarded_gamma(h, &tape[k], steps[k].0, &dcur);
        dcur = dprev;
        dvs[k] = dv;
    }
    (dcur, dvs)
}

#[test]
fn ad_vjp_gamma_arrayset_conformance_and_negatives() {
    let pass = OobHandler::Passthrough;
    let handlers = [
        OobHandler::Empty,
        pass.clone(),
        OobHandler::ConstArr(vec![99, -7, 42]),
    ];
    let (xs, dout, dxs_t) = (
        vec![10i64, 20, 30, 40],
        vec![3, -5, 7, 11],
        vec![2, 4, -6, 8],
    );

    // (1) In-bounds: handler invariance, slot i zeroed, j != i preserved, dv += dout[i]
    for i in 0..xs.len() as i64 {
        let (d0, dv0) = vjp_guarded_gamma(&handlers[0], &xs, i, &dout);
        assert_eq!(d0[i as usize], 0);
        assert_eq!(dv0, dout[i as usize]);
        for (j, &dj) in d0.iter().enumerate() {
            if j != i as usize {
                assert_eq!(dj, dout[j]);
            }
        }
        let direct = eval_else_handle(&pass, &xs, i, 77);
        for h in &handlers {
            assert_eq!(eval_guarded_gamma(h, &xs, i, 77), direct);
            assert_eq!(vjp_guarded_gamma(h, &xs, i, &dout), (d0.clone(), dv0));
            assert_eq!(vjp_guarded_gamma(h, &xs, i, &[]), (Vec::new(), 0));
        }
        let (rc1, reused1) = bset_rc(RcArr(1, xs.clone()), i, 77);
        let (rc2, reused2) = bset_rc(RcArr(2, xs.clone()), i, 77);
        assert!(reused1 && rc1.0 == 1 && rc1.1 == direct);
        assert!(!reused2 && rc2.1 == direct);
        assert_eq!(vjp_else_handle(&pass, &xs, i, &dout), (d0, dv0));
    }

    // (2) Out-of-bounds: identity primal, identity dxs, dv = 0; unguarded negative control
    for oob_i in [-3i64, -1, 4, 99] {
        for h in &handlers {
            assert_eq!(eval_guarded_gamma(h, &xs, oob_i, 55), xs);
            assert_eq!(vjp_guarded_gamma(h, &xs, oob_i, &dout), (dout.clone(), 0));
        }
        let (c, reused) = bset_rc(RcArr(1, xs.clone()), oob_i, 55);
        assert!(
            !reused && c.1 == xs && vjp_else_handle(&pass, &xs, oob_i, &dout) == (dout.clone(), 0)
        );
    }
    assert_ne!(
        eval_else_handle(&OobHandler::Empty, &xs, 5, 99),
        eval_else_handle(&pass, &xs, 5, 99)
    );
    assert_ne!(
        vjp_else_handle(&OobHandler::Empty, &xs, 5, &dout),
        vjp_else_handle(&pass, &xs, 5, &dout)
    );

    // (3) Multi-step Theta loop equivalence + exact JVP/VJP dot-product adjointness
    let steps = vec![(1, 50), (-1, 60), (3, 70), (1, 80), (4, 90), (0, 100)];
    let dvs_t = vec![5i64, 9, -3, 12, 4, -7];
    let exp_p = eval_loop(&pass, &xs, &steps);
    let exp_v = vjp_loop(&pass, &xs, &steps, &dout);
    let cell = steps
        .iter()
        .fold(RcArr(1, xs.clone()), |c, &(i, v)| bset_rc(c, i, v).0);
    assert!(cell.0 == 1 && cell.1 == exp_p);
    for h in &handlers {
        assert_eq!(eval_loop(h, &xs, &steps), exp_p);
        assert_eq!(vjp_loop(h, &xs, &steps, &dout), exp_v);
        assert_eq!(vjp_loop(h, &xs, &steps, &[]), (Vec::new(), vec![0; 6]));
    }
    let dy = jvp_loop(&xs, &dxs_t, &steps, &dvs_t);
    assert_eq!(
        dot(&dout, &dy),
        dot(&exp_v.0, &dxs_t) + dot(&exp_v.1, &dvs_t)
    );

    // Negative control: omitting slot-i zeroing breaks adjointness
    let dy1 = jvp_loop(&[1, 2], &[5, 7], &[(0, 9)], &[3]);
    assert_ne!(dot(&[11, 13], &dy1), dot(&[11, 13], &[5, 7]) + 11 * 3);
}

// --- Part 2: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!("{label}: work_ratio {:.2}x out of range", rep.work_ratio).into());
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
fn pmu_vjp_bset_rc1_inplace_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "vjp_bset_rc1_inplace_loop_2k_to_16k",
        2_048,
        RUNS,
        |n| {
            let steps: Vec<(i64, i64)> = (0..n)
                .map(|k| {
                    let idx = if k % 5 == 0 {
                        64 + (k as i64 % 3)
                    } else {
                        (k % 64) as i64
                    };
                    (idx, (k as i64).wrapping_mul(3) ^ 7)
                })
                .collect();
            let dout = core::array::from_fn::<i64, 64, _>(|k| k as i64 + 1);
            (steps, [1i64; 64], dout)
        },
        |(steps, xs_init, dout_init)| {
            let (mut xs_buf, mut dxs_buf) = (*xs_init, *dout_init);
            for &(idx, val) in steps {
                if in_bounds(xs_buf.len(), idx) {
                    xs_buf[idx as usize] = val;
                }
            }
            let mut dv_sum = 0i64;
            for &(idx, _) in steps.iter().rev() {
                if in_bounds(dxs_buf.len(), idx) {
                    let k = idx as usize;
                    dv_sum = dv_sum.wrapping_add(dxs_buf[k]);
                    dxs_buf[k] = 0;
                }
            }
            black_box((xs_buf[0], dxs_buf[63], dv_sum))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("vjp_bset_rc1_inplace_loop_2k_to_16k", &rep)
}

#[test]
fn pmu_vjp_gamma_arrayset_loop_linear_alloc_and_negative_controls() -> TestRes {
    let rep = check_scaling(
        "vjp_gamma_arrayset_loop_tape_512_to_4096",
        512,
        RUNS,
        |n| {
            (0..n)
                .map(|k| {
                    let idx = if k % 7 == 0 { -1 } else { (k % 32) as i64 };
                    (idx, (k as i64) * 5 + 1)
                })
                .collect::<Vec<_>>()
        },
        |steps| {
            let mut xs = vec![0i64; 32];
            let mut in_b_tape = Vec::with_capacity(steps.len());
            for &(idx, val) in steps {
                let ib = in_bounds(32, idx);
                in_b_tape.push(ib);
                if ib {
                    xs[idx as usize] = val;
                }
            }
            let (mut dxs, mut dvs) = (vec![1i64; 32], vec![0i64; steps.len()]);
            for k in (0..steps.len()).rev() {
                if in_b_tape[k] {
                    let slot = steps[k].0 as usize;
                    dvs[k] = dxs[slot];
                    dxs[slot] = 0;
                }
            }
            black_box((xs[0], dxs[0], dvs.len(), dvs.last().copied().unwrap_or(0)))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("vjp_gamma_arrayset_loop_tape_512_to_4096", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        256,
        RUNS,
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        256,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
