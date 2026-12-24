//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror,
//! and Core-0 hardware-PMU `1x -> 8x` scaling verification for
//! `verify/lean/ZedVerify/CodecFusePushAuto.lean` (`crates/zed-opt/src/codec_fuse/`, Law M6).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/CodecFusePushAuto.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Some(bin) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && bin.is_file()
    {
        return Some(bin);
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".local/lean436/bin/lean",
        ".elan/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|cand| cand.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0, 0usize);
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
    const BAD: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "opaque",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
    ];
    let mut hits: Vec<_> = s
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .flat_map(|t| {
            BAD.iter()
                .copied()
                .filter(move |&b| t == b || t.strip_suffix(b).is_some_and(|p| p.ends_with('.')))
        })
        .collect();
    for pat in ["@[implemented_by", "@[extern", "partial def"] {
        if s.contains(pat) {
            hits.push(pat);
        }
    }
    hits
}

#[test]
fn lean_codec_fuse_push_auto_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(
        raw.lines().count() <= 500,
        "CodecFusePushAuto.lean > 500 LOC"
    );
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem bad : False := by sorry",
        "axiom fake : False",
        "partial def spin : Nat := spin",
        "@[implemented_by foo] def f := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty());
    }
    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for t in stripped.lines().map(str::trim) {
        if let Some(n) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(n.to_owned());
        }
        if let Some(n) = t
            .strip_prefix("#guard_msgs in #print axioms ")
            .and_then(|r| r.rsplit('.').next())
        {
            guards.insert(n.to_owned());
        }
    }
    assert!(
        theorems.len() >= 26,
        "expected >= 26 theorems, got {}",
        theorems.len()
    );
    assert_eq!(
        theorems, guards,
        "every theorem must have a matching axiom guard"
    );
    let lean = find_lean_binary().ok_or("lean 4 binary not found")?;
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SinkStep<S> {
    Cont(S),
    Halt(S),
}

type Builder = (u64, u8);
type SinkState<S> = (S, bool);

#[inline]
fn build_step((mut p, mut c): Builder, tok: u8) -> (Builder, Option<(u8, u64)>) {
    p = p.wrapping_mul(31).wrapping_add(u64::from(tok));
    c += 1;
    if c == 4 {
        ((0, 0), Some((((p >> 3) as u8) & 0x07, p)))
    } else {
        ((p, c), None)
    }
}

#[inline]
fn prod_1_to_n(x: u8) -> [u8; 2] {
    [x.wrapping_add(1), x ^ 0x5A]
}

#[inline]
fn map_rec((tag, payload): (u8, u64)) -> u64 {
    payload.wrapping_mul(3).wrapping_add(u64::from(tag))
}

fn unfused_four_stage_collect(xs: &[u8]) -> (Builder, Vec<u64>) {
    let mut toks = Vec::with_capacity(xs.len() * 2);
    for &x in xs {
        toks.extend_from_slice(&prod_1_to_n(x));
    }
    let (mut b, mut recs) = ((0, 0), Vec::with_capacity(toks.len() / 4));
    for tok in toks {
        let (b1, em) = build_step(b, tok);
        b = b1;
        if let Some(r) = em {
            recs.push(r);
        }
    }
    let outs = recs
        .into_iter()
        .filter(|r| (r.0 & 1) == 0)
        .map(map_rec)
        .collect();
    (b, outs)
}

fn fused_theta_fold<S, F>(
    xs: &[u8],
    mut b: Builder,
    mut st: SinkState<S>,
    mut sink: F,
) -> (Builder, SinkState<S>)
where
    F: FnMut(S, u64) -> SinkStep<S>,
{
    for &x in xs {
        for tok in prod_1_to_n(x) {
            let (b1, em) = build_step(b, tok);
            b = b1;
            if let Some(r) = em
                && (r.0 & 1) == 0
                && !st.1
            {
                st = match sink(st.0, map_rec(r)) {
                    SinkStep::Cont(acc) => (acc, false),
                    SinkStep::Halt(acc) => (acc, true),
                };
            }
        }
    }
    (b, st)
}

#[test]
fn codec_fuse_four_stage_parity_and_early_stop() {
    let data: Vec<u8> = (0u8..=191).collect();
    let (ub, uouts) = unfused_four_stage_collect(&data);
    let mut fouts = Vec::new();
    let (fb, fst) = fused_theta_fold(&data, (0, 0), ((), false), |(), o| {
        fouts.push(o);
        SinkStep::Cont(())
    });
    assert_eq!((ub, false, uouts.as_slice()), (fb, fst.1, fouts.as_slice()));

    let add = |a: u64, o: u64| SinkStep::Cont(a.wrapping_add(o));
    let (bh, sh) = fused_theta_fold(&data[..73], (0, 0), (0, false), add);
    assert_eq!(
        fused_theta_fold(&data[73..], bh, sh, add),
        fused_theta_fold(&data, (0, 0), (0, false), add)
    );

    let mut ust = ((0u64, 0u64), false);
    for o in uouts {
        if ust.1 {
            break;
        }
        let next = (ust.0.0.wrapping_add(o), ust.0.1 + 1);
        ust = (next, next.1 >= 5);
    }
    let (eb_f, es_f) = fused_theta_fold(&data, (0, 0), ((0u64, 0u64), false), |(s, c), o| {
        let next = (s.wrapping_add(o), c + 1);
        if next.1 >= 5 {
            SinkStep::Halt(next)
        } else {
            SinkStep::Cont(next)
        }
    });
    assert_eq!((ub, ust), (eb_f, es_f));
    assert!(es_f.1 && es_f.0.1 == 5);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reject {
    Crypto,
    Escape,
    MultiCons,
    Impure,
    ErrOrder,
}

type Site = (bool, bool, usize, bool, &'static [u32], &'static [u32]);

fn admit((crypto, escape, cons, impure, pf, cf): Site) -> Result<(), Reject> {
    if crypto {
        return Err(Reject::Crypto);
    }
    if escape {
        return Err(Reject::Escape);
    }
    if cons != 1 {
        return Err(Reject::MultiCons);
    }
    if impure {
        return Err(Reject::Impure);
    }
    if !pf.is_empty() && !cf.is_empty() && pf != cf {
        return Err(Reject::ErrOrder);
    }
    Ok(())
}

fn fail_pipe(
    fused: bool,
    xs: &[u32],
    p: impl Fn(u32) -> Result<Vec<u32>, u32>,
    c: impl Fn(u32, u32) -> Result<u32, u32>,
) -> Result<u32, u32> {
    if fused {
        let mut acc = 0;
        for &x in xs {
            for t in p(x)? {
                acc = c(acc, t)?;
            }
        }
        Ok(acc)
    } else {
        let mut toks = Vec::new();
        for &x in xs {
            toks.extend(p(x)?);
        }
        toks.into_iter().try_fold(0, c)
    }
}

#[test]
fn codec_fuse_failure_atom_precedence_and_admission_gate() {
    let xs = [1u32, 2, 3];
    let p_err = |x: u32| if x == 2 { Err(10) } else { Ok(vec![x]) };
    let p_pure = |x: u32| Ok(vec![x]);
    let c_pure = |s: u32, t: u32| Ok(s + t);
    let c_err = |s: u32, t: u32| if t == 2 { Err(20) } else { Ok(s + t) };
    let p_same = |x: u32| if x == 2 { Err(7) } else { Ok(vec![x]) };
    let c_same = |s: u32, t: u32| if t == 1 { Err(7) } else { Ok(s + t) };
    let c_diff = |s: u32, t: u32| if t == 1 { Err(20) } else { Ok(s + t) };
    assert_eq!(
        fail_pipe(true, &xs, p_err, c_pure),
        fail_pipe(false, &xs, p_err, c_pure)
    );
    assert_eq!(
        fail_pipe(true, &xs, p_pure, c_err),
        fail_pipe(false, &xs, p_pure, c_err)
    );
    assert_eq!(
        fail_pipe(true, &xs, p_same, c_same),
        fail_pipe(false, &xs, p_same, c_same)
    );
    assert_ne!(
        fail_pipe(true, &[1, 2], p_err, c_diff),
        fail_pipe(false, &[1, 2], p_err, c_diff)
    );

    assert_eq!(admit((false, false, 1, false, &[7], &[7])), Ok(()));
    assert_eq!(
        admit((true, false, 1, false, &[7], &[7])),
        Err(Reject::Crypto)
    );
    assert_eq!(
        admit((false, true, 1, false, &[7], &[7])),
        Err(Reject::Escape)
    );
    assert_eq!(
        admit((false, false, 2, false, &[7], &[7])),
        Err(Reject::MultiCons)
    );
    assert_eq!(
        admit((false, false, 1, true, &[7], &[7])),
        Err(Reject::Impure)
    );
    assert_eq!(
        admit((false, false, 1, false, &[10], &[20])),
        Err(Reject::ErrOrder)
    );
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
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
fn pmu_codec_fuse_push_auto_zero_alloc_vs_unfused_linear() -> TestRes {
    let mk = |n: usize| {
        (0..n)
            .map(|i| (i as u8).wrapping_mul(13))
            .collect::<Vec<u8>>()
    };
    let fused = check_scaling("codec_fuse_theta_zero_alloc", 4_096, RUNS, mk, |inp| {
        let (b, st) = fused_theta_fold(black_box(inp), (0, 0), (0u64, false), |a, o| {
            SinkStep::Cont(a.wrapping_add(o))
        });
        black_box((b.0, st.0))
    })?;
    fused.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("codec_fuse_theta_zero_alloc", &fused)?;

    let unfused = check_scaling("codec_fuse_unfused_alloc", 1_024, RUNS, mk, |inp| {
        let (b, outs) = unfused_four_stage_collect(black_box(inp));
        black_box((b.0, outs.iter().copied().fold(0u64, u64::wrapping_add)))
    })?;
    unfused.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("codec_fuse_unfused_alloc", &unfused)
}

#[test]
fn pmu_codec_fuse_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
        "neg_ctrl_unexpected_alloc",
        256,
        RUNS,
        |n| n,
        |&n| black_box(vec![0xA5u8; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero = check_scaling(
        "neg_ctrl_missing_alloc",
        1_024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc)
        },
    )?;
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
