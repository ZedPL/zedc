//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror,
//! and Core-0 hardware-PMU `1x -> 8x` verification for
//! `verify/lean/ZedVerify/LoopPeelPolyBudgetSound.lean`.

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
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/LoopPeelPolyBudgetSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Some(bin) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && bin.is_file()
    {
        return Some(bin);
    }
    if let Some(cand) = std::env::var_os("ELAN_HOME").map(|e| PathBuf::from(e).join("bin/lean"))
        && cand.is_file()
    {
        return Some(cand);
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
    for tok in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        for &b in BAD {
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
fn lean_loop_peel_poly_budget_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem bad : False := by sorry",
        "axiom fake : False",
        "partial def spin : Nat := spin",
        "@[implemented_by foo] def f := 1",
        "@[extern \"c_fn\"] def g := 1",
        "theorem nd : True := by native_decide",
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
            theorems.insert(format!("ZedVerify.LoopPeelPolyBudgetSound.{name}"));
        }
        if let Some(pos) = t.find("#print axioms ")
            && let Some(name) = t[pos + "#print axioms ".len()..].split_whitespace().next()
        {
            guards.insert(name.to_owned());
        }
    }
    assert!(theorems.len() >= 35, "expected >= 35 theorems");
    assert_eq!(theorems, guards, "missing #print axioms guard");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let lean = find_lean_binary().ok_or("lean 4 binary not found")?;
    let out = Command::new(&lean)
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

// --- Part 1: 1-Iteration Theta Loop Peeling Mirror ---

fn theta_eval(
    body: fn(i64) -> i64,
    cond: fn(i64) -> bool,
    mut fuel: usize,
    mut s: i64,
) -> Option<(i64, usize)> {
    while cond(s) {
        fuel = fuel.checked_sub(1)?;
        s = body(s);
    }
    Some((s, fuel))
}

fn peel1_eval(
    body: fn(i64) -> i64,
    cond: fn(i64) -> bool,
    fuel: usize,
    init: i64,
) -> Option<(i64, usize)> {
    if !cond(init) {
        return Some((init, fuel));
    }
    let rem = fuel.checked_sub(1)?;
    let s1 = body(init);
    if cond(s1) {
        theta_eval(body, cond, rem, s1)
    } else {
        Some((s1, rem))
    }
}

fn theta_trace(
    body: fn(i64) -> i64,
    cond: fn(i64) -> bool,
    mut fuel: usize,
    mut s: i64,
) -> Option<(Vec<i64>, usize)> {
    let mut tr = Vec::new();
    while cond(s) {
        fuel = fuel.checked_sub(1)?;
        tr.push(s);
        s = body(s);
    }
    tr.push(s);
    Some((tr, fuel))
}

fn peel1_trace(
    body: fn(i64) -> i64,
    cond: fn(i64) -> bool,
    fuel: usize,
    init: i64,
) -> Option<(Vec<i64>, usize)> {
    if !cond(init) {
        return Some((vec![init], fuel));
    }
    let rem = fuel.checked_sub(1)?;
    let s1 = body(init);
    if cond(s1) {
        let (mut rest, left) = theta_trace(body, cond, rem, s1)?;
        let mut tr = Vec::with_capacity(rest.len() + 1);
        tr.push(init);
        tr.append(&mut rest);
        Some((tr, left))
    } else {
        Some((vec![init, s1], rem))
    }
}

// --- Part 2: @fuel(n) & @cryptosafe Peel Gating Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoopForm {
    Unpeeled,
    Peeled,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FuelOutcome {
    Ok(i64, usize),
    Exhausted(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchEvent {
    HeaderCheck(bool),
    PeelFastExit,
    PeelEnterLoop,
}

const fn apply_peel_pass(has_fuel: bool, is_cryptosafe: bool, form: LoopForm) -> LoopForm {
    if !has_fuel && !is_cryptosafe {
        LoopForm::Peeled
    } else {
        form
    }
}

fn eval_fuel_metered(mut fuel: usize, mut taken: usize, mut s: i64) -> FuelOutcome {
    while s > 0 {
        let Some(next) = fuel.checked_sub(1) else {
            return FuelOutcome::Exhausted(taken);
        };
        (fuel, taken, s) = (next, taken + 1, s - 1);
    }
    FuelOutcome::Ok(s, fuel)
}

fn eval_loop_with_fuel(form: LoopForm, fuel: usize, init: i64) -> FuelOutcome {
    match form {
        LoopForm::Unpeeled => eval_fuel_metered(fuel, 0, init),
        LoopForm::Peeled if init > 0 => eval_fuel_metered(fuel, 1, init - 1),
        LoopForm::Peeled => FuelOutcome::Ok(init, fuel),
    }
}

fn crypto_trace(form: LoopForm, mut rem: usize, mut s: i64) -> Vec<BranchEvent> {
    let mut evs = Vec::with_capacity(rem);
    if rem > 0 && form == LoopForm::Peeled {
        if s <= 0 {
            evs.push(BranchEvent::PeelFastExit);
            return evs;
        }
        evs.push(BranchEvent::PeelEnterLoop);
        (s, rem) = (s - 1, rem - 1);
    }
    while rem > 0 {
        rem -= 1;
        let c = s > 0;
        evs.push(BranchEvent::HeaderCheck(c));
        if c {
            s -= 1;
        } else {
            break;
        }
    }
    evs
}

// --- Part 3 & 4: Polymorphization Specialization & Compile-DAG Budget Mirror ---

fn generic_eval(tag: u32, v: i64) -> i64 {
    v.wrapping_mul(i64::from(tag) + 1)
        .wrapping_add(i64::from(tag))
}

type SpecEntry = (u32, fn(u32, i64) -> i64);

fn specialize_all(max_clones: usize, sites: &[u32]) -> Vec<SpecEntry> {
    let mut tbl: Vec<SpecEntry> = Vec::with_capacity(max_clones.min(sites.len()));
    for &t in sites {
        if !tbl.iter().any(|&(k, _)| k == t) && tbl.len() < max_clones {
            tbl.push((t, generic_eval));
        }
    }
    tbl
}

fn dispatch_call(tbl: &[SpecEntry], tag: u32, v: i64) -> i64 {
    tbl.iter()
        .find(|&&(k, _)| k == tag)
        .map_or_else(|| generic_eval(tag, v), |&(_, f)| f(tag, v))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BudgetState(usize, usize);

impl BudgetState {
    const fn charge(self, cost: usize) -> Option<Self> {
        match self.1.checked_add(cost) {
            Some(next) if next <= self.0 => Some(Self(self.0, next)),
            _ => None,
        }
    }

    fn try_commit<T: Copy>(self, cost: usize, cur: T, next: T) -> (T, Self) {
        self.charge(cost).map_or((cur, self), |st| (next, st))
    }
}

#[test]
fn loop_peel_poly_budget_conformance() {
    let body: fn(i64) -> i64 = |x| x - 1;
    let cond: fn(i64) -> bool = |x| x > 0;
    for init in [0i64, 1, 2, 5, 12] {
        for fuel in [0usize, 1, 2, 5, 16] {
            assert_eq!(
                peel1_eval(body, cond, fuel, init),
                theta_eval(body, cond, fuel, init)
            );
            assert_eq!(
                peel1_trace(body, cond, fuel, init),
                theta_trace(body, cond, fuel, init)
            );
        }
    }

    let fuel_form = apply_peel_pass(true, false, LoopForm::Unpeeled);
    let cs_form = apply_peel_pass(false, true, LoopForm::Unpeeled);
    assert_eq!(
        (fuel_form, cs_form),
        (LoopForm::Unpeeled, LoopForm::Unpeeled)
    );
    assert_eq!(
        eval_loop_with_fuel(fuel_form, 0, 1),
        FuelOutcome::Exhausted(0)
    );
    assert_ne!(
        eval_loop_with_fuel(LoopForm::Peeled, 0, 1),
        eval_loop_with_fuel(LoopForm::Unpeeled, 0, 1)
    );
    assert_eq!(
        crypto_trace(cs_form, 4, 2),
        crypto_trace(LoopForm::Unpeeled, 4, 2)
    );
    assert_ne!(
        crypto_trace(LoopForm::Peeled, 2, 1),
        crypto_trace(LoopForm::Unpeeled, 2, 1)
    );

    let sites = [1u32, 2, 1, 3, 4, 5, 2, 6];
    for max_clones in [0usize, 1, 3, 8] {
        let tbl = specialize_all(max_clones, &sites);
        assert!(tbl.len() <= max_clones);
        for t in 0u32..8 {
            for v in [-5i64, 0, 7, 42] {
                assert_eq!(dispatch_call(&tbl, t, v), generic_eval(t, v));
            }
        }
    }

    let (mut st, mut val) = (BudgetState(10, 0), 0u64);
    for (cost, delta) in [(3usize, 10u64), (4, 20), (5, 99), (3, 30)] {
        let prev = st.1;
        (val, st) = st.try_commit(cost, val, val + delta);
        assert!(st.1 >= prev && st.1 <= st.0);
    }
    assert_eq!((val, st.1), (60, 10));
    assert!(BudgetState(0, 0).charge(1).is_none());
}

// --- Part 5: Core-0 Hardware-PMU 1x -> 8x Verification & Negative Controls ---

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
    let _ = PREFERRED_RATIO;
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_peel1_theta_eval_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "peel1_theta_eval_10k_to_80k",
        10_000,
        RUNS,
        |n| n as i64,
        |&n| {
            black_box(peel1_eval(
                |x| black_box(x) - 1,
                |x| x > 0,
                (n + 1) as usize,
                n,
            ))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("peel1_theta_eval_10k_to_80k", &rep)
}

#[test]
fn pmu_poly_budget_linear_alloc_and_negative_controls() -> TestRes {
    let rep = check_scaling(
        "poly_budget_dag_256_to_2048",
        256,
        RUNS,
        |n| (0..n as u32).map(|i| i % 8).collect::<Vec<_>>(),
        |sites| {
            let (mut st, mut acc) = (BudgetState(sites.len() * 2, 0), 0i64);
            for chunk in sites.chunks(4) {
                let tbl = specialize_all(4, chunk);
                (_, st) = st.try_commit(tbl.len(), acc, acc.wrapping_add(1));
                for &t in chunk {
                    acc = acc.wrapping_add(dispatch_call(&tbl, t, 3));
                }
            }
            black_box((acc, st.1))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("poly_budget_dag_256_to_2048", &rep)?;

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
