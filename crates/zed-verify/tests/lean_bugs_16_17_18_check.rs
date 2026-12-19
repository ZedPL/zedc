//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 Rust mirror oracle (including all
//! 3 bug counterexamples), and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for `verify/lean/ZedVerify/Bugs161718Sound.lean`.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashMap, VecDeque};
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

fn find_lean_runner() -> Option<(PathBuf, bool, Option<PathBuf>)> {
    if let Some(b) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && b.is_file()
    {
        return Some((b, false, std::env::var_os("ELAN_HOME").map(PathBuf::from)));
    }
    for (cmd, is_lake) in [("lake", true), ("lean", false)] {
        if Command::new(cmd).arg("--version").output().is_ok() {
            return Some((PathBuf::from(cmd), is_lake, None));
        }
    }
    let mut roots: Vec<PathBuf> = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .into_iter()
        .collect();
    roots.extend(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .map(|a| a.join(".elan")),
    );
    if let Some(h) = std::env::var_os("HOME").map(PathBuf::from) {
        roots.extend([h.join(".elan"), h.join("lean4"), h.join(".local/lean436")]);
    }
    roots.into_iter().find_map(|r| {
        [("bin/lake", true), ("bin/lean", false)]
            .into_iter()
            .find_map(|(sub, lk)| {
                let c = r.join(sub);
                c.is_file()
                    .then(|| (c, lk, r.ends_with(".elan").then_some(r.clone())))
            })
    })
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
            (depth, i) = (depth + 1, i + 2);
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            (depth, i) = (depth - 1, i + 2);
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
        hits.extend(
            BAD.iter()
                .copied()
                .filter(|&b| tok == b || tok.strip_suffix(b).is_some_and(|p| p.ends_with('.'))),
        );
    }
    hits.extend(
        ["@[implemented_by", "@[extern", "partial def"]
            .into_iter()
            .filter(|p| s.contains(p)),
    );
    hits
}

#[test]
fn lean_bugs_16_17_18_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean")
        .join("ZedVerify/Bugs161718Sound.lean");
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem b1 : False := by sorry",
        "theorem b2 : False := by admit",
        "axiom fake : False",
        "opaque hidden : Nat",
        "unsafe def u : Nat := 0",
        "partial def spin : Nat := spin",
        "theorem nd : True := by native_decide",
        "@[implemented_by foo] def f := 1",
        "@[extern \"c_fn\"] def g := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty(), "must reject: {bad}");
    }
    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines().map(str::trim) {
        if let Some(n) = line
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.Bugs161718Sound.{n}"));
        }
        if let Some(p) = line.find("#print axioms ")
            && let Some(n) = line[p + 14..].split_whitespace().next()
        {
            guards.insert(n.to_owned());
        }
    }
    assert!((20..=35).contains(&theorems.len()));
    assert_eq!(theorems, guards, "1:1 #print axioms guard mismatch");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let (bin, is_lake, elan_home) = find_lean_runner().ok_or("lean 4 / lake binary not found")?;
    let mut cmd = Command::new(&bin);
    if let Some(eh) = elan_home {
        cmd.env("ELAN_HOME", eh);
    }
    if is_lake {
        cmd.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean"))
            .args([
                "env",
                "lean",
                "--trust=0",
                "-DwarningAsError=true",
                "ZedVerify/Bugs161718Sound.lean",
            ]);
    } else {
        cmd.args(["--trust=0", "-DwarningAsError=true"]).arg(&path);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}

// --- Part 1: Bug #16 Mirror (Transitive Subst & 7-Kind Child-Region Traversal) ---

fn lookup_subst(m: &[(usize, usize)], v: usize) -> Option<usize> {
    m.iter().find_map(|&(k, val)| (k == v).then_some(val))
}

fn resolve_subst(m: &[(usize, usize)], fuel: usize, mut v: usize) -> usize {
    for _ in 0..fuel {
        match lookup_subst(m, v) {
            Some(next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RvsdgNode {
    Const,
    Prim,
    Gamma(Vec<usize>),
    Theta(usize),
    Lambda(usize),
    ElseHandle(usize, Vec<usize>, Option<usize>),
    ParBool(Vec<usize>),
    ParFork(Vec<usize>),
    DagSchedule(Vec<usize>),
}

fn push_child_regions(node: &RvsdgNode, out: &mut Vec<usize>) {
    match node {
        RvsdgNode::Const | RvsdgNode::Prim => {}
        RvsdgNode::Gamma(bs)
        | RvsdgNode::ParBool(bs)
        | RvsdgNode::ParFork(bs)
        | RvsdgNode::DagSchedule(bs) => out.extend_from_slice(bs),
        RvsdgNode::Theta(b) | RvsdgNode::Lambda(b) => out.push(*b),
        RvsdgNode::ElseHandle(b, hs, d) => {
            out.push(*b);
            out.extend_from_slice(hs);
            out.extend(*d);
        }
    }
}

fn child_regions_buggy(node: &RvsdgNode) -> Vec<usize> {
    if matches!(node, RvsdgNode::ParFork(_) | RvsdgNode::DagSchedule(_)) {
        return Vec::new();
    }
    let mut out = Vec::new();
    push_child_regions(node, &mut out);
    out
}

// --- Part 2 & 3: Bug #17 (Interval/AccDomain) & Bug #18 (DiscardReindex Carrier) ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval(i64, i64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AccDomain {
    Interval(Interval),
    Top,
}

impl Interval {
    const fn mem(self, x: i64) -> bool {
        self.0 <= x && x <= self.1
    }
    fn join(self, o: Self) -> Self {
        Self(self.0.min(o.0), self.1.max(o.1))
    }
    const fn widen(self, next: Self) -> AccDomain {
        if next.0 < self.0 || next.1 > self.1 {
            AccDomain::Top
        } else {
            AccDomain::Interval(self)
        }
    }
}

const fn as_const(d: AccDomain) -> Option<i64> {
    match d {
        AccDomain::Interval(Interval(lo, hi)) if lo == hi => Some(lo),
        AccDomain::Interval(_) | AccDomain::Top => None,
    }
}

const fn odd_step(a: i64, i: usize) -> i64 {
    a.wrapping_add(2 * (i as i64) + 1)
}

fn fold_n(d: AccDomain, init: i64, step: fn(i64, usize) -> i64, n: usize) -> i64 {
    if n == 0 {
        init
    } else if let Some(c) = as_const(d) {
        c
    } else {
        (0..n).fold(init, step)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Carrier {
    Range,
    Array,
    Map,
    Set,
}

const fn discard_carrier(c: Carrier) -> Carrier {
    match c {
        Carrier::Range | Carrier::Array | Carrier::Map => Carrier::Map,
        Carrier::Set => Carrier::Set,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TaggedColl(Carrier, Vec<(i64, i64)>);

fn eval_discard(c: &TaggedColl, p: fn(i64) -> bool) -> TaggedColl {
    TaggedColl(
        discard_carrier(c.0),
        c.1.iter().copied().filter(|&(k, _)| !p(k)).collect(),
    )
}

fn eval_reindex(c: &TaggedColl, f: fn(i64) -> i64) -> TaggedColl {
    TaggedColl(Carrier::Map, c.1.iter().map(|&(k, v)| (f(k), v)).collect())
}

#[test]
fn bugs_16_17_18_mirror_oracle_and_counterexamples() {
    let chain = [(3, 2), (2, 1), (1, 99)];
    assert_eq!(resolve_subst(&chain, 3, 3), 99);
    assert_eq!(resolve_subst(&chain, 3, 99), 99);
    assert_eq!(lookup_subst(&chain, 3).unwrap_or(3), 2);
    let cyc = [(10, 10), (20, 21), (21, 20)];
    for fuel in 0..=12 {
        assert_eq!(resolve_subst(&cyc, fuel, 10), 10);
        assert!(matches!(resolve_subst(&cyc, fuel, 20), 20 | 21));
    }

    let (pf, ds) = (
        RvsdgNode::ParFork(vec![10, 11]),
        RvsdgNode::DagSchedule(vec![20, 21]),
    );
    assert!(child_regions_buggy(&pf).is_empty() && child_regions_buggy(&ds).is_empty());
    let mut kids = Vec::new();
    for node in [
        RvsdgNode::Const,
        RvsdgNode::Prim,
        RvsdgNode::Gamma(vec![1]),
        RvsdgNode::Theta(2),
        RvsdgNode::Lambda(3),
        RvsdgNode::ElseHandle(4, vec![5], Some(6)),
        RvsdgNode::ParBool(vec![7]),
        pf,
        ds,
    ] {
        push_child_regions(&node, &mut kids);
    }
    assert_eq!(kids, vec![1, 2, 3, 4, 5, 6, 7, 10, 11, 20, 21]);

    let s0 = Interval(0, 0);
    let j = s0.join(Interval(-3, 5));
    assert!(j.mem(0) && j.mem(-3) && j.mem(5));
    assert_eq!(s0.widen(Interval(0, 1)), AccDomain::Top);
    assert_eq!(as_const(AccDomain::Interval(s0)), Some(0));
    assert!(!s0.mem(odd_step(0, 0)));
    for n in 0..=32 {
        let exact = fold_n(AccDomain::Top, 0, odd_step, n);
        assert_eq!(exact, (n as i64) * (n as i64));
        assert_eq!(fold_n(AccDomain::Top, 0, odd_step, n), exact);
    }
    assert_eq!(fold_n(AccDomain::Interval(s0), 0, odd_step, 5), 0);
    assert_eq!(fold_n(AccDomain::Top, 0, odd_step, 5), 25);

    for c in [Carrier::Range, Carrier::Array, Carrier::Map, Carrier::Set] {
        assert_eq!(discard_carrier(discard_carrier(c)), discard_carrier(c));
        let coll = TaggedColl(c, vec![(0, 10), (1, 20), (2, 30)]);
        let lhs = eval_discard(&eval_reindex(&coll, |k| k + 1), |k| k == 2);
        let rhs = eval_reindex(&eval_discard(&coll, |k| k + 1 == 2), |k| k + 1);
        assert_eq!(lhs, rhs);
        assert!(eval_discard(&coll, |k| k == 0).0 == discard_carrier(c));
    }
    let rng = TaggedColl(Carrier::Range, vec![(0, 10), (1, 20)]);
    let arr = TaggedColl(Carrier::Array, vec![(0, 10), (1, 20)]);
    assert!(eval_discard(&rng, |k| k == 0).0 != Carrier::Range);
    assert!(eval_discard(&arr, |k| k == 1).0 != Carrier::Array);
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
fn pmu_bug16_region_scan_and_subst_linear_alloc() -> TestRes {
    let rep = check_scaling(
        "bug16_region_scan_subst_256_to_2048",
        256,
        RUNS,
        |n| {
            let regions: Vec<_> = (0..n)
                .map(|i| match (i + 1 < n, i % 7) {
                    (false, _) => RvsdgNode::Const,
                    (true, 0) => RvsdgNode::Gamma(vec![i + 1]),
                    (true, 1) => RvsdgNode::Theta(i + 1),
                    (true, 2) => RvsdgNode::Lambda(i + 1),
                    (true, 3) => RvsdgNode::ElseHandle(i + 1, Vec::new(), None),
                    (true, 4) => RvsdgNode::ParBool(vec![i + 1]),
                    (true, 5) => RvsdgNode::ParFork(vec![i + 1]),
                    (true, _) => RvsdgNode::DagSchedule(vec![i + 1]),
                })
                .collect();
            let subst: HashMap<_, _> = (0..n)
                .filter(|&i| i % 3 != 2 && i + 1 < n)
                .map(|i| (i, i + 1))
                .collect();
            (regions, subst)
        },
        |(regions, subst)| {
            let (mut q, mut kids, mut vis) =
                (VecDeque::with_capacity(regions.len()), Vec::new(), 0usize);
            q.push_back(0usize);
            while let Some(rid) = q.pop_front() {
                vis += 1;
                kids.clear();
                push_child_regions(&regions[rid], &mut kids);
                q.extend(kids.iter().copied());
            }
            let mut acc = 0usize;
            for v in 0..regions.len() {
                let mut cur = v;
                for _ in 0..4 {
                    match subst.get(&cur).copied() {
                        Some(nx) if nx != cur => cur = nx,
                        _ => break,
                    }
                }
                acc = acc.wrapping_add(cur);
            }
            black_box((vis, acc))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bug16_region_scan_subst_256_to_2048", &rep)
}

#[test]
fn pmu_bug17_fold_and_bug18_carrier_linear_zero_alloc_and_negatives() -> TestRes {
    let rep = check_scaling(
        "bug17_18_fold_carrier_10k_to_80k",
        10_000,
        RUNS,
        |n| n,
        |&n| {
            let sum = fold_n(AccDomain::Top, 0, odd_step, n);
            let (mut iv, mut tag_acc) = (Interval(0, 0), 0usize);
            let cs = [Carrier::Range, Carrier::Array, Carrier::Map, Carrier::Set];
            for i in 0..n {
                iv = iv.join(Interval(0, i as i64));
                tag_acc = tag_acc.wrapping_add(discard_carrier(cs[i & 3]) as usize);
            }
            black_box((sum, iv.1, tag_acc))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("bug17_18_fold_carrier_10k_to_80k", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        256,
        RUNS,
        |n| n,
        |&n| {
            black_box(
                (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i ^ j) as u64))
                    .fold(0u64, u64::wrapping_add),
            )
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
