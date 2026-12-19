//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 Rust mirror oracle, live `zed-zir`
//! `plan_module_rc`/`verify_rc_balance` conformance (including leak & UAF rejections),
//! and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `verify/lean/ZedVerify/RcRestituteGammaMovedOuterSound.lean`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RcOp as ZirRcOp, RegionKind, ZirType,
    plan_module_rc, verify_rc_balance,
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
fn lean_rc_restitute_gamma_moved_outer_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/RcRestituteGammaMovedOuterSound.lean");
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem b : False := by sorry",
        "theorem b : False := by admit",
        "axiom f : False",
        "opaque h : Nat",
        "unsafe def u := 0",
        "partial def p := p",
        "theorem n : True := by native_decide",
        "@[implemented_by x] def f := 1",
        "@[extern \"c\"] def g := 1",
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
            theorems.insert(format!("ZedVerify.RcRestituteGammaMovedOuterSound.{n}"));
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
                "ZedVerify/RcRestituteGammaMovedOuterSound.lean",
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

// --- Part 1: 1-to-1 Rust Mirror of Lean Perceus Operational Model ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RcError {
    Leak(usize),
    DoubleFree,
    UseAfterFree,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RcState {
    Live(usize),
    Fault(RcError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RcOp {
    Dup,
    Borrow,
    Consume,
    Drop,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Branch(usize, usize, usize); // (branch_id, owned_uses, borrowed_uses)

#[derive(Clone, Debug, PartialEq, Eq)]
struct GammaSpec(bool, bool, bool, bool, Vec<Branch>);

const fn step_rc(st: RcState, op: RcOp) -> RcState {
    match st {
        RcState::Fault(e) => RcState::Fault(e),
        RcState::Live(0) => match op {
            RcOp::Drop => RcState::Fault(RcError::DoubleFree),
            RcOp::Dup | RcOp::Borrow | RcOp::Consume => RcState::Fault(RcError::UseAfterFree),
        },
        RcState::Live(n) => match op {
            RcOp::Dup => RcState::Live(n + 1),
            RcOp::Borrow => RcState::Live(n),
            RcOp::Consume | RcOp::Drop => RcState::Live(n - 1),
        },
    }
}

const fn check_balanced(st: RcState) -> RcState {
    match st {
        RcState::Live(0) => RcState::Live(0),
        RcState::Live(k) => RcState::Fault(RcError::Leak(k)),
        RcState::Fault(e) => RcState::Fault(e),
    }
}

fn plan_moved_outer(s: &GammaSpec) -> (bool, Vec<usize>) {
    let ok = s.0 && !s.1 && !s.2 && !s.3 && s.4.iter().any(|b| b.1 > 0);
    if ok {
        (true, s.4.iter().map(|b| b.0).collect())
    } else {
        (false, Vec::new())
    }
}

fn push_branch_trace(owned_in_br: bool, b: Branch, out: &mut Vec<RcOp>) {
    if owned_in_br && b.1 == 0 {
        out.extend(std::iter::repeat_n(RcOp::Borrow, b.2));
        out.push(RcOp::Drop);
    } else {
        out.extend(std::iter::repeat_n(
            RcOp::Dup,
            if owned_in_br { b.1 - 1 } else { b.1 },
        ));
        out.extend(std::iter::repeat_n(RcOp::Borrow, b.2));
        out.extend(std::iter::repeat_n(RcOp::Consume, b.1));
    }
}

fn eval_path(moved: bool, owned_in_br: bool, b: Branch, post: usize) -> (RcState, usize) {
    let run_n = |st, op, n| (0..n).fold(st, |acc, _| step_rc(acc, op));
    let st0 = RcState::Live(1);
    let (mut st, mut rc_ops) = if owned_in_br && b.1 == 0 {
        (step_rc(run_n(st0, RcOp::Borrow, b.2), RcOp::Drop), 1)
    } else {
        let d = if owned_in_br { b.1 - 1 } else { b.1 };
        let s1 = run_n(run_n(st0, RcOp::Dup, d), RcOp::Borrow, b.2);
        (run_n(s1, RcOp::Consume, b.1), d)
    };
    st = run_n(st, RcOp::Borrow, post);
    if !moved {
        (st, rc_ops) = (step_rc(st, RcOp::Drop), rc_ops + 1);
    }
    (check_balanced(st), rc_ops)
}

#[test]
fn rc_restitute_gamma_moved_outer_mirror_oracle_and_counterexamples() {
    for (o, d, r) in [
        (true, false, false),
        (false, false, false),
        (true, true, false),
        (true, false, true),
    ] {
        for post in 0..=2usize {
            for k0 in 0..=3usize {
                for k1 in 0..=2usize {
                    let (b0, b1) = (k1, k0 % 3);
                    let spec = GammaSpec(
                        o,
                        d,
                        r,
                        post > 0,
                        vec![Branch(0, k0, b0), Branch(1, k1, b1)],
                    );
                    let (moved, ob) = plan_moved_outer(&spec);
                    for &br in &spec.4 {
                        let (st, ops) = eval_path(moved, ob.contains(&br.0), br, post);
                        assert_eq!(st, RcState::Live(0));
                        if moved {
                            let (_, bops) = eval_path(false, false, br, 0);
                            assert!(ops <= bops);
                            if br.1 >= 1 {
                                assert_eq!(ops + 2, bops);
                            }
                        }
                    }
                }
            }
        }
    }
    let (cx_c, cx_u, cx_b) = (Branch(0, 1, 0), Branch(1, 0, 0), Branch(2, 0, 2));
    assert_eq!(
        eval_path(true, false, cx_u, 0).0,
        RcState::Fault(RcError::Leak(1))
    );
    assert_eq!(
        eval_path(true, false, cx_b, 0).0,
        RcState::Fault(RcError::Leak(1))
    );
    assert_eq!(
        eval_path(true, true, cx_c, 1).0,
        RcState::Fault(RcError::UseAfterFree)
    );
    assert_eq!(
        eval_path(true, true, cx_u, 1).0,
        RcState::Fault(RcError::UseAfterFree)
    );
    let mut dbl = Vec::new();
    push_branch_trace(true, cx_c, &mut dbl);
    dbl.push(RcOp::Drop);
    let st = dbl.into_iter().fold(RcState::Live(1), step_rc);
    assert_eq!(check_balanced(st), RcState::Fault(RcError::DoubleFree));
}

// --- Part 2: Live `zed-zir` Compiler Conformance (plan_module_rc + verify_rc_balance) ---

#[test]
fn compiler_rc_restitute_gamma_moved_outer_conformance() -> TestRes {
    let mut interner = Interner::new();
    let (f_dead, f_live) = (interner.intern("gamma_dead"), interner.intern("gamma_live"));
    let (syn, bool_f, str_f) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Str),
    );
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f_dead, &[ParamSpec::new(bool_f.clone())], true, syn)?;
    let (_, s_dead) = b.emit_const(r0, ConstVal::Str("dead".to_owned()), str_f.clone(), syn)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br0, &[s_dead])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_alt) = b.emit_const(br1, ConstVal::Str("alt".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(br1, &[s_alt])?;
    let sf = std::slice::from_ref(&str_f);
    let (n_g_dead, g0) = b.emit_gamma(r0, p0[0], &[], &[br0, br1], sf, syn)?;
    b.set_region_results(r0, &[g0[0]])?;

    let (_, r1, p1) = b.begin_function(f_live, &[ParamSpec::new(bool_f)], true, syn)?;
    let (_, s_live) = b.emit_const(r1, ConstVal::Str("live".to_owned()), str_f.clone(), syn)?;
    let (br2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br2, &[s_live])?;
    let (br3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_alt2) = b.emit_const(br3, ConstVal::Str("alt2".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(br3, &[s_alt2])?;
    let (n_g_live, g1) = b.emit_gamma(r1, p1[0], &[], &[br2, br3], sf, syn)?;
    b.set_region_results(r1, &[g1[0], s_live])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(plan.moved_outer_values(n_g_dead), &[s_dead]);
    assert_eq!(
        plan.region(br1).map(|r| &r.entry_ops[..]),
        Some(&[ZirRcOp::Drop(s_dead)][..])
    );
    assert!(plan.moved_outer_values(n_g_live).is_empty());

    let mut bad = plan.clone();
    if let Some(rp) = bad.regions.get_mut(br1) {
        rp.entry_ops.clear();
    }
    assert!(verify_rc_balance(&m, &bad).is_err());
    let mut bad_uaf = plan;
    bad_uaf.moved_outer.insert(n_g_live, vec![s_live]);
    assert!(verify_rc_balance(&m, &bad_uaf).is_err());
    Ok(())
}

// --- Part 3: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
fn pmu_gamma_moved_outer_plan_and_trace_linear_alloc() -> TestRes {
    let rep = check_scaling(
        "gamma_moved_outer_plan_256_to_2048",
        256,
        RUNS,
        |n| {
            GammaSpec(
                true,
                false,
                false,
                false,
                (0..n).map(|i| Branch(i, i % 3, i % 2)).collect(),
            )
        },
        |spec| {
            let (_, ob) = plan_moved_outer(spec);
            let (mut ops, mut ok) = (Vec::with_capacity(spec.4.len() * 4), 0usize);
            for &b in &spec.4 {
                ops.clear();
                push_branch_trace(true, b, &mut ops);
                let st = ops.iter().copied().fold(RcState::Live(1), step_rc);
                if check_balanced(st) == RcState::Live(0) {
                    ok += 1;
                }
            }
            black_box((ob.len(), ok))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("gamma_moved_outer_plan_256_to_2048", &rep)
}

#[test]
fn pmu_gamma_moved_outer_eval_zero_alloc_and_negatives() -> TestRes {
    let rep = check_scaling(
        "gamma_moved_outer_eval_4k_to_32k",
        4_096,
        RUNS,
        |n| (0..n).map(|i| Branch(i, i % 4, i % 3)).collect::<Vec<_>>(),
        |brs| {
            let ok = brs
                .iter()
                .filter(|&&b| eval_path(true, true, b, 0).0 == RcState::Live(0))
                .count();
            black_box(ok)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("gamma_moved_outer_eval_4k_to_32k", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
        "neg_ctrl_alloc",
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
