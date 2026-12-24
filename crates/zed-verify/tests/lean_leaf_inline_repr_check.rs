//! Zero-trust Lean 4 (`--trust=0`) gate, executable conformance vectors, live `zed-zir`
//! boundary-validator + `leaf_inline.rs` cross-checks, and Core-0 hardware-PMU `1x -> 8x`
//! scaling checks for `verify/lean/ZedVerify/LeafInlineReprSound.lean`.

#![forbid(unsafe_code)]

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
    ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueRepr as ZirRepr, ZirError,
    ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/LeafInlineReprSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let paths = [
        ("ELAN_HOME", "bin/lean"),
        ("HOME", ".elan/bin/lean"),
        ("HOME", ".local/lean436/bin/lean"),
    ];
    paths.into_iter().find_map(|(var, rel)| {
        let cand = PathBuf::from(std::env::var_os(var)?).join(rel);
        cand.is_file().then_some(cand)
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
fn lean_leaf_inline_repr_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let stripped = strip_lean_comments(&std::fs::read_to_string(&path)?);
    let banned = [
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
    ];
    for tok in banned {
        assert!(!stripped.contains(tok), "forbidden `{tok}` in Lean proof");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 30, "expected >= 30 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.LeafInlineReprSound.{thm}");
        assert!(stripped.contains(&needle), "missing axiom print `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let lean = find_lean_binary().ok_or("lean binary not found")?;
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

// --- Part 1: Executable Mirror of Lean ValueRepr Lattice & Narrowing Guard ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ModelRepr {
    Mixed,
    UnboxedScalar,
    HeapRc,
    NichedPtr,
}

const ALL_REPRS: [ModelRepr; 4] = [
    ModelRepr::Mixed,
    ModelRepr::UnboxedScalar,
    ModelRepr::HeapRc,
    ModelRepr::NichedPtr,
];

const fn repr_le(a: ModelRepr, b: ModelRepr) -> bool {
    matches!(b, ModelRepr::Mixed) || (a as u8 == b as u8)
}

const fn repr_join(a: ModelRepr, b: ModelRepr) -> ModelRepr {
    if a as u8 == b as u8 {
        a
    } else {
        ModelRepr::Mixed
    }
}

const fn narrows_repr(old: ModelRepr, new: ModelRepr) -> bool {
    !matches!(new, ModelRepr::Mixed) && (new as u8 != old as u8)
}

const fn repr_conflict(outer: ModelRepr, inner: ModelRepr) -> bool {
    !matches!(outer, ModelRepr::Mixed)
        && !matches!(inner, ModelRepr::Mixed)
        && (outer as u8 != inner as u8)
}

const fn repr_compat(outer: ModelRepr, inner: ModelRepr) -> bool {
    !repr_conflict(outer, inner)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BoundaryKind {
    ApplyArg,
    ApplyResult,
    GammaParam,
    GammaResult,
    ThetaInit,
    ThetaBackedge,
    ThetaResult,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BoundarySlot {
    kind: BoundaryKind,
    slot_idx: usize,
    outer: usize,
    inner: usize,
}

const fn mk_slot(kind: BoundaryKind, slot_idx: usize, outer: usize, inner: usize) -> BoundarySlot {
    BoundarySlot {
        kind,
        slot_idx,
        outer,
        inner,
    }
}

fn leaf_inline_guard(
    env: &[ModelRepr],
    pa: &[(usize, usize)],
    call_out: usize,
    body_res: usize,
) -> bool {
    pa.iter().all(|&(p, a)| !narrows_repr(env[p], env[a]))
        && !narrows_repr(env[call_out], env[body_res])
}

fn apply_vmap(pa: &[(usize, usize)], v: usize) -> usize {
    pa.iter()
        .find_map(|&(p, a)| (p == v).then_some(a))
        .unwrap_or(v)
}

fn inline_leaf_slots(
    pa: &[(usize, usize)],
    call_out: usize,
    body_res: usize,
    caller: &[BoundarySlot],
    callee: &[BoundarySlot],
) -> Vec<BoundarySlot> {
    let res = apply_vmap(pa, body_res);
    let mut out = Vec::with_capacity(caller.len() + callee.len());
    for &s in caller {
        let o = if s.outer == call_out { res } else { s.outer };
        let i = if s.inner == call_out { res } else { s.inner };
        out.push(mk_slot(s.kind, s.slot_idx, o, i));
    }
    for &s in callee {
        out.push(mk_slot(
            s.kind,
            s.slot_idx,
            apply_vmap(pa, s.outer),
            apply_vmap(pa, s.inner),
        ));
    }
    out
}

fn check_all_slots(env: &[ModelRepr], slots: &[BoundarySlot]) -> Result<(), BoundarySlot> {
    for &s in slots {
        if repr_conflict(env[s.outer], env[s.inner]) {
            return Err(s);
        }
    }
    Ok(())
}

#[test]
fn executable_model_lattice_and_narrowing_exhaustive_conformance() {
    for &a in &ALL_REPRS {
        assert!(repr_le(a, a) && repr_le(a, ModelRepr::Mixed));
        assert!(!narrows_repr(a, a) && !narrows_repr(a, ModelRepr::Mixed));
        assert!(repr_compat(a, a) && repr_compat(ModelRepr::Mixed, a));
        for &b in &ALL_REPRS {
            assert_eq!(!narrows_repr(a, b), repr_le(a, b));
            assert_eq!(repr_compat(a, b), repr_compat(b, a));
            assert_eq!(repr_join(a, b), repr_join(b, a));
            let univ = ALL_REPRS
                .iter()
                .all(|&p| !repr_compat(a, p) || repr_compat(b, p));
            assert_eq!(!narrows_repr(a, b), univ);
            if repr_le(a, b) && repr_le(b, a) {
                assert_eq!(a, b);
            }
            for &c in &ALL_REPRS {
                if repr_le(a, b) && repr_le(b, c) {
                    assert!(repr_le(a, c));
                }
                assert_eq!(repr_join(repr_join(a, b), c), repr_join(a, repr_join(b, c)));
            }
        }
    }
    let pairs = [
        (ModelRepr::Mixed, ZirRepr::Mixed),
        (ModelRepr::UnboxedScalar, ZirRepr::UnboxedScalar),
        (ModelRepr::HeapRc, ZirRepr::HeapRc),
    ];
    for &(ma, za) in &pairs {
        for &(mb, zb) in &pairs {
            let (mj, zj) = (repr_join(ma, mb), za.union(zb));
            assert_eq!(
                (mj == ModelRepr::Mixed, mj == ModelRepr::HeapRc),
                (zj == ZirRepr::Mixed, zj == ZirRepr::HeapRc)
            );
        }
    }

    let env = [
        ModelRepr::Mixed,
        ModelRepr::HeapRc,
        ModelRepr::UnboxedScalar,
        ModelRepr::Mixed,
        ModelRepr::UnboxedScalar,
        ModelRepr::NichedPtr,
    ];
    let gamma_s = mk_slot(BoundaryKind::GammaResult, 0, 1, 0);
    let theta_s = mk_slot(BoundaryKind::ThetaBackedge, 0, 1, 0);
    let apply_s = mk_slot(BoundaryKind::ApplyArg, 0, 3, 1);
    assert!(check_all_slots(&env, &[gamma_s, theta_s, apply_s]).is_ok());
    assert!(!leaf_inline_guard(&env, &[(3, 3)], 0, 2));
    for slots in [
        inline_leaf_slots(&[(3, 3)], 0, 2, &[gamma_s], &[]),
        inline_leaf_slots(&[(3, 3)], 0, 2, &[theta_s], &[]),
        inline_leaf_slots(&[(3, 4)], 0, 0, &[], &[apply_s]),
        inline_leaf_slots(&[(3, 3)], 0, 5, &[gamma_s], &[]),
    ] {
        assert!(check_all_slots(&env, &slots).is_err());
    }
    assert!(leaf_inline_guard(&env, &[(2, 0)], 1, 0));
    let widened = inline_leaf_slots(&[(2, 0)], 1, 0, &[gamma_s], &[]);
    assert!(check_all_slots(&env, &widened).is_ok());
}

// --- Part 2: Live `crates/zed-codegen/src/leaf_inline.rs` + `zed-zir` Cross-Check ---

fn build_gamma_leaf_zir(body_ty: ZirType, sub_out: bool) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let (mix, str_f) = (
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Str),
    );
    let (bool_f, body_f) = (EdgeFact::typed(ZirType::Bool), EdgeFact::typed(body_ty));

    let mut b = ModuleBuilder::new();
    let (fid, r_leaf, p_leaf) = b.begin_function(
        interner.intern("leaf"),
        &[ParamSpec::new(body_f.clone())],
        true,
        syn,
    )?;
    b.set_region_results(r_leaf, &[p_leaf[0]])?;

    let main_ps = [
        ParamSpec::new(bool_f),
        ParamSpec::new(str_f.clone()),
        ParamSpec::new(body_f.clone()),
    ];
    let (_, r_main, p_main) = b.begin_function(interner.intern("main"), &main_ps, true, syn)?;
    let br_ps = [ParamSpec::new(str_f.clone()), ParamSpec::new(body_f)];
    let (br0, p_br0) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    b.set_region_results(br0, &[p_br0[0]])?;

    let (br1, p_br1) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let p_br1_body = p_br1[1];
    let (_, outs) = b.emit_apply(
        br1,
        ApplyTarget::Direct(fid),
        &[p_br1_body],
        std::slice::from_ref(&mix),
        syn,
    )?;
    b.set_region_results(br1, &[if sub_out { p_br1_body } else { outs[0] }])?;

    let (_, g_outs) = b.emit_gamma(
        r_main,
        p_main[0],
        &[p_main[1], p_main[2]],
        &[br0, br1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(r_main, &[g_outs[0]])?;
    Ok(b.finish())
}

#[test]
fn live_zir_validator_and_leaf_inline_source_cross_check() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-codegen/src");
    let leaf_src = std::fs::read_to_string(root.join("leaf_inline.rs"))?;
    let rest_src = std::fs::read_to_string(root.join("leaf_inline_restitute.rs"))?;
    for sym in [
        "inline_small_leaf_calls",
        "splice_leaf_call",
        "subst.insert",
    ] {
        assert!(leaf_src.contains(sym), "missing `{sym}` in leaf_inline.rs");
    }
    for sym in ["resolve_subst", "apply_subst_in_regions", "clone_node_into"] {
        assert!(rest_src.contains(sym), "missing `{sym}` in restitute");
    }

    assert!(validate_module(&build_gamma_leaf_zir(ZirType::Bool, false)?).is_ok());
    assert!(matches!(
        validate_module(&build_gamma_leaf_zir(ZirType::Bool, true)?),
        Err(ZirError::BoundaryReprMismatch {
            role: "gamma-result",
            outer: ZirRepr::HeapRc,
            inner: ZirRepr::UnboxedScalar,
            ..
        })
    ));
    assert!(validate_module(&build_gamma_leaf_zir(ZirType::Unknown, true)?).is_ok());
    assert!(validate_module(&build_gamma_leaf_zir(ZirType::Str, true)?).is_ok());
    Ok(())
}

// --- Part 3: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({}->{}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!("{label}: work_ratio {:.2}x >= limit", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} {:.2}x > preferred", rep.work_ratio);
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= limit").into());
    }
    Ok(())
}

#[test]
fn pmu_leaf_inline_repr_zero_alloc_and_splice_linear_scaling() -> TestRes {
    let rep_guard = check_scaling(
        "leaf_inline_repr_guard_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let r = ALL_REPRS;
            (0..n)
                .map(|i| (r[i & 3], r[(i >> 2) & 3], r[(i >> 4) & 3]))
                .collect::<Vec<_>>()
        },
        |triples| {
            let mut ok = 0u64;
            for &(o, n, p) in triples {
                if !narrows_repr(o, n) && repr_compat(o, p) && repr_compat(n, p) {
                    ok += 1;
                }
            }
            black_box(ok)
        },
    )?;
    rep_guard.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("leaf_inline_repr_guard_10k_to_80k", &rep_guard)?;

    let rep_splice = check_scaling(
        "leaf_inline_repr_splice_4k_to_32k",
        4_096,
        RUNS,
        |n| {
            let env: Vec<ModelRepr> = (0..n + 2).map(|i| ALL_REPRS[i & 3]).collect();
            use BoundaryKind as BK;
            let ks = [
                BK::ApplyArg,
                BK::ApplyResult,
                BK::GammaParam,
                BK::GammaResult,
                BK::ThetaInit,
                BK::ThetaBackedge,
                BK::ThetaResult,
            ];
            let slots: Vec<BoundarySlot> =
                (0..n).map(|i| mk_slot(ks[i % ks.len()], i, i, i)).collect();
            (env, slots)
        },
        |(env, slots)| {
            let spliced = inline_leaf_slots(&[(0, 0)], 0, 0, slots, &[]);
            black_box((spliced.len(), check_all_slots(env, &spliced).is_ok()))
        },
    )?;
    rep_splice.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("leaf_inline_repr_splice_4k_to_32k", &rep_splice)
}

#[test]
fn pmu_leaf_inline_repr_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_leaf_inline_quadratic_fails_linear",
        64,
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
        "neg_ctrl_leaf_inline_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
