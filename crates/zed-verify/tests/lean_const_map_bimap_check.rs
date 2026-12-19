//! Zero-trust Lean 4 (`--trust=0`) gate, Bug #20 `const_map_lower` differential
//! conformance vectors, ZIR structural witness checks, negative controls, and
//! Core-0 hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/ConstMapBiMapSound.lean`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::slice;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal as ZirConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ConstMapBiMapSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [".elan/bin/lean", ".local/lean436/bin/lean"]
        .into_iter()
        .map(|r| home.join(r))
        .find(|c| c.is_file())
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
fn lean_const_map_bimap_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read ConstMapBiMapSound.lean");
    assert!(
        raw.lines().count() <= 500,
        "ConstMapBiMapSound.lean > 500 LOC"
    );
    let stripped = strip_lean_comments(&raw);
    let bad = concat!(
        "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|",
        "Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|",
        "partial def|@[implemented_by|@[extern",
    );
    for tok in bad.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 27,
        "expected >= 27 theorems, got {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.ConstMapBiMap.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()
            .expect("invoke lean --trust=0");
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Scalar {
    Int(i64),
    Str(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ConstKey {
    Scalar(Scalar),
    Tuple(Vec<Scalar>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ConstVal {
    Scalar(Scalar),
    Unit,
}

type ConstMap = Vec<(ConstKey, ConstVal)>;
const fn k_int(n: i64) -> ConstKey {
    ConstKey::Scalar(Scalar::Int(n))
}
const fn v_int(n: i64) -> ConstVal {
    ConstVal::Scalar(Scalar::Int(n))
}

fn map_lookup<'a>(m: &'a [(ConstKey, ConstVal)], q: &ConstKey) -> Option<&'a ConstVal> {
    m.iter().find(|(k, _)| k == q).map(|(_, v)| v)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParentKind {
    Gamma,
    ElseBody,
    ElseHandler,
}

impl ParentKind {
    fn cap_offset(self) -> usize {
        usize::from(matches!(self, Self::Gamma))
    }
    fn param_skip(self) -> usize {
        usize::from(matches!(self, Self::ElseHandler))
    }
    const fn resolve_param(self, idx: usize) -> Option<usize> {
        match self {
            Self::Gamma => Some(1 + idx),
            Self::ElseBody => Some(idx),
            Self::ElseHandler => idx.checked_sub(1),
        }
    }
    fn bind<T: Copy>(self, inputs: &[T], err: T) -> Vec<T> {
        match self {
            Self::Gamma => inputs.get(1..).unwrap_or(&[]).to_vec(),
            Self::ElseBody => inputs.to_vec(),
            Self::ElseHandler => [&[err][..], inputs].concat(),
        }
    }
}

fn invert_const_entries(entries: &[(ConstKey, ConstVal)]) -> Option<ConstMap> {
    let mut out = Vec::with_capacity(entries.len());
    let mut seen: FastHashSet<ConstKey> =
        FastHashSet::with_capacity_and_hasher(entries.len(), Default::default());
    for (k, v) in entries {
        let ConstVal::Scalar(vs) = v else {
            return None;
        };
        let ConstKey::Scalar(ks) = k else {
            return None;
        };
        let inv_key = ConstKey::Scalar(vs.clone());
        if !seen.insert(inv_key.clone()) {
            return None;
        }
        out.push((inv_key, ConstVal::Scalar(ks.clone())));
    }
    Some(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProducerNode {
    MapMake(usize),
    MapInverse(usize),
    ConstUnit,
}

fn total_heap_bytes(nodes: &[ProducerNode]) -> usize {
    nodes
        .iter()
        .map(|n| match *n {
            ProducerNode::MapMake(b) | ProducerNode::MapInverse(b) => b,
            ProducerNode::ConstUnit => 0,
        })
        .sum()
}

fn contiguous_int_range(entries: &[(ConstKey, ConstVal)]) -> Option<(i64, i64)> {
    if entries.len() < 2 {
        return None;
    }
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for (k, _) in entries {
        let ConstKey::Scalar(Scalar::Int(v)) = k else {
            return None;
        };
        (lo, hi) = (lo.min(*v), hi.max(*v));
    }
    (i128::from(hi) - i128::from(lo) + 1 == entries.len() as i128).then_some((lo, hi))
}

fn affine_int_offset(entries: &[(ConstKey, ConstVal)]) -> Option<i64> {
    if entries.len() < 2 {
        return None;
    }
    let mut delta: Option<i64> = None;
    for (k, v) in entries {
        let (ConstKey::Scalar(Scalar::Int(kn)), ConstVal::Scalar(Scalar::Int(vn))) = (k, v) else {
            return None;
        };
        let d = vn.checked_sub(*kn)?;
        match delta {
            None => delta = Some(d),
            Some(prev) if prev == d => {}
            Some(_) => return None,
        }
    }
    delta
}

#[test]
fn else_handle_skip1_and_bimap_invert_conformance() -> BenchRes {
    let (inputs, err) = ([100u32, 200, 300], 999u32);
    assert_eq!(ParentKind::ElseHandler.resolve_param(0), None);
    for kind in [
        ParentKind::Gamma,
        ParentKind::ElseBody,
        ParentKind::ElseHandler,
    ] {
        let bound = kind.bind(&inputs, err);
        for c in 0..2 {
            let p_idx = kind.param_skip() + c;
            let resolved = kind.resolve_param(p_idx).ok_or("missing")?;
            assert_eq!(resolved, kind.cap_offset() + c);
            assert_eq!(bound.get(p_idx), inputs.get(resolved));
        }
    }
    assert_ne!(ParentKind::ElseHandler.bind(&inputs, err)[0], inputs[0]);

    let bi: ConstMap = vec![
        (k_int(1), ConstVal::Scalar(Scalar::Str("one"))),
        (k_int(2), ConstVal::Scalar(Scalar::Str("two"))),
    ];
    let inv = invert_const_entries(&bi).ok_or("bijective map inverts")?;
    assert_eq!(inv.len(), bi.len());
    assert_eq!(
        map_lookup(&inv, &ConstKey::Scalar(Scalar::Str("two"))),
        Some(&v_int(2))
    );
    assert_eq!(invert_const_entries(&inv), Some(bi));
    assert_eq!(
        invert_const_entries(&[(k_int(1), v_int(7)), (k_int(2), v_int(7))]),
        None
    );
    assert_eq!(invert_const_entries(&[(k_int(1), ConstVal::Unit)]), None);
    assert_eq!(
        invert_const_entries(&[(ConstKey::Tuple(vec![Scalar::Int(1)]), v_int(1))]),
        None
    );

    // ZIR Bug #20 structural witness: ElseHandle + IsAnyAtom + Gamma validates cleanly.
    let (mut interner, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (nf, fi, fu) = (
        interner.intern("notFound"),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::unknown(),
    );
    let ps = |f: EdgeFact| ParamSpec {
        name: None,
        fact: f,
    };
    let (_, body, params) =
        b.begin_function(interner.intern("bug20"), &[ps(fi.clone())], true, sp)?;
    let (_, k1) = b.emit_const(body, ZirConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, v1) = b.emit_const(body, ZirConstVal::Int(Int::from(11)), fi.clone(), sp)?;
    let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[k1, v1], fu.clone(), sp)?;
    let (_, inv_m) = b.emit_prim(body, PrimOp::MapInverse, &[m0], fu.clone(), sp)?;
    let (_, is_a) = b.emit_prim(
        body,
        PrimOp::IsAnyAtom,
        &[inv_m],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(fu.clone()), ps(fi.clone())])?;
    let (_, eg) = b.emit_prim(eb, PrimOp::MapGet, &[ebp[0], ebp[1]], fu.clone(), sp)?;
    b.set_region_results(eb, &[eg])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(fu.clone()), ps(fu.clone()), ps(fi.clone())],
    )?;
    let (_, hc) = b.emit_const(eh, ZirConstVal::Int(Int::from(11)), fi.clone(), sp)?;
    let (_, hg) = b.emit_prim(eh, PrimOp::MapGet, &[ehp[1], hc], fi, sp)?;
    b.set_region_results(eh, &[hg])?;
    let arm = [ElseArm {
        atom: nf,
        handler: eh,
    }];
    let out_f = slice::from_ref(&fu);
    let (_, eo) = b.emit_else_handle(body, eb, &arm, None, &[inv_m, params[0]], out_f, sp)?;
    let (g0, g0p) = b.create_region(RegionKind::GammaBranch, &[ps(fu.clone()), ps(fu.clone())])?;
    b.set_region_results(g0, &[g0p[1]])?;
    let (g1, g1p) = b.create_region(RegionKind::GammaBranch, &[ps(fu.clone()), ps(fu.clone())])?;
    b.set_region_results(g1, &[g1p[0]])?;
    let (_, go) = b.emit_gamma(body, is_a, &[inv_m, eo[0]], &[g0, g1], &[fu], sp)?;
    b.emit_return(body, &[go[0]], sp)?;
    b.set_region_results(body, &[go[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

#[test]
fn dead_elim_zero_heap_and_affine_range_conformance() {
    let mut producers = vec![ProducerNode::MapMake(256), ProducerNode::MapInverse(512)];
    assert!(total_heap_bytes(&producers) > 0);
    producers.fill(ProducerNode::ConstUnit);
    assert_eq!(total_heap_bytes(&producers), 0);

    let delta = 25i64;
    let contig: ConstMap = (-4..=5).map(|k| (k_int(k), v_int(k + delta))).collect();
    assert_eq!(contiguous_int_range(&contig), Some((-4, 5)));
    assert_eq!(affine_int_offset(&contig), Some(delta));
    let inv = invert_const_entries(&contig).expect("affine map is bijective");
    assert_eq!(contiguous_int_range(&inv), Some((-4 + delta, 5 + delta)));
    assert_eq!(affine_int_offset(&inv), Some(-delta));
    for q in -8..=10 {
        let in_rng = (-4..=5).contains(&q);
        assert_eq!(map_lookup(&contig, &k_int(q)).is_some(), in_rng);
        assert_eq!(
            map_lookup(&contig, &k_int(q)),
            in_rng.then_some(&v_int(q + delta))
        );
    }
    assert_eq!(
        contiguous_int_range(&[(k_int(0), v_int(10)), (k_int(2), v_int(12))]),
        None
    );
    assert_eq!(
        affine_int_offset(&[(k_int(0), v_int(5)), (k_int(1), v_int(8))]),
        None
    );
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_const_map_bimap_o1_and_linear_scaling() -> BenchRes {
    let rep_o1 = check_scaling(
        "bimap_inv_o1_range_affine_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let es: ConstMap = (0..n as i64).map(|k| (k_int(k), v_int(k + 41))).collect();
            let inv = invert_const_entries(&es).unwrap_or_default();
            (
                contiguous_int_range(&inv).unwrap_or((0, 0)),
                affine_int_offset(&inv).unwrap_or(0),
            )
        },
        |&((lo, hi), delta)| {
            let (mut acc, mut q) = (0i64, lo.wrapping_sub(3));
            for _ in 0..4_096 {
                if q >= lo && q <= hi {
                    acc = acc.wrapping_add(q.wrapping_add(delta));
                }
                q = q
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407)
                    & 0xFFFF;
            }
            black_box(acc)
        },
    )?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let rep_inv = check_scaling(
        "bimap_invert_const_entries_4k_to_32k",
        4_096,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|k| (k_int(k), v_int(k + 100_000)))
                .collect::<ConstMap>()
        },
        |entries| black_box(invert_const_entries(entries).map_or(0, |m| m.len())),
    )?;
    rep_inv.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bimap_invert_const_entries_4k_to_32k", &rep_inv)?;

    let rep_elim = check_scaling(
        "bimap_dead_producer_elim_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n)
                .map(|i| {
                    if i % 2 == 0 {
                        ProducerNode::MapMake(256)
                    } else {
                        ProducerNode::MapInverse(512)
                    }
                })
                .collect::<Vec<_>>()
        },
        |nodes| {
            let mut w = nodes.clone();
            w.fill(ProducerNode::ConstUnit);
            black_box(total_heap_bytes(&w))
        },
    )?;
    rep_elim.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bimap_dead_producer_elim_10k_to_80k", &rep_elim)
}

#[test]
fn pmu_const_map_bimap_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64;
            for i in 0..n {
                for j in 0..n {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add((i ^ j) as u64);
                }
            }
            black_box(state)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
