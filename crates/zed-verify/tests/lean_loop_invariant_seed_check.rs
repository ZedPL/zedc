//! Zero-trust Lean 4 (`--trust=0`) gate, executable phase-seeding & `verify_hoist_cert`
//! conformance tests, and hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/LoopInvariantSeedSound.lean`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::slice::from_ref;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, HoistCert, HoistCheckError, HoistStepCert, HoistStepKind, compute_hoist_cert_digest,
    verify_hoist_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, Purity, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, alpha_hash_module, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type BuiltMod = (ZirModule, Interner, RegionId, RegionId, Vec<NodeId>);
type CertPair = (ZirModule, ZirModule, HoistCert, Interner);
const RUNS: usize = 5;
const GRID: [Phase; 8] = [
    Phase::Static,
    Phase::InitOnce,
    Phase::LoopInvariant(0),
    Phase::LoopInvariant(1),
    Phase::LoopInvariant(2),
    Phase::WaveReactive(0),
    Phase::WaveReactive(1),
    Phase::Dynamic,
];

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME").map(PathBuf::from);
    [
        Some(PathBuf::from("/working_dir/.elan/bin/lean")),
        std::env::var_os("ELAN_HOME").map(|e| PathBuf::from(e).join("bin/lean")),
        home.as_ref().map(|h| h.join(".elan/bin/lean")),
    ]
    .into_iter()
    .flatten()
    .find(|p| p.is_file())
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
fn lean_loop_invariant_seed_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/LoopInvariantSeedSound.lean");
    let stripped = strip_lean_comments(&std::fs::read_to_string(&path)?);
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
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 30, "expected >= 30 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.LoopInvariantSeedSound.{thm}");
        assert!(stripped.contains(&needle), "missing axiom guard `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    let lean = find_lean_binary().ok_or("lean 4 binary must be available")?;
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

// --- Part 2: Executable Phase Lattice & Real `verify_hoist_cert` Conformance ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Static,
    InitOnce,
    LoopInvariant(u16),
    WaveReactive(u16),
    Dynamic,
}

impl Phase {
    const fn key(self) -> (u8, u16) {
        match self {
            Self::Static => (0, 0),
            Self::InitOnce => (1, 0),
            Self::LoopInvariant(d) => (2, d),
            Self::WaveReactive(d) => (3, d),
            Self::Dynamic => (4, u16::MAX),
        }
    }

    fn join(self, other: Self) -> Self {
        if self.key() >= other.key() {
            self
        } else {
            other
        }
    }

    const fn call_arg(self) -> Self {
        match self {
            Self::WaveReactive(w) => Self::WaveReactive(w),
            Self::Dynamic => Self::Dynamic,
            Self::Static | Self::InitOnce | Self::LoopInvariant(_) => Self::Static,
        }
    }
}

const fn seed_param(called: bool, init_once: bool, crypto: bool) -> Phase {
    match (crypto, called && !init_once) {
        (true, _) => Phase::Dynamic,
        (false, true) => Phase::LoopInvariant(0),
        (false, false) => Phase::InitOnce,
    }
}

fn can_hoist(ins: &[Phase], from_d: u16, dst_d: u16, crypto: bool, impure: bool) -> bool {
    let lim = Phase::LoopInvariant(dst_d).key();
    from_d > dst_d
        && !crypto
        && !impure
        && ins
            .iter()
            .all(|p| !matches!(p, Phase::WaveReactive(_) | Phase::Dynamic) && p.key() <= lim)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Pure,
    Cryptosafe,
    Impure,
    Fallible,
    LoopVariant,
}

fn emit_inv_chain(
    b: &mut ModuleBuilder,
    reg: RegionId,
    lhs0: ValueId,
    rhs: ValueId,
    chain_len: usize,
    op0: PrimOp,
    f0: EdgeFact,
) -> Result<(Vec<NodeId>, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut nodes = Vec::with_capacity(chain_len);
    let (n0, mut cur) = b.emit_prim(reg, op0, &[lhs0, rhs], f0, sp)?;
    nodes.push(n0);
    for _ in 1..chain_len {
        let (nj, nxt) = b.emit_prim(reg, PrimOp::Add, &[cur, rhs], fi.clone(), sp)?;
        nodes.push(nj);
        cur = nxt;
    }
    Ok((nodes, cur))
}

fn build_called_theta_module(
    chain_len: usize,
    mode: Mode,
    hoisted: bool,
) -> Result<BuiltMod, Box<dyn Error>> {
    let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fh, rh, ph) =
        b.begin_function(it.intern("helper"), &[pi.clone(), pi.clone()], false, sp)?;
    if mode == Mode::Cryptosafe {
        b.record_cryptosafe(fh);
    }
    let (_, c0) = b.emit_const(rh, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (mut inv_nodes, mut hoisted_last) = (Vec::new(), None);
    if hoisted {
        let (ns, v) = emit_inv_chain(&mut b, rh, ph[1], ph[1], chain_len, PrimOp::Mul, fi.clone())?;
        inv_nodes = ns;
        hoisted_last = Some(v);
    }
    let (rth, tp) =
        b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi.clone()])?;
    let (_, tc1) = b.emit_const(rth, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(rth, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let acc_rhs = if let Some(hval) = hoisted_last {
        hval
    } else {
        let mut f0 = fi.clone();
        if mode == Mode::Impure {
            f0.purity = Purity::Impure;
        }
        let op0 = if mode == Mode::Fallible {
            PrimOp::Div
        } else {
            PrimOp::Mul
        };
        let lhs0 = if mode == Mode::LoopVariant {
            tp[0]
        } else {
            tp[2]
        };
        let (ns, v) = emit_inv_chain(&mut b, rth, lhs0, tp[2], chain_len, op0, f0)?;
        inv_nodes = ns;
        v
    };
    let (_, v_acc) = b.emit_prim(rth, PrimOp::Add, &[tp[1], acc_rhs], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(rth, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(rth, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(rth, &[v_cont, v_i, v_acc, tp[2]])?;
    let (_, t_outs) = b.emit_theta(
        rh,
        rth,
        &[ph[0], c0, ph[1]],
        &[fi.clone(), fi.clone(), fi.clone()],
        sp,
    )?;
    b.set_region_results(rh, &[t_outs[1]])?;
    let (fm, rm, pm) = b.begin_function(it.intern("main"), &[pi.clone(), pi], true, sp)?;
    b.set_entry(fm);
    let (_, c10) = b.emit_const(rm, ConstVal::Int(Int::from(10)), fi.clone(), sp)?;
    let (_, co) = b.emit_apply(
        rm,
        ApplyTarget::Direct(fh),
        &[c10, pm[1]],
        from_ref(&fi),
        sp,
    )?;
    let (_, out) = b.emit_prim(rm, PrimOp::Add, &[co[0], pm[0]], fi, sp)?;
    b.set_region_results(rm, &[out])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, it, rh, rth, inv_nodes))
}

fn build_hoist_cert_pair(chain_len: usize, mode: Mode) -> Result<CertPair, Box<dyn Error>> {
    let (before, interner, rh, rth, inv_nodes) = build_called_theta_module(chain_len, mode, false)?;
    let (after, it_a, _, _, _) = build_called_theta_module(chain_len, mode, true)?;
    let steps: Vec<HoistStepCert> = inv_nodes
        .iter()
        .enumerate()
        .map(|(i, &node)| HoistStepCert {
            node,
            from_region: rth,
            to_region: rh,
            from_depth: 1,
            to_depth: 0,
            kind: HoistStepKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
            remapped_inputs: if i == 0 { 2 } else { 1 },
        })
        .collect();
    let before_hash = alpha_hash_module(&before, &interner)?;
    let after_hash = alpha_hash_module(&after, &it_a)?;
    let cert_digest = compute_hoist_cert_digest(before_hash, after_hash, &steps, &[], &[]);
    let cert = HoistCert {
        before_hash,
        after_hash,
        steps,
        known_non_zero_trip_loops: Vec::new(),
        discharged_fallible_nodes: Vec::new(),
        cert_digest,
    };
    Ok((before, after, cert, interner))
}

#[test]
fn loop_invariant_seed_and_hoist_cert_conformance_with_negatives() -> TestRes {
    for &a in &GRID {
        assert_eq!(
            (a.join(a), Phase::Static.join(a), Phase::Dynamic.join(a)),
            (a, a, Phase::Dynamic)
        );
        for &b in &GRID {
            assert_eq!(a.join(b), b.join(a));
            assert!(a.key() > b.key() || a.call_arg().key() <= b.call_arg().key());
            for &c in &GRID {
                assert_eq!(a.join(b).join(c), a.join(b.join(c)));
            }
        }
    }

    let seed = seed_param(true, false, false);
    assert_eq!(seed, Phase::LoopInvariant(0));
    assert!(seed.key() < Phase::WaveReactive(0).key());
    assert_eq!(seed_param(true, false, true), Phase::Dynamic);
    let non_react = seed.join(Phase::InitOnce.call_arg());
    assert_eq!(non_react, Phase::LoopInvariant(0));
    assert!(can_hoist(&[non_react, Phase::Static], 1, 0, false, false));

    let react = seed.join(Phase::WaveReactive(0).call_arg());
    assert_eq!(react, Phase::WaveReactive(0));
    for (p, cr, imp) in [
        (react, false, false),
        (Phase::Dynamic, false, false),
        (Phase::LoopInvariant(1), false, false),
        (Phase::LoopInvariant(0), true, false),
        (Phase::LoopInvariant(0), false, true),
    ] {
        assert!(!can_hoist(&[p], 1, 0, cr, imp));
    }

    let (before, after, cert, it) = build_hoist_cert_pair(4, Mode::Pure)?;
    let audit = verify_hoist_cert(&before, &after, &cert, &it)?;
    assert_eq!((audit.grade, audit.steps_verified), (Grade::Proved, 4));

    type ErrPred = fn(&HoistCheckError) -> bool;
    let negs: [(Mode, ErrPred); 4] = [
        (Mode::Cryptosafe, |e| {
            matches!(e, HoistCheckError::CryptosafeNode(_))
        }),
        (Mode::Impure, |e| {
            matches!(e, HoistCheckError::ImpureNode(_))
        }),
        (Mode::LoopVariant, |e| {
            matches!(e, HoistCheckError::LoopVariantDependency(_))
        }),
        (Mode::Fallible, |e| {
            matches!(e, HoistCheckError::FallibleInZeroTripLoop(_))
        }),
    ];
    for (mode, pred) in negs {
        let (b, a, c, it) = build_hoist_cert_pair(1, mode)?;
        let err = verify_hoist_cert(&b, &a, &c, &it)
            .err()
            .ok_or("expected fail-closed hoist rejection")?;
        assert!(pred(&err), "unexpected error: {err:?}");
    }
    Ok(())
}

// --- Part 3: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
        return Err(format!("{label}: work_ratio {:.2}x", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} > preferred");
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {:?}", rep.bytes_ratio).into());
    }
    Ok(())
}

#[test]
fn pmu_loop_invariant_hoist_cert_and_lattice_scaling_with_negatives() -> TestRes {
    let rep_cert = check_scaling(
        "verify_hoist_cert_loop_inv_64_to_512",
        64,
        RUNS,
        |n| build_hoist_cert_pair(n, Mode::Pure).expect("build hoist cert fixture"),
        |(b, a, c, it)| black_box(verify_hoist_cert(b, a, c, it).map_or(0, |r| r.steps_verified)),
    )?;
    rep_cert.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("verify_hoist_cert_loop_inv_64_to_512", &rep_cert)?;

    let rep_lat = check_scaling(
        "phase_lattice_hoist_gate_sweep_2048_to_16384",
        2_048,
        RUNS,
        |n| (0..n).map(|i| GRID[i % GRID.len()]).collect::<Vec<_>>(),
        |phases| {
            let (mut admitted, mut acc) = (0u64, Phase::Static);
            for &p in phases {
                let eff = Phase::LoopInvariant(0).join(p.call_arg());
                acc = acc.join(eff);
                admitted = admitted.wrapping_add(u64::from(can_hoist(&[eff], 1, 0, false, false)));
            }
            black_box((admitted, acc.key()))
        },
    )?;
    rep_lat.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("phase_lattice_hoist_gate_sweep_2048_to_16384", &rep_lat)?;

    let quad = check_scaling(
        "neg_ctrl_quad",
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
        "neg_ctrl_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let zero_alloc = check_scaling(
        "neg_ctrl_zero",
        1_024,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).fold(0u64, u64::wrapping_add)),
    )?;
    assert!(
        zero_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
