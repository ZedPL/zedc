//! Lean 4 (`--trust=0`) machine-check + Rust parity + Core-0 PMU scaling test
//! for scoped `RegionArena` mark-stack unwinding soundness across tail calls
//! and `@fuel` early exits (`verify/lean/ZedVerify/ArenaTailFuelUnwindSound.lean`):
//! 1. Mark-stack LIFO depth preservation (`enter_region`, `alloc_bump`,
//!    `leave_region`, `leave_all_active`) mirroring `crates/zed-rt/src/region_arena.rs`
//!    and `crates/zed-codegen/src/ssa_ump_arena.rs`,
//! 2. Zero arena object/byte leaks across normal exit, self-tail jump, direct
//!    `return_call`, indirect `return_call_indirect`, and `@fuel` early exhaustion
//!    mirroring `crates/zed-codegen/src/{tail_return_call,ssa_lower_fuel/cleanup}.rs`,
//! 3. Non-escape isolation cross-checked against `zed-zir`/`zed-verify`,
//! 4. Poisoned-heap RC disjointness & Core-0 hardware-PMU `1x -> 8x` scaling
//!    with fail-closed negative controls.

#![forbid(unsafe_code)]

use std::env;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert, verify_region_arena_placements};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    StaticPlacement, ZirModule, ZirType, plan_module_rc, plan_region_arenas, plan_static_memory,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const FAST_RC_CEIL: u64 = 1u64 << 62;
const RC_REGION_ARENA: u64 = FAST_RC_CEIL | 0xA2E4_A2E4;
const REGION_ARENA_FLAG: u16 = 0x4000;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    env::var("HOME")
        .ok()
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (mut out, b) = (String::with_capacity(src.len()), src.as_bytes());
    let (mut i, mut depth) = (0usize, 0usize);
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
            if depth == 0 {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_arena_tail_fuel_unwind_proofs_pass_trust_zero_and_zero_bypass() -> TestRes {
    let lean_file = workspace_root().join("verify/lean/ZedVerify/ArenaTailFuelUnwindSound.lean");
    let src = fs::read_to_string(&lean_file)?;
    let stripped = strip_lean_comments(&src);
    for tok in stripped.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        assert!(
            !matches!(
                tok,
                "sorry"
                    | "admit"
                    | "axiom"
                    | "unsafe"
                    | "implemented_by"
                    | "extern"
                    | "partial"
                    | "opaque"
                    | "native_decide"
            ),
            "forbidden Lean bypass token `{tok}` found in {}",
            lean_file.display()
        );
    }
    let cnt = |p: &str| {
        stripped
            .lines()
            .filter(|l| l.trim_start().starts_with(p))
            .count()
    };
    let thms = cnt("theorem ");
    assert!(thms >= 25, "expected >= 25 theorems, got {thms}");
    assert_eq!(thms, cnt("#print axioms "));
    assert_eq!(thms, cnt("#guard_msgs in"));
    assert!(!src.contains("sorryAx"), "sorryAx forbidden in #guard_msgs");

    let lean_bin = find_lean_binary().ok_or("lean binary not found on PATH or ~/.elan/bin/lean")?;
    let status = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&lean_file)
        .status()?;
    assert!(status.success(), "lean --trust=0 failed on {lean_file:?}");
    Ok(())
}

#[derive(Clone, Copy)]
struct MirrorMark {
    live_objects: u64,
    live_bytes: u64,
    depth: u32,
}

#[derive(Clone, Copy)]
struct MirrorHdr {
    refcount: u64,
    flags: u16,
    alloc_depth: u32,
}

#[derive(Default)]
struct MirrorArena {
    live_objects: u64,
    live_bytes: u64,
    depth: u32,
    reset_count: u64,
    marks: Vec<MirrorMark>,
    objs: Vec<MirrorHdr>,
}

impl MirrorArena {
    fn enter_region(&mut self) {
        self.marks.push(MirrorMark {
            live_objects: self.live_objects,
            live_bytes: self.live_bytes,
            depth: self.depth,
        });
        self.depth += 1;
    }

    fn alloc_bump(&mut self, aligned_bytes: u64) -> MirrorHdr {
        assert!(self.depth > 0);
        let hdr = MirrorHdr {
            refcount: RC_REGION_ARENA,
            flags: REGION_ARENA_FLAG,
            alloc_depth: self.depth,
        };
        self.live_objects += 1;
        self.live_bytes += aligned_bytes;
        self.objs.push(hdr);
        hdr
    }

    fn leave_region(&mut self) {
        if let Some(m) = self.marks.pop() {
            (self.live_objects, self.live_bytes, self.depth) =
                (m.live_objects, m.live_bytes, m.depth);
            self.reset_count += 1;
            self.objs.retain(|o| o.alloc_depth <= m.depth);
        }
    }

    fn leave_all_active(&mut self) {
        while !self.marks.is_empty() {
            self.leave_region();
        }
    }
}

#[derive(Clone, Copy)]
enum Transition {
    NormalExit,
    SelfTailJump,
    DirectReturnCall,
    IndirectReturnCall,
    FuelExhausted,
}

fn is_inline_fast_rc(rc: u64) -> bool {
    (1..FAST_RC_CEIL).contains(&rc)
}

fn is_region_arena_ptr(hdr: MirrorHdr) -> bool {
    hdr.refcount == RC_REGION_ARENA || (hdr.flags & REGION_ARENA_FLAG) != 0
}

fn reject_arena_rc_ptr(poison_trips: &mut u64, hdr: MirrorHdr) -> Result<(), &'static str> {
    if is_region_arena_ptr(hdr) {
        *poison_trips += 1;
        return Err("poisoned-heap guard: RC release called on RegionArena object");
    }
    Ok(())
}

#[test]
fn parity_mark_stack_tail_fuel_unwind_and_poisoned_heap_disjointness() {
    let mut empty = MirrorArena::default();
    empty.leave_all_active();
    assert_eq!(
        (
            empty.depth,
            empty.live_objects,
            empty.live_bytes,
            empty.reset_count
        ),
        (0, 0, 0, 0)
    );

    let exits = [
        Transition::NormalExit,
        Transition::SelfTailJump,
        Transition::DirectReturnCall,
        Transition::IndirectReturnCall,
        Transition::FuelExhausted,
    ];
    let mut poison_trips = 0u64;
    for exit in exits {
        let mut a = MirrorArena::default();
        let mut hdrs = Vec::new();
        for d in 1u32..=4 {
            a.enter_region();
            assert_eq!((a.depth, a.marks.len()), (d, d as usize));
            hdrs.push(a.alloc_bump(u64::from(d) * 32));
        }
        assert_eq!((a.live_objects, a.live_bytes), (4, 320));
        match exit {
            Transition::NormalExit => (0..4).for_each(|_| a.leave_region()),
            _ => a.leave_all_active(),
        }
        assert_eq!((a.depth, a.live_objects, a.live_bytes), (0, 0, 0));
        assert!(a.marks.is_empty() && a.objs.is_empty() && a.reset_count == 4);
        for h in hdrs {
            assert!(is_region_arena_ptr(h) && !is_inline_fast_rc(h.refcount));
            assert!(reject_arena_rc_ptr(&mut poison_trips, h).is_err());
        }
        let heap_hdr = MirrorHdr {
            refcount: FAST_RC_CEIL - 1,
            flags: 0,
            alloc_depth: 0,
        };
        assert!(is_inline_fast_rc(heap_hdr.refcount) && !is_region_arena_ptr(heap_hdr));
        assert!(reject_arena_rc_ptr(&mut poison_trips, heap_hdr).is_ok());
    }
    assert_eq!(poison_trips, 20);

    // Negative counterexample: omitted unwind leaks; after unwind, depth-1 ptr aliases freed.
    let mut leaky = MirrorArena::default();
    leaky.enter_region();
    let dangling = leaky.alloc_bump(64);
    assert_eq!(
        (leaky.live_objects, leaky.live_bytes, leaky.depth),
        (1, 64, 1)
    );
    leaky.leave_all_active();
    assert!(dangling.alloc_depth > leaky.depth);
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn build_nested_arena_module(n_regions: usize) -> Result<ZirModule, Box<dyn Error>> {
    let (mut it, sp) = (Interner::new(), Span::synthetic());
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(
        it.intern("arena_tail_fuel_scale"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, mut acc) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    for _ in 0..n_regions {
        let (b0, p0s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
        let (_, a0) = mb.emit_prim(b0, PrimOp::ArrayMake, &[p0s[0]], arr_fact(), sp)?;
        let (_, a1) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a0, p0s[0]], arr_fact(), sp)?;
        let (_, len) = mb.emit_prim(b0, PrimOp::ArrayLen, &[a1], int_fact(), sp)?;
        mb.set_region_results(b0, &[len])?;
        let (b1, p1s) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
        let (_, sl) = mb.emit_prim(b1, PrimOp::ArrayMake, &[p1s[0]], arr_fact(), sp)?;
        let (_, sl_len) = mb.emit_prim(b1, PrimOp::ArrayLen, &[sl], int_fact(), sp)?;
        mb.set_region_results(b1, &[sl_len])?;
        let (_, outs) = mb.emit_gamma(r0, params[0], &[acc], &[b0, b1], &[int_fact()], sp)?;
        acc = outs[0];
    }
    mb.set_region_results(r0, &[acc])?;
    Ok(mb.finish())
}

#[test]
fn parity_live_zed_verify_arena_non_escape_positive_and_adversarial() -> TestRes {
    let (mut it, sp) = (Interner::new(), Span::synthetic());
    let m_ok = build_nested_arena_module(2)?;
    let rc_ok = plan_module_rc(&m_ok)?;
    let mut mp_ok = plan_static_memory(&m_ok, &rc_ok)?;
    assert!(plan_region_arenas(&m_ok, &rc_ok, &mut mp_ok).promoted_values > 0);
    assert!(verify_region_arena_placements(&m_ok, &rc_ok, &mp_ok).is_ok());
    let cert_ok = build_memory_plan_cert(&m_ok, &it, &mp_ok)?;
    assert!(verify_memory_plan_cert(&m_ok, &it, &rc_ok, &mp_ok, &cert_ok).is_ok());

    // Adversarial 1: escaping outer return forces Heap; forged RegionArena fails closed.
    let mut mb_ret = ModuleBuilder::new();
    let (fid_r, rr, pr) = mb_ret.begin_function(
        it.intern("arena_esc_ret"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_ret.set_entry(fid_r);
    let (_, esc_arr) = mb_ret.emit_prim(rr, PrimOp::ArrayMake, &[pr[0]], arr_fact(), sp)?;
    mb_ret.set_region_results(rr, &[esc_arr])?;
    let m_ret = mb_ret.finish();
    let rc_ret = plan_module_rc(&m_ret)?;
    let mut mp_ret = plan_static_memory(&m_ret, &rc_ret)?;
    assert_eq!(
        plan_region_arenas(&m_ret, &rc_ret, &mut mp_ret).promoted_values,
        0
    );
    assert_eq!(mp_ret.placement(esc_arr), StaticPlacement::Heap);
    mp_ret.value_placement.insert(
        esc_arr,
        StaticPlacement::RegionArena {
            enclosing_region: rr,
        },
    );
    assert!(verify_region_arena_placements(&m_ret, &rc_ret, &mp_ret).is_err());

    // Adversarial 2: loop-carried ThetaBody escape rejected fail-closed.
    let mut mb_th = ModuleBuilder::new();
    let (fid_t, rt, pt) = mb_th.begin_function(
        it.intern("arena_esc_th"),
        &[ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    mb_th.set_entry(fid_t);
    let (_, kf) = mb_th.emit_const(
        rt,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, init_a) = mb_th.emit_prim(rt, PrimOp::ArrayMake, &[pt[0]], arr_fact(), sp)?;
    let (tb, _) = mb_th.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_fact())])?;
    let (_, next_a) = mb_th.emit_prim(tb, PrimOp::ArrayMake, &[pt[0]], arr_fact(), sp)?;
    mb_th.set_region_results(tb, &[kf, next_a])?;
    let (_, outs) = mb_th.emit_theta(rt, tb, &[init_a], &[arr_fact()], sp)?;
    let (_, len) = mb_th.emit_prim(rt, PrimOp::ArrayLen, &[outs[0]], int_fact(), sp)?;
    mb_th.set_region_results(rt, &[len])?;
    let m_th = mb_th.finish();
    let rc_th = plan_module_rc(&m_th)?;
    let mut mp_th = plan_static_memory(&m_th, &rc_th)?;
    let _ = plan_region_arenas(&m_th, &rc_th, &mut mp_th);
    mp_th.value_placement.insert(
        next_a,
        StaticPlacement::RegionArena {
            enclosing_region: tb,
        },
    );
    assert!(verify_region_arena_placements(&m_th, &rc_th, &mp_th).is_err());
    Ok(())
}

#[test]
fn pmu_arena_tail_fuel_unwind_verify_linear_scaling() -> TestRes {
    let rep = check_scaling(
        "arena_tail_fuel_unwind_verify_8_to_64",
        8,
        RUNS,
        |n| {
            let it = Interner::new();
            let m = build_nested_arena_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let mut mp = plan_static_memory(&m, &rc).ok()?;
            let _ = plan_region_arenas(&m, &rc, &mut mp);
            let cert = build_memory_plan_cert(&m, &it, &mp).ok()?;
            Some((n, m, it, rc, mp, cert))
        },
        |slot| {
            let Some((n, m, it, rc, mp, cert)) = slot.as_ref() else {
                return 0usize;
            };
            let a_ok =
                verify_region_arena_placements(m, rc, mp).map_or(0, |r| r.verified_arena_values);
            let p_ok = verify_memory_plan_cert(m, it, rc, mp, cert)
                .map_or(0, |r| r.stack_local_verified + r.region_arena_verified);
            let mut sim = MirrorArena::default();
            for _ in 0..*n {
                sim.enter_region();
                let _ = sim.alloc_bump(64);
            }
            sim.leave_all_active();
            assert_eq!(sim.live_objects, 0);
            black_box(a_ok + p_ok + sim.reset_count as usize)
        },
    )?;
    eprintln!(
        "[lean_arena_tail_fuel_pmu] {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio.is_finite() && rep.work_ratio < HARD_LIMIT_RATIO);
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[lean_arena_tail_fuel_pmu] note: {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_arena_tail_fuel_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "arena_tail_fuel_neg_quadratic",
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

    let alloc_neg = check_scaling(
        "arena_tail_fuel_neg_unexpected_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub_neg = check_scaling(
        "arena_tail_fuel_neg_sublinear_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut x = (n as u64) | 1;
            for _ in 0..32 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            }
            black_box(x)
        },
    )?;
    assert!(
        sub_neg
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}
