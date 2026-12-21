//! End-to-end verification, 4-way `< 1 MB` stripped ELF parity, forged `HoistCert`
//! rejection, per-function `@cryptosafe` isolation, selfhost mirror, and Core-0 PMU scaling.

#![forbid(unsafe_code)]

use std::{cell::RefCell, error::Error, fs, hint::black_box, path::Path, process::Command};

use zed_benchkit::{
    BytesExpectation as BExp, CountingAllocator, WorkExpectation as WExp, WorkMetric, check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, middle_end::MiddleEndLevel, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::*;
use zed_opt::{FuseConfig, LawConfig, fuse_module, optimize_laws};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{FileId, Span};
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_verify::hoist_cert::{
    HoistCert, HoistCertBytesError as BErr, HoistCheckError as HErr, HoistStepCert, HoistStepKind,
    KIND_HOIST_CERT, compute_hoist_cert_digest, decode_hoist_cert, encode_hoist_cert,
    verify_hoist_cert_bytes, verify_hoist_cert_strict,
};
use zed_verify::{CertError, Grade};
use zed_zir::*;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
type HOut = (FuncId, RegionId, RegionId, ValueId, NodeId, NodeId, NodeId);
const DENY: &[&str] = &[
    "zed_driver",
    "zed_opt",
    "zed_stage",
    "zed_verify",
    "cranelift",
];

struct Fx {
    m: ZirModule,
    intr: Interner,
    kp: ValueId,
    fc: FuncId,
    ns: [NodeId; 5],
    rs: [RegionId; 4],
}

fn emit_helper(
    b: &mut ModuleBuilder,
    i: &mut Interner,
    nm: &str,
    cs: bool,
    imp: bool,
) -> Result<(HOut, Option<NodeId>), Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, rf, pf) = b.begin_function(i.intern(nm), &[pi.clone(), pi.clone()], false, sp)?;
    if cs {
        b.record_cryptosafe(fid);
    }
    let (_, c0) = b.emit_const(rf, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (rt, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (_, tc1) = b.emit_const(rt, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(rt, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let n_imp = if imp {
        let mut ef = EdgeFact::typed(ZirType::Int);
        ef.purity = Purity::Impure;
        Some(b.emit_prim(rt, PrimOp::Add, &[tp[2], tc1], ef, sp)?.0)
    } else {
        None
    };
    let (ni, vi) = b.emit_prim(rt, PrimOp::Mul, &[tp[2], tp[2]], fi.clone(), sp)?;
    let (nv, va) = b.emit_prim(rt, PrimOp::Add, &[tp[1], vi], fi.clone(), sp)?;
    let (_, vn) = b.emit_prim(rt, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, vc) = b.emit_prim(rt, PrimOp::Gt, &[vn, tc0], fb, sp)?;
    b.set_region_results(rt, &[vc, vn, va, tp[2]])?;
    let tfs = [fi.clone(), fi.clone(), fi];
    let (nt, to) = b.emit_theta(rf, rt, &[pf[0], c0, pf[1]], &tfs, sp)?;
    b.set_region_results(rf, &[to[1]])?;
    Ok(((fid, rf, rt, pf[1], ni, nv, nt), n_imp))
}

fn build_fx(with_impure: bool) -> Result<Fx, Box<dyn Error>> {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let ((fc, rc, rt, kp, n_inv, n_var, n_th), imp) =
        emit_helper(&mut b, &mut intr, "helper", false, with_impure)?;
    let ((fcs, rcs, rtcs, _, n_cs, _, _), _) =
        emit_helper(&mut b, &mut intr, "cs_helper", true, false)?;
    let (fm, rm, pm) = b.begin_function(intr.intern("main"), &[pi.clone(), pi], true, sp)?;
    b.set_entry(fm);
    let f1 = [fi.clone()];
    let (_, oa) = b.emit_apply(rm, ApplyTarget::Direct(fc), &[pm[0], pm[1]], &f1, sp)?;
    let (_, ob) = b.emit_apply(rm, ApplyTarget::Direct(fcs), &[pm[0], pm[1]], &f1, sp)?;
    let (_, sum) = b.emit_prim(rm, PrimOp::Add, &[oa[0], ob[0]], fi, sp)?;
    b.set_region_results(rm, &[sum])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(Fx {
        m,
        intr,
        kp,
        fc,
        ns: [n_inv, n_var, n_th, n_cs, imp.unwrap_or(n_inv)],
        rs: [rc, rt, rcs, rtcs],
    })
}

fn step(node: NodeId, from_region: RegionId, to_region: RegionId, rem: usize) -> HoistStepCert {
    let kind = HoistStepKind::LoopInvariant {
        target_depth: 0,
        lazy_guarded: false,
    };
    HoistStepCert {
        node,
        from_region,
        to_region,
        from_depth: 1,
        to_depth: 0,
        kind,
        remapped_inputs: rem,
    }
}

fn mk_cert(bh: Digest, s: Vec<HoistStepCert>, nz: Vec<NodeId>, ds: Vec<NodeId>) -> HoistCert {
    let cert_digest = compute_hoist_cert_digest(bh, bh, &s, &nz, &ds);
    HoistCert {
        before_hash: bh,
        after_hash: bh,
        steps: s,
        known_non_zero_trip_loops: nz,
        discharged_fallible_nodes: ds,
        cert_digest,
    }
}

fn hoist_one(fx: &Fx) -> Result<(HoistOutcome, HoistCert), Box<dyn Error>> {
    let mut hp = HoistPlan::default();
    let kind = HoistKind::LoopInvariant {
        target_depth: 0,
        lazy_guarded: false,
    };
    hp.directives.push(HoistDirective {
        node: fx.ns[0],
        kind,
    });
    hp.known_non_zero_trip_loops.insert(fx.ns[2]);
    let out = hoist_invariant_subgraphs(&fx.m, &hp)?;
    let c = build_hoist_cert(&fx.m, &out, &hp, &fx.intr)?;
    Ok((out, c))
}

fn count_thetas(m: &ZirModule, fid: FuncId) -> usize {
    let Some(f) = m.funcs.get(fid) else { return 0 };
    let (mut st, mut cnt) = (vec![f.body], 0usize);
    while let Some(rid) = st.pop() {
        for &nid in m.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            match m.nodes.get(nid).map(|n| &n.kind) {
                Some(NodeKind::Theta { body }) => {
                    cnt += 1;
                    st.push(*body);
                }
                Some(NodeKind::Gamma { branches }) => {
                    st.extend_from_slice(m.gamma_branches(*branches).unwrap_or(&[]));
                }
                Some(NodeKind::Lambda { body, .. }) => st.push(*body),
                _ => {}
            }
        }
    }
    cnt
}

fn emit_fusible_fn(
    b: &mut ModuleBuilder,
    intr: &mut Interner,
    nm: &str,
    cs: bool,
    callee: Option<FuncId>,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps_spec = [ParamSpec::new(fa.clone()), ParamSpec::new(fi.clone())];
    let (fid, r, ps) = b.begin_function(intr.intern(nm), &ps_spec, true, sp)?;
    if cs {
        b.record_cryptosafe(fid);
    }
    let (_, z) = b.emit_const(r, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, emp) = b.emit_prim(r, PrimOp::ArrayMake, &[], fa, sp)?;
    let (_, elen) = b.emit_prim(r, PrimOp::ArrayLen, &[emp], fi.clone(), sp)?;
    let (_, len) = b.emit_prim(r, PrimOp::ArrayLen, &[ps[0]], fi.clone(), sp)?;
    let (_, has) = b.emit_prim(r, PrimOp::Gt, &[len, z], fb.clone(), sp)?;
    let mut gs = Vec::new();
    for _ in 0..2 {
        let tps = [ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())];
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &tps)?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], fi.clone(), sp)?;
        let v = if let Some(cid) = callee {
            let f1 = [fi.clone()];
            b.emit_apply(tb, ApplyTarget::Direct(cid), &[el], &f1, sp)?
                .1[0]
        } else {
            el
        };
        let (_, s) = b.emit_prim(tb, PrimOp::Add, &[tp[1], v], fi.clone(), sp)?;
        let (_, o) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o], fi.clone(), sp)?;
        let (_, c) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], fb.clone(), sp)?;
        b.set_region_results(tb, &[c, ni, s])?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[z])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let tfs = [fi.clone(), fi.clone()];
        let (_, tv) = b.emit_theta(lb, tb, &[z, z], &tfs, sp)?;
        b.set_region_results(lb, &[tv[1]])?;
        let f1 = [fi.clone()];
        let (_, gv) = b.emit_gamma(r, has, &[], &[eb, lb], &f1, sp)?;
        gs.push(gv[0]);
    }
    let (_, s0) = b.emit_prim(r, PrimOp::Add, &[gs[0], gs[1]], fi.clone(), sp)?;
    let (_, s1) = b.emit_prim(r, PrimOp::Add, &[s0, elen], fi, sp)?;
    b.set_region_results(r, &[s1])?;
    Ok(fid)
}

#[test]
fn licm_seed_loop_invariant_zero_hoists_and_verifies_hoist_cert() -> Res {
    let fx = build_fx(false)?;
    let mut spec = WaveRootSpec::default();
    spec.loop_min_trips.insert(fx.ns[2], 8);
    let plan = plan_reactivity(&fx.m, &spec, &ReactivityProfile::balanced())?;
    let want = ReactiveAction::HoistLoopInvariant {
        target_depth: 0,
        lazy_guarded: false,
    };
    assert!(
        plan.stratum_of(fx.ns[0]) == Some(ChangeStratum::LoopInvariant(0))
            && plan.action_of(fx.ns[0]) == Some(want)
            && plan.stratum_of(fx.ns[3]) == Some(ChangeStratum::HotTransient)
            && plan.action_of(fx.ns[3]) == Some(ReactiveAction::InlineRecompute)
    );

    let (out, c) = hoist_one(&fx)?;
    assert!(out.report.hoisted_loop_invariant == 1 && out.report.refused_unsafe_count == 0);
    let raw = encode_hoist_cert(&c);
    assert_eq!(raw[10], KIND_HOIST_CERT);
    assert_eq!(decode_hoist_cert(&raw)?, c);
    let a1 = verify_hoist_cert_strict(&fx.m, &out.module, &c, &fx.intr)?;
    assert!(a1.grade == Grade::Proved && a1.steps_verified == 1);
    let a2 = verify_hoist_cert_bytes(&fx.m, &out.module, &raw, &fx.intr)?;
    assert_eq!(a2, a1);

    spec.wave_values.insert(fx.kp);
    let wp = plan_reactivity(&fx.m, &spec, &ReactivityProfile::balanced())?;
    assert!(
        wp.stratum_of(fx.ns[0]) == Some(ChangeStratum::WaveReactive(0))
            && wp.action_of(fx.ns[0]) == Some(ReactiveAction::InlineRecompute)
    );
    Ok(())
}

#[test]
fn hoist_cert_rejects_forged_side_tables_and_unsafe_hoists() -> Res {
    let fx = build_fx(true)?;
    let bh = alpha_hash_module(&fx.m, &fx.intr)?;
    let oob = NodeId(99_999);
    let chk = |s, nz, ds, e| {
        let c = mk_cert(bh, s, nz, ds);
        let r = verify_hoist_cert_strict(&fx.m, &fx.m, &c, &fx.intr);
        assert_eq!(r, Err(e));
    };
    chk(vec![], vec![oob], vec![], HErr::NodeOutOfBounds(oob));
    chk(
        vec![],
        vec![fx.ns[0]],
        vec![],
        HErr::UnsupportedNodeKind(fx.ns[0]),
    );
    chk(vec![], vec![], vec![oob], HErr::NodeOutOfBounds(oob));
    chk(
        vec![],
        vec![],
        vec![fx.ns[2]],
        HErr::UnsupportedNodeKind(fx.ns[2]),
    );
    for (n, fr, tr, e) in [
        (fx.ns[3], fx.rs[3], fx.rs[2], HErr::CryptosafeNode(fx.ns[3])),
        (
            fx.ns[1],
            fx.rs[1],
            fx.rs[0],
            HErr::LoopVariantDependency(fx.ns[1]),
        ),
        (fx.ns[4], fx.rs[1], fx.rs[0], HErr::ImpureNode(fx.ns[4])),
    ] {
        chk(vec![step(n, fr, tr, 2)], vec![], vec![], e);
    }
    let mut bdig = mk_cert(bh, vec![], vec![], vec![]);
    bdig.cert_digest = Digest::from_bytes([0x5a; 32]);
    let eb = encode_hoist_cert(&bdig);
    let e1 = verify_hoist_cert_bytes(&fx.m, &fx.m, &eb, &fx.intr);
    let e2 = verify_hoist_cert_bytes(&fx.m, &fx.m, &[0u8; 12], &fx.intr);
    assert!(matches!(e1, Err(BErr::Verify(HErr::CertDigestMismatch))));
    assert!(matches!(e2, Err(BErr::Decode(CertError::BadMagic))));
    Ok(())
}

#[test]
fn per_function_cryptosafe_guards_unblock_siblings_in_laws_and_fuse() -> Res {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let ps1 = [ParamSpec::new(fi)];
    let (fstep, rstep, pstep) = b.begin_function(intr.intern("cs_step"), &ps1, true, sp)?;
    b.record_cryptosafe(fstep);
    b.set_region_results(rstep, &[pstep[0]])?;
    let fs = emit_fusible_fn(&mut b, &mut intr, "secret_fold", true, None)?;
    let fp = emit_fusible_fn(&mut b, &mut intr, "public_sibling", false, None)?;
    let fc = emit_fusible_fn(&mut b, &mut intr, "calls_crypto", false, Some(fstep))?;
    b.set_entry(fp);
    let m = b.finish();
    validate_module(&m)?;
    assert!(m.is_cryptosafe_func(fs) && !m.is_cryptosafe_func(fp));
    let blen = |z: &ZirModule, f: FuncId| {
        z.funcs
            .get(f)
            .map_or(0, |d| z.regions.get(d.body).map_or(0, |r| r.nodes.len()))
    };
    let (sn, st) = (blen(&m, fs), count_thetas(&m, fs));
    let (pt, ct) = (count_thetas(&m, fp), count_thetas(&m, fc));

    let laws = optimize_laws(&m, &intr, &LawConfig::default())?;
    assert!(laws.stats.rewrites_applied > 0);
    assert_eq!(blen(&laws.module, fs), sn);
    let fused = fuse_module(&laws.module, &intr, &FuseConfig::release())?;
    assert!(fused.stats.fusions_applied > 0 && count_thetas(&fused.module, fp) < pt);
    assert_eq!(blen(&fused.module, fs), sn);
    assert!(count_thetas(&fused.module, fs) == st && count_thetas(&fused.module, fc) == ct);
    Ok(())
}

#[test]
fn four_way_differential_parity_stripped_elf_under_1mb_and_selfhost_mirror() -> Res {
    let src = "\
@cryptosafe\nct_mix(n: int, k: int) -> int { loop i { initial .acc = 0; while i < n; acc' = acc + (k ^ i); }.acc }\n\
pub_licm(n: int, k: int) -> int { loop i { initial .acc = 0; while i < n; inv = (k * k) + (k * 3) + 7; acc' = acc + inv + i; }.acc }\n\
main() -> int = pub_licm(16, 5) + ct_mix(8, 3);\n";
    let mode = SyntaxMode::DotAssign;
    let diff = verify_differential_with_mode("licm_4way.zed", src, &OracleConfig::default(), mode)?;
    assert!(
        diff.kernel_canonical == diff.jit_pre_pe_canonical
            && diff.kernel_canonical == diff.jit_post_pe_canonical
            && diff.kernel_canonical == diff.aot_canonical
            && diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
    );

    let cfg_rel = CompileConfig::at(MiddleEndLevel::Release);
    let comp = compile_source_with_mode("licm_4way.zed", src, cfg_rel, mode)?;
    let dir = std::env::temp_dir().join(format!("zed_licm_aot_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let exe = dir.join("licm_bin");
    build_aot(&comp, &BuildConfig::new(&exe))?;
    let info = inspect_elf64(&fs::read(&exe)?)?;
    assert!(info.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let syms = info.defined.iter().map(|s| s.name.as_str());
    let all_syms = syms.chain(info.undefined.iter().map(String::as_str));
    assert!(
        all_syms
            .into_iter()
            .all(|n| DENY.iter().all(|d| !n.contains(d)))
    );
    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    assert!(out.status.success() && stdout.trim() == diff.kernel_canonical);
    let _ = fs::remove_dir_all(&dir);

    let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    let cfg = PackageConfig {
        syntax_mode: mode,
        ..PackageConfig::default()
    };
    for rel in ["verify/hoist_cert.zed", "stage/reactive/seed.zed"] {
        let ws = load_workspace_from_file(&sh.join(rel), &cfg)?;
        assert!(!ws.has_errors(), "{rel}: workspace errors");
        let linked = link_workspace_to_source(&ws);
        let mut intr = Interner::new();
        let cc = CheckConfig::DOT_ASSIGN;
        let (p, r, t) = check_module_source_with_config(FileId(0), &linked, &mut intr, cc);
        assert!(p.errors.is_empty() && r.errors.is_empty() && t.diags.error_count() == 0);
    }
    Ok(())
}

#[test]
fn core0_pmu_1x_to_8x_scaling_and_negative_controls() -> Res {
    let fx = build_fx(false)?;
    let (out, c) = hoist_one(&fx)?;
    let aud = verify_hoist_cert_strict(&fx.m, &out.module, &c, &fx.intr)?;
    assert_eq!(aud.grade, Grade::Proved);
    let (rc_b, rc_a) = (plan_module_rc(&fx.m)?, plan_module_rc(&out.module)?);
    let jb = JitModule::compile(&fx.m, &rc_b, JitConfig::default())?;
    let ja = JitModule::compile(&out.module, &rc_a, JitConfig::default())?;
    let fid = fx.fc;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (an, ak) = (OwnedWord::int(256), OwnedWord::int(7));
    let wb = jb.call_func_owned(fid, &mut ctx, &[&an, &ak])?;
    let wa = ja.call_func_owned(fid, &mut ctx, &[&an, &ak])?;
    assert_eq!(wb.as_int(), wa.as_int());
    ctx.heap.release(wb)?;
    ctx.heap.release(wa)?;
    assert!(ctx.heap.live_objects() == 0 && ctx.heap.unique_poison_trips() == 0);

    let run_jit = |name: &str, jit: &JitModule| {
        let init = |n| {
            let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            (rt, OwnedWord::int(n as i64), OwnedWord::int(7))
        };
        check_scaling(name, 4_096, 5, init, |(cc, nw, kw)| {
            let mut rt = cc.borrow_mut();
            let w = jit
                .call_func_owned(fid, &mut rt, &[nw, kw])
                .unwrap_or(OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = rt.heap.release(w);
            black_box(v)
        })
    };
    let (rb, ra) = (
        run_jit("licm_unhoisted", &jb)?,
        run_jit("licm_hoisted", &ja)?,
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert!(
            rb.metric == WorkMetric::RetiredInstructions
                && ra.metric == WorkMetric::RetiredInstructions
        );
    }
    assert!(ra.work_large < rb.work_large && ra.work_ratio <= 9.0);
    ra.assert_work(WExp::Linear { min_ratio: 5.0 })?;
    ra.assert_bytes(BExp::ExpectZero)?;
    assert!(ra.assert_bytes(BExp::MustAllocate).is_err());

    let bh = alpha_hash_module(&fx.m, &fx.intr)?;
    let mk_c = |n: usize| {
        let ss = (0..n)
            .map(|i| step(NodeId(i as u32), RegionId(1), RegionId(0), 1))
            .collect();
        mk_cert(bh, ss, vec![], vec![])
    };
    let rc = check_scaling("hoist_cert_codec_1x_8x", 512, 5, mk_c, |c| {
        black_box(decode_hoist_cert(&encode_hoist_cert(c)).map_or(0, |d| d.steps.len()))
    })?;
    rc.assert_work(WExp::Linear { min_ratio: 5.0 })?;
    assert!(rc.work_ratio <= 9.0);
    rc.assert_bytes(BExp::MustAllocate)?;
    assert!(rc.assert_bytes(BExp::ExpectZero).is_err());

    let neg = check_scaling(
        "hoist_cert_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i * 13 + j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(neg.is_err());
    Ok(())
}
