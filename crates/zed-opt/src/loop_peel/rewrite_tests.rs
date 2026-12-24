//! Fail-closed error-propagation unit tests for `loop_peel::rewrite`.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{PrimOp, ZirType};

use super::*;

#[test]
fn fail_closed_error_paths_on_invalid_target_regions() {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let sp = Span::synthetic();
    let bad = RegionId(u32::MAX);
    let mut b = ModuleBuilder::new();
    let (r, rp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(fi.clone()), ParamSpec::new(fb.clone())],
        )
        .unwrap();
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0)), fi.clone(), sp)
        .unwrap();
    let (_, add) = b
        .emit_prim(r, PrimOp::Add, &[rp[0], c0], fi.clone(), sp)
        .unwrap();
    let (bf, bfp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])
        .unwrap();
    let (_, bfc) = b
        .emit_const(bf, ConstVal::Int(Int::from(1)), fi.clone(), sp)
        .unwrap();
    let (_, bfa) = b
        .emit_prim(bf, PrimOp::Add, &[bfp[0], bfc], fi.clone(), sp)
        .unwrap();
    b.set_region_results(bf, &[bfa]).unwrap();
    let (bt, btp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])
        .unwrap();
    b.set_region_results(bt, &[btp[0]]).unwrap();
    let (gn, go) = b
        .emit_gamma(r, rp[1], &[add], &[bf, bt], std::slice::from_ref(&fi), sp)
        .unwrap();
    let (lreg, lps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(fi.clone())])
        .unwrap();
    b.set_region_results(lreg, &[lps[0]]).unwrap();
    let (_, lam_v) = b.emit_lambda(r, lreg, 1, 1, &[], fi.clone(), sp).unwrap();
    // Theta whose cont is a body param (no emit needed for cont0) so peel_one reaches state0 & emit_gamma!
    let (tb_s, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fb.clone()), ParamSpec::new(fi.clone())],
        )
        .unwrap();
    let (_, tc0) = b
        .emit_const(tb_s, ConstVal::Int(Int::from(1)), fi.clone(), sp)
        .unwrap();
    b.set_region_results(tb_s, &[tps[0], tc0, tps[1]]).unwrap();
    let (th_s, _) = b
        .emit_theta(r, tb_s, &[rp[1], rp[0]], &[fb.clone(), fi.clone()], sp)
        .unwrap();
    let (tb_g, tpg) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fb.clone()), ParamSpec::new(fi.clone())],
        )
        .unwrap();
    b.set_region_results(tb_g, &[tpg[0], tpg[0], tpg[1]])
        .unwrap();
    let (th_g, _) = b
        .emit_theta(r, tb_g, &[rp[1], rp[0]], &[fb.clone(), fi.clone()], sp)
        .unwrap();
    b.set_region_results(r, &[go[0]]).unwrap();
    let m = b.finish();
    let snaps = snapshot_region(&m, r);
    let mut folds = FxHashMap::default();
    folds.insert(gn, (0, 1));
    let empty = FxHashMap::default();
    let ctx_fold = CloneCtx {
        snaps: &snaps,
        outer_snaps: None,
        reg_params: &rp,
        gamma_folds: &folds,
        is_iter0: true,
    };
    let ctx_dyn = CloneCtx {
        snaps: &snaps,
        outer_snaps: None,
        reg_params: &rp,
        gamma_folds: &empty,
        is_iter0: true,
    };
    let mut mb = ModuleBuilder::from_existing(m.clone());
    assert!(clone_val(&mut mb, &ctx_fold, c0, bad, &mut FxHashMap::default()).is_err());
    assert!(clone_val(&mut mb, &ctx_fold, add, bad, &mut FxHashMap::default()).is_err());
    assert!(clone_val(&mut mb, &ctx_fold, go[0], bad, &mut FxHashMap::default()).is_err());
    assert!(clone_val(&mut mb, &ctx_dyn, go[0], bad, &mut FxHashMap::default()).is_err());
    let mut vm_ok = FxHashMap::default();
    vm_ok.insert(add, rp[0]);
    assert!(clone_val(&mut mb, &ctx_fold, go[0], bad, &mut vm_ok.clone()).is_err());
    assert!(clone_val(&mut mb, &ctx_dyn, go[0], bad, &mut vm_ok).is_err());
    assert_eq!(
        clone_val(&mut mb, &ctx_dyn, lam_v, r, &mut FxHashMap::default()).unwrap(),
        lam_v
    );
    let cand = PeelCandidate {
        func_root: r,
        region: bad,
        theta: gn,
        body: r,
        gamma_folds: empty.clone(),
    };
    assert!(
        emit_residual_theta(
            &mut mb,
            bad,
            &[rp[0]],
            &[ParamSpec::new(fi.clone())],
            &[fi],
            &rp[..1],
            &[c0],
            &snaps,
            &cand,
            sp,
        )
        .is_err()
    );
    // Exercise peel_one failing at state0 (th_s) and at final emit_gamma (th_g).
    let cand_s = PeelCandidate {
        func_root: r,
        region: bad,
        theta: th_s,
        body: tb_s,
        gamma_folds: empty.clone(),
    };
    assert!(peel_one(&mut m.clone(), &cand_s).is_err());
    let cand_g = PeelCandidate {
        func_root: r,
        region: bad,
        theta: th_g,
        body: tb_g,
        gamma_folds: empty,
    };
    assert!(peel_one(&mut m.clone(), &cand_g).is_err());
    // Exercise snapshot_region skipping dangling NodeId and zero-output node.
    let mut m_ghost = m;
    if let Some(reg) = m_ghost.regions.get_mut(r) {
        reg.nodes.push(NodeId(u32::MAX));
    }
    if let Some(n) = m_ghost.nodes.get_mut(NodeId(0)) {
        n.outputs = zed_zir::IdSpan { start: 0, len: 0 };
    }
    let _ = snapshot_region(&m_ghost, r);
}
