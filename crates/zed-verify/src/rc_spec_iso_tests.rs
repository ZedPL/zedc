use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, IdSpan, JoinMode, ModuleBuilder,
    NodeId, NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ZirModule,
    ZirType, validate_module,
};

use super::{IsoMode, check_kind_iso, check_region_iso};
use crate::rc_spec_check::RcSpecCertError;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_non_topo_capture_module() -> (ZirModule, FuncId, RegionId, NodeId, ValueId) {
    let mut it = Interner::new();
    let f_name = it.intern("f");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r_body, ps) = mb
        .begin_function(
            f_name,
            &[ParamSpec::new(bool_fact()), ParamSpec::new(int_fact())],
            true,
            sp,
        )
        .ok()
        .unwrap_or_else(|| unreachable!());
    mb.set_entry(fid);
    let (_, c10) = mb
        .emit_const(r_body, ConstVal::Int(Int::from(10)), int_fact(), sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    let (b0, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let (add_nid, sum0) = mb
        .emit_prim(b0, PrimOp::Add, &[ps[1], c10], int_fact(), sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(b0, &[sum0]);
    let (b1, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(b1, &[ps[1]]);
    let (_, g_outs) = mb
        .emit_gamma(r_body, ps[0], &[], &[b0, b1], &[int_fact()], sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_body, &[g_outs[0]]);
    let mut m = mb.finish();
    if let Some(reg) = m.regions.get_mut(r_body) {
        reg.nodes.reverse();
    }
    assert!(validate_module(&m).is_ok());
    (m, fid, r_body, add_nid, ps[1])
}

use zed_zir::ValueId;

#[test]
fn non_topological_region_and_outer_capture_verify_and_tamper_fails_closed() {
    let (before, fid, r_body, add_nid, p_int) = build_non_topo_capture_module();
    let after = before.clone();
    let allowed = FastHashSet::default();
    let mode = IsoMode::Original {
        func: fid,
        allowed_rewires: &allowed,
    };
    let mut vmap = FastHashMap::default();
    assert!(check_region_iso(&before, &after, r_body, r_body, &mode, false, &mut vmap).is_ok());

    let mut tampered = after.clone();
    if let Some(node) = tampered.nodes.get(add_nid) {
        let start = node.inputs.start as usize;
        tampered.value_pool[start + 1] = p_int;
    }
    assert!(validate_module(&tampered).is_ok());
    let mut vmap_bad = FastHashMap::default();
    let err = check_region_iso(
        &before,
        &tampered,
        r_body,
        r_body,
        &mode,
        false,
        &mut vmap_bad,
    );
    assert!(matches!(
        err,
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "node input edge wiring mismatch",
            ..
        })
    ));

    let mut bad_handle = after.clone();
    if let Some(reg) = bad_handle.regions.get_mut(r_body) {
        reg.nodes[0] = NodeId(9999);
    }
    let mut vmap_missing = FastHashMap::default();
    let err_missing = check_region_iso(
        &before,
        &bad_handle,
        r_body,
        r_body,
        &mode,
        false,
        &mut vmap_missing,
    );
    assert!(matches!(
        err_missing,
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "missing node handle during isomorphism check",
            ..
        })
    ));

    // Missing region handle, region kind/param/node count mismatch, result mismatch, output arity mismatch.
    let mut vm = FastHashMap::default();
    assert!(matches!(
        check_region_iso(
            &before,
            &after,
            r_body,
            RegionId(9999),
            &mode,
            false,
            &mut vm
        ),
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "missing region handle during isomorphism check",
            ..
        })
    ));

    let mut bad_res = after.clone();
    if let Some(reg) = bad_res.regions.get_mut(r_body) {
        reg.results.clear();
    }
    assert!(matches!(
        check_region_iso(
            &before,
            &bad_res,
            r_body,
            r_body,
            &mode,
            false,
            &mut FastHashMap::default()
        ),
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "region result wiring mismatch",
            ..
        })
    ));

    let mut bad_kind = after.clone();
    if let Some(reg) = bad_kind.regions.get_mut(r_body) {
        reg.kind = RegionKind::ThetaBody;
    }
    assert!(matches!(
        check_region_iso(
            &before,
            &bad_kind,
            r_body,
            r_body,
            &mode,
            false,
            &mut FastHashMap::default()
        ),
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "region kind, param count, or node count mismatch",
            ..
        })
    ));

    let mut bad_out = after;
    let first_nid = bad_out.regions.get(r_body).map(|r| r.nodes[0]);
    if let Some(nid) = first_nid
        && let Some(node) = bad_out.nodes.get_mut(nid)
    {
        node.outputs = IdSpan::new(0, 0);
    }
    assert!(matches!(
        check_region_iso(
            &before,
            &bad_out,
            r_body,
            r_body,
            &mode,
            false,
            &mut FastHashMap::default()
        ),
        Err(RcSpecCertError::CloneBodyMismatch {
            reason: "node output arity mismatch",
            ..
        })
    ));
}

#[test]
fn iso_covers_all_node_kinds_apply_policies_and_error_branches() {
    let mut it = Interner::new();
    let f_name = it.intern("f");
    let port_sym = it.intern("io");
    let arm_a = it.intern("err_a");
    let arm_b = it.intern("err_b");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r_body, ps) = mb
        .begin_function(f_name, &[ParamSpec::new(int_fact())], true, sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r_body, ConstVal::Int(Int::from(1)), int_fact(), sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    let (_, ctrue) = mb
        .emit_const(r_body, ConstVal::Bool(true), bool_fact(), sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    // Theta
    let (r_th, th_ps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_th, &[ctrue, th_ps[0]]);
    let (_, th_outs) = mb
        .emit_theta(r_body, r_th, &[ps[0]], &[int_fact()], sp)
        .ok()
        .unwrap_or_else(|| unreachable!());
    // Lambda
    let (r_lam, lam_ps) = mb
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact())])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_lam, &[lam_ps[0]]);
    let _ = mb.emit_lambda(r_body, r_lam, 1, 1, &[c1], int_fact(), sp);
    // ElseHandle with arm + default
    let (r_eh_body, _) = mb
        .create_region(RegionKind::ElseBody, &[])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_eh_body, &[th_outs[0]]);
    let (r_eh_arm, _) = mb
        .create_region(RegionKind::ElseHandler, &[])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_eh_arm, &[c1]);
    let (r_eh_def, _) = mb
        .create_region(RegionKind::ElseHandler, &[])
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_eh_def, &[c1]);
    let (_, eh_outs) = mb
        .emit_else_handle(
            r_body,
            r_eh_body,
            &[ElseArm {
                atom: arm_a,
                handler: r_eh_arm,
            }],
            Some(r_eh_def),
            &[],
            &[int_fact()],
            sp,
        )
        .ok()
        .unwrap_or_else(|| unreachable!());
    let _ = mb.set_region_results(r_body, &[eh_outs[0]]);
    let m = mb.finish();

    let mut allowed = FastHashSet::default();
    allowed.insert((FuncId(0), FuncId(1)));
    let orig_mode = IsoMode::Original {
        func: FuncId(0),
        allowed_rewires: &allowed,
    };
    let clone_mode = IsoMode::Clone {
        base_func: FuncId(0),
        spec_func: FuncId(1),
        self_recursive_remapped: true,
    };

    // Full region isomorphism with Theta + Lambda + ElseHandle (with default).
    let mut vm = FastHashMap::default();
    assert!(check_region_iso(&m, &m, r_body, r_body, &orig_mode, false, &mut vm).is_ok());
    assert!(
        check_region_iso(
            &m,
            &m,
            r_body,
            r_body,
            &clone_mode,
            false,
            &mut FastHashMap::default()
        )
        .is_ok()
    );

    // Direct check_kind_iso coverage for remaining NodeKind variants and error paths.
    let mut ck0 = |kb: NodeKind, ka: NodeKind, mode: &IsoMode<'_>, in_par: bool| {
        check_kind_iso(&m, &m, kb, ka, mode, in_par, &mut vm).is_ok()
    };
    let lp = NodeKind::LoadParam { index: 0 };
    let pc = NodeKind::PortCall {
        port: port_sym,
        op: PortOp::Read,
    };
    let (d0, d1, d2) = (
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(0)),
        },
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(1)),
        },
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(2)),
        },
    );
    let ind = NodeKind::Apply {
        target: ApplyTarget::Indirect,
    };
    let eb = IdSpan::new(0, 0);
    let pb = NodeKind::ParBool {
        op: ParBoolOp::And,
        full_scan: false,
        branches: eb,
    };
    let pf = NodeKind::ParFork {
        join_mode: JoinMode::All,
        fork_mode: ForkMode::Always,
        spec_arm_mask: 0,
        branches: eb,
    };
    let ds = NodeKind::DagSchedule {
        fork_mode: ForkMode::Always,
        schedule_idx: 0,
        chunks: eb,
    };
    let eh0 = NodeKind::ElseHandle {
        body: r_eh_body,
        arms: IdSpan::new(0, 1),
        default_arm: None,
    };
    let eh1 = NodeKind::ElseHandle {
        body: r_eh_body,
        arms: IdSpan::new(0, 1),
        default_arm: Some(r_eh_def),
    };
    let eh_z = NodeKind::ElseHandle {
        body: r_eh_body,
        arms: eb,
        default_arm: None,
    };
    for (kb, ka, mode, in_par, want) in [
        (lp, lp, &orig_mode, false, true),
        (NodeKind::Return, NodeKind::Return, &orig_mode, false, true),
        (pc, pc, &orig_mode, false, true),
        (d0, d0, &orig_mode, false, true),
        (d0, d1, &orig_mode, false, true),
        (d0, d1, &clone_mode, false, true),
        (d0, d1, &orig_mode, true, false),
        (d0, d2, &clone_mode, false, false),
        (ind, d1, &orig_mode, false, false),
        (pb, pb, &orig_mode, false, true),
        (pf, pf, &orig_mode, false, true),
        (ds, ds, &orig_mode, false, true),
        (
            NodeKind::Return,
            NodeKind::Prim(PrimOp::Add),
            &orig_mode,
            false,
            false,
        ),
        (eh0, eh0, &orig_mode, false, true),
        (eh0, eh1, &orig_mode, false, false),
        (eh0, eh_z, &orig_mode, false, false),
    ] {
        assert_eq!(ck0(kb, ka, mode, in_par), want);
    }
    let mut m_br = m.clone();
    m_br.region_pool.push(r_eh_body);
    assert!(
        check_kind_iso(
            &m,
            &m_br,
            NodeKind::Gamma { branches: eb },
            NodeKind::Gamma {
                branches: IdSpan::new(0, 1)
            },
            &orig_mode,
            false,
            &mut vm
        )
        .is_err()
    );
    let mut m_arm = m.clone();
    if let Some(arm) = m_arm.else_arm_pool.first_mut() {
        arm.atom = arm_b;
    }
    assert!(check_kind_iso(&m, &m_arm, eh0, eh0, &orig_mode, false, &mut vm).is_err());
}
