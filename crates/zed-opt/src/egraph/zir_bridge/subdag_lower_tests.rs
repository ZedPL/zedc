//! Regression and unit tests for `subdag_lower` (transitive multi-hop sub-DAG
//! substitution liveness, nested child-region liveness across `Gamma`/`Theta`/
//! `Lambda`/`ElseHandle`/`ParFork`/`DagSchedule`, AC lowering, and fail-closed errors).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode,
    JoinMode, ModuleBuilder, NodeId, ParForkEmitSpec, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, WorkQuantum, ZirType, validate_module,
};

use super::*;
use crate::egraph::core::EGraph;
use crate::egraph::extract::{
    DefaultCostModel, ExtractConfig, ExtractedDag, ExtractedId, ExtractedNode, extract_acyclic,
};
use crate::egraph::node::{EAcOp, EClassId};
use crate::egraph::zir_bridge::ZirBridgeError;

fn dag_var(slot: u32) -> ExtractedDag {
    ExtractedDag {
        nodes: vec![ExtractedNode::Var(slot)],
        source_classes: vec![EClassId(0)],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        contains_wipe: false,
        root_is_secret: false,
    }
}

fn dag_add_var_const(slot: u32, k: i64) -> ExtractedDag {
    ExtractedDag {
        nodes: vec![
            ExtractedNode::Var(slot),
            ExtractedNode::ConstInt(Int::from(k)),
            ExtractedNode::AcMulti(EAcOp::Add, vec![ExtractedId(0), ExtractedId(1)]),
        ],
        source_classes: vec![EClassId(0), EClassId(1), EClassId(2)],
        root: ExtractedId(2),
        total_tree_cost: 3,
        total_dag_cost: 3,
        contains_wipe: false,
        root_is_secret: false,
    }
}

fn mk_rep<'a>(
    region: RegionId,
    root_node: NodeId,
    root_value: ValueId,
    var_values: Vec<ValueId>,
    extracted: &'a ExtractedDag,
    span: Span,
) -> SubdagReplacement<'a> {
    SubdagReplacement {
        region,
        root_node,
        root_value,
        root_type: ZirType::Int,
        var_types: vec![ZirType::Int; var_values.len()],
        var_values,
        extracted,
        span,
    }
}

#[test]
fn resolve_subst_handles_multi_hop_chains_and_cycles_boundedly() {
    let mut map = FastHashMap::default();
    map.insert(ValueId(3), ValueId(2));
    map.insert(ValueId(2), ValueId(1));
    map.insert(ValueId(1), ValueId(99));
    assert_eq!(resolve_subst(&map, ValueId(3)), ValueId(99));
    assert_eq!(resolve_subst(&map, ValueId(7)), ValueId(7));
    let mut cyc = FastHashMap::default();
    cyc.insert(ValueId(10), ValueId(10));
    cyc.insert(ValueId(20), ValueId(21));
    cyc.insert(ValueId(21), ValueId(20));
    assert_eq!(resolve_subst(&cyc, ValueId(10)), ValueId(10));
    let r = resolve_subst(&cyc, ValueId(20));
    assert!(r == ValueId(20) || r == ValueId(21));
}

/// Bug #16 regression: two+ sub-DAG replacements in the same region chain
/// `sd1: t4 -> new_v` (emitting a new `Add` node) and `sd2/sd3: v_final -> res -> t4`.
/// Transitive `resolve_subst` must keep `new_v`'s node alive so `compact_module`
/// never emits a dangling out-of-bounds `ValueId`.
#[test]
fn chained_multi_hop_subdag_splice_preserves_transitively_live_definer() {
    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (sp, i_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("chained_subdags"),
            &[ParamSpec::new(i_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let x = ps[0];
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0i64)), i_f.clone(), sp)
        .unwrap();
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), i_f.clone(), sp)
        .unwrap();
    let (_, t1) = b
        .emit_prim(r, PrimOp::Add, &[x, c0], i_f.clone(), sp)
        .unwrap();
    let (n_t4, t4) = b
        .emit_prim(r, PrimOp::Add, &[t1, c1], i_f.clone(), sp)
        .unwrap();
    let (_, t5) = b
        .emit_prim(r, PrimOp::Mul, &[t4, c1], i_f.clone(), sp)
        .unwrap();
    let (n_res, res) = b
        .emit_prim(r, PrimOp::Add, &[t5, c0], i_f.clone(), sp)
        .unwrap();
    let (_, t6) = b
        .emit_prim(r, PrimOp::Add, &[res, c0], i_f.clone(), sp)
        .unwrap();
    let (n_final, v_final) = b.emit_prim(r, PrimOp::Mul, &[t6, c1], i_f, sp).unwrap();
    b.set_region_results(r, &[v_final]).unwrap();
    b.set_entry(fid);
    let module = b.finish();
    validate_module(&module).expect("input module must validate");

    let unchanged = splice_extracted_subdags_into_module(&module, &[], &interner).unwrap();
    assert_eq!(unchanged.nodes.len(), module.nodes.len());

    let (ext_add, ext_var) = (dag_add_var_const(0, 1), dag_var(0));
    let reps = [
        mk_rep(r, n_t4, t4, vec![x], &ext_add, sp),
        mk_rep(r, n_res, res, vec![t4], &ext_var, sp),
        mk_rep(r, n_final, v_final, vec![res], &ext_var, sp),
    ];
    let spliced = splice_extracted_subdags_into_module(&module, &reps, &interner).unwrap();
    validate_module(&spliced).expect("spliced module must validate with no dangling ValueIds");

    let body = spliced
        .regions
        .get(spliced.funcs.get(fid).unwrap().body)
        .unwrap();
    assert_eq!(body.results.len(), 1);
    let mut saw_add = false;
    for &nid in &body.nodes {
        let kind = spliced.nodes.get(nid).unwrap().kind;
        assert!(!matches!(kind, NodeKind::Prim(PrimOp::Mul)));
        if matches!(kind, NodeKind::Prim(PrimOp::Add)) {
            saw_add = true;
        }
    }
    assert!(saw_add, "transitively live emitted Add node must survive");
}

#[test]
fn splice_preserves_child_region_liveness_across_all_region_carriers_and_div() {
    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (sp, i_f, b_f) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("child_regions_live"),
            &[ParamSpec::new(i_f.clone()), ParamSpec::new(b_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let (x, cond) = (ps[0], ps[1]);
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), i_f.clone(), sp)
        .unwrap();
    let (_, c2) = b
        .emit_const(r, ConstVal::Int(Int::from(2i64)), i_f.clone(), sp)
        .unwrap();
    let (_, v_gamma) = b
        .emit_prim(r, PrimOp::Add, &[x, c1], i_f.clone(), sp)
        .unwrap();
    let (_, v_theta) = b
        .emit_prim(r, PrimOp::Add, &[x, c2], i_f.clone(), sp)
        .unwrap();
    let (_, v_lam) = b
        .emit_prim(r, PrimOp::Sub, &[x, c1], i_f.clone(), sp)
        .unwrap();
    let (_, v_else_b) = b
        .emit_prim(r, PrimOp::Sub, &[x, c2], i_f.clone(), sp)
        .unwrap();
    let (_, v_else_a) = b
        .emit_prim(r, PrimOp::Mul, &[x, c2], i_f.clone(), sp)
        .unwrap();
    let (_, v_else_d) = b
        .emit_prim(r, PrimOp::BitXor, &[x, c1], i_f.clone(), sp)
        .unwrap();
    let (_, v_pf) = b
        .emit_prim(r, PrimOp::BitOr, &[x, c2], i_f.clone(), sp)
        .unwrap();
    let (_, v_dag) = b
        .emit_prim(r, PrimOp::BitAnd, &[x, c1], i_f.clone(), sp)
        .unwrap();
    let (_, _v_dead) = b
        .emit_prim(r, PrimOp::Add, &[c1, c2], i_f.clone(), sp)
        .unwrap();
    let (_, _v_div) = b
        .emit_prim(r, PrimOp::Div, &[x, c2], i_f.clone(), sp)
        .unwrap();

    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    b.set_region_results(g0, &[v_gamma]).unwrap();
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    b.set_region_results(g1, &[x]).unwrap();
    let (_, g_outs) = b
        .emit_gamma(r, cond, &[], &[g0, g1], std::slice::from_ref(&i_f), sp)
        .unwrap();

    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    let (_, t_next) = b
        .emit_prim(tb, PrimOp::Add, &[tps[0], v_theta], i_f.clone(), sp)
        .unwrap();
    let (_, c_false) = b.emit_const(tb, ConstVal::Bool(false), b_f, sp).unwrap();
    b.set_region_results(tb, &[c_false, t_next]).unwrap();
    let (_, t_outs) = b
        .emit_theta(r, tb, &[g_outs[0]], std::slice::from_ref(&i_f), sp)
        .unwrap();

    let (lb, _) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    b.set_region_results(lb, &[v_lam]).unwrap();
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam_v) = b.emit_lambda(r, lb, 1, 1, &[], lam_f, sp).unwrap();

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).unwrap();
    b.set_region_results(eb, &[v_else_b]).unwrap();
    let (ea, _) = b.create_region(RegionKind::ElseHandler, &[]).unwrap();
    b.set_region_results(ea, &[v_else_a]).unwrap();
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).unwrap();
    b.set_region_results(ed, &[v_else_d]).unwrap();
    let arm = ElseArm {
        atom: interner.intern("err"),
        handler: ea,
    };
    let (_, e_outs) = b
        .emit_else_handle(r, eb, &[arm], Some(ed), &[], std::slice::from_ref(&i_f), sp)
        .unwrap();

    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
    b.set_region_results(pf0, &[v_pf]).unwrap();
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[]).unwrap();
    b.set_region_results(pf1, &[x]).unwrap();
    let q = WorkQuantum {
        work_lb_us: 1_000,
        work_ub_us: 1_000,
        depth_ub_us: 1_000,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let (_, pf_outs) = b
        .emit_par_fork(
            r,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[pf0, pf1],
                branch_quanta: vec![q, q],
                out_facts: &[i_f.clone(), i_f.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .unwrap();

    let (dc0, _) = b.create_region(RegionKind::DagChunk, &[]).unwrap();
    b.set_region_results(dc0, &[v_dag]).unwrap();
    let (dc1, _) = b
        .create_region(RegionKind::DagChunk, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    b.set_region_results(dc1, &[x]).unwrap();
    let (_, dag_outs) = b
        .emit_dag_schedule(
            r,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Always,
                guard: None,
                outer_inputs: &[x],
                chunks: vec![
                    DagChunkMeta {
                        region: dc0,
                        quantum: q,
                        heft_rank: 1,
                        lpt_rank: 1,
                        heft_lane: 0,
                        input_sources: vec![],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: dc1,
                        quantum: q,
                        heft_rank: 1,
                        lpt_rank: 1,
                        heft_lane: 1,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                ],
                edges: vec![],
                output_sources: vec![(0, 0)],
                out_facts: std::slice::from_ref(&i_f),
            },
            sp,
        )
        .unwrap();

    let (_, s1) = b
        .emit_prim(r, PrimOp::Add, &[t_outs[0], e_outs[0]], i_f.clone(), sp)
        .unwrap();
    let (_, s2) = b
        .emit_prim(r, PrimOp::Add, &[pf_outs[0], dag_outs[0]], i_f.clone(), sp)
        .unwrap();
    let (n_tot, tot) = b.emit_prim(r, PrimOp::Add, &[s1, s2], i_f, sp).unwrap();
    b.set_region_results(r, &[tot]).unwrap();
    b.set_entry(fid);
    let module = b.finish();

    let ext = dag_add_var_const(0, 0);
    let rep = mk_rep(r, n_tot, tot, vec![s1], &ext, sp);
    let spliced = splice_extracted_subdags_into_module(&module, &[rep], &interner).unwrap();
    let body = spliced
        .regions
        .get(spliced.funcs.get(fid).unwrap().body)
        .unwrap();
    assert!(body.nodes.iter().any(|&nid| matches!(
        spliced.nodes.get(nid).unwrap().kind,
        NodeKind::Prim(PrimOp::Div)
    )));
    assert!(spliced.nodes.len() < module.nodes.len() + 2);
    let mut batch = RewriteBatch::new(&spliced, 1);
    mark_dead_pure_nodes_in_region(
        &spliced,
        RegionId(9999),
        &FastHashMap::default(),
        &mut batch,
    );
}

#[test]
fn lower_pure_subdag_ac_chain_and_error_paths() {
    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (sp, i_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("ac_chain"),
            &[
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
            ],
            true,
            sp,
        )
        .unwrap();
    let (a, bb, c) = (ps[0], ps[1], ps[2]);
    let (n1, ab) = b
        .emit_prim(r, PrimOp::Add, &[a, bb], i_f.clone(), sp)
        .unwrap();
    let (n2, abc) = b
        .emit_prim(r, PrimOp::Add, &[ab, c], i_f.clone(), sp)
        .unwrap();
    let (n3, abcd) = b
        .emit_prim(r, PrimOp::Add, &[c, abc], i_f.clone(), sp)
        .unwrap();
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    b.set_region_results(g0, &[abcd]).unwrap();
    let (_, c_true) = b
        .emit_const(r, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)
        .unwrap();
    let (n_gamma, g_outs) = b
        .emit_gamma(r, c_true, &[], &[g0], std::slice::from_ref(&i_f), sp)
        .unwrap();
    b.set_region_results(r, &[g_outs[0]]).unwrap();
    b.set_entry(fid);
    let module = b.finish();

    let sd = PureSubdag {
        region: r,
        root_node: n3,
        root_value: abcd,
        root_type: ZirType::Int,
        node_ids: vec![n1, n2, n3],
        prim_op_count: 3,
        var_values: vec![a, bb, c],
        var_types: vec![ZirType::Int; 3],
    };
    let mut eg = EGraph::new();
    let root = lower_pure_subdag_to_egraph(&module, &sd, &mut eg, false).unwrap();
    eg.rebuild().unwrap();
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )
    .unwrap();
    assert!(!ext.nodes.is_empty());

    let mut bad_missing = sd.clone();
    bad_missing.node_ids.push(NodeId(9999));
    assert!(lower_pure_subdag_to_egraph(&module, &bad_missing, &mut EGraph::new(), false).is_err());

    let bad_kind = PureSubdag {
        region: r,
        root_node: n_gamma,
        root_value: g_outs[0],
        root_type: ZirType::Int,
        node_ids: vec![n_gamma],
        prim_op_count: 0,
        var_values: vec![],
        var_types: vec![],
    };
    assert!(matches!(
        lower_pure_subdag_to_egraph(&module, &bad_kind, &mut EGraph::new(), false),
        Err(ZirBridgeError::UnsupportedNode { .. })
    ));

    let mut bad_root = sd.clone();
    bad_root.root_value = ValueId(9999);
    assert!(lower_pure_subdag_to_egraph(&module, &bad_root, &mut EGraph::new(), false).is_err());

    // Non-scalar variable & output types hit `checked_scalar_ty` errors.
    let mut b2 = ModuleBuilder::new();
    let u_f = EdgeFact::typed(ZirType::Unit);
    let (f2, r2, p2) = b2
        .begin_function(
            interner.intern("non_scalar"),
            &[ParamSpec::new(u_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let (nc, vc) = b2.emit_const(r2, ConstVal::Unit, u_f, sp).unwrap();
    b2.set_region_results(r2, &[vc]).unwrap();
    b2.set_entry(f2);
    let m2 = b2.finish();
    let mut sd_ns = PureSubdag {
        region: r2,
        root_node: nc,
        root_value: vc,
        root_type: ZirType::Int,
        node_ids: vec![nc],
        prim_op_count: 0,
        var_values: vec![p2[0]],
        var_types: vec![ZirType::Int],
    };
    assert!(lower_pure_subdag_to_egraph(&m2, &sd_ns, &mut EGraph::new(), false).is_err());
    sd_ns.var_values.clear();
    sd_ns.var_types.clear();
    assert!(lower_pure_subdag_to_egraph(&m2, &sd_ns, &mut EGraph::new(), false).is_err());

    // Splice edge paths: identity `root_value == new_root`, missing region, OOB extracted var.
    let (ext_same, ext_oob) = (dag_var(0), dag_var(9));
    let sp_ok = |reg, vals, ex| {
        splice_extracted_subdags_into_module(
            &module,
            &[mk_rep(reg, n3, abcd, vals, ex, sp)],
            &interner,
        )
    };
    assert!(sp_ok(r, vec![abcd], &ext_same).is_ok());
    assert!(sp_ok(RegionId(9999), vec![a], &ext_same).is_ok());
    assert!(sp_ok(r, vec![a], &ext_oob).is_err());

    // AC arity cap exceeded in `collect_maximal_ac_leaves`.
    let mut eg_tiny = EGraph::with_limits(crate::egraph::EGraphLimits {
        max_ac_arity: 2,
        ..crate::egraph::EGraphLimits::default()
    })
    .unwrap();
    assert!(lower_pure_subdag_to_egraph(&module, &sd, &mut eg_tiny, false).is_err());
}
