//! Regression and negative-control tests for UMP-8 `codec_fuse` value-dependency
//! self-loop prevention (`[NodeId(N), NodeId(N)]`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType, validate_module,
};

use crate::codec_fuse::cert::{CarrierKind, StageRole};
use crate::codec_fuse::clone::{consumer_depends_on_prod_closure, splice_node_inputs};
use crate::codec_fuse::fuse_pair::fuse_producer_consumer;
use crate::codec_fuse::graph::{ConsumerPlan, ProducerPlan, scan_region_stage_graph};
use crate::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_bytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

struct BuiltPair {
    module: ZirModule,
    interner: Interner,
    main_reg: RegionId,
    prod_outer: NodeId,
    prod_theta: NodeId,
    prod_body: RegionId,
    init_arr_node: NodeId,
    buf_val: ValueId,
    cons_outer: NodeId,
    cons_t_br: RegionId,
    cons_len_node: NodeId,
    cons_guard_cond: NodeId,
    cons_theta_body: RegionId,
    cons_elem_get: NodeId,
    cons_elem_val: ValueId,
    cons_next_idx: NodeId,
    cons_bound_cmp: NodeId,
    cons_init_val: ValueId,
}

#[derive(Clone, Copy)]
enum DepMode {
    /// Consumer `state_inits` directly uses producer's non-buffer output `extra_acc`.
    InitUsesProdOut,
    /// Consumer `theta_body` captures a `Gamma` param fed by `mid = Add(extra_acc, 1)`.
    BodyUsesUnhoistedGammaParam,
}

/// Builds a valid producer + consumer pipeline where `prod` produces `(idx, extra_acc, buf)`
/// and `cons` depends on `extra_acc` according to `mode`, optionally followed by a second
/// independent valid `(prod2, cons2)` pair in the same region.
fn build_cyclic_pair(mode: DepMode, add_second_valid_pair: bool) -> BuiltPair {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(f_bytes())])
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(mr, ConstVal::Int(Int::from(0_i64)), f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, raw_len) = b
        .emit_prim(mr, PrimOp::BytesLen, &[mp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (init_arr_node, empty_arr) = b
        .emit_prim(mr, PrimOp::ArrayMake, &[], f_arr_int(), sp())
        .unwrap_or_else(|_| unreachable!());

    // Producer Theta: carried slots = (idx, extra_acc, arr).
    let (p_body, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_int()),
            ],
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, byte_v) = b
        .emit_prim(p_body, PrimOp::BytesGet, &[mp[0], pp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, next_extra) = b
        .emit_prim(p_body, PrimOp::Add, &[pp[1], byte_v], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, next_arr) = b
        .emit_prim(
            p_body,
            PrimOp::ArrayPush,
            &[pp[2], byte_v],
            f_arr_int(),
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, next_i) = b
        .emit_prim(p_body, PrimOp::Add, &[pp[0], c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (_, cont_p) = b
        .emit_prim(p_body, PrimOp::Lt, &[next_i, raw_len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(p_body, &[cont_p, next_i, next_extra, next_arr]);
    let (prod_theta, p_outs) = b
        .emit_node(
            mr,
            NodeKind::Theta { body: p_body },
            &[c0, c0, empty_arr],
            &[f_int(), f_int(), f_arr_int()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let extra_out = p_outs[1];
    let buf_val = p_outs[2];

    let (_, mid_val) = b
        .emit_prim(mr, PrimOp::Add, &[extra_out, c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (cons_len_node, buf_len) = b
        .emit_prim(mr, PrimOp::ArrayLen, &[buf_val], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (cons_guard_cond, non_empty) = b
        .emit_prim(mr, PrimOp::Lt, &[c0, buf_len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable!());

    let (cons_init_val, gamma_extra_inputs, branch_specs) = match mode {
        DepMode::InitUsesProdOut => (extra_out, Vec::<ValueId>::new(), Vec::<ParamSpec>::new()),
        DepMode::BodyUsesUnhoistedGammaParam => (c0, vec![mid_val], vec![ParamSpec::new(f_int())]),
    };

    let (f_br, _fp) = b
        .create_region(RegionKind::GammaBranch, &branch_specs)
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(f_br, &[cons_init_val]);

    let (cons_t_br, tp) = b
        .create_region(RegionKind::GammaBranch, &branch_specs)
        .unwrap_or_else(|_| unreachable!());
    let (cons_theta_body, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )
        .unwrap_or_else(|_| unreachable!());
    let (cons_elem_get, cons_elem_val) = b
        .emit_prim(
            cons_theta_body,
            PrimOp::ArrayGet,
            &[buf_val, cp[0]],
            f_int(),
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let (_, sum1) = b
        .emit_prim(
            cons_theta_body,
            PrimOp::Add,
            &[cp[1], cons_elem_val],
            f_int(),
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let next_acc = match mode {
        DepMode::InitUsesProdOut => sum1,
        DepMode::BodyUsesUnhoistedGammaParam => {
            let (_, s2) = b
                .emit_prim(cons_theta_body, PrimOp::Add, &[sum1, tp[0]], f_int(), sp())
                .unwrap_or_else(|_| unreachable!());
            s2
        }
    };
    let (cons_next_idx, c_next_i) = b
        .emit_prim(cons_theta_body, PrimOp::Add, &[cp[0], c1], f_int(), sp())
        .unwrap_or_else(|_| unreachable!());
    let (cons_bound_cmp, cont_c) = b
        .emit_prim(
            cons_theta_body,
            PrimOp::Lt,
            &[c_next_i, buf_len],
            f_bool(),
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cons_theta_body, &[cont_c, c_next_i, next_acc]);
    let (_, ct_outs) = b
        .emit_node(
            cons_t_br,
            NodeKind::Theta {
                body: cons_theta_body,
            },
            &[c0, cons_init_val],
            &[f_int(), f_int()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.set_region_results(cons_t_br, &[ct_outs[1]]);
    let (cons_outer, g_outs) = b
        .emit_gamma(
            mr,
            non_empty,
            &gamma_extra_inputs,
            &[f_br, cons_t_br],
            &[f_int()],
            sp(),
        )
        .unwrap_or_else(|_| unreachable!());

    let mut final_res = g_outs[0];
    if add_second_valid_pair {
        let (_, empty2) = b
            .emit_prim(mr, PrimOp::ArrayMake, &[], f_arr_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (p2_body, p2p) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
            )
            .unwrap_or_else(|_| unreachable!());
        let (_, b2) = b
            .emit_prim(p2_body, PrimOp::BytesGet, &[mp[0], p2p[0]], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, a2) = b
            .emit_prim(p2_body, PrimOp::ArrayPush, &[p2p[1], b2], f_arr_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, ni2) = b
            .emit_prim(p2_body, PrimOp::Add, &[p2p[0], c1], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, c2) = b
            .emit_prim(p2_body, PrimOp::Lt, &[ni2, raw_len], f_bool(), sp())
            .unwrap_or_else(|_| unreachable!());
        let _ = b.set_region_results(p2_body, &[c2, ni2, a2]);
        let (_, p2_outs) = b
            .emit_node(
                mr,
                NodeKind::Theta { body: p2_body },
                &[c0, empty2],
                &[f_int(), f_arr_int()],
                sp(),
            )
            .unwrap_or_else(|_| unreachable!());
        let (_, len2) = b
            .emit_prim(mr, PrimOp::ArrayLen, &[p2_outs[1]], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, ne2) = b
            .emit_prim(mr, PrimOp::Lt, &[c0, len2], f_bool(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (f2, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .unwrap_or_else(|_| unreachable!());
        let _ = b.set_region_results(f2, &[c0]);
        let (t2, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .unwrap_or_else(|_| unreachable!());
        let (c2_body, c2p) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )
            .unwrap_or_else(|_| unreachable!());
        let (_, e2) = b
            .emit_prim(
                c2_body,
                PrimOp::ArrayGet,
                &[p2_outs[1], c2p[0]],
                f_int(),
                sp(),
            )
            .unwrap_or_else(|_| unreachable!());
        let (_, acc2) = b
            .emit_prim(c2_body, PrimOp::Add, &[c2p[1], e2], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, ci2) = b
            .emit_prim(c2_body, PrimOp::Add, &[c2p[0], c1], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, cc2) = b
            .emit_prim(c2_body, PrimOp::Lt, &[ci2, len2], f_bool(), sp())
            .unwrap_or_else(|_| unreachable!());
        let _ = b.set_region_results(c2_body, &[cc2, ci2, acc2]);
        let (_, ct2_outs) = b
            .emit_node(
                t2,
                NodeKind::Theta { body: c2_body },
                &[c0, c0],
                &[f_int(), f_int()],
                sp(),
            )
            .unwrap_or_else(|_| unreachable!());
        let _ = b.set_region_results(t2, &[ct2_outs[1]]);
        let (_, g2_outs) = b
            .emit_gamma(mr, ne2, &[], &[f2, t2], &[f_int()], sp())
            .unwrap_or_else(|_| unreachable!());
        let (_, sum_both) = b
            .emit_prim(mr, PrimOp::Add, &[g_outs[0], g2_outs[0]], f_int(), sp())
            .unwrap_or_else(|_| unreachable!());
        final_res = sum_both;
    }

    let _ = b.set_region_results(mr, &[final_res]);
    let _ = b.add_function(f_main, mr, true, sp());
    let module = b.finish();
    BuiltPair {
        module,
        interner,
        main_reg: mr,
        prod_outer: prod_theta,
        prod_theta,
        prod_body: p_body,
        init_arr_node,
        buf_val,
        cons_outer,
        cons_t_br,
        cons_len_node,
        cons_guard_cond,
        cons_theta_body,
        cons_elem_get,
        cons_elem_val,
        cons_next_idx,
        cons_bound_cmp,
        cons_init_val,
    }
}

fn plans_for(bp: &BuiltPair) -> (ProducerPlan, ConsumerPlan) {
    let prod = ProducerPlan {
        outer_node: bp.prod_outer,
        guard_false_branch: None,
        guard_true_branch: None,
        theta_node: bp.prod_theta,
        theta_body: bp.prod_body,
        buf_slot: 2,
        gamma_buf_in_idx: None,
        outer_buf_out_idx: 2,
        buf_val: bp.buf_val,
        init_buf_node: bp.init_arr_node,
        carrier: CarrierKind::Array,
        emit_sites: 1,
        role: StageRole::Producer1ToN,
        fail_atoms: Vec::new(),
    };
    let cons = ConsumerPlan {
        outer_node: bp.cons_outer,
        guard_cond_node: Some(bp.cons_guard_cond),
        cons_t_br: bp.cons_t_br,
        len_node: bp.cons_len_node,
        inner_len_node: None,
        theta_body: bp.cons_theta_body,
        state_slots: vec![1],
        state_inits: vec![bp.cons_init_val],
        elem_get_node: bp.cons_elem_get,
        elem_val: bp.cons_elem_val,
        next_idx_node: bp.cons_next_idx,
        keep_idx_state: false,
        bound_cmp_node: bp.cons_bound_cmp,
        early_stop_pred: None,
        cont_and_node: None,
        outer_out_to_state: vec![Some(0)],
        role: StageRole::TerminalSink,
        fail_atoms: Vec::new(),
    };
    (prod, cons)
}

#[test]
fn rejects_consumer_init_using_producer_non_buf_output() {
    let mut bp = build_cyclic_pair(DepMode::InitUsesProdOut, false);
    assert!(validate_module(&bp.module).is_ok());

    let sg = scan_region_stage_graph(&bp.module, bp.main_reg, false);
    assert!(
        sg.next_pair.is_none(),
        "cyclic pair must be rejected by scan"
    );

    let (prod, cons) = plans_for(&bp);
    assert!(consumer_depends_on_prod_closure(
        &bp.module,
        bp.main_reg,
        prod.outer_node,
        &cons
    ));
    assert!(
        fuse_producer_consumer(&mut bp.module, bp.main_reg, &prod, &cons).is_none(),
        "direct fuse_producer_consumer must refuse cyclic pair"
    );

    let res = fuse_codec_pipelines(&mut bp.module, &bp.interner, &CodecFuseConfig::default());
    assert!(res.is_ok());
    assert_eq!(res.map(|r| r.report.stages_fused).unwrap_or(99), 0);
    assert!(validate_module(&bp.module).is_ok());
}

#[test]
fn rejects_consumer_body_using_unhoistable_gamma_param() {
    let mut bp = build_cyclic_pair(DepMode::BodyUsesUnhoistedGammaParam, false);
    assert!(validate_module(&bp.module).is_ok());

    let sg = scan_region_stage_graph(&bp.module, bp.main_reg, false);
    assert!(sg.next_pair.is_none());

    let (prod, cons) = plans_for(&bp);
    assert!(consumer_depends_on_prod_closure(
        &bp.module,
        bp.main_reg,
        prod.outer_node,
        &cons
    ));
    // Reversed order (prod after cons) must also be rejected cleanly.
    assert!(consumer_depends_on_prod_closure(
        &bp.module,
        bp.main_reg,
        cons.outer_node,
        &cons
    ));

    let res = fuse_codec_pipelines(&mut bp.module, &bp.interner, &CodecFuseConfig::default());
    assert!(res.is_ok());
    assert_eq!(res.map(|r| r.report.stages_fused).unwrap_or(99), 0);
    assert!(validate_module(&bp.module).is_ok());
}

#[test]
fn skips_cyclic_pair_and_fuses_later_valid_pair_in_same_region() {
    let mut bp = build_cyclic_pair(DepMode::InitUsesProdOut, true);
    assert!(validate_module(&bp.module).is_ok());

    let res = fuse_codec_pipelines(&mut bp.module, &bp.interner, &CodecFuseConfig::default());
    assert!(res.is_ok());
    let fused = res.map(|r| r.report.stages_fused).unwrap_or(0);
    assert_eq!(
        fused, 1,
        "must skip cyclic pair 1 and still fuse independent valid pair 2"
    );
    assert!(validate_module(&bp.module).is_ok());
}

#[test]
fn negative_control_validator_catches_self_loop_value_cycle() {
    let mut bp = build_cyclic_pair(DepMode::InitUsesProdOut, false);
    assert!(validate_module(&bp.module).is_ok());

    // Manually splice prod_outer's own output[1] into its input[1] to synthesize
    // the exact [NodeId(N), NodeId(N)] self-loop shape and prove validate_module catches it.
    let self_out = bp.module.node_outputs(bp.prod_outer).unwrap_or(&[])[1];
    splice_node_inputs(&mut bp.module, bp.prod_outer, 1, &[self_out]);
    let err = validate_module(&bp.module);
    assert!(
        matches!(
            err,
            Err(ZirError::ValueCycle { region, ref nodes })
                if region == bp.main_reg
                    && nodes.len() == 2
                    && nodes[0] == bp.prod_outer
                    && nodes[1] == bp.prod_outer
        ),
        "negative control failed: expected self-loop ValueCycle on prod_outer, got {err:?}"
    );
}
