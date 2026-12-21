//! Unit tests for `ump_rc_spec_pass` topological region canonicalization and
//! fail-closed UMP-2 RC specialization certification.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, validate_module,
};

use super::*;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn canonicalize_handles_empty_single_already_ordered_and_nested_captures() {
    // 1. Empty module fast path (`r_count == 0`).
    let mut empty = ZirModule::default();
    canonicalize_region_node_orders(&mut empty);
    assert!(empty.regions.is_empty());

    // 2. Non-topological module with direct intra-region edges + Gamma, Theta, Lambda, ElseHandle.
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let atom_err = it.intern("err");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r_main, ps) = mb
        .begin_function(
            f_main,
            &[ParamSpec::new(bool_fact()), ParamSpec::new(int_fact())],
            true,
            sp,
        )
        .expect("fn");
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(1)), int_fact(), sp)
        .expect("c1");
    let (_, c2) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(2)), int_fact(), sp)
        .expect("c2");

    // Gamma capturing hoisted c1 in branch 0 and returning c2 in branch 1.
    let (gb0, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("gb0");
    let (_, g_add) = mb
        .emit_prim(gb0, PrimOp::Add, &[ps[1], c1], int_fact(), sp)
        .expect("g_add");
    mb.set_region_results(gb0, &[g_add]).expect("gb0 res");
    let (gb1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("gb1");
    mb.set_region_results(gb1, &[c2]).expect("gb1 res");
    let (_, g_outs) = mb
        .emit_gamma(r_main, ps[0], &[], &[gb0, gb1], &[int_fact()], sp)
        .expect("gamma");

    // Theta capturing c1.
    let (tb, tps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])
        .expect("tb");
    let (_, t_false) = mb
        .emit_const(tb, ConstVal::Bool(false), bool_fact(), sp)
        .expect("tf");
    let (_, t_sum) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], c1], int_fact(), sp)
        .expect("tsum");
    mb.set_region_results(tb, &[t_false, t_sum])
        .expect("tb res");
    let (_, t_outs) = mb
        .emit_theta(r_main, tb, &[g_outs[0]], &[int_fact()], sp)
        .expect("theta");

    // Lambda with explicit capture c2.
    let (lb, lps) = mb
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        )
        .expect("lb");
    let (_, l_sum) = mb
        .emit_prim(lb, PrimOp::Add, &[lps[0], lps[1]], int_fact(), sp)
        .expect("lsum");
    mb.set_region_results(lb, &[l_sum]).expect("lb res");
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam) = mb
        .emit_lambda(r_main, lb, 1, 1, &[c2], fn_fact, sp)
        .expect("lam");

    // ElseHandle with arm + default_arm capturing c1/c2.
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    mb.set_region_results(eb, &[t_outs[0]]).expect("eb res");
    let (eh, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_fact())])
        .expect("eh");
    mb.set_region_results(eh, &[c1]).expect("eh res");
    let (ed, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_fact())])
        .expect("ed");
    mb.set_region_results(ed, &[c2]).expect("ed res");
    let (_, e_outs) = mb
        .emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: atom_err,
                handler: eh,
            }],
            Some(ed),
            &[],
            &[int_fact()],
            sp,
        )
        .expect("else");
    let (_, final_sum) = mb
        .emit_prim(r_main, PrimOp::Add, &[e_outs[0], c1], int_fact(), sp)
        .expect("final");
    mb.set_region_results(r_main, &[final_sum]).expect("res");
    let mut m = mb.finish();

    // Already-ordered fast path is a no-op.
    let orig_nodes = m.regions.get(r_main).expect("reg").nodes.clone();
    canonicalize_region_node_orders(&mut m);
    assert_eq!(m.regions.get(r_main).expect("reg").nodes, orig_nodes);

    // Reverse r_main nodes so every consumer & control node precedes its producers!
    m.regions.get_mut(r_main).expect("reg").nodes.reverse();
    validate_module(&m).expect("valid");

    canonicalize_region_node_orders(&mut m);
    validate_module(&m).expect("valid");
    // Re-emitting DDG ranks on the canonicalized module must produce a valid TraceOrderCert.
    let cert = crate::ddg_emit::emit_module_ddg_ranks(&mut m, &it).expect("ddg");
    assert!(zed_verify::verify_trace_order_cert(&m, &cert, &it).is_ok());
}

#[test]
fn run_ump_rc_spec_pass_canonicalizes_non_topological_mixed_module_and_certifies_ddg() {
    let mut it = Interner::new();
    let f_push = it.intern("push_helper");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    let (h_fid, r_h, hps) = mb
        .begin_function(
            f_push,
            &[ParamSpec::new(arr_fact()), ParamSpec::new(int_fact())],
            false,
            sp,
        )
        .expect("helper");
    let (_, h_out) = mb
        .emit_prim(r_h, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_fact(), sp)
        .expect("push");
    mb.set_region_results(r_h, &[h_out]).expect("h res");

    let (m_fid, r_m, mps) = mb
        .begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)
        .expect("main");
    mb.set_entry(m_fid);
    let (_, c1) = mb
        .emit_const(r_m, ConstVal::Int(Int::from(1)), int_fact(), sp)
        .expect("c1");
    let (_, c2) = mb
        .emit_const(r_m, ConstVal::Int(Int::from(2)), int_fact(), sp)
        .expect("c2");
    let (_, fresh) = mb
        .emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .expect("mk");
    let (_, ru) = mb
        .emit_apply(
            r_m,
            ApplyTarget::Direct(h_fid),
            &[fresh, c1],
            &[arr_fact()],
            sp,
        )
        .expect("ru");
    let (_, rd) = mb
        .emit_apply(
            r_m,
            ApplyTarget::Direct(h_fid),
            &[mps[0], c2],
            &[arr_fact()],
            sp,
        )
        .expect("rd");
    let (_, l1) = mb
        .emit_prim(r_m, PrimOp::ArrayLen, &[ru[0]], int_fact(), sp)
        .expect("l1");
    let (_, l2) = mb
        .emit_prim(r_m, PrimOp::ArrayLen, &[rd[0]], int_fact(), sp)
        .expect("l2");
    let (_, sum) = mb
        .emit_prim(r_m, PrimOp::Add, &[l1, l2], int_fact(), sp)
        .expect("sum");
    mb.set_region_results(r_m, &[sum]).expect("m res");
    let mut m = mb.finish();

    // Populate DDG ranks before scrambling region node order to simulate a prior pass hoisting nodes.
    let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut m, &it).expect("init ddg");
    m.regions.get_mut(r_m).expect("r_m").nodes.reverse();
    validate_module(&m).expect("valid");

    let mut rc = ModuleRcPlan::default();
    let mut rep = MiddleEndReport::default();
    let changed = run_ump_rc_spec_pass(&mut m, &mut rc, &it, true, &mut rep).expect("rc spec");
    assert!(changed, "expected UMP-2 clone to be emitted");
    assert_eq!(rep.ump_rc_clones_emitted, 1);
    let cert = crate::ddg_emit::emit_module_ddg_ranks(&mut m, &it).expect("post ddg");
    assert!(zed_verify::verify_trace_order_cert(&m, &cert, &it).is_ok());
}

#[test]
fn run_ump_rc_spec_pass_covers_guards_downgrade_and_fail_closed_errors() {
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (m_fid, r_m, _) = mb.begin_function(f_main, &[], true, sp).expect("main");
    mb.set_entry(m_fid);
    let (_, c1) = mb
        .emit_const(r_m, ConstVal::Int(Int::from(1)), int_fact(), sp)
        .expect("c1");
    let mut unique_arr = arr_fact();
    unique_arr.alias = zed_zir::AliasClass::Unique;
    let (_, arr) = mb
        .emit_prim(r_m, PrimOp::ArrayMake, &[c1], unique_arr, sp)
        .expect("arr");
    // Multi-use Unique value triggers downgrade_conflicting_unique_in_place.
    let (_, p1) = mb
        .emit_prim(r_m, PrimOp::ArrayPush, &[arr, c1], arr_fact(), sp)
        .expect("p1");
    let (_, p2) = mb
        .emit_prim(r_m, PrimOp::ArrayPush, &[arr, c1], arr_fact(), sp)
        .expect("p2");
    let (_, l1) = mb
        .emit_prim(r_m, PrimOp::ArrayLen, &[p1], int_fact(), sp)
        .expect("l1");
    let (_, l2) = mb
        .emit_prim(r_m, PrimOp::ArrayLen, &[p2], int_fact(), sp)
        .expect("l2");
    let (_, sum) = mb
        .emit_prim(r_m, PrimOp::Add, &[l1, l2], int_fact(), sp)
        .expect("sum");
    mb.set_region_results(r_m, &[sum]).expect("res");
    let mut m = mb.finish();

    let mut rc = ModuleRcPlan::default();
    let mut rep = MiddleEndReport::default();

    // 1. allow_rec_transform == false skips pass.
    assert!(!run_ump_rc_spec_pass(&mut m, &mut rc, &it, false, &mut rep).expect("skip fuel"));

    // 2. cryptosafe isolation skips pass.
    m.cryptosafe_funcs.push(m_fid);
    assert!(!run_ump_rc_spec_pass(&mut m, &mut rc, &it, true, &mut rep).expect("skip crypto"));
    m.cryptosafe_funcs.clear();

    // 3. No specialization opportunities (functions_specialized == 0) returns Ok(false) and downgrades multi-use Unique.
    assert!(!run_ump_rc_spec_pass(&mut m, &mut rc, &it, true, &mut rep).expect("noop"));
    assert_eq!(
        m.edge_facts[arr.0 as usize].alias,
        zed_zir::AliasClass::Shared
    );

    // 4. spec_fn error fails closed.
    fn fail_spec(
        _m: &ZirModule,
        it: &Interner,
        cfg: &zed_opt::rc_specialize::RcSpecConfig,
    ) -> Result<zed_opt::rc_specialize::RcSpecResult, zed_opt::rc_specialize::RcSpecError> {
        let bad = ZirModule {
            entry: Some(zed_zir::FuncId(99)),
            ..Default::default()
        };
        zed_opt::rc_specialize::specialize_rc_ownership(&bad, it, cfg)
    }
    let err = run_ump_rc_spec_pass_with(&mut m, &mut rc, &it, true, &mut rep, fail_spec)
        .expect_err("spec error");
    assert!(err.to_string().contains("ump rc_specialize failed"));

    // 5. Tampered RcSpecCert fails closed in verify_rc_spec_cert.
    fn tamper_cert_spec(
        m: &ZirModule,
        it: &Interner,
        cfg: &zed_opt::rc_specialize::RcSpecConfig,
    ) -> Result<zed_opt::rc_specialize::RcSpecResult, zed_opt::rc_specialize::RcSpecError> {
        let mut res = zed_opt::rc_specialize::specialize_rc_ownership(m, it, cfg)?;
        res.cert.cert_digest = zed_hash::Digest::from_bytes([0xAB; 32]);
        res.stats.functions_specialized = 1;
        Ok(res)
    }
    let err = run_ump_rc_spec_pass_with(&mut m, &mut rc, &it, true, &mut rep, tamper_cert_spec)
        .expect_err("cert error");
    assert!(err.to_string().contains("ump rc_spec_cert rejected"));

    // 6. certify_ump_memory_plan & verify_ump_memory_plan_cert error paths.
    let bad_mod = ZirModule {
        entry: Some(zed_zir::FuncId(99)),
        ..Default::default()
    };
    let err = certify_ump_memory_plan(&bad_mod, &it, &rc).expect_err("bad mem plan");
    assert!(err.to_string().contains("ump memory_plan failed"));

    let valid_rc = zed_zir::plan_module_rc(&m).expect("rc");
    let mem_plan = zed_zir::plan_static_memory(&m, &valid_rc).expect("mp");
    let mut bad_mp_cert = zed_verify::build_memory_plan_cert(&m, &it, &mem_plan).expect("cert");
    bad_mp_cert.cert_digest = zed_hash::Digest::from_bytes([0xCD; 32]);
    let err = verify_ump_memory_plan_cert(&m, &it, &valid_rc, &mem_plan, &bad_mp_cert)
        .expect_err("bad mp cert");
    assert!(err.to_string().contains("ump memory_plan_cert rejected"));

    // 7. Empty module canonicalization + finalize_rc_spec_candidate(had_ddg=false).
    let mut empty_m = ZirModule::default();
    canonicalize_region_node_orders(&mut empty_m);
    let _ = finalize_rc_spec_candidate(m.clone(), &it, false).expect("finalize no ddg");
}
