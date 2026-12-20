#![forbid(unsafe_code)]

use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::BitSet;
use zed_intern::SymId;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncDef, FuncId, FuncOutcomeSummary, IdSpan, Node, NodeId, NodeKind,
    PrimOp, Region, RegionId, RegionKind, RestitutedCallSite, ValueDef, ValueId, ValueOrigin,
    ZirModule, plan_module_rc,
};

use crate::abi_map::{AtomTable, SsaVal, ValRepr};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_niche_pair::{
    emit_heap_or_niched_dec_rc, emit_heap_or_niched_inc_rc, emit_stack_guard_return,
    emit_tuple_get_or_niched, emit_tuple_make_or_niched, is_guarded_ret_ok,
};
use crate::ssa_o15b_fast::is_single_boxed_word_return;
use crate::ssa_restitute::{
    collect_needed_restitute_funcs, compute_call_restitute_mask, declare_restitute_funcs,
    define_restitute_funcs, emit_guarded_unhandled_drop,
};
use crate::{JitConfig, JitModule, OptLevel, analyze_module_opts};

fn reg(kind: RegionKind) -> Region {
    Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    }
}

fn sync(z: &mut ZirModule) {
    z.edge_facts.resize_with(z.values.len(), EdgeFact::default);
    z.node_spans.resize_with(z.nodes.len(), Span::synthetic);
}

fn param(z: &mut ZirModule, rid: RegionId, index: u32) -> ValueId {
    let v = z.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::RegionParam { region: rid, index },
        name: None,
    });
    if let Some(r) = z.regions.get_mut(rid) {
        r.params.push(v);
    }
    v
}

fn node(z: &mut ZirModule, rid: RegionId, kind: NodeKind, ins: &[ValueId]) -> (NodeId, ValueId) {
    let out = z.values.push(ValueDef {
        region: rid,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        name: None,
    });
    let is = z.value_pool.len() as u32;
    z.value_pool.extend_from_slice(ins);
    let os = z.value_pool.len() as u32;
    z.value_pool.push(out);
    let nid = z.nodes.push(Node {
        kind,
        inputs: IdSpan::new(is, ins.len() as u32),
        outputs: IdSpan::new(os, 1),
        region: rid,
    });
    if let Some(v) = z.values.get_mut(out) {
        v.origin = ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
    }
    if let Some(r) = z.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
    (nid, out)
}

fn add_fn(z: &mut ZirModule, name: u32) -> (FuncId, RegionId) {
    let rid = z.regions.push(reg(RegionKind::Function));
    let span = Span::new(FileId(0), BytePos(1), BytePos(10));
    let fid = z.funcs.push(FuncDef {
        name: SymId(name),
        body: rid,
        exported: true,
        span,
    });
    (fid, rid)
}

fn set_res(z: &mut ZirModule, rid: RegionId, vals: &[ValueId]) {
    if let Some(r) = z.regions.get_mut(rid) {
        r.results.extend_from_slice(vals);
    }
}

fn new_obj(name: &str) -> ObjectModule {
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let b = ObjectBuilder::new(isa, name, cranelift_module::default_libcall_names()).expect("obj");
    ObjectModule::new(b)
}

fn make_mctx<'a>(
    z: &'a ZirModule,
    rc: &'a zed_zir::ModuleRcPlan,
    opt: &'a crate::proof_opts::ModuleOptPlan,
    clif: &'a mut ObjectModule,
    record_debug: bool,
) -> LowerModuleCtx<'a, ObjectModule> {
    let rt = declare_rt_symbols(clif).expect("rt");
    let share = crate::ssa_share::ShareLowerIndex::build(z, None, false).expect("share");
    LowerModuleCtx {
        wavefront_2d_families: Default::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        zir: z,
        rc,
        opt,
        share,
        clif,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: Default::default(),
        rest_funcs: Default::default(),
        lambdas: Default::default(),
        blobs: Default::default(),
        names: None,
        record_debug,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: vec![0; z.values.len()],
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(z.values.len()),
        ext: Default::default(),
        par_bool: Default::default(),
        slp: Default::default(),
    }
}

#[test]
fn is_guarded_ret_ok_accepts_single_and_multi_word_and_rejects_unboxed_or_empty() {
    assert!(is_guarded_ret_ok(&[ValRepr::BoxedWord]));
    assert!(is_guarded_ret_ok(&[ValRepr::BoxedWord, ValRepr::BoxedWord]));
    assert!(is_guarded_ret_ok(&[ValRepr::NichedPtr(7)]));
    assert!(is_guarded_ret_ok(&[
        ValRepr::NichedPtr(7),
        ValRepr::BoxedWord,
        ValRepr::UnboxedUnit
    ]));
    assert!(is_guarded_ret_ok(&[
        ValRepr::UnboxedUnit,
        ValRepr::BoxedWord
    ]));
    assert!(!is_guarded_ret_ok(&[]));
    assert!(!is_guarded_ret_ok(&[ValRepr::UnboxedUnit]));
    assert!(!is_guarded_ret_ok(&[
        ValRepr::BoxedWord,
        ValRepr::UnboxedI64
    ]));
    assert!(!is_guarded_ret_ok(&[ValRepr::UnboxedF64]));
    assert!(!is_single_boxed_word_return(&[
        ValRepr::BoxedWord,
        ValRepr::BoxedWord
    ]));
}

fn check_stack_guard_return_arity(reprs: &[ValRepr], expected_vals: usize) {
    let mut z = ZirModule::new();
    let (_, r) = add_fn(&mut z, 1);
    let rvs: Vec<ValueId> = (0..reprs.len())
        .map(|i| param(&mut z, r, i as u32))
        .collect();
    set_res(&mut z, r, &rvs);
    sync(&mut z);
    let rc = plan_module_rc(&z).expect("rc");
    let mut opt = analyze_module_opts(&z, &rc, true);
    for (&v, &repr) in rvs.iter().zip(reprs.iter()) {
        opt.val_reprs.insert(v, repr);
    }
    let mut clif = new_obj("stack_guard_ret_arity");
    let mctx = make_mctx(&z, &rc, &opt, &mut clif, false);
    let mut fctx = mctx.clif.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
    let entry = b.create_block();
    b.switch_to_block(entry);
    b.seal_block(entry);
    let st = b.ins().iconst(types::I64, 0);
    let ret_p = b.ins().iconst(types::I64, 42);
    emit_stack_guard_return(&mctx, &mut b, r, st, ret_p);
    b.finalize(mctx.clif.target_config());
    let ir = format!("{}", fctx.func);
    let ret = ir
        .lines()
        .find(|l| l.trim_start().starts_with("return "))
        .expect("return");
    assert_eq!(
        ret.split(';').next().unwrap_or("").split(',').count(),
        expected_vals,
        "IR:\n{ir}"
    );
}

#[test]
fn emit_stack_guard_return_handles_multi_word_niched_unit_and_empty() {
    check_stack_guard_return_arity(&[ValRepr::BoxedWord, ValRepr::BoxedWord], 4);
    check_stack_guard_return_arity(
        &[
            ValRepr::NichedPtr(7),
            ValRepr::NichedPtr(7),
            ValRepr::UnboxedUnit,
            ValRepr::BoxedWord,
        ],
        4,
    );
    check_stack_guard_return_arity(&[], 2);
}

#[test]
fn multi_result_non_leaf_function_compiles_with_stack_guard() {
    let mut z = ZirModule::new();
    let (leaf_fid, leaf_r) = add_fn(&mut z, 1);
    let lx = param(&mut z, leaf_r, 0);
    set_res(&mut z, leaf_r, &[lx]);
    let (_, main_r) = add_fn(&mut z, 2);
    let mx = param(&mut z, main_r, 0);
    let apply = NodeKind::Apply {
        target: ApplyTarget::Direct(leaf_fid),
    };
    let (_, c1) = node(&mut z, main_r, apply, &[mx]);
    let (_, c2) = node(&mut z, main_r, apply, &[c1]);
    let (_, sum) = node(&mut z, main_r, NodeKind::Prim(PrimOp::Add), &[c1, c2]);
    set_res(&mut z, main_r, &[c1, sum]);
    sync(&mut z);
    let rc = plan_module_rc(&z).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let _jit = JitModule::compile(&z, &rc, cfg).expect("multi-result stack-guarded must compile");
}

#[test]
fn niched_pair_and_restitute_mask_helpers_emit_valid_clif() {
    let mut z = ZirModule::new();
    let (_, r) = add_fn(&mut z, 1);
    let v_niche = param(&mut z, r, 0);
    let v_word = param(&mut z, r, 1);
    let (nid, out) = node(&mut z, r, NodeKind::Prim(PrimOp::Add), &[v_niche, v_word]);
    set_res(&mut z, r, &[out]);
    sync(&mut z);
    let mut rc = plan_module_rc(&z).expect("rc");
    rc.callee_restitute.propagated_calls.insert((nid, 0), 0);
    rc.callee_restitute.propagated_calls.insert((nid, 1), 1);
    rc.callee_restitute
        .guarded_unhandled_drops
        .insert((r, v_word, SymId(9)), 0);
    let opt = analyze_module_opts(&z, &rc, true);
    let mut clif = new_obj("niched_and_restitute_helpers");
    let mut mctx = make_mctx(&z, &rc, &opt, &mut clif, false);
    let mut fctx = mctx.clif.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
    let entry = b.create_block();
    b.switch_to_block(entry);
    b.seal_block(entry);
    let (z0, pmask) = (b.ins().iconst(types::I64, 0), b.ins().iconst(types::I64, 3));
    let mut val_map = FuncValMap::with_len(z.values.len());
    val_map.insert(v_niche, SsaVal::NichedPtr(z0, 7));
    val_map.insert(v_word, SsaVal::Word(z0, z0));
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder: b,
        ctx_val: z0,
        val_map,
        tail_loop: None,
        restitute_mask: Some(pmask),
        rc_ledger: FuelRcLedger::new(false),
    };
    let _ = emit_tuple_get_or_niched(&mut fl, &[v_niche], 0, ValRepr::NichedPtr(7), false);
    let _ = emit_tuple_get_or_niched(&mut fl, &[v_niche], 1, ValRepr::NichedPtr(7), false);
    emit_heap_or_niched_inc_rc(&mut fl, v_niche);
    emit_heap_or_niched_dec_rc(&mut fl, v_niche);
    let _ = emit_tuple_make_or_niched(
        &mut fl,
        &[v_niche, v_niche],
        Some(v_word),
        ValRepr::NichedPtr(7),
    );
    let _ = emit_tuple_make_or_niched(
        &mut fl,
        &[v_word, v_word],
        Some(v_niche),
        ValRepr::BoxedWord,
    );
    assert!(compute_call_restitute_mask(&mut fl, nid).is_some());
    emit_guarded_unhandled_drop(&mut fl, r, v_word, SymId(9));
    fl.builder.ins().return_(&[]);
    let cfg = fl.mctx.clif.target_config();
    fl.builder.finalize(cfg);
}

#[test]
fn restitute_limits_and_region_owner_walk_cover_error_and_transitive_paths() {
    let mut z = ZirModule::new();
    let (caller_fid, caller_r) = add_fn(&mut z, 1);
    let (callee_fid, callee_r) = add_fn(&mut z, 2);
    let (cx, kx) = (param(&mut z, caller_r, 0), param(&mut z, callee_r, 0));
    let theta_r = z.regions.push(reg(RegionKind::ThetaBody));
    let tp = param(&mut z, theta_r, 0);
    set_res(&mut z, theta_r, &[tp, tp]);
    let else_body = z.regions.push(reg(RegionKind::ElseBody));
    let ebp = param(&mut z, else_body, 0);
    set_res(&mut z, else_body, &[ebp]);
    let else_def = z.regions.push(reg(RegionKind::ElseHandler));
    let ed0 = param(&mut z, else_def, 0);
    let _ = param(&mut z, else_def, 1);
    let _ = node(&mut z, caller_r, NodeKind::Theta { body: theta_r }, &[cx]);
    let (call_nid, call_out) = node(
        &mut z,
        else_def,
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        },
        &[ed0],
    );
    set_res(&mut z, else_def, &[call_out]);
    let eh = NodeKind::ElseHandle {
        body: else_body,
        arms: IdSpan::new(0, 0),
        default_arm: Some(else_def),
    };
    let (_, eh_out) = node(&mut z, caller_r, eh, &[cx]);
    set_res(&mut z, caller_r, &[eh_out]);
    set_res(&mut z, callee_r, &[kx]);
    let (_, entry_r) = add_fn(&mut z, 3);
    let ex = param(&mut z, entry_r, 0);
    let (root_call, root_out) = node(
        &mut z,
        entry_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(caller_fid),
        },
        &[ex],
    );
    set_res(&mut z, entry_r, &[root_out]);
    sync(&mut z);
    let mut rc = plan_module_rc(&z).expect("rc");
    let site = RestitutedCallSite {
        slot_mask: 1,
        tags: Vec::new(),
        unhandled_drops: Vec::new(),
    };
    rc.restituted_calls.insert(root_call, site.clone());
    rc.callee_restitute
        .propagated_calls
        .insert((call_nid, 0), 0);
    let needed = collect_needed_restitute_funcs(&z, &rc);
    assert!(needed.contains(&caller_fid) && needed.contains(&callee_fid));

    let opt = analyze_module_opts(&z, &rc, true);
    rc.callee_restitute
        .propagated_calls
        .insert((call_nid, 64), 0);
    rc.callee_restitute
        .guarded_unhandled_drops
        .insert((caller_r, cx, SymId(1)), 0);
    rc.callee_restitute
        .extra_callee_tag_drops
        .insert((call_nid, 0, SymId(1)), 64);
    assert!(declare_restitute_funcs(&z, &rc, &opt, &mut new_obj("bitmask_limit")).is_err());

    let mut z64 = ZirModule::new();
    let (big_fid, big_r) = add_fn(&mut z64, 1);
    let mut last = param(&mut z64, big_r, 0);
    for i in 1..64u32 {
        last = param(&mut z64, big_r, i);
    }
    set_res(&mut z64, big_r, &[last]);
    let (_, caller64_r) = add_fn(&mut z64, 2);
    let p0 = param(&mut z64, caller64_r, 0);
    let args64 = vec![p0; 64];
    let (call64, out64) = node(
        &mut z64,
        caller64_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(big_fid),
        },
        &args64,
    );
    set_res(&mut z64, caller64_r, &[out64]);
    sync(&mut z64);
    let mut rc64 = plan_module_rc(&z64).expect("rc64");
    rc64.restituted_calls.insert(call64, site);
    let opt64 = analyze_module_opts(&z64, &rc64, true);
    assert!(declare_restitute_funcs(&z64, &rc64, &opt64, &mut new_obj("pcount_64")).is_err());
}

#[test]
fn define_restitute_funcs_covers_guarded_error_and_fueled_shadow_path() {
    let mut z = ZirModule::new();
    let (leaf_fid, leaf_r) = add_fn(&mut z, 1);
    let lx = param(&mut z, leaf_r, 0);
    set_res(&mut z, leaf_r, &[lx]);
    let (f_fid, f_r) = add_fn(&mut z, 2);
    let fx = param(&mut z, f_r, 0);
    let (_, c1) = node(
        &mut z,
        f_r,
        NodeKind::Apply {
            target: ApplyTarget::Direct(leaf_fid),
        },
        &[fx],
    );
    set_res(&mut z, f_r, &[c1]);
    sync(&mut z);
    let mut rc = plan_module_rc(&z).expect("rc");
    let mut summary = FuncOutcomeSummary::default();
    let mut bs = BitSet::with_capacity(1);
    bs.insert(0);
    summary
        .untouched_by_tag
        .insert(SymId(AtomTable::default().fuel_exhausted), bs);
    rc.outcomes.funcs.insert(f_fid, summary);

    let mut opt_bad = analyze_module_opts(&z, &rc, true);
    opt_bad.val_reprs.insert(c1, ValRepr::UnboxedI64);
    let mut clif_bad = new_obj("restitute_bad_ret");
    let mut mctx_bad = make_mctx(&z, &rc, &opt_bad, &mut clif_bad, false);
    let sig_bad = mctx_bad.clif.make_signature();
    let cid_bad = mctx_bad
        .clif
        .declare_function("bad_rest", Linkage::Local, &sig_bad)
        .expect("decl");
    mctx_bad.rest_funcs.insert(f_fid, cid_bad);
    let span = Span::new(FileId(0), BytePos(1), BytePos(10));
    let meta = FuncMeta {
        zir_id: f_fid,
        name: SymId(2),
        body: f_r,
        span,
        clif_id: cid_bad,
        wrapper_id: cid_bad,
    };
    assert!(
        define_restitute_funcs(&mut mctx_bad, &[meta], &mut FunctionBuilderContext::new()).is_err()
    );

    let opt_ok = analyze_module_opts(&z, &rc, true);
    let mut clif_ok = new_obj("restitute_fueled_ok");
    let mut mctx_ok = make_mctx(&z, &rc, &opt_ok, &mut clif_ok, true);
    let mut sig = crate::ssa_entry::func_specialized_sig(&z, &opt_ok, mctx_ok.clif, leaf_r);
    let leaf_cid = mctx_ok
        .clif
        .declare_function("leaf_fn", Linkage::Local, &sig)
        .expect("leaf");
    mctx_ok.funcs.insert(
        leaf_fid,
        FuncMeta {
            zir_id: leaf_fid,
            name: SymId(1),
            body: leaf_r,
            span,
            clif_id: leaf_cid,
            wrapper_id: leaf_cid,
        },
    );
    sig.params.push(AbiParam::new(types::I64));
    let rest_cid = mctx_ok
        .clif
        .declare_function("f_rest", Linkage::Local, &sig)
        .expect("rest");
    sig.params.push(AbiParam::new(types::I64));
    let work_cid = mctx_ok
        .clif
        .declare_function("f_rest_w", Linkage::Local, &sig)
        .expect("worker");
    mctx_ok.rest_funcs.insert(f_fid, rest_cid);
    mctx_ok.ext.fueled_rest_workers.insert(f_fid, work_cid);
    define_restitute_funcs(&mut mctx_ok, &[meta], &mut FunctionBuilderContext::new())
        .expect("fueled stack-guarded restitute companion must define cleanly");
}
