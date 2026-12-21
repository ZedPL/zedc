//! Regression tests ensuring `propagate_interproc_arr_domains` never folds or
//! narrows caller expressions from a `@foreign` import's placeholder `Const(0)`
//! stub body (`r7_ffi_cli_e2e` soundness regression).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_opt::propagate_interproc_arr_domains_validated;
use zed_span::Span;
use zed_zir::ffi_meta::{ZirFfiPrim, ZirForeignImport};
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, Purity, ZirType};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn build_ffi_call_plus_100(register_foreign: bool) -> Res<(zed_zir::ZirModule, zed_zir::ValueId)> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Stub body of `@foreign` `dir_ma`: impure `Const(0)` placeholder matching `lower_ffi.rs`.
    let ffi_name = it.intern("dir_ma");
    let p_spec = ParamSpec {
        name: None,
        fact: EdgeFact::typed(ZirType::Int),
    };
    let (ffi_fid, ffi_body, _) = b.begin_function(ffi_name, &[p_spec], false, sp)?;
    let mut stub_fact = EdgeFact::typed(ZirType::Int);
    stub_fact.purity = Purity::Impure;
    let (_, stub_ret) = b.emit_const(ffi_body, ConstVal::Int(0.into()), stub_fact, sp)?;
    b.set_region_results(ffi_body, &[stub_ret])?;
    if register_foreign {
        b.record_foreign_import(ZirForeignImport {
            func: ffi_fid,
            library: "libm.so".into(),
            symbol: "mul_add".into(),
            isolated: false,
            commutes_all: false,
            params: vec![ZirFfiPrim::I64],
            param_consumes: vec![false],
            ret: ZirFfiPrim::I64,
            ret_must_consume: false,
            release_symbol: None,
            lost_atom: 0,
            signal_atom: 0,
            exit_atom: 0,
            none_atom: 0,
            ret_refinement: None,
        });
    }

    // `main() -> int = { x = dir_ma(4); x + 100 }`
    let main_name = it.intern("main");
    let (main_fid, main_body, _) = b.begin_function(main_name, &[], true, sp)?;
    b.set_entry(main_fid);
    let pure_int = EdgeFact::typed(ZirType::Int);
    let mut call_fact = EdgeFact::typed(ZirType::Int);
    call_fact.purity = Purity::Impure;
    let (_, arg4) = b.emit_const(main_body, ConstVal::Int(4.into()), pure_int.clone(), sp)?;
    let (_, x_vids) = b.emit_apply(
        main_body,
        ApplyTarget::Direct(ffi_fid),
        &[arg4],
        &[call_fact],
        sp,
    )?;
    let x_vid = *x_vids.first().ok_or("missing apply output")?;
    let (_, c100) = b.emit_const(main_body, ConstVal::Int(100.into()), pure_int.clone(), sp)?;
    let (_, sum_vid) = b.emit_prim(main_body, PrimOp::Add, &[x_vid, c100], pure_int, sp)?;
    b.set_region_results(main_body, &[sum_vid])?;
    Ok((b.finish(), sum_vid))
}

#[test]
fn foreign_import_placeholder_stub_never_narrows_caller_add() -> Res {
    let (mut m, sum_vid) = build_ffi_call_plus_100(true)?;
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert_eq!(
        rep.domains_refined, 0,
        "foreign import placeholder stub must not refine caller domains"
    );
    assert!(
        m.edge_fact(sum_vid)
            .and_then(|f| f.domain.as_ref())
            .is_none(),
        "`dir_ma(4) + 100` must remain unconstrained (not narrowed to [100, 100])"
    );

    // Negative control: without `foreign_imports` registration, a real closed-world
    // local function returning `0` DOES validly refine `x + 100` to `[100, 100]`.
    let (mut non_ffi, non_ffi_sum) = build_ffi_call_plus_100(false)?;
    let rep_local = propagate_interproc_arr_domains_validated(&mut non_ffi);
    assert!(
        rep_local.domains_refined > 0,
        "negative control: non-foreign local helper returning 0 should refine `x + 100`"
    );
    let iv = non_ffi
        .edge_fact(non_ffi_sum)
        .and_then(|f| f.domain.as_ref()?.interval.as_ref())
        .ok_or("missing refined interval on negative control")?;
    assert_eq!(iv.lo.as_ref().and_then(|n| n.to_i64()), Some(100));
    assert_eq!(iv.hi.as_ref().and_then(|n| n.to_i64()), Some(100));
    Ok(())
}
