//! Regression test ensuring `ssa_fast_div::resolve_const_i64` ignores
//! singleton domain annotations on impure or non-`Int` `EdgeFact` values.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    Purity, ZirType, plan_module_rc,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

#[test]
fn impure_and_non_int_singleton_domains_are_never_folded_by_fast_div() -> Res {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Identity helper returning its `Int` argument unchanged at runtime.
    let id_name = it.intern("id_i");
    let (id_fid, id_rid, id_ps) = b.begin_function(
        id_name,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        false,
        sp,
    )?;
    b.set_region_results(id_rid, &[id_ps[0]])?;

    let singleton0 = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(0)));
    let mut impure_zero = EdgeFact::typed(ZirType::Int).with_domain(singleton0.clone());
    impure_zero.purity = Purity::Impure;
    let non_int_zero = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]))
        .with_domain(singleton0);

    let fname = it.intern("impure_add_test");
    let (fid, rid, params) = b.begin_function(
        fname,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // Call outputs with stale singleton `[0, 0]` domains:
    // `x` is impure `Int`; `y` is pure non-`Int` union.
    let (_, xv) = b.emit_apply(
        rid,
        ApplyTarget::Direct(id_fid),
        &[params[0]],
        &[impure_zero],
        sp,
    )?;
    let (_, yv) = b.emit_apply(
        rid,
        ApplyTarget::Direct(id_fid),
        &[params[1]],
        &[non_int_zero],
        sp,
    )?;
    let (_, c100) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(100)),
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(100), Int::from(100)),
        )),
        sp,
    )?;
    let (_, s1) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[xv[0], c100],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, s2) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[yv[0], s1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(rid, &[s2])?;

    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = OwnedWord::int(22);
    let c = OwnedWord::int(5);
    let out = jit.call_by_name_owned(fname, &mut ctx, &[&a, &c])?;
    assert_eq!(
        out.as_int(),
        Some(127),
        "impure/non-Int singleton domains must never fold `22 + 100 + 5` to `100`"
    );
    for w in [out, a, c] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
