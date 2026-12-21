//! Focused unit tests closing `PurityCache` `CastToF64`, `SeqSort`, and
//! `node_plain_fuse_safe` edges.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

use super::PurityCache;
use crate::laws::index::ModuleIndex;

#[test]
fn purity_cache_covers_cast_to_f64_numeric_vs_str_and_seq_sort_key_fn() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let str_f = EdgeFact::typed(ZirType::Str);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // 1. Numeric CastToF64 + SeqSort with pure key lambda -> pure & plain_fuse_safe.
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1
        .begin_function(
            it.intern("f_ok"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
            true,
            sp,
        )
        .expect("begin");
    b1.set_entry(f1);
    let (_, _cast_ok) = b1
        .emit_prim(r1, PrimOp::CastToF64, &[p1[0]], f64_f.clone(), sp)
        .expect("cast");
    let (_, dir) = b1
        .emit_const(r1, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("dir");
    let (lb, lp) = b1
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
        .expect("lam reg");
    b1.set_region_results(lb, &[lp[0]]).expect("lam res");
    let (_, kf) = b1
        .emit_lambda(r1, lb, 1, 1, &[], fn_f, sp)
        .expect("emit lam");
    let (_, sorted) = b1
        .emit_prim(r1, PrimOp::SeqSort, &[p1[1], dir, kf], arr_f, sp)
        .expect("sort");
    b1.set_region_results(r1, &[sorted]).expect("res");
    let m1 = b1.finish();
    let idx1 = ModuleIndex::build(&m1);
    let pc1 = PurityCache::build(&m1, &idx1);
    assert!(pc1.region_pure_total[0]);
    assert!(pc1.region_plain_fuse_safe[0]);

    // 2. Non-numeric CastToF64(Str) -> NOT pure-total (may emit `#invalidFloat`).
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2
        .begin_function(it.intern("f_str"), &[ParamSpec::new(str_f)], true, sp)
        .expect("begin");
    b2.set_entry(f2);
    let (_, cast_bad) = b2
        .emit_prim(r2, PrimOp::CastToF64, &[p2[0]], f64_f, sp)
        .expect("cast");
    b2.set_region_results(r2, &[cast_bad]).expect("res");
    let m2 = b2.finish();
    let idx2 = ModuleIndex::build(&m2);
    let pc2 = PurityCache::build(&m2, &idx2);
    assert!(!pc2.region_pure_total[0]);
}
