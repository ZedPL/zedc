//! Regression test ensuring `fuse_string_builders_validated` runs in strict `O(N)` time
//! on deeply nested `if / else if` (`Gamma`) chains inside a multi-slot `Theta` loop
//! (reproducing the exponential `O(R^D)` blowup on `genie/tests/m1_net_test.zed`), and
//! also rejects illegal reads of the tracked accumulator inside pass-through branches.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Instant;

use zed_intern::Interner;
use zed_opt::fuse_string_builders_validated;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
    validate_module,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Builds a `Theta` with 6 loop-carried slots (5 `int`s + 1 `Utf8String` accumulator at slot 5)
/// containing a `depth`-deep chain of nested `Gamma` nodes (each returning all 6 slots).
/// At the deepest leaf, appends `"x"` to the accumulator; if `leak_in_passthrough` is `true`,
/// one pass-through branch also reads `StrByteLen(acc)`, which MUST fail closed.
fn build_deep_gamma_theta(depth: usize, leak_in_passthrough: bool) -> Res<zed_zir::ZirModule> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let main_n = it.intern("main");
    let (fid, rid, ps) = b.begin_function(main_n, &[ParamSpec::new(bool_f.clone())], true, sp)?;
    b.set_entry(fid);
    let flag = ps[0];

    let (_, z) = b.emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    let (_, emp) = b.emit_const(rid, ConstVal::Str(String::new()), str_f.clone(), sp)?;

    let slot_facts = vec![
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        str_f.clone(),
    ];
    let slot_specs: Vec<ParamSpec> = slot_facts.iter().cloned().map(ParamSpec::new).collect();
    let (tbody, tps) = b.create_region(RegionKind::ThetaBody, &slot_specs)?;

    // Build nested Gamma chain bottom-up: each level has `f_br` (pass-through) and `t_br` (nested).
    let mut regions: Vec<(RegionId, RegionId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (f_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (t_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        regions.push((f_br, t_br));
    }

    // Innermost `t_br`: append `"x"` to `tps[5]`.
    let leaf_t = regions[depth - 1].1;
    let (_, ch) = b.emit_const(leaf_t, ConstVal::Str("x".into()), str_f.clone(), sp)?;
    let (_, app) = b.emit_prim(leaf_t, PrimOp::SeqConcat, &[tps[5], ch], str_f.clone(), sp)?;
    let mut leaf_res = tps.clone();
    leaf_res[5] = app;
    b.set_region_results(leaf_t, &leaf_res)?;

    // Populate `f_br` pass-through branches and link each outer `t_br` to its inner Gamma.
    let mut inner_outs: Vec<ValueId> = Vec::new();
    for lvl in (0..depth).rev() {
        let (f_br, t_br) = regions[lvl];
        if lvl == 0 && leak_in_passthrough {
            // Illegal read of `acc` inside pass-through branch (must prevent fusion).
            let (_, _len) = b.emit_prim(f_br, PrimOp::StrByteLen, &[tps[5]], int_f.clone(), sp)?;
        }
        b.set_region_results(f_br, &tps)?;
        if lvl + 1 < depth {
            b.set_region_results(t_br, &inner_outs)?;
        }
        let host = if lvl == 0 { tbody } else { regions[lvl - 1].1 };
        let (_, g_outs) = b.emit_gamma(host, flag, &[], &[f_br, t_br], &slot_facts, sp)?;
        inner_outs = g_outs;
    }

    let (_, cont) = b.emit_const(tbody, ConstVal::Bool(false), bool_f, sp)?;
    let mut tres = vec![cont];
    tres.extend_from_slice(&inner_outs);
    b.set_region_results(tbody, &tres)?;

    let (_, touts) = b.emit_theta(rid, tbody, &[z, z, z, z, z, emp], &slot_facts, sp)?;
    b.set_region_results(rid, &[touts[5]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn deep_gamma_theta_builder_is_linear_and_rejects_passthrough_reads() -> Res {
    // Depth 14 with 6 loop-carried slots: `O(R^D)` blew up to >10^14 calls; `O(N)` finishes in <50ms.
    let mut m = build_deep_gamma_theta(14, false)?;
    let t0 = Instant::now();
    let rep = fuse_string_builders_validated(&mut m);
    assert!(
        t0.elapsed().as_secs() < 2,
        "deep Gamma theta builder must run in linear time, took {:?}",
        t0.elapsed()
    );
    assert_eq!(rep.theta_builders_fused, 1);
    validate_module(&m)?;

    // Soundness control: pass-through branch reading `StrByteLen(acc)` MUST NOT fuse.
    let mut m_leak = build_deep_gamma_theta(14, true)?;
    let rep_leak = fuse_string_builders_validated(&mut m_leak);
    assert_eq!(
        rep_leak.theta_builders_fused, 0,
        "pass-through branch reading tracked accumulator must block fusion"
    );
    Ok(())
}
