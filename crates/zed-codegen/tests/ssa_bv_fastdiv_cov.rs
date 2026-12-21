//! Comprehensive coverage tests for `ssa_bv_fastdiv` (`bv_peephole` identities,
//! constant-divisor `Div`/`Mod` fast paths, reflexive comparisons, static `BitAnd == 0`,
//! absorption/cancellation, shift combining, arithmetic identities, and `@cryptosafe` Abs).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp as P, ZirType,
    plan_module_rc,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn fact_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_and_run_i64(
    m: &zed_zir::ZirModule,
    atoms: AtomTable,
    fname: zed_intern::SymId,
    args: &[i64],
) -> Res<i64> {
    let rc = plan_module_rc(m)?;
    zed_codegen::emit_module_object(m, &rc, None, None, &zed_codegen::AotConfig::default())?;
    let jit = JitModule::compile(
        m,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(fname, &mut ctx, &refs)?;
    let val = out.as_int().ok_or("expected int result")?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(val)
}

#[test]
fn bv_peephole_const_div_cmp_bit_shift_arith_and_cryptosafe_abs() -> Res {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let fb = EdgeFact::typed(ZirType::Bool);
    let fpos = fact_iv(0, 15);
    let fmid = fact_iv(4, 7);
    let fsgn = fact_iv(-1000, 1000);
    let funion = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));

    // Function 1: non-cryptosafe covering const div/mod, reflexive cmps, static bitand==0,
    // bit absorption/xor cancel/mask elision, shift combine (ushr, sshr, 0, shl), arith cancel.
    let f1_name = it.intern("peep_all");
    let (f1, r1, ps1) = mb.begin_function(
        f1_name,
        &[
            ParamSpec::new(fpos.clone()),
            ParamSpec::new(fmid.clone()),
            ParamSpec::new(fsgn.clone()),
        ],
        true,
        sp,
    )?;
    mb.set_entry(f1);
    let (x, y, z) = (ps1[0], ps1[1], ps1[2]);

    let c = |mb: &mut ModuleBuilder, n: i64| -> Res<zed_zir::ValueId> {
        Ok(mb
            .emit_const(r1, ConstVal::Int(Int::from(n)), fact_iv(n, n), sp)?
            .1)
    };
    let k0 = c(&mut mb, 0)?;
    let km1 = c(&mut mb, -1)?;
    let km3 = c(&mut mb, -3)?;
    let k1 = c(&mut mb, 1)?;
    let k2 = c(&mut mb, 2)?;
    let k3 = c(&mut mb, 3)?;
    let k4 = c(&mut mb, 4)?;
    let k16 = c(&mut mb, 16)?;
    let k255 = c(&mut mb, 255)?;

    // Const Div/Mod paths: d == -1, d == 3, d == 4, Mod d == 3, Mod d == 0 / d == -3 (atom).
    let (_, d_m1) = mb.emit_prim(r1, P::Div, &[z, km1], fsgn.clone(), sp)?;
    let (_, d_3) = mb.emit_prim(r1, P::Div, &[z, k3], fsgn.clone(), sp)?;
    let (_, m_3) = mb.emit_prim(r1, P::Mod, &[x, k3], fpos.clone(), sp)?;
    let (_, _d_0) = mb.emit_prim(r1, P::Div, &[x, k0], funion.clone(), sp)?;
    let (_, _m_neg) = mb.emit_prim(r1, P::Mod, &[x, km3], funion, sp)?;

    // Unary: Abs (non-cryptosafe), Neg(Neg(z)).
    let (_, abs_z) = mb.emit_prim(r1, P::Abs, &[z], fact_iv(0, 1000), sp)?;
    let (_, neg_z) = mb.emit_prim(r1, P::Neg, &[z], fsgn.clone(), sp)?;
    let (_, neg_neg_z) = mb.emit_prim(r1, P::Neg, &[neg_z], fsgn.clone(), sp)?;

    // Reflexive comparisons (all 6) + static (x & mask) ==/!= 0 (both true & false, both arg orders).
    for op in [P::Eq, P::Ne, P::Lt, P::Le, P::Gt, P::Ge] {
        let _ = mb.emit_prim(r1, op, &[x, x], fb.clone(), sp)?;
    }
    let (_, x_and_16) = mb.emit_prim(r1, P::BitAnd, &[x, k16], fpos.clone(), sp)?;
    let (_, y_and_4) = mb.emit_prim(r1, P::BitAnd, &[y, k4], fpos.clone(), sp)?;
    let _ = mb.emit_prim(r1, P::Eq, &[x_and_16, k0], fb.clone(), sp)?;
    let _ = mb.emit_prim(r1, P::Ne, &[k0, y_and_4], fb.clone(), sp)?;

    // Bit identities: xor -1 (both sides), double xor cancel (both orders), absorption (&/|),
    // mask zero + mask elision (both sides), bit reassoc to 0 / -1 / bnot / identity.
    let (_, x_xor_m1) = mb.emit_prim(r1, P::BitXor, &[x, km1], fsgn.clone(), sp)?;
    let (_, m1_xor_x) = mb.emit_prim(r1, P::BitXor, &[km1, x], fsgn.clone(), sp)?;
    let (_, xy_xor) = mb.emit_prim(r1, P::BitXor, &[x, y], fpos.clone(), sp)?;
    let (_, xor_c1) = mb.emit_prim(r1, P::BitXor, &[xy_xor, x], fpos.clone(), sp)?;
    let (_, xor_c2) = mb.emit_prim(r1, P::BitXor, &[y, xy_xor], fpos.clone(), sp)?;
    let (_, x_or_y) = mb.emit_prim(r1, P::BitOr, &[x, y], fpos.clone(), sp)?;
    let (_, abs_and) = mb.emit_prim(r1, P::BitAnd, &[x_or_y, x], fpos.clone(), sp)?;
    let (_, x_and_y) = mb.emit_prim(r1, P::BitAnd, &[x, y], fpos.clone(), sp)?;
    let (_, abs_or) = mb.emit_prim(r1, P::BitOr, &[y, x_and_y], fpos.clone(), sp)?;
    let (_, elide_m) = mb.emit_prim(r1, P::BitAnd, &[x, k255], fpos.clone(), sp)?;
    let (_, elide_m2) = mb.emit_prim(r1, P::BitAnd, &[k16, x], fpos.clone(), sp)?;
    let (_, or_m1_inner) = mb.emit_prim(r1, P::BitOr, &[z, k1], fsgn.clone(), sp)?;
    let (_, or_m1) = mb.emit_prim(r1, P::BitOr, &[or_m1_inner, km1], fsgn.clone(), sp)?;
    let (_, and_0_inner) = mb.emit_prim(r1, P::BitAnd, &[z, k1], fsgn.clone(), sp)?;
    let (_, and_0) = mb.emit_prim(r1, P::BitAnd, &[and_0_inner, k2], fsgn.clone(), sp)?;
    let (_, and_id_inner) = mb.emit_prim(r1, P::BitAnd, &[z, km1], fsgn.clone(), sp)?;
    let (_, and_id) = mb.emit_prim(r1, P::BitAnd, &[and_id_inner, km1], fsgn.clone(), sp)?;
    let (_, xor_bnot_inner) = mb.emit_prim(r1, P::BitXor, &[z, k0], fsgn.clone(), sp)?;
    let (_, xor_bnot) = mb.emit_prim(r1, P::BitXor, &[xor_bnot_inner, km1], fsgn.clone(), sp)?;

    // Shift combining: Shr nonneg (ushr), Shr signed (sshr), total==0, Shl proven fit.
    let (_, shr_u1) = mb.emit_prim(r1, P::Shr, &[x, k1], fpos.clone(), sp)?;
    let (_, shr_u2) = mb.emit_prim(r1, P::Shr, &[shr_u1, k1], fpos.clone(), sp)?;
    let (_, shr_s1) = mb.emit_prim(r1, P::Shr, &[z, k1], fsgn.clone(), sp)?;
    let (_, shr_s2) = mb.emit_prim(r1, P::Shr, &[shr_s1, k1], fsgn.clone(), sp)?;
    let (_, shr_0a) = mb.emit_prim(r1, P::Shr, &[x, k0], fpos.clone(), sp)?;
    let (_, shr_0b) = mb.emit_prim(r1, P::Shr, &[shr_0a, k0], fpos.clone(), sp)?;
    let (_, shl_1) = mb.emit_prim(r1, P::Shl, &[x, k1], fact_iv(0, 64), sp)?;
    let (_, shl_2) = mb.emit_prim(r1, P::Shl, &[shl_1, k2], fact_iv(0, 256), sp)?;

    // Arith identities: (x + y) - y, (x + y) - x, (x - y) + y, y + (x - y), (-z) + y, -(0 - z).
    let (_, xy_add) = mb.emit_prim(r1, P::Add, &[x, y], fact_iv(0, 32), sp)?;
    let (_, sub_c1) = mb.emit_prim(r1, P::Sub, &[xy_add, y], fpos.clone(), sp)?;
    let (_, sub_c2) = mb.emit_prim(r1, P::Sub, &[xy_add, x], fpos.clone(), sp)?;
    let (_, xy_sub) = mb.emit_prim(r1, P::Sub, &[x, y], fact_iv(-16, 16), sp)?;
    let (_, add_c1) = mb.emit_prim(r1, P::Add, &[y, xy_sub], fpos.clone(), sp)?;
    let (_, neg_add) = mb.emit_prim(r1, P::Add, &[neg_z, y], fsgn.clone(), sp)?;
    let (_, sub0_z) = mb.emit_prim(r1, P::Sub, &[k0, z], fsgn.clone(), sp)?;
    let (_, neg_sub0) = mb.emit_prim(r1, P::Neg, &[sub0_z], fsgn.clone(), sp)?;

    let terms = [
        d_m1, d_3, m_3, abs_z, neg_neg_z, x_xor_m1, m1_xor_x, xor_c1, xor_c2, abs_and, abs_or,
        elide_m, elide_m2, or_m1, and_0, and_id, xor_bnot, shr_u2, shr_s2, shr_0b, shl_2, sub_c1,
        sub_c2, add_c1, neg_add, neg_sub0,
    ];
    let mut acc = terms[0];
    for &t in &terms[1..] {
        acc = mb.emit_prim(r1, P::Add, &[acc, t], fsgn.clone(), sp)?.1;
    }
    mb.set_region_results(r1, &[acc])?;

    // Function 2: `@cryptosafe` covering branchless Abs + const Div/Mod under cryptosafe.
    let f2_name = it.intern("cs_abs_div");
    let (f2, r2, ps2) = mb.begin_function(f2_name, &[ParamSpec::new(fsgn.clone())], true, sp)?;
    mb.record_cryptosafe(f2);
    let (_, k5) = mb.emit_const(r2, ConstVal::Int(Int::from(5i64)), fact_iv(5, 5), sp)?;
    let (_, k1_cs) = mb.emit_const(r2, ConstVal::Int(Int::from(1i64)), fact_iv(1, 1), sp)?;
    let (_, cs_abs) = mb.emit_prim(r2, P::Abs, &[ps2[0]], fact_iv(0, 1000), sp)?;
    let (_, cs_div) = mb.emit_prim(r2, P::Div, &[cs_abs, k5], fact_iv(0, 200), sp)?;
    let (_, cs_mod) = mb.emit_prim(r2, P::Mod, &[cs_abs, k5], fact_iv(0, 4), sp)?;
    let (_, cs_shr1) = mb.emit_prim(r2, P::Shr, &[cs_abs, k1_cs], fact_iv(0, 500), sp)?;
    let (_, cs_shr2) = mb.emit_prim(r2, P::Shr, &[cs_shr1, k1_cs], fact_iv(0, 250), sp)?;
    let (_, cs_s1) = mb.emit_prim(r2, P::Add, &[cs_abs, cs_div], fact_iv(0, 1200), sp)?;
    let (_, cs_s2) = mb.emit_prim(r2, P::Add, &[cs_s1, cs_mod], fact_iv(0, 1204), sp)?;
    let (_, cs_sum) = mb.emit_prim(r2, P::Add, &[cs_s2, cs_shr2], fact_iv(0, 1500), sp)?;
    mb.set_region_results(r2, &[cs_sum])?;

    let m = mb.finish();
    // Exercise ObjectModule (`AotConfig`) monomorphization alongside `JitModule` on all identities.
    let rc_plan_aot = plan_module_rc(&m)?;
    zed_codegen::emit_module_object(
        &m,
        &rc_plan_aot,
        None,
        None,
        &zed_codegen::AotConfig::default(),
    )?;
    let got1 = compile_and_run_i64(&m, atoms, f1_name, &[10, 6, -15])?;
    let expected1: i64 = [
        15,
        -5,
        1,
        15,
        -15,
        !10,
        !10,
        6,
        10,
        10,
        6,
        10,
        0,
        -1,
        0,
        -15,
        !(-15),
        10 >> 2,
        -15 >> 2,
        10,
        10 << 3,
        10,
        6,
        10,
        15 + 6,
        -15,
    ]
    .into_iter()
    .sum();
    assert_eq!(got1, expected1);

    let got2 = compile_and_run_i64(&m, atoms, f2_name, &[-27])?;
    assert_eq!(got2, 27 + 5 + 2 + (27 >> 2));
    Ok(())
}

#[test]
fn bv_peephole_div_zero_live_cmps_reassoc_and_aot_coverage() -> Res {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let fb = EdgeFact::typed(ZirType::Bool);
    let fpos = fact_iv(0, 15);
    let fmid = fact_iv(4, 7);
    let fsgn = fact_iv(-1000, 1000);
    let funion = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));

    // Function 1: live `x div 0` -> `#divByZero` (covers `emit_const_div_by_zero` on `Div`).
    let f_div0 = it.intern("div_zero");
    let (fd0, rd0, pd0) = mb.begin_function(f_div0, &[ParamSpec::new(fpos.clone())], true, sp)?;
    mb.set_entry(fd0);
    let (_, z0) = mb.emit_const(rd0, ConstVal::Int(Int::from(0i64)), fact_iv(0, 0), sp)?;
    let (_, r_div0) = mb.emit_prim(rd0, P::Div, &[pd0[0], z0], funion.clone(), sp)?;
    mb.set_region_results(rd0, &[r_div0])?;

    // Function 2: live `x mod -3` -> `#divByZero` (covers `Mod && d < 0` branch).
    let f_modneg = it.intern("mod_neg");
    let (_, rmn, pmn) = mb.begin_function(f_modneg, &[ParamSpec::new(fpos.clone())], true, sp)?;
    let (_, km3) = mb.emit_const(rmn, ConstVal::Int(Int::from(-3i64)), fact_iv(-3, -3), sp)?;
    let (_, r_modn) = mb.emit_prim(rmn, P::Mod, &[pmn[0], km3], funion, sp)?;
    mb.set_region_results(rmn, &[r_modn])?;

    // Function 3: live reflexive comparisons (all 6) + live static `(x & mask) ==/!= 0` (all arg orders & outcomes).
    let f_cmps = it.intern("live_cmps");
    let (_, rc, pc) = mb.begin_function(
        f_cmps,
        &[ParamSpec::new(fpos.clone()), ParamSpec::new(fmid.clone())],
        true,
        sp,
    )?;
    let (cx, cy) = (pc[0], pc[1]);
    let (_, cz) = mb.emit_const(rc, ConstVal::Int(Int::from(0i64)), fact_iv(0, 0), sp)?;
    let (_, c16) = mb.emit_const(rc, ConstVal::Int(Int::from(16i64)), fact_iv(16, 16), sp)?;
    let (_, c4) = mb.emit_const(rc, ConstVal::Int(Int::from(4i64)), fact_iv(4, 4), sp)?;
    let (_, c3) = mb.emit_const(rc, ConstVal::Int(Int::from(3i64)), fact_iv(3, 3), sp)?;
    let (_, c_eq) = mb.emit_prim(rc, P::Eq, &[cx, cx], fb.clone(), sp)?;
    let (_, c_le) = mb.emit_prim(rc, P::Le, &[cx, cx], fb.clone(), sp)?;
    let (_, c_ge) = mb.emit_prim(rc, P::Ge, &[cx, cx], fb.clone(), sp)?;
    let (_, c_ne) = mb.emit_prim(rc, P::Ne, &[cx, cx], fb.clone(), sp)?;
    let (_, c_lt) = mb.emit_prim(rc, P::Lt, &[cx, cx], fb.clone(), sp)?;
    let (_, c_gt) = mb.emit_prim(rc, P::Gt, &[cx, cx], fb.clone(), sp)?;
    let (_, xa16) = mb.emit_prim(rc, P::BitAnd, &[cx, c16], fpos.clone(), sp)?;
    let (_, a16x) = mb.emit_prim(rc, P::BitAnd, &[c16, cx], fpos.clone(), sp)?;
    let (_, ya4) = mb.emit_prim(rc, P::BitAnd, &[cy, c4], fmid.clone(), sp)?;
    let (_, xa3) = mb.emit_prim(rc, P::BitAnd, &[cx, c3], fpos.clone(), sp)?;
    let (_, s1) = mb.emit_prim(rc, P::Eq, &[xa16, cz], fb.clone(), sp)?;
    let (_, s2) = mb.emit_prim(rc, P::Eq, &[cz, a16x], fb.clone(), sp)?;
    let (_, s3) = mb.emit_prim(rc, P::Ne, &[ya4, cz], fb.clone(), sp)?;
    let (_, s4) = mb.emit_prim(rc, P::Eq, &[xa3, cz], fb.clone(), sp)?;
    let mut bacc = c_eq;
    for b_v in [c_le, c_ge, s1, s2, s3] {
        bacc = mb.emit_prim(rc, P::And, &[bacc, b_v], fb.clone(), sp)?.1;
    }
    let (_, any_f) = mb.emit_prim(rc, P::Or, &[c_ne, c_lt], fb.clone(), sp)?;
    let (_, any_f2) = mb.emit_prim(rc, P::Or, &[any_f, c_gt], fb.clone(), sp)?;
    let (_, not_f) = mb.emit_prim(rc, P::Not, &[any_f2], fb.clone(), sp)?;
    let (_, bres) = mb.emit_prim(rc, P::And, &[bacc, not_f], fb.clone(), sp)?;
    let (_, bres2) = mb.emit_prim(rc, P::Or, &[bres, s4], fb, sp)?;
    mb.set_region_results(rc, &[bres2])?;

    // Function 4: live non-trivial bit reassoc (c2 on left & c1 on left), bitmask elision (left mask),
    // and cryptosafe `Mod` + `BitAnd` non-elision.
    let f_re = it.intern("bit_reassoc_left");
    let (_, r4, p4) = mb.begin_function(
        f_re,
        &[ParamSpec::new(fpos.clone()), ParamSpec::new(fsgn.clone())],
        true,
        sp,
    )?;
    let (rx, rz) = (p4[0], p4[1]);
    let (_, k3) = mb.emit_const(r4, ConstVal::Int(Int::from(3i64)), fact_iv(3, 3), sp)?;
    let (_, k5) = mb.emit_const(r4, ConstVal::Int(Int::from(5i64)), fact_iv(5, 5), sp)?;
    let (_, k6) = mb.emit_const(r4, ConstVal::Int(Int::from(6i64)), fact_iv(6, 6), sp)?;
    let (_, k255) = mb.emit_const(r4, ConstVal::Int(Int::from(255i64)), fact_iv(255, 255), sp)?;
    let (_, a_in) = mb.emit_prim(r4, P::BitAnd, &[k5, rz], fsgn.clone(), sp)?;
    let (_, a_out) = mb.emit_prim(r4, P::BitAnd, &[k3, a_in], fsgn.clone(), sp)?;
    let (_, o_in) = mb.emit_prim(r4, P::BitOr, &[k5, rz], fsgn.clone(), sp)?;
    let (_, o_out) = mb.emit_prim(r4, P::BitOr, &[k6, o_in], fsgn.clone(), sp)?;
    let (_, x_in) = mb.emit_prim(r4, P::BitXor, &[k5, rz], fsgn.clone(), sp)?;
    let (_, x_out) = mb.emit_prim(r4, P::BitXor, &[k6, x_in], fsgn.clone(), sp)?;
    let (_, mask_l) = mb.emit_prim(r4, P::BitAnd, &[k255, rx], fpos.clone(), sp)?;
    let (_, s1) = mb.emit_prim(r4, P::Add, &[a_out, o_out], fsgn.clone(), sp)?;
    let (_, s2) = mb.emit_prim(r4, P::Add, &[s1, x_out], fsgn.clone(), sp)?;
    let (_, s3) = mb.emit_prim(r4, P::Add, &[s2, mask_l], fsgn.clone(), sp)?;
    mb.set_region_results(r4, &[s3])?;

    // Function 5: BitNot involution/complements, `i64::MIN..=0` unboxed overflow fallbacks
    // (`d == -1`, `Neg`, `Abs`, `Shl`, `Add`/`Sub`), bit reassoc (`BitOr 0`, `BitXor -1`), shift misses.
    let f_ext = it.intern("bitnot_and_fallbacks");
    let fi_unb = EdgeFact::typed(ZirType::Int);
    let f_min = fact_iv(i64::MIN, 0);
    let (_, r5, p5) = mb.begin_function(
        f_ext,
        &[
            ParamSpec::new(fpos.clone()),
            ParamSpec::new(fsgn.clone()),
            ParamSpec::new(f_min),
        ],
        true,
        sp,
    )?;
    let (bx, bz, bu) = (p5[0], p5[1], p5[2]);
    let (_, km1_5) = mb.emit_const(r5, ConstVal::Int(Int::from(-1i64)), fact_iv(-1, -1), sp)?;
    let (_, km6_5) = mb.emit_const(r5, ConstVal::Int(Int::from(-6i64)), fact_iv(-6, -6), sp)?;
    let (_, k0_5) = mb.emit_const(r5, ConstVal::Int(Int::from(0i64)), fact_iv(0, 0), sp)?;
    let (_, k1_5) = mb.emit_const(r5, ConstVal::Int(Int::from(1i64)), fact_iv(1, 1), sp)?;
    let (_, k2_5) = mb.emit_const(r5, ConstVal::Int(Int::from(2i64)), fact_iv(2, 2), sp)?;
    let (_, k5_5) = mb.emit_const(r5, ConstVal::Int(Int::from(5i64)), fact_iv(5, 5), sp)?;
    let (_, k40_5) = mb.emit_const(r5, ConstVal::Int(Int::from(40i64)), fact_iv(40, 40), sp)?;
    let (_, k30_5) = mb.emit_const(r5, ConstVal::Int(Int::from(30i64)), fact_iv(30, 30), sp)?;
    // BitNot: bare `~x`, involution `~~x`, `~(x ^ -1)`, `~(-1 ^ x)`, `x & ~x`, `x | ~x`, `x ^ ~x`.
    let (_, bn1) = mb.emit_prim(r5, P::BitNot, &[bx], fsgn.clone(), sp)?;
    let (_, bn2) = mb.emit_prim(r5, P::BitNot, &[bn1], fpos.clone(), sp)?;
    let (_, xr_m1) = mb.emit_prim(r5, P::BitXor, &[bx, km1_5], fsgn.clone(), sp)?;
    let (_, bn_xr) = mb.emit_prim(r5, P::BitNot, &[xr_m1], fpos.clone(), sp)?;
    let (_, xl_m1) = mb.emit_prim(r5, P::BitXor, &[km1_5, bx], fsgn.clone(), sp)?;
    let (_, bn_xl) = mb.emit_prim(r5, P::BitNot, &[xl_m1], fpos.clone(), sp)?;
    let (_, and_bn) = mb.emit_prim(r5, P::BitAnd, &[bx, bn1], fpos.clone(), sp)?;
    let (_, or_bn) = mb.emit_prim(r5, P::BitOr, &[bn1, bx], fsgn.clone(), sp)?;
    let (_, xor_bn) = mb.emit_prim(r5, P::BitXor, &[bx, bn1], fsgn.clone(), sp)?;
    // Bit reassoc hits & misses: `(z | 0) | 0`, `(z ^ 5) ^ -6` -> bnot, `iop != op`, no inner const.
    let (_, z_or0a) = mb.emit_prim(r5, P::BitOr, &[bz, k0_5], fsgn.clone(), sp)?;
    let (_, z_or0b) = mb.emit_prim(r5, P::BitOr, &[z_or0a, k0_5], fsgn.clone(), sp)?;
    let (_, z_x5) = mb.emit_prim(r5, P::BitXor, &[bz, k5_5], fsgn.clone(), sp)?;
    let (_, z_xm1) = mb.emit_prim(r5, P::BitXor, &[z_x5, km6_5], fsgn.clone(), sp)?;
    let (_, z_x0) = mb.emit_prim(r5, P::BitXor, &[z_x5, k5_5], fsgn.clone(), sp)?;
    let (_, or_1) = mb.emit_prim(r5, P::BitOr, &[bz, k1_5], fsgn.clone(), sp)?;
    let (_, miss_iop) = mb.emit_prim(r5, P::BitAnd, &[or_1, k2_5], fsgn.clone(), sp)?;
    let (_, xy_and) = mb.emit_prim(r5, P::BitAnd, &[bx, bz], fsgn.clone(), sp)?;
    let (_, miss_noc) = mb.emit_prim(r5, P::BitAnd, &[xy_and, k2_5], fsgn.clone(), sp)?;
    // Shift combine misses (`iop != op`, `combine_shift_amounts == None`).
    let (_, shl_1) = mb.emit_prim(r5, P::Shl, &[bx, k1_5], fact_iv(0, 64), sp)?;
    let (_, sh_miss1) = mb.emit_prim(r5, P::Shr, &[shl_1, k1_5], fpos.clone(), sp)?;
    let (_, shr_40) = mb.emit_prim(r5, P::Shr, &[bz, k40_5], fsgn.clone(), sp)?;
    let (_, sh_miss2) = mb.emit_prim(r5, P::Shr, &[shr_40, k30_5], fsgn.clone(), sp)?;
    // Arith misses + unboxed `i64::MIN..=0` overflow fallbacks (`Div(-1)`, `Neg`, `Abs`, `Shl`).
    let (_, add_xz) = mb.emit_prim(r5, P::Add, &[bx, bz], fsgn.clone(), sp)?;
    let (_, sub_miss1) = mb.emit_prim(r5, P::Sub, &[add_xz, k5_5], fsgn.clone(), sp)?;
    let (_, sub_miss2) = mb.emit_prim(r5, P::Sub, &[bx, bz], fsgn.clone(), sp)?;
    let (_, u_div_m1) = mb.emit_prim(r5, P::Div, &[bu, km1_5], fi_unb.clone(), sp)?;
    let (_, u_neg) = mb.emit_prim(r5, P::Neg, &[bu], fi_unb.clone(), sp)?;
    let (_, u_abs) = mb.emit_prim(r5, P::Abs, &[bu], fi_unb.clone(), sp)?;
    let (_, u_shl1) = mb.emit_prim(r5, P::Shl, &[bu, k1_5], fi_unb.clone(), sp)?;
    let (_, u_shl2) = mb.emit_prim(r5, P::Shl, &[u_shl1, k2_5], fi_unb.clone(), sp)?;
    let (_, u_add_neg) = mb.emit_prim(r5, P::Add, &[u_neg, bx], fi_unb.clone(), sp)?;
    // Static bitand-zero cmp misses: non-Eq/Ne op (`Lt`) and non-Prim LHS (`Eq(bx, 0)`).
    let (_, _cmp_lt) = mb.emit_prim(
        r5,
        P::Lt,
        &[xy_and, k0_5],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, _cmp_param) =
        mb.emit_prim(r5, P::Eq, &[bx, k0_5], EdgeFact::typed(ZirType::Bool), sp)?;

    let mut acc5 = bn2;
    for t in [
        bn_xr, bn_xl, and_bn, or_bn, xor_bn, z_or0b, z_xm1, miss_iop, miss_noc, z_x0, sh_miss1,
        sh_miss2, sub_miss1, sub_miss2, u_div_m1, u_neg, u_abs, u_shl2, u_add_neg,
    ] {
        acc5 = mb.emit_prim(r5, P::Add, &[acc5, t], fi_unb.clone(), sp)?.1;
    }
    mb.set_region_results(r5, &[acc5])?;

    // Function 6: `@cryptosafe` static-bitand-zero skip (`is_cs(fl) == true`) + `BitAnd` skip.
    let f_cs2 = it.intern("cs_bitand_cmp");
    let (fcs, r6, p6) = mb.begin_function(f_cs2, &[ParamSpec::new(fpos)], true, sp)?;
    mb.record_cryptosafe(fcs);
    let (_, k0_6) = mb.emit_const(r6, ConstVal::Int(Int::from(0i64)), fact_iv(0, 0), sp)?;
    let (_, k16_6) = mb.emit_const(r6, ConstVal::Int(Int::from(16i64)), fact_iv(16, 16), sp)?;
    let (_, cs_and) = mb.emit_prim(r6, P::BitAnd, &[p6[0], k16_6], fsgn, sp)?;
    let (_, cs_eq) = mb.emit_prim(
        r6,
        P::Eq,
        &[cs_and, k0_6],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(r6, &[cs_eq])?;

    let m = mb.finish();
    let rc_plan = plan_module_rc(&m)?;
    // Exercise both ObjectModule (`AotConfig`) and `JitModule` monomorphizations.
    zed_codegen::emit_module_object(&m, &rc_plan, None, None, &zed_codegen::AotConfig::default())?;
    let jit = JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a10 = OwnedWord::int(10);
    let a6 = OwnedWord::int(6);
    let am6 = OwnedWord::int(-6);
    let am9 = OwnedWord::int(-9);
    let o_d0 = jit.call_by_name_owned(f_div0, &mut ctx, &[&a10])?;
    assert_eq!(o_d0.as_atom(), Some(atoms.div_by_zero));
    let o_mn = jit.call_by_name_owned(f_modneg, &mut ctx, &[&a10])?;
    assert_eq!(o_mn.as_atom(), Some(atoms.div_by_zero));
    let o_c = jit.call_by_name_owned(f_cmps, &mut ctx, &[&a10, &a6])?;
    assert_eq!(o_c.as_bool(), Some(true));
    let o_r = jit.call_by_name_owned(f_re, &mut ctx, &[&a10, &am9])?;
    assert_eq!(
        o_r.as_int(),
        Some((-9 & 5 & 3) + (-9 | 5 | 6) + (-9 ^ 5 ^ 6) + 10)
    );
    let o_e = jit.call_by_name_owned(f_ext, &mut ctx, &[&a10, &am9, &am6])?;
    assert!(o_e.as_int().is_some());
    let o_cs = jit.call_by_name_owned(f_cs2, &mut ctx, &[&a10])?;
    assert_eq!(o_cs.as_bool(), Some(true));
    for w in [a10, a6, am6, am9, o_d0, o_mn, o_c, o_r, o_e, o_cs] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
