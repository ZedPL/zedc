//! Wave 34 regression and coverage tests for `chain.rs` and `theta_builder.rs`.

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{ConstVal, ModuleBuilder, NodeKind, PrimOp, RegionKind, validate_module};

use super::super::fuse_string_builders_validated;
use super::{Res, f_bool, f_bytes, f_int, f_str, p, sp};

#[test]
fn bytes_concat_preserves_bytes_make_used_in_else_handle() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_int()), p(f_int()), p(f_int())];
    let (fid, root, pv) = b.begin_function(interner.intern("b_else"), &params, true, sp())?;
    b.set_entry(fid);
    let (mk0_nid, b0) = b.emit_prim(root, PrimOp::BytesMake, &[pv[0], pv[1]], f_bytes(), sp())?;
    let (_, b1) = b.emit_prim(root, PrimOp::BytesMake, &[pv[2]], f_bytes(), sp())?;
    let (_, cat) = b.emit_prim(root, PrimOp::BytesConcat, &[b0, b1], f_bytes(), sp())?;
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, got) = b.emit_prim(eh_body, PrimOp::BytesGet, &[b0, zero], f_int(), sp())?;
    b.set_region_results(eh_body, &[got])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    let (_, fb) = b.emit_const(eh_def, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    b.set_region_results(eh_def, &[fb])?;
    let (_, eh_out) =
        b.emit_else_handle(root, eh_body, &[], Some(eh_def), &[], &[f_int()], sp())?;
    let (_, clen) = b.emit_prim(root, PrimOp::BytesLen, &[cat], f_int(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[eh_out[0], clen], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.bytes_chains_fused, 0);
    assert!(matches!(
        m.nodes.get(mk0_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::BytesMake))
    ));
    validate_module(&m)?;
    Ok(())
}

#[test]
fn str_concat_preserves_intermediate_used_in_else_handle() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_str()), p(f_str()), p(f_str())];
    let (fid, root, pv) = b.begin_function(interner.intern("s_else"), &params, true, sp())?;
    b.set_entry(fid);
    let (ab_nid, ab) = b.emit_prim(root, PrimOp::Add, &[pv[0], pv[1]], f_str(), sp())?;
    let (_, abc) = b.emit_prim(root, PrimOp::Add, &[ab, pv[2]], f_str(), sp())?;
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ab_len) = b.emit_prim(eh_body, PrimOp::StrLen, &[ab], f_int(), sp())?;
    b.set_region_results(eh_body, &[ab_len])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    let (_, fb) = b.emit_const(eh_def, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(eh_def, &[fb])?;
    let (_, eh_out) =
        b.emit_else_handle(root, eh_body, &[], Some(eh_def), &[], &[f_int()], sp())?;
    let (_, abc_len) = b.emit_prim(root, PrimOp::StrLen, &[abc], f_int(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[eh_out[0], abc_len], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.str_chains_fused, 0);
    assert!(matches!(
        m.nodes.get(ab_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Add))
    ));
    validate_module(&m)?;
    Ok(())
}

#[test]
fn theta_builder_skips_str_read_inside_else_handle() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("th_eh"), &[p(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, init_i) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, init_s) = b.emit_const(root, ConstVal::Str("ab".into()), f_str(), sp())?;
    let (_, init_a) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, chunk) = b.emit_const(root, ConstVal::Str("z".into()), f_str(), sp())?;
    let (body, bp) =
        b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str()), p(f_int())])?;
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, slen) = b.emit_prim(eh_body, PrimOp::StrLen, &[bp[1]], f_int(), sp())?;
    b.set_region_results(eh_body, &[slen])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    let (_, fb) = b.emit_const(eh_def, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    b.set_region_results(eh_def, &[fb])?;
    let (_, eh_out) =
        b.emit_else_handle(body, eh_body, &[], Some(eh_def), &[], &[f_int()], sp())?;
    let (_, s_next) = b.emit_prim(body, PrimOp::Add, &[bp[1], chunk], f_str(), sp())?;
    let (_, a_next) = b.emit_prim(body, PrimOp::Add, &[bp[2], eh_out[0]], f_int(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, pv[0]], f_bool(), sp())?;
    b.set_region_results(body, &[cont, i_next, s_next, a_next])?;
    let (_, tout) = b.emit_theta(
        root,
        body,
        &[init_i, init_s, init_a],
        &[f_int(), f_str(), f_int()],
        sp(),
    )?;
    b.set_region_results(root, &[tout[2]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert_eq!(
        fuse_string_builders_validated(&mut m).theta_builders_fused,
        0
    );
    validate_module(&m)?;
    Ok(())
}

#[test]
fn theta_builder_skips_when_tracked_str_returned_in_extra_slot() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("th_dup"), &[p(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, init_i) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, init_s) = b.emit_const(root, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, chunk) = b.emit_const(root, ConstVal::Str("x".into()), f_str(), sp())?;
    let (body, bp) =
        b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str()), p(f_str())])?;
    let (_, s_next) = b.emit_prim(body, PrimOp::Add, &[bp[1], chunk], f_str(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, pv[0]], f_bool(), sp())?;
    b.set_region_results(body, &[cont, i_next, s_next, bp[1]])?;
    let (_, tout) = b.emit_theta(
        root,
        body,
        &[init_i, init_s, init_s],
        &[f_int(), f_str(), f_str()],
        sp(),
    )?;
    b.set_region_results(root, &[tout[2]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert_eq!(
        fuse_string_builders_validated(&mut m).theta_builders_fused,
        0
    );
    validate_module(&m)?;
    Ok(())
}

#[test]
fn theta_builder_empty_chunk_and_rejection_paths() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("th_cov"),
        &[p(f_int()), p(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, e_str) = b.emit_const(root, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, x_str) = b.emit_const(root, ConstVal::Str("x".into()), f_str(), sp())?;

    // 1. Direct Theta with Gamma branch appending "" + "x" (empty-chunk elision).
    let (b1, p1) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (g1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s1a) = b.emit_prim(g1a, PrimOp::Add, &[p1[1], e_str], f_str(), sp())?;
    let (_, s1b) = b.emit_prim(g1a, PrimOp::Add, &[s1a, x_str], f_str(), sp())?;
    b.set_region_results(g1a, &[s1b])?;
    let (g1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1b, &[p1[1]])?;
    let (_, g1) = b.emit_gamma(b1, pv[1], &[], &[g1a, g1b], &[f_str()], sp())?;
    let (_, i1n) = b.emit_prim(b1, PrimOp::Add, &[p1[0], one], f_int(), sp())?;
    let (_, c1) = b.emit_prim(b1, PrimOp::Lt, &[i1n, pv[0]], f_bool(), sp())?;
    b.set_region_results(b1, &[c1, i1n, g1[0]])?;
    let (_, t1) = b.emit_theta(root, b1, &[i0, e_str], &[f_int(), f_str()], sp())?;

    // 2. Theta with Gamma branch containing ElseHandle returning p2[1].
    let (b2, p2) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (g2a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2a, &[x_str])?;
    let (g2b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ehb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(ehb, &[p2[1]])?;
    let (ehd, _) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    b.set_region_results(ehd, &[x_str])?;
    let (_, eho) = b.emit_else_handle(g2b, ehb, &[], Some(ehd), &[], &[f_str()], sp())?;
    b.set_region_results(g2b, &[eho[0]])?;
    let (_, _) = b.emit_gamma(b2, pv[1], &[], &[g2a, g2b], &[f_str()], sp())?;
    let (_, s2n) = b.emit_prim(b2, PrimOp::Add, &[p2[1], x_str], f_str(), sp())?;
    let (_, i2n) = b.emit_prim(b2, PrimOp::Add, &[p2[0], one], f_int(), sp())?;
    let (_, c2) = b.emit_prim(b2, PrimOp::Lt, &[i2n, pv[0]], f_bool(), sp())?;
    b.set_region_results(b2, &[c2, i2n, s2n])?;
    let (_, t2) = b.emit_theta(root, b2, &[i0, x_str], &[f_int(), f_str()], sp())?;

    // 3. Theta with Gamma where only one branch returns tracked (mismatched branch rejection).
    let (b3, p3) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (g3a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g3a, &[p3[1]])?;
    let (g3b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g3b, &[x_str])?;
    let (_, _) = b.emit_gamma(b3, pv[1], &[], &[g3a, g3b], &[f_str()], sp())?;
    let (_, s3n) = b.emit_prim(b3, PrimOp::Add, &[p3[1], x_str], f_str(), sp())?;
    let (_, i3n) = b.emit_prim(b3, PrimOp::Add, &[p3[0], one], f_int(), sp())?;
    let (_, c3) = b.emit_prim(b3, PrimOp::Lt, &[i3n, pv[0]], f_bool(), sp())?;
    b.set_region_results(b3, &[c3, i3n, s3n])?;
    let (_, t3) = b.emit_theta(root, b3, &[i0, x_str], &[f_int(), f_str()], sp())?;

    // 4. Theta with Gamma taking tracked as direct input (uses_tracked rejection).
    let (b4, p4) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (g4a, _) = b.create_region(RegionKind::GammaBranch, &[p(f_str())])?;
    b.set_region_results(g4a, &[x_str])?;
    let (g4b, _) = b.create_region(RegionKind::GammaBranch, &[p(f_str())])?;
    b.set_region_results(g4b, &[x_str])?;
    let (_, _) = b.emit_gamma(b4, pv[1], &[p4[1]], &[g4a, g4b], &[f_str()], sp())?;
    let (_, s4n) = b.emit_prim(b4, PrimOp::Add, &[p4[1], x_str], f_str(), sp())?;
    let (_, i4n) = b.emit_prim(b4, PrimOp::Add, &[p4[0], one], f_int(), sp())?;
    let (_, c4) = b.emit_prim(b4, PrimOp::Lt, &[i4n, pv[0]], f_bool(), sp())?;
    b.set_region_results(b4, &[c4, i4n, s4n])?;
    let (_, t4) = b.emit_theta(root, b4, &[i0, x_str], &[f_int(), f_str()], sp())?;

    // 5. 3-branch Gamma in root (brs.len() != 2 rejection).
    let (g5a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g5a, &[x_str])?;
    let (g5b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g5b, &[e_str])?;
    let (g5c, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g5c, &[x_str])?;
    let (_, g5) = b.emit_gamma(root, pv[0], &[], &[g5a, g5b, g5c], &[f_str()], sp())?;

    // 6. Guarded Gamma where false branch returns different string (f_res[idx] != init_str).
    let (g6f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g6f, &[x_str])?;
    let (g6t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (b6, p6) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (_, s6n) = b.emit_prim(b6, PrimOp::Add, &[p6[1], x_str], f_str(), sp())?;
    let (_, i6n) = b.emit_prim(b6, PrimOp::Add, &[p6[0], one], f_int(), sp())?;
    let (_, c6) = b.emit_prim(b6, PrimOp::Lt, &[i6n, pv[0]], f_bool(), sp())?;
    b.set_region_results(b6, &[c6, i6n, s6n])?;
    let (_, t6) = b.emit_theta(g6t, b6, &[i0, e_str], &[f_int(), f_str()], sp())?;
    b.set_region_results(g6t, &[t6[1]])?;
    let (_, g6) = b.emit_gamma(root, pv[1], &[], &[g6f, g6t], &[f_str()], sp())?;

    let (_, c12) = b.emit_prim(root, PrimOp::Add, &[t1[1], t2[1]], f_str(), sp())?;
    let (_, c34) = b.emit_prim(root, PrimOp::Add, &[t3[1], t4[1]], f_str(), sp())?;
    let (_, c56) = b.emit_prim(root, PrimOp::Add, &[g5[0], g6[0]], f_str(), sp())?;
    let (_, c14) = b.emit_prim(root, PrimOp::Add, &[c12, c34], f_str(), sp())?;
    let (_, out) = b.emit_prim(root, PrimOp::Add, &[c14, c56], f_str(), sp())?;
    b.set_region_results(root, &[out])?;
    let mut m = b.finish();
    validate_module(&m)?;
    assert_eq!(
        fuse_string_builders_validated(&mut m).theta_builders_fused,
        2
    );
    validate_module(&m)?;
    Ok(())
}
