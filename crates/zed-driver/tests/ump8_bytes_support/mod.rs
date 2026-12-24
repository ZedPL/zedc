//! Shared ZIR builders, kernel oracle, and temp-dir helper for `feat_ump8_bytes_primops_pmu`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Prim, Term, TermArena, TermId, Value, eval};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, ZirType,
};

const SP: Span = Span::synthetic();

pub struct TempDirGuard(pub PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_ump8_bytes_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(Int::from(v)),
        EdgeFact::typed(ZirType::Int),
        SP,
    )?
    .1)
}

fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, ins, EdgeFact::typed(ty), SP)?.1)
}

pub fn build_parity_zir_module() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b.begin_function(f_main, &[], true, SP)?;
    b.set_entry(fid);
    let (c32, c_aa, c_u32) = (
        ci(&mut b, r, 32)?,
        ci(&mut b, r, 0xAA)?,
        ci(&mut b, r, 0x1122_3344)?,
    );
    let (c_u64, c0, c1) = (
        ci(&mut b, r, 0x0102_0304_0506_0708)?,
        ci(&mut b, r, 0)?,
        ci(&mut b, r, 1)?,
    );
    let (c2, c4, c5) = (ci(&mut b, r, 2)?, ci(&mut b, r, 4)?, ci(&mut b, r, 5)?);
    let (c_55, c_999) = (ci(&mut b, r, 0x55)?, ci(&mut b, r, 999)?);

    let b0 = pr(&mut b, r, PrimOp::BytesWithCap, &[c32], ZirType::Bytes)?;
    let b1 = pr(&mut b, r, PrimOp::BytesPush, &[b0, c_aa], ZirType::Bytes)?;
    let b2 = pr(
        &mut b,
        r,
        PrimOp::BytesPushU32Le,
        &[b1, c_u32],
        ZirType::Bytes,
    )?;
    let b3 = pr(
        &mut b,
        r,
        PrimOp::BytesPushU64Le,
        &[b2, c_u64],
        ZirType::Bytes,
    )?;
    let b4 = pr(
        &mut b,
        r,
        PrimOp::BytesSetAt,
        &[b3, c0, c_55],
        ZirType::Bytes,
    )?;
    let b5 = pr(
        &mut b,
        r,
        PrimOp::BytesShiftRange,
        &[b4, c1, c2, c4],
        ZirType::Bytes,
    )?;
    let b6 = pr(
        &mut b,
        r,
        PrimOp::BytesAppendSlice,
        &[b5, b5, c0, c4],
        ZirType::Bytes,
    )?;
    let s1 = pr(&mut b, r, PrimOp::BytesPush, &[b6, c1], ZirType::Bytes)?;
    let s2 = pr(&mut b, r, PrimOp::BytesPush, &[b6, c2], ZirType::Bytes)?;
    let l1 = pr(&mut b, r, PrimOp::BytesLen, &[s1], ZirType::Int)?;
    let l2 = pr(&mut b, r, PrimOp::BytesLen, &[s2], ZirType::Int)?;
    let len_sum = pr(&mut b, r, PrimOp::Add, &[l1, l2], ZirType::Int)?;
    let g32 = pr(&mut b, r, PrimOp::BytesGetU32Le, &[b6, c2], ZirType::Int)?;
    let g64 = pr(&mut b, r, PrimOp::BytesGetU64Le, &[b6, c5], ZirType::Int)?;
    let oob = pr(
        &mut b,
        r,
        PrimOp::BytesGetU32Le,
        &[b6, c_999],
        ZirType::Unknown,
    )?;
    let is_oob = pr(&mut b, r, PrimOp::IsAnyAtom, &[oob], ZirType::Bool)?;
    let (fb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let f0 = ci(&mut b, fb, 0)?;
    b.set_region_results(fb, &[f0])?;
    let (tb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let t7 = ci(&mut b, tb, 7)?;
    b.set_region_results(tb, &[t7])?;
    let bonus = b
        .emit_gamma(
            r,
            is_oob,
            &[],
            &[fb, tb],
            &[EdgeFact::typed(ZirType::Int)],
            SP,
        )?
        .1[0];
    let s_a = pr(&mut b, r, PrimOp::Add, &[len_sum, g32], ZirType::Int)?;
    let s_b = pr(&mut b, r, PrimOp::Add, &[s_a, g64], ZirType::Int)?;
    let total = pr(&mut b, r, PrimOp::Add, &[s_b, bonus], ZirType::Int)?;
    b.set_region_results(r, &[total])?;
    Ok((b.finish(), it))
}

pub fn eval_parity_in_kernel() -> Result<i64, Box<dyn Error>> {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let mut env = BTreeMap::new();
    let mut a = TermArena::default();
    let p = |arena: &mut TermArena, prim: Prim, args: Vec<TermId>| {
        arena.alloc(Term::Prim { prim, args })
    };
    let i = |arena: &mut TermArena, v: i64| arena.alloc(Term::Lit(Value::Int(Int::from(v))));
    let (c0, c1, c2, c4, c5) = (
        i(&mut a, 0),
        i(&mut a, 1),
        i(&mut a, 2),
        i(&mut a, 4),
        i(&mut a, 5),
    );
    let (c32, caa, c55, c999) = (
        i(&mut a, 32),
        i(&mut a, 0xAA),
        i(&mut a, 0x55),
        i(&mut a, 999),
    );
    let (cu32, cu64) = (i(&mut a, 0x1122_3344), i(&mut a, 0x0102_0304_0506_0708));
    let b0 = p(&mut a, Prim::BytesWithCap, vec![c32]);
    let b1 = p(&mut a, Prim::BytesPush, vec![b0, caa]);
    let b2 = p(&mut a, Prim::BytesPushU32Le, vec![b1, cu32]);
    let b3 = p(&mut a, Prim::BytesPushU64Le, vec![b2, cu64]);
    let b4 = p(&mut a, Prim::BytesSetAt, vec![b3, c0, c55]);
    let b5 = p(&mut a, Prim::BytesShiftRange, vec![b4, c1, c2, c4]);
    let b6 = p(&mut a, Prim::BytesAppendSlice, vec![b5, b5, c0, c4]);
    let v_b6 = {
        let v = eval(&a, b6, &mut env, atoms)?;
        a.alloc(Term::Lit(v))
    };
    let q_s1 = p(&mut a, Prim::BytesPush, vec![v_b6, c1]);
    let t_s1 = {
        let v = eval(&a, q_s1, &mut env, atoms)?;
        a.alloc(Term::Lit(v))
    };
    let q_s2 = p(&mut a, Prim::BytesPush, vec![v_b6, c2]);
    let t_s2 = {
        let v = eval(&a, q_s2, &mut env, atoms)?;
        a.alloc(Term::Lit(v))
    };
    let q_l1 = p(&mut a, Prim::BytesLen, vec![t_s1]);
    let q_l2 = p(&mut a, Prim::BytesLen, vec![t_s2]);
    let q_g32 = p(&mut a, Prim::BytesGetU32Le, vec![v_b6, c2]);
    let q_g64 = p(&mut a, Prim::BytesGetU64Le, vec![v_b6, c5]);
    let q_oob = p(&mut a, Prim::BytesGetU32Le, vec![v_b6, c999]);
    let l1 = eval(&a, q_l1, &mut env, atoms)?;
    let l2 = eval(&a, q_l2, &mut env, atoms)?;
    let g32 = eval(&a, q_g32, &mut env, atoms)?;
    let g64 = eval(&a, q_g64, &mut env, atoms)?;
    let oob = eval(&a, q_oob, &mut env, atoms)?;
    let bonus = i64::from(matches!(oob, Value::Atom { .. })) * 7;
    let as_i64 = |v: &Value| match v {
        Value::Int(n) => n.to_i64().ok_or_else(|| "int overflow".to_owned()),
        other => Err(format!("expected int, got {other:?}")),
    };
    Ok(as_i64(&l1)? + as_i64(&l2)? + as_i64(&g32)? + as_i64(&g64)? + bonus)
}

pub fn build_push_loop_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_push = it.intern("amortized_push");
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        f_push,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let (c16, i0) = (ci(&mut b, r, 16)?, ci(&mut b, r, 0)?);
    let cap_buf = pr(&mut b, r, PrimOp::BytesWithCap, &[c16], ZirType::Bytes)?;
    let types = [
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bytes),
        EdgeFact::typed(ZirType::Int),
    ];
    let specs = [
        ParamSpec::new(types[0].clone()),
        ParamSpec::new(types[1].clone()),
        ParamSpec::new(types[2].clone()),
    ];
    let (tb, tps) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let c1 = ci(&mut b, tb, 1)?;
    let nb = pr(
        &mut b,
        tb,
        PrimOp::BytesPushU64Le,
        &[tps[1], tps[0]],
        ZirType::Bytes,
    )?;
    let ni = pr(&mut b, tb, PrimOp::Add, &[tps[0], c1], ZirType::Int)?;
    let cond = pr(&mut b, tb, PrimOp::Lt, &[ni, tps[2]], ZirType::Bool)?;
    b.set_region_results(tb, &[cond, ni, nb, tps[2]])?;
    let outs = b
        .emit_node(
            r,
            NodeKind::Theta { body: tb },
            &[i0, cap_buf, ps[0]],
            &types,
            SP,
        )?
        .1;
    let len = pr(&mut b, r, PrimOp::BytesLen, &[outs[1]], ZirType::Int)?;
    b.set_region_results(r, &[len])?;
    Ok((b.finish(), it))
}
