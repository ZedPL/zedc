//! Unit tests for `ssa_user_grammar` Buffa + Wolaz lowering (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::user_grammar_rt::{
    RtCharClass as C, RtEndian as E, RtGExpr as G, RtGrammarMode as M, RtGrammarProgram,
    RtGrammarRule, RtRepeatKind as R, RtRuleKind as K, RtScalarType as S, ZUG1_MAGIC,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType, plan_module_rc,
};

use crate::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel};

fn idx_u8<T: PartialEq>(v: &T, xs: &[T]) -> u8 {
    xs.iter().position(|x| x == v).unwrap_or(0) as u8
}
fn sc_tag(s: S) -> u8 {
    use S::*;
    idx_u8(
        &s,
        &[Int, U8, U16, U32, U64, I8, I16, I32, I64, F32, F64, Bool],
    )
}
fn p32s(o: &mut Vec<u8>, vs: &[u32]) {
    vs.iter()
        .for_each(|v| o.extend_from_slice(&v.to_le_bytes()));
}

fn encode_zug1(p: &RtGrammarProgram) -> Vec<u8> {
    let (mut o, u) = (Vec::from(ZUG1_MAGIC), u32::MAX);
    o.push(u8::from(matches!(p.mode, M::Binary)));
    p32s(
        &mut o,
        &[
            p.syntax_error_sym,
            p.pos_sym,
            p.expected_sym,
            p.none_sym,
            p.rules.len() as u32,
        ],
    );
    let rks = [K::StructPhrase, K::StructBinary, K::Token, K::Union];
    let ccs = [C::Alpha, C::Digit, C::Alnum, C::Space, C::Any];
    let rps = [R::Once, R::ZeroOrMore, R::OneOrMore, R::Optional];
    let ens = [E::None, E::Big, E::Little];
    for r in &p.rules {
        o.extend_from_slice(&(r.name.len() as u16).to_le_bytes());
        o.extend_from_slice(r.name.as_bytes());
        o.extend_from_slice(&[idx_u8(&r.kind, &rks), u8::from(r.is_lr)]);
        p32s(&mut o, &[r.root_expr]);
        o.extend_from_slice(&(r.field_syms.len() as u16).to_le_bytes());
        p32s(&mut o, &r.field_syms);
    }
    p32s(&mut o, &[p.exprs.len() as u32]);
    for e in &p.exprs {
        match e {
            G::BytesLit(b) => {
                o.push(1);
                o.extend_from_slice(&(b.len() as u16).to_le_bytes());
                o.extend_from_slice(b);
            }
            G::CharClass(c) => o.extend_from_slice(&[2, idx_u8(c, &ccs)]),
            G::Scalar(s) => o.extend_from_slice(&[3, sc_tag(*s)]),
            G::RuleRef(ri) => {
                o.push(4);
                p32s(&mut o, &[*ri]);
            }
            G::Seq { start, len } | G::Choice { start, len } => {
                o.push(5 + u8::from(matches!(e, G::Choice { .. })));
                p32s(&mut o, &[*start]);
                o.extend_from_slice(&len.to_le_bytes());
            }
            G::Item {
                capture_sym: c,
                primary: p,
                repeat: r,
                sep,
                endian: e,
                length_field_sym: lf,
                tagged_field_sym: tf,
                tags_start: ts,
                tags_len: tl,
            } => {
                o.push(7);
                p32s(&mut o, &[c.unwrap_or(u), *p]);
                o.push(idx_u8(r, &rps));
                p32s(&mut o, &[sep.unwrap_or(u)]);
                o.push(idx_u8(e, &ens));
                p32s(&mut o, &[lf.unwrap_or(u), tf.unwrap_or(u), *ts]);
                o.extend_from_slice(&tl.to_le_bytes());
            }
            G::BitField {
                capture_sym: c,
                scalar: s,
                bits: b,
                lsb,
            } => {
                o.push(8);
                p32s(&mut o, &[c.unwrap_or(u)]);
                o.extend_from_slice(&[sc_tag(*s), *b, u8::from(*lsb)]);
            }
            G::Literal(_) => {}
        }
    }
    p32s(&mut o, &[p.children.len() as u32]);
    p32s(&mut o, &p.children);
    p32s(&mut o, &[p.tags.len() as u32]);
    p.tags
        .iter()
        .for_each(|t| o.extend_from_slice(&t.to_le_bytes()));
    o
}
fn it0(cap: Option<u32>, primary: u32) -> G {
    it(cap, primary, E::None, (None, None, 0))
}
fn it(capture_sym: Option<u32>, primary: u32, endian: E, lt: (Option<u32>, Option<u32>, u16)) -> G {
    G::Item {
        capture_sym,
        primary,
        repeat: R::Once,
        sep: None,
        endian,
        length_field_sym: lt.0,
        tagged_field_sym: lt.1,
        tags_start: 0,
        tags_len: lt.2,
    }
}
fn rule(name: &str, kind: K, root_expr: u32, field_syms: Vec<u32>) -> RtGrammarRule {
    RtGrammarRule {
        name: name.into(),
        kind,
        is_lr: false,
        root_expr,
        field_syms,
    }
}
fn blob_of(
    i: &mut Interner,
    mode: M,
    rs: Vec<RtGrammarRule>,
    exs: Vec<G>,
    ct: (Vec<u32>, Vec<i64>),
) -> Vec<u8> {
    let (children, tags) = ct;
    let [se, po, ex, no] = ["syntaxError", "pos", "expected", "none"].map(|s| i.intern(s).0);
    encode_zug1(&RtGrammarProgram {
        mode,
        syntax_error_sym: se,
        pos_sym: po,
        expected_sym: ex,
        none_sym: no,
        rules: rs,
        exprs: exs,
        children,
        tags,
    })
}
fn scalar_blob(i: &mut Interner, specs: &[(u32, S, E)]) -> Vec<u8> {
    let (mut exprs, mut ch) = (Vec::new(), Vec::new());
    for (idx, &(sym, sc, end)) in specs.iter().enumerate() {
        exprs.push(G::Scalar(sc));
        exprs.push(it(Some(sym), (idx * 2) as u32, end, (None, None, 0)));
        ch.push((idx * 2 + 1) as u32);
    }
    let (root, len) = (exprs.len() as u32, specs.len() as u16);
    exprs.push(G::Seq { start: 0, len });
    let r = rule(
        "S",
        K::StructBinary,
        root,
        specs.iter().map(|s| s.0).collect(),
    );
    blob_of(i, M::Binary, vec![r], exprs, (ch, vec![]))
}
fn jit_of(i: &mut Interner, mb: ModuleBuilder, opt: bool, fuel: Option<FuncId>) -> JitModule {
    let m = mb.finish();
    let (rc, atoms) = (plan_module_rc(&m).expect("rc"), AtomTable::from_interner(i));
    let cfg = JitConfig {
        atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts: opt,
    };
    match fuel {
        Some(f) => {
            JitModule::compile_with_fuel(&m, &rc, cfg, &FuelLimits::new().with_limit(f, 999))
        }
        None => JitModule::compile(&m, &rc, cfg),
    }
    .expect("jit")
}
fn ec(mb: &mut ModuleBuilder, r: RegionId, cv: ConstVal) -> ValueId {
    ect(mb, r, cv, ZirType::Unknown)
}
fn ect(mb: &mut ModuleBuilder, r: RegionId, cv: ConstVal, ty: ZirType) -> ValueId {
    mb.emit_const(r, cv, EdgeFact::typed(ty), Span::synthetic())
        .expect("c")
        .1
}
fn reg(mb: &mut ModuleBuilder, n: usize) -> (RegionId, Vec<ValueId>) {
    let ps = vec![ParamSpec::new(EdgeFact::unknown()); n];
    mb.create_region(RegionKind::Function, &ps).expect("r")
}
fn fin(mb: &mut ModuleBuilder, i: &mut Interner, n: &str, r: RegionId, out: ValueId) -> FuncId {
    mb.set_region_results(r, &[out]).expect("res");
    mb.add_function(i.intern(n), r, true, Span::synthetic())
        .expect("fn")
}
fn emit_p(mb: &mut ModuleBuilder, r: RegionId, op: PrimOp, args: &[ValueId]) -> ValueId {
    mb.emit_prim(r, op, args, EdgeFact::unknown(), Span::synthetic())
        .expect("p")
        .1
}
fn add_gfn(mb: &mut ModuleBuilder, i: &mut Interner, n: &str, op: PrimOp, b: Vec<u8>) -> FuncId {
    let (r, ps) = reg(mb, 1);
    let bv = ec(mb, r, ConstVal::Bytes(b));
    let rv = ec(mb, r, ConstVal::Int(Int::from(0)));
    let ov = emit_p(mb, r, op, &[bv, rv, ps[0]]);
    fin(mb, i, n, r, ov)
}
fn run_ser_parse(
    ctx: &mut RtContext,
    i: &mut Interner,
    blob: Vec<u8>,
    fields: &[(u32, ZirType, ConstVal)],
    opt: bool,
) -> (OwnedWord, OwnedWord) {
    let (mut b, r_ser) = {
        let mut b = ModuleBuilder::new();
        let (r, _) = reg(&mut b, 0);
        (b, r)
    };
    let bv = ec(&mut b, r_ser, ConstVal::Bytes(blob.clone()));
    let rv = ec(&mut b, r_ser, ConstVal::Int(0.into()));
    let mut ri = Vec::with_capacity(fields.len() * 2);
    for (sym, ty, cv) in fields {
        ri.push(ec(&mut b, r_ser, ConstVal::Atom(SymId(*sym))));
        ri.push(ect(&mut b, r_ser, cv.clone(), ty.clone()));
    }
    let rec_v = emit_p(&mut b, r_ser, PrimOp::RecordMake, &ri);
    let sv = emit_p(&mut b, r_ser, PrimOp::GrammarSerialize, &[bv, rv, rec_v]);
    let fid_s = fin(&mut b, i, "ser", r_ser, sv);
    let fid_p = add_gfn(&mut b, i, "prs", PrimOp::GrammarParse, blob);
    let jit = jit_of(i, b, opt, (!opt).then_some(fid_p));
    let bs = jit.call_func_owned(fid_s, ctx, &[]).expect("ser");
    let pr = jit.call_func_owned(fid_p, ctx, &[&bs]).expect("prs");
    (bs, pr)
}
fn ic(s: u32, n: i64) -> (u32, ZirType, ConstVal) {
    (s, ZirType::Int, ConstVal::Int(Int::from(n)))
}
fn rel(ctx: &mut RtContext, ws: impl IntoIterator<Item = OwnedWord>) {
    ws.into_iter().for_each(|w| ctx.heap.release(w).expect("r"));
}

#[test]
fn small_bytes_reg_straddle_record_make_and_u64_guards() {
    let (mut ctx, mut i) = (RtContext::new(DEFAULT_STACK_LIMIT), Interner::new());
    let [a, b, c, d, z] = ["a", "b", "c", "d", "z"].map(|s| i.intern(s).0);
    let s1 = [
        (a, S::U8, E::None),
        (b, S::I16, E::Little),
        (c, S::U32, E::Big),
        (d, S::Bool, E::None),
    ];
    let b1 = scalar_blob(&mut i, &s1);
    let f1 = [
        ic(a, 7),
        ic(b, -1234),
        ic(c, 0x1234_5678),
        (d, ZirType::Bool, ConstVal::Bool(true)),
    ];
    let wk = [ic(z, 1), f1[1].clone(), f1[2].clone(), f1[3].clone()];
    for (fs, opt) in [
        (&f1[..], true),
        (&f1[..], false),
        (&f1[..3], true),
        (&wk[..], true),
    ] {
        let (x, y) = run_ser_parse(&mut ctx, &mut i, b1.clone(), fs, opt);
        rel(&mut ctx, [x, y]);
    }
    let b2 = scalar_blob(
        &mut i,
        &[
            (a, S::U16, E::Big),
            (b, S::I32, E::Little),
            (c, S::U64, E::Big),
        ],
    );
    let f2 = [ic(a, 0x5A4C), ic(b, -42), ic(c, 999_999)];
    for fs in [&f2[..], &[f2[0].clone(), f2[1].clone(), ic(c, -1)][..]] {
        let (x, y) = run_ser_parse(&mut ctx, &mut i, b2.clone(), fs, true);
        rel(&mut ctx, [x, y]);
    }
    let b3 = scalar_blob(&mut i, &[(a, S::F32, E::Big), (b, S::F64, E::Little)]);
    let fc = |s, v| (s, ZirType::F64, ConstVal::F64(CanonF64::new(v)));
    let r3 = run_ser_parse(&mut ctx, &mut i, b3, &[fc(a, 1.5), fc(b, 2.25)], true);
    rel(&mut ctx, [r3.0, r3.1]);
}

#[test]
fn bin_bits_widths_tagged_length_borrow_wolaz_and_text_rec() {
    let (mut ctx, mut i) = (RtContext::new(DEFAULT_STACK_LIMIT), Interner::new());
    let bf = |capture_sym, scalar, bits, lsb| G::BitField {
        capture_sym,
        scalar,
        bits,
        lsb,
    };
    let [b1, u6, u10, u7, u25, u15, i64f, u64f] =
        ["b1", "u6", "u10", "u7", "u25", "u15", "i64f", "u64f"].map(|s| i.intern(s).0);
    let r1 = rule(
        "B",
        K::StructBinary,
        12,
        vec![b1, u7, u6, u10, u25, u15, i64f, u64f],
    );
    let blob1 = blob_of(
        &mut i,
        M::Binary,
        vec![r1],
        vec![
            G::BytesLit(b"MAGIC_HDR_01".to_vec()),
            bf(Some(b1), S::Bool, 1, false),
            bf(Some(u7), S::I8, 7, false),
            bf(Some(u6), S::U16, 11, true),
            bf(Some(u10), S::I16, 13, true),
            G::BytesLit(b"!".to_vec()),
            bf(Some(u25), S::U32, 25, false),
            bf(Some(u15), S::U16, 15, false),
            G::BytesLit(b"@".to_vec()),
            bf(Some(i64f), S::I64, 64, false),
            G::BytesLit(b"#".to_vec()),
            bf(Some(u64f), S::U64, 64, false),
            G::Seq { start: 0, len: 12 },
        ],
        ((0..12).collect(), vec![]),
    );
    let f1 = [
        (b1, ZirType::Bool, ConstVal::Bool(true)),
        ic(u7, -17),
        ic(u6, 42),
        ic(u10, -513),
        ic(u25, 0x0102_0304),
        ic(u15, 0x0567),
        ic(i64f, -987_654),
        ic(u64f, 123_456),
    ];
    let ((bs1, rec1), mut mb) = (
        run_ser_parse(&mut ctx, &mut i, blob1.clone(), &f1, true),
        ModuleBuilder::new(),
    );
    let fbp = add_gfn(&mut mb, &mut i, "ser_box", PrimOp::GrammarSerialize, blob1);
    let [ts, tvs, ns, ars, bs2] = ["t", "tv", "n", "arr", "bs2"].map(|s| i.intern(s).0);
    let mut ex2 = vec![
        G::Scalar(S::U8),
        G::Scalar(S::U16),
        G::BytesLit(b"ABCD".to_vec()),
        G::Scalar(S::U32),
        G::Choice { start: 0, len: 3 },
        it0(Some(ts), 0),
        it(Some(tvs), 4, E::Little, (None, Some(ts), 3)),
        it0(Some(ns), 0),
        it(Some(ars), 1, E::Little, (Some(ns), None, 0)),
        it(Some(bs2), 0, E::None, (Some(ns), None, 0)),
        it(None, 0, E::None, (Some(ns), None, 0)),
        G::Seq { start: 3, len: 6 },
    ];
    let r2 = rule("T", K::StructBinary, 11, vec![ts, tvs, ns, ars, bs2]);
    let ct2 = (vec![1, 2, 3, 5, 6, 7, 8, 9, 10], vec![0, 1, 2]);
    let b2a = blob_of(
        &mut i,
        M::Binary,
        vec![r2.clone()],
        ex2.clone(),
        ct2.clone(),
    );
    (ex2[2], ex2[11]) = (G::Scalar(S::U8), G::Seq { start: 3, len: 5 });
    let b2s = blob_of(&mut i, M::Binary, vec![r2], ex2, ct2);
    let (r2f, p2p) = reg(&mut mb, 1);
    let a2 = [
        ConstVal::Bytes(b2a),
        ConstVal::Bytes(b2s),
        ConstVal::Int(0.into()),
    ]
    .map(|c| ec(&mut mb, r2f, c));
    let pr2 = emit_p(&mut mb, r2f, PrimOp::GrammarParse, &[a2[0], a2[2], p2p[0]]);
    let sr2 = emit_p(&mut mb, r2f, PrimOp::GrammarSerialize, &[a2[1], a2[2], pr2]);
    let frt2 = fin(&mut mb, &mut i, "rt2", r2f, sr2);
    let (hs, lit20) = (i.intern("h").0, b"0123456789abcdefghij".to_vec());
    let r3 = rule("L", K::StructBinary, 3, vec![hs]);
    let e3 = vec![
        G::BytesLit(lit20.clone()),
        it0(Some(hs), 0),
        bf(None, S::U8, 8, false),
        G::Seq { start: 0, len: 2 },
    ];
    let blob3 = blob_of(&mut i, M::Binary, vec![r3], e3, (vec![1, 2], vec![]));
    let lit21 = [&lit20[..], &[0xAA]].concat();
    let (r3a, _) = reg(&mut mb, 0);
    let a3 = [
        ConstVal::Bytes(blob3.clone()),
        ConstVal::Int(0.into()),
        ConstVal::Bytes(lit21.clone()),
    ]
    .map(|c| ec(&mut mb, r3a, c));
    let p3a = emit_p(&mut mb, r3a, PrimOp::GrammarParse, &a3);
    let g3a = emit_p(&mut mb, r3a, PrimOp::RecordGet(SymId(hs)), &[p3a]);
    let l3a = emit_p(&mut mb, r3a, PrimOp::BytesLen, &[g3a]);
    let f3a = fin(&mut mb, &mut i, "p3a", r3a, l3a);
    let (r3b, p3p) = reg(&mut mb, 1);
    let a3b = [
        ConstVal::Bytes(blob3.clone()),
        ConstVal::Int(0.into()),
        ConstVal::Int(21.into()),
    ]
    .map(|c| ec(&mut mb, r3b, c));
    let sl3 = emit_p(&mut mb, r3b, PrimOp::BytesSlice, &[p3p[0], a3b[1], a3b[2]]);
    let p3b = emit_p(&mut mb, r3b, PrimOp::GrammarParse, &[a3b[0], a3b[1], sl3]);
    let g3 = emit_p(&mut mb, r3b, PrimOp::RecordGet(SymId(hs)), &[p3b]);
    let l3b = emit_p(&mut mb, r3b, PrimOp::BytesLen, &[g3]);
    let f3b = fin(&mut mb, &mut i, "p3b", r3b, l3b);
    let f3c = add_gfn(&mut mb, &mut i, "p3c", PrimOp::GrammarParse, blob3);

    let ([w1, w2], mut ip) = (["w1", "w2"].map(|s| i.intern(s).0), it0(None, 0));
    if let G::Item { repeat, .. } = &mut ip {
        *repeat = R::OneOrMore;
    }
    let r4s = vec![
        rule("P", K::StructPhrase, 5, vec![w1, w2]),
        rule("W", K::Token, 1, vec![]),
    ];
    let e4 = vec![
        G::CharClass(C::Alpha),
        ip,
        G::RuleRef(1),
        it0(Some(w1), 2),
        it0(Some(w2), 2),
        G::Seq { start: 0, len: 2 },
    ];
    let blob4 = blob_of(&mut i, M::Text, r4s, e4, (vec![3, 4], vec![]));
    let (r4, _) = reg(&mut mb, 0);
    let b4 = ec(&mut mb, r4, ConstVal::Bytes(blob4));
    let r40 = ec(&mut mb, r4, ConstVal::Int(0.into()));
    let rm_args = [
        ConstVal::Atom(SymId(w1)),
        ConstVal::Str("hello".into()),
        ConstVal::Atom(SymId(w2)),
        ConstVal::Str("world".into()),
    ]
    .map(|c| ec(&mut mb, r4, c));
    let rm = emit_p(&mut mb, r4, PrimOp::RecordMake, &rm_args);
    let s4 = emit_p(&mut mb, r4, PrimOp::GrammarSerialize, &[b4, r40, rm]);
    let f4 = fin(&mut mb, &mut i, "s4", r4, s4);
    let jit = jit_of(&mut i, mb, true, None);
    let bs1b = jit.call_func_owned(fbp, &mut ctx, &[&rec1]).expect("call");
    rel(&mut ctx, [bs1, rec1, bs1b]);
    for wire in [
        vec![0, 0x34, 0x12, 0],
        vec![1, b'A', b'B', b'C', b'D', 2, 1, 0, 2, 0, 5, 6, 9, 9],
        vec![2, 1, 0, 0, 0, 1, 7, 0, 4, 8],
    ] {
        let bw = ctx.heap.alloc_bytes_owned(&wire).expect("alloc");
        let ser = jit.call_func_owned(frt2, &mut ctx, &[&bw]).expect("rt2");
        rel(&mut ctx, [bw, ser]);
    }
    let o3a = jit.call_func_owned(f3a, &mut ctx, &[]).expect("3a");
    let bw3 = ctx
        .heap
        .alloc_bytes_owned(&[&lit20[..], &[0xAA]].concat())
        .expect("alloc");
    let o3b = jit.call_func_owned(f3b, &mut ctx, &[&bw3]).expect("3b");
    let o3c = jit.call_func_owned(f3c, &mut ctx, &[&bw3]).expect("3c");
    let o4 = jit.call_func_owned(f4, &mut ctx, &[]).expect("4");
    rel(&mut ctx, [o3a, bw3, o3b, o3c, o4]);
}
