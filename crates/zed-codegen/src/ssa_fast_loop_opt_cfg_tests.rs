//! Unit tests for [`super::cfg`] and [`super::vec`] (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, BlockArg, Function, InstBuilder, MachMemFlags, Signature, UserFuncName, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::optimize_clif_function;

fn host_cfg() -> cranelift_codegen::isa::TargetFrontendConfig {
    let flags = cranelift_codegen::settings::Flags::new(cranelift_codegen::settings::builder());
    cranelift_native::builder()
        .unwrap()
        .finish(flags)
        .unwrap()
        .frontend_config()
}

fn bargs(vs: &[cranelift_codegen::ir::Value]) -> Vec<BlockArg> {
    vs.iter().copied().map(BlockArg::Value).collect()
}

fn make_fn(params: &[types::Type], ret: types::Type) -> Function {
    let mut sig = Signature::new(CallConv::SystemV);
    for &p in params {
        sig.params.push(AbiParam::new(p));
    }
    sig.returns.push(AbiParam::new(ret));
    Function::with_name_signature(UserFuncName::user(0, 17), sig)
}

#[test]
fn const_brif_all_int_ccs_unreachable_prune_and_jump_coalesce() {
    let mut func = make_fn(&[types::I64], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let b0 = b.create_block();
    b.append_block_params_for_function_params(b0);
    b.switch_to_block(b0);
    let x = b.block_params(b0)[0];

    let c20 = b.ins().iconst(types::I64, 20);
    let cm20 = b.ins().iconst(types::I64, -20);
    let delta = b.ins().iadd(c20, cm20);
    let c1 = b.ins().iconst(types::I64, 1);
    let c2 = b.ins().iconst(types::I64, 2);
    let d_sub = b.ins().isub(c2, c1);
    let d_or = b.ins().bor(delta, d_sub);
    let d_xor = b.ins().bxor(d_or, delta);
    let d_and = b.ins().band(d_xor, c1);

    let ccs = [
        (IntCC::Equal, 1, 1, true),
        (IntCC::NotEqual, 1, 2, true),
        (IntCC::SignedLessThan, -1, 0, true),
        (IntCC::SignedGreaterThanOrEqual, 0, 0, true),
        (IntCC::SignedGreaterThan, 2, 1, true),
        (IntCC::SignedLessThanOrEqual, 1, 2, true),
        (IntCC::UnsignedLessThan, 0, 1, true),
        (IntCC::UnsignedGreaterThanOrEqual, 2, 2, true),
        (IntCC::UnsignedGreaterThan, 3, 1, true),
        (IntCC::UnsignedLessThanOrEqual, 1, 1, false),
    ];
    for (cc, lhs_k, rhs_k, want_true) in ccs {
        let (bt, bf) = (b.create_block(), b.create_block());
        b.append_block_param(bt, types::I64);
        b.append_block_param(bf, types::I64);
        let lk = b.ins().iconst(types::I64, lhs_k);
        let rk = b.ins().iconst(types::I64, rhs_k);
        let cmp = b.ins().icmp(cc, lk, rk);
        let u = b.ins().uextend(types::I64, cmp);
        let cond = if want_true {
            b.ins().band(u, d_and)
        } else {
            b.ins().bxor(u, d_and)
        };
        let arg = [BlockArg::Value(x)];
        b.ins().brif(cond, bt, &arg, bf, &arg);
        let (live, dead) = if want_true { (bt, bf) } else { (bf, bt) };
        b.switch_to_block(dead);
        let bad = b.ins().iconst(types::I64, -999);
        b.ins().return_(&[bad]);
        b.switch_to_block(live);
    }
    let cur_p = b.block_params(b.current_block().unwrap())[0];
    b.ins().return_(&[cur_p]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(!clif.contains("brif"), "all const brifs must fold: {clif}");
    assert!(!clif.contains("-999"), "dead blocks pruned: {clif}");
    assert_eq!(
        func.layout.blocks().count(),
        1,
        "coalesced to 1 block: {clif}"
    );
}

#[test]
fn dominator_scoped_interval_overflow_folding_and_negative_unguarded_control() {
    let mut func = make_fn(&[types::I64, types::I64], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let [
        entry,
        fast_in,
        hdr,
        join1,
        join2,
        join3,
        g_a,
        g_b,
        g_m,
        exit_f,
        slow_in,
        slow_ovf,
    ] = std::array::from_fn(|_| b.create_block());
    b.append_block_params_for_function_params(entry);
    for blk in [hdr, hdr, join1, join2, join3, g_m, exit_f] {
        b.append_block_param(blk, types::I64);
    }

    b.switch_to_block(entry);
    let (n, iv0) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let z = b.ins().iconst(types::I64, 0);
    let lim = b.ins().iconst(types::I64, 1 << 28);
    let c_ge = b.ins().icmp(IntCC::SignedGreaterThan, iv0, lim);
    let _unused = c_ge;
    let g1 = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, iv0, z);
    let g2 = b.ins().icmp(IntCC::SignedLessThanOrEqual, iv0, lim);
    let g3 = b.ins().icmp(IntCC::SignedLessThan, n, lim);
    let g4 = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, iv0, lim);
    let g5 = b.ins().icmp(IntCC::UnsignedLessThan, iv0, lim);
    let a12 = b.ins().band(g1, g2);
    let a34 = b.ins().band(g3, g4);
    let a1234 = b.ins().band(a12, a34);
    let all_ok = b.ins().band(a1234, g5);
    b.ins().brif(all_ok, fast_in, &[], slow_in, &[]);

    b.switch_to_block(fast_in);
    // Redundant dominated guard g1 must fold to jump!
    b.ins().brif(
        g1,
        hdr,
        &[BlockArg::Value(iv0), BlockArg::Value(n)],
        slow_ovf,
        &[],
    );

    b.switch_to_block(hdr);
    let (iv, inv_n) = (b.block_params(hdr)[0], b.block_params(hdr)[1]);
    let one = b.ins().iconst(types::I64, 1);
    let (sum, ovf1) = b.ins().sadd_overflow(iv, one);
    b.ins()
        .brif(ovf1, slow_ovf, &[], join1, &[BlockArg::Value(sum)]);

    b.switch_to_block(join1);
    let iv_next = b.block_params(join1)[0];
    let (prod, ovf2) = b.ins().smul_overflow(iv, iv_next);
    b.ins()
        .brif(ovf2, slow_ovf, &[], join2, &[BlockArg::Value(prod)]);

    b.switch_to_block(join2);
    let pr = b.block_params(join2)[0];
    let sh1 = b.ins().iconst(types::I64, 1);
    let half = b.ins().sshr(pr, sh1);
    let (diff, ovf3) = b.ins().ssub_overflow(half, iv);
    b.ins()
        .brif(ovf3, slow_ovf, &[], join3, &[BlockArg::Value(diff)]);

    b.switch_to_block(join3);
    let df = b.block_params(join3)[0];
    let sel_c = b.ins().icmp(IntCC::SignedGreaterThan, df, z);
    let sel_v = b.ins().select(sel_c, df, z);
    b.ins().brif(sel_c, g_a, &[], g_b, &[]);

    b.switch_to_block(g_a);
    b.ins().jump(g_m, &[BlockArg::Value(sel_v)]);
    b.switch_to_block(g_b);
    b.ins().jump(g_m, &[BlockArg::Value(iv_next)]);

    b.switch_to_block(g_m);
    let merged = b.block_params(g_m)[0];
    let cont = b.ins().icmp(IntCC::SignedLessThan, iv_next, inv_n);
    b.ins().brif(
        cont,
        hdr,
        &[BlockArg::Value(iv_next), BlockArg::Value(inv_n)],
        exit_f,
        &[BlockArg::Value(merged)],
    );

    b.switch_to_block(exit_f);
    let res_f = b.block_params(exit_f)[0];
    b.ins().return_(&[res_f]);

    // Slow path is NOT dominated by `fast_in`: `sadd_overflow(n, 1)` MUST stay preserved!
    b.switch_to_block(slow_in);
    let one_s = b.ins().iconst(types::I64, 1);
    let (s_res, s_ovf) = b.ins().sadd_overflow(n, one_s);
    let s_ok = b.create_block();
    b.ins().brif(s_ovf, slow_ovf, &[], s_ok, &[]);
    b.switch_to_block(s_ok);
    b.ins().return_(&[s_res]);

    b.switch_to_block(slow_ovf);
    let err_v = b.ins().iconst(types::I64, -1);
    b.ins().return_(&[err_v]);

    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(
        !clif.contains("smul_overflow"),
        "fast smul_overflow folded: {clif}"
    );
    assert!(
        !clif.contains("ssub_overflow"),
        "fast ssub_overflow folded: {clif}"
    );
    assert_eq!(
        clif.matches("sadd_overflow").count(),
        1,
        "fast sadd_overflow folded while slow unguarded sadd_overflow preserved: {clif}"
    );
}

#[test]
fn vectorize_f64x2_reduction_loop_all_ops_and_rejection_controls() {
    let mut func = make_fn(
        &[types::I64, types::I64, types::I64, types::F64],
        types::F64,
    );
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let (entry, hdr, exit_b) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_params_for_function_params(entry);
    for (blk, ty) in [
        (hdr, types::I64),
        (hdr, types::F64),
        (hdr, types::F64),
        (hdr, types::I64),
        (hdr, types::F64),
        (exit_b, types::F64),
        (exit_b, types::F64),
        (exit_b, types::I64),
    ] {
        b.append_block_param(blk, ty);
    }

    b.switch_to_block(entry);
    let ep = b.block_params(entry).to_vec();
    let (ptr_a, ptr_b, inv_ptr, scale0) = (ep[0], ep[1], ep[2], ep[3]);
    let (z, n64, fz) = (
        b.ins().iconst(types::I64, 0),
        b.ins().iconst(types::I64, 64),
        b.ins().f64const(0.0),
    );
    b.ins().jump(hdr, &bargs(&[z, fz, fz, n64, scale0]));

    b.switch_to_block(hdr);
    let ps = b.block_params(hdr).to_vec();
    let (j, acc_add, acc_sub, n_inv, sc_inv) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let mf = MachMemFlags::trusted();
    let (c3, c1, c2) = (
        b.ins().iconst(types::I64, 3),
        b.ins().iconst(types::I64, 1),
        b.ins().iconst(types::I64, 2),
    );
    let jp1 = b.ins().iadd(j, c1);
    let off0 = b.ins().ishl(j, c3);
    let off1 = b.ins().ishl(jp1, c3);
    let addr_a = b.ins().iadd(ptr_a, off0);
    let addr_b = b.ins().iadd(off1, ptr_b);
    let va = b.ins().load(types::F64, mf, addr_a, 24);
    let vb = b.ins().load(types::F64, mf, addr_b, 24);
    let vinv = b.ins().load(types::F64, mf, inv_ptr, 24);

    // Exercise integer ops + FcvtFromSint + all F64 elementwise ops.
    let j_sub = b.ins().isub(jp1, c1);
    let j_mul = b.ins().imul(j_sub, c2);
    let j_shr = b.ins().sshr(j_mul, c1);
    let j_ushr = b.ins().ushr(j_shr, c1);
    let j_and = b.ins().band(j_ushr, c1);
    let j_or = b.ins().bor(j_and, c1);
    let j_xor = b.ins().bxor(j_or, c2);
    let j_cmp = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, j_xor, z);
    let j_uex = b.ins().uextend(types::I64, j_cmp);
    let j_flt = b.ins().fcvt_from_sint(types::F64, j_uex);

    let eps = b.ins().f64const(1.0);
    let d1 = b.ins().fsub(va, vb);
    let d2 = b.ins().fabs(d1);
    let d3 = b.ins().fadd(d2, eps);
    let d4 = b.ins().sqrt(d3);
    let d5 = b.ins().fmul(d4, sc_inv);
    let d6 = b.ins().fdiv(d5, d3);
    let d7 = b.ins().fmin(d6, vinv);
    let d8 = b.ins().fmax(d7, j_flt);
    let d9 = b.ins().fneg(d8);

    let next_add = b.ins().fadd(d8, acc_add);
    let next_sub = b.ins().fsub(acc_sub, d9);
    let j_next = b.ins().iadd(j, c1);
    let cont = b.ins().icmp(IntCC::SignedLessThan, j_next, n_inv);
    b.ins().brif(
        cont,
        hdr,
        &bargs(&[j_next, next_add, next_sub, n_inv, sc_inv]),
        exit_b,
        &bargs(&[next_add, next_sub, j_next]),
    );

    b.switch_to_block(exit_b);
    let (ea, es) = (b.block_params(exit_b)[0], b.block_params(exit_b)[1]);
    let out = b.ins().fadd(ea, es);
    b.ins().return_(&[out]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(clif.contains("load.f64x2"), "load.f64x2: {clif}");
    assert!(clif.contains("splat.f64x2"), "hoisted splat.f64x2: {clif}");
    assert!(clif.contains("extractlane"), "ordered extractlane: {clif}");
    let ctx = cranelift_codegen::Context::for_function(func);
    let flags = cranelift_codegen::settings::Flags::new(cranelift_codegen::settings::builder());
    let isa = cranelift_native::builder().unwrap().finish(flags).unwrap();
    ctx.verify(isa.as_ref())
        .expect("CLIF SSA verifier must pass");
}

#[test]
fn vectorize_rejection_guards_for_unbounded_and_dependent_acc() {
    let mut func = make_fn(&[types::I64, types::I64], types::F64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let [entry, hdr, exit_b] = std::array::from_fn(|_| b.create_block());
    b.append_block_params_for_function_params(entry);
    for (blk, ty) in [(hdr, types::I64), (hdr, types::F64), (exit_b, types::F64)] {
        b.append_block_param(blk, ty);
    }
    b.switch_to_block(entry);
    let (ptr, n_unb) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let (z, fz) = (b.ins().iconst(types::I64, 0), b.ins().f64const(0.0));
    b.ins()
        .jump(hdr, &[BlockArg::Value(z), BlockArg::Value(fz)]);
    b.switch_to_block(hdr);
    let (j, acc) = (b.block_params(hdr)[0], b.block_params(hdr)[1]);
    let (c3, c1) = (b.ins().iconst(types::I64, 3), b.ins().iconst(types::I64, 1));
    let off = b.ins().ishl(j, c3);
    let addr = b.ins().iadd(ptr, off);
    let lv = b.ins().load(types::F64, MachMemFlags::trusted(), addr, 24);
    let next_acc = b.ins().fadd(acc, lv);
    let jn = b.ins().iadd(j, c1);
    let cont = b.ins().icmp(IntCC::SignedLessThan, jn, n_unb);
    b.ins().brif(
        cont,
        hdr,
        &[BlockArg::Value(jn), BlockArg::Value(next_acc)],
        exit_b,
        &[BlockArg::Value(next_acc)],
    );
    b.switch_to_block(exit_b);
    let r = b.block_params(exit_b)[0];
    b.ins().return_(&[r]);
    b.seal_all_blocks();
    b.finalize(host_cfg());
    optimize_clif_function(&mut func);
    assert!(!func.display().to_string().contains("load.f64x2"));
}

#[test]
fn interval_arithmetic_overflow_and_vec_non_unit_stride_rejection() {
    use super::cfg::Interval;
    let max_i = Interval::exact(i64::MAX);
    let min_i = Interval::exact(i64::MIN);
    let one = Interval::exact(1);
    assert_eq!(max_i.checked_add(one), None);
    assert_eq!(min_i.checked_sub(one), None);
    assert_eq!(max_i.checked_mul(Interval::exact(2)), None);
    assert_eq!(min_i.checked_mul(Interval::exact(-1)), None);
    assert_eq!(
        Interval { lo: 0, hi: 5 }.intersect(Interval { lo: 6, hi: 9 }),
        None
    );

    let run_case = |kind: u8| -> bool {
        let mut func = make_fn(&[types::I64, types::I64], types::F64);
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let [entry, pre, hdr, exit_b, cold] = std::array::from_fn(|_| b.create_block());
        b.append_block_params_for_function_params(entry);
        for (blk, ty) in [
            (hdr, types::I64),
            (hdr, types::I64),
            (hdr, types::F64),
            (exit_b, types::F64),
        ] {
            b.append_block_param(blk, ty);
        }
        b.switch_to_block(entry);
        let (ptr, n) = (b.block_params(entry)[0], b.block_params(entry)[1]);
        let cap = b.ins().iconst(types::I64, 1 << 20);
        let ok = b.ins().icmp(IntCC::SignedLessThanOrEqual, n, cap);
        b.ins().brif(ok, pre, &[], cold, &[]);
        b.switch_to_block(cold);
        let cz = b.ins().f64const(0.0);
        b.ins().return_(&[cz]);
        b.switch_to_block(pre);
        let (z, fz) = (b.ins().iconst(types::I64, 0), b.ins().f64const(1.0));
        b.ins().jump(
            hdr,
            &[BlockArg::Value(z), BlockArg::Value(n), BlockArg::Value(fz)],
        );
        b.switch_to_block(hdr);
        let (j, nv, acc) = (
            b.block_params(hdr)[0],
            b.block_params(hdr)[1],
            b.block_params(hdr)[2],
        );
        let (c1, c3, c4) = (
            b.ins().iconst(types::I64, 1),
            b.ins().iconst(types::I64, 3),
            b.ins().iconst(types::I64, 4),
        );
        let idx = match kind {
            6 => b.ins().iadd(j, c1),
            7 => b.ins().iadd(c1, j),
            8 => b.ins().isub(j, c1),
            _ => j,
        };
        let off = match kind {
            1 => b.ins().ishl(j, c4),
            2 => j,
            9 => b.ins().imul(j, c3),
            _ => b.ins().ishl(idx, c3),
        };
        let addr = if kind == 10 {
            b.ins().isub(ptr, off)
        } else {
            b.ins().iadd(ptr, off)
        };
        let v = b.ins().load(types::F64, MachMemFlags::trusted(), addr, 24);
        let inv = b.ins().load(types::F64, MachMemFlags::trusted(), ptr, 8);
        if kind == 11 {
            let _ = b.ins().sdiv(j, c1);
        }
        let term = match kind {
            3 => b.ins().fsub(v, acc),
            4 => b.ins().ceil(v),
            6 | 7 => b.ins().fadd(v, inv),
            12 => {
                let eq = b.ins().icmp(IntCC::Equal, j, nv);
                b.ins().select(eq, v, inv)
            }
            _ => v,
        };
        let next_acc = match kind {
            0 => b.ins().fmul(acc, term),
            6 | 7 => b.ins().fsub(acc, term),
            _ => b.ins().fadd(acc, term),
        };
        let jn = b.ins().iadd(j, c1);
        let cont = b.ins().icmp(IntCC::SignedLessThan, jn, nv);
        let ex_v = if kind == 5 { v } else { next_acc };
        b.ins().brif(
            cont,
            hdr,
            &[
                BlockArg::Value(jn),
                BlockArg::Value(nv),
                BlockArg::Value(next_acc),
            ],
            exit_b,
            &[BlockArg::Value(ex_v)],
        );
        b.switch_to_block(exit_b);
        let r = b.block_params(exit_b)[0];
        b.ins().return_(&[r]);
        b.seal_all_blocks();
        b.finalize(host_cfg());
        optimize_clif_function(&mut func);
        func.display().to_string().contains("load.f64x2")
    };
    for kind in [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] {
        assert!(!run_case(kind), "kind={kind} must not vectorize");
    }
    for kind in [6, 7] {
        assert!(run_case(kind), "kind={kind} must vectorize");
    }
}
