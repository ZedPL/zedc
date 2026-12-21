//! Regression, 4-way differential parity, fail-closed verifier, and pinned Core-0
//! hardware-PMU `1x -> 8x` scaling tests for the dead-`ElseHandle` `O(n^2)` COW fix:
//! 1. `bounds_elim` `(PrimOp::Ne, true)` + short-circuit `||` chain guard extraction.
//! 2. `rc_restitute_else` + `rc_verify_ext` dead-arm soundness when `tags.is_empty()`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 \
//!  cargo test --profile bench-test -p zed-driver --test fix_dead_else_cow_pmu \
//!  --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_zir_jit, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RcOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const EARLY_EXIT_SRC: &str = r#"
struct Pair { ax: [f64], ay: [f64] }

step_once(px: [f64], py: [f64], n: int) -> Pair = if n <= 0 || px.len != n || py.len != n {
  Pair(ax: px, ay: py)
} else {
  res = loop i {
    initial .ax = px;
    initial .ay = py;
    while i < n;
    vx = ax[i] else #outOfBounds -> 0.0;
    vy = ay[i] else #outOfBounds -> 0.0;
    ax' = ax.set(i, vx + vy * 0.25) else #outOfBounds -> ax;
    ay' = ay.set(i, vy - vx * 0.125) else #outOfBounds -> ay;
  };
  Pair(ax: res.ax, ay: res.ay)
};

step_update(px: [f64], py: [f64], n: int, steps: int) -> f64 = if n <= 0 || px.len != n || py.len != n {
  0.0
} else {
  outer = loop s {
    initial .bx = px;
    initial .by = py;
    while s < steps;
    nxt = step_once(bx, by, n);
    bx' = nxt.ax;
    by' = nxt.ay;
  };
  (outer.bx[0] else #outOfBounds -> 0.0) + (outer.by[n - 1] else #outOfBounds -> 0.0)
};
bench_driver(n: int, steps: int) -> f64 = {
  px = for i in 0..<n { f64(i + 1) };
  py = for i in 0..<n { f64(i * 2 + 1) };
  step_update(px, py, n, steps)
};
read_guarded(px: [f64], py: [f64], n: int) -> f64 {
  if n <= 0 || px.len != n || py.len != n {
    0.0
  } else {
    loop i {
      initial .acc = 0.0;
      while i < n;
      vx = px[i] else #outOfBounds -> 0.0;
      vy = py[i] else #outOfBounds -> 0.0;
      acc' = acc + vx * 0.25 + vy * 0.125;
    }.acc
  }
}
main() -> int = {
  xs = for i in 0..<16 { f64(i + 1) };
  ys = for i in 0..<16 { f64(i * 2 + 1) };
  trunc((step_update(xs, ys, 16, 2) + step_update(xs, ys, 12, 1)) * 1000.0)
};
"#;

const OOB_NEGATIVE_CONTROL_SRC: &str = r#"
step_oob(px: [f64], n: int) -> f64 = {
  res = loop i {
    initial .ax = px;
    while i < n;
    vx = ax[i] else #outOfBounds -> 0.0;
    ax' = ax.set(i + 1, vx + 1.0) else #outOfBounds -> ax;
  };
  (res.ax[0] else #outOfBounds -> 0.0) + (res.ax[n - 1] else #outOfBounds -> 0.0)
};

main() -> int = {
  xs = for i in 0..<8 { f64(i + 1) };
  trunc(step_oob(xs, 8) * 100.0)
};
"#;

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

fn sp() -> Span {
    Span::synthetic()
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn count_func_else_handles(m: &ZirModule, fid: FuncId) -> usize {
    let Some(f) = m.funcs.get(fid) else { return 0 };
    let mut stack = vec![f.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = m.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = m.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    count += 1;
                    stack.push(body);
                    for a in m.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                _ => {}
            }
        }
    }
    count
}

fn count_dups_in_region(plan: &zed_zir::ModuleRcPlan, rid: RegionId, val: ValueId) -> usize {
    let Some(rp) = plan.region(rid) else {
        return 0;
    };
    let cnt = |ops: &[RcOp]| ops.iter().filter(|op| **op == RcOp::Dup(val)).count();
    let mut n = cnt(&rp.entry_ops) + cnt(&rp.exit_ops);
    for &nid in &rp.node_order {
        if let Some(nops) = plan.node(nid) {
            n += cnt(&nops.pre) + cnt(&nops.post);
        }
    }
    n
}

fn build_f64_array(ctx: &mut RtContext, n: usize, scale: f64) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = (0..n)
        .map(|i| OwnedWord::f64((i as f64 + 1.0) * scale))
        .collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn assert_4way_parity(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let rep = verify_differential(name, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(rep.kernel_canonical)
}

fn compile_bench_jit() -> Result<(JitModule, FuncId, FuncId, usize), Box<dyn Error>> {
    let compiled = compile_source("early_exit.zed", EARLY_EXIT_SRC, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let find = |name: &str| {
        res.residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| compiled.interner.resolve(f.name) == Some(name))
            .map(|(fid, _)| fid)
            .ok_or_else(|| format!("missing {name}"))
    };
    let step_fid = find("step_once")?;
    let read_fid = find("read_guarded")?;
    let else_count = count_func_else_handles(&res.residual_module, step_fid)
        + count_func_else_handles(&res.residual_module, read_fid);
    Ok((jit, find("bench_driver")?, read_fid, else_count))
}

#[test]
fn early_exit_ne_or_guard_4way_parity_and_zero_cow_pmu() -> TestRes {
    let want = assert_4way_parity("early_exit_ne_parity.zed", EARLY_EXIT_SRC)?;
    let compiled = compile_source(
        "early_exit_ne_rc.zed",
        EARLY_EXIT_SRC,
        CompileConfig::default(),
    )?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit_out = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        &compiled.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0);
    assert_eq!(jit_out.canonical, want);

    let (jit, driver_fid, read_fid, else_count) = compile_bench_jit()?;
    assert_eq!(else_count, 0, "bounds_elim must eliminate all ElseHandles");

    let mut ctx = RtContext::default();
    let run_drv = |ctx: &mut RtContext, n: i64, steps: i64| -> u64 {
        let (nw, sw) = (OwnedWord::int(n), OwnedWord::int(steps));
        jit.call_func_owned(driver_fid, ctx, &[&nw, &sw])
            .map(|o| {
                let bits = o.as_raw_word().payload();
                let _ = ctx.heap.release(o);
                bits
            })
            .unwrap_or(0)
    };
    let rep_mut = check_scaling(
        "early_exit_ne_inplace_512_to_4096",
        512,
        8,
        |n| n,
        |&n| black_box(run_drv(&mut ctx, n as i64, 8)),
    )?;
    log_rep(&rep_mut);
    rep_mut.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep_mut.work_ratio <= 9.0, "work={:.2}x", rep_mut.work_ratio);
    rep_mut.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_mut.bytes_ratio.is_some_and(|r| r <= 9.0));

    let rep_steps = check_scaling(
        "early_exit_ne_zero_cow_steps",
        1,
        8,
        |s| s,
        |&steps| black_box(run_drv(&mut ctx, 1024, steps as i64)),
    )?;
    log_rep(&rep_steps);
    assert_eq!(rep_steps.bytes_small, rep_steps.bytes_large);

    let (px_s, py_s) = (
        build_f64_array(&mut ctx, 512, 1.0)?,
        build_f64_array(&mut ctx, 512, 0.5)?,
    );
    let (px_l, py_l) = (
        build_f64_array(&mut ctx, 4096, 1.0)?,
        build_f64_array(&mut ctx, 4096, 0.5)?,
    );
    let rep_zero = check_scaling(
        "early_exit_ne_read_expect_zero",
        512,
        8,
        |n| n,
        |&n| {
            let ((px, py), nw) = (
                if n == 512 {
                    (&px_s, &py_s)
                } else {
                    (&px_l, &py_l)
                },
                OwnedWord::int(n as i64),
            );
            let mut acc = 0u64;
            for _ in 0..8 {
                if let Ok(out) = jit.call_func_owned(read_fid, &mut ctx, &[px, py, &nw]) {
                    acc = acc.wrapping_add(out.as_raw_word().payload());
                    let _ = ctx.heap.release(out);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_zero);
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep_zero.work_ratio <= 9.0,
        "read={:.2}x",
        rep_zero.work_ratio
    );
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;

    for w in [px_s, py_s, px_l, py_l] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

fn build_else_set(
    fwd: bool,
    with_def: bool,
    out_fact: EdgeFact,
) -> Result<(ZirModule, Interner, RegionId, ValueId), Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let oob = it.intern("outOfBounds");
    let (fi, ff) = (EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::F64));
    let ps3 = [
        ParamSpec::new(f_arr_f64()),
        ParamSpec::new(fi),
        ParamSpec::new(ff),
    ];
    let (root, rp) = b.create_region(RegionKind::Function, &ps3)?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, if fwd { &ps3 } else { &[] })?;
    let (args, ins, eb_arr) = if fwd {
        (ep.as_slice(), rp.clone(), ep[0])
    } else {
        (rp.as_slice(), vec![], rp[0])
    };
    let (_, sv) = b.emit_prim(eb, PrimOp::ArraySet, args, out_fact.clone(), sp())?;
    b.set_region_results(eb, &[sv])?;
    let mk = |b: &mut ModuleBuilder, af: EdgeFact| {
        let mut hps = vec![ParamSpec::new(af)];
        if fwd {
            hps.extend_from_slice(&ps3);
        }
        let (h, hp) = b.create_region(RegionKind::ElseHandler, &hps)?;
        b.set_region_results(h, &[if fwd { hp[1] } else { rp[0] }])?;
        Ok::<_, zed_zir::ZirError>(h)
    };
    let eh = mk(&mut b, EdgeFact::typed(ZirType::Atom(Some(oob))))?;
    let ed = with_def
        .then(|| mk(&mut b, EdgeFact::typed(ZirType::Atom(None))))
        .transpose()?;
    let (_, outs) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        ed,
        &ins,
        &[out_fact],
        sp(),
    )?;
    b.set_region_results(root, &[outs[0]])?;
    let _ = b.emit_return(root, &[outs[0]], sp())?;
    let fid = b.add_function(it.intern("dead_else_set"), root, true, sp())?;
    b.set_entry(fid);
    Ok((b.finish(), it, eb, eb_arr))
}

#[test]
fn dead_else_arm_rc_restitute_preserves_unique_rc1_without_bounds_elim() -> TestRes {
    for (fwd, with_def) in [(false, false), (true, false), (false, true), (true, true)] {
        let (m, mut it, eb, eb_arr) = build_else_set(fwd, with_def, f_arr_f64())?;
        let fid = m.entry.ok_or("entry")?;
        assert_eq!(count_func_else_handles(&m, fid), 1);
        let plan = plan_module_rc(&m)?;
        verify_rc_balance(&m, &plan)?;
        let root_rid = m.funcs.get(fid).ok_or("fn")?.body;
        let root_arr = m.regions.get(root_rid).ok_or("root")?.params[0];
        assert_eq!(count_dups_in_region(&plan, root_rid, root_arr), 0);
        assert_eq!(count_dups_in_region(&plan, eb, eb_arr), 0);

        let jit = JitModule::compile(
            &m,
            &plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: false,
                atoms: zed_codegen::AtomTable::from_interner(&mut it),
            },
        )?;
        let mut ctx = RtContext::default();
        let arr = build_f64_array(&mut ctx, 64, 1.0)?;
        let out = jit.call_func_owned(
            fid,
            &mut ctx,
            &[&arr, &OwnedWord::int(7), &OwnedWord::f64(42.5)],
        )?;
        ctx.heap.release(arr)?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }
    Ok(())
}

#[test]
fn negative_controls_reachable_oob_unknown_atoms_and_quadratic_pmu() -> TestRes {
    let _ = assert_4way_parity("oob_neg_ctrl.zed", OOB_NEGATIVE_CONTROL_SRC)?;

    // Fail-closed RC control: `unknown == true` MUST emit Dup(arr) and pass verify_rc_balance.
    let (m_unk, _, eb, eb_arr) = build_else_set(false, false, EdgeFact::unknown())?;
    let plan_unk = plan_module_rc(&m_unk)?;
    verify_rc_balance(&m_unk, &plan_unk)?;
    let root_rid = m_unk
        .funcs
        .get(m_unk.entry.ok_or("entry")?)
        .ok_or("fn")?
        .body;
    assert!(
        count_dups_in_region(&plan_unk, eb, eb_arr) >= 1
            || count_dups_in_region(&plan_unk, root_rid, eb_arr) >= 1,
        "unknown-atom ElseHandle MUST fail closed and emit Dup"
    );

    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        8,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    let rejected = match quad {
        Err(BenchError::WorkLimitExceeded { .. }) => true,
        Ok(rep) => matches!(
            rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
            Err(BenchError::WorkLimitExceeded { .. })
        ),
        Err(other) => return Err(other.into()),
    };
    assert!(rejected);
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_expect_zero",
        64,
        4,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
