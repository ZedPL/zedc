//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks for Wave 19:
//! 1. `DbspPlanHandle` (`stage` / `prepare` / `commit` / `rollback`) — `O(N)` `MustAllocate`
//! 2. 2D Bilinear `nested_fix` (`MutableReach` simultaneous seed + edge waves) — `O(N)` `MustAllocate`
//! 3. JIT `EventLoop` hysteresis backpressure + `BiChannel` duplex tick — `O(N)` `ExpectZero`
//! 4. `WalVfs` torn-write WAL append/fsync/recover (`open_resources() == 0`) — `O(N)` `MustAllocate`
//! 5. O(1) WAL header slice on pre-built `1024 B` vs `8192 B` buffers — `O(1)` `<= 1.5x` `ExpectZero`
//!
//! Plus fail-closed negative controls proving every gate can fail.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::abi_dbsp_ops::MAP_MUL_VAL;
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspPlanBuilder, FixTerminationWitness, JoinColumn, JoinProjection,
    MutableReach, PlanOp,
};
use zed_rt::port_fault_wal::{WalRecord, WalVfs, encode_wal_record};
use zed_rt::{
    CommitStrength, DEFAULT_STACK_LIMIT, DbspError, FixConfig, OwnedWord, RtContext, WaveStamp,
    ZBatch, ZEntry,
};
use zed_zir::FuncId;

use super::harness::{TestRes, verify_program_4way};
use super::prng::FuzzProgram;

type Batch = ZBatch<i64, i64>;

const SRC_PMU_EVLOOP: &str = r#"
bench_evloop_bichan_zero(n: int[0..=200000]) -> int = loop i {
  initial .depth = 0;
  initial .bp = 0;
  initial .ab = 0;
  initial .ba = 0;
  initial .acc = 0;
  while i < n;
  delta = ((i * 7 + 3) mod 9) - 3;
  raw = depth + delta;
  clamped = if raw < 0 { 0 } else if raw > 16 { 16 } else { raw };
  nbp = if clamped > 14 { 2 }
    else if clamped >= 10 { 1 }
    else if bp != 0 && clamped > 4 { 1 }
    else { 0 };
  dr_ab = if ab > 2 { 2 } else { ab };
  dr_ba = if ba > 2 { 2 } else { ba };
  ab' = if ab - dr_ab + 2 > 8 { 8 } else { ab - dr_ab + 2 };
  ba' = if ba - dr_ba + 1 > 8 { 8 } else { ba - dr_ba + 1 };
  depth' = if nbp == 2 { 14 } else { clamped };
  bp' = nbp;
  acc' = (acc + depth' + nbp + dr_ab + dr_ba) mod 1000003;
}.acc;

make_wal_buf(n: int[0..=100000]) -> Bytes {
  chunks = for i in 0..<n { Bytes(65 + (i mod 26)) };
  fin = loop {
    initial .cur = chunks;
    while cur.len > 1;
    cur' = loop i {
      initial .nxt: [Bytes] = [];
      while i * 2 < cur.len;
      a = cur[i * 2] else #outOfBounds -> Bytes();
      nxt' = if i * 2 + 1 < cur.len {
        nxt.push(a ++ (cur[i * 2 + 1] else #outOfBounds -> Bytes()))
      } else { nxt.push(a) };
    }.nxt;
  }.cur;
  fin[0] else #outOfBounds -> Bytes()
}

bench_wal_header_slice_o1(buf: Bytes) -> int {
  hdr = buf.slice(0, 16);
  a = hdr[0] else #outOfBounds -> 0;
  b = hdr[15] else #outOfBounds -> 0;
  hdr.len + a + b
}

main() -> int = bench_evloop_bichan_zero(16) + bench_wal_header_slice_o1(make_wal_buf(32));
"#;

fn zb(xs: &[(i64, i64, i64)]) -> Result<Batch, Box<dyn Error>> {
    Ok(ZBatch::from_unsorted(
        xs.iter().map(|&(k, v, w)| ZEntry::new(k, v, w)),
    )?)
}

fn build_pmu_plan() -> Result<CompiledDbspPlan, DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let proj = JoinProjection {
        key: JoinColumn::Const(7),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: MAP_MUL_VAL,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let _ = b.output("witness", w)?;
    let _ = b.output("answer", a)?;
    b.build()
}

fn compile_pmu_jit() -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave19_pmu_evloop.zed",
        SRC_PMU_EVLOOP,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU evloop compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn bench_dbsp_plan_handle_scaling() -> Result<ScalingReport, Box<dyn Error>> {
    let plan = build_pmu_plan()?;
    let small_n = 64usize;
    let rep = check_scaling_allocating(
        "wave19_dbsp_plan_commit_rollback",
        small_n,
        5,
        |n| {
            let mut waves = Vec::with_capacity(n);
            for i in 0..n {
                let k = ((i % 16) as i64) + 1;
                let w = if (i / 16) % 2 == 0 { 1 } else { -1 };
                let a = zb(&[(k, 0, w)]).unwrap_or_else(|_| ZBatch::empty());
                let b = zb(&[(k, 0, w)]).unwrap_or_else(|_| ZBatch::empty());
                waves.push([a, b]);
            }
            waves
        },
        |waves| {
            let Ok(mut h) = plan.instantiate() else {
                return 0usize;
            };
            let mut count = 0usize;
            for (idx, w) in waves.iter().enumerate() {
                if h.stage(w).is_ok() && h.prepare().is_ok() {
                    if idx % 4 == 3 {
                        h.rollback();
                    } else if let Ok(out) = h.commit() {
                        count += out.len();
                    }
                }
            }
            black_box(count)
        },
    )?;
    log_and_assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

fn bench_nested_fix_bilinear_scaling() -> Result<ScalingReport, Box<dyn Error>> {
    let fuel = FixConfig::with_witness(16, FixTerminationWitness::ExplicitFuel { fuel: 16 })?;
    let small_n = 64usize;
    let rep = check_scaling_allocating(
        "wave19_nested_fix_2d_bilinear",
        small_n,
        5,
        |n| {
            let mut waves = Vec::with_capacity(n);
            for i in 0..n {
                let base = ((i % 16) as i64) * 4 + 1;
                let w = if (i / 16) % 2 == 0 { 1 } else { -1 };
                let ds = zb(&[(base, 0, w)]).unwrap_or_else(|_| ZBatch::empty());
                let de = zb(&[(base, base + 1, w), (base + 1, base + 2, w)])
                    .unwrap_or_else(|_| ZBatch::empty());
                waves.push((ds, de));
            }
            waves
        },
        |waves| {
            let Ok(mut r) = MutableReach::new(&ZBatch::empty(), fuel) else {
                return 0usize;
            };
            let mut total = 0usize;
            for (epoch, (ds, de)) in waves.iter().enumerate() {
                if let Ok(o) = r.step(WaveStamp::root(epoch as u64), ds, de) {
                    total += o.delta_out.len();
                }
            }
            black_box(total)
        },
    )?;
    log_and_assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

fn bench_sim_wal_scaling() -> Result<ScalingReport, Box<dyn Error>> {
    let small_n = 64usize;
    let rep = check_scaling_allocating(
        "wave19_sim_wal_torn_recovery",
        small_n,
        5,
        |n| {
            let mut recs = Vec::with_capacity(n);
            for seq in 0..n as u64 {
                recs.push(WalRecord {
                    seq,
                    tx_id: (seq / 2) + 1,
                    strength: CommitStrength::Transactional,
                    is_commit: seq % 2 == 1,
                    idem_key: String::new(),
                    payload: b"w19-wal-rec".to_vec(),
                });
            }
            recs
        },
        |recs| {
            let mut vfs = WalVfs::new();
            let h = vfs.open_handle();
            let mut buf = Vec::with_capacity(recs.len() * 48);
            for r in recs {
                buf.extend_from_slice(&encode_wal_record(r));
            }
            let torn_len = buf.len().saturating_sub(3);
            vfs.write_torn_prefix("db/pmu.wal", &buf, torn_len);
            let out = vfs.recover_wal("db/pmu.wal");
            let _ = vfs.close_handle(h);
            assert_eq!(vfs.open_resources(), 0);
            black_box(out.committed_tx.len())
        },
    )?;
    log_and_assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

fn bench_jit_evloop_zero_alloc(
    jit: &JitModule,
    f_ev: FuncId,
    ctx: &mut RtContext,
) -> Result<ScalingReport, Box<dyn Error>> {
    let small_n = 512usize;
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let warm = jit.call_func_owned(f_ev, ctx, &[&arg_s])?;
    ctx.heap.release(warm)?;
    let r_ev = check_scaling(
        "wave19_evloop_bichan_zero_alloc",
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            let out = jit.call_func_owned(f_ev, ctx, &[arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_ev,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    Ok(r_ev)
}

fn bench_jit_wal_header_o1(
    jit: &JitModule,
    f_mk: FuncId,
    f_o1: FuncId,
    ctx: &mut RtContext,
) -> TestRes {
    let buf_s = jit.call_func_owned(f_mk, ctx, &[&OwnedWord::int(1024)])?;
    let buf_l = jit.call_func_owned(f_mk, ctx, &[&OwnedWord::int(8192)])?;
    let warm = jit.call_func_owned(f_o1, ctx, &[&buf_s])?;
    ctx.heap.release(warm)?;
    let r_o1 = check_scaling(
        "wave19_wal_header_slice_o1",
        1024,
        5,
        |n| n,
        |&n| {
            let buf = if n == 1024 { &buf_s } else { &buf_l };
            let out = jit.call_func_owned(f_o1, ctx, &[buf]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    ctx.heap.release(buf_s)?;
    ctx.heap.release(buf_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    eprintln!(
        "[PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        r_o1.name,
        r_o1.metric,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    assert_eq!(r_o1.metric, WorkMetric::RetiredInstructions);
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_o1.work_ratio <= 1.5,
        "O(1) WAL header slice work ratio {:.2}x > 1.5x",
        r_o1.work_ratio
    );
    Ok(())
}

fn bench_jit_evloop_and_o1() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit, interner) = compile_pmu_jit()?;
    let f_ev = lookup_fn(&jit, &interner, "bench_evloop_bichan_zero")?;
    let f_mk = lookup_fn(&jit, &interner, "make_wal_buf")?;
    let f_o1 = lookup_fn(&jit, &interner, "bench_wal_header_slice_o1")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let r_ev = bench_jit_evloop_zero_alloc(&jit, f_ev, &mut ctx)?;
    bench_jit_wal_header_o1(&jit, f_mk, f_o1, &mut ctx)?;
    Ok(r_ev)
}

fn run_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    // 1. Synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave19_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {neg_quad:?}"
    );

    // 2. Bytes expectation asymmetry MUST fail closed in both directions.
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "zero-alloc EventLoop workload unexpectedly passed MustAllocate"
    );

    // 3. Invalid Zed nested_fix program MUST fail closed in 4-way verifier.
    let bad_prog = FuzzProgram {
        tag: "wave19_neg_ctrl_bad_nested_fix".to_owned(),
        category: "neg_ctrl",
        source: "main() -> int = nested_fix(1, 2, \"bad\");".to_owned(),
        audit_elf_deep: false,
    };
    assert!(
        verify_program_4way(&bad_prog).is_err(),
        "invalid nested_fix program unexpectedly passed 4-way verifier"
    );

    // 4. DbspPlanHandle::commit() without prepare() MUST fail closed with PlanPhase.
    let mut h = build_pmu_plan()?.instantiate()?;
    assert!(
        matches!(h.commit(), Err(DbspError::PlanPhase { .. })),
        "commit without prepare must fail closed"
    );

    // 5. WalVfs unclosed resource handle MUST report open_resources() > 0 before close.
    let mut vfs = WalVfs::new();
    let hid = vfs.open_handle();
    assert_eq!(vfs.open_resources(), 1);
    assert!(vfs.close_handle(hid));
    assert_eq!(vfs.open_resources(), 0);

    eprintln!("[wave19-neg-ctrl] 5/5 fail-closed negative controls verified PASS");
    Ok(())
}

/// Runs all Wave 19 Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let r_plan = bench_dbsp_plan_handle_scaling()?;
    let _r_fix = bench_nested_fix_bilinear_scaling()?;
    let _r_wal = bench_sim_wal_scaling()?;
    let r_ev = bench_jit_evloop_and_o1()?;
    run_negative_controls(&r_ev, &r_plan)
}
