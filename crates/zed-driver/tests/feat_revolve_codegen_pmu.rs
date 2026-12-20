//! Griewank–Walther Binomial Revolve Checkpoint Codegen:
//! 4-Way Differential Parity, `< 1 MB` Stripped AOT ELF, `O(log T)` Checkpoint Storage,
//! `O(T log T)` Hardware-PMU `1x -> 8x` Scaling, and Fail-Closed Negative Controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, RevolveEmitSpec,
    build_revolve_codegen_plan, check_standalone_elf, dump_revolve_driver_clif,
    emit_revolve_driver_object, eval_revolve_plan_ref, revolve_log_slots,
    revolve_num_forward_steps,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, kernel_to_word, run_jit, verify_differential_with_mode,
    word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, VjpConfig, VjpTapePolicy,
    ZirModule, ZirType, apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance,
    vjp_function,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SELFHOST_MIRROR_REL: &str = "zed/selfhost/codegen/revolve_emit.zed";
const SCALE_SMALL_STEPS: usize = 256;
const SAMPLES: usize = 5;
const LOG_STORAGE_MAX_RATIO: f64 = 2.0;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_feat_revolve_cg_{label}_{}_{id}",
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

fn compile_zir_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    Ok(JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        },
    )?)
}

fn call_jit(jit: &JitModule, sym: SymId, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for a in args {
        owned.push(kernel_to_word(&mut ctx, a)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out_owned = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let out_val = word_to_kernel(&ctx, out_owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out_owned)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique poison trip detected"
    );
    Ok(out_val)
}

fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

fn as_f64(v: &Value) -> Result<f64, Box<dyn Error>> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected F64, got {other:?}").into()),
    }
}

fn build_newton_sqrt_theta(interner: &mut Interner) -> Result<(ZirModule, SymId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let sq_sym = interner.intern("newton_sqrt");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        sq_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (fi, ff, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Bool),
    );
    let (_, z0) = mb.emit_const(b, ConstVal::Int(Int::from(0i64)), fi.clone(), sp)?;
    let (_, g0) = mb.emit_const(b, ConstVal::F64(CanonF64::new(1.0)), ff.clone(), sp)?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, k1) = mb.emit_const(tb, ConstVal::Int(Int::from(1i64)), fi.clone(), sp)?;
    let (_, c05) = mb.emit_const(tb, ConstVal::F64(CanonF64::new(0.5)), ff.clone(), sp)?;
    let (_, q) = mb.emit_prim(tb, PrimOp::Div, &[tp[2], tp[3]], ff.clone(), sp)?;
    let (_, s) = mb.emit_prim(tb, PrimOp::Add, &[tp[3], q], ff.clone(), sp)?;
    let (_, ng) = mb.emit_prim(tb, PrimOp::Mul, &[c05, s], ff, sp)?;
    let (_, ni) = mb.emit_prim(tb, PrimOp::Add, &[tp[0], k1], fi, sp)?;
    let (_, cont) = mb.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], fb, sp)?;
    mb.set_region_results(tb, &[cont, ni, tp[1], tp[2], ng])?;
    let (_, tho) = mb.emit_theta(
        b,
        tb,
        &[z0, p[1], p[0], g0],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    mb.set_region_results(b, &[tho[3]])?;
    mb.set_entry(fid);
    Ok((mb.finish(), sq_sym))
}

fn eval_linear_tape_ref(
    steps: usize,
    x0: f64,
    seed: f64,
    mut step_fwd: impl FnMut(f64) -> f64,
    mut step_vjp: impl FnMut(f64, f64) -> f64,
) -> f64 {
    let mut tape = Vec::with_capacity(steps);
    let mut s = x0;
    for _ in 0..steps {
        tape.push(s);
        s = step_fwd(s);
    }
    let mut cotan = seed;
    for st in tape.into_iter().rev() {
        cotan = step_vjp(st, cotan);
    }
    cotan
}

fn log_scaling(rep: &ScalingReport) {
    eprintln!(
        "[revolve_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn test_01_revolve_clif_object_and_oracle_bit_exact_parity() -> TestRes {
    let fwd = |s: f64| 0.5 * s + 0.25 * s.sin() + 0.1;
    let vjp = |s: f64, c: f64| c * (0.5 + 0.25 * s.cos());
    let x0 = 0.75_f64;

    for steps in [8usize, 32, 64, 256] {
        let slots = revolve_log_slots(steps);
        let plan = build_revolve_codegen_plan(steps, slots)?;
        let linear = eval_linear_tape_ref(steps, x0, 1.0, fwd, vjp);
        let (rev_grad, peak, fwd_exec) = eval_revolve_plan_ref(&plan, x0, 1.0, fwd, vjp);
        assert_eq!(
            rev_grad.to_bits(),
            linear.to_bits(),
            "Revolve vs LinearTape bit mismatch at T={steps}"
        );
        assert!(peak <= slots, "peak {peak} > max_slots {slots}");
        assert_eq!(fwd_exec, plan.total_forward_steps);

        // Central finite-difference oracle check.
        let eps = 1e-6_f64;
        let run_fwd = |init: f64| (0..steps).fold(init, |acc, _| fwd(acc));
        let fd = (run_fwd(x0 + eps) - run_fwd(x0 - eps)) / (2.0 * eps);
        assert!(
            (rev_grad - fd).abs() < 1e-8,
            "T={steps}: rev={rev_grad} vs fd={fd}"
        );
    }

    // Native Cranelift CLIF + PIC ELF object lowering with O(log T) stack-slot scaling.
    let spec_s = RevolveEmitSpec {
        name: "revolve_driver_256".to_string(),
        state_words: 1,
        plan: build_revolve_codegen_plan(SCALE_SMALL_STEPS, revolve_log_slots(SCALE_SMALL_STEPS))?,
    };
    let spec_l = RevolveEmitSpec {
        name: "revolve_driver_2048".to_string(),
        state_words: 1,
        plan: build_revolve_codegen_plan(
            SCALE_SMALL_STEPS * 8,
            revolve_log_slots(SCALE_SMALL_STEPS * 8),
        )?,
    };
    let (clif_s, st_s) = dump_revolve_driver_clif(&spec_s, OptLevel::Speed)?;
    let (obj_s, obj_st_s) = emit_revolve_driver_object(&spec_s, OptLevel::Speed)?;
    let (obj_l, obj_st_l) = emit_revolve_driver_object(&spec_l, OptLevel::Speed)?;
    assert!(clif_s.contains("stack_addr") && clif_s.contains("store ") && clif_s.contains("load."));
    assert!(st_s.checkpoint_stores > 0 && st_s.checkpoint_loads > 0);
    assert_eq!(&obj_s[..4], b"\x7fELF", "small object must be valid ELF");
    assert_eq!(&obj_l[..4], b"\x7fELF", "large object must be valid ELF");
    assert_eq!(st_s, obj_st_s);
    assert_eq!(obj_st_s.reverse_turns, SCALE_SMALL_STEPS);
    assert_eq!(obj_st_l.reverse_turns, SCALE_SMALL_STEPS * 8);
    let slot_ratio = obj_st_l.stack_slot_bytes as f64 / obj_st_s.stack_slot_bytes as f64;
    assert!(
        slot_ratio <= LOG_STORAGE_MAX_RATIO,
        "stack_slot_bytes ratio {slot_ratio:.2}x > {LOG_STORAGE_MAX_RATIO:.1}x"
    );
    Ok(())
}

#[test]
fn test_02_theta_vjp_linear_vs_checkpointed_bit_exact_and_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let (m_sq, sq_sym) = build_newton_sqrt_theta(&mut interner)?;
    let fid = m_sq.entry.ok_or("missing entry function")?;
    let atoms = AtomTable::from_interner(&mut interner);

    let lin_vjp = vjp_function(&m_sq, fid, &VjpConfig::strict_ieee(nd))?;
    let jit_lin = compile_zir_jit(&lin_vjp.module, atoms, true)?;

    for max_slots in [1usize, 2, 3, 4] {
        let ck_vjp = vjp_function(
            &m_sq,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots,
                step_hint: Some(12),
            }),
        )?;
        let jit_ck = compile_zir_jit(&ck_vjp.module, atoms, true)?;
        for &(x, steps) in &[(9.0, 5i64), (25.0, 8), (16.0, 12)] {
            let args = [f64v(x), Value::Int(Int::from(steps)), f64v(1.0)];
            let lin_out = call_jit(&jit_lin, sq_sym, &args)?;
            let ck_out = call_jit(&jit_ck, sq_sym, &args)?;
            assert_eq!(
                lin_out, ck_out,
                "Checkpointed(slots={max_slots}, T={steps}) differed from LinearTape"
            );
            let Value::Tuple(top) = &ck_out else {
                return Err("expected (primal, grads) tuple".into());
            };
            let Value::Tuple(grads) = &top[1] else {
                return Err("expected (dx, Unit) tuple".into());
            };
            let dx = as_f64(&grads[0])?;
            if steps >= 8 {
                let exact = 0.5 / x.sqrt();
                assert!((dx - exact).abs() < 1e-10, "dx={dx} vs exact={exact}");
            }
        }
    }
    Ok(())
}

#[test]
fn test_03_four_way_selfhost_mirror_stripped_aot_elf_under_1mb() -> TestRes {
    let mirror_src = fs::read_to_string(repo_root().join(SELFHOST_MIRROR_REL))?;
    let src = format!("{mirror_src}\nmain() -> int = revolve_emit_selfhost_smoke();\n");
    let expected = "int:1";

    let rep = verify_differential_with_mode(
        "feat_revolve_selfhost_4way",
        &src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, expected, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, expected, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, expected, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("revolve_selfhost_smoke");
    let unit = compile_source_with_mode(
        "feat_revolve_selfhost_elf",
        &src,
        CompileConfig::default(),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] feat_revolve_selfhost_4way: canonical={} stripped_elf={} bytes debug=0 rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn test_04_hardware_pmu_log_storage_tlogt_insns_and_negative_controls() -> TestRes {
    // Pre-build both Revolve schedules outside the measured closure (zero setup noise).
    let plan_s =
        build_revolve_codegen_plan(SCALE_SMALL_STEPS, revolve_log_slots(SCALE_SMALL_STEPS))?;
    let plan_l = build_revolve_codegen_plan(
        SCALE_SMALL_STEPS * 8,
        revolve_log_slots(SCALE_SMALL_STEPS * 8),
    )?;

    // 1. Positive gate: O(log T) checkpoint storage (<= 2.0x) and O(T log T) insns (< 10.5x).
    let rep = check_scaling_allocating(
        "revolve_eval_log_mem_tlogt_insns",
        SCALE_SMALL_STEPS,
        SAMPLES,
        |n| {
            if n == SCALE_SMALL_STEPS {
                &plan_s
            } else {
                &plan_l
            }
        },
        |plan| {
            let (g, peak, fwd) =
                eval_revolve_plan_ref(plan, 0.75, 1.0, |s| 0.5 * s + 1.0, |_, c| 0.5 * c);
            black_box((g, peak, fwd))
        },
    )?;
    log_scaling(&rep);
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "expected checkpoint slot allocation: {rep:?}"
    );
    let bytes_ratio = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        bytes_ratio <= LOG_STORAGE_MAX_RATIO,
        "O(log T) checkpoint storage ratio {bytes_ratio:.2}x > {LOG_STORAGE_MAX_RATIO:.1}x"
    );
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "O(T log T) retired insns ratio {:.2}x >= {HARD_LIMIT_RATIO:.1}x",
        rep.work_ratio
    );

    // 2. Fail-closed negative control A: O(T) linear tape violates <= 2.0x O(log T) storage gate.
    let neg_lin = check_scaling_allocating(
        "neg_ctrl_linear_tape_ot_storage",
        SCALE_SMALL_STEPS,
        SAMPLES,
        |n| n,
        |&n| {
            black_box(eval_linear_tape_ref(
                n,
                0.75,
                1.0,
                |s| 0.5 * s + 1.0,
                |_, c| 0.5 * c,
            ))
        },
    )?;
    log_scaling(&neg_lin);
    let lin_bytes_ratio = neg_lin.bytes_ratio.ok_or("missing linear bytes_ratio")?;
    assert!(
        lin_bytes_ratio > LOG_STORAGE_MAX_RATIO,
        "negative control failed: linear tape bytes ratio {lin_bytes_ratio:.2}x <= {LOG_STORAGE_MAX_RATIO:.1}x"
    );

    // 3. Zero-allocation check: exact binomial math allocates 0 heap bytes.
    let zero_rep = check_scaling(
        "revolve_binomial_math_zero_alloc",
        SCALE_SMALL_STEPS,
        SAMPLES,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for t in 1..=n {
                acc = acc.wrapping_add(revolve_num_forward_steps(t, revolve_log_slots(t)));
            }
            black_box(acc)
        },
    )?;
    log_scaling(&zero_rep);
    zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Fail-closed negative control B: O(n^2) loop triggers WorkLimitExceeded (> 10.5x).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_on2_insns",
        64,
        SAMPLES,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x9e37_79b9);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[revolve_pmu] neg_ctrl_quadratic_on2_insns rejected: {ratio:.2}x");
            assert!(ratio > HARD_LIMIT_RATIO);
        }
        other => {
            return Err(format!("expected WorkLimitExceeded for O(n^2), got {other:?}").into());
        }
    }
    Ok(())
}
