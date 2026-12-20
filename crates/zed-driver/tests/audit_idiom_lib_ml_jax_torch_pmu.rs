//! Idiomatic zero-magic audit for `zed/lib/ml/jax/{linalg,ode,transforms}.zed`,
//! `zed/lib/ml/torch/{autograd,nn,optim,tensor}.zed`, and `zed/lib/ml/llama/{ops,sampler}.zed`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling
//! with fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_ml_pkg_driver(pkg_rel: &str, tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_ml_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let src_dir = repo_root().join(pkg_rel);
    fs::copy(src_dir.join("zed.manifest"), dir.join("zed.manifest"))?;
    for ent in fs::read_dir(&src_dir)? {
        let ent = ent?;
        if ent.path().extension().is_some_and(|e| e == "zed") {
            fs::copy(ent.path(), dir.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_pkg_driver(
        pkg_rel: &str,
        tag: &str,
        entry_src: &str,
        names: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let src = link_ml_pkg_driver(pkg_rel, tag, entry_src)?;
        let unit =
            compile_source_with_mode(tag, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {tag}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_f64_vec(ctx: &mut RtContext, xs: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(xs.len());
    for &x in xs {
        elems.push(OwnedWord::from_scalar(Word::f64(x))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn assert_linear_pmu(label: &str, rep: &ScalingReport) -> TestRes {
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label} work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

fn run_4way_pkg(pkg_rel: &str, tag: &str, entry_src: &str, want: &str) -> TestRes {
    let src = link_ml_pkg_driver(pkg_rel, tag, entry_src)?;
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

#[test]
fn audit_4way_idiom_ml_jax() -> TestRes {
    run_4way_pkg(
        "zed/lib/ml/jax",
        "idiom_ml_jax_4way",
        r#"
import transforms.{get_f64, grad_fd_f64, scan_f64, vmap_f64};
import ode.{odeint_rk4};
import linalg.{cholesky_2d, qr_mgs, solve_spd};
main() -> int {
  vm = vmap_f64((x: f64) -> x * x, [1.0, 2.0, 3.0]);
  (sc_c, sc_ys) = scan_f64((c: f64, x: f64) -> (c + x, c + x), 0.0, [1.0, 2.0, 3.0]);
  df = grad_fd_f64((x: f64) -> x * x, 3.0, 1.0e-5);
  ok_tr = if get_f64(vm, 2) == 9.0 && sc_c == 6.0 && sc_ys.len == 3 && fabs(df - 6.0) < 1.0e-7 then 1 else 0;
  ode_res = odeint_rk4((_t: f64, y: [f64]) -> [-get_f64(y, 0)], [1.0], 0.0, 0.05, 20);
  ok_ode = if fabs(get_f64(ode_res.y_final, 0) - exp(-1.0)) < 1.0e-6 then 1 else 0;
  ok_chol_asym = match cholesky_2d([[4.0, 2.0], [1.0, 3.0]]) { #notPositiveDefinite -> 1, _ -> 0 };
  ok_spd = match solve_spd([[4.0, 2.0], [2.0, 3.0]], [6.0, 5.0]) {
    #dimensionMismatch -> 0,
    #notPositiveDefinite -> 0,
    x -> if fabs(get_f64(x, 0) - 1.0) < 1.0e-9 && fabs(get_f64(x, 1) - 1.0) < 1.0e-9 then 1 else 0,
  };
  ok_qr = match qr_mgs([[1.0, 1.0], [0.0, 1.0]]) {
    #dimensionMismatch -> 0,
    #singularMatrix -> 0,
    qr -> if qr.q.len == 2 && qr.r.len == 2 then 1 else 0,
  };
  ok_tr + ok_ode * 2 + ok_chol_asym * 4 + ok_spd * 8 + ok_qr * 16
}
"#,
        "int:31",
    )
}

#[test]
fn audit_4way_idiom_ml_torch() -> TestRes {
    run_4way_pkg(
        "zed/lib/ml/torch",
        "idiom_ml_torch_4way",
        r#"
import tensor.{Tensor, get_f64, tensor_add, tensor_from_data, tensor_permute, tensor_transpose2d};
import nn.{
  LinearParams,
  conv2d_forward,
  cross_entropy_loss,
  gelu_deriv_f64,
  gelu_f64,
  online_softmax_rows,
  silu_deriv_f64,
  silu_f64,
};
import autograd.{linear_vjp, sdpa_vjp};
import optim.{AdamWConfig, adamw_init, adamw_step};
main() -> int {
  z = Tensor(shape: [], strides: [], offset: 0, data: []);
  a = tensor_from_data([2, 2], [1.0, 2.0, 3.0, 4.0]) else _ -> z;
  b = tensor_from_data([1, 2], [10.0, 20.0]) else _ -> z;
  at = tensor_transpose2d(a) else _ -> a;
  ap = tensor_permute(a, [1, 0]) else _ -> a;
  ab = tensor_add(a, b) else _ -> a;
  ok_t = if at.shape.len == 2 && ap.shape.len == 2 && get_f64(ab.data, 3) == 24.0 then 1 else 0;
  ok_act = if gelu_f64(25.0) == 25.0 && gelu_deriv_f64(-25.0) == 0.0
    && silu_f64(-800.0) == 0.0 && silu_deriv_f64(800.0) == 1.0 then 1 else 0;
  x2d = tensor_from_data([1, 2, 2], [1.0, 2.0, 3.0, 4.0]) else _ -> a;
  k2d = tensor_from_data([1, 1, 2, 2], [1.0, 0.0, 0.0, 1.0]) else _ -> a;
  bias1 = tensor_from_data([1], [0.5]) else _ -> a;
  c2 = conv2d_forward(x2d, k2d, bias1, 1, 0) else _ -> a;
  ce = cross_entropy_loss(a, [1, 1]) else _ -> -1.0;
  sm = online_softmax_rows(a) else _ -> a;
  ok_nn = if fabs(get_f64(c2.data, 0) - 5.5) < 1.0e-9 && ce > 0.0 && sm.data.len == 4 then 1 else 0;
  w = tensor_from_data([2, 2], [1.0, 0.0, 0.0, 1.0]) else _ -> a;
  bi = tensor_from_data([2], [0.0, 0.0]) else _ -> a;
  lg = match linear_vjp(a, LinearParams(weight: w, bias: bi), a) {
    #shapeMismatch -> 0,
    g -> if g.dx.data.len == 4 && g.dw.data.len == 4 && g.db.data.len == 2 then 1 else 0,
  };
  sg = match sdpa_vjp(a, a, a, true, a) {
    #shapeMismatch -> 0,
    g -> if g.dq.data.len == 4 && g.dk.data.len == 4 && g.dv.data.len == 4 then 1 else 0,
  };
  cfg = AdamWConfig(lr: 0.01, beta1: 0.9, beta2: 0.999, eps: 1.0e-8, weight_decay: 0.01);
  ok_opt = match adamw_step(a, a, adamw_init(4), cfg) {
    #shapeMismatch -> 0,
    (p1, st1) -> if st1.step == 1 && get_f64(p1.data, 0) < 1.0 then 1 else 0,
  };
  ok_t + ok_act * 2 + ok_nn * 4 + lg * 8 + sg * 16 + ok_opt * 32
}
"#,
        "int:63",
    )
}

#[test]
fn audit_4way_idiom_ml_llama() -> TestRes {
    run_4way_pkg(
        "zed/lib/ml/llama",
        "idiom_ml_llama_4way",
        r#"
import ops.{gqa_attention, kv_cache_init_checked, kv_cache_update, rms_norm, rope_apply, swiglu_mlp};
import sampler.{SamplerRng, sample_greedy, sample_top_p};
main() -> int {
  rn = rms_norm([3.0, 4.0], [1.0, 1.0], 1.0e-6);
  rp = rope_apply([1.0, 0.0, 0.0, 1.0], 2, 2, 1, 10000.0);
  ok_c = match kv_cache_init_checked(1, 4, 2) {
    #kvCacheTooLarge -> 0,
    c0 -> {
      c1 = kv_cache_update(c0, 0, 0, [1.0, 0.0], [2.0, 3.0]);
      out = gqa_attention([1.0, 0.0], c1, 0, 0, 1, 1, 2);
      if out.len == 2 then 1 else 0
    },
  };
  sw = swiglu_mlp([1.0, 1.0], [1.0, 0.0, 0.0, 1.0], [1.0, 0.0, 0.0, 1.0], [1.0, 0.0, 0.0, 1.0], 2, 2);
  g = sample_greedy([0.1, 2.5, 1.0, 2.5]);
  (tok, _rng1) = sample_top_p([0.1, 2.5, 1.0, 0.2], 0.8, 0.9, SamplerRng(state: 42));
  ok_ops = if rn.len == 2 && rp.len == 4 && ok_c == 1 && sw.len == 2 then 1 else 0;
  ok_smp = if g == 1 && tok >= 0 && tok < 4 then 1 else 0;
  ok_ops + ok_smp * 2
}
"#,
        "int:3",
    )
}

#[test]
fn audit_idiom_ml_pmu_linear_scaling() -> TestRes {
    // 1. O(n) MustAllocate: zed/lib/ml/jax/ode.zed odeint_rk4 (64 -> 512 steps)
    let jax_mod = CompiledMod::compile_pkg_driver(
        "zed/lib/ml/jax",
        "idiom_jax_ode_pmu",
        r#"
import transforms.{get_f64};
import ode.{odeint_rk4};
bench_ode(steps: int[0..]) -> [f64] = odeint_rk4((_t: f64, y: [f64]) -> [-get_f64(y, 0)], [1.0], 0.0, 0.001, steps).y_final;
main() -> int = 0;
"#,
        &["bench_ode"],
    )?;
    let fid_ode = jax_mod.fid("bench_ode")?;
    let rep_ode = check_scaling_fresh(
        "idiom_jax_odeint_rk4_64_to_512",
        64,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&jax_mod.jit, fid_ode, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert_linear_pmu("odeint_rk4", &rep_ode)?;

    // 2. O(n) MustAllocate: zed/lib/ml/torch/optim.zed adamw_step (256 -> 2048 elements)
    let torch_mod = CompiledMod::compile_pkg_driver(
        "zed/lib/ml/torch",
        "idiom_torch_adamw_pmu",
        r#"
import tensor.{Tensor, tensor_from_data};
import optim.{AdamWConfig, adamw_init, adamw_step};
bench_adamw(data: [f64]) -> [f64] {
  n = data.len;
  t = tensor_from_data([n], data) else _ -> Tensor(shape: [], strides: [], offset: 0, data: []);
  cfg = AdamWConfig(lr: 0.01, beta1: 0.9, beta2: 0.999, eps: 1.0e-8, weight_decay: 0.01);
  match adamw_step(t, t, adamw_init(if n >= 0 then n else 0), cfg) {
    #shapeMismatch -> [],
    (p1, _st) -> p1.data,
  }
}
main() -> int = 0;
"#,
        &["bench_adamw"],
    )?;
    let fid_adamw = torch_mod.fid("bench_adamw")?;
    let rep_adamw = check_scaling_fresh(
        "idiom_torch_adamw_256_to_2048",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let xs = alloc_f64_vec(&mut ctx, &vec![0.5; n])
                .unwrap_or_else(|e| unreachable!("alloc_f64_vec failed: {e:?}"));
            (ctx, xs)
        },
        |(mut ctx, xs)| {
            let tag = call_and_release(&torch_mod.jit, fid_adamw, &mut ctx, &[&xs]);
            assert!(ctx.heap.release(xs).is_ok());
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert_linear_pmu("adamw_step", &rep_adamw)?;

    // 3. O(n) MustAllocate: zed/lib/ml/llama/ops.zed rms_norm (256 -> 2048 elements)
    let llama_mod = CompiledMod::compile_pkg_driver(
        "zed/lib/ml/llama",
        "idiom_llama_rmsnorm_pmu",
        r#"
import ops.{rms_norm};
bench_rms(x: [f64], w: [f64]) -> [f64] = rms_norm(x, w, 1.0e-6);
main() -> int = 0;
"#,
        &["bench_rms"],
    )?;
    let fid_rms = llama_mod.fid("bench_rms")?;
    let rep_rms = check_scaling_fresh(
        "idiom_llama_rms_norm_256_to_2048",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let x = alloc_f64_vec(&mut ctx, &vec![1.25; n])
                .unwrap_or_else(|e| unreachable!("alloc_f64_vec failed: {e:?}"));
            let w = alloc_f64_vec(&mut ctx, &vec![1.0; n])
                .unwrap_or_else(|e| unreachable!("alloc_f64_vec failed: {e:?}"));
            (ctx, x, w)
        },
        |(mut ctx, x, w)| {
            let tag = call_and_release(&llama_mod.jit, fid_rms, &mut ctx, &[&x, &w]);
            assert!(ctx.heap.release(x).is_ok());
            assert!(ctx.heap.release(w).is_ok());
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert_linear_pmu("rms_norm", &rep_rms)
}

#[test]
fn audit_idiom_ml_o1_and_negative_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 4. O(1) ExpectZero: zed/lib/ml/torch/nn.zed scalar gelu_f64 + silu_deriv_f64
    let nn_mod = CompiledMod::compile_pkg_driver(
        "zed/lib/ml/torch",
        "idiom_nn_act_o1",
        r#"
import nn.{gelu_f64, silu_deriv_f64};
bench_act_o1(x: f64) -> f64 = gelu_f64(x) + silu_deriv_f64(x);
main() -> int = 0;
"#,
        &["bench_act_o1"],
    )?;
    let fid_act = nn_mod.fid("bench_act_o1")?;
    let x_sm = OwnedWord::from_scalar(Word::f64(0.75))?;
    let x_lg = OwnedWord::from_scalar(Word::f64(-1.25))?;
    let rep_o1 = check_scaling(
        "idiom_torch_nn_act_o1_zero_alloc",
        64,
        3,
        |n| n == 64,
        |&is_sm| {
            let arg = if is_sm { &x_sm } else { &x_lg };
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&nn_mod.jit, fid_act, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_ml_neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 6. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_ml_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}
