//! P0 AD `vjp` Bug #15 Regression + 4-Way Differential + FD-Oracle +
//! Core-0 Hardware-PMU `1x -> 8x` Scaling Suite for Bounds-Guarded `ArraySet`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 cargo test --profile bench-test -p zed-driver --test fix_ad_vjp_gamma_arrayset_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BSET_SINGLE_AND_OOB: &str = r#"
bset(buf: [f64], idx: int, v: f64) -> [f64] = if idx >= 0 && idx < buf.len {
  buf.set(idx, v) else #outOfBounds -> []
} else { buf };

in_bounds_loss(xs: [f64], v: f64) -> f64 {
  ys = bset(xs, 1, v);
  y0 = ys[0] else #outOfBounds -> 0.0;
  y1 = ys[1] else #outOfBounds -> 0.0;
  y2 = ys[2] else #outOfBounds -> 0.0;
  y0 + y1 + y2
}

oob_loss(xs: [f64], v: f64) -> f64 {
  ys = bset(xs, 9, v);
  y0 = ys[0] else #outOfBounds -> 0.0;
  y1 = ys[1] else #outOfBounds -> 0.0;
  y2 = ys[2] else #outOfBounds -> 0.0;
  y0 + y1 + y2
}

abs_f(x: f64) -> f64 = if x < 0.0 then 0.0 - x else x;

main() -> int {
  xs = [1.5, 2.5, 3.5];
  (y1, g1) = vjp(in_bounds_loss, xs, 10.0, 1.0);
  (dxs1, dv1) = g1;
  g1_0 = dxs1[0] else #outOfBounds -> -99.0;
  g1_1 = dxs1[1] else #outOfBounds -> -99.0;
  g1_2 = dxs1[2] else #outOfBounds -> -99.0;
  (y2, g2) = vjp(oob_loss, xs, 10.0, 1.0);
  (dxs2, dv2) = g2;
  g2_0 = dxs2[0] else #outOfBounds -> -99.0;
  g2_1 = dxs2[1] else #outOfBounds -> -99.0;
  g2_2 = dxs2[2] else #outOfBounds -> -99.0;
  err = abs_f(y1 - 15.0)
    + abs_f(g1_0 - 1.0)
    + abs_f(g1_1 - 0.0)
    + abs_f(g1_2 - 1.0)
    + abs_f(dv1 - 1.0)
    + abs_f(y2 - 7.5)
    + abs_f(g2_0 - 1.0)
    + abs_f(g2_1 - 1.0)
    + abs_f(g2_2 - 1.0)
    + abs_f(dv2 - 0.0);
  if err < 0.000001 then 1 else 0
}
"#;

const NN_LAYER_FD_ORACLE: &str = r#"
bset(buf: [f64], idx: int, v: f64) -> [f64] = if idx >= 0 && idx < buf.len {
  buf.set(idx, v) else #outOfBounds -> []
} else { buf };

bget(buf: [f64], idx: int) -> f64 = buf[idx] else #outOfBounds -> 0.0;

zeros(n: int) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < n;
  out' = out.push(0.0);
}.out;

sum_arr(xs: [f64]) -> f64 = loop i {
  initial .acc = 0.0;
  initial .w = 1.0;
  while i < xs.len;
  acc' = acc + bget(xs, i) * w;
  w' = w + 1.0;
}.acc;

linear_apply(x: [f64], w: [f64], b: [f64], in_f: int, out_f: int) -> [f64] = loop o {
  initial .out: [f64] = zeros(out_f);
  while o < out_f;
  acc = loop j {
    initial .s = bget(b, o);
    while j < in_f;
    s' = s + bget(x, j) * bget(w, o * in_f + j);
  }.s;
  out' = bset(out, o, acc);
}.out;

conv2d_apply(x: [f64], k: [f64], h: int, w: int) -> [f64] {
  oh = h - 1;
  ow = w - 1;
  loop r {
    initial .out: [f64] = zeros(oh * ow);
    while r < oh;
    out' = loop c {
      initial .row: [f64] = out;
      while c < ow;
      v = bget(x, r * w + c) * bget(k, 0)
        + bget(x, r * w + c + 1) * bget(k, 1)
        + bget(x, (r + 1) * w + c) * bget(k, 2)
        + bget(x, (r + 1) * w + c + 1) * bget(k, 3);
      row' = bset(row, r * ow + c, v);
    }.row;
  }.out
}

sqrt_f(a: f64) -> f64 = loop k {
  initial .y = if a > 1.0 then a * 0.5 else 1.0;
  while k < 10;
  y' = 0.5 * (y + a / y);
}.y;

layernorm_apply(x: [f64], g: [f64], b: [f64], nf: f64) -> [f64] {
  n = x.len;
  mean = loop i {
    initial .s = 0.0;
    while i < n;
    s' = s + bget(x, i);
  }.s
    / nf;
  var = loop i {
    initial .s = 0.0;
    while i < n;
    d = bget(x, i) - mean;
    s' = s + d * d;
  }.s
    / nf;
  inv = 1.0 / sqrt_f(var + 0.00001);
  loop i {
    initial .out: [f64] = zeros(n);
    while i < n;
    v = (bget(x, i) - mean) * inv * bget(g, i) + bget(b, i);
    out' = bset(out, i, v);
  }.out
}

rmsnorm_apply(x: [f64], g: [f64], nf: f64) -> [f64] {
  n = x.len;
  ms = loop i {
    initial .s = 0.0;
    while i < n;
    xi = bget(x, i);
    s' = s + xi * xi;
  }.s
    / nf;
  inv = 1.0 / sqrt_f(ms + 0.00001);
  loop i {
    initial .out: [f64] = zeros(n);
    while i < n;
    out' = bset(out, i, bget(x, i) * inv * bget(g, i));
  }.out
}

linear_loss(x: [f64], w: [f64], b: [f64]) -> f64 = sum_arr(linear_apply(x, w, b, 3, 2));

conv2d_loss(x: [f64], k: [f64]) -> f64 = sum_arr(conv2d_apply(x, k, 3, 3));

ln_loss(x: [f64], g: [f64], b: [f64]) -> f64 = sum_arr(layernorm_apply(x, g, b, 3.0));

rms_loss(x: [f64], g: [f64]) -> f64 = sum_arr(rmsnorm_apply(x, g, 3.0));

abs_f(x: f64) -> f64 = if x < 0.0 then 0.0 - x else x;

fd_err(x: [f64], dx: [f64], eps: f64, mode: int) -> f64 = loop i {
  initial .mx = 0.0;
  while i < x.len;
  xp = bset(x, i, bget(x, i) + eps);
  xm = bset(x, i, bget(x, i) - eps);
  w = [0.2, -0.3, 0.4, 0.5, 0.1, -0.2];
  b2 = [0.1, -0.2];
  k = [0.3, -0.4, 0.2, 0.7];
  g3 = [1.1, 0.9, 1.2];
  b3 = [0.05, -0.1, 0.2];
  fp = if mode == 0 { linear_loss(xp, w, b2) } else if mode == 1 { conv2d_loss(xp, k) } else if mode == 2 {
    ln_loss(xp, g3, b3)
  } else { rms_loss(xp, g3) };
  fm = if mode == 0 { linear_loss(xm, w, b2) } else if mode == 1 { conv2d_loss(xm, k) } else if mode == 2 {
    ln_loss(xm, g3, b3)
  } else { rms_loss(xm, g3) };
  fd = (fp - fm) / (2.0 * eps);
  e = abs_f(bget(dx, i) - fd);
  mx' = if e > mx then e else mx;
}.mx;

main() -> int {
  eps = 0.00001;
  x3 = [0.7, -1.2, 0.4];
  w = [0.2, -0.3, 0.4, 0.5, 0.1, -0.2];
  b2 = [0.1, -0.2];
  x9 = [0.5, -0.2, 0.8, 0.1, -0.7, 0.3, 0.9, -0.4, 0.6];
  k = [0.3, -0.4, 0.2, 0.7];
  g3 = [1.1, 0.9, 1.2];
  b3 = [0.05, -0.1, 0.2];
  (_, g_lin) = vjp(linear_loss, x3, w, b2, 1.0);
  (dx_lin, _, _) = g_lin;
  (_, g_conv) = vjp(conv2d_loss, x9, k, 1.0);
  (dx_conv, _) = g_conv;
  (_, g_ln) = vjp(ln_loss, x3, g3, b3, 1.0);
  (dx_ln, _, _) = g_ln;
  (_, g_rms) = vjp(rms_loss, x3, g3, 1.0);
  (dx_rms, _) = g_rms;
  e_lin = fd_err(x3, dx_lin, eps, 0);
  e_conv = fd_err(x9, dx_conv, eps, 1);
  e_ln = fd_err(x3, dx_ln, eps, 2);
  e_rms = fd_err(x3, dx_rms, eps, 3);
  if e_lin < 0.0001 && e_conv < 0.0001 && e_ln < 0.0001 && e_rms < 0.0001 then 1 else 0
}
"#;

const PMU_RC1_BSET_SCALING: &str = r#"
bset(buf: [f64], idx: int, v: f64) -> [f64] = if idx >= 0 && idx < buf.len {
  buf.set(idx, v) else #outOfBounds -> []
} else { buf };

bget(buf: [f64], idx: int) -> f64 = buf[idx] else #outOfBounds -> 0.0;

make_vec(n: int) -> [f64] = loop i {
  initial .out: [f64] = [];
  initial .v = 0.5;
  while i < n;
  out' = out.push(v);
  v' = v + 0.01;
}.out;

bset_4step(xs: [f64], scale: f64) -> [f64] {
  a = bset(xs, 0, scale * 0.25 + 0.5);
  b = bset(a, 1, scale * 0.5 + 0.25);
  c = bset(b, 2, scale * 0.75 + 0.125);
  bset(c, 3, scale * 1.0 + 0.0625)
}

bench_vjp_bset_rc1(n: int) -> f64 {
  xs = make_vec(n);
  dy = make_vec(n);
  (ys, g) = vjp(bset_4step, xs, 1.5, dy);
  (dxs, dscale) = g;
  bget(ys, 0) + dscale + bget(dxs, 0) + bget(dxs, n - 1)
}

bench_scalar_loop(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  initial .step = 0.25;
  while i < n;
  acc' = acc + step;
  step' = step + 0.25;
}.acc;

main() -> int {
  r = bench_vjp_bset_rc1(8);
  if r > 0.0 then 1 else 0
}
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str, level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`").into())
    }

    fn call_i64_to_f64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> f64 {
        let mut err_msg: Option<String> = None;
        let mut out_val = f64::NAN;
        match i64::try_from(n) {
            Ok(v) => {
                let arg = OwnedWord::int(v);
                match self.jit.call_by_name_owned(sym, ctx, &[&arg]) {
                    Ok(out) => {
                        match out.as_ref(&ctx.heap) {
                            Ok(wref) => match wref.as_f64() {
                                Some(f) => out_val = f,
                                None => err_msg = Some("non-f64 JIT result".to_owned()),
                            },
                            Err(e) => err_msg = Some(e.to_string()),
                        }
                        if let Err(e) = ctx.heap.release(out) {
                            err_msg = Some(e.to_string());
                        }
                    }
                    Err(e) => err_msg = Some(e.to_string()),
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        }
        assert_eq!(err_msg, None, "JIT entry call failed");
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trip");
        out_val
    }
}

#[test]
fn four_way_differential_fd_oracle_and_stripped_aot_elf() -> TestRes {
    for (tag, src) in [
        ("bset_single_and_oob", BSET_SINGLE_AND_OOB),
        ("nn_layer_fd_oracle", NN_LAYER_FD_ORACLE),
        ("pmu_rc1_bset_scaling", PMU_RC1_BSET_SCALING),
    ] {
        let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical, "{tag}: pre-PE");
        assert_eq!(
            d.kernel_canonical, d.jit_post_pe_canonical,
            "{tag}: post-PE"
        );
        assert_eq!(d.kernel_canonical, d.aot_canonical, "{tag}: AOT");
        assert_eq!(
            d.kernel_canonical, "int:1",
            "{tag}: expected pass sentinel int:1"
        );
        assert!(
            d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}: AOT >= 1MB"
        );
        println!(
            "[4way:{tag}] canonical={} aot={} B",
            d.aot_canonical, d.aot_size_bytes
        );
    }

    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit =
        compile_source_with_mode("nn_layer_fd_oracle_elf", NN_LAYER_FD_ORACLE, cfg, DotAssign)?;
    let elf_path =
        std::env::temp_dir().join(format!("zed_fix_ad_vjp_gset_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_path);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty(), "0 RPATHs required");
    let run = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    let _ = fs::remove_file(&elf_path);
    assert!(run.status.success(), "AOT ELF failed: {:?}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "int:1");
    println!(
        "[elf_audit:nn_layer_fd_oracle] stripped={} B (< 1 MB) debug=0 B rpaths=0 ZED_RT_ASSERT_UNIQUE=1 stdout=int:1",
        audit.total_bytes
    );
    Ok(())
}

#[test]
fn pmu_scaling_rc1_bytes_vjp_and_negative_controls() -> TestRes {
    let runner = CompiledFn::build("pmu_vjp", PMU_RC1_BSET_SCALING, MiddleEndLevel::Release)?;
    let vjp_sym = runner.sym("bench_vjp_bset_rc1")?;
    let scalar_sym = runner.sym("bench_scalar_loop")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let vjp_rep = check_scaling(
        "ad_vjp_gamma_arrayset_rc1_1x_8x",
        2048,
        5,
        |n| n,
        |&n| {
            let mut vctx = RtContext::new(DEFAULT_STACK_LIMIT);
            black_box(runner.call_i64_to_f64(&mut vctx, vjp_sym, n))
        },
    )?;
    vjp_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    vjp_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = vjp_rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        vjp_rep.work_ratio <= LINEAR_CAP,
        "work {:.2}x",
        vjp_rep.work_ratio
    );
    assert!(br <= LINEAR_CAP, "bytes {:.2}x", br);
    println!(
        "[pmu:vjp_bset_rc1] {:?} work={}->{} ({:.2}x) bytes={}->{} ({:.2}x)",
        vjp_rep.metric,
        vjp_rep.work_small,
        vjp_rep.work_large,
        vjp_rep.work_ratio,
        vjp_rep.bytes_small,
        vjp_rep.bytes_large,
        br
    );

    let scalar_rep = check_scaling(
        "ad_vjp_scalar_zero_alloc_1x_8x",
        64,
        5,
        |n| n,
        |&n| black_box(runner.call_i64_to_f64(&mut ctx, scalar_sym, n)),
    )?;
    scalar_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    scalar_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(scalar_rep.work_ratio <= LINEAR_CAP);
    println!(
        "[pmu:scalar_zero_alloc] metric={:?} work={}->{} ({:.2}x) bytes=0B",
        scalar_rep.metric, scalar_rep.work_small, scalar_rep.work_large, scalar_rep.work_ratio
    );

    // Fail-closed negative control 1: quadratic work must be rejected.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_rejected",
        250,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded rejection, got {quad_err:?}"
    );

    // Fail-closed negative control 2: hidden heap allocation must be rejected.
    let alloc_rep = check_scaling(
        "neg_ctrl_hidden_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "hidden heap allocation must fail BytesExpectation::ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
