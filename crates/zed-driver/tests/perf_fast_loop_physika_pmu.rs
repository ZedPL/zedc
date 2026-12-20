//! End-to-end Physika / N-body / `spectral_norm` fast-loop verification (`0` `unsafe`):
//! CLIF IR (`0` hot-loop calls, `F64X2` SIMD), 4-way `< 1 MB` ELF parity (`live_objects() == 0`),
//! Core-0 `zed_benchkit` PMU `1x -> 8x` scaling, Before/After speedup, and negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
    measure_with_threads,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitArg, JitConfig, JitModule,
    OptLevel, check_standalone_elf, inspect_module_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CleanDrop(RtContext, OwnedWord);

impl Drop for CleanDrop {
    fn drop(&mut self) {
        let out = std::mem::replace(&mut self.1, OwnedWord::int(0));
        assert!(self.0.heap.release(out).is_ok());
        assert_eq!(self.0.heap.live_objects(), 0);
    }
}

const PHYSIKA_E2E_SRC: &str = r#"
mk_f64_arr(n: int, base: f64) -> [f64] = loop i {
  initial .out: [f64] = []; while i < n; out' = out.push(base + f64(i) * 0.125);
}.out;
physika_1d_soa(
  px: [f64], py: [f64], pz: [f64], vx: [f64], vy: [f64], vz: [f64], fx: [f64], inv_m: [f64], dt: f64
) -> int {
  n = px.len;
  st = loop i {
    initial .px: [f64] = px; initial .py: [f64] = py; initial .pz: [f64] = pz;
    initial .vx: [f64] = vx; initial .vy: [f64] = vy; initial .vz: [f64] = vz;
    while i < px.len;
    im = inv_m[i] else #outOfBounds -> 0.0; fxi = fx[i] else #outOfBounds -> 0.0;
    nvx = (vx[i] else #outOfBounds -> 0.0) + fxi * im * dt;
    nvy = (vy[i] else #outOfBounds -> 0.0) + (fxi * 0.5) * im * dt;
    nvz = (vz[i] else #outOfBounds -> 0.0) - (fxi * 0.25) * im * dt;
    npx = px[i] + nvx * dt;
    npy = (py[i] else #outOfBounds -> 0.0) + nvy * dt;
    npz = (pz[i] else #outOfBounds -> 0.0) + nvz * dt;
    vx' = vx.set(i, nvx) else #outOfBounds -> vx; vy' = vy.set(i, nvy) else #outOfBounds -> vy;
    vz' = vz.set(i, nvz) else #outOfBounds -> vz;
    px' = px.set(i, npx); py' = py.set(i, npy) else #outOfBounds -> py;
    pz' = pz.set(i, npz) else #outOfBounds -> pz; };
  s = (st.px[0] else #outOfBounds -> 0.0) + (st.py[n - 1] else #outOfBounds -> 0.0)
    + (st.pz[0] else #outOfBounds -> 0.0);
  int(s * 1000.0) else #notFinite -> 0
}
stencil_len_minus_1(xs: [f64]) -> f64 = loop i {
  initial .acc: f64 = 0.0; while i < xs.len - 1;
  acc' = acc + (xs[i + 1] - xs[i]);
}.acc;
tri_pair_2d(xs: [f64], ys: [f64], m: int, k: int) -> int {
  s = loop i { initial .tot: f64 = 0.0; while i < m;
    row = loop j { initial .acc: f64 = 0.0; while j <= k;
      yv = (ys[j] else #outOfBounds -> 0.0) + (ys[j + 1] else #outOfBounds -> 0.0);
      acc' = acc + (if j >= i { (xs[i] else #outOfBounds -> 0.0) * yv } else { 0.0 });
    }.acc; tot' = tot + row;
  }.tot;
  b = loop i { initial .z: f64 = 0.0; while i < m;
    z' = z + loop j { initial .u: f64 = 0.0; while j < 2; u' = u + (xs[i + j] else #_ -> 0.0); }.u
      + f64(loop l { initial .v: int = 0; while l < 2; v' = v + l; }.v);
  }.z;
  c = loop i { initial .z: int = 0; while i < m;
    z' = z + loop j { initial .u: int = 0; while j < m; u' = u + i + j; }.u; }.z;
  d = loop i { initial .z: f64 = 0.0; while i < m;
    w = loop j { initial .a: [f64] = ys; while j < 1; a' = a.set(j, 1.0) else #_ -> a; }.a;
    z' = z + (w[0] else #_ -> 0.0); }.z;
  int((s + b + d) * 100.0) + c else #notFinite -> 0
}
physika_2d_aabb_band(
  min_x: [f64], max_x: [f64], min_y: [f64], max_y: [f64], min_z: [f64], max_z: [f64],
  m_rows: int, n_cols: int
) -> int {
  hits = loop i {
    initial .tot: f64 = 0.0; while i < m_rows;
    ax0 = min_x[i] else #outOfBounds -> 0.0; ax1 = max_x[i] else #outOfBounds -> 0.0;
    ay0 = min_y[i] else #outOfBounds -> 0.0; ay1 = max_y[i] else #outOfBounds -> 0.0;
    az0 = min_z[i] else #outOfBounds -> 0.0; az1 = max_z[i] else #outOfBounds -> 0.0;
    row = loop j {
      initial .cnt: f64 = 0.0; while j < n_cols;
      bx0 = min_x[j] else #outOfBounds -> 0.0; bx1 = max_x[j] else #outOfBounds -> 0.0;
      by0 = min_y[j] else #outOfBounds -> 0.0; by1 = max_y[j] else #outOfBounds -> 0.0;
      bz0 = min_z[j] else #outOfBounds -> 0.0; bz1 = max_z[j] else #outOfBounds -> 0.0;
      h = if ax0 <= bx1 && bx0 <= ax1 && ay0 <= by1 && by0 <= ay1 && az0 <= bz1 && bz0 <= az1 {
        1.0 } else { 0.0 };
      cnt' = cnt + h; }.cnt;
    tot' = tot + row; }.tot;
  int(hits) else #notFinite -> -1
}
nbody_2d_forces(
  px: [f64], py: [f64], pz: [f64], mass: [f64], fx: [f64], fy: [f64], fz: [f64],
  m_rows: int, n_cols: int, dt: f64
) -> int {
  res = loop i {
    initial .fx: [f64] = fx; initial .fy: [f64] = fy; initial .fz: [f64] = fz; while i < m_rows;
    xi = px[i] else #outOfBounds -> 0.0; yi = py[i] else #outOfBounds -> 0.0; zi = pz[i] else #_ -> 0.0;
    acc = loop j {
      initial .ax: f64 = 0.0; initial .ay: f64 = 0.0; initial .az: f64 = 0.0; while j < n_cols;
      dx = (px[j] else #outOfBounds -> 0.0) - xi; dy = (py[j] else #outOfBounds -> 0.0) - yi;
      dz = (pz[j] else #outOfBounds -> 0.0) - zi;
      inv_r = 1.0 / sqrt(dx * dx + dy * dy + dz * dz + 0.01);
      inv_r3 = inv_r * inv_r * inv_r * (mass[j] else #outOfBounds -> 0.0);
      ax' = ax + dx * inv_r3; ay' = ay + dy * inv_r3; az' = az + dz * inv_r3;
    };
    nfx = (fx[i] else #outOfBounds -> 0.0) + acc.ax * dt;
    nfy = (fy[i] else #outOfBounds -> 0.0) + acc.ay * dt;
    nfz = (fz[i] else #outOfBounds -> 0.0) + acc.az * dt;
    fx' = fx.set(i, nfx) else #outOfBounds -> fx; fy' = fy.set(i, nfy) else #outOfBounds -> fy;
    fz' = fz.set(i, nfz) else #outOfBounds -> fz; };
  s = (res.fx[0] else #outOfBounds -> 0.0) + (res.fy[0] else #outOfBounds -> 0.0)
    + (res.fz[0] else #outOfBounds -> 0.0);
  int(s * 10000.0) else #notFinite -> 0
}
spectral_norm_matvec(u: [f64], out: [f64], m_rows: int, n_cols: int) -> int {
  w = loop i {
    initial .out: [f64] = out; while i < m_rows;
    s = loop j {
      initial .acc: f64 = 0.0; while j < n_cols;
      ij = i + j; denom = ((ij * (ij + 1)) div 2) + i + 1;
      acc' = acc + (u[j] else #outOfBounds -> 0.0) / f64(denom); }.acc;
    out' = out.set(i, s) else #outOfBounds -> out; }.out;
  tot = (w[0] else #outOfBounds -> 0.0) + (w[m_rows - 1] else #outOfBounds -> 0.0);
  int(tot * 100000.0) else #notFinite -> 0
}
cov_h(v: f64, k: int) -> f64 = if k <= 0 { v + 1.0 } else { cov_h(v + 0.5, k - 1) };
cov_2d_const_bound(xs: [f64], ys: [f64]) -> int {
  s = loop i { initial .acc: f64 = 0.0; while i < 4; xi = xs[i] else #outOfBounds -> 0.0;
    acc' = loop j { initial .a: f64 = acc; while j < 4;
      a' = a + xi * (ys[j] else #outOfBounds -> 0.0); }.a; }.acc;
  int(s * 10.0) else #notFinite -> 0
}
cov_2d_rejects(xs: [f64], n: int) -> int {
  s = loop i { initial .acc: f64 = 0.0; while i < n; xi = xs[i] else #outOfBounds -> 0.0;
    acc' = loop j { initial .a: f64 = acc; while j < n; a' = a + cov_h(xi, 1); }.a; }.acc;
  int(s * 10.0) else #notFinite -> 0
}
@cryptosafe
cs_isolated_sum(xs: [int], n: int) -> int = loop i {
  initial .acc: int = 0; while i < n; acc' = acc + (xs[i] else #outOfBounds -> 0);
}.acc;
main() -> int {
  r1 = physika_1d_soa(
    [1.0, 2.0, 3.0, 4.0], [0.5, 1.5, 2.5, 3.5], [-1.0, -2.0, -3.0, -4.0],
    [0.1, 0.2, 0.3, 0.4], [0.0, -0.1, -0.2, -0.3], [0.5, 0.5, 0.5, 0.5],
    [2.0, 4.0, 6.0, 8.0], [1.0, 0.5, 0.25, 0.125], 0.125
  );
  st_d = int(stencil_len_minus_1(mk_f64_arr(5, 1.0)) * 10.0) else #notFinite -> 0;
  r2 = physika_2d_aabb_band(
    [0.0, 0.5, 3.0, 0.2, 0.1], [1.0, 1.5, 4.0, 1.2, 1.1], [0.0, 0.2, 3.0, 0.1, 0.3],
    [1.0, 1.2, 4.0, 1.1, 1.3], [0.0, 0.0, 3.0, 0.0, 0.0], [1.0, 1.0, 4.0, 1.0, 1.0], 5, 5
  ) + tri_pair_2d(mk_f64_arr(5, 1.0), mk_f64_arr(5, 0.5), 5, 3);
  r3 = nbody_2d_forces(
    [0.0, 1.0, 2.0, 3.0, 4.0], [0.0, 0.5, 1.0, 1.5, 2.0], [0.0, -0.5, -1.0, -1.5, -2.0],
    [1.0, 2.0, 1.5, 0.5, 1.25], [0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0], 5, 5, 0.05
  );
  m_all = spectral_norm_matvec([1.0], [0.0], 1, 1) + spectral_norm_matvec([1.0, 2.0], [0.0, 0.0], 2, 2)
    + spectral_norm_matvec([1.0, 2.0, 3.0], [0.0, 0.0, 0.0], 3, 3)
    + spectral_norm_matvec(mk_f64_arr(7, 1.0), mk_f64_arr(7, 0.0), 7, 7);
  sh = [10.0, 20.0, 30.0, 40.0]; sh0 = int(sh[0]) else #notFinite -> 0;
  cow = spectral_norm_matvec(sh, sh, 4, 4) + sh0 + spectral_norm_matvec([1.0, 2.0], [0.0, 0.0], 4, 4);
  nz = 1.0 / (-0.0 + (-0.0)); nan_v = 0.0 / 0.0;
  ieee_ok = if nz < 0.0 && nan_v != nan_v { 100 } else { 0 };
  c1 = cov_2d_const_bound([1.0, 2.0, 3.0, 4.0], [0.5, 1.0, 1.5, 2.0]) + cov_2d_rejects([1.0, 2.0], 2);
  r1 + st_d + r2 * 10 + r3 + m_all + cow + ieee_ok + c1 + cs_isolated_sum([10, 20, 30, 40], 6)
}
"#;

fn verify_zero_hot_loop_calls(label: &str, clif_text: &str) -> Result<(), String> {
    let padded = format!("\n{clif_text}");
    for blk in padded.split("\nblock") {
        let self_loop = blk
            .lines()
            .next()
            .and_then(|l| l.split(['(', ':']).next())
            .map(str::trim)
            .filter(|id| !id.is_empty() && id.chars().all(|c| c.is_ascii_digit()))
            .is_some_and(|id| {
                let tgt = format!("block{id}(");
                blk.lines()
                    .skip(1)
                    .any(|ln| ln.contains("brif") && ln.contains(&tgt))
            });
        if self_loop && blk.lines().any(|ln| ln.trim_start().starts_with("call ")) {
            return Err(format!("{label}: hot self-loop call:\n{blk}"));
        }
    }
    Ok(())
}

fn assert_linear_pmu(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    let (n0, n1, w0, w1, wr) = (
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
    );
    let (b0, b1, br) = (r.bytes_small, r.bytes_large, r.bytes_ratio);
    eprintln!(
        "[physika-pmu] {}: {:?} n={n0}..{n1} work={w0}->{w1} ({wr:.2}x) bytes={b0}->{b1} ({br:?})",
        r.name, r.metric
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 2.5 })?;
    r.assert_bytes(bytes)?;
    assert!(r.work_ratio <= LINEAR_CAP, "{} > cap", r.name);
    Ok(())
}

fn mk_move_args(
    jit: &JitModule,
    mk: SymId,
    c: &mut RtContext,
    len: i64,
    bases: &[f64],
) -> Vec<JitArg<'static>> {
    let lw = OwnedWord::int(len);
    bases
        .iter()
        .map(|&b| {
            let res = jit.call_by_name_owned(mk, c, &[&lw, &OwnedWord::f64(b)]);
            assert!(res.is_ok());
            JitArg::Move(res.unwrap_or_else(|_| OwnedWord::int(0)))
        })
        .collect()
}

fn run_fresh_pmu(
    name: &str,
    n0: usize,
    jit: &JitModule,
    sym: SymId,
    mut build: impl FnMut(usize) -> (RtContext, Vec<JitArg<'static>>),
) -> Result<ScalingReport, BenchError> {
    let r = check_scaling_fresh(name, n0, 5, &mut build, |(mut c, mut args)| {
        let res = jit.call_by_name_move(sym, &mut c, &mut args);
        assert!(res.is_ok());
        let out = res.unwrap_or_else(|_| OwnedWord::int(0));
        black_box(out.as_int());
        CleanDrop(c, out)
    })?;
    assert_linear_pmu(&r, BytesExpectation::ExpectZero)?;
    Ok(r)
}

#[test]
fn physika_clif_ir_zero_hot_loop_calls_f64x2_simd_and_4way_parity() -> TestRes {
    let u = compile_source_with_mode(
        "physika",
        PHYSIKA_E2E_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = u.staged.residual.as_ref().ok_or("missing residual")?;
    let atoms = AtomTable::from_interner(&mut u.interner.clone());
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let funcs = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        atoms,
        Some(&u.interner),
        icfg,
    )?;
    for target in [
        "physika_1d_soa",
        "tri_pair_2d",
        "physika_2d_aabb_band",
        "nbody_2d_forces",
        "spectral_norm_matvec",
    ] {
        let info = funcs
            .iter()
            .find(|f| f.name == target)
            .ok_or("missing fn")?;
        verify_zero_hot_loop_calls(target, &info.clif)?;
        if target == "nbody_2d_forces" {
            assert!(
                info.clif.contains("f64x2"),
                "{target} missing F64X2:\n{}",
                info.clif
            );
        }
    }
    let jout = run_jit(&u, &RunConfig::default(), None)?;
    assert_eq!(jout.live_objects, 0);
    let d =
        verify_differential_with_mode("p4w", PHYSIKA_E2E_SRC, &OracleConfig::default(), DotAssign)?;
    let k = &jout.canonical;
    assert_eq!(
        (
            &d.kernel_canonical,
            &d.jit_pre_pe_canonical,
            &d.jit_post_pe_canonical,
            &d.aot_canonical
        ),
        (k, k, k, k)
    );
    assert!(d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_p = std::env::temp_dir().join(format!("zed_physika_elf_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&u, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    let aot_out = Command::new(&elf_p)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    let _ = fs::remove_file(&elf_p);
    assert!(
        aot_out.status.success()
            && String::from_utf8_lossy(&aot_out.stdout).trim() == d.aot_canonical
    );
    eprintln!(
        "[physika-4way] canonical={} stripped_elf={} B live_objects=0",
        d.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn physika_core0_pmu_1x_to_8x_scaling_speedup_and_negative_controls() -> TestRes {
    let mut u =
        compile_source_with_mode("pmu", PHYSIKA_E2E_SRC, CompileConfig::default(), DotAssign)?;
    let res = u.staged.residual.as_ref().ok_or("missing residual")?;
    let atoms = AtomTable::from_interner(&mut u.interner);
    let mk_j = |pe| {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: pe,
            atoms,
        };
        JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)
    };
    let (jit_fast, jit_base) = (mk_j(true)?, mk_j(false)?);
    let mk = u.interner.intern("mk_f64_arr");
    let s_1d = u.interner.intern("physika_1d_soa");
    let s_aabb = u.interner.intern("physika_2d_aabb_band");
    let s_nbody = u.interner.intern("nbody_2d_forces");
    let s_spec = u.interner.intern("spectral_norm_matvec");
    let (mv_i, mv_f) = (
        |v: usize| JitArg::Move(OwnedWord::int(v as i64)),
        |v: f64| JitArg::Move(OwnedWord::f64(v)),
    );

    let b8 = [1.0, 2.0, 3.0, 0.5, -0.5, 0.25, 1.5, 0.125];
    let b7 = [0.5, 1.0, -0.5, 2.0, 0.0, 0.0, 0.0];
    let b6 = [0.0, 1.0, 0.0, 1.0, 0.0, 1.0];
    let _ = run_fresh_pmu("physika_1d_soa_8arr", 512, &jit_fast, s_1d, |n| {
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut a = mk_move_args(&jit_fast, mk, &mut c, n as i64, &b8);
        a.push(mv_f(0.01));
        (c, a)
    })?;
    let _ = run_fresh_pmu("nbody_2d_forces_7arr_f64x2", 16, &jit_fast, s_nbody, |m| {
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut a = mk_move_args(&jit_fast, mk, &mut c, m.max(64) as i64, &b7);
        a.extend([mv_i(m), mv_i(64), mv_f(0.01)]);
        (c, a)
    })?;
    let r_spec = run_fresh_pmu("spectral_norm_2d_matvec", 16, &jit_fast, s_spec, |m| {
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut a = mk_move_args(&jit_fast, mk, &mut c, 64, &[1.0]);
        a.extend(mk_move_args(&jit_fast, mk, &mut c, m as i64, &[0.0]));
        a.extend([mv_i(m), mv_i(64)]);
        (c, a)
    })?;
    let _ = run_fresh_pmu("physika_2d_aabb_6arr", 16, &jit_fast, s_aabb, |m| {
        let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut a = mk_move_args(&jit_fast, mk, &mut c, m.max(64) as i64, &b6);
        a.extend([mv_i(m), mv_i(64)]);
        (c, a)
    })?;
    let mk_in = |n| {
        (
            RtContext::new(DEFAULT_STACK_LIMIT),
            OwnedWord::int(n as i64),
            OwnedWord::f64(1.0),
        )
    };
    let r_alloc = check_scaling_fresh("mk_arr_alloc", 128, 5, mk_in, |(mut c, lw, bw)| {
        let res = jit_fast.call_by_name_owned(mk, &mut c, &[&lw, &bw]);
        assert!(res.is_ok());
        let out = res.unwrap_or_else(|_| OwnedWord::int(0));
        black_box(out.tag());
        CleanDrop(c, out)
    })?;
    assert_linear_pmu(&r_alloc, BytesExpectation::MustAllocate)?;
    measure_before_after_speedups(&jit_base, &jit_fast, mk, [s_aabb, s_nbody, s_spec])?;
    run_negative_controls(&r_spec)
}

fn measure_before_after_speedups(
    jb: &JitModule,
    jf: &JitModule,
    mk: SymId,
    [sa, sn, ss]: [SymId; 3],
) -> TestRes {
    let (b6, b7, b2) = (
        [0.0, 1.0, 0.0, 1.0, 0.0, 1.0],
        [0.5, 1.0, -0.5, 2.0, 0.0, 0.0, 0.0],
        [1.0, 0.0],
    );
    for (k_name, sym, bases) in [
        ("aabb_128x128", sa, &b6[..]),
        ("nbody_128x128", sn, &b7[..]),
        ("spectral_128x128", ss, &b2[..]),
    ] {
        for (tier, jit) in [("BEFORE_PRE_PE", jb), ("AFTER_POST_PE_2D_F64X2", jf)] {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let mut args = mk_move_args(jf, mk, &mut c, 128, bases);
            args.extend([
                JitArg::Move(OwnedWord::int(128)),
                JitArg::Move(OwnedWord::int(128)),
            ]);
            if sym == sn {
                args.push(JitArg::Move(OwnedWord::f64(0.01)));
            }
            let (res, smp) =
                measure_with_threads(|| jit.call_by_name_move(sym, &mut c, &mut args))?;
            c.heap.release(res?)?;
            assert_eq!(c.heap.live_objects(), 0);
            let (m, w, ns, by) = (smp.metric, smp.work, smp.nanos, smp.bytes);
            eprintln!("[physika-speedup] {k_name} {tier}: {m:?} work={w} nanos={ns} bytes={by}");
        }
    }
    Ok(())
}

fn run_negative_controls(r_zero_sample: &ScalingReport) -> TestRes {
    let quad = |&n: &usize| (0..n * n).fold(0u64, |a, k| black_box(a.wrapping_add(k as u64)));
    let neg_quad = check_scaling("neg_quad", 64, 3, |n| n, quad);
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_const = check_scaling("neg_const", 64, 3, |n| n, |&n| black_box(n & 1))?;
    let const_chk = neg_const.assert_work(WorkExpectation::Linear { min_ratio: 2.5 });
    assert!(matches!(
        const_chk,
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    let alloc_fn = |&n: &usize| black_box((0..n as u64).collect::<Vec<u64>>().len());
    let neg_alloc = check_scaling("neg_alloc", 64, 3, |n| n, alloc_fn)?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_zero_sample.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    let bad_clif = "block2(v1: i64):\n    call fn0(v1)\n    brif v2, block2(v1), block3\n";
    assert!(verify_zero_hot_loop_calls("neg_clif_call", bad_clif).is_err());
    Ok(())
}
