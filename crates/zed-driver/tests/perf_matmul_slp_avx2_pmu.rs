//! Strict-IEEE 2-Wide/4-Wide SIMD Dot-Product, Transposed Matmul & Contiguous
//! `f64`/`i64` Vector Lowering (`ssa_slp/**` & `ssa_vec_backends/**`):
//! - CLIF `f64x2` vector load/mul/add verification & `@cryptosafe` isolation
//! - 4-way `< 1 MB` stripped ELF bit-exact IEEE-754 parity under `ZED_RT_ASSERT_UNIQUE=1`
//! - Core-0 hardware-PMU `1x -> 8x` scaling (`ExpectZero` heap) + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig,
    JitModule, LinkConfig, OptLevel, emit_module_object, inspect_module_codegen, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SLP_KERNELS_SRC: &str = r#"
make_vec(n: int, bias: f64) -> [f64] = loop i {
    initial .xs: [f64] = [];
    while i < n;
    v = if (i mod 2) == 0 then bias + 0.25 else bias - 0.125;
    xs' = xs.push(v);
}.xs;

dot_unrolled4(a: [f64], b: [f64], n: int) -> f64 = loop {
    initial .k = 0;
    initial .acc = 0.0;
    while k + 3 < n;
    a0 = a[k] else #outOfBounds -> 0.0;
    a1 = a[k + 1] else #outOfBounds -> 0.0;
    a2 = a[k + 2] else #outOfBounds -> 0.0;
    a3 = a[k + 3] else #outOfBounds -> 0.0;
    b0 = b[k] else #outOfBounds -> 0.0;
    b1 = b[k + 1] else #outOfBounds -> 0.0;
    b2 = b[k + 2] else #outOfBounds -> 0.0;
    b3 = b[k + 3] else #outOfBounds -> 0.0;
    acc' = (((acc + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3;
    k' = k + 4;
}.acc;

dot_unrolled4_bce(a: [f64], b: [f64]) -> f64 = loop {
    initial .k = 0;
    initial .acc = 0.0;
    while k + 3 < a.len && k + 3 < b.len;
    a0 = a[k] else #outOfBounds -> 0.0;
    a1 = a[k + 1] else #outOfBounds -> 0.0;
    a2 = a[k + 2] else #outOfBounds -> 0.0;
    a3 = a[k + 3] else #outOfBounds -> 0.0;
    b0 = b[k] else #outOfBounds -> 0.0;
    b1 = b[k + 1] else #outOfBounds -> 0.0;
    b2 = b[k + 2] else #outOfBounds -> 0.0;
    b3 = b[k + 3] else #outOfBounds -> 0.0;
    acc' = (((acc + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3;
    k' = k + 4;
}.acc;

matmul_t_rect(a: [f64], bt: [f64], rows: int, cols: int) -> f64 = loop i {
    initial .tr = 0.0;
    while i < rows;
    row_a = i * cols;
    row_b = i * cols;
    cell = loop {
        initial .k = 0;
        initial .s = 0.0;
        while k + 3 < cols;
        a0 = a[row_a + k] else #outOfBounds -> 0.0;
        a1 = a[row_a + (k + 1)] else #outOfBounds -> 0.0;
        a2 = a[row_a + (k + 2)] else #outOfBounds -> 0.0;
        a3 = a[row_a + (k + 3)] else #outOfBounds -> 0.0;
        b0 = bt[row_b + k] else #outOfBounds -> 0.0;
        b1 = bt[row_b + (k + 1)] else #outOfBounds -> 0.0;
        b2 = bt[row_b + (k + 2)] else #outOfBounds -> 0.0;
        b3 = bt[row_b + (k + 3)] else #outOfBounds -> 0.0;
        s' = (((s + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3;
        k' = k + 4;
    }.s;
    tr' = tr + cell;
}.tr;

dot_auto(a: [f64], b: [f64], n: int) -> f64 = loop k {
    initial .acc = 0.0;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0;
    vb = b[k] else #outOfBounds -> 0.0;
    acc' = acc + va * vb;
}.acc;

mandel_quad(
    zr0: f64, zi0: f64, cr0: f64, ci0: f64, zr1: f64, zi1: f64, cr1: f64, ci1: f64,
    zr2: f64, zi2: f64, cr2: f64, ci2: f64, zr3: f64, zi3: f64, cr3: f64, ci3: f64,
) -> f64 {
    nr0 = (zr0 * zr0 - zi0 * zi0) + cr0;
    ni0 = (zr0 * zi0 + zr0 * zi0) + ci0;
    nr1 = (zr1 * zr1 - zi1 * zi1) + cr1;
    ni1 = (zr1 * zi1 + zr1 * zi1) + ci1;
    nr2 = (zr2 * zr2 - zi2 * zi2) + cr2;
    ni2 = (zr2 * zi2 + zr2 * zi2) + ci2;
    nr3 = (zr3 * zr3 - zi3 * zi3) + cr3;
    ni3 = (zr3 * zi3 + zr3 * zi3) + ci3;
    ((nr0 * nr0 + ni0 * ni0) + (nr1 * nr1 + ni1 * ni1))
        + ((nr2 * nr2 + ni2 * ni2) + (nr3 * nr3 + ni3 * ni3))
}

main() -> f64 {
    a = make_vec(64, 1.5);
    b = make_vec(64, 0.75);
    dot_unrolled4(a, b, 64) + dot_unrolled4_bce(a, b) + matmul_t_rect(a, b, 8, 8)
        + dot_auto(a, b, 64)
        + mandel_quad(
            0.25, -0.5, 0.1, 0.2, -0.3, 0.4, -0.15, 0.25,
            0.1, 0.2, 0.05, -0.1, -0.2, -0.1, 0.15, 0.05,
        )
}
"#;

const IEEE_AND_CRYPTOSAFE_SRC: &str = r#"
@cryptosafe
secret_pair(a0: f64, b0: f64, a1: f64, b1: f64) -> f64 {
    x0 = a0 * b0 + a0;
    x1 = a1 * b1 + a1;
    (x0 * b0 - a0) + (x1 * b1 - a1)
}

dot_edge_4(a: [f64], b: [f64]) -> f64 {
    a0 = a[0] else #outOfBounds -> 0.0;
    a1 = a[1] else #outOfBounds -> 0.0;
    a2 = a[2] else #outOfBounds -> 0.0;
    a3 = a[3] else #outOfBounds -> 0.0;
    b0 = b[0] else #outOfBounds -> 0.0;
    b1 = b[1] else #outOfBounds -> 0.0;
    b2 = b[2] else #outOfBounds -> 0.0;
    b3 = b[3] else #outOfBounds -> 0.0;
    (((0.0 + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3
}

check_all() -> int {
    // No-FMA contraction: (1 + 2^-27) * (1 - 2^-27) rounds to 1.0 in IEEE-754 f64.
    eps = 1.0 / 134217728.0;
    x = 1.0 + eps;
    y = 1.0 - eps;
    a_fma = [x, x, x, x];
    b_fma = [y, y, y, y];
    p0 = a_fma[0] else #outOfBounds -> 0.0;
    p1 = a_fma[1] else #outOfBounds -> 0.0;
    q0 = b_fma[0] else #outOfBounds -> 0.0;
    q1 = b_fma[1] else #outOfBounds -> 0.0;
    no_fma_ok = if ((p0 * q0) - 1.0) == 0.0 && ((p1 * q1) - 1.0) == 0.0 { 1 } else { 0 };
    s_nz = dot_edge_4([-0.0, -0.0, -0.0, -0.0], [1.0, 1.0, 1.0, 1.0]);
    nz_ok = if s_nz == 0.0 { 1 } else { 0 };
    s_sub = dot_edge_4([1.0e-310, 1.0e-310, 1.0e-310, 1.0e-310], [2.0, 2.0, 2.0, 2.0]);
    sub_ok = if s_sub > 0.0 && s_sub < 1.0e-308 { 1 } else { 0 };
    s_inf = dot_edge_4([1.0 / 0.0, 1.0, 1.0, 1.0], [1.0, 1.0, 1.0, 1.0]);
    inf_ok = if s_inf > 1.0e300 { 1 } else { 0 };
    s_nan = dot_edge_4([0.0 / 0.0, 1.0, 1.0, 1.0], [1.0, 1.0, 1.0, 1.0]);
    nan_ok = if s_nan != s_nan { 1 } else { 0 };
    cs_ok = if secret_pair(1.5, 2.0, 3.0, 4.0) > 0.0 { 1 } else { 0 };
    no_fma_ok * 100000 + nz_ok * 10000 + sub_ok * 1000 + inf_ok * 100 + nan_ok * 10 + cs_ok
}

main() -> int = check_all();
"#;

fn compile_at(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode("slp_matmul.zed", src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

fn call_f64(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<f64, Box<dyn Error>> {
    let out = jit.call_func_owned(fid, ctx, args)?;
    let val = out.as_f64().ok_or("expected f64")?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn assert_linear_zero_alloc(rep: &zed_benchkit::ScalingReport) -> TestRes {
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn slp_clif_vector_emission_and_cryptosafe_isolation() -> TestRes {
    let cu = compile_at(SLP_KERNELS_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let funcs = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        cu.atoms,
        Some(&cu.interner),
        icfg,
    )?;
    for f in &funcs {
        let clif = f.clif.as_str();
        let loads = clif.matches("load.f64x2").count();
        let f64x2_refs = clif.matches("f64x2").count();
        let fmuls = clif.matches("= fmul ").count();
        let fmas = clif.matches("fma").count();
        let blocks = clif.matches("\nblock").count();
        eprintln!(
            "[CLIF FN] {} => ld2={loads} f64x2={f64x2_refs} fmul={fmuls} fma={fmas} blk={blocks}",
            f.name
        );
        assert_eq!(fmas, 0, "strict IEEE function {} must not emit FMA", f.name);
        if matches!(
            f.name.as_str(),
            "dot_unrolled4" | "dot_unrolled4_bce" | "matmul_t_rect"
        ) {
            assert!(
                loads >= 4,
                "expected >= 4 load.f64x2 in {}, got {loads}",
                f.name
            );
            assert!(
                f64x2_refs >= 4,
                "expected >= 4 f64x2 refs in {}, got {f64x2_refs}",
                f.name
            );
            assert!(
                fmuls <= 2,
                "expected <= 2 vectorized fmul ops in {}, got {fmuls}",
                f.name
            );
        }
        if f.name == "mandel_quad" {
            assert!(f64x2_refs >= 4, "expected vectorized mandel_quad");
        }
    }

    let cu_cs = compile_at(IEEE_AND_CRYPTOSAFE_SRC, MiddleEndLevel::Release)?;
    let res_cs = cu_cs.residual().ok_or("missing residual")?;
    let funcs_cs = inspect_module_codegen(
        &res_cs.residual_module,
        &res_cs.residual_rc_plan,
        cu_cs.atoms,
        Some(&cu_cs.interner),
        icfg,
    )?;
    let secret = funcs_cs
        .iter()
        .find(|f| f.name == "secret_pair")
        .ok_or("missing secret_pair")?;
    assert!(
        !secret.clif.contains("f64x2"),
        "@cryptosafe function must not emit f64x2 SIMD"
    );
    Ok(())
}

#[test]
fn slp_four_way_ieee_parity_and_tiny_stripped_elf() -> TestRes {
    for (tag, src, expected) in [
        ("slp_kernels", SLP_KERNELS_SRC, None),
        (
            "slp_ieee_crypto",
            IEEE_AND_CRYPTOSAFE_SRC,
            Some("int:111111"),
        ),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical, "{tag}");
        assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}");
        if let Some(want) = expected {
            assert_eq!(rep.aot_canonical, want, "{tag}");
        }
        assert!(rep.aot_size_bytes <= MAX_STANDALONE_AOT_BYTES, "{tag}");
    }

    let unit = compile_at(SLP_KERNELS_SRC, MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join(format!("zed_slp_avx2_elf_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("slp_kernels_elf");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF leaked debug bytes");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "leaked RPATHs");
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied), "leaked `{}`", sym.name);
        }
    }
    let aot_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(aot_out.status.success());
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn slp_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let unit_rel = compile_at(SLP_KERNELS_SRC, MiddleEndLevel::Release)?;
    let res_rel = unit_rel.residual().ok_or("missing residual")?;
    let jit_rel = JitModule::compile(
        &res_rel.residual_module,
        &res_rel.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit_rel.atoms,
            ..JitConfig::default()
        },
    )?;

    let make_fid = find_func(&unit_rel, "make_vec")?;
    let dot4_fid = find_func(&unit_rel, "dot_unrolled4")?;
    let dot4_bce_fid = find_func(&unit_rel, "dot_unrolled4_bce")?;
    let mm4_fid = find_func(&unit_rel, "matmul_t_rect")?;
    let dot_auto_fid = find_func(&unit_rel, "dot_auto")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w_n = OwnedWord::int(4096);
    let w_b1 = OwnedWord::f64(1.0);
    let w_b2 = OwnedWord::f64(2.0);
    let buf_a = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_n, &w_b1])?;
    let buf_b = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_n, &w_b2])?;

    let rep_dot4 = check_scaling(
        "slp_dot_unrolled4_o_n",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            black_box(call_f64(&jit_rel, dot4_fid, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0))
        },
    )?;
    assert_linear_zero_alloc(&rep_dot4)?;

    let (w_sm, w_lg) = (OwnedWord::int(256), OwnedWord::int(2048));
    let a_sm = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_sm, &w_b1])?;
    let b_sm = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_sm, &w_b2])?;
    let a_lg = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_lg, &w_b1])?;
    let b_lg = jit_rel.call_func_owned(make_fid, &mut ctx, &[&w_lg, &w_b2])?;
    let rep_bce = check_scaling(
        "slp_dot_unrolled4_bce_o_n",
        256,
        5,
        |n| n,
        |&n| {
            let (pa, pb) = if n == 256 {
                (&a_sm, &b_sm)
            } else {
                (&a_lg, &b_lg)
            };
            black_box(call_f64(&jit_rel, dot4_bce_fid, &mut ctx, &[pa, pb]).unwrap_or(0.0))
        },
    )?;
    assert_linear_zero_alloc(&rep_bce)?;

    let w_cols = OwnedWord::int(32);
    let rep_mm4 = check_scaling(
        "slp_matmul_t_rect_rows_o_r",
        8,
        5,
        |r| r as i64,
        |&r| {
            let wr = OwnedWord::int(black_box(r));
            let v = call_f64(&jit_rel, mm4_fid, &mut ctx, &[&buf_a, &buf_b, &wr, &w_cols])
                .unwrap_or(0.0);
            black_box(v)
        },
    )?;
    assert_linear_zero_alloc(&rep_mm4)?;

    let rep_auto = check_scaling(
        "slp_dot_auto_o_n",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v =
                call_f64(&jit_rel, dot_auto_fid, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0);
            black_box(v)
        },
    )?;
    assert_linear_zero_alloc(&rep_auto)?;

    for w in [buf_a, buf_b, a_sm, b_sm, a_lg, b_lg] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");

    let neg_quad = check_scaling(
        "neg_quadratic_slp",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(neg_quad.is_err(), "quadratic work must fail linear scaling");

    let neg_alloc = check_scaling(
        "neg_unexpected_alloc_slp",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation under ExpectZero must fail closed"
    );
    Ok(())
}
