//! Pre-v0.0.1 GPU kernel lowering & explicit SIMD codegen soundness audit,
//! 4-way `< 1 MB` stripped AOT ELF parity under `ZED_RT_ASSERT_UNIQUE=1`, and
//! Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::gpu::ozaki::{OzakiSku, default_ozaki_int8_spec, verify_ozaki_cert_with};
use zed_codegen::gpu::tiled::{
    SpirvTiledKind, TiledKernelSpec, compile_cuda_tiled_or_validate_hermetic,
    compile_spirv_tiled_or_validate_hermetic, emit_cuda_tiled_bundle, emit_spirv_tiled_shader,
    validate_tiled_cuda_structure, validate_tiled_spirv_structure,
};
use zed_codegen::gpu::{
    GpuCompileOutcome, GpuPlacementMetadata, GpuTarget, compile_gpu_or_validate_hermetic,
    lower_gpu, lower_gpu_with_placement, probe_gpu_toolchain, validate_gpu_ir_structure,
};
use zed_codegen::simd::{
    FastDivParams, SimdElem, SimdKernelOp, SimdKernelPlan, SimdLowerError, SimdTailMode,
    SimdVecBinOp, compile_simd_kernel_jit, eval_canonical_tree_reduce_ref_f64, eval_slp_ref_f32,
    eval_slp_ref_f64, eval_slp_ref_i32, eval_slp_ref_i64, inspect_simd_kernel_codegen,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, FuncId, ModuleBuilder, PrimOp, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const OZAKI2_CERT: &[u8] = include_bytes!("../../zed-codegen/src/gpu/ozaki2.cert");

fn build_numeric_zir(steps: usize, cs: bool) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, reg, _) = b.begin_function(intr.intern("main"), &[], true, sp)?;
    let ty = EdgeFact::typed(ZirType::Int);
    let (_, mut acc) = b.emit_const(reg, ConstVal::Int(3i64.into()), ty.clone(), sp)?;
    let (_, one) = b.emit_const(reg, ConstVal::Int(1i64.into()), ty.clone(), sp)?;
    for _ in 0..steps {
        let (_, next) = b.emit_prim(reg, PrimOp::Add, &[acc, one], ty.clone(), sp)?;
        acc = next;
    }
    b.set_region_results(reg, &[acc])?;
    b.set_entry(fid);
    let mut z = b.finish();
    if cs {
        z.cryptosafe_funcs.push(FuncId(0));
    }
    Ok((z, intr))
}

fn verify_four_way(tag: &str, src: &str, expected: i64) -> TestRes {
    let cfg = OracleConfig::default();
    let rep = verify_differential_with_mode(tag, src, &cfg, DotAssign)?;
    assert_eq!(
        rep.kernel_canonical,
        format!("int:{expected}"),
        "[{tag}] value"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.kernel_canonical,
        "[{tag}] pre-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.kernel_canonical,
        "[{tag}] post-PE"
    );
    assert_eq!(rep.aot_canonical, rep.kernel_canonical, "[{tag}] aot");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] aot size"
    );

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit_cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let bin = std::env::temp_dir().join(format!("zed_gs_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|b| b <= PREFERRED_RATIO),
        "{} bytes {:?} > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.bytes_ratio
    );
    Ok(())
}

fn slp(
    name: &str,
    elem: SimdElem,
    op: SimdVecBinOp,
    lanes: u8,
    cs: bool,
) -> Result<SimdKernelPlan, SimdLowerError> {
    SimdKernelPlan::new(
        name,
        TargetKind::X86_64Avx2,
        SimdKernelOp::SlpPackedBinOp { elem, op, lanes },
        cs,
        true,
    )
}

#[test]
fn audit_01_gpu_hermetic_lowering_validation_cryptosafe_and_gating() -> TestRes {
    let (z_ok, names_ok) = build_numeric_zir(8, false)?;
    let (z_cs, names_cs) = build_numeric_zir(4, true)?;
    let atoms = AtomTable::default();
    let cert = || Ok(OZAKI2_CERT.to_vec());
    // Fail-closed @cryptosafe isolation on lower_gpu and lower_gpu_with_placement (even 0 offload).
    assert!(lower_gpu(&z_cs, &names_cs, atoms, GpuTarget::Cuda, false, cert).is_err());
    assert!(lower_gpu(&z_cs, &names_cs, atoms, GpuTarget::Spirv, false, cert).is_err());
    let zero_pl = GpuPlacementMetadata::default();
    assert!(
        lower_gpu_with_placement(
            &z_cs,
            &names_cs,
            atoms,
            GpuTarget::Cuda,
            false,
            &zero_pl,
            cert
        )
        .is_err()
    );
    // Hermetic lowering + structural validation + clean toolchain gating for CUDA & SPIR-V.
    let tmp = std::env::temp_dir();
    for (tgt, fname) in [
        (GpuTarget::Cuda, "zed_ah.cu.bin"),
        (GpuTarget::Spirv, "zed_ah.spv"),
    ] {
        let src = lower_gpu(&z_ok, &names_ok, atoms, tgt, false, cert)?;
        let report = validate_gpu_ir_structure(tgt, &src)?;
        assert!(report.line_count > 20 && report.has_ieee_guard);
        let status = probe_gpu_toolchain(tgt);
        let out_p = tmp.join(format!("{fname}_{}", std::process::id()));
        let outcome =
            compile_gpu_or_validate_hermetic(&z_ok, &names_ok, atoms, tgt, false, &out_p, cert)?;
        if status.available {
            assert!(matches!(outcome, GpuCompileOutcome::Compiled { .. }));
            let _ = fs::remove_file(&out_p);
        } else {
            assert!(matches!(
                outcome,
                GpuCompileOutcome::HermeticValidatedOnly { missing_tools: ref m, .. } if !m.is_empty()
            ));
        }
    }

    assert!(validate_gpu_ir_structure(GpuTarget::Spirv, "").is_err());
    assert!(validate_gpu_ir_structure(GpuTarget::Spirv, "#version 450 { ").is_err());
    assert!(validate_gpu_ir_structure(GpuTarget::Cuda, "void main() }{").is_err());
    assert!(validate_gpu_ir_structure(GpuTarget::Cuda, "int main() { return 0; }").is_err());
    // Tiled CUDA & SPIR-V hermetic validation + toolchain gating.
    let oz_spec = default_ozaki_int8_spec(OzakiSku::AmpereSm86);
    let oz = verify_ozaki_cert_with(&oz_spec, || Ok(OZAKI2_CERT.to_vec()))?;
    let spec = TiledKernelSpec::default();
    let cu_bundle = emit_cuda_tiled_bundle(&spec, &oz)?;
    assert!(validate_tiled_cuda_structure(&cu_bundle)?.has_ieee_guard);
    let cu_out = tmp.join(format!("zed_at_{}.bin", std::process::id()));
    let _ = compile_cuda_tiled_or_validate_hermetic(&cu_bundle, &cu_out)?;
    let spv_src = emit_spirv_tiled_shader(&spec, SpirvTiledKind::TiledGemmF32, None)?;
    assert!(validate_tiled_spirv_structure(&spv_src)?.has_ieee_guard);
    let spv_out = tmp.join(format!("zed_at_{}.spv", std::process::id()));
    let _ = compile_spirv_tiled_or_validate_hermetic(&spv_src, &spv_out)?;
    for p in [&cu_out, &spv_out] {
        let _ = fs::remove_file(p);
    }

    assert!(validate_tiled_cuda_structure("").is_err());
    assert!(validate_tiled_spirv_structure("void main(){}").is_err());
    Ok(())
}

#[test]
fn audit_02_simd_vec_primitives_f64x2_i64x2_f32x4_soundness() -> TestRes {
    // 1. f64x2 strict IEEE-754 Div (0/0 -> NaN, 1/0 -> +inf, -7.5/-0.0 -> +inf)
    let f64_div = slp(
        "audit_f64x2_div",
        SimdElem::F64,
        SimdVecBinOp::Div,
        4,
        false,
    )?;
    assert!(
        inspect_simd_kernel_codegen(&f64_div, OptLevel::Speed)?
            .clif
            .contains("fdiv")
    );
    let (l64, r64) = ([9.0_f64, 1.0, 0.0, -7.5], [2.0_f64, 0.0, 0.0, -0.0]);
    let (mut g64, mut e64) = ([0.0_f64; 4], [0.0_f64; 4]);
    compile_simd_kernel_jit(&f64_div, OptLevel::Speed)?.exec_slp_f64(&l64, &r64, &mut g64)?;
    eval_slp_ref_f64(SimdVecBinOp::Div, &l64, &r64, &mut e64);
    assert!(
        g64.into_iter()
            .zip(e64)
            .all(|(g, e)| g.is_nan() == e.is_nan() && (e.is_nan() || g.to_bits() == e.to_bits()))
    );

    let f32_div = slp(
        "audit_f32x4_div",
        SimdElem::F32,
        SimdVecBinOp::Div,
        4,
        false,
    )?;
    let (l32, r32) = ([15.0_f32, -3.5, 1.0, 0.0], [4.0_f32, 0.5, 0.0, 0.0]);
    let (mut g32, mut e32) = ([0.0_f32; 4], [0.0_f32; 4]);
    compile_simd_kernel_jit(&f32_div, OptLevel::Speed)?.exec_slp_f32(&l32, &r32, &mut g32)?;
    eval_slp_ref_f32(SimdVecBinOp::Div, &l32, &r32, &mut e32);
    assert!(
        g32.into_iter()
            .zip(e32)
            .all(|(g, e)| g.is_nan() == e.is_nan() && (e.is_nan() || g.to_bits() == e.to_bits()))
    );
    // 3. i64x2 & i32x4 constant-time @cryptosafe BitAnd / BitOr / BitXor
    for op in [
        SimdVecBinOp::BitAnd,
        SimdVecBinOp::BitOr,
        SimdVecBinOp::BitXor,
    ] {
        let li = [0x0123_4567_89ab_cdef_i64, -1, 0, i64::MIN];
        let ri = [0x0f0f_0f0f_0f0f_0f0f_i64, 0x5555_5555, -7, i64::MAX];
        let (mut gi, mut ei) = ([0i64; 4], [0i64; 4]);
        compile_simd_kernel_jit(
            &slp("i64_bit", SimdElem::I64, op, 4, true)?,
            OptLevel::Speed,
        )?
        .exec_slp_i64(&li, &ri, &mut gi)?;
        eval_slp_ref_i64(op, &li, &ri, &mut ei);
        assert_eq!(gi, ei);

        let l3 = [0x1234_5678_i32, -1, 0, i32::MIN];
        let r3 = [0x0f0f_0f0f_i32, 0x5555_5555, -9, i32::MAX];
        let (mut g3, mut e3) = ([0i32; 4], [0i32; 4]);
        compile_simd_kernel_jit(
            &slp("i32_bit", SimdElem::I32, op, 4, true)?,
            OptLevel::Speed,
        )?
        .exec_slp_i32(&l3, &r3, &mut g3)?;
        eval_slp_ref_i32(op, &l3, &r3, &mut e3);
        assert_eq!(g3, e3);
    }

    assert!(matches!(
        slp("bad_i64_div", SimdElem::I64, SimdVecBinOp::Div, 2, false),
        Err(SimdLowerError::UnsupportedVecBinOp { .. })
    ));
    assert!(matches!(
        slp("bad_f64_xor", SimdElem::F64, SimdVecBinOp::BitXor, 2, false),
        Err(SimdLowerError::UnsupportedVecBinOp { .. })
    ));
    assert!(matches!(
        slp("bad_cs_f64", SimdElem::F64, SimdVecBinOp::Div, 2, true),
        Err(SimdLowerError::CryptosafeFloatForbidden { .. })
    ));
    // 5. Canonical tree reduction bit-exact IEEE-754 parity on non-associative magnitudes
    let red_plan = SimdKernelPlan::new(
        "audit_tree_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F64,
        },
        false,
        true,
    )?;
    let vals = [1e16_f64, 1.0, -1e16, 1.0, 0.25, -0.125, 1e-12, 2.0, -0.0];
    let got_sum = compile_simd_kernel_jit(&red_plan, OptLevel::Speed)?.exec_reduce_f64(&vals)?;
    assert_eq!(
        got_sum.to_bits(),
        eval_canonical_tree_reduce_ref_f64(&vals).to_bits()
    );
    Ok(())
}

#[test]
fn audit_03_four_way_parity_aot_elf_under_1mb() -> TestRes {
    let ieee_src = concat!(
        "main() -> int { a = 1e16; b = 1.0; c = (a + b) - a; ",
        "d = (a - a) + b; if c == 0.0 && d == 1.0 then 73 else 0 }\n"
    );
    verify_four_way("ieee754_order", ieee_src, 73)?;
    let cs_src = concat!(
        "@cryptosafe\nct_mix(a: int, b: int) -> int { x = a * 3 + b * 5; ",
        "y = x - b; y + a }\nmain() -> int = ct_mix(19, 11);\n"
    );
    verify_four_way("cryptosafe_ct_mix", cs_src, 120)
}

#[test]
fn audit_04_pmu_1x_to_8x_scaling_gpu_and_simd() -> TestRes {
    let tgt = TargetKind::X86_64Avx2;
    // 1. SIMD f64x2 MapAffine hot kernel: O(N) RetiredInstructions, 0 heap bytes
    let map_op = SimdKernelOp::MapAffine {
        elem: SimdElem::F64,
        scale_bits: 1.5_f64.to_bits(),
        bias_bits: (-0.25_f64).to_bits(),
        tail: SimdTailMode::ScalarEpilogue,
    };
    let k_map = compile_simd_kernel_jit(
        &SimdKernelPlan::new("pmu_f64x2_map", tgt, map_op, false, true)?,
        OptLevel::Speed,
    )?;
    let rep_map = check_scaling(
        "simd_f64x2_map_affine_exec",
        4096,
        32768,
        |n| {
            (
                (0..n)
                    .map(|i| (i as f64) * 0.125 - 10.0)
                    .collect::<Vec<_>>(),
                RefCell::new(vec![0.0_f64; n]),
            )
        },
        |(src, dst)| {
            let mut d = dst.borrow_mut();
            black_box((k_map.exec_unary_f64(src, &mut d).is_ok(), d[0]));
        },
    )?;
    assert_linear(&rep_map, BytesExpectation::ExpectZero)?;

    // 2. SIMD i64 FastDivLoop (zero sdiv/idiv): O(N) RetiredInstructions, 0 heap bytes
    let fd_op = SimdKernelOp::FastDivLoop {
        params: FastDivParams::compute(7)?,
    };
    let k_fd = compile_simd_kernel_jit(
        &SimdKernelPlan::new("pmu_i64_fastdiv", tgt, fd_op, true, true)?,
        OptLevel::Speed,
    )?;
    let rep_fd = check_scaling(
        "simd_i64_fastdiv_exec",
        4096,
        32768,
        |n| {
            (
                (0..n as i64).map(|i| i * 13 - 5000).collect::<Vec<_>>(),
                RefCell::new(vec![0i64; n]),
                RefCell::new(vec![0i64; n]),
            )
        },
        |(src, q, r)| {
            let (mut qb, mut rb) = (q.borrow_mut(), r.borrow_mut());
            black_box((
                k_fd.exec_fastdiv_i64(src, &mut qb, &mut rb).is_ok(),
                qb[0],
                rb[0],
            ));
        },
    )?;
    assert_linear(&rep_fd, BytesExpectation::ExpectZero)?;

    // 3. GPU SPIR-V hermetic lowering + structural validation: O(N) work + MustAllocate linear bytes
    let atoms = AtomTable::default();
    let rep_gpu = check_scaling(
        "gpu_spirv_lower_and_validate",
        256,
        2048,
        |n| build_numeric_zir(n, false).ok(),
        |opt_pair| {
            if let Some((z, names)) = opt_pair
                && let Ok(src) = lower_gpu(z, names, atoms, GpuTarget::Spirv, false, || {
                    Ok(OZAKI2_CERT.to_vec())
                })
            {
                black_box((
                    src.len(),
                    validate_gpu_ir_structure(GpuTarget::Spirv, &src).ok(),
                ));
            }
        },
    )?;
    assert_linear(&rep_gpu, BytesExpectation::MustAllocate)
}

#[test]
fn audit_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    let err_w = quad.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "neg_ctrl_zero_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
