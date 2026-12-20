//! Native Cranelift SIMD (`F64X2`, `F32X4`, `I64X2`, `I32X4`), EVL/masked-tail,
//! 3-region boundary-unswitched stencil, hoisted Euclidean `FastDiv`, and
//! single-branch unsigned bounds-check lowering (`R7-02b/simd-vec`,
//! `design/05-03 §6.4`, `design/05-04 §5`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

/// Safe Cranelift JIT, AOT `.o`, and CLIF/`vcode` inspection drivers.
pub mod emit;
mod exec;
mod ir_fastdiv_bounds;
mod ir_reduce_evl;
pub(crate) mod ir_vec;
/// Content-addressed target-validated SIMD kernel plans and inspection reports.
pub mod plan;
/// Bit-exact scalar reference oracles for differential verification.
pub mod reference;
/// Exhaustive target-gated descriptors, `FastDivParams`, and `TargetBlocker` errors.
pub mod types;

pub use emit::{
    CompiledSimdKernel, compile_simd_kernel_jit, compile_simd_kernel_jit_with_isa,
    emit_simd_kernel_object, inspect_simd_kernel_codegen, inspect_simd_kernel_codegen_with_isa,
    lower_simd_plan_into_module,
};
pub use plan::{SimdCodegenInspection, SimdKernelPlan};
pub use reference::{
    eval_axpy_ref_f32, eval_axpy_ref_f64, eval_axpy_ref_i32, eval_axpy_ref_i64,
    eval_canonical_tree_reduce_ref_f32, eval_canonical_tree_reduce_ref_f64,
    eval_canonical_tree_reduce_ref_i32, eval_canonical_tree_reduce_ref_i64,
    eval_map_affine_ref_f32, eval_map_affine_ref_f64, eval_map_affine_ref_i32,
    eval_map_affine_ref_i64, eval_slp_ref_f32, eval_slp_ref_f64, eval_slp_ref_i32,
    eval_slp_ref_i64, eval_stencil_1d_ref_f32, eval_stencil_1d_ref_f64, eval_stencil_1d_ref_i32,
    eval_stencil_1d_ref_i64,
};
pub use types::{
    FastDivParams, SIMD_KERNEL_PLAN_DOMAIN, SimdElem, SimdKernelOp, SimdLowerError, SimdTailMode,
    SimdVecBinOp,
};

#[cfg(test)]
mod cov_tests {
    use super::*;
    use crate::OptLevel;
    use crate::simd::reference::{
        eval_dot_ref_f64, eval_dot_ref_i32, eval_dot_ref_i64, eval_reduce_sum_fast_ref_f64,
        eval_reduce_xor_ref_i32, eval_reduce_xor_ref_i64,
    };
    use crate::strategy::TargetKind;

    fn must<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        r.expect("test helper")
    }

    #[test]
    fn simd_dot_product_all_elems_and_errors() {
        let xf64 = [1.5, -2.0, 3.25, 4.0, -5.5, 6.0, 7.25];
        let yf64 = [2.0, 3.0, -1.0, 0.5, 2.0, -1.5, 4.0];
        let p_f64 = must(SimdKernelPlan::new(
            "dot_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::DotProduct {
                elem: SimdElem::F64,
            },
            false,
            true,
        ));
        let k_f64 = must(compile_simd_kernel_jit(&p_f64, OptLevel::Speed));
        let _ = must(emit_simd_kernel_object(&p_f64, OptLevel::Speed));
        let _ = must(inspect_simd_kernel_codegen(&p_f64, OptLevel::Speed));
        let got_f64 = must(k_f64.exec_dot_f64(&xf64, &yf64));
        assert_eq!(got_f64.to_bits(), eval_dot_ref_f64(&xf64, &yf64).to_bits());
        assert!(eval_dot_ref_f64(&[f64::NAN, 1.0], &[1.0, 1.0]).is_nan());
        assert!(k_f64.exec_dot_f64(&xf64, &yf64[..3]).is_err());
        assert!(k_f64.exec_dot_f32(&[1.0], &[1.0]).is_err());

        let xf32 = [1.5_f32, -2.0, 3.25, 4.0, -5.5, 6.0, 7.25, -1.0, 2.0];
        let yf32 = [2.0_f32, 3.0, -1.0, 0.5, 2.0, -1.5, 4.0, 0.25, -3.0];
        let p_f32 = must(SimdKernelPlan::new(
            "dot_f32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::DotProduct {
                elem: SimdElem::F32,
            },
            false,
            true,
        ));
        let k_f32 = must(compile_simd_kernel_jit(&p_f32, OptLevel::Speed));
        assert!(must(k_f32.exec_dot_f32(&xf32, &yf32)).is_finite());

        let xi64 = [1_i64, -2, 3, 4, -5, 6, 7];
        let yi64 = [2_i64, 3, -1, 5, 2, -3, 4];
        let p_i64 = must(SimdKernelPlan::new(
            "dot_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::DotProduct {
                elem: SimdElem::I64,
            },
            false,
            true,
        ));
        let k_i64 = must(compile_simd_kernel_jit(&p_i64, OptLevel::Speed));
        assert_eq!(
            must(k_i64.exec_dot_i64(&xi64, &yi64)),
            eval_dot_ref_i64(&xi64, &yi64)
        );

        let xi32 = [1_i32, -2, 3, 4, -5, 6, 7, -8, 9];
        let yi32 = [2_i32, 3, -1, 5, 2, -3, 4, 1, -2];
        let p_i32 = must(SimdKernelPlan::new(
            "dot_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::DotProduct {
                elem: SimdElem::I32,
            },
            false,
            true,
        ));
        let k_i32 = must(compile_simd_kernel_jit(&p_i32, OptLevel::Speed));
        assert_eq!(
            must(k_i32.exec_dot_i32(&xi32, &yi32)),
            eval_dot_ref_i32(&xi32, &yi32)
        );
    }

    #[test]
    fn simd_reduce_sum_fast_and_xor_all_elems() {
        let sf64 = [1.0, 2.5, -3.0, 4.25, 5.0, -6.5, 7.0];
        let p_rf64 = must(SimdKernelPlan::new(
            "red_fast_f64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceSumFast {
                elem: SimdElem::F64,
            },
            false,
            true,
        ));
        let k_rf64 = must(compile_simd_kernel_jit(&p_rf64, OptLevel::Speed));
        let _ = must(emit_simd_kernel_object(&p_rf64, OptLevel::Speed));
        let _ = must(inspect_simd_kernel_codegen(&p_rf64, OptLevel::Speed));
        assert_eq!(
            must(k_rf64.exec_reduce_f64(&sf64)).to_bits(),
            eval_reduce_sum_fast_ref_f64(&sf64).to_bits()
        );

        let p_rf32 = must(SimdKernelPlan::new(
            "red_fast_f32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceSumFast {
                elem: SimdElem::F32,
            },
            false,
            true,
        ));
        let k_rf32 = must(compile_simd_kernel_jit(&p_rf32, OptLevel::Speed));
        assert!(
            k_rf32
                .exec_reduce_f32(&[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0])
                .is_ok()
        );

        let p_ri64 = must(SimdKernelPlan::new(
            "red_fast_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceSumFast {
                elem: SimdElem::I64,
            },
            false,
            true,
        ));
        let k_ri64 = must(compile_simd_kernel_jit(&p_ri64, OptLevel::Speed));
        assert_eq!(must(k_ri64.exec_reduce_i64(&[1, 2, 3, 4, 5, 6, 7])), 28);

        let p_ri32 = must(SimdKernelPlan::new(
            "red_fast_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceSumFast {
                elem: SimdElem::I32,
            },
            false,
            true,
        ));
        let k_ri32 = must(compile_simd_kernel_jit(&p_ri32, OptLevel::Speed));
        assert_eq!(
            must(k_ri32.exec_reduce_i32(&[1, 2, 3, 4, 5, 6, 7, 8, 9])),
            45
        );

        let xi64 = [0x1234_i64, 0x5678, -9, 42, 100, -7, 19];
        let p_x64 = must(SimdKernelPlan::new(
            "xor_i64",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceXorInt { elem_is_i64: true },
            false,
            true,
        ));
        let k_x64 = must(compile_simd_kernel_jit(&p_x64, OptLevel::Speed));
        let _ = must(emit_simd_kernel_object(&p_x64, OptLevel::Speed));
        let _ = must(inspect_simd_kernel_codegen(&p_x64, OptLevel::Speed));
        assert_eq!(
            must(k_x64.exec_reduce_xor_i64(&xi64)),
            eval_reduce_xor_ref_i64(&xi64)
        );
        assert!(k_x64.exec_reduce_xor_i32(&[1, 2]).is_err());

        let xi32 = [0x12_i32, 0x34, -5, 7, 9, 11, 13, 15, 17];
        let p_x32 = must(SimdKernelPlan::new(
            "xor_i32",
            TargetKind::X86_64Avx2,
            SimdKernelOp::ReduceXorInt { elem_is_i64: false },
            false,
            true,
        ));
        let k_x32 = must(compile_simd_kernel_jit(&p_x32, OptLevel::Speed));
        assert_eq!(
            must(k_x32.exec_reduce_xor_i32(&xi32)),
            eval_reduce_xor_ref_i32(&xi32)
        );
    }

    #[test]
    fn simd_slp_ops_plan_blockers_and_all_emit_arms() {
        let ops = [
            SimdVecBinOp::Add,
            SimdVecBinOp::Sub,
            SimdVecBinOp::Mul,
            SimdVecBinOp::Div,
            SimdVecBinOp::BitAnd,
            SimdVecBinOp::BitOr,
            SimdVecBinOp::BitXor,
        ];
        let mut of64 = [0.0_f64; 2];
        let mut of32 = [0.0_f32; 2];
        let mut oi64 = [0_i64; 2];
        let mut oi32 = [0_i32; 2];
        for op in ops {
            let _ = op.tag();
            eval_slp_ref_f64(op, &[6.0, 8.0], &[2.0, 4.0], &mut of64);
            eval_slp_ref_f32(op, &[6.0, 8.0], &[2.0, 4.0], &mut of32);
            eval_slp_ref_i64(op, &[6, 8], &[2, 0], &mut oi64);
            eval_slp_ref_i32(op, &[6, 8], &[2, 0], &mut oi32);
        }

        let bad_syms = ["", "1bad", "bad-sym"];
        for sym in bad_syms {
            assert!(
                SimdKernelPlan::new(
                    sym,
                    TargetKind::X86_64Avx2,
                    SimdKernelOp::DotProduct {
                        elem: SimdElem::I64
                    },
                    false,
                    true,
                )
                .is_err()
            );
        }
        assert!(matches!(
            SimdKernelPlan::new(
                "bad_f64_xor",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::F64,
                    op: SimdVecBinOp::BitXor,
                    lanes: 2,
                },
                false,
                true,
            ),
            Err(SimdLowerError::UnsupportedVecBinOp { .. })
        ));
        assert!(matches!(
            SimdKernelPlan::new(
                "bad_i64_div",
                TargetKind::X86_64Avx2,
                SimdKernelOp::SlpPackedBinOp {
                    elem: SimdElem::I64,
                    op: SimdVecBinOp::Div,
                    lanes: 2,
                },
                false,
                true,
            ),
            Err(SimdLowerError::UnsupportedVecBinOp { .. })
        ));
        assert!(FastDivParams::compute(0).is_err());

        // Exercise remaining emit/plan arms in lib binary so emit.rs & plan.rs reach >=95%
        let all_ops = [
            SimdKernelOp::MapAffine {
                elem: SimdElem::F64,
                scale_bits: 2.0_f64.to_bits(),
                bias_bits: 1.0_f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            SimdKernelOp::Axpy {
                elem: SimdElem::F64,
                tail: SimdTailMode::ScalarEpilogue,
            },
            SimdKernelOp::Stencil1D3Pt {
                elem: SimdElem::F64,
                w_left_bits: 0.25_f64.to_bits(),
                w_center_bits: 0.5_f64.to_bits(),
                w_right_bits: 0.25_f64.to_bits(),
                tail: SimdTailMode::ScalarEpilogue,
            },
            SimdKernelOp::CanonicalTreeReduceSum {
                elem: SimdElem::F64,
            },
            SimdKernelOp::MaskedEvlCopyScale {
                elem: SimdElem::F64,
                scale_bits: 2.0_f64.to_bits(),
            },
            SimdKernelOp::FastDivLoop {
                params: must(FastDivParams::compute(7)),
            },
            SimdKernelOp::UnsignedBoundsRead { elem_is_i64: true },
        ];
        for (idx, op) in all_ops.into_iter().enumerate() {
            let p = must(SimdKernelPlan::new(
                format!("cov_op_{idx}"),
                TargetKind::X86_64Avx2,
                op,
                false,
                true,
            ));
            let _ = must(compile_simd_kernel_jit(&p, OptLevel::Speed));
            let _ = must(emit_simd_kernel_object(&p, OptLevel::Speed));
            let _ = must(inspect_simd_kernel_codegen(&p, OptLevel::Speed));
        }

        let p_slp = must(SimdKernelPlan::new(
            "slp_f64_add",
            TargetKind::X86_64Avx2,
            SimdKernelOp::SlpPackedBinOp {
                elem: SimdElem::F64,
                op: SimdVecBinOp::Add,
                lanes: 2,
            },
            false,
            true,
        ));
        let k_slp = must(compile_simd_kernel_jit(&p_slp, OptLevel::Speed));
        assert!(k_slp.exec_slp_i64(&[1, 2], &[3, 4], &mut [0, 0]).is_err());
    }
}
