//! Content-addressed, target-validated [`SimdKernelPlan`] and read-only
//! [`SimdCodegenInspection`] summary (`R7-02b/simd-vec`, `design/05-04 §5`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use crate::strategy::{TargetKind, target_profile};

use super::types::{SIMD_KERNEL_PLAN_DOMAIN, SimdElem, SimdKernelOp, SimdLowerError, SimdTailMode};

/// Content-addressed, target-validated native Cranelift SIMD lowering plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdKernelPlan {
    /// Exported C-ABI kernel symbol name.
    pub symbol: String,
    /// Exhaustive target architecture profile checked during validation.
    pub target: TargetKind,
    /// Lowered SIMD / `FastDiv` / bounds kernel operation.
    pub op: SimdKernelOp,
    /// Whether `@cryptosafe` constant-time rules apply.
    pub is_cryptosafe: bool,
    /// `true` iff backing storage obeys `is_affine == true` (Entry-10 swizzle guard).
    pub is_affine_layout: bool,
    /// Deterministic BLAKE3 digest over symbol, target, op, and guard flags.
    pub plan_digest: [u8; 32],
}

fn check_symbol(sym: &str) -> Result<(), SimdLowerError> {
    let bytes = sym.as_bytes();
    if bytes.is_empty() {
        return Err(SimdLowerError::InvalidSymbol {
            reason: "symbol must not be empty",
        });
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return Err(SimdLowerError::InvalidSymbol {
            reason: "symbol must start with ASCII letter or underscore",
        });
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(SimdLowerError::InvalidSymbol {
            reason: "symbol must contain only ASCII alphanumeric or underscore",
        });
    }
    Ok(())
}

fn hash_simd_op(h: &mut Hasher, op: SimdKernelOp) {
    match op {
        SimdKernelOp::MapAffine {
            elem,
            scale_bits,
            bias_bits,
            tail,
        } => {
            h.write_bytes(&[1, elem.tag(), tail.tag()]);
            h.write_u64(scale_bits);
            h.write_u64(bias_bits);
        }
        SimdKernelOp::Axpy { elem, tail } => {
            h.write_bytes(&[2, elem.tag(), tail.tag()]);
        }
        SimdKernelOp::Stencil1D3Pt {
            elem,
            w_left_bits,
            w_center_bits,
            w_right_bits,
            tail,
        } => {
            h.write_bytes(&[3, elem.tag(), tail.tag()]);
            h.write_u64(w_left_bits);
            h.write_u64(w_center_bits);
            h.write_u64(w_right_bits);
        }
        SimdKernelOp::CanonicalTreeReduceSum { elem } => {
            h.write_bytes(&[4, elem.tag()]);
        }
        SimdKernelOp::SlpPackedBinOp { elem, op, lanes } => {
            h.write_bytes(&[5, elem.tag(), op.tag(), lanes]);
        }
        SimdKernelOp::MaskedEvlCopyScale { elem, scale_bits } => {
            h.write_bytes(&[6, elem.tag()]);
            h.write_u64(scale_bits);
        }
        SimdKernelOp::FastDivLoop { params } => {
            h.write_u8(7);
            h.write_u64(params.divisor as u64);
            h.write_u64(params.magic_mul);
            h.write_bytes(&[
                u8::from(params.is_power_of_two),
                params.pow2_shift,
                params.post_shift,
            ]);
        }
        SimdKernelOp::UnsignedBoundsRead { elem_is_i64 } => {
            h.write_bytes(&[8, u8::from(elem_is_i64)]);
        }
        SimdKernelOp::DotProduct { elem } => {
            h.write_bytes(&[9, elem.tag()]);
        }
        SimdKernelOp::ReduceSumFast { elem } => {
            h.write_bytes(&[10, elem.tag()]);
        }
        SimdKernelOp::ReduceXorInt { elem_is_i64 } => {
            h.write_bytes(&[11, u8::from(elem_is_i64)]);
        }
    }
}

impl SimdKernelPlan {
    /// Constructs and immediately validates a [`SimdKernelPlan`] against `target_profile(target)`.
    pub fn new(
        symbol: impl Into<String>,
        target: TargetKind,
        op: SimdKernelOp,
        is_cryptosafe: bool,
        is_affine_layout: bool,
    ) -> Result<Self, SimdLowerError> {
        let symbol = symbol.into();
        let mut h = Hasher::with_domain(SIMD_KERNEL_PLAN_DOMAIN);
        h.write_str(&symbol);
        h.write_bytes(&[
            target.tag(),
            u8::from(is_cryptosafe),
            u8::from(is_affine_layout),
        ]);
        hash_simd_op(&mut h, op);
        let plan = Self {
            symbol,
            target,
            op,
            is_cryptosafe,
            is_affine_layout,
            plan_digest: *h.finish().as_bytes(),
        };
        plan.validate()?;
        Ok(plan)
    }

    /// Re-validates symbol, affineness guard, `@cryptosafe` float ban, `FastDivParams`,
    /// SLP lane legality, and exhaustive `TargetProfile` capabilities (emitting
    /// fail-closed [`SimdLowerError::TargetBlocker`] on unsupported hardware).
    pub fn validate(&self) -> Result<(), SimdLowerError> {
        check_symbol(&self.symbol)?;
        let profile = target_profile(self.target);
        if self.op.requires_native_simd() && !self.is_affine_layout {
            return Err(SimdLowerError::NonAffineSwizzleBlocked);
        }
        if let Some(elem) = self.op.simd_elem() {
            if self.is_cryptosafe && elem.is_float() {
                return Err(SimdLowerError::CryptosafeFloatForbidden { elem });
            }
            if elem.is_float() && !profile.has_hw_fpu {
                return Err(SimdLowerError::TargetBlocker {
                    target: self.target,
                    feature: "hw_fpu",
                    reason: "target lacks hardware FPU for float SIMD",
                });
            }
            if profile.simd_lane_bits == 0 {
                return Err(SimdLowerError::TargetBlocker {
                    target: self.target,
                    feature: "native_simd",
                    reason: "target has simd_lane_bits == 0",
                });
            }
            if elem == SimdElem::F64 && !profile.supports_f64 {
                return Err(SimdLowerError::TargetBlocker {
                    target: self.target,
                    feature: "native_f64",
                    reason: "target lacks native f64 hardware support",
                });
            }
        }
        if self.op.tail_mode() == Some(SimdTailMode::EvlPredicated) && !profile.has_evl_predication
        {
            return Err(SimdLowerError::TargetBlocker {
                target: self.target,
                feature: "evl_predication",
                reason: "target lacks hardware EVL lane predication",
            });
        }
        match self.op {
            SimdKernelOp::SlpPackedBinOp { elem, op, lanes } => {
                if !op.supports_elem(elem) {
                    return Err(SimdLowerError::UnsupportedVecBinOp { elem, op });
                }
                let min_lanes = elem.lanes_128() as u8;
                if !matches!(lanes, 2 | 4 | 8) || lanes < min_lanes || (lanes % min_lanes) != 0 {
                    return Err(SimdLowerError::InvalidSlpLanes { elem, lanes });
                }
                if u16::from(lanes) * elem.bit_width() > profile.simd_lane_bits {
                    return Err(SimdLowerError::TargetBlocker {
                        target: self.target,
                        feature: "simd_width",
                        reason: "SLP packed width exceeds target native simd_lane_bits",
                    });
                }
            }
            SimdKernelOp::FastDivLoop { params } => params.validate()?,
            SimdKernelOp::MapAffine { .. }
            | SimdKernelOp::Axpy { .. }
            | SimdKernelOp::Stencil1D3Pt { .. }
            | SimdKernelOp::CanonicalTreeReduceSum { .. }
            | SimdKernelOp::DotProduct { .. }
            | SimdKernelOp::ReduceSumFast { .. }
            | SimdKernelOp::ReduceXorInt { .. }
            | SimdKernelOp::MaskedEvlCopyScale { .. }
            | SimdKernelOp::UnsignedBoundsRead { .. } => {}
        }
        Ok(())
    }
}

/// Compiler-side read-only CLIF + native `vcode` inspection report for a lowered
/// [`SimdKernelPlan`] (`design/05-04 §5(4)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimdCodegenInspection {
    /// Exported kernel symbol.
    pub symbol: String,
    /// Deterministic Cranelift CLIF SSA IR text.
    pub clif: String,
    /// Native Cranelift `vcode` machine-instruction disassembly.
    pub vcode: String,
    /// Compiled native machine-code size in bytes.
    pub code_bytes: usize,
    /// `true` iff CLIF contains native Cranelift SIMD vector types (`f64x2`/`f32x4`/`i64x2`/`i32x4`).
    pub uses_simd_types: bool,
    /// `true` iff CLIF or `vcode` contains hardware integer division (`sdiv`/`udiv`/`srem`/`urem`/`idiv`).
    pub has_hw_div_op: bool,
    /// `true` iff CLIF contains single-branch unsigned comparison (`icmp ult`).
    pub has_unsigned_bounds_cmp: bool,
}

#[cfg(test)]
mod plan_cov_tests {
    use super::*;
    use crate::simd::types::{FastDivParams, SimdVecBinOp};

    #[test]
    fn validate_all_target_and_layout_blockers() {
        let dot_f64 = SimdKernelOp::DotProduct {
            elem: SimdElem::F64,
        };
        let dot_f32 = SimdKernelOp::DotProduct {
            elem: SimdElem::F32,
        };
        let dot_i64 = SimdKernelOp::DotProduct {
            elem: SimdElem::I64,
        };
        assert!(matches!(
            SimdKernelPlan::new("na", TargetKind::X86_64Avx2, dot_f64, false, false),
            Err(SimdLowerError::NonAffineSwizzleBlocked)
        ));
        assert!(matches!(
            SimdKernelPlan::new("cs", TargetKind::X86_64Avx2, dot_f64, true, true),
            Err(SimdLowerError::CryptosafeFloatForbidden { .. })
        ));
        assert!(matches!(
            SimdKernelPlan::new("fpu", TargetKind::McuCortexM, dot_f32, false, true),
            Err(SimdLowerError::TargetBlocker {
                feature: "hw_fpu",
                ..
            })
        ));
        assert!(matches!(
            SimdKernelPlan::new("nosimd", TargetKind::WasmScalar, dot_i64, false, true),
            Err(SimdLowerError::TargetBlocker {
                feature: "native_simd",
                ..
            })
        ));
        assert!(matches!(
            SimdKernelPlan::new("nof64", TargetKind::GpuMetal, dot_f64, false, true),
            Err(SimdLowerError::TargetBlocker {
                feature: "native_f64",
                ..
            })
        ));
        let evl_op = SimdKernelOp::MapAffine {
            elem: SimdElem::F64,
            scale_bits: 1.0_f64.to_bits(),
            bias_bits: 0.0_f64.to_bits(),
            tail: SimdTailMode::EvlPredicated,
        };
        assert!(matches!(
            SimdKernelPlan::new("noevl", TargetKind::X86_64Avx2, evl_op, false, true),
            Err(SimdLowerError::TargetBlocker {
                feature: "evl_predication",
                ..
            })
        ));
        let bad_lanes = SimdKernelOp::SlpPackedBinOp {
            elem: SimdElem::F64,
            op: SimdVecBinOp::Add,
            lanes: 3,
        };
        assert!(matches!(
            SimdKernelPlan::new("badl", TargetKind::X86_64Avx2, bad_lanes, false, true),
            Err(SimdLowerError::InvalidSlpLanes { .. })
        ));
        let wide_slp = SimdKernelOp::SlpPackedBinOp {
            elem: SimdElem::F64,
            op: SimdVecBinOp::Add,
            lanes: 4,
        };
        assert!(matches!(
            SimdKernelPlan::new("wide", TargetKind::Arm64Neon, wide_slp, false, true),
            Err(SimdLowerError::TargetBlocker {
                feature: "simd_width",
                ..
            })
        ));
        let params = FastDivParams::compute(7).expect("fd");
        let mut p = SimdKernelPlan::new(
            "fd",
            TargetKind::X86_64Avx2,
            SimdKernelOp::FastDivLoop { params },
            false,
            true,
        )
        .expect("plan");
        p.op = SimdKernelOp::FastDivLoop {
            params: FastDivParams {
                divisor: 0,
                magic_mul: 0,
                is_power_of_two: false,
                pow2_shift: 0,
                post_shift: 0,
                bias_quot: 0,
                bias_rem: 0,
            },
        };
        assert!(p.validate().is_err());
    }
}
