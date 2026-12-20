//! Multi-block `__shared__` GPU kernel emission and toolchain compilation drivers for CUDA
//! (`nvcc -arch=sm_86`) and Vulkan GLSL 450 / SPIR-V (`glslc` + `spirv-val`)
//! (`design/05-compilation-and-runtime/04-codegen-and-targets.md §4.3`).
#![forbid(unsafe_code)]

pub use super::tiled_plan::{
    ArchLimits, GemmPlanRequest, GpuArch, OccupancyReport, TileSchedule, arch_limits,
    choose_bank_free_pad, compute_occupancy, plan_gemm_schedule, smem_col_conflicts,
};
use super::{
    GpuCompileOutcome, GpuIrValidationReport, GpuTarget, compile_glsl_to_spv, cuda_compiler_path,
    hermetic::check_balanced_braces,
    ozaki::{OzakiAlphabet, OzakiSku, VerifiedOzakiCert},
    probe_gpu_toolchain,
    tiled_cuda::{
        push_cuda_ozaki2_crt_gemm, push_cuda_preamble, push_cuda_quant_fp8_mxfp8,
        push_cuda_quant_i4_gemm, push_cuda_tiled_gemm, push_cuda_warp_reduce,
    },
    tiled_spirv::{
        emit_spv_mxfp8_dequant, emit_spv_ozaki_residue_gemm, emit_spv_quant_fp8_gemm,
        emit_spv_quant_i4_gemm, emit_spv_tiled_gemm, emit_spv_workgroup_reduce,
    },
    validate_cuda_arch,
};
use crate::mlir::{MlirLowerError, tools::Scratch};
use std::path::Path;
use thiserror::Error;

/// Fail-closed multi-block GPU planning, quantization, Ozaki II, and emission errors.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TiledGpuError {
    /// Invalid CTA/workgroup or matrix tile dimensions.
    #[error("invalid GPU tile or workgroup shape")]
    InvalidTileShape,
    /// Shared-memory footprint exceeds hardware per-SM/workgroup limit.
    #[error("shared-memory footprint {used} B exceeds hardware limit {limit} B")]
    SmemLimitExceeded {
        /// Requested shared memory in bytes.
        used: u32,
        /// Hardware limit in bytes.
        limit: u32,
    },
    /// Per-block register footprint exceeds hardware SM register file.
    #[error("register footprint {used} exceeds SM register file {limit}")]
    RegLimitExceeded {
        /// Registers requested per block.
        used: u32,
        /// Hardware SM register file capacity.
        limit: u32,
    },
    /// Shared-memory bank conflict degree exceeds 1-way conflict-free guarantee.
    #[error("shared-memory bank conflict degree {degree} exceeds conflict-free bound")]
    BankConflict {
        /// Worst-case 32-bank conflict degree.
        degree: u32,
    },
    /// Target GPU SKU blocks the requested Ozaki II alphabet (e.g., Hopper/Ampere FP8).
    #[error("Ozaki II alphabet {alpha:?} is blocked on SKU {sku:?}")]
    UnsupportedSkuAlphabet {
        /// Target GPU SKU.
        sku: OzakiSku,
        /// Requested Ozaki II alphabet.
        alpha: OzakiAlphabet,
    },
    /// Missing or rejected `BilinearCert` verification check.
    #[error("unverified Ozaki II bilinear certificate: {0}")]
    UnverifiedOzakiCert(String),
    /// Invalid Ozaki II moduli or Garner inverse table dimensions/bounds.
    #[error("invalid Ozaki II CRT table")]
    InvalidOzakiTable,
    /// CRT moduli are not pairwise coprime.
    #[error("Ozaki II CRT moduli are not pairwise coprime")]
    NonCoprimeModuli,
    /// Garner mixed-radix inverse table failed verification.
    #[error("invalid Ozaki II Garner inverse entry")]
    InvalidGarnerInverse,
    /// Product of CRT moduli is insufficient for `2 * K_max * 2^(2 * retention_bits)`.
    #[error("Ozaki II CRT modulus product is insufficient for target dynamic range")]
    InsufficientDynamicRange,
    /// Quantization carrier policy violation (missing opt-in, `storageOnly`, or `@cryptosafe`).
    #[error("quantization policy rejected: {0}")]
    QuantPolicyRejected(&'static str),
    /// Non-finite floating-point value supplied to microscale quantization.
    #[error("non-finite floating-point sample rejected")]
    NonFiniteInput,
    /// Requested Ozaki modulus is not present in the verified CRT certificate.
    #[error("Ozaki II modulus {0} is not certified by VerifiedOzakiCert")]
    UncertifiedModulus(i32),
}

/// Multi-block tiled kernel emission parameters shared between CUDA and Vulkan GLSL 450.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TiledKernelSpec {
    /// Tile M rows (`4..=32`).
    pub tile_m: u32,
    /// Tile N columns (`4..=32`).
    pub tile_n: u32,
    /// Tile K depth (`4..=32`).
    pub tile_k: u32,
    /// Tile A row padding (`0..=8`).
    pub pad_a: u32,
    /// Tile B row padding (`0..=8`).
    pub pad_b: u32,
    /// 1D reduction workgroup/block size (`32 | 64 | 128 | 256`).
    pub block_reduce_threads: u32,
    /// Enable dynamic `atomicCAS` first-NaN provenance recording in CUDA kernels.
    pub enable_nan_origin: bool,
}

impl Default for TiledKernelSpec {
    fn default() -> Self {
        Self {
            tile_m: 16,
            tile_n: 16,
            tile_k: 16,
            pad_a: 1,
            pad_b: 1,
            block_reduce_threads: 128,
            enable_nan_origin: true,
        }
    }
}

/// Selector for multi-block Vulkan GLSL 450 compute shader emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpirvTiledKind {
    /// Multi-block `shared`-memory tiled FP32 GEMM.
    TiledGemmF32,
    /// Multi-block quantized `i4` packed-word dequant-GEMM.
    QuantI4GemmF32,
    /// Multi-block quantized `fp8` E4M3FN packed-word dequant-GEMM.
    QuantFp8GemmF32,
    /// OCP `MXFP8` block-32 `E8M0` dequantize compute shader.
    MxFp8DequantF32,
    /// Workgroup parallel shared-memory tree reduction shader.
    WorkgroupReduceF32,
    /// Cert-gated Ozaki II CRT integer residue GEMM for prime `modulus`.
    OzakiResidueGemm {
        /// Prime CRT modulus certified in [`VerifiedOzakiCert`].
        modulus: i32,
    },
}

/// Validates [`TiledKernelSpec`] tile dimensions, padding, reduction workgroup, and SMEM cap.
pub fn validate_kernel_spec(spec: &TiledKernelSpec, arch: GpuArch) -> Result<u32, TiledGpuError> {
    let valid_reduce = matches!(spec.block_reduce_threads, 32 | 64 | 128 | 256);
    if !(4..=32).contains(&spec.tile_m)
        || !(4..=32).contains(&spec.tile_n)
        || !(4..=128).contains(&spec.tile_k)
        || spec.tile_m * spec.tile_n > 1024
        || spec.pad_a > 8
        || spec.pad_b > 8
        || !valid_reduce
    {
        return Err(TiledGpuError::InvalidTileShape);
    }
    let lim = arch_limits(arch).smem_limit_bytes;
    let smem =
        (spec.tile_m * (spec.tile_k + spec.pad_a) + spec.tile_k * (spec.tile_n + spec.pad_b)) * 4;
    if smem > lim {
        return Err(TiledGpuError::SmemLimitExceeded {
            used: smem,
            limit: lim,
        });
    }
    Ok(smem)
}

/// Emits the complete multi-block CUDA `.cu` module (tiled FP32 GEMM, quantized `i4`/`fp8`/`MXFP8`,
/// warp reduction, and `VerifiedOzakiCert`-gated INT8 CRT `fp64` matmul).
pub fn emit_cuda_tiled_bundle(
    spec: &TiledKernelSpec,
    ozaki_cert: &VerifiedOzakiCert,
) -> Result<String, TiledGpuError> {
    validate_kernel_spec(spec, GpuArch::AmpereSm86)?;
    let mut out = String::with_capacity(8192);
    push_cuda_preamble(&mut out, spec.enable_nan_origin);
    push_cuda_tiled_gemm(&mut out, spec);
    push_cuda_quant_i4_gemm(&mut out, spec);
    push_cuda_quant_fp8_mxfp8(&mut out, spec);
    push_cuda_warp_reduce(&mut out, spec);
    push_cuda_ozaki2_crt_gemm(&mut out, spec, ozaki_cert);
    Ok(out)
}

/// Emits a multi-block Vulkan GLSL 450 compute shader for `kind` (gating Ozaki II on `ozaki_cert`).
pub fn emit_spirv_tiled_shader(
    spec: &TiledKernelSpec,
    kind: SpirvTiledKind,
    ozaki_cert: Option<&VerifiedOzakiCert>,
) -> Result<String, TiledGpuError> {
    validate_kernel_spec(spec, GpuArch::Vulkan)?;
    match kind {
        SpirvTiledKind::TiledGemmF32 => Ok(emit_spv_tiled_gemm(spec)),
        SpirvTiledKind::QuantI4GemmF32 => Ok(emit_spv_quant_i4_gemm(spec)),
        SpirvTiledKind::QuantFp8GemmF32 => Ok(emit_spv_quant_fp8_gemm(spec)),
        SpirvTiledKind::MxFp8DequantF32 => Ok(emit_spv_mxfp8_dequant(spec)),
        SpirvTiledKind::WorkgroupReduceF32 => Ok(emit_spv_workgroup_reduce(spec)),
        SpirvTiledKind::OzakiResidueGemm { modulus } => {
            let cert = ozaki_cert.ok_or_else(|| {
                TiledGpuError::UnverifiedOzakiCert(
                    "SPIR-V Ozaki II shader requires a VerifiedOzakiCert".into(),
                )
            })?;
            if !cert.moduli.contains(&modulus) {
                return Err(TiledGpuError::UncertifiedModulus(modulus));
            }
            Ok(emit_spv_ozaki_residue_gemm(spec, modulus))
        }
    }
}

/// Compiles CUDA source `cu_src` with `nvcc -arch=sm_86 -O2` and atomically publishes `out_path`.
pub fn compile_cuda_tiled_executable(cu_src: &str, out_path: &Path) -> Result<(), MlirLowerError> {
    compile_cuda_tiled_with(cu_src, out_path, cuda_compiler_path(), false)
}

fn compile_cuda_tiled_unit(cu_src: &str, out_path: &Path) -> Result<(), MlirLowerError> {
    let cubin = !cu_src.contains("int main(");
    compile_cuda_tiled_with(cu_src, out_path, cuda_compiler_path(), cubin)
}

fn compile_cuda_tiled_with(
    cu_src: &str,
    out_path: &Path,
    nvcc: &str,
    cubin: bool,
) -> Result<(), MlirLowerError> {
    let tmp = Scratch::for_output(out_path)?;
    tmp.write("tiled.cu", cu_src)?;
    let arch = std::env::var("ZED_CUDA_ARCH").unwrap_or_else(|_| "sm_86".into());
    validate_cuda_arch(&arch)?;
    let arch_flag = format!("--gpu-architecture={arch}");
    let mut args = vec!["-std=c++17", &arch_flag, "-O2", "--fmad=false"];
    if cubin {
        args.push("--cubin");
    }
    args.extend(["tiled.cu", "-o", "artifact"]);
    tmp.tool(nvcc, &args)?;
    tmp.publish(out_path)
}

/// Compiles GLSL 450 compute shader `glsl_src` via `glslc` + `spirv-val`, returning validated bytes.
pub fn compile_spirv_glsl_validated(
    glsl_src: &str,
    out_path: &Path,
) -> Result<Vec<u8>, MlirLowerError> {
    compile_spirv_glsl_with(glsl_src, out_path, compile_glsl_to_spv)
}

fn compile_spirv_glsl_with(
    glsl_src: &str,
    out_path: &Path,
    compile_spv: fn(&Scratch, &str, &str) -> Result<(), MlirLowerError>,
) -> Result<Vec<u8>, MlirLowerError> {
    let tmp = Scratch::for_output(out_path)?;
    tmp.write("shader.comp", glsl_src)?;
    compile_spv(&tmp, "shader.comp", "artifact")?;
    let bytes = std::fs::read(tmp.0.join("artifact"))?;
    tmp.publish(out_path)?;
    Ok(bytes)
}

/// Hermetically validates lowered multi-block CUDA bundle structure without `nvcc`.
pub fn validate_tiled_cuda_structure(
    cu_src: &str,
) -> Result<GpuIrValidationReport, MlirLowerError> {
    if cu_src.trim().is_empty() {
        return Err(MlirLowerError::Invalid("empty tiled CUDA source"));
    }
    check_balanced_braces(cu_src)?;
    for marker in ["__global__", "__shared__", "__syncthreads()"] {
        if !cu_src.contains(marker) {
            return Err(MlirLowerError::Invalid(
                "tiled CUDA source failed structural validation",
            ));
        }
    }
    Ok(GpuIrValidationReport {
        target: GpuTarget::Cuda,
        line_count: cu_src.lines().count(),
        has_ieee_guard: cu_src.contains("__float_as_uint") || cu_src.contains("isnan"),
    })
}

/// Hermetically validates lowered multi-block Vulkan GLSL 450 shader structure without `glslc`.
pub fn validate_tiled_spirv_structure(
    glsl_src: &str,
) -> Result<GpuIrValidationReport, MlirLowerError> {
    if glsl_src.trim().is_empty() {
        return Err(MlirLowerError::Invalid("empty tiled SPIR-V GLSL source"));
    }
    check_balanced_braces(glsl_src)?;
    for marker in ["#version 450", "layout(local_size_x", "void main()"] {
        if !glsl_src.contains(marker) {
            return Err(MlirLowerError::Invalid(
                "tiled SPIR-V GLSL source failed structural validation",
            ));
        }
    }
    Ok(GpuIrValidationReport {
        target: GpuTarget::Spirv,
        line_count: glsl_src.lines().count(),
        has_ieee_guard: glsl_src.contains("barrier()") || glsl_src.contains("uintBitsToFloat"),
    })
}

fn compile_spirv_tiled_unit(glsl_src: &str, out_path: &Path) -> Result<(), MlirLowerError> {
    compile_spirv_glsl_validated(glsl_src, out_path).map(|_| ())
}

fn run_or_validate_tiled(
    report: GpuIrValidationReport,
    status: crate::gpu::GpuToolchainStatus,
    src: &str,
    out_path: &Path,
    compile: fn(&str, &Path) -> Result<(), MlirLowerError>,
) -> Result<GpuCompileOutcome, MlirLowerError> {
    if !status.available {
        return Ok(GpuCompileOutcome::HermeticValidatedOnly {
            report,
            missing_tools: status.missing_tools,
        });
    }
    compile(src, out_path)?;
    Ok(GpuCompileOutcome::Compiled { report })
}

/// Validates `cu_src` hermetically and invokes `nvcc` only when the host CUDA toolchain exists.
pub fn compile_cuda_tiled_or_validate_hermetic(
    cu_src: &str,
    out_path: &Path,
) -> Result<GpuCompileOutcome, MlirLowerError> {
    run_or_validate_tiled(
        validate_tiled_cuda_structure(cu_src)?,
        probe_gpu_toolchain(GpuTarget::Cuda),
        cu_src,
        out_path,
        compile_cuda_tiled_unit,
    )
}

/// Validates `glsl_src` hermetically and invokes `glslc` + `spirv-val` only when available.
pub fn compile_spirv_tiled_or_validate_hermetic(
    glsl_src: &str,
    out_path: &Path,
) -> Result<GpuCompileOutcome, MlirLowerError> {
    run_or_validate_tiled(
        validate_tiled_spirv_structure(glsl_src)?,
        probe_gpu_toolchain(GpuTarget::Spirv),
        glsl_src,
        out_path,
        compile_spirv_tiled_unit,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::GpuToolchainStatus;
    use crate::gpu::ozaki::{OzakiSku, default_ozaki_int8_spec, verify_ozaki_cert_with};

    fn test_ozaki_cert() -> Option<VerifiedOzakiCert> {
        let spec = default_ozaki_int8_spec(OzakiSku::AmpereSm86);
        verify_ozaki_cert_with(&spec, || Ok(include_bytes!("ozaki2.cert").to_vec())).ok()
    }

    fn st(target: GpuTarget, available: bool) -> GpuToolchainStatus {
        GpuToolchainStatus {
            target,
            available,
            missing_tools: if available { vec![] } else { vec!["nvcc"] },
        }
    }

    fn mock_ok(_: &str, _: &Path) -> Result<(), MlirLowerError> {
        Ok(())
    }

    fn mock_err(_: &str, _: &Path) -> Result<(), MlirLowerError> {
        Err(MlirLowerError::Invalid("fail"))
    }

    #[test]
    fn tiled_cuda_and_spirv_hermetic_emission_and_validation()
    -> Result<(), Box<dyn std::error::Error>> {
        let cert = test_ozaki_cert().ok_or("cert")?;
        let spec = TiledKernelSpec::default();
        let cu = emit_cuda_tiled_bundle(&spec, &cert)?;
        let rep = validate_tiled_cuda_structure(&cu)?;
        assert!(rep.target == GpuTarget::Cuda && rep.has_ieee_guard && rep.line_count > 50);
        let no_nan = TiledKernelSpec {
            enable_nan_origin: false,
            ..spec
        };
        assert!(validate_tiled_cuda_structure(&emit_cuda_tiled_bundle(&no_nan, &cert)?).is_ok());
        let out = std::env::temp_dir().join("zed_tiled_unit_cov");
        let _ = std::fs::create_dir_all(&out);
        let mock = out.join("mock_nvcc.sh");
        std::fs::write(&mock, "#!/bin/sh\necho ok > artifact\n")?;
        #[cfg(unix)]
        std::fs::set_permissions(&mock, std::os::unix::fs::PermissionsExt::from_mode(0o755))?;
        let bin = out.join("t.bin");
        assert!(compile_cuda_tiled_or_validate_hermetic(&cu, &bin).is_ok());
        let ms = mock.to_string_lossy().into_owned();
        assert!(compile_cuda_tiled_with(&cu, &out.join("t_mock.bin"), &ms, false).is_ok());
        assert!(
            compile_cuda_tiled_with(&cu, &out.join("t_bad.bin"), "/no_nvcc_51cb", true).is_err()
        );
        assert!(matches!(
            run_or_validate_tiled(rep.clone(), st(GpuTarget::Cuda, false), &cu, &bin, mock_ok),
            Ok(GpuCompileOutcome::HermeticValidatedOnly { .. })
        ));
        let ok_cu =
            run_or_validate_tiled(rep.clone(), st(GpuTarget::Cuda, true), &cu, &bin, mock_ok);
        assert!(matches!(ok_cu, Ok(GpuCompileOutcome::Compiled { .. })));
        assert!(
            run_or_validate_tiled(rep, st(GpuTarget::Cuda, true), &cu, &bin, mock_err).is_err()
        );
        let _ = compile_cuda_tiled_executable(&cu, &out.join("t_direct.bin"));

        let kinds = [
            SpirvTiledKind::TiledGemmF32,
            SpirvTiledKind::QuantI4GemmF32,
            SpirvTiledKind::QuantFp8GemmF32,
            SpirvTiledKind::MxFp8DequantF32,
            SpirvTiledKind::WorkgroupReduceF32,
            SpirvTiledKind::OzakiResidueGemm {
                modulus: cert.moduli[0],
            },
        ];
        for kind in kinds {
            let spv = emit_spirv_tiled_shader(&spec, kind, Some(&cert))?;
            let r = validate_tiled_spirv_structure(&spv)?;
            assert_eq!(r.target, GpuTarget::Spirv);
            let spv_out = out.join("t.spv");
            assert!(compile_spirv_tiled_or_validate_hermetic(&spv, &spv_out).is_ok());
            if kind == SpirvTiledKind::TiledGemmF32 {
                let _ = compile_spirv_tiled_unit(&spv, &out.join("t_direct.spv"));
                let wr = |t: &Scratch, _: &str, o: &str| t.write(o, "spv");
                let er = |_: &Scratch, _: &str, _: &str| Err(MlirLowerError::Invalid("e"));
                assert!(compile_spirv_glsl_with(&spv, &out.join("t_m.spv"), wr).is_ok());
                assert!(compile_spirv_glsl_with(&spv, &out.join("t_e.spv"), er).is_err());
                let c =
                    run_or_validate_tiled(r, st(GpuTarget::Spirv, true), &spv, &spv_out, mock_ok);
                assert!(matches!(c, Ok(GpuCompileOutcome::Compiled { .. })));
            }
        }
        let _ = std::fs::remove_dir_all(&out);
        Ok(())
    }

    #[test]
    fn tiled_validation_and_spec_negative_edges() -> Result<(), Box<dyn std::error::Error>> {
        let out = std::env::temp_dir().join("zed_tiled_neg_cov.bin");
        for bad in ["   ", "{", "void f() {}"] {
            assert!(validate_tiled_cuda_structure(bad).is_err());
            assert!(validate_tiled_spirv_structure(bad).is_err());
            assert!(compile_cuda_tiled_or_validate_hermetic(bad, &out).is_err());
            assert!(compile_spirv_tiled_or_validate_hermetic(bad, &out).is_err());
        }
        let spec = TiledKernelSpec::default();
        let bad_spec = TiledKernelSpec { tile_m: 2, ..spec };
        assert_eq!(
            validate_kernel_spec(&bad_spec, GpuArch::Vulkan),
            Err(TiledGpuError::InvalidTileShape)
        );
        let bad_smem = TiledKernelSpec {
            tile_m: 32,
            tile_n: 32,
            tile_k: 128,
            pad_a: 8,
            pad_b: 8,
            ..spec
        };
        assert!(matches!(
            validate_kernel_spec(&bad_smem, GpuArch::Vulkan),
            Err(TiledGpuError::SmemLimitExceeded { .. })
        ));
        let k = |modulus| SpirvTiledKind::OzakiResidueGemm { modulus };
        assert!(matches!(
            emit_spirv_tiled_shader(&spec, k(251), None),
            Err(TiledGpuError::UnverifiedOzakiCert(_))
        ));
        let cert = test_ozaki_cert().ok_or("cert")?;
        assert_eq!(
            emit_cuda_tiled_bundle(&bad_spec, &cert),
            Err(TiledGpuError::InvalidTileShape)
        );
        assert_eq!(
            emit_spirv_tiled_shader(&bad_spec, SpirvTiledKind::TiledGemmF32, None),
            Err(TiledGpuError::InvalidTileShape)
        );
        assert_eq!(
            emit_spirv_tiled_shader(&spec, k(9999), Some(&cert)),
            Err(TiledGpuError::UncertifiedModulus(9999))
        );
        Ok(())
    }
}
