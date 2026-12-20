//! Host GPU toolchain availability probes and hermetic IR structural validation.
#![forbid(unsafe_code)]

use super::{GpuTarget, cuda_compiler_path, lower_gpu};
use crate::{AtomTable, mlir::MlirLowerError};
use std::path::Path;
use zed_intern::Interner;
use zed_zir::ZirModule;

/// Host GPU external compiler toolchain availability probe result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GpuToolchainStatus {
    /// Target GPU backend inspected.
    pub target: GpuTarget,
    /// `true` iff every required external compiler binary for `target` exists on host.
    pub available: bool,
    /// External binaries missing from the host environment.
    pub missing_tools: Vec<&'static str>,
}

/// Hermetic structural validation summary for lowered GPU device IR source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GpuIrValidationReport {
    /// Target GPU backend validated.
    pub target: GpuTarget,
    /// Total source lines validated.
    pub line_count: usize,
    /// `true` iff strict IEEE-754 invariants/helpers were verified in the lowered IR.
    pub has_ieee_guard: bool,
}

/// Result of [`compile_gpu_or_validate_hermetic`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuCompileOutcome {
    /// External GPU toolchain was present and compiled + published the target artifact.
    Compiled {
        /// Structural validation summary of the lowered IR that was compiled.
        report: GpuIrValidationReport,
    },
    /// Optional host GPU toolchain was absent; external subprocess calls were gated while
    /// hermetic lowering and IR structural validation succeeded.
    HermeticValidatedOnly {
        /// Structural validation summary of the lowered IR.
        report: GpuIrValidationReport,
        /// Missing host compiler binaries that gated external compilation.
        missing_tools: Vec<&'static str>,
    },
}

fn tool_in_path(tool: &str) -> bool {
    let p = Path::new(tool);
    if p.components().count() > 1 {
        return p.is_file();
    }
    std::env::var_os("PATH")
        .map(|paths| std::env::split_paths(&paths).any(|dir| dir.join(tool).is_file()))
        .unwrap_or(false)
}

fn probe_gpu_toolchain_with(
    target: GpuTarget,
    exists: impl Fn(&str) -> bool,
) -> GpuToolchainStatus {
    let mut missing = Vec::new();
    match target {
        GpuTarget::Cuda => {
            if !exists(cuda_compiler_path()) {
                missing.push("nvcc");
            }
        }
        GpuTarget::Spirv => {
            if !exists("glslc") {
                missing.push("glslc");
            }
            if !exists("spirv-val") {
                missing.push("spirv-val");
            }
        }
    }
    GpuToolchainStatus {
        target,
        available: missing.is_empty(),
        missing_tools: missing,
    }
}

/// Probes whether external host GPU compiler binaries for `target` are installed without
/// spawning any subprocess.
#[must_use]
pub fn probe_gpu_toolchain(target: GpuTarget) -> GpuToolchainStatus {
    probe_gpu_toolchain_with(target, tool_in_path)
}

fn strip_inactive_host_branches(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut skip_host = false;
    for line in src.lines() {
        let t = line.trim();
        if t == "#ifdef ZED_NATIVE_HOST" {
            skip_host = true;
            continue;
        }
        if skip_host && (t == "#else" || t == "#endif") {
            skip_host = false;
            continue;
        }
        if !skip_host {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

pub(super) fn check_balanced_braces(src: &str) -> Result<(), MlirLowerError> {
    let active = strip_inactive_host_branches(src);
    let bytes = active.as_bytes();
    let (mut i, mut depth) = (0usize, 0i32);
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else if b == b'"' || b == b'\'' {
            let q = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == q {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else {
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
                if depth < 0 {
                    return Err(MlirLowerError::Invalid(
                        "unbalanced closing brace in GPU IR",
                    ));
                }
            }
            i += 1;
        }
    }
    if depth != 0 {
        return Err(MlirLowerError::Invalid(
            "unbalanced opening brace in GPU IR",
        ));
    }
    Ok(())
}

/// Hermetically validates lowered CUDA or Vulkan GLSL/SPIR-V device source structure,
/// balanced blocks, entrypoints, and strict IEEE-754 guards without external host tools.
pub fn validate_gpu_ir_structure(
    target: GpuTarget,
    source: &str,
) -> Result<GpuIrValidationReport, MlirLowerError> {
    if source.trim().is_empty() {
        return Err(MlirLowerError::Invalid("empty GPU IR source"));
    }
    check_balanced_braces(source)?;
    let required: &[&str] = match target {
        GpuTarget::Spirv => &[
            "#version 450",
            "GL_EXT_shader_explicit_arithmetic_types_int64",
            "#pragma STDGL invariant(all)",
            "zed_ieee_add64",
            "compute_program()",
            "void main()",
        ],
        GpuTarget::Cuda => &[
            "#define STRIDE",
            "#define HEAP_SIZE",
            "__global__",
            "zed_entry()",
            "int main(",
        ],
    };
    for marker in required {
        if !source.contains(marker) {
            return Err(MlirLowerError::Invalid(
                "lowered GPU IR failed structural validation",
            ));
        }
    }
    let has_ieee_guard = match target {
        GpuTarget::Spirv => source.contains("#pragma STDGL invariant(all)"),
        GpuTarget::Cuda => source.contains("zed_ieee_") || source.contains("z_join("),
    };
    Ok(GpuIrValidationReport {
        target,
        line_count: source.lines().count(),
        has_ieee_guard,
    })
}

struct HermeticCompileCtx<'a> {
    z: &'a ZirModule,
    names: &'a Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
}

fn compile_gpu_or_validate_with_status(
    ctx: &HermeticCompileCtx<'_>,
    path: &Path,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
    status: GpuToolchainStatus,
) -> Result<GpuCompileOutcome, MlirLowerError> {
    let src = lower_gpu(ctx.z, ctx.names, ctx.atoms, ctx.target, ctx.debug, verify)?;
    let report = validate_gpu_ir_structure(ctx.target, &src)?;
    if !status.available {
        return Ok(GpuCompileOutcome::HermeticValidatedOnly {
            report,
            missing_tools: status.missing_tools,
        });
    }
    super::compile_gpu_source(ctx.target, &src, path)?;
    Ok(GpuCompileOutcome::Compiled { report })
}

/// Always lowers `z` and runs hermetic IR structural validation; invokes the external host
/// GPU compiler only when [`probe_gpu_toolchain`] reports the toolchain is available.
pub fn compile_gpu_or_validate_hermetic(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
    path: &Path,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<GpuCompileOutcome, MlirLowerError> {
    let ctx = HermeticCompileCtx {
        z,
        names,
        atoms,
        target,
        debug,
    };
    compile_gpu_or_validate_with_status(&ctx, path, verify, probe_gpu_toolchain(target))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{GpuPlacementMetadata, lower_gpu_with_placement, validate_cuda_arch};
    use zed_intern::Interner;

    fn must<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        r.expect("test helper")
    }

    fn test_ozaki_cert() -> Result<Vec<u8>, String> {
        Ok(include_bytes!("ozaki2.cert").to_vec())
    }

    fn minimal_zir(cryptosafe: bool) -> (ZirModule, Interner) {
        let mut intr = Interner::new();
        let mut b = zed_zir::ModuleBuilder::new();
        let name = intr.intern("main");
        let (f, r, _) = must(b.begin_function(name, &[], true, zed_span::Span::synthetic()));
        let (_, c) = must(b.emit_const(
            r,
            zed_zir::ConstVal::Int(7i64.into()),
            zed_zir::EdgeFact::typed(zed_zir::ZirType::Int),
            zed_span::Span::synthetic(),
        ));
        must(b.set_region_results(r, &[c]));
        b.set_entry(f);
        let mut m = b.finish();
        if cryptosafe {
            m.cryptosafe_funcs.push(f);
        }
        (m, intr)
    }

    #[test]
    fn hermetic_braces_and_host_branch_stripping() {
        assert!(!tool_in_path("/nonexistent/zed_missing_tool_xyz"));
        assert!(tool_in_path("/bin/sh"));
        assert!(tool_in_path("sh"));
        assert!(probe_gpu_toolchain_with(GpuTarget::Cuda, |_| true).available);
        assert!(probe_gpu_toolchain_with(GpuTarget::Spirv, |_| true).available);
        assert!(!probe_gpu_toolchain_with(GpuTarget::Cuda, |_| false).available);
        assert!(!probe_gpu_toolchain_with(GpuTarget::Spirv, |_| false).available);
        let src = concat!(
            "// line comment { unmatched\n",
            "/* block comment } { */\n",
            "const char* s = \"string { \\\" } \";\n",
            "char c = '{';\n",
            "#ifdef ZED_NATIVE_HOST\n",
            "void host_only() {\n",
            "#else\n",
            "void dev_only() { int x = 1; }\n",
            "#endif\n",
            "#ifdef ZED_NATIVE_HOST\n",
            "void only_host() {\n",
            "#endif\n",
        );
        assert!(check_balanced_braces(src).is_ok());
        assert!(check_balanced_braces("void f() { ").is_err());
        assert!(check_balanced_braces("void f() } ").is_err());
    }

    #[test]
    fn validate_gpu_ir_structure_and_hermetic_compile_gates() {
        assert!(validate_gpu_ir_structure(GpuTarget::Spirv, "   ").is_err());
        assert!(validate_gpu_ir_structure(GpuTarget::Cuda, "void main() {}").is_err());
        assert!(validate_gpu_ir_structure(GpuTarget::Spirv, "void main() {}").is_err());
        assert!(validate_cuda_arch("sm_bad").is_err());

        assert_eq!(
            probe_gpu_toolchain(GpuTarget::Spirv).target,
            GpuTarget::Spirv
        );
        assert_eq!(probe_gpu_toolchain(GpuTarget::Cuda).target, GpuTarget::Cuda);

        let (m, names) = minimal_zir(false);
        let out_dir =
            std::env::temp_dir().join(format!("zed_hermetic_unit_cov_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&out_dir);
        assert!(
            compile_gpu_or_validate_hermetic(
                &m,
                &names,
                AtomTable::default(),
                GpuTarget::Spirv,
                false,
                &out_dir.join("unit.spv"),
                test_ozaki_cert,
            )
            .is_ok()
        );
        assert!(
            compile_gpu_or_validate_hermetic(
                &m,
                &names,
                AtomTable::default(),
                GpuTarget::Cuda,
                false,
                &out_dir.join("unit.cu.bin"),
                test_ozaki_cert,
            )
            .is_ok()
        );
        // Exercise both available==false and available==true dispatch paths deterministically.
        let ctx = HermeticCompileCtx {
            z: &m,
            names: &names,
            atoms: AtomTable::default(),
            target: GpuTarget::Spirv,
            debug: false,
        };
        assert!(matches!(
            compile_gpu_or_validate_with_status(
                &ctx,
                &out_dir.join("unit_unavail.spv"),
                test_ozaki_cert,
                GpuToolchainStatus {
                    target: GpuTarget::Spirv,
                    available: false,
                    missing_tools: vec!["glslc"],
                },
            ),
            Ok(GpuCompileOutcome::HermeticValidatedOnly { .. })
        ));
        let _ = compile_gpu_or_validate_with_status(
            &ctx,
            &out_dir.join("unit_avail.spv"),
            test_ozaki_cert,
            GpuToolchainStatus {
                target: GpuTarget::Spirv,
                available: true,
                missing_tools: Vec::new(),
            },
        );
        let _ = std::fs::remove_dir_all(&out_dir);

        let (cm, cnames) = minimal_zir(true);
        let meta = GpuPlacementMetadata {
            gpu_offloaded_values: 1,
            ..Default::default()
        };
        assert!(
            lower_gpu_with_placement(
                &cm,
                &cnames,
                AtomTable::default(),
                GpuTarget::Spirv,
                false,
                &meta,
                test_ozaki_cert,
            )
            .is_err()
        );
        assert!(
            lower_gpu(
                &cm,
                &cnames,
                AtomTable::default(),
                GpuTarget::Spirv,
                false,
                test_ozaki_cert,
            )
            .is_err()
        );
    }
}
