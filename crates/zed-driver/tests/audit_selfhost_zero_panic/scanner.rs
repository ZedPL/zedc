//! Representative & top-level module sweep across `zed/selfhost/**` (18 subdirs)
//! and `zed/backend/**` (7 subdirs).
//!
//! Classifies every root cleanly, collects exact file+line locations for all
//! diagnostics (`W_UNREACHABLE_HANDLER`, `E_UNREACHABLE_MATCH_ARM`, warnings,
//! errors) and residual ZIR potential-panic sites, and enforces exact fail-closed
//! regression upper-bounds on every clean and in-flight module.

use std::error::Error;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use zed_diag::Severity;
use zed_driver::{
    CompileConfig, MiddleEndLevel, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file,
};
use zed_span::SourceMap;

use super::zir_audit::{ZirAuditCounts, ZirFinding, scan_zir_detailed};

/// Fail-closed regression tier for a representative compiler module root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CleanTier {
    /// Clean module: MUST compile with 0 errors and stay within exact warning /
    /// unproved-op regression upper-bounds (fail-closed on any regression).
    CleanZeroErrors {
        max_warnings: usize,
        max_unproved_ops: usize,
    },
}

/// Specification of one representative module root to audit.
#[derive(Clone, Copy, Debug)]
pub struct ModuleTarget {
    pub group: &'static str,
    pub rel_path: &'static str,
    pub tier: CleanTier,
}

/// All 25 representative roots spanning 18 `zed/selfhost/*` + 7 `zed/backend/*` subdirs.
/// All 25/25 roots are strictly 0-error, 0-warning with exact unproved-op ratchets.
pub const MODULE_TARGETS: &[ModuleTarget] = &[
    // Core selfhost subtrees (fail-closed on any error, warning, or unproved-op regression)
    ModuleTarget {
        group: "selfhost/syntax",
        rel_path: "zed/selfhost/syntax/lexer.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 57,
        },
    },
    ModuleTarget {
        group: "selfhost/hash",
        rel_path: "zed/selfhost/hash/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 103,
        },
    },
    ModuleTarget {
        group: "selfhost/intern",
        rel_path: "zed/selfhost/intern/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 127,
        },
    },
    ModuleTarget {
        group: "selfhost/span",
        rel_path: "zed/selfhost/span/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 48,
        },
    },
    ModuleTarget {
        group: "selfhost/stage1_driver",
        rel_path: "zed/selfhost/stage1_driver/s1_types.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 11,
        },
    },
    ModuleTarget {
        group: "selfhost/diag",
        rel_path: "zed/selfhost/diag/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 172,
        },
    },
    ModuleTarget {
        group: "selfhost/types",
        rel_path: "zed/selfhost/types/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 548,
        },
    },
    ModuleTarget {
        group: "selfhost/domains",
        rel_path: "zed/selfhost/domains/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 96,
        },
    },
    ModuleTarget {
        group: "selfhost/resolve",
        rel_path: "zed/selfhost/resolve/export_hash.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 221,
        },
    },
    ModuleTarget {
        group: "selfhost/zir",
        rel_path: "zed/selfhost/zir/ir.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 154,
        },
    },
    ModuleTarget {
        group: "selfhost/check",
        rel_path: "zed/selfhost/check/failure.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 1286,
        },
    },
    ModuleTarget {
        group: "selfhost/verify",
        rel_path: "zed/selfhost/verify/cert.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 94,
        },
    },
    ModuleTarget {
        group: "selfhost/opt",
        rel_path: "zed/selfhost/opt/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 168,
        },
    },
    ModuleTarget {
        group: "selfhost/stage",
        rel_path: "zed/selfhost/stage/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 3051,
        },
    },
    ModuleTarget {
        group: "selfhost/codegen",
        rel_path: "zed/selfhost/codegen/c_abi.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 136,
        },
    },
    ModuleTarget {
        group: "selfhost/rt",
        rel_path: "zed/selfhost/rt/word.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 0,
        },
    },
    ModuleTarget {
        group: "selfhost/driver",
        rel_path: "zed/selfhost/driver/pipeline.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 3625,
        },
    },
    ModuleTarget {
        group: "selfhost/zedc",
        rel_path: "zed/selfhost/zedc/commands.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 98,
        },
    },
    // Pure-Zed backend roots (7 subdirs)
    ModuleTarget {
        group: "backend/x64_full",
        rel_path: "zed/backend/x64_full/encode.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 40,
        },
    },
    ModuleTarget {
        group: "backend/arm64_full",
        rel_path: "zed/backend/arm64_full/lib.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 36,
        },
    },
    ModuleTarget {
        group: "backend/wasm_full",
        rel_path: "zed/backend/wasm_full/lower.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 37,
        },
    },
    ModuleTarget {
        group: "backend/gpu_full",
        rel_path: "zed/backend/gpu_full/kernel_verify.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 2,
        },
    },
    ModuleTarget {
        group: "backend/abi",
        rel_path: "zed/backend/abi/call_frame.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 18,
        },
    },
    ModuleTarget {
        group: "backend/link",
        rel_path: "zed/backend/link/elf64_link.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 20,
        },
    },
    ModuleTarget {
        group: "backend/mop_verify",
        rel_path: "zed/backend/mop_verify/check.zed",
        tier: CleanTier::CleanZeroErrors {
            max_warnings: 0,
            max_unproved_ops: 12,
        },
    },
];

/// One recorded diagnostic site with exact file, line, column, and code.
#[derive(Clone, Debug)]
pub struct DiagSite {
    pub code: &'static str,
    pub severity: Severity,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub headline: String,
}

/// Complete audit result for one representative module root.
#[derive(Clone, Debug)]
pub struct ModuleAuditResult {
    pub target: ModuleTarget,
    pub workspace_files: usize,
    pub error_count: usize,
    pub warning_count: usize,
    pub w_unreachable_handler: usize,
    pub e_unreachable_match_arm: usize,
    pub diag_sites: Vec<DiagSite>,
    pub residual_counts: ZirAuditCounts,
    pub residual_findings: Vec<ZirFinding>,
    pub load_error: Option<String>,
}

/// Returns the repository root directory relative to `CARGO_MANIFEST_DIR`.
#[must_use]
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_diag_sites(
    diags: &[zed_diag::DiagDoc],
    sources: &SourceMap,
    out: &mut Vec<DiagSite>,
) -> (usize, usize, usize, usize) {
    let (mut errs, mut warns, mut w_uh, mut e_uma) = (0, 0, 0, 0);
    for d in diags {
        let code = d.code.as_str();
        match d.severity {
            Severity::Error => errs += 1,
            Severity::Warning => warns += 1,
            _ => {}
        }
        if code == "W_UNREACHABLE_HANDLER" {
            w_uh += 1;
        }
        if code == "E_UNREACHABLE_MATCH_ARM" {
            e_uma += 1;
        }
        let (file, line, col) = d.labels.first().map_or_else(
            || ("<no-span>".to_string(), 0, 0),
            |lbl| {
                let fname = sources
                    .file_name(lbl.span.file)
                    .unwrap_or("<unknown>")
                    .to_string();
                let lc = sources.line_col(lbl.span.file, lbl.span.start);
                match lc {
                    Some(p) => (fname, p.line, p.col),
                    None => (fname, 0, 0),
                }
            },
        );
        out.push(DiagSite {
            code,
            severity: d.severity,
            file,
            line,
            col,
            headline: d.headline.clone(),
        });
    }
    (errs, warns, w_uh, e_uma)
}

fn failed_audit(
    target: ModuleTarget,
    workspace_files: usize,
    diag_sites: Vec<DiagSite>,
    load_error: Option<String>,
) -> ModuleAuditResult {
    ModuleAuditResult {
        target,
        workspace_files,
        error_count: 1,
        warning_count: 0,
        w_unreachable_handler: 0,
        e_unreachable_match_arm: 0,
        diag_sites,
        residual_counts: ZirAuditCounts::default(),
        residual_findings: Vec::new(),
        load_error,
    }
}

/// Audits a single [`ModuleTarget`] by loading its workspace, linking, compiling,
/// and scanning its lowered `ResidualZir`.
#[must_use]
pub fn audit_module_target(root: &Path, target: ModuleTarget) -> ModuleAuditResult {
    let entry = root.join(target.rel_path);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = match load_workspace_from_file(&entry, &pkg) {
        Ok(ws) => ws,
        Err(err) => return failed_audit(target, 0, Vec::new(), Some(err.to_string())),
    };
    let mut diag_sites = Vec::new();
    let ws_files = ws.units.len();
    let (ws_errs, ws_warns, ws_wuh, ws_euma) =
        collect_diag_sites(ws.diagnostics.as_slice(), &ws.sources, &mut diag_sites);
    if ws_errs > 0 {
        return ModuleAuditResult {
            target,
            workspace_files: ws_files,
            error_count: ws_errs,
            warning_count: ws_warns,
            w_unreachable_handler: ws_wuh,
            e_unreachable_match_arm: ws_euma,
            diag_sites,
            residual_counts: ZirAuditCounts::default(),
            residual_findings: Vec::new(),
            load_error: None,
        };
    }
    let linked = link_workspace_to_source(&ws);
    let unit = match compile_source_with_mode(
        target.rel_path,
        &linked,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    ) {
        Ok(u) => u,
        Err(err) => return failed_audit(target, ws_files, diag_sites, Some(err.to_string())),
    };
    let (c_errs, c_warns, c_wuh, c_euma) =
        collect_diag_sites(unit.diagnostics.as_slice(), &unit.sources, &mut diag_sites);
    let (residual_counts, residual_findings) = match unit.residual() {
        Some(res) => {
            let rep = scan_zir_detailed(&res.residual_module, &unit.interner, &unit.sources, 64);
            (rep.counts, rep.findings)
        }
        None => (ZirAuditCounts::default(), Vec::new()),
    };
    ModuleAuditResult {
        target,
        workspace_files: ws_files,
        error_count: ws_errs + c_errs,
        warning_count: ws_warns + c_warns,
        w_unreachable_handler: ws_wuh + c_wuh,
        e_unreachable_match_arm: ws_euma + c_euma,
        diag_sites,
        residual_counts,
        residual_findings,
        load_error: None,
    }
}

/// Runs the full 25-target static totality & diagnostics sweep and returns all results.
pub fn run_full_sweep(root: &Path) -> Vec<ModuleAuditResult> {
    MODULE_TARGETS
        .iter()
        .copied()
        .map(|t| audit_module_target(root, t))
        .collect()
}

/// Enforces fail-closed regression upper-bounds on every audited module target.
pub fn assert_sweep_bounds(results: &[ModuleAuditResult]) -> Result<(), Box<dyn Error>> {
    let mut violations = Vec::new();
    for r in results {
        match r.target.tier {
            CleanTier::CleanZeroErrors {
                max_warnings,
                max_unproved_ops,
            } => {
                if r.error_count > 0 || r.load_error.is_some() {
                    violations.push(format!(
                        "[CLEAN REGRESSION] {} ({}): errors={}, load_err={:?}",
                        r.target.group, r.target.rel_path, r.error_count, r.load_error
                    ));
                }
                if r.warning_count > max_warnings {
                    violations.push(format!(
                        "[WARN REGRESSION] {} ({}): warnings={} > cap {}",
                        r.target.group, r.target.rel_path, r.warning_count, max_warnings
                    ));
                }
                if r.residual_counts.unproved_fallible_ops > max_unproved_ops {
                    violations.push(format!(
                        "[UNPROVED_OP REGRESSION] {} ({}): unproved_ops={} > cap {}",
                        r.target.group,
                        r.target.rel_path,
                        r.residual_counts.unproved_fallible_ops,
                        max_unproved_ops
                    ));
                }
            }
        }
    }
    if !violations.is_empty() {
        return Err(violations.join("\n").into());
    }
    Ok(())
}

/// Renders a deterministic Markdown inventory table for all audited modules.
#[must_use]
pub fn render_inventory_markdown(results: &[ModuleAuditResult]) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "| Group | Root | Units | Errs | Warns | W_UNREACH_H | E_UNREACH_ARM \
         | ProvedOps | UnprovedOps | ElseHandle | FailAtom | Bottom | GuardFrame |"
    );
    let _ = writeln!(
        out,
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
    );
    for r in results {
        let c = r.residual_counts;
        let _ = writeln!(
            out,
            "| {} | `{}` | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
            r.target.group,
            r.target.rel_path,
            r.workspace_files,
            r.error_count,
            r.warning_count,
            r.w_unreachable_handler,
            r.e_unreachable_match_arm,
            c.proved_total_fallible_ops,
            c.unproved_fallible_ops,
            c.surviving_else_handles,
            c.failure_atoms_materialized,
            c.unreachable_bottom_values,
            c.runtime_guarded_frames,
        );
    }
    out
}
