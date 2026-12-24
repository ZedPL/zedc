//! Target-aware compilation pipeline entrypoints folding `target_os()` and
//! `target_isa()` at stratum `S0` before optimization and codegen.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_syntax::SyntaxMode;
use zed_zir::TargetPlatform;

use crate::DriverError;
use crate::middle_end::CompileConfig;
use crate::pipeline::{CompiledUnit, compile_prepared_source_for_target};
use crate::prelude::prepare_source_with_mode;
use crate::unit_link::{
    CompiledWorkspace, link_workspace_to_source_mapped, ok_ws, ws_uses_prelude,
};
use crate::unit_link_map::{LinkedSpanMap, remap_compiled_unit_spans};
use crate::workspace_fs::{read_unit_source, source_has_imports};
use crate::workspace_loader::{
    PackageConfig, discover_package_root, load_workspace_with_overlays_opts,
};

/// Compiles `source` for an explicit stratum-`S0` [`TargetPlatform`]
/// (`target_os()` / `target_isa()`).
pub fn compile_source_for_target(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    target_platform: TargetPlatform,
) -> Result<CompiledUnit, DriverError> {
    compile_source_with_mode_taint_and_target(
        file_name,
        source,
        config,
        SyntaxMode::DotAssign,
        None,
        target_platform,
    )
}

/// Compiles `source` for a target triple string (e.g. `"x86_64-linux"`,
/// `"aarch64-macos"`, `"x86_64-windows"`, `"wasm32-wasi"`, `"riscv64-linux"`),
/// folding `target_os()` / `target_isa()` at `S0` and tree-shaking all
/// non-target branches, helpers, and literal strings.
pub fn compile_source_for_triple(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    triple: &str,
) -> Result<CompiledUnit, DriverError> {
    let platform = TargetPlatform::from_triple(triple)
        .ok_or_else(|| DriverError::Runtime(format!("unsupported target triple `{triple}`")))?;
    compile_source_for_target(file_name, source, config, platform)
}

/// Compiles `source` with explicit [`SyntaxMode`], optional taint config, and
/// [`TargetPlatform`].
pub fn compile_source_with_mode_taint_and_target(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    mode: SyntaxMode,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
    target_platform: TargetPlatform,
) -> Result<CompiledUnit, DriverError> {
    let prepared = prepare_source_with_mode(source, config.use_prelude, mode);
    compile_prepared_source_for_target(
        file_name,
        prepared,
        config,
        mode,
        taint_cfg,
        target_platform,
    )
}

/// Compiles a workspace entry file for an explicit stratum-`S0` [`TargetPlatform`].
pub fn compile_workspace_file_for_target(
    entry_file: &Path,
    config: PackageConfig,
    target_platform: TargetPlatform,
) -> Result<CompiledWorkspace, DriverError> {
    compile_workspace_with_overlays_for_target(
        entry_file,
        config,
        &BTreeMap::new(),
        false,
        target_platform,
    )
    .map(|(ws, _)| ws)
}

pub(crate) fn try_single_file_fast_path_for_target(
    entry_file: &Path,
    config: &PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    cfg: CompileConfig,
    keep_source: bool,
    target_platform: TargetPlatform,
) -> Result<Option<CompiledWorkspace>, DriverError> {
    let canon = fs::canonicalize(entry_file).unwrap_or_else(|_| entry_file.to_path_buf());
    let source = read_unit_source(overlays, &canon, entry_file)?;
    if discover_package_root(entry_file).is_some()
        || config.verify_pins
        || source_has_imports(&source)
    {
        return Ok(None);
    }
    let name = entry_file.display().to_string();
    let unit = compile_source_with_mode_taint_and_target(
        &name,
        &source,
        cfg,
        config.syntax_mode,
        None,
        target_platform,
    )?;
    let diagnostics = unit.diagnostics.clone();
    Ok(Some(CompiledWorkspace {
        workspace: None,
        linked_source: keep_source.then_some(source),
        compiled: Some(unit),
        diagnostics,
    }))
}

pub(crate) fn compile_workspace_with_overlays_for_target(
    entry_file: &Path,
    config: PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
    target_platform: TargetPlatform,
) -> Result<(CompiledWorkspace, Option<LinkedSpanMap>), DriverError> {
    let mut cfg = CompileConfig {
        stage_limits: config.stage_limits,
        use_prelude: true,
        middle_end: config.middle_end,
    };
    if let Some(cw) = try_single_file_fast_path_for_target(
        entry_file,
        &config,
        overlays,
        cfg,
        true,
        target_platform,
    )? {
        return Ok((cw, None));
    }
    let ws = load_workspace_with_overlays_opts(entry_file, &config, overlays, allow_test_harness)?;
    if ws.has_errors() {
        let diags = ws.diagnostics.clone();
        return ok_ws(Some(ws), None, None, diags, None);
    }
    let mut parallel_units = 0;
    let (linked, mut span_map) = link_workspace_to_source_mapped(
        &ws,
        config.link_workers,
        ws.syntax_mode,
        &mut parallel_units,
    );
    cfg.use_prelude = ws_uses_prelude(&ws);
    let name = entry_file.display().to_string();
    let mut unit = compile_source_with_mode_taint_and_target(
        &name,
        &linked,
        cfg,
        ws.syntax_mode,
        None,
        target_platform,
    )?;
    unit.staged.staging.parallel_link_units = parallel_units;
    remap_compiled_unit_spans(&mut span_map, &ws, &mut unit);
    let diags = unit.diagnostics.clone();
    ok_ws(Some(ws), Some(linked), Some(unit), diags, Some(span_map))
}
