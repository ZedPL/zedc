//! Import-graph population, prelude selection, multi-unit resolution, and
//! transitive capability grant checking for [`super`].

#![forbid(unsafe_code)]

use std::path::Path;

use zed_resolve::{
    GrantPolicy, ImportSpec, PackageManifest, PreludeConfig, ResolvedWorkspace, UnitGraph, UnitId,
    WorkspaceUnitInput, extract_all_imports_from_ast, extract_imports_from_ast,
    resolve_workspace_with_prelude,
};
use zed_span::FileId;

use super::LoaderState;
use crate::diag_bridge::resolve_errors_to_docs;
use crate::workspace_diags::{check_reserved_user_decls, grant_violation_to_doc};
use crate::workspace_ext::{
    LIBZED_PKG_NAME, WorkspaceGrantCtx, canonicalize_import_segs, check_workspace_all_grants,
    rewrite_import_spec,
};
use crate::workspace_fs::resolve_unit_file;

/// Canonicalizes an import from a unit whose own `zed.manifest` root may be nested inside
/// `root_pkg` (e.g. `zed/lib/ml/llama/num.zed` importing sibling `num_consts` under `zed/lib`).
pub(super) fn canonicalize_unit_import_segs(
    root_pkg: Option<&Path>,
    unit_pkg_root: &Path,
    cur_unit_path: &[String],
    raw_segs: &[String],
) -> Vec<String> {
    let canon = canonicalize_import_segs(cur_unit_path, raw_segs);
    if canon.first().map(String::as_str) == Some(LIBZED_PKG_NAME) {
        return canon;
    }
    if let Some(root) = root_pkg
        && unit_pkg_root != root
        && let Ok(rel) = unit_pkg_root.strip_prefix(root)
    {
        let mut prefix: Vec<String> = rel
            .components()
            .filter_map(|c| c.as_os_str().to_str().map(str::to_owned))
            .collect();
        if !prefix.is_empty() && resolve_unit_file(unit_pkg_root, &canon).is_file() {
            prefix.extend(canon);
            return prefix;
        }
    }
    canon
}

fn rewrite_unit_import_spec(
    root_pkg: Option<&Path>,
    unit_pkg_root: &Path,
    cur_unit_path: &[String],
    mut spec: ImportSpec,
    interner: &mut zed_intern::Interner,
) -> ImportSpec {
    let raw_segs: Vec<String> = spec
        .path
        .iter()
        .map(|&s| interner.resolve_or_empty(s).to_owned())
        .collect();
    let canon = canonicalize_unit_import_segs(root_pkg, unit_pkg_root, cur_unit_path, &raw_segs);
    if canon != raw_segs {
        spec.path = canon.iter().map(|s| interner.intern(s)).collect();
        spec
    } else {
        rewrite_import_spec(cur_unit_path, spec, interner)
    }
}

pub(super) fn populate_import_graphs(st: &mut LoaderState<'_>, entry_unit: UnitId) -> UnitGraph {
    let mut cycle_graph = UnitGraph::new();
    let root_pkg = st.package_root.clone();
    for u in &st.units {
        let syms: Vec<_> = u.path.iter().map(|s| st.interner.intern(s)).collect();
        let cid = cycle_graph.add_unit(syms);
        for spec in extract_imports_from_ast(&u.parsed.arena, &u.parsed.top_decls) {
            let spec = rewrite_unit_import_spec(
                root_pkg.as_deref(),
                &u.package_root,
                &u.path,
                spec,
                &mut st.interner,
            );
            st.graph.add_import(u.id, spec);
        }
        for spec in extract_all_imports_from_ast(&u.parsed.arena, &u.parsed.top_decls) {
            let spec = rewrite_unit_import_spec(
                root_pkg.as_deref(),
                &u.package_root,
                &u.path,
                spec,
                &mut st.interner,
            );
            cycle_graph.add_import(cid, spec);
        }
        check_reserved_user_decls(
            &u.parsed.arena,
            &u.parsed.top_decls,
            &st.interner,
            st.allow_test_harness && u.id == entry_unit,
            &mut st.diagnostics,
        );
    }
    cycle_graph
}

fn select_workspace_prelude(
    manifest: Option<&PackageManifest>,
    st: &mut LoaderState<'_>,
) -> (PreludeConfig, Vec<UnitId>) {
    let manifest_prelude_uid = manifest
        .and_then(|m| m.prelude.as_ref())
        .and_then(|segs| st.loaded_by_dotted.get(&segs.join(".")).copied());
    let mut cfg = zed_check::standard_prelude_with_collections(&mut st.interner);
    if let Some(pid) = manifest_prelude_uid {
        (cfg, vec![pid])
    } else {
        let emb = PreludeConfig::embedded_standard(&mut st.interner);
        cfg.unit_types = emb.unit_types;
        cfg.unit_structs = emb.unit_structs;
        cfg.unit_values = emb.unit_values;
        (cfg, Vec::new())
    }
}

pub(super) fn resolve_and_check_grants(
    entry_unit: UnitId,
    manifest: Option<&PackageManifest>,
    manifest_file_id: Option<FileId>,
    manifest_source: Option<&str>,
    grant_policy: GrantPolicy,
    cycle_graph: &UnitGraph,
    st: &mut LoaderState<'_>,
) -> (Option<ResolvedWorkspace>, Vec<UnitId>) {
    let (prelude, prelude_units) = select_workspace_prelude(manifest, st);
    let inputs: Vec<WorkspaceUnitInput<'_>> = st
        .units
        .iter()
        .map(|u| WorkspaceUnitInput {
            unit: u.id,
            arena: &u.parsed.arena,
            top_decls: &u.parsed.top_decls,
        })
        .collect();
    let ws_res = resolve_workspace_with_prelude(
        &mut st.graph,
        &inputs,
        &st.interner,
        &prelude,
        &prelude_units,
    );
    let compile_order = ws_res.compile_order.clone();
    st.diagnostics
        .extend_docs(resolve_errors_to_docs(&ws_res.errors, &st.interner));
    if let Some(root_pkg) = st.package_root.as_deref() {
        let violations = check_workspace_all_grants(&WorkspaceGrantCtx {
            entry_unit,
            root_pkg,
            manifest,
            grant_policy,
            cycle_graph,
            ws_res: &ws_res,
            units: &st.units,
            dep_manifests: &st.dep_manifests,
            interner: &st.interner,
        });
        st.diagnostics.extend_docs(
            violations
                .iter()
                .map(|v| grant_violation_to_doc(v, manifest, manifest_file_id, manifest_source)),
        );
    }
    (Some(ws_res), compile_order)
}
