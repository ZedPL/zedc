//! Plain-text and JSON (`zedc.cover.workspace.v1`) report renderers for [`super::workspace`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde_json::json;

pub(super) struct FileCovRow {
    pub(super) rel: String,
    pub(super) subdir: String,
    pub(super) imported: bool,
    pub(super) funcs_hit: usize,
    pub(super) funcs_total: usize,
    pub(super) branches_hit: usize,
    pub(super) branches_total: usize,
    pub(super) func_pct: f64,
    pub(super) branch_pct: f64,
    pub(super) uncovered: Vec<String>,
}

#[derive(Default)]
pub(super) struct DirRollup {
    pub(super) prod_files: usize,
    pub(super) imported_files: usize,
    pub(super) passing_files: usize,
    pub(super) funcs_hit: usize,
    pub(super) funcs_total: usize,
    pub(super) branches_hit: usize,
    pub(super) branches_total: usize,
}

pub(super) fn pct(hit: usize, total: usize) -> f64 {
    if total == 0 {
        100.0
    } else {
        100.0 * hit as f64 / total as f64
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "renders workspace summary in plain or JSON form"
)]
pub(super) fn render_report(
    root: &Path,
    tests: &[(PathBuf, String)],
    rows: &[FileCovRow],
    dirs: &BTreeMap<String, DirRollup>,
    failed_tests: &[(String, String)],
    shadow_violations: &[String],
    below_min: &[&FileCovRow],
    totals: (usize, usize, usize, usize, usize),
    min_pct: Option<f64>,
    json_mode: bool,
) -> String {
    let (tot_imp, tot_fh, tot_ft, tot_bh, tot_bt) = totals;
    if json_mode {
        let dir_json: Vec<_> = dirs
            .iter()
            .map(|(k, d)| {
                json!({
                    "dir": k,
                    "prod_files": d.prod_files,
                    "imported_files": d.imported_files,
                    "passing_files": d.passing_files,
                    "funcs_hit": d.funcs_hit,
                    "funcs_total": d.funcs_total,
                    "func_pct": pct(d.funcs_hit, d.funcs_total),
                    "branches_hit": d.branches_hit,
                    "branches_total": d.branches_total,
                    "branch_pct": pct(d.branches_hit, d.branches_total),
                })
            })
            .collect();
        let file_json: Vec<_> = rows
            .iter()
            .map(|r| {
                json!({
                    "file": r.rel,
                    "imported": r.imported,
                    "funcs_hit": r.funcs_hit,
                    "funcs_total": r.funcs_total,
                    "func_pct": r.func_pct,
                    "branches_hit": r.branches_hit,
                    "branches_total": r.branches_total,
                    "branch_pct": r.branch_pct,
                    "uncovered": r.uncovered,
                })
            })
            .collect();
        let fail_json: Vec<_> = failed_tests
            .iter()
            .map(|(f, e)| json!({"test": f, "error": e}))
            .collect();
        return json!({
            "schema": "zedc.cover.workspace.v1",
            "root": root.display().to_string(),
            "tests_total": tests.len(),
            "tests_passed": tests.len().saturating_sub(failed_tests.len()),
            "tests_failed": failed_tests.len(),
            "shadow_violations": shadow_violations,
            "prod_total": rows.len(),
            "prod_imported": tot_imp,
            "min_pct": min_pct,
            "below_min_count": below_min.len(),
            "imported_func_pct": pct(tot_fh, tot_ft),
            "imported_branch_pct": pct(tot_bh, tot_bt),
            "directories": dir_json,
            "files": file_json,
            "failed_tests": fail_json,
        })
        .to_string();
    }
    let mut out = format!(
        "workspace cover {}: tests {}/{} passed (shadow_violations={}), prod {}/{} imported, funcs {}/{} ({:.2}%), branches {}/{} ({:.2}%)",
        root.display(),
        tests.len().saturating_sub(failed_tests.len()),
        tests.len(),
        shadow_violations.len(),
        tot_imp,
        rows.len(),
        tot_fh,
        tot_ft,
        pct(tot_fh, tot_ft),
        tot_bh,
        tot_bt,
        pct(tot_bh, tot_bt),
    );
    for (name, d) in dirs {
        let _ = write!(
            out,
            "\n  dir {:<20} prod={:<4} imported={:<4} funcs={}/{} ({:.1}%) branches={}/{} ({:.1}%)",
            name,
            d.prod_files,
            d.imported_files,
            d.funcs_hit,
            d.funcs_total,
            pct(d.funcs_hit, d.funcs_total),
            d.branches_hit,
            d.branches_total,
            pct(d.branches_hit, d.branches_total),
        );
    }
    for (f, e) in failed_tests.iter().take(20) {
        let _ = write!(out, "\n  [FAIL] {f}: {}", e.lines().next().unwrap_or(e));
    }
    for s in shadow_violations.iter().take(20) {
        let _ = write!(out, "\n  [SHADOW] {s}: hit 0 production sites");
    }
    for r in below_min.iter().take(30) {
        let _ = write!(
            out,
            "\n  [BELOW_MIN] {}: imported={} funcs={}/{} ({:.1}%) branches={}/{} ({:.1}%)",
            r.rel,
            r.imported,
            r.funcs_hit,
            r.funcs_total,
            r.func_pct,
            r.branches_hit,
            r.branches_total,
            r.branch_pct
        );
    }
    out
}
