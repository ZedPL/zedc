//! Repository-wide hygiene & canonical formatting idempotence audit across
//! `zed/selfhost/**` and `zed/backend/**`.
//!
//! Enforces:
//! - `OVER_500 == 0` (`<= 500` LOC on every `.zed` file),
//! - zero hardcoded user-home paths,
//! - zero executable `.filter(` method syntax (allowing only documented diagnostic
//!   catalog migration help strings),
//! - `zedc fmt --check` (`format_path(dir, true)`) idempotence on the 6 clean
//!   selfhost subtrees (`syntax`, `stage1_driver`, `hash`, `intern`, `span`, `diag`).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{FormatFileStatus, format_path};

/// Clean selfhost subtrees verified for canonical `zedc fmt --check` idempotence.
pub const CLEAN_FMT_SUBTREES: &[&str] = &[
    "zed/selfhost/syntax",
    "zed/selfhost/stage1_driver",
    "zed/selfhost/hash",
    "zed/selfhost/intern",
    "zed/selfhost/span",
    "zed/selfhost/diag",
];

/// Summary counts produced by the static hygiene walk.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HygieneSummary {
    pub selfhost_files: usize,
    pub backend_files: usize,
    pub over_500_files: Vec<(String, usize)>,
    pub home_path_hits: Vec<(String, usize)>,
    pub filter_code_hits: Vec<(String, usize)>,
    pub filter_string_doc_hits: Vec<(String, usize)>,
    pub max_loc_seen: usize,
    pub max_loc_file: String,
}

/// Recursively collects all `.zed` files under `dir` in deterministic sorted order.
pub fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

/// Strips `//` line comments and double-quoted string literals from a single line
/// so executable `.filter(` detection does not false-positive on diagnostic help text.
#[must_use]
pub fn strip_strings_and_line_comments(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        out.push(char::from(bytes[i]));
        i += 1;
    }
    out
}

fn scan_tree(
    root: &Path,
    subdir: &str,
    summary: &mut HygieneSummary,
) -> Result<usize, Box<dyn Error>> {
    let mut files = Vec::new();
    collect_zed_files(&root.join(subdir), &mut files)?;
    files.sort();
    let needle_filter = [".", "filter("].concat();
    let needle_home = ["/", "home", "/"].concat();
    for path in &files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let text = fs::read_to_string(path)?;
        let line_count = text.lines().count();
        if line_count > summary.max_loc_seen {
            summary.max_loc_seen = line_count;
            summary.max_loc_file = rel.clone();
        }
        if line_count > 500 {
            summary.over_500_files.push((rel.clone(), line_count));
        }
        for (idx, line) in text.lines().enumerate() {
            let line_no = idx + 1;
            if line.contains(&needle_home) {
                summary.home_path_hits.push((rel.clone(), line_no));
            }
            if line.contains(&needle_filter) {
                let code_only = strip_strings_and_line_comments(line);
                if code_only.contains(&needle_filter) {
                    summary.filter_code_hits.push((rel.clone(), line_no));
                } else {
                    summary.filter_string_doc_hits.push((rel.clone(), line_no));
                }
            }
        }
    }
    Ok(files.len())
}

/// Runs the complete hygiene scan across `zed/selfhost/**` and `zed/backend/**`.
pub fn audit_selfhost_and_backend_hygiene(root: &Path) -> Result<HygieneSummary, Box<dyn Error>> {
    let mut summary = HygieneSummary::default();
    summary.selfhost_files = scan_tree(root, "zed/selfhost", &mut summary)?;
    summary.backend_files = scan_tree(root, "zed/backend", &mut summary)?;
    Ok(summary)
}

/// Verifies `zedc fmt --check` (`format_path(dir, true)`) idempotence across
/// all [`CLEAN_FMT_SUBTREES`], returning `(checked_files, drift_files)`.
pub fn audit_clean_subtrees_fmt_check(root: &Path) -> Result<(usize, Vec<String>), Box<dyn Error>> {
    let mut checked = 0usize;
    let mut drift = Vec::new();
    for sub in CLEAN_FMT_SUBTREES {
        let rep = format_path(&root.join(sub), true)?;
        checked += rep.files.len();
        for f in &rep.files {
            match &f.status {
                FormatFileStatus::Unchanged => {}
                FormatFileStatus::NeedsFormat => {
                    let rel = f
                        .path
                        .strip_prefix(root)
                        .unwrap_or(&f.path)
                        .display()
                        .to_string();
                    drift.push(format!("NeedsFormat: {rel}"));
                }
                FormatFileStatus::Failed(msg) => {
                    let rel = f
                        .path
                        .strip_prefix(root)
                        .unwrap_or(&f.path)
                        .display()
                        .to_string();
                    drift.push(format!("Failed({rel}): {msg}"));
                }
                FormatFileStatus::Formatted => {
                    drift.push(format!("UnexpectedWrite: {}", f.path.display()));
                }
            }
        }
    }
    Ok((checked, drift))
}
