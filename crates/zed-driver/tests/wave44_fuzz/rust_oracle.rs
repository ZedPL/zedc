//! Minimal local `anyhow` shim + Rust `xtask` oracle helpers so `crates/xtask/src/*.rs`
//! compiles directly inside the `zed-driver` Wave 44 differential fuzzer without modifying
//! `Cargo.toml` or `Cargo.lock`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Lightweight error type compatible with `anyhow::Result` used by `crates/xtask/src/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Error(pub(crate) String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Self(e.to_string())
    }
}

impl From<std::num::ParseIntError> for Error {
    fn from(e: std::num::ParseIntError) -> Self {
        Self(e.to_string())
    }
}

impl From<std::str::Utf8Error> for Error {
    fn from(e: std::str::Utf8Error) -> Self {
        Self(e.to_string())
    }
}

pub(crate) type Result<T> = std::result::Result<T, Error>;

pub(crate) trait Context<T> {
    fn context(self, msg: &str) -> Result<T>;
    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T>;
}

impl<T, E: fmt::Display> Context<T> for std::result::Result<T, E> {
    fn context(self, msg: &str) -> Result<T> {
        self.map_err(|e| Error(format!("{msg}: {e}")))
    }

    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T> {
        self.map_err(|e| Error(format!("{}: {e}", f())))
    }
}

impl<T> Context<T> for Option<T> {
    fn context(self, msg: &str) -> Result<T> {
        self.ok_or_else(|| Error(msg.to_owned()))
    }

    fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T> {
        self.ok_or_else(|| Error(f()))
    }
}

macro_rules! bail {
    ($($arg:tt)*) => {
        return Err($crate::anyhow::Error(format!($($arg)*)))
    };
}
pub(crate) use bail;

/// Mirrors `verify_acyclic` in `crates/xtask/src/main.rs`.
pub(crate) fn verify_acyclic(edges: &BTreeMap<String, Vec<String>>) -> Result<()> {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    let mut stack: Vec<(&str, usize)> = Vec::new();
    for start in edges.keys() {
        if state.get(start.as_str()).copied().unwrap_or(0) != 0 {
            continue;
        }
        state.insert(start.as_str(), 1);
        stack.push((start.as_str(), 0));
        while let Some((node, idx)) = stack.last_mut() {
            let cur = *node;
            let nexts = edges.get(cur).map_or(&[][..], Vec::as_slice);
            if *idx < nexts.len() {
                let target = nexts[*idx].as_str();
                *idx += 1;
                match state.get(target).copied().unwrap_or(0) {
                    1 => bail!("cycle detected reaching `{target}` from `{cur}`"),
                    0 => {
                        state.insert(target, 1);
                        stack.push((target, 0));
                    }
                    _ => {}
                }
            } else {
                state.insert(cur, 2);
                stack.pop();
            }
        }
    }
    Ok(())
}

/// Exact unrounded `95.0%` coverage check matching `crates/xtask/src/cov.rs`.
pub(crate) fn rust_meets_min_coverage(covered: u64, count: u64) -> bool {
    u128::from(covered) * 20 >= u128::from(count) * 19
}

/// Rust oracle matching `check_cov_json_report("", [], json, 1)` in `zed_xtask/cov.zed`
/// and `enforce_coverage_report` in `crates/xtask/src/cov.rs`.
pub(crate) fn rust_check_cov_json_report(json: &str) -> std::result::Result<usize, String> {
    let observed = crate::cov_json::parse_llvm_cov_export(json).map_err(|e| e.0)?;
    let mut by_rel: BTreeMap<&str, &crate::cov_json::FileCoverage> = BTreeMap::new();
    for entry in &observed {
        if by_rel.insert(entry.filename.as_str(), entry).is_some() {
            return Err(format!(
                "duplicate llvm-cov export entry for {}",
                entry.filename
            ));
        }
    }
    let mut checked = BTreeSet::new();
    let mut failures = Vec::new();
    for entry in &observed {
        let rel = entry.filename.as_str();
        let name = rel.rsplit('/').next().unwrap_or(rel);
        let is_test = name == "tests.rs" || name.ends_with("_tests.rs");
        if !checked.contains(rel) && !is_test && rel.starts_with("crates/") && rel.contains("/src/")
        {
            checked.insert(rel);
            let ok = rust_meets_min_coverage(entry.regions.covered, entry.regions.count)
                && rust_meets_min_coverage(entry.functions.covered, entry.functions.count)
                && rust_meets_min_coverage(entry.lines.covered, entry.lines.count);
            if !ok {
                failures.push(rel.to_owned());
            }
        }
    }
    if !failures.is_empty() {
        return Err(format!(
            "coverage threshold failed ({} file(s))",
            failures.len()
        ));
    }
    Ok(checked.len())
}

/// Rust oracle matching `check_plan_dag_text` in `zed_xtask/plan_dag_validate.zed`.
pub(crate) fn rust_check_plan_dag_text(markdown: &str) -> std::result::Result<usize, String> {
    let rows = crate::plan_dag::parse_plan_dag(markdown).map_err(|e| e.0)?;
    if rows.is_empty() {
        return Err("docs/plan_dag.md parsed 0 rows".to_owned());
    }
    let rings = crate::plan_dag::parse_rings(markdown);
    crate::plan_dag_validate::validate_rings(&rings, &rows).map_err(|e| e.0)?;
    crate::plan_dag_validate::validate_plan_rows(&rows).map_err(|e| e.0)?;
    let sub_rows = crate::plan_dag::parse_sub_plan_dag(markdown).map_err(|e| e.0)?;
    crate::plan_dag_validate::validate_sub_plan_rows(&rows, &sub_rows).map_err(|e| e.0)?;
    Ok(rows.len())
}
