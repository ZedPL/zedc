//! Parallel workspace coverage aggregator for `zedc cover --workspace`.
//!
//! Runs every real test file under a workspace directory via [`super::runtime::measure_file`],
//! merges per-site probe hits across all runs, enforces the Anti-Shadow Gate
//! (`target_prod_sites_hit > 0` per test file unless `--allow-shadow`), includes
//! unimported production files honestly at `0.00%` in the denominator, and fails
//! closed whenever any test fails, violates the Anti-Shadow Gate, or any production
//! file falls below `--min-pct`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context, Result, bail};

use super::CoverArgs;
use super::probes::Site;
use super::runtime::measure_file;
use super::workspace_render::{DirRollup, FileCovRow, pct, render_report};

type CollectedFiles = (BTreeSet<PathBuf>, Vec<(PathBuf, String)>);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SiteKey {
    kind: String,
    start_byte: u32,
    end_byte: u32,
    arm: usize,
}

#[derive(Clone, Debug)]
struct MergedSite {
    func: String,
    line: u32,
    end_line: u32,
    hits: usize,
}

struct TestRunOutcome {
    test_rel: String,
    err: Option<String>,
    is_zir_lowered: bool,
    prod_sites_hit: usize,
    prod_sites: Vec<(PathBuf, Site)>,
}

fn is_test_rel_path(rel: &Path) -> bool {
    let fname = rel.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if fname.ends_with("_test.zed")
        || fname.ends_with("_tests.zed")
        || fname.starts_with("test_")
        || fname == "tests.zed"
    {
        return true;
    }
    rel.parent()
        .into_iter()
        .flat_map(Path::components)
        .any(|c| {
            let s = c.as_os_str().to_str().unwrap_or("");
            s == "tests" || s == "test" || s.starts_with("tests_") || s.starts_with("test_")
        })
}

fn is_excluded(rel_str: &str, excludes: &[String]) -> bool {
    excludes.iter().any(|ex| {
        let pat = ex.trim_matches('/');
        !pat.is_empty() && (rel_str == pat || rel_str.starts_with(&format!("{pat}/")))
    })
}

fn collect_zed_files(root: &Path, excludes: &[String]) -> Result<CollectedFiles> {
    let mut stack = vec![root.to_path_buf()];
    let mut prod = BTreeSet::new();
    let mut tests = Vec::new();
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)
            .with_context(|| format!("failed to read directory `{}`", dir.display()))?
            .filter_map(|e| e.ok().map(|x| x.path()))
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                if let Ok(rel) = path.strip_prefix(root) {
                    let rel_str = rel.to_string_lossy().replace('\\', "/");
                    if is_excluded(&rel_str, excludes) {
                        continue;
                    }
                }
                stack.push(path);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("zed") {
                continue;
            }
            let canon = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
            let rel = canon.strip_prefix(root).unwrap_or(&canon).to_path_buf();
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if is_excluded(&rel_str, excludes) {
                continue;
            }
            if is_test_rel_path(&rel) {
                tests.push((canon, rel_str));
            } else {
                prod.insert(canon);
            }
        }
    }
    tests.sort_by(|a, b| a.1.cmp(&b.1));
    Ok((prod, tests))
}

fn resolve_jobs(requested: Option<usize>, total: usize) -> usize {
    let default_jobs = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(16);
    requested.unwrap_or(default_jobs).max(1).min(total.max(1))
}

fn run_single_test(
    test_path: &Path,
    test_rel: &str,
    mode: zed_driver::SyntaxMode,
    prod_set: &BTreeSet<PathBuf>,
) -> TestRunOutcome {
    match measure_file(test_path, mode, true) {
        Err(e) => TestRunOutcome {
            test_rel: test_rel.to_owned(),
            err: Some(format!("{e:#}")),
            is_zir_lowered: false,
            prod_sites_hit: 0,
            prod_sites: Vec::new(),
        },
        Ok(measured) => {
            let mut prod_sites = Vec::new();
            let mut prod_sites_hit = 0usize;
            for site in measured.sites {
                let spath = PathBuf::from(&site.file);
                let canon = if prod_set.contains(&spath) {
                    spath
                } else {
                    match fs::canonicalize(&spath) {
                        Ok(c) if prod_set.contains(&c) => c,
                        _ => continue,
                    }
                };
                if site.hits > 0 {
                    prod_sites_hit += 1;
                }
                prod_sites.push((canon, site));
            }
            TestRunOutcome {
                test_rel: test_rel.to_owned(),
                err: None,
                is_zir_lowered: measured.is_zir_lowered,
                prod_sites_hit,
                prod_sites,
            }
        }
    }
}

/// Per-file merged coverage sites keeping function entries unified across all runs
/// (identical decl spans) while partitioning branch sites by kernel lowering schema
/// (`DirectAst` vs `ZirAd`) so incompatible branch spans never inflate denominators.
#[derive(Default)]
struct FileSites {
    funcs: BTreeMap<SiteKey, MergedSite>,
    direct_seen_funcs: BTreeSet<String>,
    zir_seen_funcs: BTreeSet<String>,
    direct_branches: BTreeMap<SiteKey, MergedSite>,
    zir_branches: BTreeMap<SiteKey, MergedSite>,
}

struct StreamAcc {
    failed: BTreeMap<usize, (String, String)>,
    shadow: BTreeMap<usize, String>,
    merged: BTreeMap<PathBuf, FileSites>,
}

fn merge_site_entry(
    target: &mut BTreeMap<SiteKey, MergedSite>,
    key: SiteKey,
    func: String,
    line: u32,
    end_line: u32,
    hits: usize,
) {
    match target.entry(key) {
        std::collections::btree_map::Entry::Vacant(v) => {
            v.insert(MergedSite {
                func,
                line,
                end_line,
                hits,
            });
        }
        std::collections::btree_map::Entry::Occupied(mut o) => {
            let entry = o.get_mut();
            entry.hits = entry.hits.saturating_add(hits);
            if (func.len(), func.as_str()) < (entry.func.len(), entry.func.as_str()) {
                entry.func = func;
            }
        }
    }
}

fn merge_outcome(acc: &mut StreamAcc, idx: usize, out: TestRunOutcome) {
    if let Some(err) = out.err {
        acc.failed.insert(idx, (out.test_rel, err));
        return;
    }
    if out.prod_sites_hit == 0 {
        acc.shadow.insert(idx, out.test_rel);
    }
    for (p, s) in out.prod_sites {
        let key = SiteKey {
            kind: s.kind.to_owned(),
            start_byte: s.start_byte,
            end_byte: s.end_byte,
            arm: s.arm,
        };
        let func = canonicalize_site_func(&s.func);
        let entry = acc.merged.entry(p).or_default();
        if out.is_zir_lowered {
            entry.zir_seen_funcs.insert(func.clone());
        } else {
            entry.direct_seen_funcs.insert(func.clone());
        }
        let target = if s.kind == "function" {
            &mut entry.funcs
        } else if out.is_zir_lowered {
            &mut entry.zir_branches
        } else {
            &mut entry.direct_branches
        };
        merge_site_entry(target, key, func, s.line, s.end_line, s.hits);
    }
}

fn merge_site_map(dst: &mut BTreeMap<SiteKey, MergedSite>, src: BTreeMap<SiteKey, MergedSite>) {
    for (key, site) in src {
        merge_site_entry(dst, key, site.func, site.line, site.end_line, site.hits);
    }
}

fn merge_stream_acc(dst: &mut StreamAcc, src: StreamAcc) {
    dst.failed.extend(src.failed);
    dst.shadow.extend(src.shadow);
    for (path, sites) in src.merged {
        let target = dst.merged.entry(path).or_default();
        target.direct_seen_funcs.extend(sites.direct_seen_funcs);
        target.zir_seen_funcs.extend(sites.zir_seen_funcs);
        merge_site_map(&mut target.funcs, sites.funcs);
        merge_site_map(&mut target.direct_branches, sites.direct_branches);
        merge_site_map(&mut target.zir_branches, sites.zir_branches);
    }
}

fn new_stream_acc() -> StreamAcc {
    StreamAcc {
        failed: BTreeMap::new(),
        shadow: BTreeMap::new(),
        merged: BTreeMap::new(),
    }
}

fn run_tests_streaming(
    tests: &[(PathBuf, String)],
    mode: zed_driver::SyntaxMode,
    prod_set: &BTreeSet<PathBuf>,
    jobs: usize,
) -> StreamAcc {
    let n = tests.len();
    let mut acc = new_stream_acc();
    if n == 0 {
        return acc;
    }
    if jobs <= 1 || n == 1 {
        for (idx, (p, rel)) in tests.iter().enumerate() {
            let out = run_single_test(p, rel, mode, prod_set);
            merge_outcome(&mut acc, idx, out);
        }
        return acc;
    }
    let next = AtomicUsize::new(0);
    let partials: Vec<StreamAcc> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(jobs);
        for _ in 0..jobs {
            let next_ref = &next;
            handles.push(s.spawn(move || {
                let mut local = new_stream_acc();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= n {
                        break;
                    }
                    let (ref p, ref rel) = tests[idx];
                    let out = run_single_test(p, rel, mode, prod_set);
                    merge_outcome(&mut local, idx, out);
                }
                local
            }));
        }
        handles.into_iter().filter_map(|h| h.join().ok()).collect()
    });
    for part in partials {
        merge_stream_acc(&mut acc, part);
    }
    acc
}

fn tally_branch_slice<'a>(
    items: &[(&'a SiteKey, &'a MergedSite)],
    bh: &mut usize,
    bt: &mut usize,
    uncovered: &mut Vec<String>,
) {
    for &(k, v) in items {
        *bt += 1;
        *bh += usize::from(v.hits > 0);
        if v.hits == 0 && uncovered.len() < 40 {
            uncovered.push(format!(
                "{}({}[{}])@L{}-{}",
                v.func, k.kind, k.arm, v.line, v.end_line
            ));
        }
    }
}

fn tally_file_branches(
    sites: &FileSites,
    bh: &mut usize,
    bt: &mut usize,
    uncovered: &mut Vec<String>,
) {
    if sites.zir_branches.is_empty() {
        let items: Vec<_> = sites.direct_branches.iter().collect();
        tally_branch_slice(&items, bh, bt, uncovered);
        return;
    }
    if sites.direct_branches.is_empty() {
        let items: Vec<_> = sites.zir_branches.iter().collect();
        tally_branch_slice(&items, bh, bt, uncovered);
        return;
    }
    // Both DirectAst and ZirAd lowering schemas observed branches for this file.
    // Reconcile per function without ever mixing incompatible branch SiteKey schemas.
    let mut by_direct: BTreeMap<&str, Vec<(&SiteKey, &MergedSite)>> = BTreeMap::new();
    let mut by_zir: BTreeMap<&str, Vec<(&SiteKey, &MergedSite)>> = BTreeMap::new();
    let mut all_funcs: BTreeSet<&str> = BTreeSet::new();
    for (k, v) in &sites.direct_branches {
        all_funcs.insert(v.func.as_str());
        by_direct.entry(v.func.as_str()).or_default().push((k, v));
    }
    for (k, v) in &sites.zir_branches {
        all_funcs.insert(v.func.as_str());
        by_zir.entry(v.func.as_str()).or_default().push((k, v));
    }
    for fname in all_funcs {
        let in_direct = sites.direct_seen_funcs.contains(fname);
        let in_zir = sites.zir_seen_funcs.contains(fname);
        let d_list = by_direct.get(fname).map_or(&[][..], Vec::as_slice);
        let z_list = by_zir.get(fname).map_or(&[][..], Vec::as_slice);
        if !in_zir || (in_direct && z_list.is_empty()) {
            tally_branch_slice(d_list, bh, bt, uncovered);
        } else if !in_direct {
            tally_branch_slice(z_list, bh, bt, uncovered);
        } else if d_list.is_empty() {
            // DirectAst observed `fname` with 0 user branches (e.g., `min`/`max` lowered to
            // `Term::Prim`), whereas ZirAd expanded those primitives into synthetic `Gamma`s.
        } else {
            let d_hit = d_list.iter().filter(|(_, v)| v.hits > 0).count() as u128;
            let d_tot = d_list.len() as u128;
            let z_hit = z_list.iter().filter(|(_, v)| v.hits > 0).count() as u128;
            let z_tot = z_list.len() as u128;
            // Exact rational comparison (`z_hit / z_tot > d_hit / d_tot`), preferring DirectAst on ties.
            if z_hit * d_tot > d_hit * z_tot {
                tally_branch_slice(z_list, bh, bt, uncovered);
            } else {
                tally_branch_slice(d_list, bh, bt, uncovered);
            }
        }
    }
}

fn build_rows(
    root: &Path,
    prod_set: &BTreeSet<PathBuf>,
    merged: &BTreeMap<PathBuf, FileSites>,
) -> Vec<FileCovRow> {
    let mut rows = Vec::with_capacity(prod_set.len());
    for p in prod_set {
        let rel_path = p.strip_prefix(root).unwrap_or(p);
        let rel = rel_path.to_string_lossy().replace('\\', "/");
        let subdir = rel
            .split('/')
            .next()
            .filter(|_| rel.contains('/'))
            .unwrap_or("<root>")
            .to_owned();
        if let Some(sites) = merged.get(p) {
            let (mut fh, mut ft, mut bh, mut bt) = (0usize, 0usize, 0usize, 0usize);
            let mut uncovered = Vec::new();
            for (k, v) in &sites.funcs {
                ft += 1;
                fh += usize::from(v.hits > 0);
                if v.hits == 0 && uncovered.len() < 40 {
                    uncovered.push(format!(
                        "{}({}[{}])@L{}-{}",
                        v.func, k.kind, k.arm, v.line, v.end_line
                    ));
                }
            }
            tally_file_branches(sites, &mut bh, &mut bt, &mut uncovered);
            rows.push(FileCovRow {
                rel,
                subdir,
                imported: true,
                funcs_hit: fh,
                funcs_total: ft,
                branches_hit: bh,
                branches_total: bt,
                func_pct: pct(fh, ft),
                branch_pct: pct(bh, bt),
                uncovered,
            });
        } else {
            rows.push(FileCovRow {
                rel,
                subdir,
                imported: false,
                funcs_hit: 0,
                funcs_total: 0,
                branches_hit: 0,
                branches_total: 0,
                func_pct: 0.0,
                branch_pct: 0.0,
                uncovered: Vec::new(),
            });
        }
    }
    rows
}

fn canonicalize_ident_segment(seg: &str) -> &str {
    if let Some(rest) = seg.strip_prefix("__zed_prel_") {
        return rest;
    }
    if let Some(rest) = seg.strip_prefix("__zed_ov") {
        let digits_len = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits_len > 0 && rest.as_bytes().get(digits_len) == Some(&b'_') {
            return &rest[digits_len + 1..];
        }
    }
    if let Some(rest) = seg.strip_prefix("__zed_u") {
        let digits_len = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits_len > 0 && rest.as_bytes().get(digits_len) == Some(&b'_') {
            let after_u = &rest[digits_len + 1..];
            if let Some(name) = after_u
                .strip_prefix("pub_")
                .or_else(|| after_u.strip_prefix("loc_"))
            {
                return name;
            }
            return after_u;
        }
    }
    seg
}

/// Strips per-link prefixes (`__zed_u<digits>_(pub_|loc_)?`, `__zed_prel_`,
/// `__zed_ov<digits>_`) from both standalone functions and `Receiver.method`
/// segments so display names stay canonical across test runs.
pub(super) fn canonicalize_site_func(func: &str) -> String {
    if let Some((recv, meth)) = func.split_once('.') {
        format!(
            "{}.{}",
            canonicalize_ident_segment(recv),
            canonicalize_ident_segment(meth)
        )
    } else {
        canonicalize_ident_segment(func).to_owned()
    }
}

/// Executes `zedc cover --workspace <DIR> [--min-pct N] [--jobs J] [--exclude P] [--json]`.
pub(super) fn run(args: CoverArgs) -> Result<String> {
    let root = fs::canonicalize(&args.file)
        .with_context(|| format!("workspace root `{}` does not exist", args.file.display()))?;
    if !root.is_dir() {
        bail!(
            "`--workspace` requires a directory path, got `{}`",
            root.display()
        );
    }
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let (prod_set, tests) = collect_zed_files(&root, &args.exclude)?;
    let jobs = resolve_jobs(args.jobs, tests.len());
    let stream = run_tests_streaming(&tests, mode, &prod_set, jobs);
    let failed_tests: Vec<(String, String)> = stream.failed.into_values().collect();
    let shadow_violations: Vec<String> = stream.shadow.into_values().collect();
    let merged = stream.merged;

    let rows = build_rows(&root, &prod_set, &merged);
    let min_pct = args.min_pct.unwrap_or(0.0);
    let mut dirs: BTreeMap<String, DirRollup> = BTreeMap::new();
    let mut below_min: Vec<&FileCovRow> = Vec::new();
    let (mut tot_fh, mut tot_ft, mut tot_bh, mut tot_bt, mut tot_imp) = (0, 0, 0, 0, 0);

    for r in &rows {
        let passes = r.imported && r.func_pct >= min_pct && r.branch_pct >= min_pct;
        if args.min_pct.is_some() && !passes {
            below_min.push(r);
        }
        tot_imp += usize::from(r.imported);
        tot_fh += r.funcs_hit;
        tot_ft += r.funcs_total;
        tot_bh += r.branches_hit;
        tot_bt += r.branches_total;
        let d = dirs.entry(r.subdir.clone()).or_default();
        d.prod_files += 1;
        d.imported_files += usize::from(r.imported);
        d.passing_files += usize::from(passes);
        d.funcs_hit += r.funcs_hit;
        d.funcs_total += r.funcs_total;
        d.branches_hit += r.branches_hit;
        d.branches_total += r.branches_total;
    }

    let rendered = render_report(
        &root,
        &tests,
        &rows,
        &dirs,
        &failed_tests,
        &shadow_violations,
        &below_min,
        (tot_imp, tot_fh, tot_ft, tot_bh, tot_bt),
        args.min_pct,
        args.json,
    );

    if !failed_tests.is_empty() {
        bail!(
            "{rendered}\nworkspace cover FAILED: {} test file(s) failed",
            failed_tests.len()
        );
    }
    if !args.allow_shadow && !shadow_violations.is_empty() {
        bail!(
            "{rendered}\nworkspace cover FAILED (Anti-Shadow Gate): {} test file(s) hit 0 production sites",
            shadow_violations.len()
        );
    }
    if args.min_pct.is_some() && !below_min.is_empty() {
        bail!(
            "{rendered}\nworkspace cover FAILED: {} of {} production file(s) below {:.2}%",
            below_min.len(),
            rows.len(),
            min_pct
        );
    }
    Ok(rendered)
}

#[cfg(test)]
#[path = "workspace_tests.rs"]
mod tests;
