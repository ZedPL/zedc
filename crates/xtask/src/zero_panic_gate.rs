//! Fast `O(N)` lexer-aware Zero-Panic / Static-Totality Self-Host Compiler Gate (`docs/TODO.md §9`).
//!
//! Audits `.zed` files under `zed/{selfhost,backend,bootstrap,bootstrap_full}/**` for silent
//! `#outOfBounds`/`#notFound`/`#divByZero`/wildcard `else _ ->` swallowers, explicit
//! `panic`/`unreachable`/`trap`/`todo`/`unimplemented` stubs, and Perceus `RC=2` `.set` traps.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// Default compiler source roots audited by `xtask check-zero-panic`.
pub(crate) const TARGET_ROOTS: &[&str] = &[
    "zed/selfhost",
    "zed/backend",
    "zed/bootstrap",
    "zed/bootstrap_full",
];

const TOP_LIMIT: usize = 25;
const KIND_LABELS: [&str; 3] = ["silent_swallower", "panic_stub", "rc2_set_fallback"];

#[derive(Default)]
pub(crate) struct Counts {
    pub(crate) files: usize,
    pub(crate) sw: usize,
    pub(crate) stub: usize,
    pub(crate) rc2: usize,
}

impl Counts {
    pub(crate) const fn total(&self) -> usize {
        self.sw + self.stub + self.rc2
    }
    fn add(&mut self, o: &Self) {
        self.files += 1;
        self.sw += o.sw;
        self.stub += o.stub;
        self.rc2 += o.rc2;
    }
}

#[derive(Default)]
pub(crate) struct FileAudit {
    pub(crate) counts: Counts,
    pub(crate) violations: Vec<(usize, u8)>,
}

impl FileAudit {
    fn record(&mut self, line: usize, kind: u8) {
        match kind {
            0 => self.counts.sw += 1,
            1 => self.counts.stub += 1,
            _ => self.counts.rc2 += 1,
        }
        self.violations.push((line, kind));
    }
}

#[derive(Default)]
pub(crate) struct GateReport {
    pub(crate) totals: Counts,
    pub(crate) by_dir: BTreeMap<String, Counts>,
    pub(crate) files: Vec<(String, Counts)>,
}

#[path = "zero_panic_lex.rs"]
mod lex;

use lex::{Tok, lex_zed};

fn is_silent_pat(src: &str, t: Tok) -> bool {
    let s = &src[t.1..t.2];
    (t.0 == b'A' && matches!(s, "#outOfBounds" | "#notFound" | "#divByZero"))
        || (t.0 == b'I' && s == "_")
}

fn is_panic_stub(src: &str, toks: &[Tok], k: usize) -> bool {
    let (t, s) = (toks[k], &src[toks[k].1..toks[k].2]);
    if t.0 == b'A' {
        return matches!(s, "#panic" | "#todo" | "#unimplemented");
    }
    let st = t.0 == b'I'
        && matches!(
            s,
            "panic" | "unreachable" | "trap" | "todo" | "unimplemented"
        );
    if !st || (k > 0 && toks[k - 1].0 == b'.') {
        return false;
    }
    (k + 1 < toks.len() && toks[k + 1].0 == b'(')
        || (k + 2 < toks.len() && toks[k + 1].0 == b'!' && toks[k + 2].0 == b'(')
}

fn matches_recv(src: &str, toks: &[Tok], dot: usize, rhs: usize) -> bool {
    if dot == 0 || toks[dot - 1].0 != b'I' {
        return false;
    }
    let mut lo = dot - 1;
    while lo >= 2 && toks[lo - 1].0 == b'.' && toks[lo - 2].0 == b'I' {
        lo -= 2;
    }
    let m = dot - lo;
    if rhs + m > toks.len() {
        return false;
    }
    for off in 0..m {
        let (a, b) = (toks[lo + off], toks[rhs + off]);
        if a.0 != b.0 || src[a.1..a.2] != src[b.1..b.2] {
            return false;
        }
    }
    rhs + m == toks.len() || !matches!(toks[rhs + m].0, b'.' | b'(')
}

fn is_sentinel_at(src: &str, toks: &[Tok], r: usize) -> bool {
    r + 1 < toks.len()
        && toks[r].0 == b'@'
        && toks[r + 1].0 == b'I'
        && &src[toks[r + 1].1..toks[r + 1].2] == "sentinel"
}

fn is_explicit_atom_or_sentinel(src: &str, toks: &[Tok], mut r: usize) -> bool {
    while r < toks.len() && toks[r].0 == b'(' {
        r += 1;
    }
    if r >= toks.len() {
        return false;
    }
    if is_sentinel_at(src, toks, r) {
        return true;
    }
    toks[r].0 == b'A'
        && !matches!(
            &src[toks[r].1..toks[r].2],
            "#panic" | "#todo" | "#unimplemented"
        )
}

/// Returns `true` iff the handler RHS after `->` is an explicit `@sentinel`, disjoint `#atom`,
/// or `if ... then ... else ...` whose every branch is explicitly marked `@sentinel` or `#atom`.
fn is_explicit_handler_rhs(src: &str, toks: &[Tok], arrow: usize) -> bool {
    let (n, mut r) = (toks.len(), arrow + 1);
    while r < n && toks[r].0 == b'(' {
        r += 1;
    }
    if is_explicit_atom_or_sentinel(src, toks, r) {
        return true;
    }
    if r >= n || toks[r].0 != b'I' || &src[toks[r].1..toks[r].2] != "if" {
        return false;
    }
    let (mut depth, mut seen_then, mut seen_else) = (0usize, false, false);
    for (i, t) in toks.iter().enumerate().skip(r + 1) {
        if matches!(t.0, b'(' | b'{') {
            depth += 1;
        } else if matches!(t.0, b')' | b'}') {
            if depth == 0 {
                break;
            }
            depth -= 1;
        } else if depth == 0 && matches!(t.0, b';' | b',') {
            break;
        } else if depth == 0 && t.0 == b'I' {
            match &src[t.1..t.2] {
                "then" => {
                    seen_then = true;
                    if !is_explicit_atom_or_sentinel(src, toks, i + 1) {
                        return false;
                    }
                }
                "else" => {
                    seen_else = true;
                    let is_elif = i + 1 < n
                        && toks[i + 1].0 == b'I'
                        && &src[toks[i + 1].1..toks[i + 1].2] == "if";
                    if !is_elif && !is_explicit_atom_or_sentinel(src, toks, i + 1) {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    seen_then && seen_else
}

fn is_rc2_set(src: &str, toks: &[Tok], dot: usize, rp: usize) -> bool {
    let n = toks.len();
    if rp + 1 >= n || toks[rp + 1].0 != b'I' || &src[toks[rp + 1].1..toks[rp + 1].2] != "else" {
        return false;
    }
    let skip_s = |j: usize| {
        if is_sentinel_at(src, toks, j) {
            j + 2
        } else {
            j
        }
    };
    (rp + 3 < n && toks[rp + 3].0 == b'>' && matches_recv(src, toks, dot, skip_s(rp + 4)))
        || (rp + 4 < n
            && toks[rp + 2].0 == b'{'
            && toks[rp + 4].0 == b'>'
            && matches_recv(src, toks, dot, skip_s(rp + 5)))
}

/// Scans a `.zed` source string in `O(N)` time and returns all Zero-Panic gate violations.
pub(crate) fn scan_zed_source(src: &str) -> FileAudit {
    let toks = lex_zed(src);
    let (n, mut out) = (toks.len(), FileAudit::default());
    let (mut b_else, mut b_arm, mut p_set) = (Vec::new(), Vec::new(), Vec::new());
    for k in 0..n {
        let t = toks[k];
        if t.0 == b'{' {
            let e = k > 0 && toks[k - 1].0 == b'I' && &src[toks[k - 1].1..toks[k - 1].2] == "else";
            b_else.push(e);
            b_arm.push(e);
            continue;
        }
        if t.0 == b'}' {
            b_else.pop();
            b_arm.pop();
            continue;
        }
        if t.0 == b',' {
            if b_else.last() == Some(&true)
                && let Some(r) = b_arm.last_mut()
            {
                *r = true;
            }
            continue;
        }
        if t.0 == b'(' {
            let is_set = k >= 2
                && toks[k - 2].0 == b'.'
                && toks[k - 1].0 == b'I'
                && &src[toks[k - 1].1..toks[k - 1].2] == "set";
            p_set.push(is_set.then(|| k - 2));
        } else if t.0 == b')'
            && let Some(Some(dot)) = p_set.pop()
            && is_rc2_set(src, &toks, dot, k)
        {
            out.record(toks[dot].3, 2);
        }
        if b_else.last() == Some(&true) && b_arm.last() == Some(&true) {
            if let Some(r) = b_arm.last_mut() {
                *r = false;
            }
            if is_silent_pat(src, t)
                && k + 1 < n
                && toks[k + 1].0 == b'>'
                && !is_explicit_handler_rhs(src, &toks, k + 1)
            {
                out.record(t.3, 0);
            }
        }
        let is_else = t.0 == b'I' && &src[t.1..t.2] == "else";
        if is_else
            && k + 2 < n
            && is_silent_pat(src, toks[k + 1])
            && toks[k + 2].0 == b'>'
            && !is_explicit_handler_rhs(src, &toks, k + 2)
        {
            out.record(t.3, 0);
        }
        if is_panic_stub(src, &toks, k) {
            out.record(t.3, 1);
        }
    }
    out
}

fn read_src(p: &Path) -> Result<String, String> {
    fs::read_to_string(p).map_err(|e| format!("read {}: {e}", p.display()))
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|d| d.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn rel_slash(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

fn dir_bucket(rel: &str) -> String {
    let p: Vec<&str> = rel.split('/').collect();
    match p.len() {
        4.. => format!("{}/{}/{}", p[0], p[1], p[2]),
        3 => format!("{}/{}", p[0], p[1]),
        _ => p.first().copied().unwrap_or(".").to_owned(),
    }
}

/// Audits all `.zed` files under the specified relative root directories.
pub(crate) fn audit_dirs(root: &Path, rel_dirs: &[&str]) -> Result<GateReport, String> {
    let mut files = Vec::new();
    for rel in rel_dirs {
        let abs = root.join(rel);
        if abs.exists() {
            collect_zed_files(&abs, &mut files)?;
        }
    }
    files.sort();
    let mut rep = GateReport::default();
    for path in files {
        let rel = rel_slash(root, &path);
        let src = read_src(&path)?;
        let c = scan_zed_source(&src).counts;
        rep.by_dir.entry(dir_bucket(&rel)).or_default().add(&c);
        rep.totals.add(&c);
        rep.files.push((rel, c));
    }
    Ok(rep)
}

fn json_row(k: &str, name: &str, c: &Counts, with_f: bool) -> String {
    let esc = name.replace('\\', "\\\\").replace('"', "\\\"");
    let f = if with_f {
        format!("\"files\":{},", c.files)
    } else {
        String::new()
    };
    let (t, sw, st, r2) = (c.total(), c.sw, c.stub, c.rc2);
    format!(
        "{{\"{k}\":\"{esc}\",{f}\"total\":{t},\"silent_swallower\":{sw},\"panic_stub\":{st},\"rc2_set_fallback\":{r2}}}"
    )
}

/// Renders a deterministic human + JSON report for `--report`.
pub(crate) fn format_report(rep: &GateReport) -> String {
    let t = &rep.totals;
    let (tf, tt, tsw, tst, tr2) = (t.files, t.total(), t.sw, t.stub, t.rc2);
    let mut out = format!(
        "zero-panic-gate: files={tf} total={tt} (sw={tsw}, stub={tst}, rc2={tr2})\n\nPer-directory:\n"
    );
    for (d, s) in &rep.by_dir {
        let (f, t0, sw, st, r2) = (s.files, s.total(), s.sw, s.stub, s.rc2);
        let _ = writeln!(
            out,
            "  {d:<34} f={f:<4} tot={t0:<5} sw={sw} st={st} rc2={r2}"
        );
    }
    let mut ranked: Vec<_> = rep.files.iter().filter(|(_, c)| c.total() > 0).collect();
    ranked.sort_by(|a, b| b.1.total().cmp(&a.1.total()).then_with(|| a.0.cmp(&b.0)));
    out.push_str("\nTop offenders:\n");
    for (p, c) in ranked.iter().take(TOP_LIMIT) {
        let (t0, sw, st, r2) = (c.total(), c.sw, c.stub, c.rc2);
        let _ = writeln!(out, "  tot={t0:<4} sw={sw:<4} st={st:<3} rc2={r2:<3} {p}");
    }
    let dj: Vec<_> = rep
        .by_dir
        .iter()
        .map(|(d, s)| json_row("dir", d, s, true))
        .collect();
    let tj: Vec<_> = ranked
        .iter()
        .take(TOP_LIMIT)
        .map(|(p, c)| json_row("file", p, c, false))
        .collect();
    let _ = writeln!(
        out,
        "\nJSON:\n{{\"files_scanned\":{tf},\"total_violations\":{tt},\"silent_swallower\":{tsw},\"panic_stub\":{tst},\"rc2_set_fallback\":{tr2},\"directories\":[{}],\"top_offenders\":[{}]}}",
        dj.join(","),
        tj.join(",")
    );
    out
}

/// Fails closed if any directory in `strict_dirs` is missing, empty, or contains any violation.
pub(crate) fn enforce_strict_dirs(root: &Path, strict_dirs: &[String]) -> Result<usize, String> {
    let (mut checked, mut fails) = (0usize, Vec::new());
    for raw in strict_dirs {
        let rel_dir = raw.trim();
        let abs = root.join(rel_dir);
        if rel_dir.is_empty() || !abs.is_dir() {
            return Err(format!("invalid or missing strict directory: `{rel_dir}`"));
        }
        let mut files = Vec::new();
        collect_zed_files(&abs, &mut files)?;
        if files.is_empty() {
            return Err(format!("strict directory has zero .zed files: `{rel_dir}`"));
        }
        for path in files {
            checked += 1;
            let rel = rel_slash(root, &path);
            let src = read_src(&path)?;
            for (line, k) in scan_zed_source(&src).violations {
                fails.push(format!("{rel}:{line}:{}", KIND_LABELS[usize::from(k)]));
            }
        }
    }
    if !fails.is_empty() {
        let head = fails[..fails.len().min(20)].join("\n  ");
        return Err(format!(
            "check-zero-panic strict-dirs FAILED ({}):\n  {head}",
            fails.len()
        ));
    }
    Ok(checked)
}

/// CLI entrypoint for `xtask check-zero-panic`.
pub(crate) fn run_cli_task(
    root: &Path,
    report: bool,
    strict_dirs: &[String],
) -> Result<(), String> {
    if report || strict_dirs.is_empty() {
        print!("{}", format_report(&audit_dirs(root, TARGET_ROOTS)?));
    }
    if !strict_dirs.is_empty() {
        let (k, n) = (strict_dirs.len(), enforce_strict_dirs(root, strict_dirs)?);
        println!("xtask check-zero-panic OK (strict_dirs={k}, files={n}, violations=0)");
    }
    Ok(())
}

#[cfg(test)]
#[path = "zero_panic_gate_tests.rs"]
mod tests;
