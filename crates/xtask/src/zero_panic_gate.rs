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

// Token tags: b'I'=Ident, b'A'=Atom, b'>'=Arrow, b'?'=Other, else literal punct byte.
#[derive(Clone, Copy)]
struct Tok(u8, usize, usize, usize);

fn skip_string(b: &[u8], mut i: usize, line: &mut usize) -> usize {
    let (n, tri) = (b.len(), i + 2 < b.len() && b[i..i + 3] == *b"\"\"\"");
    i += if tri { 3 } else { 1 };
    while i < n {
        if b[i] == b'\\' && i + 1 < n {
            *line += usize::from(tri && b[i + 1] == b'\n');
            i += 2;
        } else if (tri && i + 2 < n && b[i..i + 3] == *b"\"\"\"") || (!tri && b[i] == b'"') {
            return i + if tri { 3 } else { 1 };
        } else if !tri && b[i] == b'\n' {
            return i;
        } else {
            *line += usize::from(b[i] == b'\n');
            i += 1;
        }
    }
    i
}

fn lex_one(b: &[u8], i: usize, line: usize) -> (Tok, usize) {
    let (n, c) = (b.len(), b[i]);
    let id0 = |x: u8| x.is_ascii_alphabetic() || x == b'_';
    let idc = |x: u8| x.is_ascii_alphanumeric() || x == b'_';
    let scan = |mut e: usize, prime: bool| {
        while e < n && idc(b[e]) {
            e += 1;
        }
        e + usize::from(prime && e < n && b[e] == b'\'')
    };
    if c == b'#' && i + 1 < n && id0(b[i + 1]) {
        if b[i + 1] == b'_' && (i + 2 >= n || !idc(b[i + 2])) {
            return (Tok(b'?', i, i + 2, line), i + 2);
        }
        let e = scan(i + 2, true);
        return (Tok(b'A', i, e, line), e);
    }
    if id0(c) {
        let e = scan(i + 1, true);
        return (Tok(b'I', i, e, line), e);
    }
    if c.is_ascii_digit() {
        let e = scan(i + 1, false);
        return (Tok(b'?', i, e, line), e);
    }
    if c == b'-' && i + 1 < n && b[i + 1] == b'>' {
        let (k, w) = if i + 2 < n && b[i + 2] == b'?' {
            (b'?', 3)
        } else {
            (b'>', 2)
        };
        return (Tok(k, i, i + w, line), i + w);
    }
    let k = if matches!(c, b'(' | b')' | b'{' | b'}' | b'.' | b',' | b'!') {
        c
    } else {
        b'?'
    };
    (Tok(k, i, i + 1, line), i + 1)
}

fn lex_zed(src: &str) -> Vec<Tok> {
    let (b, n) = (src.as_bytes(), src.len());
    let (mut toks, mut i, mut line) = (Vec::with_capacity(n / 6 + 8), 0usize, 1usize);
    while i < n {
        if matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
            line += usize::from(b[i] == b'\n');
            i += 1;
        } else if i + 1 < n && b[i..i + 2] == *b"//" {
            i += 2;
            while i < n && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < n && b[i..i + 2] == *b"/*" {
            let (mut d, mut j) = (1usize, i + 2);
            while j < n && d > 0 {
                if j + 1 < n && (b[j..j + 2] == *b"/*" || b[j..j + 2] == *b"*/") {
                    d = if b[j] == b'/' { d + 1 } else { d - 1 };
                    j += 2;
                } else {
                    line += usize::from(b[j] == b'\n');
                    j += 1;
                }
            }
            i = j;
        } else if b[i] == b'"' {
            i = skip_string(b, i, &mut line);
        } else {
            let (tok, ni) = lex_one(b, i, line);
            toks.push(tok);
            i = ni;
        }
    }
    toks
}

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

fn is_rc2_set(src: &str, toks: &[Tok], dot: usize, rp: usize) -> bool {
    let n = toks.len();
    if rp + 1 >= n || toks[rp + 1].0 != b'I' || &src[toks[rp + 1].1..toks[rp + 1].2] != "else" {
        return false;
    }
    (rp + 3 < n && toks[rp + 3].0 == b'>' && matches_recv(src, toks, dot, rp + 4))
        || (rp + 4 < n
            && toks[rp + 2].0 == b'{'
            && toks[rp + 4].0 == b'>'
            && matches_recv(src, toks, dot, rp + 5))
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
            if is_silent_pat(src, t) && k + 1 < n && toks[k + 1].0 == b'>' {
                out.record(t.3, 0);
            }
        }
        let is_else = t.0 == b'I' && &src[t.1..t.2] == "else";
        if is_else && k + 2 < n && is_silent_pat(src, toks[k + 1]) && toks[k + 2].0 == b'>' {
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
mod tests {
    use super::*;

    #[test]
    fn scanner_and_strict_dirs_work() {
        let src = "// else #outOfBounds -> 0 panic(\"no\") xs.set(0, 1) else #outOfBounds -> xs\n\
            /* nested /* else _ -> 0 unreachable() */ still */\n\
            s1 = \"else #notFound -> 0 \\\" trap()\"; s2 = \"\"\"else #divByZero -> 0\n todo!()\"\"\";\n\
            f(xs: [int], m: Map[int, int], a: int, b: int) ->? int {\n\
              x = xs[0] else #outOfBounds -> -1; y = m.get(1) else #notFound -> 0;\n\
              z = a div b else #divByZero -> 0; w = xs[0] else _ -> 0;\n\
              u = xs[0] else { #outOfBounds -> 1, _ -> 2 };\n\
              p1 = panic(\"boom\"); p2 = unreachable!(); p3 = #todo; _t = #_;\n\
              ok = env.unreachable + 0x1f + (if true { 1 } else { match x { _ -> 2 } });\n\
              xs2 = xs.set(0, 1) else #outOfBounds -> xs; _plain = xs.set(0, 1);\n\
              st2 = st.arr.set(0, 1) else { #outOfBounds -> st.arr };\n\
              ok_s = (xs.set(0, 1) else #err -> ys, xs.set(0, 1) else #err -> xs.len, (xs).set(0, 1) else #err -> xs);\n\
              x + y + z + w + u + ok\n}\n";
        let c = scan_zed_source(src).counts;
        assert_eq!((c.sw, c.stub, c.rc2, c.total()), (8, 3, 2, 13));
        assert_eq!(scan_zed_source("\"unterm\n\"eof").counts.total(), 0);
        assert_eq!(scan_zed_source("a.b.set(0, 1) else #e -> a").counts.rc2, 0);
        let root = std::env::temp_dir().join(format!("zed_zp_{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        for d in ["zed/selfhost/ok", "zed/selfhost/bad", "zed/selfhost/nil"] {
            fs::create_dir_all(root.join(d)).expect("mkdir");
        }
        let ok = "zed/selfhost/ok";
        let bad_s = "f(xs: [int]) -> int = xs[0] else #outOfBounds -> 0;\n";
        let _ = fs::write(root.join(ok).join("a.zed"), "add(a: int) -> int = a;\n");
        let _ = fs::write(root.join("zed/selfhost/bad/b.zed"), bad_s);
        let _ = fs::write(root.join("zed/selfhost/bad/c.zed"), bad_s);
        assert_eq!(enforce_strict_dirs(&root, &[ok.into()]), Ok(1));
        for b in [
            "zed/selfhost/bad",
            "zed/selfhost/no",
            "zed/selfhost/nil",
            "",
        ] {
            assert!(enforce_strict_dirs(&root, &[b.into()]).is_err());
        }
        assert!(
            collect_zed_files(&root.join("zed/selfhost/no"), &mut Vec::new()).is_err()
                && read_src(&root.join("no")).is_err()
        );
        let rep = format_report(&audit_dirs(&root, TARGET_ROOTS).expect("a"));
        assert!(rep.contains("\"total_violations\":2"));
        assert!(run_cli_task(&root, false, &[]).is_ok());
        assert!(run_cli_task(&root, true, &[ok.into()]).is_ok());
        assert_eq!(dir_bucket("a/b"), "a");
        assert_eq!(dir_bucket("a/b/c"), "a/b");
        let _ = fs::remove_dir_all(&root);
    }
}
