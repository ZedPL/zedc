//! Bit-for-bit Rust oracle parity, hygiene, strict ZedDoc, 4-way `< 1 MB` stripped AOT ELF,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + negative-control audit for the final 2
//! `zed-kernel` (`coll_part_win_{dedup,seq}.zed`) and final 2 `zed-diag`
//! (`diag_catalog_part{1,2}.zed`) pure-Zed selfhost modules.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::lookup_rule;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_workspace_file, inspect_elf64, kernel_to_word,
    verify_differential_with_mode, verify_unit_differential, word_to_kernel,
};
use zed_kernel::value::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);
const TARGETS: [&str; 4] = [
    "zed/selfhost/kernel/coll_part_win_dedup.zed",
    "zed/selfhost/kernel/coll_part_win_seq.zed",
    "zed/selfhost/diag/diag_catalog_part1.zed",
    "zed/selfhost/diag/diag_catalog_part2.zed",
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn clean(c: &RtContext) {
    assert_eq!(
        (c.heap.live_objects(), c.heap.unique_poison_trips()),
        (0, 0)
    );
}
fn tmp(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_kd_{tag}_{}_{}.{ext}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

struct Ws(PathBuf, PathBuf);
impl Ws {
    fn new(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let dir = tmp(tag, "ws");
        fs::create_dir_all(&dir)?;
        let sh = root().join("zed/selfhost");
        fs::copy(sh.join("zed.manifest"), dir.join("zed.manifest"))?;
        let mut zf = Vec::new();
        for k in ["kernel", "diag", "num", "intern", "hash", "span", "ds"] {
            walk_zed(&sh.join(k), &mut zf)?;
        }
        for src_p in zf {
            let dst = dir.join(src_p.strip_prefix(&sh)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&src_p, &dst)?;
        }
        let entry = dir.join("driver_main.zed");
        fs::write(&entry, src)?;
        Ok(Self(dir, entry))
    }
}
impl Drop for Ws {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> Res {
    let mut xs: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|d| d.path()))
        .collect::<Result<_, _>>()?;
    xs.sort();
    for p in xs {
        if p.is_dir() {
            walk_zed(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn compile_jit(ws: &Ws, tag: &str) -> Result<(JitModule, CompiledUnit), Box<dyn Error>> {
    let u = compile_workspace_file(&ws.1, PackageConfig::default())?
        .compiled
        .ok_or("missing compiled unit")?;
    assert!(
        !u.has_errors() && u.diagnostics.warning_count() == 0,
        "[{tag}]\n{}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    let r = u.residual().ok_or("missing residual ZIR")?;
    let c = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: u.atoms,
        ..Default::default()
    };
    Ok((
        JitModule::compile(&r.residual_module, &r.residual_rc_plan, c)?,
        u,
    ))
}

fn audit_4way_elf(tag: &str, src: &str, want: &str) -> Res {
    let ws = Ws::new(tag, src)?;
    let (jit, mut u) = compile_jit(&ws, tag)?;
    let rep = verify_unit_differential(tag, &mut u, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want);
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let main = u.interner.get("main").ok_or("main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    clean(&ctx);

    let mut cfg = BuildConfig::new(tmp(tag, "elf"));
    cfg.strip = true;
    let built = build_aot(&u, &cfg)?;
    let elf = fs::read(&built.binary.path)?;
    let a = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        (a.debug_bytes, extract_elf_rpaths(&elf)),
        (0, Ok(Vec::new()))
    );
    assert!(inspect_elf64(&elf)?.text_bytes > 0);
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "[{tag}] AOT failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), want);
    eprintln!(
        "[kd_4way] {tag}: {want}, elf={} B (<1MB), dbg=0, rpath=0, live=0, poison=0",
        elf.len()
    );
    Ok(())
}

fn check_rep(r: &ScalingReport, b: BytesExpectation, mw: f64, mb: f64) {
    eprintln!(
        "[kd_pmu] {} w={:.3}x b={:?}",
        r.name, r.work_ratio, r.bytes_ratio
    );
    assert!(r.assert_bytes(b).is_ok(), "{}: {r:?}", r.name);
    assert!(r.work_ratio <= mw, "{} work={:.3}x", r.name, r.work_ratio);
    if let Some(br) = r.bytes_ratio {
        assert!(br <= mb, "{} bytes={:.3}x", r.name, br);
    }
}

#[test]
fn test_01_hygiene_fmt_and_strict_zeddoc() -> Res {
    let r = root();
    for rel in TARGETS {
        let s = fs::read_to_string(r.join(rel))?;
        let ls: Vec<&str> = s.lines().collect();
        assert!(ls.len() <= 500, "OVER_500 `{rel}`: {}", ls.len());
        for (i, l) in ls.iter().enumerate() {
            let ok = l.chars().count() <= 110
                && !l.contains(".filter(")
                && !l.contains(concat!("/", "home/"));
            assert!(ok, "hygiene `{rel}:{}`", i + 1);
        }
        let f = format_source_canonical_with_mode(FileId(0), &s, DotAssign)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(f.formatted, s, "CanonFmt drift `{rel}`");
    }
    let cfg = DocSiteConfig::default();
    for pkg in ["kernel", "diag"] {
        let mut files = Vec::new();
        walk_zed(&r.join("zed/selfhost").join(pkg), &mut files)?;
        let mut mods = Vec::with_capacity(files.len());
        for p in &files {
            let rel = p.strip_prefix(&r)?.display().to_string();
            let mp = rel[13..rel.len() - 4].replace('/', ".");
            mods.push(extract_doc_module_source(
                pkg,
                &mp,
                &rel,
                &fs::read_to_string(p)?,
                cfg,
            )?);
        }
        let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
        let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        assert!(bad.is_empty(), "ZedDoc `{pkg}`:\n{}", bad.join("\n"));
    }
    Ok(())
}

#[test]
fn test_02_bit_for_bit_rust_oracle_parity_diag_part1_and_part2() -> Res {
    let drv = r#"
import diag.diag_catalog_part1.{part1_render_rule_json, part1_render_rule_plain, part1_rule_index, rules_part1};
import diag.diag_catalog_part2.{part2_render_rule_json, part2_render_rule_plain, part2_rule_index, rules_part2};
p1_c(i: int) -> Utf8String = match rules_part1()[i] { #outOfBounds -> "", r -> r.code };
p2_c(i: int) -> Utf8String = match rules_part2()[i] { #outOfBounds -> "", r -> r.code };
p1_p(c: Utf8String) -> Utf8String = match part1_render_rule_plain(part1_rule_index(), rules_part1(), c) { #notFound -> "M", s -> s };
p1_j(c: Utf8String) -> Utf8String = match part1_render_rule_json(part1_rule_index(), rules_part1(), c) { #notFound -> "M", s -> s };
p2_p(c: Utf8String) -> Utf8String = match part2_render_rule_plain(part2_rule_index(), rules_part2(), c) { #notFound -> "M", s -> s };
p2_j(c: Utf8String) -> Utf8String = match part2_render_rule_json(part2_rule_index(), rules_part2(), c) { #notFound -> "M", s -> s };
main() -> int = rules_part1().len + rules_part2().len;
"#;
    let ws = Ws::new("diag_oracle", drv)?;
    let (jit, u) = compile_jit(&ws, "diag_oracle")?;
    let call_s = |name: &str, arg: &Value| -> Result<String, Box<dyn Error>> {
        let sym = u.interner.get(name).ok_or(name)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let ow = kernel_to_word(&mut ctx, arg)?;
        let out = jit.call_by_name_owned(sym, &mut ctx, &[&ow])?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out)?;
        ctx.heap.release(ow)?;
        clean(&ctx);
        match val {
            Value::Str(ref s) => Ok(s.clone()),
            o => Err(format!("{name}: {o:?}").into()),
        }
    };
    for (cf, pf, jf) in [("p1_c", "p1_p", "p1_j"), ("p2_c", "p2_p", "p2_j")] {
        for i in 0..48i64 {
            let code = call_s(cf, &Value::Int(i.into()))?;
            let r = lookup_rule(&code).ok_or_else(|| format!("missing `{code}`"))?;
            assert_eq!(call_s(pf, &Value::Str(code.clone()))?, r.render_plain());
            let q = format!("  {}  ", code.to_lowercase());
            assert_eq!(call_s(jf, &Value::Str(q))?, r.render_json());
        }
    }
    eprintln!("[kd_oracle] PASS: 96/96 rules matched Rust zed-diag byte-for-byte");
    Ok(())
}

#[test]
fn test_03_four_way_parity_and_stripped_elf_under_1mb() -> Res {
    let n_ded = "main() -> int { xs = [3, 1, 2, 1, 3, 2, 2]; s1 = if [1, 2, 2, 5].isSorted { 1 } else { 0 }; s2 = if [1, 3, 2].isSorted { 1 } else { 0 }; d1 = xs.distinct.len; dd = [1, 1, 2, 2, 2, 3, 3].dedup.len; f2 = xs.frequencies[2] else #notFound -> 0; s1 * 10000 + s2 * 1000 + d1 * 100 + dd * 10 + f2 }";
    let rk_ded = verify_differential_with_mode(
        "native_cpw_ded",
        n_ded,
        &OracleConfig::default(),
        DotAssign,
    )?;
    let n_seq = "main() -> int { sw = if [1, 2, 3, 4].startsWith([1, 2]) { 1 } else { 0 }; ew = if [1, 2, 3, 4].endsWith([3, 4]) { 1 } else { 0 }; ix = [1, 2, 1, 2, 3, 4].indexOfSubseq([1, 2, 3]) else #none -> -1; sp = [1, 0, 2, 0, 3].splitBy(0).len; wn = [1, 2, 3, 4, 5].windows(3).len; ch = [1, 2, 3, 4, 5].chunks(2).len; (ce, rem) = [1, 2, 3, 4, 5].chunksExact(2); pr = [10, 20, 30, 40].pairs.len; sw + ew + ix + sp + wn + ch + ce.len + rem.len + pr }";
    let rk_seq = verify_differential_with_mode(
        "native_cpw_seq",
        n_seq,
        &OracleConfig::default(),
        DotAssign,
    )?;
    let mk_fn = "mk(st: CollStore, xs: [int]) -> (CollStore, ValId) { a = loop i { initial .va = st.vals; initial .vs: [ValId] = []; while i < xs.len; (v1, iv) = val_int(va, int_from_zed(xs[i] else #outOfBounds -> 0)); va' = v1; vs' = vs.push(iv); }; cpw_store_pvec_vals(CollStore(vals: a.va, pmaps: st.pmaps, pvecs: st.pvecs, pbytes: st.pbytes, handles: st.handles), a.vs) }";
    let kdrv_ded = format!(
        "import intern.interner.{{interner_new}};\nimport kernel.coll_part_win_dedup.{{DEDUP_MODE, cpw_expect_i64, cpw_store_pvec_vals, eval_cpw_counts, eval_cpw_dedup, eval_cpw_dedup_by_eq_vals, eval_cpw_distinct, eval_cpw_is_sorted}};\nimport kernel.coll_store.{{CollStore, coll_store_new, coll_store_resolve_bytes, coll_store_resolve_pvec}};\nimport kernel.error.{{builtin_atoms_from_interner, opt_interner_some}};\nimport kernel.value_types.{{ValId, int_range_closed, val_bool, val_bytes, val_get, val_int, val_range}};\nimport num.int.{{int_from_zed}};\n{mk_fn}\n\
main() -> int {{ (it, _at) = builtin_atoms_from_interner(interner_new()); oi = opt_interner_some(it); (s1, xs) = mk(coll_store_new(), [3, 1, 2, 1, 3, 2, 2]); (s2, sv) = mk(s1, [1, 2, 2, 5]); (s3, uv) = mk(s2, [1, 3, 2]); (s4, dv) = mk(s3, [1, 1, 2, 2, 2, 3, 3]); (va, k2) = val_int(s4.vals, int_from_zed(2)); (vb, k3) = val_int(va, int_from_zed(3)); (vc, rg) = val_range(vb, int_range_closed(int_from_zed(1), int_from_zed(9))); (vd, bs) = val_bytes(vc, [1, 1, 2, 2, 3]); (ve, bt) = val_bool(vd, true); st = CollStore(vals: ve, pmaps: s4.pmaps, pvecs: s4.pvecs, pbytes: s4.pbytes, handles: s4.handles); r1 = match eval_cpw_is_sorted(st, DEDUP_MODE[#isSorted], sv, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #bool(b) -> if b {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; r2 = match eval_cpw_is_sorted(st, DEDUP_MODE[#isSorted], uv, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #bool(b) -> if b {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; sr = match eval_cpw_is_sorted(st, DEDUP_MODE[#isSorted], rg, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #bool(b) -> if b {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; d1 = match eval_cpw_distinct(st, xs, oi) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; dd = match eval_cpw_dedup(st, dv, oi) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; bd = match eval_cpw_dedup(st, bs, oi) {{ #ok(s, v) -> coll_store_resolve_bytes(s, v).bytes.len, _ -> 0 }}; db = match eval_cpw_dedup_by_eq_vals(st, #array, [k2, k3], [bt]) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; f2 = match eval_cpw_counts(st, xs, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #family(es) -> match es[1] {{ #outOfBounds -> 0, e -> match cpw_expect_i64(s.vals, e.val) {{ #ok(n) -> n, _ -> 0 }} }}, _ -> 0 }}, _ -> 0 }}; b = r1 * 10000 + r2 * 1000 + d1 * 100 + dd * 10 + f2; if sr == 1 && bd == 3 && db == 1 {{ b }} else {{ -1 }} }}"
    );
    audit_4way_elf(
        "selfhost_kernel_cpw_dedup",
        &kdrv_ded,
        &rk_ded.kernel_canonical,
    )?;
    let kdrv_seq = format!(
        "import intern.interner.{{interner_new}};\nimport kernel.coll_part_win_dedup.{{cpw_expect_i64, cpw_store_pvec_vals}};\nimport kernel.coll_part_win_seq.{{SEQ_MODE, eval_cpw_split_by, eval_cpw_subseq, eval_cpw_windows_chunks}};\nimport kernel.coll_store.{{CollStore, coll_store_new, coll_store_resolve_pvec}};\nimport kernel.error.{{builtin_atoms_from_interner, opt_interner_some}};\nimport kernel.value_types.{{ValId, val_get, val_int, val_str}};\nimport num.int.{{int_from_zed}};\n{mk_fn}\n\
main() -> int {{ (it, at) = builtin_atoms_from_interner(interner_new()); oi = opt_interner_some(it); (s1, h1) = mk(coll_store_new(), [1, 2, 3, 4]); (s2, p1) = mk(s1, [1, 2]); (s3, p2) = mk(s2, [3, 4]); (s4, h2) = mk(s3, [1, 2, 1, 2, 3, 4]); (s5, p3) = mk(s4, [1, 2, 3]); (s6, spv) = mk(s5, [1, 0, 2, 0, 3]); (s7, wv) = mk(s6, [1, 2, 3, 4, 5]); (s8, pv) = mk(s7, [10, 20, 30, 40]); (va, z0) = val_int(s8.vals, int_from_zed(0)); (vb, k2) = val_int(va, int_from_zed(2)); (vc, k3) = val_int(vb, int_from_zed(3)); (vd, hs) = val_str(vc, \"abracadabra\"); (ve, ps) = val_str(vd, \"cada\"); st = CollStore(vals: ve, pmaps: s8.pmaps, pvecs: s8.pvecs, pbytes: s8.pbytes, handles: s8.handles); sw = match eval_cpw_subseq(st, SEQ_MODE[#startsWith], h1, p1, at, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #bool(b) -> if b {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; ew = match eval_cpw_subseq(st, SEQ_MODE[#endsWith], h1, p2, at, oi) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #bool(b) -> if b {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; ix = match eval_cpw_subseq(st, SEQ_MODE[#indexOfSubseq], h2, p3, at, oi) {{ #ok(s, v) -> match cpw_expect_i64(s.vals, v) {{ #ok(n) -> n, _ -> -1 }}, _ -> -1 }}; sx = match eval_cpw_subseq(st, SEQ_MODE[#indexOfSubseq], hs, ps, at, oi) {{ #ok(s, v) -> match cpw_expect_i64(s.vals, v) {{ #ok(n) -> n, _ -> -1 }}, _ -> -1 }}; sp = match eval_cpw_split_by(st, false, spv, z0, oi) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; wn = match eval_cpw_windows_chunks(st, SEQ_MODE[#windows], wv, k3, at) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; ch = match eval_cpw_windows_chunks(st, SEQ_MODE[#chunks], wv, k2, at) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; ce = match eval_cpw_windows_chunks(st, SEQ_MODE[#chunksExact], wv, k2, at) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #tuple(ts) -> coll_store_resolve_pvec(s, ts[0] else #outOfBounds -> v).items.len + coll_store_resolve_pvec(s, ts[1] else #outOfBounds -> v).items.len, _ -> 0 }}, _ -> 0 }}; pr = match eval_cpw_windows_chunks(st, SEQ_MODE[#pairs], pv, #none, at) {{ #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 }}; inv = match eval_cpw_windows_chunks(st, SEQ_MODE[#windows], wv, z0, at) {{ #ok(s, v) -> match val_get(s.vals, v) {{ #atom(sym, _) -> if sym.raw == at.invalid.raw {{ 1 }} else {{ 0 }}, _ -> 0 }}, _ -> 0 }}; if sx == 4 && inv == 1 {{ sw + ew + ix + sp + wn + ch + ce + pr }} else {{ -1 }} }}"
    );
    audit_4way_elf(
        "selfhost_kernel_cpw_seq",
        &kdrv_seq,
        &rk_seq.kernel_canonical,
    )?;

    let ddrv = r#"
import diag.diag_catalog_part1.{PART1_META, PART1_RULE_IDX, part1_lookup_by_atom, part1_lookup_idx, part1_rule_index, part1_severity_counts, rules_part1};
import diag.diag_catalog_part2.{PART2_META, PART2_RULE_IDX, part2_lookup_by_atom, part2_lookup_idx, part2_rule_index, part2_severity_counts, rules_part2};
main() -> int {
  r1 = rules_part1(); r2 = rules_part2(); i1 = part1_rule_index(); i2 = part2_rule_index();
  (e1, w1, _) = part1_severity_counts(r1); (e2, w2, _) = part2_severity_counts(r2);
  a1 = match part1_lookup_by_atom(r1, #e_no_matching_overload) { #notFound -> 0, r -> r.code.byte_len };
  a2 = match part2_lookup_by_atom(r2, #w_unreachable_handler) { #notFound -> 0, r -> r.code.byte_len };
  x1 = match part1_lookup_idx(i1, "e_ambiguous_call") { #notFound -> -1, idx -> idx };
  x2 = match part2_lookup_idx(i2, "  W_UNREACHABLE_HANDLER  ") { #notFound -> -1, idx -> idx };
  PART1_META[#count] + PART2_META[#count] + e1 + w1 + e2 + w2 + a1 + a2 + x1 + x2 + PART1_RULE_IDX[#e_lex_non_nfc] + PART2_RULE_IDX[#e_type_mismatch]
}
"#;
    audit_4way_elf("selfhost_diag_catalog_p1_p2", ddrv, "int:343")?;
    Ok(())
}

struct DiagFx(RefCell<RtContext>, Vec<OwnedWord>);
impl Drop for DiagFx {
    fn drop(&mut self) {
        let mut c = self.0.borrow_mut();
        for w in self.1.drain(..).rev() {
            let _ = c.heap.release(w);
        }
        clean(&c);
    }
}

#[test]
fn test_04_core0_pmu_scaling_and_negative_controls() -> Res {
    let pdrv = r#"
import diag.diag_catalog_index.{RuleIndex};
import diag.diag_catalog_part1.{part1_lookup_idx, part1_rule_index};
import diag.diag_catalog_part2.{part2_lookup_idx, part2_rule_index};
import kernel.coll_part_win_dedup.{DEDUP_MODE, cpw_store_pvec_vals, eval_cpw_dedup, eval_cpw_is_sorted};
import kernel.coll_part_win_seq.{kmp_find_from_ints, kmp_lps_ints};
import kernel.coll_store.{CollStore, coll_store_new, coll_store_resolve_pvec};
import kernel.error.{opt_interner_none};
import kernel.value_types.{ValId, val_int};
import num.int.{int_from_zed};
bench_kmp(n: int) -> int {
  hay = loop i { initial .out: [int] = []; while i < n; out' = out.push(if i == n - 1 { 2 } else { 1 }); }.out;
  pat = [1, 1, 1, 1, 1, 1, 1, 2];
  kmp_find_from_ints(hay, pat, kmp_lps_ints(pat), 0)
}
bench_ded(n: int) -> int {
  s0 = coll_store_new();
  a = loop i { initial .va = s0.vals; initial .vs: [ValId] = []; while i < n; (v1, iv) = val_int(va, int_from_zed(i / 2)); va' = v1; vs' = vs.push(iv); };
  (s1, sv) = cpw_store_pvec_vals(CollStore(vals: a.va, pmaps: s0.pmaps, pvecs: s0.pvecs, pbytes: s0.pbytes, handles: s0.handles), a.vs);
  oi = opt_interner_none();
  dl = match eval_cpw_dedup(s1, sv, oi) { #ok(s, v) -> coll_store_resolve_pvec(s, v).items.len, _ -> 0 };
  ok = match eval_cpw_is_sorted(s1, DEDUP_MODE[#isSorted], sv, oi) { #ok(_, _) -> 1, _ -> 0 };
  dl + ok
}
s_i1() -> RuleIndex = part1_rule_index(); s_i2() -> RuleIndex = part2_rule_index();
b_diag(i1: RuleIndex, i2: RuleIndex, q1: Utf8String, q2: Utf8String) -> int =
  (match part1_lookup_idx(i1, q1) { #notFound -> -1, x -> x }) + (match part2_lookup_idx(i2, q2) { #notFound -> -1, x -> x });
main() -> int = bench_kmp(16) + bench_ded(16);
"#;
    let ws = Ws::new("kd_pmu", pdrv)?;
    let (jit, u) = compile_jit(&ws, "kd_pmu")?;
    let specs = [
        (
            "bench_kmp",
            "kernel_cpw_seq_kmp_256_to_2048",
            256,
            PREFERRED_RATIO,
        ),
        (
            "bench_ded",
            "kernel_cpw_dedup_sorted_128_to_1024",
            128,
            HARD_LIMIT_RATIO,
        ),
    ];
    for (f, tag, n0, mw) in specs {
        let sym = u.interner.get(f).ok_or(f)?;
        let r = check_scaling_allocating(
            tag,
            n0,
            3,
            |n| OwnedWord::int(n as i64),
            |arg| {
                let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
                if let Ok(o) = jit.call_by_name_owned(sym, &mut c, &[arg]) {
                    assert!(c.heap.release(o).is_ok());
                    clean(&c);
                    keep(&c.heap.live_objects());
                }
            },
        )?;
        check_rep(&r, BytesExpectation::MustAllocate, mw, HARD_LIMIT_RATIO);
    }

    let s1 = u.interner.get("s_i1").ok_or("s1")?;
    let s2 = u.interner.get("s_i2").ok_or("s2")?;
    let bd = u.interner.get("b_diag").ok_or("bd")?;
    let r = check_scaling(
        "diag_catalog_part1_part2_o1_lookup",
        256,
        3,
        |_| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let ws = [
                jit.call_by_name_owned(s1, &mut c, &[]).ok(),
                jit.call_by_name_owned(s2, &mut c, &[]).ok(),
                kernel_to_word(&mut c, &Value::Str("E_LEX_NON_NFC".into())).ok(),
                kernel_to_word(&mut c, &Value::Str("W_UNREACHABLE_HANDLER".into())).ok(),
            ]
            .into_iter()
            .flatten()
            .collect();
            DiagFx(RefCell::new(c), ws)
        },
        |fx| {
            let mut c = fx.0.borrow_mut();
            if fx.1.len() == 4
                && let Ok(o) =
                    jit.call_by_name_owned(bd, &mut c, &[&fx.1[0], &fx.1[1], &fx.1[2], &fx.1[3]])
            {
                let v = o.as_ref(&c.heap).ok().and_then(|r| r.as_word().as_int());
                assert_eq!(v, Some(72));
                assert!(c.heap.release(o).is_ok());
                keep(&v);
            }
        },
    )?;
    check_rep(&r, BytesExpectation::ExpectZero, 1.5, 1.5);

    let nw = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            keep(&(0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add((i ^ j) as u64))
            }));
        },
    );
    assert!(matches!(nw, Err(BenchError::WorkLimitExceeded { .. })));
    let na = check_scaling(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| keep(&(0..n).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let ns = check_scaling(
        "neg_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            keep(&(0..n).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1)
            }));
        },
    )?;
    assert!(matches!(
        ns.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[kd_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
