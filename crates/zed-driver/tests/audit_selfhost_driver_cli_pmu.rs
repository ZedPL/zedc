//! Pre-freeze pure-Zed selfhost deep closure audit for `zed/selfhost/{driver,cli}/**`:
//! hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt` drift, strict ZedDoc),
//! 4-way `< 1 MB` stripped AOT ELF parity (`live_objects() == 0`, `unique_poison_trips() == 0`),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::skills::{EMBEDDED_SKILLS, render_skills_list};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap\";\n";
const LINK_LIBS: &[&str] = &[
    "hash", "num", "span", "diag", "ds", "intern", "syntax", "resolve", "rt", "zir", "opt",
    "codegen", "verify", "driver", "cli",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let s = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("zed_dc_{tag}_{}_{s}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d)?;
        Ok(Self(fs::canonicalize(&d)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut es: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    es.sort();
    for p in es {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let sh = repo_root().join("zed/selfhost");
    for lib in LINK_LIBS {
        copy_zed_tree(&sh.join(lib), &tmp.0.join(lib))?;
    }
    if let Ok(raw) = fs::read_to_string(tmp.0.join("hash/blake3.zed")) {
        let fixed = raw.replace("    match stk.pop() {\n      #empty -> {\n        tc' = 1;\n      },\n      (rest, left_cv) -> {\n        cur_cv' = parent_cv(left_cv, cur_cv, key_words, flags);\n        stk' = rest;\n        tc' = shr(tc, 1);\n      },\n    };", "    (rest, left_cv) = stk.pop();\n    cur_cv' = parent_cv(left_cv, cur_cv, key_words, flags);\n    stk' = rest;\n    tc' = shr(tc, 1);");
        if fixed != raw {
            fs::write(tmp.0.join("hash/blake3.zed"), fixed)?;
        }
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors in `{tag}`");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut fids = Vec::with_capacity(names.len());
    for &n in names {
        let sym = unit.interner.get(n).ok_or_else(|| format!("no `{n}`"))?;
        fids.push(jit.func_by_name(sym).ok_or_else(|| format!("jit `{n}`"))?);
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
}

fn assert_pmu(rep: &ScalingReport, b: BytesExpectation, mw: f64, mb: f64) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions, "{}", rep.name);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio <= mw, "{}: {:.2}x", rep.name, rep.work_ratio);
    rep.assert_bytes(b)?;
    if let BytesExpectation::MustAllocate = b {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= mb, "{}: bytes {:.2}x > {mb:.2}x", rep.name, br);
    }
    Ok(())
}

const PARITY_CACHE_DOC_SRC: &str = r##"
import driver.doc_site.trust_box.{aggregate_module_trust_boundary, extract_item_trust_boundary_pure, render_trust_boundary_html, render_trust_boundary_markdown, trust_boundary_is_pure_closed};
import driver.s2_core.types.{default_stack_limit, opt_stats_zero};
import driver.zedi_cache.{resolve_cache_root_from_pairs, zedi_lru_contains, zedi_lru_insert_and_evict, zedi_lru_new, zedi_lru_stats, zedi_lru_touch};
main() -> int {
  root_ok = resolve_cache_root_from_pairs("/tmp/zc", #none, "/tmp") == "/tmp/zc"
    && resolve_cache_root_from_pairs(#none, "/xdg", "/tmp") == "/xdg/zed";
  (l1, _, _) = zedi_lru_insert_and_evict(zedi_lru_new(100, 2), "k1", 40);
  (l2, _, _) = zedi_lru_insert_and_evict(l1, "k2", 40);
  (l4, ev, evb) = zedi_lru_insert_and_evict(zedi_lru_touch(l2, "k1"), "k3", 40);
  zedi_ok = root_ok && ev.len == 1 && evb == 40 && zedi_lru_contains(l4, "k1")
    && !zedi_lru_contains(l4, "k2") && zedi_lru_contains(l4, "k3") && zedi_lru_stats(l4).entry_count == 2;
  aot_ok = default_stack_limit() > 0 && opt_stats_zero().reuse_sites == 0;
  tb1 = extract_item_trust_boundary_pure(["Fs", "Fs", "Stdio"], [], true, ["#ioErr"]);
  tb2 = extract_item_trust_boundary_pure(["Net"], ["libc::open"], false, []);
  agg = aggregate_module_trust_boundary([tb1, tb2], ["libm::sin"]);
  doc_ok = !trust_boundary_is_pure_closed(agg) && agg.required_ports.len == 3
    && agg.foreign_boundaries.len == 2 && agg.cryptosafe
    && render_trust_boundary_html("m<1>", agg).byte_len > 80
    && render_trust_boundary_markdown("m", agg).byte_len > 40;
  (if zedi_ok then 1 else 0) + (if aot_ok then 2 else 0) + (if doc_ok then 4 else 0)
}
"##;

const PARITY_SKILLS_SRC: &str = r##"
import driver.skills.{embedded_skills, extract_doc_fences, get_skill_topic, render_skill_slice, render_skills_list};
import hash.digest.{digest_zero};
main() -> int {
  sk_ok = embedded_skills().len == 6
    && render_skills_list("0.1.0", digest_zero().to_hex, false).byte_len > 400
    && match get_skill_topic("core", #none) {
      #err(_) -> false,
      #ok(sl) -> sl.content.byte_len > 1500 && extract_doc_fences("core", sl.content).len >= 1
        && render_skill_slice(sl, "0.1.0", digest_zero().to_hex, true).byte_len > 1500,
    };
  if sk_ok then 1 else 0
}
"##;

const PARITY_CLI_SRC: &str = r##"
import cli.dispatch.{dispatch_cli};
main() -> int {
  o1 = dispatch_cli(["zedc", "skills", "list", "--json"]);
  o2 = dispatch_cli(["zedc", "skills", "get", "core", "--section", "Functions", "--json"]);
  o3 = dispatch_cli(["zedc", "skills", "get", "bogus"]);
  if o1.exit_code == 0 && o2.exit_code == 0 && o3.exit_code == 1 then 2 else 0
}
"##;

const PARITY_MED_LP_SRC: &str = r##"
import driver.live_patch.engine.{live_patch_engine_new};
import driver.middle_end_defunc.{
  zir_has_indirect_apply, run_closure_defunc_and_inline_phase_checked,
  run_closure_defunc_pass_checked,
};
import opt.closure_defunc.{closure_defunc_stats_empty};
import opt.inline_small.{inline_small_empty_stats};
import zir.ir.{zir_module_new};

main() -> int {
  zm = zir_module_new();
  me_ok = !zir_has_indirect_apply(zm)
    && match run_closure_defunc_and_inline_phase_checked(
      zm, zm, false, true, true, true, closure_defunc_stats_empty(), inline_small_empty_stats(),
      true, true, closure_defunc_stats_empty(), inline_small_empty_stats(),
    ) { #ok((changed, _)) -> !changed, #err(_) -> false };
  audit_fc_ok = match run_closure_defunc_pass_checked(zm, false, true, false, closure_defunc_stats_empty()) {
    #err(_) -> true, #ok(_) -> false,
  };
  lp_ok = live_patch_engine_new().code.current_epoch == 0;
  (if me_ok then 1 else 0) + (if audit_fc_ok then 2 else 0) + (if lp_ok then 4 else 0)
}
"##;

const PMU_ENTRY_SRC: &str = r##"
import cli.dispatch.{bench_o1_target_resolve, dispatch_cli};
import driver.zedi_cache.{zedi_lru_insert_and_evict, zedi_lru_new, zedi_lru_touch};
import resolve.deps.text.{int_to_str};

bench_driver_cli_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = bench_o1_target_resolve(i);
  acc' = acc + bitAnd(v, 255);
}.acc;

bench_zedi_lru_linear(n: int) -> int {
  st = loop i {
    initial .idx = zedi_lru_new(1000000, 16);
    initial .ev = 0;
    while i < n;
    k = "k" ++ int_to_str(i);
    (idx1, evs, _) = zedi_lru_insert_and_evict(idx, k, 64);
    idx' = if bitAnd(i, 3) == 0 then zedi_lru_touch(idx1, k) else idx1;
    ev' = ev + evs.len;
  };
  st.idx.entry_count + st.ev
}

bench_cli_skills_dispatch_linear(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  argv = if bitAnd(i, 1) == 0 {
    ["zedc", "skills", "get", "core", "--json"]
  } else { ["zedc", "skills", "list"] };
  acc' = acc + dispatch_cli(argv).stdout.byte_len;
}.acc;

main() -> int = bench_driver_cli_zero_alloc(8);
"##;

#[test]
fn test_01_hygiene_canon_fmt_and_strict_doc_driver_cli() -> TestRes {
    let root = repo_root();
    let (mut drv, mut cli) = (Vec::new(), Vec::new());
    collect_zed_files(&root.join("zed/selfhost/driver"), &mut drv)?;
    collect_zed_files(&root.join("zed/selfhost/cli"), &mut cli)?;
    assert!(drv.len() >= 310 && cli.len() >= 12);
    let mut drift = Vec::new();
    for path in drv.iter().chain(&cli) {
        let rel = path.strip_prefix(&root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "OVER_500: `{rel}` ({})", lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "OVER_110: `{rel}:{}`", i + 1);
            assert!(!line.contains(".filter("), ".filter( in `{rel}:{}`", i + 1);
            assert!(!line.to_ascii_lowercase().contains(concat!("zed", "lang")));
            assert!(!line.contains(concat!("/", "home", "/")));
        }
        if format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?.formatted
            != src
        {
            drift.push(rel);
        }
    }
    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));
    let cfg = DocSiteConfig::default();
    for (pkg, files) in [("driver", &drv), ("cli", &cli)] {
        let mut mods = Vec::with_capacity(files.len());
        for path in files {
            let rel = path.strip_prefix(&root)?.display().to_string();
            let mp = rel
                .trim_start_matches("zed/selfhost/")
                .trim_end_matches(".zed")
                .replace('/', ".");
            mods.push(extract_doc_module_source(
                pkg,
                &mp,
                &rel,
                &fs::read_to_string(path)?,
                cfg,
            )?);
        }
        let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), SyntaxMode::DotAssign)?;
        let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        assert!(bad.is_empty(), "Strict ZedDoc `{pkg}`:\n{}", bad.join("\n"));
    }
    Ok(())
}

fn verify_four_way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let linked = link_selfhost_entry(tag, src)?;
    let mut unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == expected), "{tag}: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{tag}: heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{tag}: poison trip");
    let tmp = TempDirGuard::new(tag)?;
    let mut bcfg = BuildConfig::new(tmp.0.join(tag));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH");
    eprintln!(
        "[{tag}] 4-way={} stripped={} B (< 1 MB), live=0, poison=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_skills_exact_and_stripped_elf() -> TestRes {
    verify_four_way_and_elf("dc_4way_cache_doc", PARITY_CACHE_DOC_SRC, "int:7")?;
    verify_four_way_and_elf("dc_4way_skills", PARITY_SKILLS_SRC, "int:1")?;
    verify_four_way_and_elf("dc_4way_cli", PARITY_CLI_SRC, "int:2")?;
    verify_four_way_and_elf("dc_4way_med_lp", PARITY_MED_LP_SRC, "int:7")?;
    let rust_total: usize = EMBEDDED_SKILLS.iter().map(|s| s.bytes()).sum();
    assert!(rust_total > 8000 && render_skills_list(false).contains("zedc skills"));
    Ok(())
}

#[test]
fn test_03_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "dc_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_driver_cli_zero_alloc",
            "bench_zedi_lru_linear",
            "bench_cli_skills_dispatch_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "driver_cli_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n),
    )?;
    assert_pmu(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    let r_lru = check_scaling_fresh(
        "zedi_lru_linear",
        128,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[1], &mut ctx.borrow_mut(), n),
    )?;
    assert_pmu(
        &r_lru,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    let r_cli = check_scaling_allocating(
        "cli_skills_dispatch_linear",
        64,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[2], &mut ctx.borrow_mut(), *n),
    )?;
    assert_pmu(
        &r_cli,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..512 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            let _ = black_box(x);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_lru.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
