//! Pure-Zed selfhost global content-addressed LRU build cache & `.zedi` interface-hash cutoff
//! audit (`zed/selfhost/driver/global_cache{,_cutoff}.zed`): hygiene, CanonFmt, strict ZedDoc,
//! `< 1 MB` 4-way stripped ELF parity (`ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`),
//! `GlobalCacheLruSound.lean` vector conformance, Core-0 PMU `1x -> 8x` scaling (`O(1)` lookup /
//! `O(n)` batch eviction), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell, error::Error, fs, path::Path, path::PathBuf, sync::atomic::AtomicU64,
    sync::atomic::Ordering,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    ffi_call::extract_elf_rpaths,
};
use zed_driver::{
    BuildConfig, CompileConfig, DocSiteConfig, DocWorkspace, MAX_STANDALONE_AOT_BYTES,
    MiddleEndLevel, OracleConfig, PackageConfig, SyntaxMode, build_aot, compile_source_with_mode,
    extract_doc_module_source, format_doc_issue, format_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, verify_doc_workspace, verify_unit_differential,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const LINK_LIBS: &[&str] = &["hash", "ds", "zir", "driver"];
const TARGET_FILES: &[&str] = &[
    "zed/selfhost/driver/global_cache_cutoff.zed",
    "zed/selfhost/driver/global_cache.zed",
];
const MAX_O1_RATIO: f64 = 1.5;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_gcache_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct JitFixture {
    ctx: RefCell<RtContext>,
    words: Vec<OwnedWord>,
}
impl Drop for JitFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.words.drain(..) {
            assert!(ctx.heap.release(w).is_ok());
        }
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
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
    let selfhost = repo_root().join("zed/selfhost");
    for lib in LINK_LIBS {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(format!("{:?}", ws.diagnostics).into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn rust_hash_tagged(tag: u8, head: Digest, cfg: Digest, deps: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(tag);
    h.write_digest(head);
    h.write_digest(cfg);
    h.write_u32(deps.len() as u32);
    deps.iter().for_each(|d| h.write_digest(*d));
    h.finish()
}

fn rust_src_hash(pub_sig: u64, priv_body: u64) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_u64(pub_sig);
    h.write_u64(priv_body);
    h.finish()
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let (mut fn_start, mut depth): (Option<(usize, &str)>, i32) = (None, 0);
    for (idx, line) in lines.iter().enumerate() {
        let t = line.trim();
        let is_decl = !t.starts_with("//")
            && !t.starts_with("struct ")
            && !t.starts_with("type ")
            && !t.starts_with("import ")
            && t.contains("->")
            && (t.contains('(') || t.contains('.'))
            && t.ends_with('{');
        if fn_start.is_none() && is_decl {
            (fn_start, depth) = (Some((idx, t)), 0);
        }
        if let Some((start, sig)) = fn_start {
            for ch in t.chars() {
                depth += i32::from(ch == '{') - i32::from(ch == '}');
            }
            if depth <= 0 {
                assert!(idx - start < 80, "{rel}: fn `{sig}` > 80 LOC");
                fn_start = None;
            }
        }
    }
    Ok(())
}

#[test]
fn global_cache_hygiene_canonfmt_and_strict_zeddoc() -> TestRes {
    let root = repo_root().canonicalize()?;
    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        strict_links: true,
        ..DocSiteConfig::default()
    };
    let mut doc_modules = Vec::new();
    for rel in TARGET_FILES {
        let path = root.join(rel);
        let src = fs::read_to_string(&path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            !src.is_empty() && lines.len() <= 500,
            "{rel}: {} LOC",
            lines.len()
        );
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110 && !line.contains(".filter("),
                "{rel}:{}",
                i + 1
            );
            assert!(!line.contains(concat!("/", "home", "/")));
            assert!(!line.to_ascii_lowercase().contains(concat!("zed", "lang")));
        }
        check_prod_fn_len(rel, &lines)?;
        assert_eq!(
            format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?.formatted,
            src,
            "CanonFmt(DotAssign) drift in {rel}"
        );
        let stem = path.file_stem().and_then(|s| s.to_str()).ok_or("stem")?;
        doc_modules.push(extract_doc_module_source("driver", stem, rel, &src, cfg)?);
    }
    let ws = DocWorkspace::from_modules(doc_modules);
    let report = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    if !report.errors.is_empty() {
        let msgs: Vec<String> = report.errors.iter().map(format_doc_issue).collect();
        return Err(format!("strict ZedDoc errors:\n{}", msgs.join("\n")).into());
    }
    eprintln!(
        "[global_cache_hygiene] PASS: {} files, OVER_500=0, OVER_110=0, CanonFmt=0, ZedDoc items={} links={}",
        TARGET_FILES.len(),
        report.items,
        report.links_checked
    );
    Ok(())
}

fn build_conformance_entry_src(key_hex: &str, iface_hex: &str, cold_hex: &str) -> String {
    format!(
        r#"import driver.global_cache.{{global_cache_config_default, global_lru_cached_compile, global_lru_contains, global_lru_empty, global_lru_insert_and_evict, global_lru_lookup_size, global_lru_replace_raw_frame, global_lru_shrink_to_cap, global_lru_stats, global_lru_verified_get, resolve_global_cache_dir}};
import driver.global_cache_cutoff.{{GLOBAL_MAX_FRAME_BYTES, GlobalUnitSource, decode_verified_lean_frame, encode_global_frame, encode_lean_demo_frame, global_cache_key_digest, global_cold_compile_digest, global_iface_digest, global_source_digest, lean_demo_compile_unit, plan_interface_cutoff}};
import hash.digest.{{digest_eq}};
check_hashes() -> bool {{
  s1 = global_source_digest(100, 200); d1 = global_source_digest(300, 400); cfg = global_source_digest(9, 1);
  k = global_cache_key_digest(s1, [d1], cfg); ifc = global_iface_digest(s1, [d1], cfg); art = global_cold_compile_digest(k);
  k.to_hex == "{key_hex}" && ifc.to_hex == "{iface_hex}" && art.to_hex == "{cold_hex}" && !digest_eq(k, global_cache_key_digest(s1, [d1], global_source_digest(9, 2))) && !digest_eq(k, global_cache_key_digest(s1, [global_source_digest(301, 400)], cfg))
}}
check_lean_witnesses() -> bool {{
  a = lean_demo_compile_unit(7, 1, [11, 22]); f = encode_lean_demo_frame(7, 64, a);
  ok_rt = match decode_verified_lean_frame(7, f, 1024) {{ #ok(v) -> v == a, _ -> false }};
  bad_tag = match decode_verified_lean_frame(7, f with {{ stored_tag = f.stored_tag + 1 }}, 1024) {{ #digestMismatch -> true, _ -> false }};
  bad_mag = match decode_verified_lean_frame(7, f with {{ magic = 0 }}, 1024) {{ #badMagic -> true, _ -> false }};
  bad_ver = match decode_verified_lean_frame(7, f with {{ version = 99 }}, 1024) {{ #unsupportedVersion -> true, _ -> false }};
  too_big = match decode_verified_lean_frame(7, f with {{ size_bytes = 2048 }}, 1024) {{ #frameTooLarge -> true, _ -> false }};
  ok_rt && bad_tag && bad_mag && bad_ver && too_big
}}
check_lru_and_fail_closed() -> bool {{
  k1 = global_source_digest(1, 1); k2 = global_source_digest(2, 1); k3 = global_source_digest(3, 1);
  st0 = global_lru_empty(160, 2, GLOBAL_MAX_FRAME_BYTES, false);
  (a1, st1, h1) = global_lru_cached_compile(st0, k1, 8); (a2, st2, h2) = global_lru_cached_compile(st1, k2, 8);
  (a1b, st3, h3) = global_lru_cached_compile(st2, k1, 8); (_, st4, h4) = global_lru_cached_compile(st3, k3, 8);
  lru_ok = !h1 && !h2 && h3 && !h4 && digest_eq(a1, a1b) && digest_eq(a2, global_cold_compile_digest(k2)) && global_lru_contains(st4, k1.to_hex) && !global_lru_contains(st4, k2.to_hex) && global_lru_contains(st4, k3.to_hex) && global_lru_stats(st4).total_bytes == 160;
  k_big = global_source_digest(5, 1); big_f = encode_global_frame(global_cold_compile_digest(k_big), 120);
  (st_ov, ev_ov, _) = global_lru_insert_and_evict(st4, k_big.to_hex, big_f, 120);
  ov_ok = !global_lru_contains(st_ov, k_big.to_hex) && ev_ov.len == 1 && st_ov.total_bytes <= st_ov.max_bytes;
  bad_f = loop i {{ initial .acc: [int] = []; while i < big_f.len; b = big_f[i] else #outOfBounds -> 0; acc' = acc.push(if i == 0 {{ 0 }} else {{ b }}); }}.acc;
  (st_cln, res_cor) = global_lru_verified_get(global_lru_replace_raw_frame(st4, k1.to_hex, bad_f), k1.to_hex);
  cor_ok = match res_cor {{ #missCorrupt(#badMagic) -> !global_lru_contains(st_cln, k1.to_hex), _ -> false }};
  (a_rec, st_rec, h_rec) = global_lru_cached_compile(st_cln, k1, 8);
  rec_ok = !h_rec && digest_eq(a_rec, a1) && global_lru_contains(st_rec, k1.to_hex);
  (a_nc, nc1, h_nc) = global_lru_cached_compile(global_lru_empty(160, 2, GLOBAL_MAX_FRAME_BYTES, true), k1, 8);
  (_, ev_sh, _) = global_lru_shrink_to_cap(st_rec, 0, 0);
  lru_ok && ov_ok && cor_ok && rec_ok && !h_nc && digest_eq(a_nc, a1) && nc1.entry_count == 0 && ev_sh.len == 2 && global_lru_lookup_size(st_rec, k1.to_hex) == 80
}}
check_cutoff_and_env() -> bool {{
  cfg = global_source_digest(77, 1); p_base = global_source_digest(10, 0); p_mid = global_source_digest(20, 0);
  p_side = global_source_digest(30, 0); p_leaf = global_source_digest(40, 0); b_v1 = global_source_digest(10, 1); b_v2 = global_source_digest(10, 2);
  old_dag = [GlobalUnitSource(unit_id: "base", pub_iface: p_base, priv_body: b_v1, deps: []), GlobalUnitSource(unit_id: "mid", pub_iface: p_mid, priv_body: b_v1, deps: ["base"]), GlobalUnitSource(unit_id: "side", pub_iface: p_side, priv_body: b_v1, deps: []), GlobalUnitSource(unit_id: "leaf", pub_iface: p_leaf, priv_body: b_v1, deps: ["mid", "side"])];
  body_dag = [GlobalUnitSource(unit_id: "base", pub_iface: p_base, priv_body: b_v2, deps: []), GlobalUnitSource(unit_id: "mid", pub_iface: p_mid, priv_body: b_v1, deps: ["base"]), GlobalUnitSource(unit_id: "side", pub_iface: p_side, priv_body: b_v1, deps: []), GlobalUnitSource(unit_id: "leaf", pub_iface: p_leaf, priv_body: b_v1, deps: ["mid", "side"])];
  sig_dag = [GlobalUnitSource(unit_id: "base", pub_iface: global_source_digest(11, 0), priv_body: b_v2, deps: []), GlobalUnitSource(unit_id: "mid", pub_iface: p_mid, priv_body: b_v1, deps: ["base"]), GlobalUnitSource(unit_id: "side", pub_iface: p_side, priv_body: b_v1, deps: []), GlobalUnitSource(unit_id: "leaf", pub_iface: p_leaf, priv_body: b_v1, deps: ["mid", "side"])];
  ed: Set(Utf8String) = Set().insert("base");
  p_body = plan_interface_cutoff(old_dag, body_dag, ed, cfg); p_sig = plan_interface_cutoff(old_dag, sig_dag, ed, cfg);
  r1 = resolve_global_cache_dir("/var/cache/zed", "/xdg", "/tmp"); r2 = resolve_global_cache_dir(#none, "/xdg", "/tmp"); r3 = resolve_global_cache_dir(#none, #none, "/tmp");
  p_body.cutoff.len == 1 && p_body.invalidated_downstream.len == 0 && p_body.skipped_downstream.len == 3 && p_sig.cutoff.len == 0 && p_sig.invalidated_downstream.len == 2 && p_sig.skipped_downstream.len == 1 && r1 == "/var/cache/zed" && r2 == "/xdg/zed" && r3 == "/tmp/zed-cache" && global_cache_config_default(r1, false).max_entries == 4096
}}
main() -> int = (if check_hashes() {{ 1 }} else {{ 0 }}) + (if check_lean_witnesses() {{ 2 }} else {{ 0 }}) + (if check_lru_and_fail_closed() {{ 4 }} else {{ 0 }}) + (if check_cutoff_and_env() {{ 8 }} else {{ 0 }});
"#
    )
}

#[test]
fn global_cache_4way_elf_parity_and_lean_conformance() -> TestRes {
    let (s1, d1, cfg) = (
        rust_src_hash(100, 200),
        rust_src_hash(300, 400),
        rust_src_hash(9, 1),
    );
    let key = rust_hash_tagged(0x41, s1, cfg, &[d1]);
    let iface = rust_hash_tagged(0x11, s1, cfg, &[d1]);
    let cold = rust_hash_tagged(0x55, key, Digest::ZERO, &[]);
    let linked = link_selfhost_entry(
        "gcache_4way",
        &build_conformance_entry_src(&key.to_hex(), &iface.to_hex(), &cold.to_hex()),
    )?;
    let mut unit = compile_source_with_mode(
        "gcache_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("gcache_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|o| *o == "int:15"),
        "4-way mismatch: {outs:?}"
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(unit.interner.get("main").ok_or("main")?, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );

    let tmp = TempDirGuard::new("gcache_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("gcache_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES
            && audit.debug_bytes == 0
            && extract_elf_rpaths(&elf)?.is_empty()
    );
    eprintln!(
        "[global_cache_4way] PASS: 4-way={}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

const PMU_ENTRY_SRC: &str = r#"import driver.global_cache.{GlobalLruCache, global_lru_empty, global_lru_insert_and_evict, global_lru_lookup_size, global_lru_shrink_to_cap};
import driver.global_cache_cutoff.{GLOBAL_MAX_FRAME_BYTES};
import driver.s1_core.text.{dec_str};
mk_key(i: int) -> Utf8String = "k_" ++ dec_str(i);
setup_cache(n: int) -> GlobalLruCache {
  stub = [90, 69, 68, 73, 1, 0, 0, 0];
  loop i {
    initial .c = global_lru_empty(n * 64 + 1024, n + 64, GLOBAL_MAX_FRAME_BYTES, false);
    while i < n;
    (c2, _, _) = global_lru_insert_and_evict(c, mk_key(i), stub, 0);
    c' = c2;
  }.c
}
bench_lookup_o1(cache: GlobalLruCache, key: Utf8String) -> int = loop i {
  initial .acc = 0; while i < 2000; acc' = acc + global_lru_lookup_size(cache, key);
}.acc;
bench_evict_batch(cache: GlobalLruCache) -> int {
  (_, ev_keys, ev_bytes) = global_lru_shrink_to_cap(cache, 0, 0);
  ev_keys.len + ev_bytes
}
main() -> int { c = setup_cache(16); bench_lookup_o1(c, mk_key(8)) + bench_evict_batch(c) }
"#;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[global_cache_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn global_cache_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let linked = link_selfhost_entry("gcache_pmu", PMU_ENTRY_SRC)?;
    let unit = compile_source_with_mode(
        "gcache_pmu",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = |nm: &str| -> Result<FuncId, Box<dyn Error>> {
        jit.func_by_name(unit.interner.get(nm).ok_or("sym")?)
            .ok_or_else(|| "fn".into())
    };
    let (f_setup, f_key, f_lookup, f_evict) = (
        fid("setup_cache")?,
        fid("mk_key")?,
        fid("bench_lookup_o1")?,
        fid("bench_evict_batch")?,
    );

    let rep_o1 = check_scaling(
        "global_cache_lookup_o1_256_to_2048",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let (nw, hw) = (OwnedWord::int(n as i64), OwnedWord::int((n / 2) as i64));
            let cw = jit
                .call_func_owned(f_setup, &mut ctx, &[&nw])
                .expect("setup");
            let kw = jit.call_func_owned(f_key, &mut ctx, &[&hw]).expect("key");
            JitFixture {
                ctx: RefCell::new(ctx),
                words: vec![cw, kw],
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(f_lookup, &mut ctx, &[&fx.words[0], &fx.words[1]])
                .expect("lookup");
            assert!(ctx.heap.release(out).is_ok() && ctx.heap.unique_poison_trips() == 0);
        },
    )?;
    log_rep(&rep_o1);
    assert_eq!(rep_o1.metric, WorkMetric::RetiredInstructions);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_o1.work_ratio <= MAX_O1_RATIO,
        "O(1) ratio {:.2}x > {MAX_O1_RATIO}",
        rep_o1.work_ratio
    );

    let rep_evict = check_scaling_fresh(
        "global_cache_batch_evict_128_to_1024",
        128,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let nw = OwnedWord::int(n as i64);
            let cw = jit
                .call_func_owned(f_setup, &mut ctx, &[&nw])
                .expect("setup");
            JitFixture {
                ctx: RefCell::new(ctx),
                words: vec![cw],
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(f_evict, &mut ctx, &[&fx.words[0]])
                .expect("evict");
            assert!(ctx.heap.release(out).is_ok() && ctx.heap.unique_poison_trips() == 0);
        },
    )?;
    log_rep(&rep_evict);
    assert_eq!(rep_evict.metric, WorkMetric::RetiredInstructions);
    rep_evict.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_evict.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_evict.work_ratio <= HARD_LIMIT_RATIO);
    assert!(rep_evict.bytes_ratio.ok_or("bytes_ratio")? <= HARD_LIMIT_RATIO);
    eprintln!(
        "[global_cache_pmu] evict_work={:.2}x (pref<={PREFERRED_RATIO:.1}x)",
        rep_evict.work_ratio
    );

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
    assert!(
        rep_o1
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(rep_o1.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(
        rep_evict
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    assert!(rep_evict.work_ratio > MAX_O1_RATIO);
    Ok(())
}
