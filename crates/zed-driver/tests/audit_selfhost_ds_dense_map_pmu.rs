//! Full 1:1 Pure-Zed Selfhost Audit Suite for `zed/selfhost/ds/dense_map.zed`:
//! hygiene (`<= 500` LOC, `<= 110` cols, `CanonFmt`, strict ZedDoc, preserved exports),
//! 4-way `< 1 MB` stripped ELF parity (`ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`),
//! Rust `zed_ds::DenseMap` lockstep parity, Core-0 PMU `O(1)`/`O(n)` scaling, and negative controls.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell, error::Error, fs, path::Path, path::PathBuf, process::Command,
    sync::atomic::AtomicU64, sync::atomic::Ordering,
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
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, DocSiteConfig, DocWorkspace,
    MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, PackageConfig, SyntaxMode, build_aot,
    compile_source_with_mode, extract_doc_module_source, format_doc_issue, format_source_with_mode,
    kernel_to_word, link_workspace_to_source, load_workspace_from_file, verify_doc_workspace,
    verify_unit_differential, word_to_kernel,
};
use zed_ds::DenseMap;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const TARGET_REL: &str = "zed/selfhost/ds/dense_map.zed";
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const MAX_O1_RATIO: f64 = 1.5;
const PRESERVED_EXPORTS: &str = "DenseMap dense_map_new( dense_map_with_capacity( dense_map_len( \
    dense_map_is_empty( dense_map_clear( dense_map_insert( dense_map_get( dense_map_set_existing( \
    dense_map_contains_key( dense_map_remove( dense_map_get_or_insert_with( \
    dense_map_try_get_or_insert_with( dense_map_iter( dense_map_keys( dense_map_values( \
    dense_map_eq( DenseStrMap dense_str_map_new( dense_str_map_len( dense_str_map_insert( \
    dense_str_map_get( dense_str_map_remove(";

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_sh_dense_map_{tag}_{}_{seq}",
            std::process::id()
        ));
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
        assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);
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

fn compile_ds_entry(tag: &str, entry_src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    copy_zed_tree(&repo_root().join("zed/selfhost/ds"), &tmp.0.join("ds"))?;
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
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?)
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[dense_map_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?}",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_ratio
    );
}

const PARITY_ENTRY_SRC: &str = r#"import ds.dense_map as dm;
import ds.id.{int_to_str, u32_max};
check_int_core() -> bool {
  m0 = dm.dense_map_with_capacity(8);
  (m1, p1) = dm.dense_map_insert(m0, 3, 30); (m2, p2) = dm.dense_map_insert(m1, 0, 10);
  (m3, p3) = dm.dense_map_insert(m2, 3, 33); (m4, p4) = dm.dense_map_insert(m3, 5, 50);
  m5 = dm.dense_map_set_existing(m4, 3, 35) else #none -> m4;
  (m6, u6) = dm.dense_map_update_existing(m5, 0, (v: int) -> v + 5);
  (m7, r7) = dm.dense_map_remove(m6, 5); (m8, r8) = dm.dense_map_remove(m7, 5);
  (b1, pb1) = dm.dense_map_insert(dm.dense_map_new(), 0, 15);
  (b2, pb2) = dm.dense_map_insert(b1, 3, 35);
  (vp1, vp2, vp3, vp4) = (p1 else #none -> -1, p2 else #none -> -1, p3 else #none -> -1, p4 else #none -> -1);
  (vu6, vr7, vr8) = (u6 else #none -> -1, r7 else #none -> -1, r8 else #none -> -1);
  (_, _) = (pb1 else #none -> -1, pb2 else #none -> -1);
  dm.dense_map_is_empty(m0) && vp1 == -1 && vp2 == -1 && vp3 == 30 && vp4 == -1 && vu6 == 15
    && vr7 == 50 && vr8 == -1 && dm.dense_map_len(m8) == 2 && dm.dense_map_contains_key(m8, 3)
    && !dm.dense_map_contains_key(m8, 5) && dm.dense_map_eq(m8, b2) && dm.dense_map_is_empty(dm.dense_map_clear(m8))
}
check_int_sentinels_and_iter() -> bool {
  s = u32_max(); m0 = dm.dense_map_new();
  (m1, ps1) = dm.dense_map_insert(m0, -1, 9); (m2, ps2) = dm.dense_map_insert(m1, s, 9);
  (_, _) = (ps1 else #none -> -1, ps2 else #none -> -1);
  t_neg = match dm.dense_map_try_get_or_insert_with(m2, -1, () -> 1) { #capacityOverflow(w) -> w == "dense_map", _ -> false };
  t_max = match dm.dense_map_try_get_or_insert_with(m2, s, () -> 1) { #capacityOverflow(w) -> w == "dense_map", _ -> false };
  (m3, g3) = dm.dense_map_get_or_insert_with(m2, 2, () -> 20);
  (m4, g4) = dm.dense_map_get_or_insert_with(m3, 2, () -> 999);
  m5 = match dm.dense_map_try_get_or_insert_with(m4, 4, () -> 40) { #capacityOverflow(_) -> m4, #nodeOutOfBounds(_, _) -> m4, (next_m, _) -> next_m };
  m6 = dm.dense_map_iter_mut_map(m5, (k: int, v: int) -> v + k);
  (it, itr) = (dm.dense_map_iter(m6), dm.dense_map_iter_rev(m6));
  (ks, ksr) = (dm.dense_map_keys(m6), dm.dense_map_keys_rev(m6));
  (vs, vsr) = (dm.dense_map_values(m6), dm.dense_map_values_rev(m6));
  dm.dense_map_len(m2) == 0 && t_neg && t_max && g3 == 20 && g4 == 20 && it.len == 2
    && itr.len == 2 && (ks[0] else #outOfBounds -> -1) == 2 && (ksr[0] else #outOfBounds -> -1) == 4
    && (vs[0] else #outOfBounds -> -1) == 22 && (vsr[0] else #outOfBounds -> -1) == 44
    && dm.dense_map_debug(m6) == "{2: 22, 4: 44}" && dm.dense_map_debug(m0) == "{}"
}
check_str_full() -> bool {
  s = u32_max(); m0 = dm.dense_str_map_with_capacity(4);
  (m1, p1) = dm.dense_str_map_insert(m0, s, "bad");
  (m2, p2) = dm.dense_str_map_insert(m1, 1, "a"); (m3, p3) = dm.dense_str_map_insert(m2, 4, "b");
  m4 = dm.dense_str_map_set_existing(m3, 1, "aa") else #none -> m3;
  (m5, u5) = dm.dense_str_map_update_existing(m4, 4, (x: Utf8String) -> x ++ "!");
  (m6, g6) = dm.dense_str_map_get_or_insert_with(m5, 2, () -> "mid");
  t_max = match dm.dense_str_map_try_get_or_insert_with(m6, s, () -> "x") { #capacityOverflow(w) -> w == "dense_map", _ -> false };
  m7 = dm.dense_str_map_iter_mut_map(m6, (k: int, v: Utf8String) -> v ++ int_to_str(k));
  (m8, r8) = dm.dense_str_map_remove(m7, 4);
  (ref1, pr1) = dm.dense_str_map_insert(dm.dense_str_map_new(), 1, "aa1");
  (ref2, pr2) = dm.dense_str_map_insert(ref1, 2, "mid2");
  (_, _, vp3, vu5) = (p1 else #none -> "", p2 else #none -> "", p3 else #none -> "", u5 else #none -> "");
  (vr8, _, _, g1) = (r8 else #none -> "", pr1 else #none -> "", pr2 else #none -> "", dm.dense_str_map_get(m8, 1) else #none -> "");
  dm.dense_str_map_is_empty(m0) && dm.dense_str_map_len(m1) == 0 && vp3 == "" && vu5 == "b!"
    && g6 == "mid" && t_max && vr8 == "b!4" && dm.dense_str_map_contains_key(m8, 2)
    && !dm.dense_str_map_contains_key(m8, 4) && g1 == "aa1" && dm.dense_str_map_iter(m8).len == 2
    && dm.dense_str_map_iter_rev(m8).len == 2 && dm.dense_str_map_keys(m8).len == 2
    && dm.dense_str_map_values(m8).len == 2 && dm.dense_str_map_eq(m8, ref2)
    && dm.dense_str_map_is_empty(dm.dense_str_map_clear(m8))
}
probe_lockstep(n: int) -> Utf8String {
  built = loop i { initial .m = dm.dense_map_new(); while i < n; (m2, p) = dm.dense_map_insert(m, (((i * 3) mod (n + 7)) else #divByZero -> 0), i * 11 - 5); _ = p else #none -> 0; m' = m2; }.m;
  pruned = loop i { initial .m = built; while i < n; if (i mod 4) == 0 { (m2, p) = dm.dense_map_remove(m, i); _ = p else #none -> 0; m' = m2; }; }.m;
  filled = loop i { initial .m = pruned; while i < 8; (m2, _) = dm.dense_map_get_or_insert_with(m, i * 2, () -> 1000 + i); m' = m2; }.m;
  mutated = dm.dense_map_iter_mut_map(filled, (k: int, v: int) -> v + (k mod 7));
  (fwd, rev) = (dm.dense_map_iter(mutated), dm.dense_map_iter_rev(mutated));
  fsum = loop i { initial .acc = 0; while i < fwd.len; (pk, pv) = fwd[i]; acc' = acc + pk * 3 + pv; }.acc;
  rsum = loop i { initial .acc = 0; while i < rev.len; (pk, pv) = rev[i]; acc' = acc + pk * 5 + pv; }.acc;
  int_to_str(dm.dense_map_len(mutated)) ++ "|" ++ int_to_str(dm.dense_map_keys(mutated).len)
    ++ "|" ++ int_to_str(dm.dense_map_values(mutated).len) ++ "|" ++ int_to_str(fsum)
    ++ "|" ++ int_to_str(rsum) ++ "|" ++ dm.dense_map_debug(mutated)
}
main() -> int = (if check_int_core() then 1 else 0) + (if check_int_sentinels_and_iter() then 2 else 0)
  + (if check_str_full() then 4 else 0) + (if probe_lockstep(16).byte_len > 10 then 8 else 0);
"#;

const PMU_ENTRY_SRC: &str = r#"import ds.dense_map as dm;
setup_table(n: int) -> dm.DenseMap = loop i {
  initial .m = dm.dense_map_new(); while i < n;
  (m2, _) = dm.dense_map_insert(m, i, i * 7 + 3); m' = m2;
}.m;
bench_lookup_o1(m: dm.DenseMap, n: int) -> int = loop i {
  initial .acc = 0; while i < 2048; k = ((i * 131) mod n) else #divByZero -> 0;
  hit = if dm.dense_map_contains_key(m, k) then 1 else 0;
  acc' = acc + hit + (dm.dense_map_get(m, k) else #none -> 0);
}.acc;
bench_insert_o1(m: dm.DenseMap, n: int) -> int = loop i {
  initial .cur = m; initial .acc = 0; while i < 8192; k = ((i * 131) mod n) else #divByZero -> 0;
  (next, prev) = dm.dense_map_insert(cur, k, i);
  cur' = next; acc' = acc + (prev else #none -> 0);
}.acc;
bench_build_on(n: int) -> int {
  m = setup_table(n);
  trimmed = loop i { initial .cur = m; while i < n; if (i mod 4) == 0 { (next, _) = dm.dense_map_remove(cur, i); cur' = next; }; }.cur;
  dm.dense_map_len(trimmed) + dm.dense_map_iter(trimmed).len
}
main() -> int { t = setup_table(16); bench_lookup_o1(t, 16) + bench_insert_o1(t, 16) + bench_build_on(16) }
"#;

#[test]
fn dense_map_hygiene_canon_fmt_and_strict_zeddoc() -> TestRes {
    let src = fs::read_to_string(repo_root().join(TARGET_REL))?;
    assert!(src.lines().count() <= 500, "{TARGET_REL} exceeds 500 LOC");
    for (idx, line) in src.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{TARGET_REL}:{} > 110",
            idx + 1
        );
        assert!(
            !line.contains(".filter("),
            "{TARGET_REL}:{} .filter(",
            idx + 1
        );
        assert!(!line.to_ascii_lowercase().contains(concat!("zed", "lang")));
        assert!(
            !line.contains(concat!("/", "home", "/")),
            "{TARGET_REL}:{} host path",
            idx + 1
        );
    }
    for sym in PRESERVED_EXPORTS.split_whitespace() {
        assert!(src.contains(sym), "missing preserved export `{sym}`");
    }
    let fmt = format_source_with_mode(TARGET_REL, &src, SyntaxMode::DotAssign)?;
    assert_eq!(fmt.formatted, src);
    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..DocSiteConfig::default()
    };
    let m = extract_doc_module_source("selfhost", "ds.dense_map", TARGET_REL, &src, doc_cfg)?;
    let errs: Vec<_> =
        verify_doc_workspace(&DocWorkspace::from_modules(vec![m]), SyntaxMode::DotAssign)?
            .errors
            .iter()
            .map(format_doc_issue)
            .collect();
    assert!(
        errs.is_empty(),
        "strict ZedDoc errors:\n{}",
        errs.join("\n")
    );
    Ok(())
}

#[test]
fn dense_map_4way_parity_and_stripped_elf() -> TestRes {
    let mut unit = compile_ds_entry("dense_map_4way", PARITY_ENTRY_SRC)?;
    let rep = verify_unit_differential("dense_map_4way", &mut unit, &OracleConfig::default())?;
    for o in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(o, "int:15");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let jit = compile_jit(&unit)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_int(), Some(15));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf = std::env::temp_dir().join(format!(
        "zed_dense_map_audit_{}_{seq}.elf",
        std::process::id()
    ));
    let mut cfg = BuildConfig::new(&elf);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:15");
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn dense_map_lockstep_rust_vs_selfhost() -> TestRes {
    let unit = compile_ds_entry("dense_map_lockstep", PARITY_ENTRY_SRC)?;
    let jit = compile_jit(&unit)?;
    let fid = jit
        .func_by_name(unit.interner.get("probe_lockstep").ok_or("sym")?)
        .ok_or("missing probe_lockstep")?;
    for n in [16_i64, 64, 128] {
        let mut rmap: DenseMap<u32, i64> = DenseMap::new();
        for i in 0..n {
            rmap.insert(((i * 3) % (n + 7)) as u32, i * 11 - 5);
        }
        for i in (0..n).step_by(4) {
            rmap.remove(i as u32);
        }
        for i in 0..8_i64 {
            rmap.get_or_insert_with((i * 2) as u32, || 1000 + i);
        }
        for (k, v) in rmap.iter_mut() {
            *v += i64::from(k % 7);
        }
        let fsum: i64 = rmap.iter().map(|(k, &v)| i64::from(k) * 3 + v).sum();
        let rsum: i64 = rmap.iter().rev().map(|(k, &v)| i64::from(k) * 5 + v).sum();
        let rust_fp = format!(
            "{}|{}|{}|{fsum}|{rsum}|{rmap:?}",
            rmap.len(),
            rmap.keys().count(),
            rmap.values().count()
        );
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = kernel_to_word(&mut ctx, &Value::Int(Int::from(n)))?;
        let out = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out)?;
        ctx.heap.release(arg)?;
        assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);
        match val {
            Value::Str(ref zed_fp) => assert_eq!(zed_fp, &rust_fp, "lockstep drift at n={n}"),
            other => return Err(format!("expected Str, got {other:?}").into()),
        }
    }
    Ok(())
}

#[test]
fn dense_map_pmu_o1_lookup_insert_on_build_and_negative_controls() -> TestRes {
    let unit = compile_ds_entry("dense_map_pmu", PMU_ENTRY_SRC)?;
    let jit = compile_jit(&unit)?;
    let fid = |nm: &str| -> Result<FuncId, Box<dyn Error>> {
        jit.func_by_name(unit.interner.get(nm).ok_or("sym")?)
            .ok_or_else(|| format!("missing `{nm}`").into())
    };
    let (f_setup, f_lookup, f_insert, f_build) = (
        fid("setup_table")?,
        fid("bench_lookup_o1")?,
        fid("bench_insert_o1")?,
        fid("bench_build_on")?,
    );
    let make_table = |n: usize| {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let nw = OwnedWord::int(n as i64);
        let res = jit.call_func_owned(f_setup, &mut ctx, &[&nw]);
        assert!(res.is_ok(), "setup failed: {res:?}");
        let mw = res.unwrap_or_else(|_| OwnedWord::int(0));
        JitFixture {
            ctx: RefCell::new(ctx),
            words: vec![mw, nw],
        }
    };
    let call_two = |f: FuncId, fx: &JitFixture| {
        let mut ctx = fx.ctx.borrow_mut();
        let res = jit.call_func_owned(f, &mut ctx, &[&fx.words[0], &fx.words[1]]);
        assert!(res.is_ok(), "call failed: {res:?}");
        let out = res.unwrap_or_else(|_| OwnedWord::int(0));
        let v = out.as_int().unwrap_or(0);
        assert!(ctx.heap.release(out).is_ok() && ctx.heap.unique_poison_trips() == 0);
        black_box(v);
    };

    let rep_lookup = check_scaling(
        "dense_map_lookup_o1_256_to_2048",
        256,
        5,
        make_table,
        |fx| call_two(f_lookup, fx),
    )?;
    log_rep(&rep_lookup);
    assert_eq!(rep_lookup.metric, WorkMetric::RetiredInstructions);
    rep_lookup.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep_lookup.work_ratio <= MAX_O1_RATIO);

    let rep_insert = check_scaling_fresh(
        "dense_map_insert_o1_128_to_1024",
        128,
        5,
        make_table,
        |fx| call_two(f_insert, &fx),
    )?;
    log_rep(&rep_insert);
    assert_eq!(rep_insert.metric, WorkMetric::RetiredInstructions);
    rep_insert.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_insert.work_ratio <= MAX_O1_RATIO);

    let rep_build = check_scaling_fresh(
        "dense_map_build_on_256_to_2048",
        256,
        5,
        |n| JitFixture {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            words: vec![OwnedWord::int(n as i64)],
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let res = jit.call_func_owned(f_build, &mut ctx, &[&fx.words[0]]);
            assert!(res.is_ok(), "build failed: {res:?}");
            let out = res.unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects() + ctx.heap.unique_poison_trips(), 0);
            black_box(v);
        },
    )?;
    log_rep(&rep_build);
    assert_eq!(rep_build.metric, WorkMetric::RetiredInstructions);
    rep_build.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_build.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_build.work_ratio <= PREFERRED_RATIO || rep_build.work_ratio < HARD_LIMIT_RATIO);

    let neg_alloc = check_scaling(
        "dense_map_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_quad = check_scaling(
        "dense_map_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(rep_build.work_ratio > MAX_O1_RATIO);
    Ok(())
}
