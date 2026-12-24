//! Idiomatic zero-magic, strict ZedDoc, 4-way `< 1 MB` stripped AOT ELF parity,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling audit for the 49 core heap/slab/vec/map
//! modules in `zed/selfhost/rt/`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_source_with_mode, format_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const TARGET_RT_CORE_STEMS: &str = "\
bytes cpu_features flat_slab flat_vec flat_vec_prealloc heap heap_atomic heap_coll \
heap_pam_seq heap_pam_seq_core heap_raw heap_shared_view heap_tags heap_unique_drop iter_drop iter_drop_raw \
limits_parse map_fast objects owned owned_core owned_inspect owned_inspect_tests pair_slab \
pmap pmap_balance pmap_join pmap_node pmap_ops pmap_query pmap_remove pmap_split pset \
pvec pvec_node pvec_pack pvec_pop pvec_push pvec_set range rc_fast region_arena \
word word_atoms word_cmp word_cmp_key word_cmp_leaf word_f64 word_small";

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let target = dst.join(p.file_name().ok_or("no name")?);
        if p.is_dir() {
            copy_tree(&p, &target)?;
        } else {
            fs::copy(&p, &target)?;
        }
    }
    Ok(())
}

fn link_rt_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_rt_{tag}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let tmp = TempDirGuard(fs::canonicalize(&dir)?);
    let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
        options = \"bootstrap, deterministic\";\n";
    fs::write(tmp.0.join("zed.manifest"), manifest)?;
    let selfhost = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("zed/selfhost");
    for dir in ["num", "rt", "span"] {
        copy_tree(&selfhost.join(dir), &tmp.0.join(dir))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn check_hygiene_src(rel: &str, src: &str) -> TestRes {
    assert!(!src.is_empty(), "ZERO_BYTE: {rel}");
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {rel} ({})", lines.len());
    let (mut in_fn, mut depth): (Option<(&str, usize)>, i32) = (None, 0);
    for (i, &line) in lines.iter().enumerate() {
        let (ln, cols) = (i + 1, line.chars().count());
        assert!(cols <= 110, "OVER_110: {rel}:{ln} ({cols})");
        assert!(!line.contains(".filter("), "STALE_FILTER: {rel}:{ln}");
        assert!(!line.contains("->?"), "STALE_ARROW_Q: {rel}:{ln}");
        assert!(
            !line.contains(concat!("/", "home/")),
            "HOME_PATH: {rel}:{ln}"
        );
        let s = line.trim();
        let delta = s.matches('{').count() as i32 - s.matches('}').count() as i32;
        if let Some((fname, start)) = in_fn {
            depth += delta;
            if depth <= 0 {
                assert!(ln - start < 80, "OVER_80_FN: {rel}:{start} `{fname}`");
                in_fn = None;
            }
        } else if !s.starts_with("//") && !s.starts_with("import ") && delta > 0 {
            let head = s.strip_prefix("local ").unwrap_or(s);
            if let Some((nm, _)) = head.split_once('(')
                && !nm.is_empty()
                && nm.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                in_fn = Some((nm, ln));
                depth = delta;
            }
        }
    }
    let fmt = format_source_with_mode(rel, src, SyntaxMode::DotAssign)?;
    assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    Ok(())
}

fn compile_jit(
    label: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{label}: {:?}",
        unit.diagnostics
    );
    let res = unit.residual().ok_or("missing residual")?;
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = unit.interner.get(nm).ok_or_else(|| format!("no `{nm}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("no residual `{nm}`"))?;
        fids.push(fid);
    }
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok((
        JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?,
        fids,
    ))
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn assert_pmu(
    rep: &ScalingReport,
    w: WorkExpectation,
    b: BytesExpectation,
    mw: f64,
    mb: f64,
) -> TestRes {
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(w)?;
    rep.assert_bytes(b)?;
    assert!(
        rep.work_ratio <= mw && rep.bytes_ratio.is_none_or(|r| r <= mb),
        "{rep:?}"
    );
    Ok(())
}

#[test]
fn test_01_hygiene_canonfmt_and_strict_zeddoc_49_files() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        strict_links: true,
        ..Default::default()
    };
    let stems: Vec<&str> = TARGET_RT_CORE_STEMS.split_whitespace().collect();
    assert_eq!(stems.len(), 49);
    let mut modules = Vec::with_capacity(stems.len());
    for stem in stems {
        let rel = format!("zed/selfhost/rt/{stem}.zed");
        let src = fs::read_to_string(root.join(&rel))?;
        check_hygiene_src(&rel, &src)?;
        modules.push(extract_doc_module_source("rt", stem, &rel, &src, cfg)?);
    }
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(modules), SyntaxMode::DotAssign)?;
    let errs: Vec<_> = rep.errors.iter().map(format_doc_issue).collect();
    assert!(
        errs.is_empty(),
        "strict ZedDoc ({}):\n{}",
        errs.len(),
        errs.join("\n")
    );
    Ok(())
}

#[test]
fn test_02_four_way_stripped_elf_parity_rt_core() -> TestRes {
    let entry = r#"
import rt.flat_vec.{heap_alloc_flat_i64, heap_flat_get, heap_flat_push, heap_flat_set};
import rt.heap.{heap_new};
import rt.map_fast.{flat_map_empty, flat_map_get, flat_map_insert, flat_map_remove};
import rt.pair_slab.{pair_slab_alloc, pair_slab_dec_rc, pair_slab_new};
import rt.word.{word_as_int, word_int, word_unit};
import rt.word_atoms.{cmp_int};

main() -> int {
  h0 = heap_new();
  (h1, fv0) = match heap_alloc_flat_i64(h0, [10, 20], 4) { #rtErr(_) -> (h0, word_unit()), p -> p };
  (h2, fv1) = match heap_flat_push(h1, fv0, word_int(30)) { #rtErr(_) -> (h1, word_unit()), p -> p };
  (h3, fv2) = match heap_flat_set(h2, fv1, 1, word_int(99)) { #rtErr(_) -> (h2, word_unit()), p -> p };
  v1 = match heap_flat_get(h3, fv2, 1) { #rtErr(_) -> word_int(-1), w -> w };
  v2 = match heap_flat_get(h3, fv2, 2) { #rtErr(_) -> word_int(-1), w -> w };
  ma = flat_map_insert(flat_map_empty(), word_int(7), word_int(70));
  m0 = flat_map_insert(ma, word_int(8), word_int(80));
  m1 = flat_map_remove(m0, word_int(7));
  mv = match flat_map_get(m1, word_int(8)) { #none -> word_int(-1), w -> w };
  ps0 = pair_slab_new();
  (ps1, p1) = pair_slab_alloc(ps0, 0, 0);
  ps2 = pair_slab_dec_rc(ps1, p1);
  ord_ok = match cmp_int(10, 20) { #lt -> 1, _ -> 0 };
  (word_as_int(v1) else #none -> 0) + (word_as_int(v2) else #none -> 0)
    + (word_as_int(mv) else #none -> 0) + ps2.live_nodes + ord_ok
}
"#;
    let name = "idiom_rt_core_4way";
    let src = link_rt_entry("4way", entry)?;
    let rep =
        verify_differential_with_mode(name, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, "int:210");
    }
    let unit =
        compile_source_with_mode(name, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_path = std::env::temp_dir().join(format!("zed_rt_{}_{seq}.elf", std::process::id()));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.debug_bytes == 0
            && extract_elf_rpaths(&bytes) == Ok(Vec::new())
            && inspect_elf64(&bytes)?.text_bytes > 0
    );
    Ok(())
}

const PMU_ENTRY: &str = r#"
import rt.flat_slab.{flat_slab_new, flat_slab_pop_recycled, flat_slab_try_recycle};
import rt.flat_vec.{heap_alloc_flat_i64, heap_flat_get, heap_flat_push, heap_flat_set};
import rt.heap.{heap_new};
import rt.heap_raw.{heap_ptr_of};
import rt.heap_tags.{obj_tag_flat_i64};
import rt.iter_drop_raw.{intrusive_queue_new};
import rt.map_fast.{FlatMapTable, flat_map_empty, flat_map_get, flat_map_insert, flat_map_remove};
import rt.word.{word_as_int, word_int, word_unit};
import rt.word_cmp.{heap_cmp_words};

bench_flat_vec_push_set(n: int) -> int {
  h0 = heap_new();
  (h1, fv0) = match heap_alloc_flat_i64(h0, [], 8) { #rtErr(_) -> (h0, word_unit()), p -> p };
  st = loop i {
    initial .h = h1; initial .v = fv0; while i < n;
    (nh, nv) = match heap_flat_push(h, v, word_int(i)) { #rtErr(_) -> (h, v), p -> p };
    (nh2, nv2) = match heap_flat_set(nh, nv, i, word_int(i * 3)) { #rtErr(_) -> (nh, nv), p -> p };
    h' = nh2; v' = nv2;
  };
  match heap_flat_get(st.h, st.v, n - 1) { #rtErr(_) -> -1, w -> word_as_int(w) else #none -> -1 }
}
bench_flat_map_linear(n: int) -> int {
  m = loop i {
    initial .t = flat_map_empty(); while i < n;
    t' = flat_map_insert(t, word_int(i), word_int(i + 1));
  }.t;
  loop i { initial .t = m; while i < n / 2; t' = flat_map_remove(t, word_int(i * 2)); }.t.len
}
bench_flat_map_build(n: int) -> FlatMapTable = loop i {
  initial .t = flat_map_empty(); while i < n;
  t' = flat_map_insert(t, word_int(i), word_int(i * 5));
}.t;
bench_flat_map_get_o1(t: FlatMapTable, key: int) -> int = match flat_map_get(t, word_int(key)) {
  #none -> -1, w -> word_as_int(w) else #none -> -1,
};
bench_flat_slab_cycle(n: int) -> int {
  loop i {
    initial .h = heap_new(); initial .sl = flat_slab_new();
    initial .q = intrusive_queue_new(); initial .ok = 0;
    while i < n;
    (h1, w) = match heap_alloc_flat_i64(h, [i, i + 1], 4) { #rtErr(_) -> (h, word_unit()), p -> p };
    addr = match heap_ptr_of(w) { #rtErr(_) -> 0, a -> a };
    (h2, sl1, rec) = flat_slab_try_recycle(h1, sl, addr, obj_tag_flat_i64(), 56);
    (pa, sl2, q2) = flat_slab_pop_recycled(h2, sl1, obj_tag_flat_i64(), 4, q);
    h' = h2; sl' = sl2; q' = q2; ok' = ok + (if rec && pa == addr then 1 else 0);
  }.ok
}
bench_word_ord_linear(n: int) -> int {
  h0 = heap_new();
  loop i {
    initial .acc = 0; while i < n;
    acc' = acc + (match heap_cmp_words(h0, word_int(i), word_int(i + 1)) { #lt -> 1, _ -> 0 });
  }.acc
}
main() -> int = 0;
"#;

#[test]
fn test_03_pmu_scaling_flatvec_flatmap_flatslab_word_ord() -> TestRes {
    let src = link_rt_entry("pmu", PMU_ENTRY)?;
    let fns = [
        "bench_flat_vec_push_set",
        "bench_flat_map_linear",
        "bench_flat_slab_cycle",
        "bench_word_ord_linear",
        "bench_flat_map_build",
        "bench_flat_map_get_o1",
    ];
    let (jit, fids) = compile_jit("idiom_rt_core_pmu", &src, &fns)?;
    let (ma, ez) = (BytesExpectation::MustAllocate, BytesExpectation::ExpectZero);
    let linear = [
        ("rt_core_flat_vec_push_set", fids[0], 64usize, ma),
        ("rt_core_flat_map_linear", fids[1], 64usize, ma),
        ("rt_core_flat_slab_cycle", fids[2], 64usize, ma),
        ("rt_core_word_ord_linear", fids[3], 128usize, ez),
    ];
    for (label, fid, n_small, bexp) in linear {
        let cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
        let rep = check_scaling(
            label,
            n_small,
            3,
            |n| OwnedWord::int(n as i64),
            |a| call_and_release(&jit, fid, &mut cell.borrow_mut(), &[a]),
        )?;
        let ctx = cell.into_inner();
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
        assert_pmu(
            &rep,
            WorkExpectation::Linear { min_ratio: 4.0 },
            bexp,
            LINEAR_CAP,
            LINEAR_CAP,
        )?;
    }
    let st = RefCell::new((RtContext::new(DEFAULT_STACK_LIMIT), Vec::<OwnedWord>::new()));
    let rep_o1 = check_scaling(
        "rt_core_flat_map_get_o1",
        64,
        3,
        |n| {
            let mut s = st.borrow_mut();
            let na = OwnedWord::int(n as i64);
            let t = jit
                .call_func_owned(fids[4], &mut s.0, &[&na])
                .unwrap_or_else(|e| unreachable!("{e:?}"));
            let idx = s.1.len();
            s.1.push(t);
            (idx, OwnedWord::int((n / 2) as i64))
        },
        |&(idx, ref k)| {
            let mut s = st.borrow_mut();
            let (ctx, held) = &mut *s;
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&jit, fids[5], ctx, &[&held[idx], k]);
            }
            black_box(acc)
        },
    )?;
    let (mut ctx, held) = st.into_inner();
    assert!(held.into_iter().all(|item| ctx.heap.release(item).is_ok()));
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_pmu(
        &rep_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        ez,
        1.5,
        1.5,
    )
}

#[test]
fn test_04_fail_closed_negative_controls() -> TestRes {
    let q = check_scaling(
        "neg_q",
        100,
        3,
        |n| n,
        |&n| {
            (0..n as u64).fold(0u64, |a, i| {
                (0..n as u64).fold(a, |b, j| b.wrapping_add(black_box(i ^ j)))
            })
        },
    );
    assert!(matches!(q, Err(BenchError::WorkLimitExceeded { .. })));
    let al = check_scaling(
        "neg_a",
        512,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len() as u64),
    )?;
    assert!(matches!(
        al.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let z = check_scaling(
        "neg_z",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        z.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        strict_links: true,
        ..Default::default()
    };
    let dm = extract_doc_module_source(
        "rt",
        "neg",
        "neg.zed",
        "/// Broken [NoSuchSym].\nfoo() -> int = 1;\n",
        cfg,
    )?;
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(vec![dm]), SyntaxMode::DotAssign)?;
    assert!(
        !rep.errors.is_empty(),
        "strict ZedDoc must reject unresolved link"
    );
    Ok(())
}
