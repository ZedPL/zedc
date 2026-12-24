//! Idiomatic zero-magic audit for scoped `zed/selfhost/rt/` PAM/Rope/DBSP/ZSet/PatchSeq/Memo files:
//! hygiene (`OVER_500 = 0`, `<= 110` cols, `<= 80` LOC/prod fn, zero `.filter(`, zero RC=2 `.set`
//! fallbacks), `CanonFmt(DotAssign)` zero drift, strict ZedDoc, `< 1 MB` 4-way stripped ELF parity
//! (`ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`), Core-0 PMU `1x -> 8x` scaling (`PAM` split/join,
//! `Rope` concat/slice, `ZSet`/`DBSP` diff), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    format_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn collect_scoped_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let rt = repo_root().join("zed/selfhost/rt");
    let mut out = Vec::new();
    let root_prefixes = [
        "pam",
        "rope",
        "dbsp",
        "reactive_dag",
        "zset",
        "interval_set",
        "keypath_",
    ];
    for ent in fs::read_dir(&rt)? {
        let p = ent?.path();
        if !p.is_file() || p.extension().and_then(|e| e.to_str()) != Some("zed") {
            continue;
        }
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name == "memo.zed" || root_prefixes.iter().any(|pfx| name.starts_with(pfx)) {
            out.push(p);
        }
    }
    let subdirs = ["pam_join", "reactive_dbsp_full", "patch_seq", "memo"];
    for sub in subdirs {
        let mut stack = vec![rt.join(sub)];
        while let Some(dir) = stack.pop() {
            for ent in fs::read_dir(&dir)? {
                let p = ent?.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
                    out.push(p);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn check_prod_fn_loc(rel: &str, lines: &[&str]) -> TestRes {
    let fname = Path::new(rel)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("");
    if fname.starts_with("tests_") || fname.starts_with("parity_") || fname.starts_with("bench_") {
        return Ok(());
    }
    let mut fn_start: Option<(usize, &str)> = None;
    let mut depth: i32 = 0;
    for (idx, &line) in lines.iter().enumerate() {
        let t = line.trim_start();
        if depth == 0
            && (t.starts_with("fn ")
                || t.starts_with("pub fn ")
                || t.starts_with("local ")
                || (!t.starts_with("//")
                    && !t.starts_with("import ")
                    && !t.starts_with("struct ")
                    && !t.starts_with("type ")
                    && t.contains('(')
                    && t.contains("->")))
            && let Some(name) = t.split('(').next().map(str::trim)
            && !name.starts_with("test_")
            && line.contains('{')
        {
            fn_start = Some((idx + 1, name));
        }
        if fn_start.is_some() {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                if let Some((start, name)) = fn_start.take() {
                    let len = (idx + 1) - start + 1;
                    assert!(
                        len <= 80,
                        "{rel}:{start} `{name}` exceeds 80 LOC ({len} LOC)"
                    );
                }
                depth = 0;
            }
        }
    }
    Ok(())
}

fn copy_zed(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let p = ent?.path();
        let d = dst.join(p.file_name().ok_or("name")?);
        if p.is_dir() {
            copy_zed(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn load_rt_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed_rt_id_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let sh = repo_root().join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), dir.join("zed.manifest"))?;
    for sub in ["rt", "span", "hash", "num", "ds", "intern"] {
        copy_zed(&sh.join(sub), &dir.join(sub))?;
    }
    let entry = dir.join("_entry.zed");
    fs::write(&entry, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg())?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(&repo_root().join(rel_from_repo), &dot_pkg())?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fid: FuncId,
}

impl CompiledMod {
    fn compile_source(label: &str, src: &str, nm: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing `{nm}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing residual func `{nm}`"))?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fid })
    }
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_src(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn check_linear_int_kernel(label: &str, cm: &CompiledMod, n_small: usize) -> TestRes {
    let rep = check_scaling_fresh(
        label,
        n_small,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&cm.jit, cm.fid, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label}: work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn audit_01_hygiene_canon_fmt_and_strict_zeddoc() -> TestRes {
    let root = repo_root();
    let files = collect_scoped_zed_files()?;
    assert_eq!(
        files.len(),
        130,
        "expected 130 scoped .zed files in zed/selfhost/rt/"
    );
    for path in &files {
        let rel = path.strip_prefix(&root)?.to_string_lossy();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500: {rel} has {} LOC",
            lines.len()
        );
        assert!(
            lines.iter().take(5).any(|l| l.starts_with("//!")),
            "MISSING_MODULE_DOC: {rel}"
        );
        assert!(!src.contains(".filter("), "BANNED_FILTER: {rel}");
        assert!(!src.contains("/home/"), "HOME_PATH: {rel}");
        assert!(!src.contains("Co-Authored-By:"), "CO_AUTHORED_BY: {rel}");
        for (i, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "OVER_110: {rel}:{} ({} cols)",
                i + 1,
                line.chars().count()
            );
            if line.contains(".set(")
                && let Some((_, rhs)) = line.rsplit_once(") else #outOfBounds ->")
            {
                let fallback = rhs
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim_end_matches([';', ')', '}', ',']);
                assert_eq!(fallback, "[]", "RC2_COW_FALLBACK: {rel}:{}", i + 1);
            }
        }
        check_prod_fn_loc(&rel, &lines)?;
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    }
    Ok(())
}

#[test]
fn audit_02_four_way_stripped_elf_parity() -> TestRes {
    // 1. PAM union + split/join 4-way < 1 MB stripped ELF parity
    let pam_src = load_linked_file("zed/selfhost/rt/pam_join/bench_pam_union.zed")?;
    run_4way_src("idiom_rt_pam_union_4way", &pam_src, "int:32")?;

    // 2. Rope alloc + concat + byte slice 4-way < 1 MB stripped ELF parity
    let rope_src = load_rt_entry(
        "rope_4way",
        "import rt.heap.{heap_new};\nimport rt.rope.{heap_alloc_rope_bytes_unchecked, heap_rope_byte_len, heap_rope_concat};\nimport rt.rope_split.{heap_rope_slice_bytes};\n\
main() -> int { h0 = heap_new(); bs = [65, 66, 67, 68, 69, 70, 71, 72]; \
match heap_alloc_rope_bytes_unchecked(h0, bs) { (h1, w1) -> match heap_alloc_rope_bytes_unchecked(h1, bs) \
{ (h2, w2) -> match heap_rope_concat(h2, w1, w2) { (h3, cat) -> match heap_rope_slice_bytes(h3, cat, 4, 12) \
{ (h4, sl) -> match heap_rope_byte_len(h4, sl) { (n is int) -> n, _ -> -4 }, _ -> -3 }, _ -> -2 }, _ -> -1 }, _ -> -9 } }\n",
    )?;
    run_4way_src("idiom_rt_rope_concat_slice_4way", &rope_src, "int:8")?;

    // 3. ZSet / DBSP zdiff_step 4-way < 1 MB stripped ELF parity
    let dbsp_src = load_rt_entry(
        "dbsp_4way",
        "import rt.reactive_dbsp_full.dbsp_delay.{zdiff_new, zdiff_step};\nimport rt.reactive_dbsp_full.zset_core.{ZBatch, ZEntry, zbatch_empty, zbatch_from_unsorted};\n\
main() -> int {\n\
  b1 = match zbatch_from_unsorted([ZEntry(key: 1, val: 10, weight: 2), ZEntry(key: 2, val: 20, weight: 1)]) { (b is ZBatch) -> b, _ -> zbatch_empty() };\n\
  b2 = match zbatch_from_unsorted([ZEntry(key: 1, val: 10, weight: 5), ZEntry(key: 3, val: 30, weight: 1)]) { (b is ZBatch) -> b, _ -> zbatch_empty() };\n\
  match zdiff_step(zdiff_new(), b1) { (d1, _first) -> match zdiff_step(d1, b2) { (_d2, delta) -> delta.entries.len, _ -> -2 }, _ -> -1 }\n}\n",
    )?;
    run_4way_src("idiom_rt_zset_dbsp_diff_4way", &dbsp_src, "int:3")?;

    // 4. PatchSeq package smoke 4-way < 1 MB stripped ELF parity
    let ps_base = load_linked_file("zed/selfhost/rt/patch_seq/mod.zed")?;
    let ps_src =
        format!("{ps_base}\nmain() -> int = if patch_seq_package_smoke() then 1 else 0;\n");
    run_4way_src("idiom_rt_patch_seq_smoke_4way", &ps_src, "int:1")
}

#[test]
fn audit_03_pmu_scaling_pam_rope_zset_dbsp() -> TestRes {
    // 1. PAM split/join + union O(n log n) MustAllocate (16 -> 128)
    let pam_src = load_linked_file("zed/selfhost/rt/pam_join/bench_pam_union.zed")?;
    let pam_mod = CompiledMod::compile_source("pam_union_pmu", &pam_src, "bench_pam_union")?;
    check_linear_int_kernel("idiom_rt_pam_union_16_to_128", &pam_mod, 16)?;

    // 2. Rope concat + slice O(n) MustAllocate (4096 -> 32768)
    let rope_bench = load_rt_entry(
        "rope_pmu",
        "import rt.heap.{heap_new};\nimport rt.rope.{heap_alloc_rope_bytes_unchecked, heap_rope_byte_len, heap_rope_concat};\nimport rt.rope_split.{heap_rope_slice_bytes};\n\
bench_rope_concat_slice(n: int) -> int {\n\
  bs = loop i { initial .out: [int] = []; while i < n; out' = out.push(65 + (i mod 26)); }.out;\n\
  match heap_alloc_rope_bytes_unchecked(heap_new(), bs) {\n\
    (h1, w1) -> match heap_alloc_rope_bytes_unchecked(h1, bs) {\n\
      (h2, w2) -> match heap_rope_concat(h2, w1, w2) {\n\
        (h3, cat) -> match heap_rope_slice_bytes(h3, cat, n div 2, n + (n div 2)) {\n\
          (h4, sl) -> match heap_rope_byte_len(h4, sl) { (k is int) -> k, _ -> -4 }, _ -> -3 }, _ -> -2 }, _ -> -1 }, _ -> -9 }\n}\nmain() -> int = bench_rope_concat_slice(8);\n",
    )?;
    let rope_mod = CompiledMod::compile_source(
        "rope_concat_slice_pmu",
        &rope_bench,
        "bench_rope_concat_slice",
    )?;
    check_linear_int_kernel("idiom_rt_rope_concat_slice_4096_to_32768", &rope_mod, 4096)?;

    // 3. ZSet / DBSP diff O(n) MustAllocate (64 -> 512)
    let dbsp_bench = load_rt_entry(
        "dbsp_pmu",
        "import rt.reactive_dbsp_full.dbsp_delay.{zdiff_new, zdiff_step};\nimport rt.reactive_dbsp_full.zset_core.{ZBatch, ZEntry, zbatch_empty, zbatch_from_canonical};\n\
bench_zset_dbsp_diff(n: int) -> int {\n\
  e1 = loop i { initial .out: [ZEntry] = []; while i < n; out' = out.push(ZEntry(key: i, val: i, weight: 1)); }.out;\n\
  e2 = loop i { initial .out: [ZEntry] = []; while i < n; out' = out.push(ZEntry(key: i, val: i, weight: 2)); }.out;\n\
  b1 = match zbatch_from_canonical(e1) { (b is ZBatch) -> b, _ -> zbatch_empty() };\n\
  b2 = match zbatch_from_canonical(e2) { (b is ZBatch) -> b, _ -> zbatch_empty() };\n\
  match zdiff_step(zdiff_new(), b1) { (d1, _) -> match zdiff_step(d1, b2) { (_, delta) -> delta.entries.len, _ -> -2 }, _ -> -1 }\n}\nmain() -> int = bench_zset_dbsp_diff(8);\n",
    )?;
    let dbsp_mod =
        CompiledMod::compile_source("zset_dbsp_diff_pmu", &dbsp_bench, "bench_zset_dbsp_diff")?;
    check_linear_int_kernel("idiom_rt_zset_dbsp_diff_64_to_512", &dbsp_mod, 64)?;

    // 4. O(1) ExpectZero probe: memo_hasher canonical_f64_key_bits
    let mh_src =
        fs::read_to_string(repo_root().join("zed/selfhost/rt/reactive_dbsp_full/memo_hasher.zed"))?;
    let mh_mod = CompiledMod::compile_source("memo_hasher_o1", &mh_src, "canonical_f64_key_bits")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "idiom_rt_memo_hasher_o1",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&mh_mod.jit, mh_mod.fid, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_04_fail_closed_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "idiom_rt_pam_dbsp_neg_ctrl_quadratic",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "idiom_rt_pam_dbsp_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len() as u64),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_zero = check_scaling(
        "idiom_rt_pam_dbsp_neg_ctrl_zero_bytes",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
