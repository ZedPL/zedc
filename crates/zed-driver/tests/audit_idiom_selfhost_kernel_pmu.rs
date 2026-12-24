//! Idiomatic zero-magic, constant-map/BiMap & docstring audit for `zed/selfhost/kernel/**`:
//! hygiene (`OVER_500 = 0`, `<= 110` cols, zero flat integer constant clusters, zero `RC=2` `.set` traps,
//! zero `.filter(`, `CanonFmt(DotAssign)` 0-drift, strict ZedDoc 0 errors), 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `live_objects() == 0`,
//! `unique_poison_trips() == 0`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
    keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_ik_{tag}_{}_{seq}.{ext}", std::process::id()))
}

fn walk_zed(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|de| de.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk_zed(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn is_upper_ident(s: &str) -> bool {
    s.len() >= 2
        && s.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
        && s.bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

fn is_int_lit(s: &str) -> bool {
    let u = s.trim().trim_end_matches(';').trim();
    let u = u.strip_prefix('-').unwrap_or(u);
    match u.strip_prefix("0x") {
        Some(h) => !h.is_empty() && h.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_'),
        None => !u.is_empty() && u.bytes().all(|b| b.is_ascii_digit() || b == b'_'),
    }
}

fn find_flat_int_const_clusters(src: &str) -> Vec<String> {
    let mut by_prefix: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for raw in src.lines() {
        let s = raw.trim();
        if s.starts_with("//") {
            continue;
        }
        let body = s.strip_prefix("local ").unwrap_or(s);
        let Some((lhs, rhs)) = body.split_once('=') else {
            continue;
        };
        let name = lhs.split(':').next().unwrap_or("").trim();
        if is_upper_ident(name) && is_int_lit(rhs) {
            let p = name.split('_').next().unwrap_or(name).to_string();
            by_prefix.entry(p).or_default().push(name.to_string());
        }
    }
    by_prefix
        .into_iter()
        .filter(|(_, ns)| ns.len() >= 2)
        .map(|(p, ns)| format!("{p}_* ({})", ns.join(", ")))
        .collect()
}

fn has_rc2_set_trap(line: &str) -> bool {
    let s = line.trim();
    if s.starts_with("//") {
        return false;
    }
    let Some((_, a)) = s.split_once(".set(") else {
        return false;
    };
    let Some((_, rhs)) = a.split_once(") else #outOfBounds ->") else {
        return false;
    };
    !rhs.trim().trim_end_matches(';').trim().starts_with("[]")
}

fn dag_standalone_src() -> Result<String, Box<dyn Error>> {
    let dag = fs::read_to_string(repo_root().join("zed/selfhost/kernel/type_test_dag.zed"))?;
    let body: Vec<&str> = dag
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect();
    Ok(format!(
        "struct ClosedI64 {{ lo: int, hi: int }}\n{}",
        body.join("\n")
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, want, "[{name}] 4-way canonical mismatch");
    }
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(name, src, cfg, DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual module")?;
    let main_sym = unit.interner.get("main").ok_or("missing `main`")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] live objects");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{name}] poison trips");

    let mut bcfg = BuildConfig::new(temp_path(name, "elf"));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{name}] DWARF debug bytes");
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[idiom_kernel_4way] {name}: 4-way={want}, elf={} B, live=0",
        bytes.len()
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let cfg = CompileConfig::at(MiddleEndLevel::Release);
        let unit = compile_source_with_mode(label, src, cfg, DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn call_int(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        let Ok(w) = self.jit.call_func_owned(fid, ctx, &[&arg]) else {
            return 0;
        };
        let v = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        v
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "[idiom_kernel_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.3}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {:.3}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

#[test]
fn test_01_hygiene_zero_flat_clusters_canon_fmt_and_strict_docs() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    walk_zed(&root.join("zed/selfhost/kernel"), &mut files)?;
    assert!(files.len() >= 144);

    let (mut drift, mut clusters, mut rc2_traps) = (Vec::new(), Vec::new(), Vec::new());
    let mut mods = Vec::with_capacity(files.len());
    let doc_cfg = DocSiteConfig::default();

    for path in &files {
        let rel = path.strip_prefix(&root)?.display().to_string();
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "OVER_500: `{rel}` ({})", lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "OVER_110: `{rel}:{}`", i + 1);
            assert!(
                !line.contains(".filter("),
                "`.filter(` in `{rel}:{}`",
                i + 1
            );
            if has_rc2_set_trap(line) {
                rc2_traps.push(format!("{rel}:{}: {}", i + 1, line.trim()));
            }
        }
        for cl in find_flat_int_const_clusters(&src) {
            clusters.push(format!("{rel}: {cl}"));
        }
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("CanonFmt `{rel}`: {e:?}"))?;
        if f1.formatted != src {
            drift.push(rel.clone());
        }
        let mp = rel
            .trim_start_matches("zed/selfhost/")
            .trim_end_matches(".zed")
            .replace('/', ".");
        mods.push(extract_doc_module_source(
            "kernel", &mp, &rel, &src, doc_cfg,
        )?);
    }

    assert!(drift.is_empty(), "CanonFmt drift:\n{}", drift.join("\n"));
    assert!(
        clusters.is_empty(),
        "Flat int clusters:\n{}",
        clusters.join("\n")
    );
    assert!(
        rc2_traps.is_empty(),
        "RC=2 .set traps:\n{}",
        rc2_traps.join("\n")
    );
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
    let bad: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
    assert!(bad.is_empty(), "Strict ZedDoc:\n{}", bad.join("\n"));

    for (tag, src) in [
        (
            "pseq_check",
            fs::read_to_string(root.join("zed/selfhost/kernel/pseq.zed"))?,
        ),
        (
            "cpw_check",
            fs::read_to_string(root.join("zed/selfhost/kernel/coll_part_win_prims.zed"))?,
        ),
        ("dag_check", dag_standalone_src()?),
    ] {
        let unit = compile_source_with_mode(tag, &src, CompileConfig::default(), DotAssign)?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
    }
    eprintln!(
        "[idiom_kernel_hygiene] PASS: {} files, OVER_500=0, clusters=0",
        files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let root = repo_root();
    let pseq = fs::read_to_string(root.join("zed/selfhost/kernel/pseq.zed"))?;
    let pseq_drv = format!(
        "{pseq}\nmain() -> int {{\n  a0 = pvec_arena_new();\n  (a1, r1) = pseq_build_from_vec(a0, [10, 20, 30, 40, 50]);\n  (a2, r2) = pseq_set(a1, r1, 2, 99) else #none -> (a1, r1);\n  flat = pseq_to_vec(a2, r2);\n  s = loop i {{ initial .acc = 0; while i < flat.len; acc' = acc + (flat[i] else #outOfBounds -> 0); }}.acc;\n  s + PSEQ_CFG[#pvecChunk] + PSEQ_CFG[#pbytesChunk]\n}}\n"
    );
    audit_4way_and_stripped_elf("idiom_kernel_pseq_4way", &pseq_drv, "int:315")?;

    let dag = dag_standalone_src()?;
    let dag_drv = format!(
        "{dag}\nprobe_tag(k: int) -> int = match TT_TAG.inv[k] {{ #record -> 10, #outOfBounds -> 30, _ -> 0 }};\nmain() -> int {{\n  t_ok = probe_tag(TT_TAG[#record]);\n  c_ok = match TT_CARRIER.inv[TT_CARRIER[#intervalSet]] {{ #intervalSet -> 20, _ -> 0 }};\n  oob_ok = probe_tag(99);\n  acyc = if is_acyclic_dag([[1, 2], [2], []], 0) then 40 else 0;\n  cyc = if !is_acyclic_dag([[1], [0]], 0) then 50 else 0;\n  t_ok + c_ok + oob_ok + acyc + cyc\n}}\n"
    );
    audit_4way_and_stripped_elf("idiom_kernel_dag_bimap_4way", &dag_drv, "int:150")?;

    let cpw = fs::read_to_string(root.join("zed/selfhost/kernel/coll_part_win_prims.zed"))?;
    let cpw_drv = format!(
        "{cpw}\nmain() -> int {{\n  (full, rem) = chunks_exact_shape(17, 5);\n  idx = kmp_index_of([1, 2, 1, 2, 3, 4], [1, 2, 3]);\n  ded = dedup_ints([4, 4, 5, 5, 5, 6]);\n  full * 10 + rem + idx + ded.len + CPW_MODE[#chunksExact]\n}}\n"
    );
    audit_4way_and_stripped_elf("idiom_kernel_cpw_4way", &cpw_drv, "int:63")?;
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let root = repo_root();
    let pseq = fs::read_to_string(root.join("zed/selfhost/kernel/pseq.zed"))?;
    let pseq_src = format!(
        "{pseq}\nbench_pseq(n: int) -> int {{\n  xs = loop i {{ initial .out: [int] = []; while i < n; out' = out.push(i + 1); }}.out;\n  (a1, r1) = pseq_build_from_vec(pvec_arena_new(), xs);\n  flat = pseq_to_vec(a1, r1);\n  flat.len + (flat[n - 1] else #outOfBounds -> 0)\n}}\nmain() -> int = bench_pseq(16);\n"
    );
    let pseq_jit = JitBench::compile("idiom_pseq_pmu", &pseq_src)?;
    let f_pseq = pseq_jit.fid("bench_pseq")?;
    let mut chk = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(pseq_jit.call_int(f_pseq, &mut chk, 64), 128);
    assert_eq!(chk.heap.live_objects(), 0);
    assert_eq!(chk.heap.unique_poison_trips(), 0);

    let rep_pseq = check_scaling_fresh(
        "idiom_kernel_pseq_build_flatten_64_to_512",
        64,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, n)| black_box(pseq_jit.call_int(f_pseq, &mut ctx, n)),
    )?;
    assert_pmu(
        &rep_pseq,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let dag = dag_standalone_src()?;
    let o1_src = format!(
        "{dag}\nbench_bimap_o1(n: int) -> int {{\n  t = match TT_TAG.inv[n mod 15] {{ #record -> 1, #tuple -> 2, _ -> 3 }};\n  c = match TT_CARRIER.inv[n mod 17] {{ #int -> 10, #atom -> 20, _ -> 30 }};\n  t + c + TT_HDR[#len]\n}}\nmain() -> int = bench_bimap_o1(7);\n"
    );
    let o1_jit = JitBench::compile("idiom_bimap_o1_pmu", &o1_src)?;
    let f_o1 = o1_jit.fid("bench_bimap_o1")?;
    let rep_o1 = check_scaling_fresh(
        "idiom_kernel_bimap_inv_o1_64_to_512",
        64,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, n)| black_box(o1_jit.call_int(f_o1, &mut ctx, n)),
    )?;
    assert_pmu(
        &rep_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.5,
    )?;

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&s);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            keep(&v);
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        neg_sub.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    eprintln!("[idiom_kernel_pmu] ALL 4 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
