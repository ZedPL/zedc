//! Idiomatic zero-magic audit for `zed/selfhost/domains/**`:
//! - Repo hygiene, `OVER_500 = 0`, `<= 110` cols, zero flat constant clusters, zero `.filter(`,
//!   `CanonFmt(DotAssign)` 0-drift, and `zedc check` 0 errors/warnings across all 141 domain files;
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//!   `live_objects() == 0`, and `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`;
//! - Core-0 hardware-PMU `1x -> 8x` scaling (`MustAllocate` linear lattice ops + `ExpectZero` `O(1)`
//!   BiMap lookup) with fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!   `UnexpectedZeroBytes`).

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
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode};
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

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    let mut entries: Vec<_> = fs::read_dir(dir)?.collect::<Result<_, _>>()?;
    entries.sort_by_key(|e| e.path());
    for ent in entries {
        let p = ent.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn is_flat_int_const_decl(line: &str) -> bool {
    let s = line.trim();
    let s = s.strip_prefix("local ").unwrap_or(s);
    let Some((lhs, rhs)) = s.split_once('=') else {
        return false;
    };
    let lhs = lhs.trim();
    let rhs = rhs.trim();
    if lhs.len() < 3
        || !lhs.starts_with(|c: char| c.is_ascii_uppercase())
        || !lhs
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
    {
        return false;
    }
    let Some(num) = rhs.strip_suffix(';') else {
        return false;
    };
    let num = num.trim();
    let digits = num.strip_prefix('-').unwrap_or(num);
    !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit())
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_file(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = load_linked_file(rel_from_repo)?;
        Self::compile_source(rel_from_repo, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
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
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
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
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn run_4way_file(tag: &str, rel_from_repo: &str, want: &str) -> TestRes {
    let src = load_linked_file(rel_from_repo)?;
    run_4way_src(tag, &src, want)
}

fn check_linear_int_kernel(
    label: &str,
    cm: &CompiledMod,
    fn_name: &str,
    n_small: usize,
) -> TestRes {
    let fid = cm.fid(fn_name)?;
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
            let tag = call_and_release(&cm.jit, fid, &mut ctx, &[&arg]);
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
fn audit_hygiene_fmt_check_selfhost_domains() -> TestRes {
    let root = repo_root();
    let domains_dir = root.join("zed/selfhost/domains");
    let mut files = Vec::new();
    collect_zed_files(&domains_dir, &mut files)?;
    assert!(
        files.len() >= 140,
        "expected >= 140 domain .zed files, found {}",
        files.len()
    );

    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500 violation: {} has {} LOC",
            rel.display(),
            lines.len()
        );

        let mut flat_consts = 0usize;
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{}: exceeds 110 cols ({})",
                rel.display(),
                idx + 1,
                line.chars().count()
            );
            let trimmed = line.trim_start();
            if !trimmed.starts_with("//") {
                assert!(
                    !line.contains(".filter("),
                    "{}:{}: deprecated .filter( call",
                    rel.display(),
                    idx + 1
                );
            }
            assert!(
                !line.contains("/home/") && !line.to_ascii_lowercase().contains("zedlang"),
                "{}:{}: hygiene ban hit",
                rel.display(),
                idx + 1
            );
            if is_flat_int_const_decl(line) {
                flat_consts += 1;
            }
        }
        assert!(
            flat_consts < 2,
            "{}: flat integer constant cluster detected ({flat_consts} decls)",
            rel.display()
        );

        let canon = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("CanonFmt failed for {}: {e:?}", rel.display()))?;
        assert_eq!(
            canon.formatted,
            src,
            "CanonFmt(DotAssign) drift in {}",
            rel.display()
        );
    }

    for entry in [
        "zed/selfhost/domains/consts.zed",
        "zed/selfhost/domains/low_float.zed",
        "zed/selfhost/domains/low_float_round.zed",
        "zed/selfhost/domains/lib.zed",
        "zed/selfhost/domains/units.zed",
        "zed/selfhost/domains/units_affine.zed",
    ] {
        let linked = load_linked_file(entry)?;
        let unit = compile_source_with_mode(
            entry,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "check errors in {entry}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
    }

    eprintln!(
        "[hygiene] {}/{} domain .zed files PASS (OVER_500=0, <=110 cols, 0 flat clusters, CanonFmt 0-drift)",
        files.len(),
        files.len()
    );
    Ok(())
}

#[test]
fn audit_4way_idiom_selfhost_domains() -> TestRes {
    run_4way_file(
        "idiom_domains_perf_mirror_118_4way",
        "zed/selfhost/domains/perf_mirror_118_parity_test.zed",
        "int:0",
    )?;
    run_4way_file(
        "idiom_domains_deep_parity_4way",
        "zed/selfhost/domains/tests/num_domains_deep_parity_test.zed",
        "int:7",
    )?;

    // 4-way parity driver covering refactored low_float BiMaps & const maps
    let mut lf_src = load_linked_file("zed/selfhost/domains/low_float.zed")?;
    lf_src.push_str(
        r#"
main() -> int {
  fmts = float_format_all();
  ok_rt = loop i {
    initial .acc = 0;
    while i < fmts.len();
    f = fmts[i] else #outOfBounds -> #f64;
    t = float_format_tag(f);
    nm = float_format_name(f);
    back_t = float_format_from_tag(t);
    back_n = float_format_parse(nm);
    good = back_t == f && back_n == f;
    acc' = acc + (if good then 1 else 0);
  }.acc;
  bf8_ok = if float_format_parse("bf8") == #f8e5m2 then 1 else 0;
  nan_ok = if low_float_is_nan(#e8m0, 255) && !low_float_is_nan(#e8m0, 127) then 1 else 0;
  ok_rt + bf8_ok + nan_ok
}
"#,
    );
    run_4way_src("idiom_domains_low_float_bimap_4way", &lf_src, "int:17")?;
    Ok(())
}

#[test]
fn audit_pmu_scaling_selfhost_domains() -> TestRes {
    // 1. O(n) MustAllocate: interval + congruence + finite-set product lattice subset
    let m118 = CompiledMod::compile_file(
        "zed/selfhost/domains/perf_mirror_118_pmu_bench.zed",
        &["bench_alloc_domains_idom_subset_118"],
    )?;
    check_linear_int_kernel(
        "idiom_domains_idom_subset_64_to_512",
        &m118,
        "bench_alloc_domains_idom_subset_118",
        64,
    )?;

    // 2. O(n) MustAllocate: bitmask/congruence lattice bitAnd + relational UnionFind
    let mdeep = CompiledMod::compile_file(
        "zed/selfhost/domains/tests/num_domains_pmu_bench.zed",
        &["bench_alloc_congruence_bitand", "bench_alloc_uf_union_find"],
    )?;
    check_linear_int_kernel(
        "idiom_domains_cong_bitand_128_to_1024",
        &mdeep,
        "bench_alloc_congruence_bitand",
        128,
    )?;
    check_linear_int_kernel(
        "idiom_domains_uf_union_find_128_to_1024",
        &mdeep,
        "bench_alloc_uf_union_find",
        128,
    )?;

    // 3. O(1) ExpectZero: refactored low_float BiMap tag/inv roundtrip
    let mut lf_src = load_linked_file("zed/selfhost/domains/low_float.zed")?;
    lf_src.push_str(
        r#"
bench_o1_low_float_bimap(n: int) -> int = loop i {
  initial .acc = 0;
  while i < 64;
  tag = (n + i) mod 15;
  ok = match float_format_from_tag(tag) {
    #none -> 0,
    f -> if float_format_tag(f) == tag then 1 else 0,
  };
  acc' = acc + ok;
}.acc;
main() -> int = bench_o1_low_float_bimap(0);
"#,
    );
    let mlf = CompiledMod::compile_source(
        "idiom_domains_low_float_o1",
        &lf_src,
        &["bench_o1_low_float_bimap"],
    )?;
    let fid_lf = mlf.fid("bench_o1_low_float_bimap")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_lf = check_scaling(
        "idiom_domains_low_float_bimap_o1_zero_alloc",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&mlf.jit, fid_lf, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_lf.metric, WorkMetric::RetiredInstructions));
    rep_lf.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_lf.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_pmu_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "idiom_domains_neg_ctrl_quadratic",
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
        "idiom_domains_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "idiom_domains_neg_ctrl_zero_bytes",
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
