//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug symbols, `live_objects() == 0`, `unique_poison_trips() == 0`), magic-number
//! & flat-constant elimination hygiene, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for `zed/bootstrap_full/**` (`docs/TODO.md §4`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source, link_workspace_to_source, load_workspace_from_file,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_idiom_bf_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    let mut entries: Vec<_> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|s| s.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn load_zed_module(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = repo_root().join(rel);
    let raw = fs::read_to_string(&path)?;
    if raw.starts_with("import ") || raw.contains("\nimport ") {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&path, &pkg)?;
        assert!(
            !ws.has_errors(),
            "workspace load {rel}: {:?}",
            ws.diagnostics
        );
        return Ok(link_workspace_to_source(&ws));
    }
    Ok(raw)
}

fn assert_4way(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let src = load_zed_module(rel_path)?;
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] {tag}: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn assert_stripped_elf_clean(tag: &str, rel_path: &str) -> TestRes {
    let src = load_zed_module(rel_path)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source(rel_path, &src, cfg)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(format!("{tag}_aot"));
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        built.binary.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let nm = Command::new("nm")
        .arg("-D")
        .arg(&built.binary.path)
        .output()?;
    let syms = String::from_utf8_lossy(&nm.stdout);
    for forbidden in ["zed_driver", "zed_check", "cranelift", "rustc"] {
        assert!(
            !syms.contains(forbidden),
            "{tag}: forbidden symbol `{forbidden}` leaked into stripped ELF"
        );
    }
    if let Ok(re) = Command::new("readelf")
        .args(["-S", "-d"])
        .arg(&built.binary.path)
        .output()
        && re.status.success()
    {
        let dump = String::from_utf8_lossy(&re.stdout);
        for sec in [
            ".debug_info",
            ".debug_line",
            ".debug_str",
            "RPATH",
            "RUNPATH",
        ] {
            assert!(
                !dump.contains(sec),
                "{tag}: stripped ELF must not contain {sec}"
            );
        }
    }
    eprintln!(
        "[elf] {tag}: size_bytes={} (< 1 MB), 0 compiler/debug/RPATH symbols",
        built.binary.size_bytes
    );
    Ok(())
}

fn compile_jit_fn(rel_path: &str, fn_name: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let src = load_zed_module(rel_path)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source(rel_path, &src, cfg)?;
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
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}` in `{rel_path}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
    Ok((jit, fid))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "{}: must measure hardware PMU RetiredInstructions",
            rep.name
        );
    }
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn idiom_bootstrap_full_hygiene_and_zero_flat_consts() -> TestRes {
    let root = repo_root().join("zed/bootstrap_full");
    let mut files = Vec::new();
    collect_zed_files(&root, &mut files)?;
    assert_eq!(files.len(), 71, "expected 71 .zed files in bootstrap_full");

    for path in &files {
        let rel = path.strip_prefix(repo_root())?.display().to_string();
        let raw = fs::read_to_string(path)?;
        let loc = raw.lines().count();
        assert!(loc <= 500, "{rel}: {loc} LOC exceeds 500 LOC cap");
        assert!(
            !raw.contains(concat!(".fil", "ter(")),
            "{rel}: deprecated filter call"
        );
        for (idx, line) in raw.lines().enumerate() {
            let ln = idx + 1;
            assert!(
                line.chars().count() <= 110,
                "{rel}:{ln} exceeds 110 cols ({})",
                line.chars().count()
            );
            assert!(
                !line.contains(concat!("/", "home", "/"))
                    && !line.contains(concat!("Co-Authored-", "By:")),
                "{rel}:{ln} contains forbidden hygiene token"
            );
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "{rel}:{ln} contains forbidden brand spelling"
            );
        }
    }

    let fmt_src = fs::read_to_string(repo_root().join("zed/bootstrap_full/compiler/format.zed"))?;
    assert!(
        fmt_src.contains("FM_OP2") && fmt_src.contains("<->") && fmt_src.contains(".inv["),
        "format.zed must use BiMap (<->) with .inv"
    );
    let rdag_src = fs::read_to_string(repo_root().join("zed/bootstrap_full/rt/reactive_dag.zed"))?;
    assert!(
        !rdag_src.contains("RDAG_ERR_INIT_ONCE_MUT = 7"),
        "reactive_dag.zed must not contain flat integer constant RDAG_ERR_INIT_ONCE_MUT"
    );
    Ok(())
}

#[test]
fn idiom_bootstrap_full_4way_parity_and_stripped_elf() -> TestRes {
    let targets = [
        (
            "idiom_bf_format",
            "zed/bootstrap_full/compiler/format.zed",
            "int:32",
        ),
        (
            "idiom_bf_fdoc",
            "zed/bootstrap_full/compiler/format/doc.zed",
            "int:232",
        ),
        (
            "idiom_bf_fprec",
            "zed/bootstrap_full/compiler/format/prec.zed",
            "int:4",
        ),
        (
            "idiom_bf_ht",
            "zed/bootstrap_full/rt/retained_port/handle_table.zed",
            "int:42",
        ),
        (
            "idiom_bf_pool",
            "zed/bootstrap_full/rt/retained_port/pool.zed",
            "int:130",
        ),
    ];
    for (tag, rel, expected) in targets {
        assert_4way(tag, rel, expected)?;
        assert_stripped_elf_clean(tag, rel)?;
    }
    Ok(())
}

fn bench_ht_pack_o1() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit_ht, fid_pack) = compile_jit_fn(
        "zed/bootstrap_full/rt/retained_port/handle_table.zed",
        "rport_ht_pack",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "idiom_bf_ht_pack_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc = 0i64;
            for j in 0..256i64 {
                let g = OwnedWord::int(black_box((j & 15) + 1));
                let idx = OwnedWord::int(black_box(n + j));
                let out = jit_ht.call_func_owned(fid_pack, &mut ctx, &[&g, &idx]);
                assert!(out.is_ok(), "JIT rport_ht_pack failed: {out:?}");
                if let Ok(w) = out {
                    acc ^= w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                }
            }
            let _ = black_box(acc);
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
        },
    )?;
    assert_pmu_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.5,
    )?;
    Ok(rep)
}

fn bench_fdoc_linear() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit_doc, fid_doc) = compile_jit_fn(
        "zed/bootstrap_full/compiler/format/doc.zed",
        "fdoc_bench_layout",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling_allocating(
        "idiom_bf_fdoc_layout_linear",
        32,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit_doc.call_func_owned(fid_doc, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT fdoc_bench_layout failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
        },
    )?;
    assert_pmu_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

fn assert_negative_controls(r_o1: &ScalingReport, r_lin: &ScalingReport) -> TestRes {
    let neg_quad = check_scaling(
        "neg_ctrl_bf_quadratic_work",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {neg_quad:?}"
    );
    assert!(
        r_lin.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "MustAllocate workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_o1.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "ExpectZero workload unexpectedly passed MustAllocate"
    );
    assert!(
        r_lin
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "O(N) workload unexpectedly passed O(1) Sublinear work gate"
    );
    Ok(())
}

#[test]
fn idiom_bootstrap_full_pmu_scaling_and_negative_controls() -> TestRes {
    let r_o1 = bench_ht_pack_o1()?;
    let r_lin = bench_fdoc_linear()?;
    assert_negative_controls(&r_o1, &r_lin)?;
    Ok(())
}
