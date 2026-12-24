//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug symbols, `live_objects() == 0`, `unique_poison_trips() == 0`), magic-number
//! elimination hygiene, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls
//! for the refactored `zed/lib/formats.zed` and `zed/lib/formats/{toml_lex,toml,json5,yaml_safe,
//! text_configs,csv_tsv}.zed` modules.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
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
            "zed_idiom_formats_{tag}_{}_{}",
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
    eprintln!(
        "[elf] {tag}: size_bytes={} (< 1 MB), 0 compiler symbols",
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

fn alloc_byte_list(ctx: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = bytes
        .iter()
        .map(|&b| OwnedWord::int(i64::from(b)))
        .collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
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
fn idiom_lib_formats_hygiene_and_magic_elimination() -> TestRes {
    let files = [
        "zed/lib/formats.zed",
        "zed/lib/formats/toml_lex.zed",
        "zed/lib/formats/toml.zed",
        "zed/lib/formats/json5.zed",
        "zed/lib/formats/yaml_safe.zed",
        "zed/lib/formats/text_configs.zed",
        "zed/lib/formats/csv_tsv.zed",
    ];
    let forbidden_magic = [
        "== 34", "!= 34", "== 44", "== 61", "!= 61", "== 91", "== 92", "== 93", "!= 93", "== 123",
        "== 125", "== 0xEF", "== 0x93", "== 0x80", "== 0xD9",
    ];
    for rel in files {
        let raw = fs::read_to_string(repo_root().join(rel))?;
        let loc = raw.lines().count();
        assert!(loc <= 500, "{rel}: {loc} LOC exceeds 500 LOC cap");
        assert!(
            !raw.contains(".filter("),
            "{rel}: forbidden `.filter(` found"
        );
        for (idx, line) in raw.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            for pat in forbidden_magic {
                assert!(
                    !code.contains(pat),
                    "{rel}:{}: bare ASCII/wire magic `{pat}` found in `{code}`",
                    idx + 1
                );
            }
        }
    }
    let fmt_src = fs::read_to_string(repo_root().join("zed/lib/formats.zed"))?;
    assert!(fmt_src.contains("FMT_ID") && fmt_src.contains("<->"));
    assert!(fmt_src.contains("FMT_VAL"));
    let csv_src = fs::read_to_string(repo_root().join("zed/lib/formats/csv_tsv.zed"))?;
    assert!(
        csv_src.contains("CSVT_MODE") && csv_src.contains("TSV_ESC") && csv_src.contains("<->")
    );
    Ok(())
}

#[test]
fn idiom_lib_formats_4way_parity_and_stripped_elf() -> TestRes {
    let targets = [
        ("idiom_formats_facade", "zed/lib/formats.zed"),
        ("idiom_formats_toml", "zed/lib/formats/toml.zed"),
        ("idiom_formats_json5", "zed/lib/formats/json5.zed"),
        (
            "idiom_formats_text_configs",
            "zed/lib/formats/text_configs.zed",
        ),
        ("idiom_formats_csv_tsv", "zed/lib/formats/csv_tsv.zed"),
    ];
    for (tag, rel) in targets {
        assert_4way(tag, rel, "int:42")?;
        assert_stripped_elf_clean(tag, rel)?;
    }
    Ok(())
}

fn bench_sniff_o1() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit_fmt, fid_sniff) = compile_jit_fn("zed/lib/formats.zed", "fmt_bench_sniff_o1")?;
    let state = std::cell::RefCell::new((RtContext::new(DEFAULT_STACK_LIMIT), Vec::new()));
    let rep = check_scaling(
        "idiom_fmt_sniff_o1",
        512,
        5,
        |n| {
            let mut raw = vec![0x93u8, b'N', b'U', b'M', b'P', b'Y', 1, 0];
            raw.extend((0..n).map(|i| (i & 0xFF) as u8));
            let mut st = state.borrow_mut();
            let w = match alloc_byte_list(&mut st.0, &raw) {
                Ok(w) => w,
                Err(e) => {
                    assert!(e.to_string().is_empty(), "alloc magic buf: {e}");
                    OwnedWord::int(0)
                }
            };
            st.1.push(w);
            st.1.len() - 1
        },
        |&idx| {
            let reps = OwnedWord::int(black_box(256));
            let mut st = state.borrow_mut();
            let (ctx_o1, o1_bufs) = &mut *st;
            let out = jit_fmt.call_func_owned(fid_sniff, ctx_o1, &[&o1_bufs[idx], &reps]);
            assert!(out.is_ok(), "JIT sniff call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx_o1.heap.release(w);
            }
            assert_eq!(ctx_o1.heap.unique_poison_trips(), 0);
        },
    )?;
    let (mut ctx_o1, o1_bufs) = state.into_inner();
    for w in o1_bufs {
        ctx_o1.heap.release(w)?;
    }
    assert_eq!(ctx_o1.heap.live_objects(), 0);
    assert_pmu_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.5,
    )?;
    Ok(rep)
}

fn bench_json5_linear() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit_j5, fid_j5) = compile_jit_fn("zed/lib/formats/json5.zed", "json5_bench_linear")?;
    let mut ctx_j5 = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling_allocating(
        "idiom_json5_transcode_linear",
        64,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit_j5.call_func_owned(fid_j5, &mut ctx_j5, &[&arg]);
            assert!(out.is_ok(), "JIT json5 call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx_j5.heap.release(w);
            }
            assert_eq!(ctx_j5.heap.live_objects(), 0);
            assert_eq!(ctx_j5.heap.unique_poison_trips(), 0);
        },
    )?;
    assert_pmu_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    Ok(rep)
}

fn bench_csvt_escaped_linear() -> Result<ScalingReport, Box<dyn Error>> {
    let (jit_csv, fid_csv) = compile_jit_fn("zed/lib/formats/csv_tsv.zed", "csvt_decode_table")?;
    let state = std::cell::RefCell::new((RtContext::new(DEFAULT_STACK_LIMIT), Vec::new()));
    let rep = check_scaling_allocating(
        "idiom_csvt_decode_escaped_linear",
        128,
        5,
        |n| {
            let mut raw = Vec::with_capacity(n * 14);
            for _ in 0..n {
                raw.extend_from_slice(b"a\\tb\tc\\nd\\\\e\n");
            }
            let mut st = state.borrow_mut();
            let w = match alloc_byte_list(&mut st.0, &raw) {
                Ok(w) => w,
                Err(e) => {
                    assert!(e.to_string().is_empty(), "alloc tsv buf: {e}");
                    OwnedWord::int(0)
                }
            };
            st.1.push(w);
            st.1.len() - 1
        },
        |&idx| {
            let mode = OwnedWord::int(black_box(1));
            let sep = OwnedWord::int(black_box(9));
            let mut st = state.borrow_mut();
            let (ctx_csv, csv_bufs) = &mut *st;
            let out = jit_csv.call_func_owned(fid_csv, ctx_csv, &[&csv_bufs[idx], &mode, &sep]);
            assert!(out.is_ok(), "JIT csvt call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx_csv.heap.release(w);
            }
            assert_eq!(ctx_csv.heap.unique_poison_trips(), 0);
        },
    )?;
    let (mut ctx_csv, csv_bufs) = state.into_inner();
    for w in csv_bufs {
        ctx_csv.heap.release(w)?;
    }
    assert_eq!(ctx_csv.heap.live_objects(), 0);
    assert_pmu_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

fn assert_negative_controls(r_sniff: &ScalingReport, r_j5: &ScalingReport) -> TestRes {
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {neg_quad:?}"
    );
    assert!(
        r_j5.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "MustAllocate workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_sniff
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "ExpectZero workload unexpectedly passed MustAllocate"
    );
    assert!(
        r_j5.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "O(N) workload unexpectedly passed O(1) Sublinear work gate"
    );
    Ok(())
}

#[test]
fn idiom_lib_formats_pmu_scaling_and_negative_controls() -> TestRes {
    let r_sniff = bench_sniff_o1()?;
    let r_j5 = bench_json5_linear()?;
    let _r_csv = bench_csvt_escaped_linear()?;
    assert_negative_controls(&r_sniff, &r_j5)?;
    Ok(())
}
