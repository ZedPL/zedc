//! Idiomatic zero-magic, strict `ZedDoc`, `< 1 MB` 4-way stripped ELF parity, and Core-0 PMU
//! `1x -> 8x` scaling audit for `zed/selfhost/opt/` Streams/RecFuse/Carrier/CodecFuse.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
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
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
const TEMP_MANIFEST: &str =
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n";

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_opt_fuse_{tag}_{}_{seq}", std::process::id()));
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

const TARGET_OPT_PREFIXES: &str =
    "stream_ rec_fuse rec_dp carrier_fuse cross_fn_fuse codec_fuse ump_codec_fuse fuse/";

fn collect_target_opt_files(dir: &Path, root: &Path, out: &mut Vec<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.is_dir() {
            collect_target_opt_files(&p, root, out)?;
        } else if let Ok(rp) = p.strip_prefix(root) {
            let rel = rp.to_string_lossy().replace('\\', "/");
            if let Some(r) = rel.strip_prefix("zed/selfhost/opt/")
                && r.ends_with(".zed")
                && (r == "fuse.zed"
                    || TARGET_OPT_PREFIXES
                        .split_whitespace()
                        .any(|px| r.starts_with(px)))
            {
                out.push(rel);
            }
        }
    }
    Ok(())
}

fn check_fn_lengths_and_rc2(rel: &str, lines: &[&str]) {
    let (mut fn_start, mut depth) = (None::<(usize, String)>, 0i32);
    let marker = "else #outOfBounds ->";
    let is_sep = |c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.';
    for (idx, &line) in lines.iter().enumerate() {
        let s = line.trim();
        let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
        if fn_start.is_none() {
            let r = s.strip_prefix("local ").unwrap_or(s);
            let skip = ["//", "type ", "struct ", "if ", "match "]
                .iter()
                .any(|k| r.starts_with(k));
            if !skip && delta > 0 && r.contains('(') && r.contains("->") && r.contains('{') {
                fn_start = Some((
                    idx + 1,
                    r.split('(').next().unwrap_or("").trim().to_string(),
                ));
                depth = delta;
            }
        } else {
            depth += delta;
            if depth <= 0
                && let Some((st, nm)) = fn_start.take()
            {
                assert!((idx + 1) - st < 80, "{rel}:{st} `{nm}` > 80 LOC");
            }
        }
        if let (Some(pos), Some(ep)) = (line.find(".set("), line.find(marker))
            && ep > pos
        {
            let recv = line[..pos].rsplit(is_sep).next().unwrap_or("");
            let fb = line[ep + marker.len()..]
                .trim()
                .split(is_sep)
                .next()
                .unwrap_or("");
            assert!(recv.is_empty() || recv != fb, "{rel}:{}: RC=2 CoW", idx + 1);
        }
    }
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
    let sh = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for lib in "hash num span ds intern zir verify opt".split_whitespace() {
        copy_zed_tree(&sh.join(lib), &tmp.0.join(lib))?;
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
    let res = unit
        .residual()
        .ok_or_else(|| format!("{tag} compile err: {:?}", unit.diagnostics.as_slice()))?;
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
    for &nm in names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing `{nm}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{nm}`"))?,
        );
    }
    Ok((jit, fids))
}

struct FreshGuard(RtContext, Option<OwnedWord>);
impl Drop for FreshGuard {
    fn drop(&mut self) {
        if let Some(w) = self.1.take() {
            assert!(self.0.heap.release(w).is_ok());
        }
        assert_eq!(
            (
                self.0.heap.live_objects(),
                self.0.heap.unique_poison_trips()
            ),
            (0, 0)
        );
    }
}

fn check_prebuilt_linear(
    label: &str,
    jit: &JitModule,
    fid_build: FuncId,
    fid_work: FuncId,
    n_small: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let mk = |n: usize| {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let arg = OwnedWord::int(n as i64);
        let inp = jit
            .call_func_owned(fid_build, &mut ctx, &[&arg])
            .unwrap_or_else(|e| unreachable!("{e:?}"));
        FreshGuard(ctx, Some(inp))
    };
    let step = |g: &mut FreshGuard| {
        let inp = g.1.as_ref().unwrap_or_else(|| unreachable!());
        let out = jit
            .call_func_owned(fid_work, &mut g.0, &[inp])
            .unwrap_or_else(|e| unreachable!("{e:?}"));
        let tag = out.as_ref(&g.0.heap).map_or(0, |r| r.as_word().payload());
        assert!(g.0.heap.release(out).is_ok());
        black_box(tag)
    };
    let rep = match bytes {
        BytesExpectation::MustAllocate => {
            check_scaling_fresh(label, n_small, 3, mk, |mut g| (step(&mut g), g))?
        }
        BytesExpectation::ExpectZero => check_scaling(
            label,
            n_small,
            3,
            |n| RefCell::new(mk(n)),
            |c| step(&mut c.borrow_mut()),
        )?,
    };
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label}: {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        assert!(rep.bytes_ratio.ok_or("no bytes_ratio")? <= HARD_LIMIT_RATIO);
    }
    Ok(())
}

const FUSE_PARITY_SRC: &str = r#"
import opt.cross_fn_fuse.{test_cross_fn_fuse};
import opt.rec_fuse.eval_core.{eval_fold, eval_stage, wrap_i64};
import opt.ump_codec_fuse.{
  PipelineStage, cert_unique_linear, run_fused_state_machine, run_unfused_pipeline,
  ump_deforest_default_config, ump_fuse_pipeline,
};
main() -> int {
  b_rec = match eval_stage(#mapAffine(3, 5), 7) {
    #keep(y) -> match eval_fold(#foldWeightedSum, 10, y) { #scalarOk(v) -> v == wrap_i64(56), _ -> false },
    _ -> false,
  };
  xs: [int] = for i in 0..<24 { (i * 11 + 3) mod 41 };
  c = cert_unique_linear();
  s1 = PipelineStage(stage_id: 1, role: #transform1To1, carrier: #codecBytes, op: #utf8ByteStep,
    state_slots: 1, proved_total: true, has_early_exit: false, cert: c);
  s2 = PipelineStage(stage_id: 2, role: #terminalSink, carrier: #codecBytes, op: #sumSink,
    state_slots: 1, proved_total: true, has_early_exit: false, cert: c);
  stages = [s1, s2];
  cf = ump_fuse_pipeline(ump_deforest_default_config(), stages);
  b_codec = cf.fused && cf.allocs_after == 0
    && run_fused_state_machine(cf.machine, xs) == run_unfused_pipeline(stages, xs);
  (if b_rec then 1 else 0) + (if b_codec then 2 else 0) + (if test_cross_fn_fuse() then 4 else 0)
}
"#;

const FUSE_PMU_SRC: &str = r#"
import opt.rec_fuse_eval.{eval_rec_fuse_deforest_in_place};
import opt.stream_fuse_eval_ops.{eval_fused_push_pull_fold_zero_alloc, eval_map_batch};
import opt.stream_fuse_eval_types.{StreamRow};
import opt.ump_codec_fuse.{
  PipelineStage, cert_unique_linear, run_fused_state_machine, ump_deforest_default_config, ump_fuse_pipeline,
};
import zir.stream_ir_ops.{FusedChainStep, FusedTerminalFold};
build_stream_rows(n: int) -> [StreamRow] = for i in 0..<n { StreamRow(key: i, val: i * 5 + 3, weight: 1) };
bench_stream_fuse_zero(rows: [StreamRow]) -> int {
  steps: [FusedChainStep] = [#mapStep(#tagValue(4095), #pure), #whereStep(#valueGt(1), #pure)];
  fold = FusedTerminalFold(op: #sumWeighted, effect: #pure);
  match eval_fused_push_pull_fold_zero_alloc(rows, steps, fold) { #value(#scalar(v)) -> v, _ -> -1 }
}
bench_stream_fuse_alloc(rows: [StreamRow]) -> int =
  match eval_map_batch(rows, #tagValue(4095), #pure) { #value(#batch(bs)) -> bs.len, _ -> -1 };
build_int_vec(n: int) -> [int] = for i in 0..<n { (i * 17 + 5) mod 97 };
bench_rec_fuse_deforest(xs: [int]) -> int =
  match eval_rec_fuse_deforest_in_place(xs, #mapAffine(3, 5), #foldWeightedSum, 0).outcome {
    #scalarOk(v) -> v, _ -> -1,
  };
bench_codec_fuse_sm(xs: [int]) -> int {
  c = cert_unique_linear();
  s1 = PipelineStage(stage_id: 1, role: #transform1To1, carrier: #codecBytes, op: #utf8ByteStep,
    state_slots: 1, proved_total: true, has_early_exit: false, cert: c);
  s2 = PipelineStage(stage_id: 2, role: #terminalSink, carrier: #codecBytes, op: #sumSink,
    state_slots: 1, proved_total: true, has_early_exit: false, cert: c);
  stages = [s1, s2];
  run_fused_state_machine(ump_fuse_pipeline(ump_deforest_default_config(), stages).machine, xs)
}
main() -> int = bench_codec_fuse_sm(build_int_vec(8));
"#;

#[test]
fn audit_idiom_selfhost_opt_fuse_hygiene_canonfmt_zeddoc() -> TestRes {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    collect_target_opt_files(&root.join("zed/selfhost/opt"), &root, &mut files)?;
    files.sort();
    assert_eq!(files.len(), 97, "expected 97 disjoint opt fuse files");
    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: false,
        strict_links: true,
    };
    let mut mods = Vec::with_capacity(files.len());
    for rel in &files {
        let text = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines.len() <= 500, "{rel}: {} lines > 500", lines.len());
        for (i, &line) in lines.iter().enumerate() {
            let bad = line.chars().count() > 110
                || line.contains(".filter(")
                || line.contains(concat!("/", "home", "/"))
                || line.contains(concat!("Co-Authored-", "By:"));
            assert!(!bad, "{rel}:{} hygiene failed", i + 1);
        }
        check_fn_lengths_and_rc2(rel, &lines);
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        assert_eq!(canon.formatted, text, "{rel}: CanonFmt(DotAssign) drift");
        let mp = rel
            .trim_start_matches("zed/selfhost/")
            .trim_end_matches(".zed")
            .replace('/', ".");
        mods.push(extract_doc_module_source(
            "selfhost", &mp, rel, &text, doc_cfg,
        )?);
    }
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), SyntaxMode::DotAssign)?;
    let errs: Vec<_> = rep.errors.iter().take(5).map(format_doc_issue).collect();
    assert!(errs.is_empty(), "ZedDoc: {errs:?}");
    Ok(())
}

#[test]
fn audit_4way_elf_selfhost_opt_fuse_parity() -> TestRes {
    let linked = link_selfhost_entry("opt_fuse_4way", FUSE_PARITY_SRC)?;
    let mut unit = compile_source_with_mode(
        "opt_fuse_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("opt_fuse_4way", &mut unit, &OracleConfig::default())?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        ["int:7"; 4]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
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
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    let tmp = TempDirGuard::new("opt_fuse_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("opt_fuse_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    Ok(())
}

#[test]
fn audit_pmu_scaling_selfhost_opt_fuse_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "opt_fuse_pmu",
        FUSE_PMU_SRC,
        &[
            "build_stream_rows",
            "bench_stream_fuse_zero",
            "bench_stream_fuse_alloc",
            "build_int_vec",
            "bench_rec_fuse_deforest",
            "bench_codec_fuse_sm",
        ],
    )?;
    let (ez, ma) = (BytesExpectation::ExpectZero, BytesExpectation::MustAllocate);
    for (lbl, bi, wi, bx) in [
        ("opt_stream_fuse_zero", 0, 1, ez),
        ("opt_stream_fuse_alloc", 0, 2, ma),
        ("opt_rec_fuse_deforest", 3, 4, ez),
        ("opt_codec_fuse_sm", 3, 5, ez),
    ] {
        check_prebuilt_linear(lbl, &jit, fids[bi], fids[wi], 256, bx)?;
    }
    assert!(matches!(
        check_scaling(
            "neg_opt_fuse_quad",
            64,
            3,
            |n| n,
            |&n| {
                black_box(
                    (0..n as u64)
                        .flat_map(|i| (0..n as u64).map(move |j| black_box(i ^ j)))
                        .sum::<u64>(),
                )
            }
        ),
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_sub = check_scaling(
        "neg_opt_fuse_sub",
        256,
        3,
        |n| n,
        |&_n| {
            black_box((0..64u64).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1)
            }))
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    let neg_alloc = check_scaling(
        "neg_opt_fuse_alloc",
        512,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len() as u64),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(ez),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_zero = check_scaling(
        "neg_opt_fuse_zero",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(ma),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
