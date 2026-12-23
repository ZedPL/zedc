//! Zero-Panic / Static-Totality Self-Host Compiler Gate (`docs/TODO.md §9`) verification suite:
//! - Rust `xtask` (`crates/xtask/src/zero_panic_gate.rs`) == pure-Zed `zero_panic_gate.zed` bit-identical counts.
//! - Hygiene, `CanonFmt(DotAssign)` zero-drift, and strict ZedDoc on `zero_panic_gate.zed`.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
//! - Fail-closed `--strict-dirs` tamper/injection controls + Core-0 Hardware-PMU `1x -> 8x` scaling.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{cell::RefCell, error::Error, fs, hint::black_box, process::Command};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode, build_aot,
    compile_workspace_file, format_source_with_mode, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

mod hygiene_docs {
    pub(crate) fn is_banned_brand_token(w: &str) -> bool {
        w == concat!("zed", "lang")
    }
}
#[path = "../../xtask/src/zero_panic_gate.rs"]
mod rust_gate;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn gate_zed_path() -> PathBuf {
    repo_root().join("zed/tooling/zed_xtask/zero_panic_gate.zed")
}

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_zp_gate_{tag}_{}_{}{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

struct GateJit {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl GateJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let ws = compile_workspace_file(&gate_zed_path(), PackageConfig::default())?;
        let unit = ws.compiled.ok_or("missing compiled unit")?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "compile diagnostics in zero_panic_gate.zed"
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<zed_intern::SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn scan_counts(&self, src: &str) -> Result<(usize, usize, usize, usize), Box<dyn Error>> {
        let sym = self.sym("scan_zed_source")?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = ctx.heap.alloc_rope_str_owned(src)?;
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
        let fields = {
            let r = out.as_ref(&ctx.heap)?;
            let rec = ctx.heap.inspect_record_fields(r)?;
            let get_i = |k: &str| -> Result<usize, Box<dyn Error>> {
                let s = self.interner.get(k).ok_or("missing field sym")?.0;
                let (_, w) = rec
                    .iter()
                    .find(|(id, _)| *id == s)
                    .ok_or("missing field value")?;
                let v = w.as_word().as_int().ok_or("expected int field")?;
                Ok(v as usize)
            };
            (
                get_i("silent_swallower")?,
                get_i("panic_stub")?,
                get_i("rc2_set_fallback")?,
                get_i("total")?,
            )
        };
        ctx.heap.release(out)?;
        ctx.heap.release(arg)?;
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "live_objects leak in scan_zed_source"
        );
        assert_eq!(
            ctx.heap.unique_poison_trips(),
            0,
            "unique_poison_trips != 0"
        );
        Ok(fields)
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[zero_panic_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < 10.5,
            "bytes ratio {br:.2}x >= hard cap 10.50x for `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn zero_panic_gate_hygiene_canonfmt_and_strict_zeddoc() -> TestRes {
    let root = repo_root().canonicalize()?;
    let path = gate_zed_path().canonicalize()?;
    let rel = path.strip_prefix(&root)?.to_str().ok_or("utf8")?.to_owned();
    let src = fs::read_to_string(&path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        lines.len() <= 500,
        "OVER_500: {rel} has {} lines",
        lines.len()
    );
    for (i, line) in lines.iter().enumerate() {
        assert!(line.chars().count() <= 110, "OVER_110: {rel}:{}", i + 1);
        assert!(!line.contains(".filter("), "STALE_FILTER: {rel}:{}", i + 1);
    }
    let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)
        .map_err(|e| format!("CanonFmt parse error: {e}"))?;
    assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");

    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        strict_links: true,
        ..DocSiteConfig::default()
    };
    let mut mods = Vec::new();
    for entry in fs::read_dir(root.join("zed/tooling/zed_xtask"))? {
        let p = entry?.path();
        if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            let r = p.strip_prefix(&root)?.to_str().ok_or("utf8")?.to_owned();
            let stem = p.file_stem().and_then(|s| s.to_str()).ok_or("stem")?;
            mods.push(extract_doc_module_source(
                "zed_xtask",
                stem,
                &r,
                &fs::read_to_string(&p)?,
                cfg,
            )?);
        }
    }
    let report = verify_doc_workspace(&DocWorkspace::from_modules(mods), SyntaxMode::DotAssign)?;
    if !report.errors.is_empty() {
        let msgs: Vec<String> = report.errors.iter().map(format_doc_issue).collect();
        return Err(format!("strict ZedDoc errors:\n{}", msgs.join("\n")).into());
    }
    Ok(())
}

#[test]
fn zero_panic_gate_rust_vs_zed_parity_and_fail_closed_controls() -> TestRes {
    let suite = GateJit::compile()?;
    let synthetic: &[(&str, &str)] = &[
        ("clean", "add(a: int, b: int) -> int = a + b;\n"),
        (
            "swallower_oob",
            "f(xs: [int]) -> int = xs[0] else #outOfBounds -> -1;\n",
        ),
        (
            "swallower_nf_dbz_wild",
            "f(m: Map[int, int], a: int, b: int) -> int { x = m.get(1) else #notFound -> 0; y = a div b else #divByZero -> 0; z = m.get(2) else _ -> 0; x + y + z }\n",
        ),
        (
            "multi_arm",
            "f(xs: [int]) -> int = xs[0] else { #outOfBounds -> 1, _ -> 2 };\n",
        ),
        (
            "panic_stubs",
            "f() -> int { a = panic(\"x\"); b = unreachable!(); c = trap(); d = todo(); e = unimplemented(); f = #todo; a }\n",
        ),
        (
            "rc2_set",
            "f(xs: [int], st: S) -> [int] { a = xs.set(0, 1) else #outOfBounds -> xs; b = st.arr.set(0, 1) else { #err -> st.arr }; a }\n",
        ),
        (
            "comments_strings_benign",
            "// else #outOfBounds -> 0 panic(\"no\")\n/* nested /* else _ -> 0 */ */\ns = \"else #notFound -> 0 \\\" trap()\";\nt = \"\"\"else #divByZero -> 0\ntodo!()\"\"\";\nf(x: int) -> int = if x > 0 { env.unreachable + 0x1f } else { match x { _ -> 1 } };\n",
        ),
    ];
    for (label, src) in synthetic {
        let r = rust_gate::scan_zed_source(src).counts;
        let z = suite.scan_counts(src)?;
        assert_eq!(
            (r.sw, r.stub, r.rc2, r.total()),
            z,
            "Rust != Zed mismatch on synthetic `{label}`"
        );
    }

    // Bit-identical Rust == Zed parity on real files sampled across all 4 compiler roots.
    let root = repo_root().canonicalize()?;
    let real_samples = [
        "zed/selfhost/benchkit/measure.zed",
        "zed/selfhost/codegen/tree_shake_cg_scc.zed",
        "zed/selfhost/opt/loop_unroll_sound.zed",
        "zed/selfhost/rt/port_io_reason.zed",
        "zed/backend/mlir_llvm/llvm_text.zed",
        "zed/backend/wasm/binary.zed",
        "zed/bootstrap/lexer.zed",
        "zed/bootstrap_full/lexer.zed",
    ];
    let mut matched_real = 0usize;
    for rel in real_samples {
        let p = root.join(rel);
        if !p.exists() {
            continue;
        }
        let src = fs::read_to_string(&p)?;
        let r = rust_gate::scan_zed_source(&src).counts;
        let z = suite.scan_counts(&src)?;
        assert_eq!(
            (r.sw, r.stub, r.rc2, r.total()),
            z,
            "Rust != Zed mismatch on real file `{rel}`"
        );
        matched_real += 1;
    }
    assert!(
        matched_real >= 6,
        "expected >= 6 real compiler files checked, got {matched_real}"
    );

    // Fail-closed --strict-dirs negative controls (every violation category fails closed).
    let tmp = temp_path("strict_ctrl", "");
    let _ = fs::remove_dir_all(&tmp);
    let clean_dir = tmp.join("zed/selfhost/clean_mod");
    fs::create_dir_all(&clean_dir)?;
    fs::write(clean_dir.join("ok.zed"), "id(x: int) -> int = x;\n")?;
    assert_eq!(
        rust_gate::enforce_strict_dirs(&tmp, &["zed/selfhost/clean_mod".into()])?,
        1
    );

    for (tag, bad_src) in [
        (
            "inj_swallower",
            "f(xs: [int]) -> int = xs[0] else #outOfBounds -> 0;\n",
        ),
        ("inj_wild", "f(xs: [int]) -> int = xs[0] else _ -> 0;\n"),
        ("inj_stub", "f() -> int = panic(\"fail\");\n"),
        (
            "inj_rc2",
            "f(xs: [int]) -> [int] = xs.set(0, 1) else #err -> xs;\n",
        ),
    ] {
        let d = tmp.join(format!("zed/selfhost/{tag}"));
        fs::create_dir_all(&d)?;
        fs::write(d.join("bad.zed"), bad_src)?;
        let res = rust_gate::enforce_strict_dirs(&tmp, &[format!("zed/selfhost/{tag}")]);
        assert!(res.is_err(), "tamper `{tag}` MUST fail closed");
    }
    assert!(rust_gate::enforce_strict_dirs(&tmp, &["zed/selfhost/nonexistent".into()]).is_err());

    // Deterministic --report output check.
    let rep1 = rust_gate::format_report(&rust_gate::audit_dirs(&tmp, rust_gate::TARGET_ROOTS)?);
    let rep2 = rust_gate::format_report(&rust_gate::audit_dirs(&tmp, rust_gate::TARGET_ROOTS)?);
    assert_eq!(rep1, rep2, "--report must be byte-for-byte deterministic");
    assert!(rep1.contains("\"total_violations\":") && rep1.contains("Top offenders:"));
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn zero_panic_gate_four_way_parity_and_stripped_elf() -> TestRes {
    let ws = compile_workspace_file(&gate_zed_path(), PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let report =
        verify_unit_differential("zero_panic_four_way", &mut unit, &OracleConfig::default())?;
    assert_eq!(report.max_check_executions, 1);
    assert_eq!(
        (
            report.kernel_canonical.as_str(),
            report.jit_pre_pe_canonical.as_str(),
            report.jit_post_pe_canonical.as_str(),
            report.aot_canonical.as_str()
        ),
        ("int:0", "int:0", "int:0", "int:0")
    );
    let elf_path = temp_path("4way", ".elf");
    let built = build_aot(&unit, &BuildConfig::new(&elf_path))?;
    let bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:0");
    eprintln!(
        "[zero_panic_4way] 4-way=int:0, stripped_elf={} B (< 1 MB), 0 compiler syms",
        bytes.len()
    );
    Ok(())
}

const BENCH_CHUNK: &str =
    "f(xs: [int]) -> [int] { x = xs[0] else #outOfBounds -> 0; xs.set(0, x) else #err -> xs }\n";

struct RtStrFx {
    ctx: RefCell<RtContext>,
    arg: Option<OwnedWord>,
    base_live: u64,
}

impl RtStrFx {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = ctx.heap.alloc_rope_str_owned(&BENCH_CHUNK.repeat(n)).ok();
        let base_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            arg,
            base_live,
        }
    }
}

impl Drop for RtStrFx {
    fn drop(&mut self) {
        if let Some(arg) = self.arg.take() {
            let _ = self.ctx.borrow_mut().heap.release(arg);
        }
    }
}

struct TempDirCorpus {
    root: PathBuf,
    ok: bool,
}

impl TempDirCorpus {
    fn new(file_count: usize) -> Self {
        let root = temp_path("pmu_files", "");
        let sub = root.join("zed/selfhost/bench_dir");
        let _ = fs::remove_dir_all(&root);
        let mut ok = fs::create_dir_all(&sub).is_ok();
        let body = "f(xs: [int]) -> [int] { x = xs[0] else #outOfBounds -> 0; xs.set(0, x) else #err -> xs }\n";
        for i in 0..file_count {
            ok &= fs::write(sub.join(format!("m_{i:04}.zed")), body).is_ok();
        }
        Self { root, ok }
    }
}

impl Drop for TempDirCorpus {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn zero_panic_gate_pmu_linear_scaling_and_negative_controls() -> TestRes {
    // 1. Pure-Zed `scan_zed_source` 1x -> 8x scaling (file size).
    let suite = GateJit::compile()?;
    let sym = suite.sym("scan_zed_source")?;
    let rep_zed = check_scaling("zed_zero_panic_size_linear", 32, 3, RtStrFx::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = fx.arg.as_ref().expect("arg");
        let out = suite
            .jit
            .call_by_name_owned(sym, &mut ctx, &[arg])
            .expect("jit");
        let _ = ctx.heap.release(out);
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (fx.base_live, 0)
        );
        black_box(1u64)
    })?;
    assert_pmu_linear(&rep_zed, BytesExpectation::MustAllocate)?;

    // 2. Rust `scan_zed_source` 1x -> 8x scaling (file size).
    let rep_rust_sz = check_scaling_allocating(
        "rust_zero_panic_size_linear",
        64,
        3,
        |n| BENCH_CHUNK.repeat(n),
        |src| {
            let c = rust_gate::scan_zed_source(black_box(src)).counts;
            black_box(c.total())
        },
    )?;
    assert_pmu_linear(&rep_rust_sz, BytesExpectation::MustAllocate)?;

    // 3. Rust `audit_dirs` 1x -> 8x scaling (file count).
    let rep_rust_cnt = check_scaling_allocating(
        "rust_zero_panic_count_linear",
        16,
        3,
        TempDirCorpus::new,
        |corpus| {
            assert!(corpus.ok);
            let r = rust_gate::audit_dirs(black_box(&corpus.root), &["zed/selfhost/bench_dir"])
                .expect("audit");
            black_box(r.totals.total())
        },
    )?;
    assert_pmu_linear(&rep_rust_cnt, BytesExpectation::MustAllocate)?;

    // 4. Fail-closed PMU negative controls: O(N^2) work + unexpected allocation.
    let quad = check_scaling(
        "zp_neg_ctrl_quadratic",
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
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "zp_neg_ctrl_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
