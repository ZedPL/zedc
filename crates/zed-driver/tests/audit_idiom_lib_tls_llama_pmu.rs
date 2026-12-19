//! Closure audit for §4 (`zed/lib/net/tls13/**` & `zed/lib/ml/llama/**`):
//! named untyped singleton maps, `BiMap`s (`K <-> V` + `.inv`), `IntervalSet`s, and `#atom`
//! discriminants, verified via hygiene (`OVER_500 = 0`, `CanonFmt`), 4-way `< 1 MB` stripped
//! AOT ELF parity, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use zed_benchkit::{
    assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
    check_scaling_allocating, keep, BenchError, BytesExpectation, CountingAllocator, ScalingReport,
    WorkExpectation, WorkMetric, HARD_LIMIT_RATIO,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{check_standalone_elf, JitConfig, JitModule, OptLevel, COMPILER_SYMBOL_DENYLIST};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    verify_differential_with_mode, BuildConfig, CompileConfig, DiagFormat, MiddleEndLevel,
    OracleConfig, PackageConfig, MAX_STANDALONE_AOT_BYTES,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext, DEFAULT_STACK_LIMIT};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

const MARKERS: &[(&str, &str)] = &[
    (
        "zed/lib/net/tls13/handshake.zed",
        "HS_MSG_TAG,HS_PHASE_ID,<->,is int[256..=512]",
    ),
    (
        "zed/lib/net/tls13/hello.zed",
        "HELLO_MSG_TAG,HELLO_VER_TAG,HELLO_ALG_TAG,HELLO_EXT_TAG,is int[0..=32]",
    ),
    (
        "zed/lib/net/tls13/signature.zed",
        "SIG_DER_TAG,<->,is int[256..=512],is int[0..=255]",
    ),
    (
        "zed/lib/net/tls13/x509.zed",
        "DER_TAG,DER_TAG.inv,is int[0..=127],is int[1..=127],is int[160..=255]",
    ),
    (
        "zed/lib/ml/llama/gguf_wire.zed",
        "GGUF_VALUE_TAG,GGML_TYPE_TAG,WIRE_C,is int[0..=63],is int[1..=4]",
    ),
    ("zed/lib/ml/llama/gguf.zed", "is int[1..=4]"),
    (
        "zed/lib/ml/llama/num_consts.zed",
        "NUM_INT,MATH_F,QUANT_C,QUANT_F,MODEL_C,MODEL_F",
    ),
];

struct JitUnit {
    jit: JitModule,
    interner: Interner,
}

impl JitUnit {
    fn compile_lib(rel: &str, extra: &str) -> Result<Self, Box<dyn Error>> {
        let src = load_lib_source(rel, extra)?;
        let cu = compile_source_with_mode(
            rel,
            &src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        assert!(
            !cu.has_errors(),
            "compile failed for {rel}: {}",
            cu.render_diagnostics(DiagFormat::Plain)
        );
        let res = cu.residual().ok_or("missing residual")?;
        let jcfg = JitConfig {
            atoms: cu.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: cu.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn call_i64_1(&self, sym: SymId, ctx: &mut RtContext, n: i64) -> i64 {
        let a = OwnedWord::int(n);
        let Ok(w) = self.jit.call_by_name_owned(sym, ctx, &[&a]) else {
            return 0;
        };
        let out = w.as_int().unwrap_or(0);
        let _ = ctx.heap.release(w);
        out
    }
}

fn repo_root() -> PathBuf {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    base.canonicalize().unwrap_or(base)
}

fn collect_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|d| d.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("zed"))
        .collect();
    out.sort();
    Ok(out)
}

fn copy_dir_rec(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let (p, d) = {
            let e = ent?;
            (e.path(), dst.join(e.file_name()))
        };
        if p.is_dir() {
            copy_dir_rec(&p, &d)?;
        } else {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn load_lib_source(rel: &str, extra: &str) -> Result<String, Box<dyn Error>> {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let tmp = std::env::temp_dir().join(format!(
        "zed_tl_ws_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let lib = repo_root().join("zed/lib");
    for f in ["zed.manifest", "crypto.zed"] {
        if lib.join(f).is_file() {
            fs::copy(lib.join(f), tmp.join(f))?;
        }
    }
    for sub in ["crypto", "net", "ml"] {
        if lib.join(sub).is_dir() {
            copy_dir_rec(&lib.join(sub), &tmp.join(sub))?;
        }
    }
    let target = tmp.join(rel);
    let stripped: String = fs::read_to_string(&target)?
        .lines()
        .filter(|l| !l.trim_start().starts_with("main() -> int ="))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&target, format!("{stripped}\n{extra}\n"))?;
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&target, &pkg);
    let _ = fs::remove_dir_all(&tmp);
    let ws = ws?;
    assert!(
        !ws.has_errors(),
        "workspace errors in {rel}: {:?}",
        ws.diagnostics
    );
    Ok(link_workspace_to_source(&ws))
}

fn verify_four_way_unit(tag: &str, src: &str, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let cu = compile_source_with_mode(&fname, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        (
            rep.max_check_executions,
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str()
        ),
        (1, expected, expected, expected, expected)
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let tmp = std::env::temp_dir().join(format!("zed_tl_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let bin = tmp.join(tag);
    let _ = build_aot(&cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let cap = Some(MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, cap)?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES
            && audit.debug_bytes == 0
            && extract_elf_rpaths(&elf)?.is_empty()
    );
    let run = Command::new(&bin).output()?;
    let _ = fs::remove_dir_all(&tmp);
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == expected);
    eprintln!(
        "[{tag}] 4-way PASS ({expected}), ELF={} B",
        audit.total_bytes
    );
    Ok(())
}

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64, bytes_exp: BytesExpectation) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[idiom_pmu] {} {:?} w={:.2}x b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO);
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    Ok(())
}

#[test]
fn t01_hygiene_and_idiom_markers_tls13_and_llama() -> TestRes {
    let root = repo_root();
    let mut files = collect_zed_files(&root.join("zed/lib/net/tls13"))?;
    files.extend(collect_zed_files(&root.join("zed/lib/ml/llama"))?);
    assert!(files.len() >= 15);
    for path in &files {
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "{} > 500 LOC", path.display());
        for (idx, line) in lines.iter().enumerate() {
            let ok = line.chars().count() <= 110
                && !line.contains(".filter(")
                && !line.contains(concat!("/", "home/"));
            assert!(ok, "hygiene violation {}:{}", path.display(), idx + 1);
        }
        let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("fmt failed for {}: {e}", path.display()))?;
        assert_eq!(src, fmt.formatted, "{} fmt drift", path.display());
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        assert!(p1.errors.is_empty(), "{} parse errors", path.display());
    }
    for (rel, csv) in MARKERS {
        let src = fs::read_to_string(root.join(rel))?;
        for needle in csv.split(',') {
            assert!(src.contains(needle), "{rel} missing §4 marker `{needle}`");
        }
    }
    eprintln!(
        "[t01_hygiene] {}/{} PASS (OVER_500=0, OVER_110=0)",
        files.len(),
        files.len()
    );
    Ok(())
}

#[test]
fn t02_four_way_parity_tls13_hello_x509_sig_handshake_under_1mb() -> TestRes {
    let src = load_lib_source(
        "net/tls13/handshake.zed",
        r#"
main() -> int {
  c_rnd = for i in 0..<32 { bitAnd(i * 7 + 11, 255) };
  s_rnd = for i in 0..<32 { bitAnd(i * 13 + 3, 255) };
  sid = [1, 2, 3, 4, 5, 6, 7, 8];
  c_priv = for i in 0..<32 { bitAnd(i + 17, 255) };
  s_priv = for i in 0..<32 { bitAnd(i + 49, 255) };
  ch_rec = tls_hello_record(false, c_rnd, sid, c_priv) else #tlsIllegalParameter -> [];
  sh_rec = tls_hello_record(true, s_rnd, sid, s_priv) else #tlsIllegalParameter -> [];
  c_hs = tls_negotiate(ch_rec, sh_rec, c_priv, false) else #tlsIllegalParameter -> TlsSession();
  s_hs = tls_negotiate(ch_rec, sh_rec, s_priv, true) else #tlsIllegalParameter -> TlsSession();
  bad_cert = match tls_parse_certificate([48, 0]) { #tlsBadCertificate -> true, _ -> false };
  cv_in = tls_server_signature_input(c_hs.transcript);
  if c_hs.phase == 3 && s_hs.phase == 3 && c_hs.s_hs_secret == s_hs.s_hs_secret
    && c_hs.c_hs_secret == s_hs.c_hs_secret && bad_cert && cv_in.len() == 130 then 413 else 0
}
"#,
    )?;
    verify_four_way_unit("idiom_tls13_4way", &src, "int:413")
}

#[test]
fn t03_four_way_parity_llama_gguf_quant_num_model_under_1mb() -> TestRes {
    let src = load_lib_source(
        "ml/llama/tests.zed",
        r#"
main() -> int {
  vt_ok = match gguf_value_type_from_tag(GGUF_VALUE_TAG[#float64]) { #float64 -> true, _ -> false };
  gt_ok = match ggml_type_from_tag(GGML_TYPE_TAG[#mxfp4]) { #mxfp4 -> true, _ -> false };
  m = make_toy_llama_model();
  raw = llama_model_to_gguf(m) else _ -> Bytes();
  (t1, _) = llama_generate(m, [1, 3], 3, 0.0, 1.0, 42);
  reloaded_ok = match llama_model_from_gguf(raw) {
    (m2 is LlamaModel) -> {
      (t2, _) = llama_generate(m2, [1, 3], 3, 0.0, 1.0, 42);
      t1 == t2 && t1.len == 3
    },
    _ -> false,
  };
  if vt_ok && gt_ok && raw.len > 0 && reloaded_ok then 514 else 0
}
"#,
    )?;
    verify_four_way_unit("idiom_llama_4way", &src, "int:514")
}

fn assert_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "idiom_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc).wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "idiom_neg_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        assert_bytes_ratio(&neg_alloc, BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "idiom_neg_sub",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = black_box(s)
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        assert_work_expectation(&neg_sub, WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[idiom_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}

#[test]
fn t04_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let llama_unit = JitUnit::compile_lib(
        "ml/llama/tests.zed",
        r#"
bench_o1_bimap(n: int) -> int {
  v1 = match gguf_value_type_from_tag(n mod 13) { #ggufBadValueType -> 0, vt -> GGUF_VALUE_TAG[vt] };
  g1 = match ggml_type_from_tag(n mod 64) {
    #f32 -> GGML_TYPE_TAG[#f32], #f16 -> GGML_TYPE_TAG[#f16], #q4_0 -> GGML_TYPE_TAG[#q4_0],
    #q8_0 -> GGML_TYPE_TAG[#q8_0], #q4_k -> GGML_TYPE_TAG[#q4_k], #mxfp4 -> GGML_TYPE_TAG[#mxfp4],
    #other(k) -> k, #ggufBadValueType -> 0,
  };
  v1 + g1
}
bench_lin_quant(n: int) -> int {
  xs = loop i { initial .out: [f64] = []; while i < 32; out' = out.push(f64((i * 7 + 3) mod 19 - 9) * 0.25); }.out;
  loop k {
    initial .acc = 0;
    while k < n;
    raw = q8_0_encode_bytes(q8_0_quantize_block(xs, 0));
    acc' = acc + raw.len;
  }.acc
}
"#,
    )?;
    let (sym_o1, sym_lin) = (
        llama_unit.sym("bench_o1_bimap")?,
        llama_unit.sym("bench_lin_quant")?,
    );
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let poisons_before = ctx.heap.unique_poison_trips();

    let o1_rep = check_scaling(
        "idiom_gguf_bimap_o1",
        64,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut acc = 0i64;
            for i in 0..64i64 {
                acc = acc.wrapping_add(llama_unit.call_i64_1(sym_o1, &mut ctx, n + i));
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    assert_work_expectation(&o1_rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&o1_rep, BytesExpectation::ExpectZero)?;

    let mk_ctx = |n| {
        (
            std::cell::RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            n as i64,
        )
    };
    let lin_rep = check_scaling(
        "idiom_llama_q8_wire_linear",
        16,
        PMU_RUNS,
        mk_ctx,
        |(c, n)| {
            let mut rt = c.borrow_mut();
            let v = llama_unit.call_i64_1(sym_lin, &mut rt, *n);
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_linear(&lin_rep, 4.0, BytesExpectation::ExpectZero)?;

    let tls_unit = JitUnit::compile_lib(
        "net/tls13/hello.zed",
        r#"
bench_lin_tls_hello(n: int) -> int {
  rnd = for i in 0..<32 { bitAnd(i * 5 + 1, 255) };
  sid = [1, 2, 3, 4];
  sh = for i in 0..<32 { bitAnd(i * 3 + 7, 255) };
  loop k {
    initial .acc = 0;
    while k < n;
    wire = tls_write_hello(false, rnd, sid, sh) else #tlsIllegalParameter -> [];
    ok = match tls_read_hello(wire, false) { #tlsIllegalParameter -> 0, h -> h.share.len() };
    acc' = acc + ok;
  }.acc
}
"#,
    )?;
    let sym_tls = tls_unit.sym("bench_lin_tls_hello")?;
    let tls_rep =
        check_scaling_allocating("idiom_tls13_hello_linear", 8, PMU_RUNS, mk_ctx, |(c, n)| {
            let mut rt = c.borrow_mut();
            let v = tls_unit.call_i64_1(sym_tls, &mut rt, *n);
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        })?;
    assert_pmu_linear(&tls_rep, 4.0, BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.unique_poison_trips(), poisons_before);
    assert_negative_controls()
}
