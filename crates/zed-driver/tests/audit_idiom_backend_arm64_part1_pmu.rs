//! Idiomatic zero-magic audit for `zed/backend/arm64_full/{encode,encode_ext,decode,ir,ir_cfg_verify,lib}.zed`:
//! zero bare magic constants/discriminants, `OVER_500 = 0`, 0-drift `zedc fmt --check`, 4-way
//! differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols/DWARF/RPATH,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), bit-exact 76-opcode round-trip + bit-flip
//! bijection, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TARGET_FILES: [&str; 6] = [
    "zed/backend/arm64_full/encode.zed",
    "zed/backend/arm64_full/encode_ext.zed",
    "zed/backend/arm64_full/decode.zed",
    "zed/backend/arm64_full/ir.zed",
    "zed/backend/arm64_full/ir_cfg_verify.zed",
    "zed/backend/arm64_full/lib.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_a64_p1_{tag}_{}_{id}", std::process::id()));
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_arm64_lib() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/backend/arm64_full/lib.zed");
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "arm64_full/lib.zed: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn link_arm64_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join("zed/backend/arm64_full");
    for ent in fs::read_dir(&src_dir)? {
        let ent = ent?;
        let p = ent.path();
        if p.is_file() {
            fs::copy(&p, dir.0.join(ent.file_name()))?;
        }
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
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

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::int(n);
        self.jit
            .call_func_owned(fid, ctx, &[&arg])
            .map_err(|e| format!("setup failed: {e:?}").into())
    }

    fn call0(&self, fid: FuncId, ctx: &mut RtContext) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[]).ok(), ctx)
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

fn run_alloc_pmu(u: &JitBench, (mk_fn, run_fn, tag): (&str, &str, &str), n1: usize) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_in = u.build(f_mk, &mut check_ctx, n1 as i64)?;
    let out = u.call_w(f_run, &mut check_ctx, &check_in);
    assert!(out > 0, "{tag}: expected positive result, got {out}");
    check_ctx.heap.release(check_in)?;
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let inp = u
                .build(f_mk, &mut c, n as i64)
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, inp)
        },
        |(mut c, inp)| {
            let v = u.call_w(f_run, &mut c, &inp);
            let _ = c.heap.release(inp);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_01_hygiene_zero_magic_numbers_loc_and_format() -> TestRes {
    for rel in TARGET_FILES {
        let src = fs::read_to_string(repo_root().join(rel))?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(src, fmt.formatted, "{rel}: zedc fmt --check drift");
        assert!(!fmt.changed, "{rel}: formatter reported change");
    }
    let enc = fs::read_to_string(repo_root().join("zed/backend/arm64_full/encode.zed"))?;
    assert!(enc.contains("local MOV_OPC =") && enc.contains("<->"));
    let enc_ext = fs::read_to_string(repo_root().join("zed/backend/arm64_full/encode_ext.zed"))?;
    assert!(enc_ext.contains("local POS =") && enc_ext.contains("<->"));
    let dec = fs::read_to_string(repo_root().join("zed/backend/arm64_full/decode.zed"))?;
    assert!(dec.contains("local DEC_GRP =") && !dec.contains("is int[0..=4294967295]"));
    let ir = fs::read_to_string(repo_root().join("zed/backend/arm64_full/ir.zed"))?;
    assert!(ir.contains("RT_SYM =") && !ir.contains("rt_sym_rc_inc() -> int = 1000"));
    let cfg = fs::read_to_string(repo_root().join("zed/backend/arm64_full/ir_cfg_verify.zed"))?;
    assert!(cfg.contains("local CFG_SENT =") && cfg.contains("local WIPE_ST ="));
    let lib = fs::read_to_string(repo_root().join("zed/backend/arm64_full/lib.zed"))?;
    assert!(lib.contains("local OBJ_HDR =") && !lib.contains("[0, 0, 0, 148, 192, 3, 95, 214]"));
    Ok(())
}

#[test]
fn test_02_four_way_arm64_part1_parity_and_sub_1mb_elf() -> TestRes {
    // Full 31-module core self-check via JIT with live_objects() == 0.
    let lib_src = link_arm64_lib()?;
    let core_bench = JitBench::compile("arm64_core_self_check", &lib_src)?;
    let f_core = core_bench.fid("main")?;
    let mut c_core = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(core_bench.call0(f_core, &mut c_core), 1_111_111_680);
    assert_eq!(c_core.heap.live_objects(), 0);
    assert_eq!(c_core.heap.unique_poison_trips(), 0);

    // 4-way differential parity + stripped AOT ELF (< 1 MB, 0 compiler symbols, 0 RPATH)
    // exercising all 6 refactored Part-1 modules (encode, encode_ext, decode, ir, ir_cfg_verify, lib).
    let p1_src = link_arm64_driver(
        "arm64_part1_4way",
        "import decode.{decode_word};\n\
         import encode.{encode_inst};\n\
         import ir.{rt_sym_rc_inc, validate_ir_func};\n\
         import lib.{probe_bitflip_bijection, verify_all_roundtrips};\n\
         import programs.{prog_theta_fact};\n\
         main() -> int {\n\
           rt = verify_all_roundtrips();\n\
           ir_ok = if validate_ir_func(prog_theta_fact()) == 0 then 1 else 0;\n\
           w = encode_inst(decode_word(2332033024));\n\
           bj = if probe_bitflip_bijection(w) == w then 1 else 0;\n\
           rt * 10000 + ir_ok * 1000 + bj * 100 + (rt_sym_rc_inc() mod 100)\n\
         }\n",
    )?;
    assert_4way_and_clean_elf("arm64_part1_4way", &p1_src, "int:901100")
}

#[test]
fn test_03_bit_exact_76_opcodes_and_bitflip_bijection() -> TestRes {
    let src = link_arm64_driver(
        "arm64_biject",
        "import lib.{emit_all_76_sample_words, probe_bitflip_bijection, verify_all_roundtrips};\n\
         import isa_tiers.{gi};\n\
         check_76_and_flips() -> int {\n\
           rt = verify_all_roundtrips();\n\
           ws = emit_all_76_sample_words();\n\
           ok = loop i {\n\
             initial .cnt = 0;\n\
             while i < ws.len;\n\
             w = gi(ws, i, -1);\n\
             exact = w >= 0 && probe_bitflip_bijection(w) == w;\n\
             flips_ok = loop b {\n\
               initial .fok = exact;\n\
               while b < 32 && fok;\n\
               fw = bitXor(w, shl(1, b));\n\
               re = probe_bitflip_bijection(fw);\n\
               if re != -1 && re != fw { fok' = false; };\n\
             }.fok;\n\
             if flips_ok { cnt' = cnt + 1; };\n\
           }.cnt;\n\
           rt * 1000 + ok\n\
         }\n\
         main() -> int = check_76_and_flips();\n",
    )?;
    let bench = JitBench::compile("arm64_biject", &src)?;
    let f_main = bench.fid("main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let got = bench.call0(f_main, &mut ctx);
    assert_eq!(
        got, 90_076,
        "expected 90 roundtrips and 76/76 bit-flip bijections"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let lib_src = link_arm64_lib()?;
    let bench = JitBench::compile("arm64_pmu", &lib_src)?;

    let f_o1 = bench.fid("bench_o1_isa_dit")?;
    let mut c_o1 = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_o1 = check_scaling(
        "arm64_o1_isa_dit",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_i64;
            for i in 0..380 {
                acc ^= bench.call_n(f_o1, &mut c_o1, (n + i) as i64);
            }
            black_box(acc)
        },
    )?;
    assert_eq!(c_o1.heap.live_objects(), 0);
    assert_eq!(c_o1.heap.unique_poison_trips(), 0);
    assert_pmu(
        &rep_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let f_enc = bench.fid("bench_encode_decode")?;
    let mut c_enc = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_enc = check_scaling(
        "arm64_encode_decode",
        76,
        5,
        |n| n,
        |&n| black_box(bench.call_n(f_enc, &mut c_enc, n as i64)),
    )?;
    assert_eq!(c_enc.heap.live_objects(), 0);
    assert_eq!(c_enc.heap.unique_poison_trips(), 0);
    assert_pmu(
        &rep_enc,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        9.0,
    )?;

    run_alloc_pmu(
        &bench,
        (
            "bench_build_diamond_cfg",
            "bench_validate_dag_cfg",
            "arm64_validate_diamond_cfg",
        ),
        16,
    )?;
    run_alloc_pmu(
        &bench,
        (
            "bench_build_cfg",
            "bench_lower_and_emit",
            "arm64_lower_emit",
        ),
        16,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_zero_fail = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_zero_fail.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let no_alloc_fail = check_scaling(
        "neg_missing_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = black_box(s)
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(i as u64);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        no_alloc_fail.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        no_alloc_fail.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
