//! Tiny-Binary AOT Runtime Archive Pruning (`perf/rt-archive-tiny-elf-prune`):
//! - Representative scalar, array, string, and grammar stripped AOT ELF size & hygiene audits
//!   (`0` compiler symbols, `0` debug bytes, `0` RPATHs, `< 1 MB` + tight per-category ceilings)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`,
//!   `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`)
//! - Core-0 hardware-PMU `1x -> 8x` scaling (`MustAllocate` + `ExpectZero`) and fail-closed
//!   negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES,
    MiddleEndLevel, OracleConfig, PortCaps, build_aot, compile_source_with_mode,
    verify_cli_differential_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_tiny_elf_prune_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const SCALAR_SRC: &str = r#"
mix_bits(n: int) -> int {
    loop {
        initial .acc = n;
        initial i = 0;
        while i < 16;
        a = bitXor(acc, i * 31 + 7);
        b = shl(bitAnd(acc, 255), 2);
        c = shr(acc, 1);
        acc' = bitOr(a + b - c, 3) + (-i);
        i' = i + 1;
    }.acc
}

main(m: MainArgs) -> int {
    argc = m.args.len();
    flag = !(argc == 999);
    base = mix_bits(argc + 42);
    f = f64(argc + 3);
    bonus = if flag && (f * 1.5 > 2.0) { 10 } else { 0 };
    base + bonus
}
"#;

const SCALAR_PURE_SRC: &str = r#"
step(x: int) -> int = bitXor(x, 13) + bitAnd(x, 15) - shr(x, 1);

main() -> int {
    loop {
        initial .s = 100;
        initial i = 0;
        while i < 24;
        s' = step(s + i) + (-i);
        i' = i + 1;
    }.s
}
"#;

const ARRAY_SRC: &str = r#"
main(m: MainArgs) -> int {
    n = m.args.len() + 8;
    xs = loop {
        initial .arr: [int] = [];
        initial i = 0;
        while i < n;
        arr' = arr.push(i * 3 + 1);
        i' = i + 1;
    }.arr;
    loop {
        initial .sum = 0;
        initial j = 0;
        while j < xs.len();
        v = xs[j] else #outOfBounds -> 0;
        sum' = sum + v;
        j' = j + 1;
    }.sum
}
"#;

const STRING_SRC: &str = r#"
main(m: MainArgs) {
    arg = m.args[1] else #outOfBounds -> "zed";
    joined = "[" ++ arg ++ ":" ++ arg ++ "]";
    m.stdout <- joined;
    m.stdout <- "\n";
}
"#;

const GRAMMAR_SRC: &str = r#"
struct TokGram grammar {
    tok: ("alpha" | "beta")
}

main(m: MainArgs) -> int {
    arg = m.args[1] else #outOfBounds -> "alpha";
    out = match TokGram.parseText(arg) {
        #syntaxError(_) -> "",
        v -> TokGram.serializeText(v),
    };
    if out == arg { 1 } else { 0 }
}
"#;

fn has_rpath_entry(exe: &Path) -> Result<bool, Box<dyn Error>> {
    let out = Command::new("readelf").args(["-d"]).arg(exe).output()?;
    if !out.status.success() {
        return Ok(false);
    }
    let text = String::from_utf8_lossy(&out.stdout);
    Ok(text
        .lines()
        .any(|line| line.contains("(RPATH)") || line.contains("(RUNPATH)")))
}

fn build_and_audit_elf(
    tag: &str,
    src: &str,
    max_bytes: u64,
    cli_args: Option<&[&str]>,
) -> Result<u64, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.path().join(tag);
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "[{tag}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let mut bcfg = BuildConfig::new(exe);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.output_mode = AotOutputMode::PrintResult;
    bcfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let size = bytes.len() as u64;
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(max_bytes))?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(
        !has_rpath_entry(&built.binary.path)?,
        "[{tag}] ELF has RPATH/RUNPATH"
    );
    eprintln!(
        "[tiny_elf_prune] {tag:18} stripped={size:7} B ({:.1} KiB) text={} B rodata={} B",
        size as f64 / 1024.0,
        audit.text_bytes,
        audit.rodata_bytes,
    );

    if let Some(argv) = cli_args {
        let rep =
            verify_cli_differential_with_mode(tag, src, argv, &OracleConfig::default(), DotAssign)?;
        let run = Command::new(&built.binary.path).args(&argv[1..]).output()?;
        assert_eq!(
            run.status.code(),
            Some(rep.exit_code),
            "[{tag}] exit mismatch"
        );
        assert_eq!(run.stdout, rep.aot_stdout, "[{tag}] stdout mismatch");
        assert_eq!(run.stderr, rep.aot_stderr, "[{tag}] stderr mismatch");
    } else {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        let run = Command::new(&built.binary.path).output()?;
        assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
        assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    }

    if cli_args.is_none() {
        for level in [MiddleEndLevel::Off, MiddleEndLevel::Release] {
            let u = compile_source_with_mode(
                &format!("{tag}_{level:?}.zed"),
                src,
                CompileConfig::at(level),
                DotAssign,
            )?;
            assert!(!u.has_errors(), "[{tag}] compile error at {level:?}");
            let res = u.residual().ok_or("missing residual ZIR")?;
            let jit = JitModule::compile(
                &res.residual_module,
                &res.residual_rc_plan,
                JitConfig {
                    atoms: u.atoms,
                    opt_level: OptLevel::Speed,
                    ..JitConfig::default()
                },
            )?;
            let main_sym = u.interner.get("main").ok_or("missing main")?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leak at {level:?}");
        }
    }
    Ok(size)
}

#[test]
fn tiny_elf_01_four_way_parity_and_size_audit() -> TestRes {
    let s_cli = build_and_audit_elf(
        "scalar_bitwise",
        SCALAR_SRC,
        MAX_STANDALONE_AOT_BYTES,
        Some(&["./scalar_bitwise", "x"]),
    )?;
    let s_pure = build_and_audit_elf(
        "scalar_pure",
        SCALAR_PURE_SRC,
        MAX_STANDALONE_AOT_BYTES,
        None,
    )?;
    let s_arr = build_and_audit_elf(
        "array_ops",
        ARRAY_SRC,
        MAX_STANDALONE_AOT_BYTES,
        Some(&["./array_ops", "a", "b"]),
    )?;
    let s_str = build_and_audit_elf(
        "string_ops",
        STRING_SRC,
        MAX_STANDALONE_AOT_BYTES,
        Some(&["./string_ops", "hello"]),
    )?;
    let s_gram = build_and_audit_elf(
        "grammar_parse",
        GRAMMAR_SRC,
        MAX_STANDALONE_AOT_BYTES,
        Some(&["./grammar_parse", "beta"]),
    )?;
    assert!(s_cli > 0 && s_pure > 0 && s_arr > 0 && s_str > 0 && s_gram > 0);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[tiny_elf_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

struct JitRunner {
    jit: JitModule,
    run_sym: zed_intern::SymId,
    n: i64,
    ctx: RefCell<RtContext>,
}

fn make_jit_runner(src: &str, n: usize) -> Result<JitRunner, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "pmu_case.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let run_sym = unit.interner.get("run").ok_or("missing run")?;
    Ok(JitRunner {
        jit,
        run_sym,
        n: n as i64,
        ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
    })
}

const PMU_SCALAR_SRC: &str = r#"
run(n: int) -> int {
    loop {
        initial .acc = 17;
        initial i = 0;
        while i < n;
        acc' = bitXor(acc, i * 31 + 7) + shl(bitAnd(acc, 255), 2) - shr(acc, 1);
        i' = i + 1;
    }.acc
}
main() -> int = run(10);
"#;

const PMU_ARRAY_SRC: &str = r#"
run(n: int) -> int {
    xs = loop {
        initial .arr: [int] = [];
        initial i = 0;
        while i < n;
        arr' = arr.push(i * 3 + 1);
        i' = i + 1;
    }.arr;
    xs.len()
}
main() -> int = run(10);
"#;

#[test]
fn tiny_elf_02_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_scalar = check_scaling(
        "scalar_bitwise_1x_to_8x",
        2_000,
        16_000,
        |n| make_jit_runner(PMU_SCALAR_SRC, n).ok(),
        |runner| {
            if let Some(r) = runner {
                let mut ctx = r.ctx.borrow_mut();
                if let Ok(w) =
                    r.jit
                        .call_by_name_owned(r.run_sym, &mut ctx, &[&OwnedWord::int(r.n)])
                {
                    black_box(w.as_raw_word());
                    let _ = ctx.heap.release(w);
                }
                assert_eq!(ctx.heap.live_objects(), 0);
            }
        },
    )?;
    assert_linear(&rep_scalar, BytesExpectation::ExpectZero)?;

    let rep_arr = check_scaling(
        "array_push_1x_to_8x",
        500,
        4_000,
        |n| make_jit_runner(PMU_ARRAY_SRC, n).ok(),
        |runner| {
            if let Some(r) = runner {
                let mut ctx = r.ctx.borrow_mut();
                if let Ok(w) =
                    r.jit
                        .call_by_name_owned(r.run_sym, &mut ctx, &[&OwnedWord::int(r.n)])
                {
                    black_box(w.as_raw_word());
                    let _ = ctx.heap.release(w);
                }
                assert_eq!(ctx.heap.live_objects(), 0);
            }
        },
    )?;
    assert_linear(&rep_arr, BytesExpectation::MustAllocate)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    let err_w = quad.and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {err_w:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control did not fail closed"
    );
    let zero_rep = check_scaling(
        "neg_ctrl_zero_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(i ^ 0x55);
            }
            black_box(s);
        },
    )?;
    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "MustAllocate negative control did not fail closed"
    );
    assert!(check_standalone_elf(b"not-an-elf", COMPILER_SYMBOL_DENYLIST, Some(1024)).is_err());
    Ok(())
}
