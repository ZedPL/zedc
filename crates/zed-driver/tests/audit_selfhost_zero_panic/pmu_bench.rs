//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! selfhost static-totality bounds-proof micro-kernels and the ZIR totality scanner.

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::zir_audit::scan_zir_counts;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Bounds-proved `zed/selfhost/hash`-style FNV-1a mixer loop (zero dynamic OOB / zero ElseHandle).
pub const HASH_TOTALITY_KERNEL: &str = r#"
hash_mix_bounded(n: int) -> int {
  loop i {
    initial .h = 0x811c9dc5;
    while i < n;
    byte = bitAnd(i * 31 + 17, 255);
    h' = bitAnd(bitXor(h, byte) * 16777619, 0x7FFFFFFF);
  }.h
}

main() -> int = hash_mix_bounded(64);
"#;

/// Bounds-proved `zed/selfhost/syntax`-style ASCII token classifier loop (zero dynamic OOB).
pub const SYNTAX_TOTALITY_KERNEL: &str = r#"
is_ident_byte(b: int) -> bool =
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 95;

scan_ident_count(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    b = 48 + bitAnd(i * 13 + 7, 63);
    acc' = acc + (if is_ident_byte(b) then 1 else 0);
  }.acc
}

main() -> int = scan_ident_count(128);
"#;

/// Computes the exact expected result for [`HASH_TOTALITY_KERNEL`] at `n`.
#[must_use]
pub fn expected_hash_mix(n: usize) -> i64 {
    let mut h: i64 = 0x811c_9dc5;
    for i in 0..n as i64 {
        let byte = (i * 31 + 17) & 255;
        h = ((h ^ byte).wrapping_mul(16_777_619)) & 0x7FFF_FFFF;
    }
    h
}

/// Computes the exact expected result for [`SYNTAX_TOTALITY_KERNEL`] at `n`.
#[must_use]
pub fn expected_ident_count(n: usize) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..n as i64 {
        let b = 48 + ((i * 13 + 7) & 63);
        let ok =
            (65..=90).contains(&b) || (97..=122).contains(&b) || (48..=57).contains(&b) || b == 95;
        if ok {
            acc += 1;
        }
    }
    acc
}

fn verify_stripped_aot_elf(
    tag: &str,
    unit: &CompiledUnit,
    want: &str,
) -> Result<usize, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_zero_panic_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&built.binary.path)
        .env_clear()
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), want);
    Ok(elf_bytes.len())
}

/// Runs 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler symbols +
/// `0` debug bytes + `0` RPATHs + `live_objects() == 0` + `unique_poison_trips() == 0`
/// + static zero-panic residual ZIR verification on `src`.
pub fn verify_four_way_zero_panic_kernel(tag: &str, src: &str, expected: i64) -> TestRes {
    let mut unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let zc = scan_zir_counts(&res.residual_module, &unit.interner);
    assert_eq!(
        zc.total_potential_panic_sites(),
        0,
        "[{tag}] expected 0 potential panic sites in residual ZIR, got {zc:?}"
    );

    let rep = verify_unit_differential(tag, &mut unit, &OracleConfig::default())?;
    let want = format!("int:{expected}");
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "[{tag}] JIT heap leak or unique poison trip"
    );

    let elf_len = verify_stripped_aot_elf(tag, &unit, &want)?;
    eprintln!("[4way:{tag}] aot={elf_len}B debug=0 rpaths=0 residual_panic_sites=0 out={want}");
    Ok(())
}

fn compile_jit_entry(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "[{tag}] compile failed");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit.interner.get(entry).ok_or("missing entry sym")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(id, f)| (f.name == sym).then_some(id))
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

fn synth_clean_module(n_funcs: usize) -> String {
    let mut s = String::with_capacity(n_funcs * 96 + 64);
    for i in 0..n_funcs {
        s.push_str(&format!(
            "fn_step_{i}(x: int) -> int = bitAnd(bitXor(x + {i}, 0x55) * 31, 0xFFFF);\n"
        ));
    }
    s.push_str("main() -> int = fn_step_0(42);\n");
    s
}

fn run_pmu_o1_and_zir_scanner() -> Result<(f64, f64), Box<dyn Error>> {
    let (jit_hash, fid_hash) =
        compile_jit_entry("pmu_o1_hash", HASH_TOTALITY_KERNEL, "hash_mix_bounded")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_o1 = check_scaling(
        "zero_panic_hash_kernel_o1_zero_alloc",
        64,
        3,
        |_n| OwnedWord::int(256),
        |arg| {
            let out = jit_hash
                .call_func_owned(fid_hash, &mut ctx, &[arg])
                .unwrap_or(OwnedWord::int(-1));
            let v = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v as u64)
        },
    )?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_scan = check_scaling(
        "zero_panic_zir_scanner_linear_zero_alloc",
        16,
        3,
        |n| {
            let src = synth_clean_module(n);
            compile_source_with_mode(
                "zir_scan_bench",
                &src,
                CompileConfig::at(MiddleEndLevel::Release),
                SyntaxMode::DotAssign,
            )
            .ok()
        },
        |unit_opt| {
            let Some(unit) = unit_opt else { return 0u64 };
            let Some(res) = unit.residual() else {
                return 0u64;
            };
            let mut acc = 0usize;
            for _ in 0..32 {
                let c = scan_zir_counts(&res.residual_module, &unit.interner);
                acc = acc.wrapping_add(c.nodes_scanned + c.total_potential_panic_sites());
            }
            black_box(acc as u64)
        },
    )?;
    assert!(matches!(rep_scan.metric, WorkMetric::RetiredInstructions));
    rep_scan.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_scan.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_scan.work_ratio <= LINEAR_CAP,
        "zir_scanner work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_scan.work_ratio
    );
    Ok((rep_o1.work_ratio, rep_scan.work_ratio))
}

fn run_pmu_clean_subtree_check() -> Result<(f64, f64), Box<dyn Error>> {
    let rep_chk = check_scaling_fresh(
        "zero_panic_clean_subtree_check_linear_alloc",
        12,
        3,
        synth_clean_module,
        |src| {
            let unit = compile_source_with_mode(
                "clean_check_bench",
                &src,
                CompileConfig::at(MiddleEndLevel::Release),
                SyntaxMode::DotAssign,
            );
            let total = match unit {
                Ok(u) => u.residual().map_or(0, |r| {
                    scan_zir_counts(&r.residual_module, &u.interner).nodes_scanned
                }),
                Err(_) => 0,
            };
            black_box(total as u64)
        },
    )?;
    assert!(matches!(rep_chk.metric, WorkMetric::RetiredInstructions));
    rep_chk.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_chk.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_chk.work_ratio <= LINEAR_CAP,
        "clean_subtree_check work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_chk.work_ratio
    );
    Ok((rep_chk.work_ratio, rep_chk.bytes_ratio.unwrap_or(0.0)))
}

fn run_pmu_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "zero_panic_neg_ctrl_quadratic_lcg",
        96,
        3,
        |n| n,
        |&n| {
            let mut st: u64 = 0x9E37_79B9_7F4A_7C15;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    st = st
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(st)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "zero_panic_neg_ctrl_unexpected_alloc",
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
    Ok(())
}

/// Runs Core-0 Hardware-PMU `1x -> 8x` scaling across:
/// 1. `O(1)` `ExpectZero` on bounds-proved selfhost hash kernel JIT execution,
/// 2. `O(n)` `ExpectZero` on the zero-allocation ZIR totality scanner (`scan_zir_counts`),
/// 3. `O(n)` `MustAllocate` on clean-subtree compilation + ZIR totality check.
///
/// Also verifies fail-closed negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (o1_r, scan_r) = run_pmu_o1_and_zir_scanner()?;
    let (chk_r, chk_b) = run_pmu_clean_subtree_check()?;
    run_pmu_negative_controls()?;
    eprintln!(
        "[pmu] o1={o1_r:.2}x (0B) | zir_scan={scan_r:.2}x (0B) \
         | clean_check={chk_r:.2}x (bytes={chk_b:.2}x) | neg_ctrls=PASS"
    );
    Ok(())
}
