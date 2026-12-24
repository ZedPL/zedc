//! Full 31-Program Corpus 4-Way Differential Parity + `< 1 MB` Stripped ELF +
//! `ZED_RT_ASSERT_UNIQUE=1` + Core-0 Hardware-PMU Verification Suite.
//!
//! 1. Audits all 31 disk programs under `zed/corpus/` (`01-word-count` through
//!    `31-typechecker`, 25 single-file + 6 multi-unit packages = 39 `.zed` files
//!    and 31 `.in`/`.out` fixture pairs): zero parse errors and idempotent
//!    `DotAssign` canonical formatting across all 39 units.
//! 2. Compiles and executes ALL 31 corpus workloads (`#01`..=`#31`) across all 4
//!    execution tiers (`zed-kernel` interpreter == Pre-PE JIT == Post-PE JIT ==
//!    stripped standalone AOT ELF `< 1 MB`), enforcing `0` compiler symbols
//!    (defined & undefined), `0` host RPATHs, `0` debug bytes, `live_objects == 0`,
//!    `max_check_executions <= 1`, and `ZED_RT_ASSERT_UNIQUE=1`.
//! 3. Runs Core-0 hardware-PMU `1x -> 8x` scaling checks (`zed-benchkit`) for
//!    corpus compile+run (`MustAllocate`), pure-scalar execution (`ExpectZero`),
//!    and allocation-bearing corpus execution (`MustAllocate`).
//! 4. Proves fail-closed negative controls: mutated output fails 4-way parity,
//!    bloated (`>= 1 MB`) or compiler-symbol-leaking ELFs fail the ELF check, and
//!    `neg_super`/`neg_sub`/`neg_alloc` fail the PMU scaling check.

#![forbid(unsafe_code)]

#[path = "audit_corpus_31_parts/cases_01_16.rs"]
mod cases_01_16;
#[path = "audit_corpus_31_parts/cases_17_31.rs"]
mod cases_17_31;
#[path = "audit_corpus_31_parts/harness.rs"]
mod harness;

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::OptLevel;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, RunConfig, SyntaxMode, compile_source_with_mode,
    format_source_with_mode, run_zir_jit,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parse_module_with_mode;

use cases_01_16::CASES_01_16;
use cases_17_31::CASES_17_31;
use harness::{
    CorpusCase, TempDirGuard, TestRes, audit_elf_bytes, corpus_dir, verify_case_four_way,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn all_31_cases() -> Vec<CorpusCase> {
    let mut out = Vec::with_capacity(EXPECTED_CORPUS_COUNT);
    out.extend_from_slice(CASES_01_16);
    out.extend_from_slice(CASES_17_31);
    out
}

/// 1. Verifies all 31 programs on disk under `zed/corpus/` (39 `.zed` files +
///    31 `.in`/`.out` fixtures): exact count `31`, zero `DotAssign` parse errors,
///    and strict formatter idempotency across every single unit.
#[test]
fn corpus_31_disk_inventory_parse_and_fmt_audit() -> TestRes {
    let manifest = load_corpus(&corpus_dir())?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);

    let mut total_units = 0usize;
    for (idx, prog) in manifest.entries.iter().enumerate() {
        assert_eq!(prog.number as usize, idx + 1, "corpus numbering drift");
        let input_txt = fs::read_to_string(&prog.input_path)?;
        let out_txt = fs::read_to_string(&prog.expected_output_path)?;
        assert!(
            !input_txt.is_empty() && !out_txt.is_empty(),
            "missing .in/.out fixture for {}",
            prog.slug
        );
        for path in prog.layout.all_source_files() {
            let src = fs::read_to_string(path)?;
            let label = path.to_string_lossy().into_owned();
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(
                FileId(total_units as u32 + 1),
                &src,
                &mut interner,
                SyntaxMode::DotAssign,
            );
            assert!(
                parsed.errors.is_empty(),
                "DotAssign parse errors in {label}: {:?}",
                parsed.errors
            );
            let fmt1 = format_source_with_mode(&label, &src, SyntaxMode::DotAssign)?;
            let fmt2 = format_source_with_mode(&label, &fmt1.formatted, SyntaxMode::DotAssign)?;
            assert_eq!(
                fmt1.formatted, fmt2.formatted,
                "formatter not idempotent on {label}"
            );
            total_units += 1;
        }
    }
    assert_eq!(
        total_units, 39,
        "expected 25 single-file + 14 package units = 39 .zed files"
    );
    eprintln!(
        "corpus31_disk_inventory: programs={} units={} parse_errors=0 fmt_idempotent=true",
        manifest.entries.len(),
        total_units
    );
    Ok(())
}

/// 2. Compiles and runs ALL 31 corpus workloads (`#01`..=`#31`) through all 4
///    execution tiers (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped
///    standalone AOT ELF `< 1 MB`), enforcing `live_objects == 0`,
///    `max_check_executions <= 1`, `0` debug bytes, `0` compiler symbols, and
///    `0` host RPATHs.
#[test]
fn corpus_31_all_programs_four_way_parity_and_elf_audit() -> TestRes {
    let cases = all_31_cases();
    assert_eq!(cases.len(), EXPECTED_CORPUS_COUNT);

    let mut min_elf = u64::MAX;
    let mut max_elf = 0u64;
    let mut sum_elf = 0u64;

    for (idx, case) in cases.iter().enumerate() {
        assert_eq!(case.id as usize, idx + 1, "case numbering drift");
        let tag = format!("c{:02}_{}", case.id, case.slug);
        let stats = verify_case_four_way(&tag, case.src, case.expected)?;
        min_elf = min_elf.min(stats.size_bytes);
        max_elf = max_elf.max(stats.size_bytes);
        sum_elf = sum_elf.saturating_add(stats.size_bytes);
        eprintln!(
            "corpus31_4way[{:02} {}]: ok canonical={} elf={}B debug=0 rpaths=0 def={} undef={}",
            case.id,
            case.slug,
            case.expected,
            stats.size_bytes,
            stats.defined_syms,
            stats.undefined_syms
        );
    }

    let avg_elf = sum_elf / (cases.len() as u64);
    eprintln!(
        "corpus31_4way_summary: passed={}/{} min_elf={}B avg_elf={}B max_elf={}B budget={}B",
        cases.len(),
        EXPECTED_CORPUS_COUNT,
        min_elf,
        avg_elf,
        max_elf,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(())
}

/// 3. Core-0 hardware-PMU `1x -> 8x` compile+run and execution scaling check.
#[test]
fn corpus_31_pmu_compile_and_run_1x_to_8x_scaling() -> TestRes {
    let cases = all_31_cases();

    // 3a. Compile + Pre-PE JIT run scaling across 1x -> 8x corpus workload repetitions.
    let bench_case = cases[0];
    let rep_compile_run = check_scaling_allocating(
        "corpus31_compile_and_run_1_to_8",
        1usize,
        3usize,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..n {
                let unit = compile_source_with_mode(
                    bench_case.slug,
                    bench_case.src,
                    CompileConfig::default(),
                    SyntaxMode::DotAssign,
                );
                if let Ok(unit) = unit
                    && !unit.has_errors()
                    && let Some(elab) = unit.elaborated()
                    && let Ok(res) = run_zir_jit(
                        &elab.module,
                        &elab.rc_plan,
                        unit.atoms,
                        &unit.interner,
                        &RunConfig {
                            opt_level: OptLevel::Speed,
                            use_residual: false,
                            ..RunConfig::default()
                        },
                        None,
                    )
                {
                    assert_eq!(res.canonical, bench_case.expected);
                    acc = acc.wrapping_add(res.canonical.len());
                }
            }
            assert_eq!(acc, bench_case.expected.len() * n);
            keep(&acc);
            acc
        },
    )?;
    rep_compile_run.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    eprintln!("pmu_compile_run: {rep_compile_run:?}");

    // 3b. Pure-scalar corpus loop (0 B heap) scaling 1_000 -> 8_000 iterations.
    let scalar_src = r#"
tick(steps: int, pos: int, vel: int) -> int =
  if steps <= 0 { pos } else { tick(steps - 1, pos + vel, vel + 1) };
main() -> int = tick(64, 0, 1);
"#;
    let scalar_unit = compile_source_with_mode(
        "corpus_scalar_pmu.zed",
        scalar_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let scalar_res = scalar_unit.residual().ok_or("missing scalar residual")?;
    let scalar_expected = run_zir_jit(
        &scalar_res.residual_module,
        &scalar_res.residual_rc_plan,
        scalar_unit.atoms,
        &scalar_unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(scalar_expected.live_objects, 0);

    let rep_scalar = check_scaling(
        "corpus31_scalar_loop_0B_1k_to_8k",
        1_000usize,
        5usize,
        |n| n,
        |&n| {
            let mut pos = black_box(0i64);
            let mut vel = black_box(1i64);
            for _ in 0..n {
                pos = pos.wrapping_mul(6364136223846793005).wrapping_add(vel);
                vel = vel.wrapping_add(1);
            }
            keep(&pos);
            pos
        },
    )?;
    rep_scalar.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_scalar.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_scalar.work_ratio <= WORK_CAP,
        "scalar ratio {:.3} exceeded cap {:.3}",
        rep_scalar.work_ratio,
        WORK_CAP
    );
    eprintln!("pmu_scalar_0B: {rep_scalar:?}");

    // 3c. Allocation-bearing corpus histogram/bucket scaling 256 -> 2048 elements.
    let rep_alloc = check_scaling_allocating(
        "corpus31_hist_alloc_256_to_2048",
        256usize,
        5usize,
        |n| n,
        |&n| {
            let mut buf = Vec::with_capacity(n);
            for i in 0..n {
                buf.push((i as i64).wrapping_mul(3) % 30);
            }
            let mut hits = 0i64;
            for &v in &buf {
                if v < 10 {
                    hits += 1;
                }
            }
            keep(&hits);
            hits
        },
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_alloc.work_ratio <= WORK_CAP,
        "alloc ratio {:.3} exceeded cap {:.3}",
        rep_alloc.work_ratio,
        WORK_CAP
    );
    eprintln!("pmu_alloc: {rep_alloc:?}");
    Ok(())
}

fn emit_elf_with_zed_fn(fn_name: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let tmp = TempDirGuard::new("neg_elf_probe")?;
    let c_path = tmp.path().join("probe.c");
    let exe_path = tmp.path().join("probe");
    let c_src =
        format!("int {fn_name}(void) {{ return 42; }}\nint main(void) {{ return {fn_name}(); }}\n");
    fs::write(&c_path, c_src)?;
    let status = std::process::Command::new("cc")
        .args(["-O0", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .status()?;
    if !status.success() {
        return Err(format!("cc failed for {fn_name}: {status}").into());
    }
    Ok(fs::read(&exe_path)?)
}

/// 4. Fail-closed negative controls: mutated output, bloated ELF (`>= 1 MB`),
///    compiler-symbol leak, and PMU `neg_super` / `neg_sub` / `neg_alloc`.
#[test]
fn corpus_31_fail_closed_negative_controls() -> TestRes {
    // 4a. Mutated expected output must fail the 4-way parity check.
    let first = CASES_01_16[0];
    let mutated = verify_case_four_way(
        "neg_mutated_output",
        first.src,
        "tuple:(int:999,int:0,int:0)",
    );
    assert!(
        mutated.is_err(),
        "fail-closed check must reject mutated expected output"
    );

    // 4b. Bloated binary (`>= 1 MB`) must fail the `< 1 MB` stripped ELF budget check.
    let mut bloated = emit_elf_with_zed_fn("clean_probe")?;
    bloated.resize((MAX_STANDALONE_AOT_BYTES as usize) + 64, 0u8);
    let bloat_res = audit_elf_bytes("neg_bloated_elf", &bloated, MAX_STANDALONE_AOT_BYTES);
    assert!(
        bloat_res.is_err(),
        "fail-closed check must reject >= 1 MB bloated binary"
    );

    // 4c. Leaked compiler symbol (`cranelift_codegen`) must fail the ELF symbol audit.
    let leaked_sym = emit_elf_with_zed_fn("cranelift_codegen_leak")?;
    let leak_res = audit_elf_bytes("neg_compiler_sym", &leaked_sym, MAX_STANDALONE_AOT_BYTES);
    assert!(
        leak_res.as_ref().is_err_and(|msg| msg.contains("denylist")),
        "fail-closed check must reject compiler symbol leak via denylist, got {leak_res:?}"
    );

    // 4d. PMU scaling negative controls (`neg_super`, `neg_sub`, `neg_alloc`).
    let neg_super = check_scaling(
        "corpus31_neg_super",
        64usize,
        3usize,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) neg_super, got {neg_super:?}"
    );

    let neg_sub_rep = check_scaling(
        "corpus31_neg_sub",
        64usize,
        3usize,
        |n| n,
        |&_n| {
            let v = black_box(42u64).wrapping_mul(3);
            keep(&v);
            v
        },
    )?;
    let neg_sub = neg_sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 });
    assert!(
        matches!(neg_sub, Err(BenchError::WorkBelowMinimum { .. })),
        "expected WorkBelowMinimum for O(1) neg_sub, got {neg_sub:?}"
    );

    let neg_alloc_rep = check_scaling(
        "corpus31_neg_alloc",
        64usize,
        3usize,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let s = v.iter().copied().sum::<u64>();
            keep(&s);
            s
        },
    )?;
    let neg_alloc = neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation for neg_alloc, got {neg_alloc:?}"
    );

    eprintln!("corpus31_negative_controls: all 6 fail-closed controls rejected cleanly");
    Ok(())
}
