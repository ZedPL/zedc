//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/numeric_f128_lowfloat/**`):
//! hygiene, `CanonFmt(DotAssign)`, 0-warning workspace tests, `expect-reject:`, 4-way `< 1 MB`
//! stripped ELF parity with bit-identical NaN/signed-zero/subnormal handling & CLIF audit,
//! and Core-0 PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_zed_files, inspect_elf64, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{CANON_NAN_BITS, DEFAULT_STACK_LIMIT, OwnedWord, RtContext, tag};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/numeric_f128_lowfloat";
const BENCH_FILE: &str = "pmu_scaling_kernels.zed";
const POSITIVE_PARITY_CASES: &[(&str, &str)] = &[
    ("f128_bf16_tf32_ieee_test.zed", "int:7"),
    ("ocp_mx_lowfloat_test.zed", "int:6"),
    ("packed_int_t158_test.zed", "int:3"),
    ("rat_bigint_arith_test.zed", "int:5"),
    ("nan_canon_boundary_test.zed", "int:4"),
    ("pmu_scaling_kernels.zed", "int:1707"),
];
const BIT_EXACT_WANT: &str = concat!(
    "tuple:(f64:0x3ff0000000000000,f64:0x4004000000000000,",
    "f64:0x8000000000000000,f64:0x0000000000000000,f64:0x0000000000000001)",
);

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(SUITE_REL)
}

fn has_fcmp_uno(clif: &str) -> bool {
    clif.contains("fcmp uno") || clif.contains("fcmp.f64 uno") || clif.contains("fcmp.f32 uno")
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

fn clif_of(tag_name: &str, src: &str, fname: &str) -> Result<String, Box<dyn Error>> {
    let u = compile_source_with_mode(tag_name, src, CompileConfig::default(), DotAssign)?;
    assert!(!u.has_errors());
    let r = u.residual().ok_or("missing residual")?;
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let fns = inspect_module_codegen(
        &r.residual_module,
        &r.residual_rc_plan,
        u.atoms,
        Some(&u.interner),
        cfg,
    )?;
    Ok(fns.into_iter().find(|f| f.name == fname).ok_or(fname)?.clif)
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let loc = format!("{}:{}", rel.display(), idx + 1);
        assert!(line.chars().count() <= 110, "OVER_110: {loc}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {loc}");
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "{loc}"
        );
        assert!(!line.contains(concat!("/", "home/")), "HOST_PATH: {loc}");
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift: {}", rel.display());
    Ok(())
}

fn audit_four_way_elf_and_poison(label: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}");
    assert_eq!(
        (
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str(),
        ),
        (want, want, want, want),
        "{label}: 4-way mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: >= 1 MB"
    );

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = jit_cfg(&unit);
    for (stage, m, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(m, rc, jcfg)?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage})");
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf =
        std::env::temp_dir().join(format!("zed_num_{label}_{}_{seq}.elf", std::process::id()));
    let mut bcfg = BuildConfig::new(elf);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-num-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(())
}

fn assert_jit_canon_nan_bits(tag_name: &str, body: &str) -> TestRes {
    let src = format!("main() -> f64 {{ {body} }}\n");
    let unit = compile_source_with_mode(tag_name, &src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag_name}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let word = jit.call_entry_owned(&mut rt)?;
    let raw = word.as_ref(&rt.heap)?;
    assert_eq!(
        (raw.tag(), raw.payload_bits()),
        (tag::F64, CANON_NAN_BITS),
        "[{tag_name}]"
    );
    rt.heap.release(word)?;
    assert_eq!(
        (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

fn call_i64_arg(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!("[port-num-pmu] {rep:?}");
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_work,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "{}: bytes {br:.2}x", rep.name);
    }
}

#[test]
fn test_01_hygiene_canon_fmt_zedc_test_and_reject_fixtures() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(all_files.len(), 18, "expected 6 positive + 12 reject");

    let (mut pos, mut rej, mut cases) = (0usize, 0usize, 0usize);
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        if path.components().any(|c| c.as_os_str() == "reject") {
            let src = fs::read_to_string(path)?;
            let want = src
                .lines()
                .take(12)
                .find_map(|l| l.split("expect-reject:").nth(1))
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or("missing expect-reject")?;
            assert!(cw.has_errors(), "{}: expected `{want}`", path.display());
            let codes: Vec<&str> = cw
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.as_str())
                .collect();
            assert!(
                codes.contains(&want),
                "{}: want `{want}`, got {codes:?}",
                path.display()
            );
            rej += 1;
        } else {
            assert!(
                !cw.has_errors(),
                "{}:\n{}",
                path.display(),
                cw.render_diagnostics(DiagFormat::Plain)
            );
            let warns = cw
                .diagnostics
                .as_slice()
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .count();
            assert_eq!(warns, 0, "{}: warnings", path.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", path.display(), rep.cases);
            assert!(rep.passed >= 1);
            cases += rep.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (POSITIVE_PARITY_CASES.len(), 12));
    assert!(cases >= 80, "expected >= 80 cases, got {cases}");
    eprintln!("[port-num-hygiene] pos={pos}, rej={rej}, cases={cases}, drift=0");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_nan_canon_and_clif() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in POSITIVE_PARITY_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
    }

    for (name, body) in [
        ("neg_nan_f64", "q = 0.0 / 0.0; -q"),
        ("sqrt_neg_one_f64", "-sqrt(-1.0)"),
        ("fma_neg_nan_f64", "q = -(0.0 / 0.0); fma(q, 2.0, 3.0)"),
        (
            "f32_neg_nan_box",
            "z: f32 = f32(0.0); q: f32 = -(z / z); f64(q)",
        ),
        ("copysign_nan_x", "q = 0.0 / 0.0; copysign(q, -1.0)"),
    ] {
        assert_jit_canon_nan_bits(name, body)?;
    }

    let bit_exact_src = concat!(
        "main() -> (f64, f64, f64, f64, f64) { q = -(0.0 / 0.0); ",
        "(copysign(1.0, q), copysign(-2.5, -sqrt(-1.0)), -0.0, f64(f8e4m3fnuz(-0.0)), 5.0e-324) }\n",
    );
    audit_four_way_elf_and_poison(
        "nan_signed_zero_subnormal_bits",
        bit_exact_src,
        BIT_EXACT_WANT,
    )?;

    let nan_src = fs::read_to_string(dir.join("nan_canon_boundary_test.zed"))?;
    let hot_f64 = clif_of("nan_clif", &nan_src, "hot_f64_boundary_loop")?;
    let loop_body = hot_f64
        .split("\nblock")
        .find(|b| b.contains("sqrt") && b.contains("fdiv"))
        .ok_or("no loop")?;
    assert!(!has_fcmp_uno(loop_body), "interior fcmp uno:\n{loop_body}");
    assert!(!has_fcmp_uno(&clif_of(
        "nan_clif",
        &nan_src,
        "hot_f32_chain"
    )?));
    let cs = clif_of(
        "nan_cs",
        "copysign_user(x: f64, y: f64) -> f64 = copysign(x, -y);\nmain() -> f64 = copysign_user(1.0, 2.0);\n",
        "copysign_user",
    )?;
    assert!(cs.contains("fcopysign") && has_fcmp_uno(&cs));
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_num_compile_scaling",
        8,
        5,
        |n| {
            (0..n)
                .map(|i| format!("lf{i}(x: f64) -> f64 = f64(f4e2m1(x)) + f64(bf16(x));\n"))
                .collect::<String>()
        },
        |src| {
            let u =
                compile_source_with_mode("pmu_num_c.zed", src, CompileConfig::default(), DotAssign);
            assert!(u.is_ok());
            if let Ok(unit) = u {
                assert!(!unit.has_errors());
                keep(&unit.metrics().max_check_executions);
            }
        },
    )?;
    assert_pmu(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode("num_pmu", &src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);

    let s_o1 = sym("bench_o1_lowfloat_cast_select")?;
    let rep_o1 = check_scaling(
        "port_num_o1_lowfloat_cast_select",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, s_o1, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);

    let mut rep_f64_opt = None;
    for fname in [
        "bench_linear_zero_unboxed_f64_boundary_nan",
        "bench_linear_zero_ocp_mx_lowfloat_loop",
        "bench_linear_zero_t158_dot_scan",
        "bench_linear_zero_subbyte_pack",
    ] {
        let s = sym(fname)?;
        let rep = check_scaling(
            fname,
            1_024,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| black_box(call_i64_arg(&jit, s, &mut rt_cell.borrow_mut(), arg)),
        )?;
        assert_pmu(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
        if fname == "bench_linear_zero_unboxed_f64_boundary_nan" {
            rep_f64_opt = Some(rep);
        }
    }
    assert_eq!(
        (
            rt_cell.borrow().heap.live_objects(),
            rt_cell.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );

    let s_rat = sym("bench_linear_alloc_rat_accumulate")?;
    let rep_rat = check_scaling_fresh(
        "bench_linear_alloc_rat_accumulate",
        256,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (rt, OwnedWord::int(n as i64))
        },
        |(mut rt, arg)| {
            let v = call_i64_arg(&jit, s_rat, &mut rt, &arg);
            debug_assert_eq!(
                (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep_rat,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let rep_zlin = rep_f64_opt.ok_or("missing f64 report")?;
    let quad = check_scaling(
        "port_num_neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let bad_alloc = check_scaling_allocating(
        "port_num_neg_ctrl_alloc",
        128,
        5,
        |n| n,
        |&n| keep(&vec![1_u64; n]),
    )?;
    assert!(matches!(
        bad_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zlin.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(
        rep_zlin.work_ratio > 1.5,
        "linear {:.2}x <= 1.5x",
        rep_zlin.work_ratio
    );
    Ok(())
}
