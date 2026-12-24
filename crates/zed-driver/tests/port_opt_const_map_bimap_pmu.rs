//! Pure-Zed test port harness for `zed/tests/port_opt_const_map_bimap/**` covering
//! `const_map_{key,lower,lower_emit,lower_tests*}.rs`, `BiMap` bidirectional dispatch &
//! dead-inverse elimination (Bug #20), `Gamma(Const(Bool(false)))` pruning, `ElseHandle`
//! `skip(1)` handler param indexing, and `ssa_theta_fast_loop`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode,
    compile_workspace_file, discover_zed_files, inspect_elf64, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::{NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_opt_const_map_bimap";
const BENCH_FILE: &str = "t06_pmu_kernels.zed";
const SUITE_FILES: &[(&str, &str)] = &[
    ("t01_const_map_keys_and_folding.zed", "int:6967"),
    ("t02_bimap_dispatch_and_dead_inv.zed", "int:516"),
    ("t03_gamma_const_false_and_pruning.zed", "int:543"),
    ("t04_else_handle_skip1_captures.zed", "int:634"),
    ("t05_ssa_theta_fast_loop_nested.zed", "int:377"),
    ("t06_pmu_kernels.zed", "int:296"),
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(SUITE_REL)
}

fn count_gammas(m: &ZirModule) -> usize {
    m.nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Gamma { .. }))
        .count()
}

fn count_fn_map_allocs(m: &ZirModule, name_sym: SymId) -> usize {
    let Some(func) = m.funcs.values().find(|f| f.name == name_sym) else {
        return usize::MAX;
    };
    let (mut stack, mut count) = (vec![func.body], 0usize);
    while let Some(rid) = stack.pop() {
        for &nid in m.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            match m.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::MapMake | PrimOp::MapInverse)) => count += 1,
                Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => stack.push(body),
                Some(NodeKind::Gamma { branches }) => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    stack.push(body);
                    stack.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    count
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        !src.is_empty() && lines.len() <= 500,
        "LOC/empty: {}",
        rel.display()
    );
    for (idx, line) in lines.iter().enumerate() {
        assert!(
            !line.contains(".filter("),
            "STALE_FILTER: {}:{}",
            rel.display(),
            idx + 1
        );
        assert!(
            !line.contains(concat!("/", "home/")),
            "HOST_PATH: {}:{}",
            rel.display(),
            idx + 1
        );
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(
        fmt.formatted,
        src,
        "CanonFmt(DotAssign) drift: {}",
        rel.display()
    );
    Ok(())
}

fn audit_four_way_elf_and_poison(
    label: &str,
    src: &str,
    want: &str,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [want, want, want, want],
        "{label}: 4-way mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: ELF >= 1 MB"
    );

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    for (stage, module, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            module,
            rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage})");
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0),
            "{label} ({stage})"
        );
    }

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf = std::env::temp_dir().join(format!(
        "zed_cm_port_{label}_{}_{seq}.elf",
        std::process::id()
    ));
    let mut bcfg = BuildConfig::new(&elf);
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
        "[port-cm-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(unit)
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
    eprintln!(
        "[port-cm-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {bytes:?} failed for `{}`: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x: {}",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {br:.2}x > {max_bytes:.2}x: {}",
            rep.name
        );
    }
}

fn run_pmu_negative_controls(rep_linear_zero: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "cm_neg_ctrl_quadratic",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));
    let bad_alloc = check_scaling_allocating(
        "cm_neg_ctrl_unexpected_alloc",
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
        rep_linear_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        rep_linear_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_inline_tests() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let all_files = discover_zed_files(&dir)?;
    assert_eq!(all_files.len(), SUITE_FILES.len());

    let mut total_cases = 0usize;
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        assert!(
            !cw.has_errors(),
            "{}: {}",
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
        let report = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
        assert!(
            report.failed == 0 && report.passed >= 15,
            "{}: {:?}",
            path.display(),
            report.cases
        );
        total_cases += report.passed;
    }
    assert!(
        total_cases >= 150,
        "expected >= 150 cases, got {total_cases}"
    );
    eprintln!(
        "[port-cm-hygiene] files={}, cases={total_cases}, drift=0",
        all_files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_zir_and_poisoned_heap() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let tag = file.trim_end_matches(".zed");
        let unit = audit_four_way_elf_and_poison(tag, &src, want)?;

        if file == "t02_bimap_dispatch_and_dead_inv.zed" {
            let res = unit.residual().ok_or("missing residual")?;
            let sym = unit
                .interner
                .get("const_bimap_dead_inv_loop")
                .ok_or("missing loop")?;
            assert_eq!(
                count_fn_map_allocs(&res.residual_module, sym),
                0,
                "Bug #20 leak"
            );
            eprintln!(
                "[port-cm-zir] t02 const_bimap_dead_inv_loop map_allocs=0 (Bug #20 verified)"
            );
        }
        if file == "t03_gamma_const_false_and_pruning.zed" {
            let unopt = compile_source_with_mode(
                "t03_unopt",
                &src,
                CompileConfig {
                    middle_end: MiddleEndLevel::Off,
                    ..CompileConfig::default()
                },
                DotAssign,
            )?;
            let mut z = unopt
                .staged
                .elaborated
                .as_ref()
                .ok_or("missing elaborated")?
                .module
                .clone();
            let before = count_gammas(&z);
            let fold = zed_opt::fold_gamma_constants_validated(&mut z);
            let after = count_gammas(&z);
            assert!(after < before && fold.gammas_folded >= 1 && fold.cryptosafe_skipped >= 1);
            eprintln!(
                "[port-cm-gamma] t03 Gamma: {before} -> {after} (folded={}, ct_skipped={})",
                fold.gammas_folded, fold.cryptosafe_skipped
            );
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit =
        compile_source_with_mode("port_opt_cm_pmu", &src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "bench compile errors");
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);

    let mut linear_zero_rep = None;
    for (name, fn_name, n_small, max_work) in [
        ("port_cm_const_map_o1", "bench_const_map_o1", 512, 1.5),
        (
            "port_cm_bimap_inv_dead_elim_zero_alloc",
            "bench_bimap_inv_dead_elim_zero_alloc",
            1_024,
            PREFERRED_RATIO,
        ),
        (
            "port_cm_gamma_false_pruned_loop_zero_alloc",
            "bench_gamma_false_pruned_loop_zero_alloc",
            1_024,
            PREFERRED_RATIO,
        ),
        (
            "port_cm_else_handle_skip1_loop_zero_alloc",
            "bench_else_handle_skip1_loop_zero_alloc",
            1_024,
            PREFERRED_RATIO,
        ),
        (
            "port_cm_ssa_theta_fast_loop_zero_alloc",
            "bench_ssa_theta_fast_loop_zero_alloc",
            512,
            PREFERRED_RATIO,
        ),
    ] {
        let s = sym(fn_name)?;
        let rep = check_scaling(
            name,
            n_small,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| black_box(call_i64_arg(&jit, s, &mut rt_cell.borrow_mut(), arg)),
        )?;
        assert_pmu(&rep, BytesExpectation::ExpectZero, max_work, 1.0);
        if fn_name == "bench_bimap_inv_dead_elim_zero_alloc" {
            linear_zero_rep = Some(rep);
        }
    }
    assert_eq!(
        (
            rt_cell.borrow().heap.live_objects(),
            rt_cell.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );

    let s_dyn = sym("bench_dyn_bimap_alloc_linear")?;
    let rep_dyn = check_scaling_fresh(
        "port_cm_dyn_bimap_alloc_linear",
        256,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (rt, OwnedWord::int(n as i64))
        },
        |(mut rt, arg)| {
            let v = call_i64_arg(&jit, s_dyn, &mut rt, &arg);
            debug_assert_eq!(
                (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep_dyn,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    run_pmu_negative_controls(&linear_zero_rep.ok_or("missing bimap_inv report")?)
}
