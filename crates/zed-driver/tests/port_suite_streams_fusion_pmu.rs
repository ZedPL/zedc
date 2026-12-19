//! Pure-Zed UMP-4/5/8 streams/carrier/codec fusion port harness (`streams_fusion/**`):
//! hygiene, `zedc test`, 4-way `< 1 MB` ELF parity + ZIR telemetry, Core-0 PMU `1x->8x`.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell,
    error::Error,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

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
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const BENCH_FILE: &str = "t05_streams_fusion_pmu_kernels.zed";
const SUITE_CASES: &[(&str, &str)] = &[
    ("t01_ump4_map_set_hoisting.zed", "int:13167"),
    ("t02_ump5_sm_shortcircuit_fusion.zed", "int:10433"),
    ("t03_ump8_carrier_stream_fusion.zed", "int:66362"),
    ("t04_ump8_multistage_codec_pipelines.zed", "int:469607"),
    ("t05_streams_fusion_pmu_kernels.zed", "int:119294"),
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/port_rust_suites/streams_fusion")
}

fn find_func(u: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = u.residual().ok_or("missing residual")?;
    let sym = u
        .interner
        .get(name)
        .ok_or_else(|| format!("missing `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(id, f)| (f.name == sym).then_some(id))
        .ok_or_else(|| format!("missing fn `{name}`").into())
}

fn count_alloc_ops(m: &ZirModule, root: RegionId) -> (usize, usize, usize, usize) {
    let (mut work, mut c) = (vec![root], [0usize; 4]);
    while let Some(rid) = work.pop() {
        let Some(reg) = m.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            match m.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::ArrayMake)) => c[0] += 1,
                Some(NodeKind::Prim(PrimOp::ArrayPush)) => c[1] += 1,
                Some(NodeKind::Prim(PrimOp::MapMake)) => c[2] += 1,
                Some(NodeKind::Prim(PrimOp::SetMake)) => c[3] += 1,
                Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => work.push(body),
                Some(NodeKind::Gamma { branches }) => {
                    work.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    work.push(body);
                    work.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    (c[0], c[1], c[2], c[3])
}

fn verify_hygiene(path: &Path) -> TestRes {
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        !lines.is_empty() && lines.len() <= 500,
        "LOC: {}",
        path.display()
    );
    for (i, l) in lines.iter().enumerate() {
        let bad =
            l.chars().count() > 110 || l.contains(".filter(") || l.contains(concat!("/", "home/"));
        assert!(!bad, "hygiene {}:{}: {l}", path.display(), i + 1);
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", path.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift: {}", path.display());
    Ok(())
}

fn audit_four_way_elf_and_poison(
    tag: &str,
    src: &str,
    want: &str,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want, "{tag}");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let (elab, res) = (
        unit.elaborated().ok_or("elab")?,
        unit.residual().ok_or("res")?,
    );
    for (st, m, rc) in [
        ("pre", &elab.module, &elab.rc_plan),
        ("post", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            m,
            rc,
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
        assert_eq!(canon, want, "{tag} ({st})");
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }

    verify_aot_elf(&unit, tag, want)?;
    Ok(unit)
}

fn verify_aot_elf(unit: &CompiledUnit, tag: &str, want: &str) -> TestRes {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_p = std::env::temp_dir().join(format!(
        "zed_port_sf_{tag}_{}_{seq}.elf",
        std::process::id()
    ));
    let mut bcfg = BuildConfig::new(&elf_p);
    bcfg.strip = true;
    let built = build_aot(unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let a = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-sf-4way] {tag}: 4-way={want}, elf={} B, poison=0, live=0",
        a.total_bytes
    );
    Ok(())
}

fn call_i64(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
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

fn assert_pmu(r: &ScalingReport, b: BytesExpectation, max_w: f64, max_b: f64) {
    eprintln!(
        "[port-sf-pmu] {} ({:?}): w={:.2}x b={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
    assert!(
        r.assert_bytes(b).is_ok()
            && r.work_ratio <= max_w
            && r.bytes_ratio.is_none_or(|x| x <= max_b),
        "{b:?}: {r:?}"
    );
}

fn run_neg_controls(rep_zero: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "sf_neg_quad",
        64,
        5,
        |n| n,
        |&n| {
            let mut a = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let lcg = |steps: usize| {
        let mut s = 0x9E37_79B9_7F4A_7C15_u64;
        for i in 0..steps {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add((i as u64) | 1);
        }
        black_box(s)
    };
    let sub = check_scaling(
        "sf_neg_sub_lcg",
        4_096,
        5,
        |n| n,
        |&n| lcg((n.ilog2() as usize) * 64),
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(sub, Err(BenchError::WorkBelowMinimum { .. })));

    let lin = check_scaling("sf_neg_lin_o1", 512, 5, |n| n, |&n| keep(&lcg(n)))?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let alloc =
        check_scaling_allocating("sf_neg_alloc", 128, 5, |n| n, |&n| keep(&vec![1_u64; n]))?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

fn run_alloc_fresh(
    jit: &JitModule,
    sym: SymId,
    name: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    Ok(check_scaling_fresh(
        name,
        n_small,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (rt, OwnedWord::int(n as i64))
        },
        |(mut rt, arg)| {
            let v = call_i64(jit, sym, &mut rt, &arg);
            debug_assert_eq!(
                (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?)
}

#[test]
fn test_01_hygiene_canon_fmt_and_zedc_test() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let files = discover_zed_files(&dir)?;
    assert_eq!(files.len(), SUITE_CASES.len());
    let (mut total, pkg) = (
        0usize,
        PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    );
    for p in &files {
        verify_hygiene(p)?;
        let cw = compile_workspace_file(p, pkg)?;
        assert!(
            !cw.has_errors(),
            "{}: {}",
            p.display(),
            cw.render_diagnostics(DiagFormat::Plain)
        );
        assert!(
            !cw.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.severity == Severity::Warning)
        );
        assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
        let rep = run_tests_file_with_mode(p, &RunConfig::default(), DotAssign)?;
        assert_eq!(rep.failed, 0, "{}: {:?}", p.display(), rep.cases);
        assert!(rep.passed >= 1);
        total += rep.passed;
    }
    assert!(total >= 90, "expected >= 90 cases, got {total}");
    eprintln!(
        "[port-sf-hygiene] files={}, cases={total}, drift=0",
        files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_ir_fusion_telemetry() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        let u = audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
        let m = &u.residual().ok_or("missing residual")?.residual_module;
        if file == "t01_ump4_map_set_hoisting.zed" {
            assert!(
                u.middle_end
                    .as_ref()
                    .ok_or("me")?
                    .cross_fn_collections_fused
                    >= 5
            );
            for f in [
                "query_map_contains",
                "query_map_get",
                "count_affine_map",
                "sum_affine_values",
                "max_mod_key",
                "query_set_contains",
                "count_injective_set",
            ] {
                let (_, _, mm, sm) =
                    count_alloc_ops(m, m.funcs.get(find_func(&u, f)?).ok_or("fn")?.body);
                assert_eq!((mm, sm), (0, 0), "{f} allocates map/set");
            }
        }
        let arr_fns: &[&str] = match file {
            "t02_ump5_sm_shortcircuit_fusion.zed" => &[
                "fused_lexer_parser",
                "fused_delta_early",
                "fused_multi_emit",
                "fused_cond_early",
            ],
            "t03_ump8_carrier_stream_fusion.zed" => {
                &["pipe_a_for", "pipe_b_where_for", "pipe_d_zip_dot"]
            }
            _ => &[],
        };
        for &f in arr_fns {
            let (am, ap, _, _) =
                count_alloc_ops(m, m.funcs.get(find_func(&u, f)?).ok_or("fn")?.body);
            assert_eq!((am, ap), (0, 0), "{f} allocates array");
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_zero_alloc_must_alloc_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode(
        "sf_pmu",
        &src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);

    let run_z = |name: &str, ns: usize, s: SymId| {
        check_scaling(
            name,
            ns,
            5,
            |n| OwnedWord::int(n as i64),
            |a| black_box(call_i64(&jit, s, &mut rt.borrow_mut(), a)),
        )
    };
    let mut first_rep: Option<ScalingReport> = None;
    for (name, ns) in [
        ("bench_ump4_map_contains_fused", 1_000usize),
        ("bench_ump4_set_len_fused", 1_000),
        ("bench_ump5_lexer_parser_fused", 512),
        ("bench_ump5_multi_emit_fused", 512),
        ("bench_ump8_cross_fn_zip_dot_fused", 2_000),
        ("bench_ump8_stream_where_map_fold_fused", 2_000),
        ("bench_ump8_codec_varint_stream_fused", 2_000),
    ] {
        let rep = run_z(name, ns, sym(name)?)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert_pmu(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
        first_rep.get_or_insert(rep);
    }
    let s_o1 = sym("bench_ump5_shortcircuit_find_o1")?;
    assert_pmu(
        &run_z("bench_ump5_shortcircuit_find_o1", 512, s_o1)?,
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    );
    assert_eq!(
        rt.borrow().heap.live_objects() + rt.borrow().heap.unique_poison_trips(),
        0
    );

    run_alloc_controls(&jit, &unit)?;
    run_neg_controls(&first_rep.ok_or("missing zero-alloc linear report")?)
}

fn run_alloc_controls(jit: &JitModule, u: &CompiledUnit) -> TestRes {
    let s_esc = u
        .interner
        .get("bench_alloc_ctrl_escape_array")
        .ok_or("esc")?;
    let r_esc = run_alloc_fresh(jit, s_esc, "bench_alloc_ctrl_escape_array", 256)?;
    assert_pmu(
        &r_esc,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        10.5,
    );
    assert!(matches!(
        r_esc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let s_mod = u
        .interner
        .get("bench_alloc_ctrl_non_injective_map")
        .ok_or("mod")?;
    let r_mod = run_alloc_fresh(jit, s_mod, "bench_alloc_ctrl_non_injective_map", 256)?;
    assert!(matches!(
        r_mod.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
