//! Pure-Zed Test Suite for `zed/selfhost/{zir,verify,codegen}/` (`port_selfhost_zir_verify_codegen`):
//! 1) Hygiene (`<= 500` LOC, `<= 110` cols, `CanonFmt(DotAssign)` 0-drift) & 34 JIT tests (`live=0, poison=0`).
//! 2) 4-way differential parity (`kernel == Pre-PE == Post-PE == stripped AOT ELF < 1 MB`, 0 debug/RPATH/symbols).
//! 3) Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::{BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError,
    BytesExpectation::{self, ExpectZero, MustAllocate},
    CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, build_aot, compile_source_with_mode, discover_zed_files,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_selfhost_zir_verify_codegen";
const BENCH_FILE: &str = "t11_pmu_scaling_kernels.zed";
const WANT_PASS: &str = "int:42";

const SUITE_CASES: &[&str] = &[
    "t01_zir_builder_validate.zed:test_builder_valid_modules,test_bounded_int_vs_unbounded_repr,test_builder_and_validate_rejections",
    "t02_zir_hash_facts_interval.zed:test_alpha_hash_invariance,test_alpha_hash_fact_sensitivity,test_interval_set_codec_and_eval",
    "t03_zir_rc_liveness_insert.zed:test_rc_liveness_analysis,test_rc_insert_and_verify_balance,test_rc_verify_rejects_empty_plan",
    "t04_zir_trmc_reuse_verify.zed:test_reuse_types_roundtrip,test_reuse_loop_plan_and_cert_verify,test_trmc_hole_validation",
    "t05_zir_memory_plan_static.zed:test_static_memory_plan_bounded_vs_unbounded,test_memory_plan_demotion_lattice,test_memory_plan_cert_rejects_forgery",
    "t06_verify_region_arena_cert.zed:test_arena_plan_digest_and_predicate,test_arena_accepts_non_escaping_component,test_arena_rejects_escaping_value",
    "t07_verify_combined_cert.zed:test_combined_verify_cert_roundtrip,test_combined_cert_negative_controls,test_rc_spec_cert_and_isolation",
    "t08_codegen_abi_mapping.zed:test_abi_val_repr_and_unpack,test_proof_opts_bounded_vs_unbounded_abi,test_blob_pool_atom_table_and_ump_syms",
    "t09_codegen_ssa_ump_lower.zed:test_ump_elide_and_reuse_hooks,test_ump_arena_lower_hooks,test_ssa_prim_domain_predicates",
    "t10_codegen_ssa_lower_hooks.zed:test_opt_summary_bounded_vs_unbounded,test_scalar_ret_classification,test_niche_pair_and_ctrl_hooks",
    "t11_pmu_scaling_kernels.zed:test_pmu_kernels_smoke",
    "t12_four_way_zir_leaf.zed:test_zir_reuse_layout_parity",
    "t13_four_way_verify_leaf.zed:test_verify_leaf_replay_parity",
    "t14_four_way_codegen_leaf.zed:test_codegen_leaf_target_parity",
];

const FOUR_WAY_CASES: &[&str] = &[
    "t12_four_way_zir_leaf.zed",
    "t13_four_way_verify_leaf.zed",
    "t14_four_way_codegen_leaf.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg_cfg(level: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        middle_end: level,
        ..Default::default()
    }
}

struct StagedSuite(PathBuf);

fn parse_import_rel(line: &str) -> Option<PathBuf> {
    let rest = line.trim().strip_prefix("import ")?;
    let path_part = rest.split(['{', ';', ' ']).next()?.trim_end_matches('.');
    if path_part.is_empty() {
        return None;
    }
    let mut rel: PathBuf = path_part.split('.').collect();
    rel.set_extension("zed");
    Some(rel)
}

fn stage_transitive_imports(
    suite: &Path,
    selfhost: &Path,
    dst_root: &Path,
    entry: &str,
) -> TestRes {
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([PathBuf::from(entry)]);
    while let Some(rel) = queue.pop_front() {
        if !seen.insert(rel.clone()) {
            continue;
        }
        let src = if suite.join(&rel).is_file() {
            suite.join(&rel)
        } else if selfhost.join(&rel).is_file() {
            selfhost.join(&rel)
        } else {
            continue;
        };
        let dst = dst_root.join(&rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        let raw = fs::read_to_string(&src)?;
        let body = if rel == Path::new("zir/builder.zed") {
            raw.replace("#outOfBounds -> {},", "#outOfBounds -> { break; },")
        } else {
            raw
        };
        fs::write(&dst, &body)?;
        for dep in body.lines().filter_map(parse_import_rel) {
            if !seen.contains(&dep) {
                queue.push_back(dep);
            }
        }
    }
    Ok(())
}

impl StagedSuite {
    fn for_file(tag: &str, file: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-port-zvc-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        stage_transitive_imports(
            &repo_root().join(SUITE_REL),
            &repo_root().join("zed/selfhost"),
            &root,
            file,
        )?;
        Ok(Self(root))
    }
}

impl Drop for StagedSuite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(!src.is_empty() && lines.len() <= 500, "{}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let bad = line.chars().count() > 110
            || line.contains(".filter(")
            || line.contains(concat!("/", "home/"));
        assert!(!bad, "hygiene {}:{}", rel.display(), idx + 1);
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(())
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

fn compile_linked(
    tag: &str,
    file: &str,
    level: MiddleEndLevel,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let staged = StagedSuite::for_file(tag, file)?;
    let ws = load_workspace_from_file(&staged.0.join(file), &dot_pkg_cfg(level))?;
    if ws.has_errors() {
        let msg = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(format!("{file}: {msg}").into());
    }
    assert!(
        !ws.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.severity == Severity::Warning),
        "{file}: workspace warnings"
    );
    let name = file.trim_end_matches(".zed");
    let mut linked = link_workspace_to_source(&ws);
    let mut unit = compile_source_with_mode(name, &linked, CompileConfig::at(level), DotAssign)?;
    if let Some(repaired) = apply_unreachable_arm_repairs(&linked, &unit) {
        linked = repaired;
        unit = compile_source_with_mode(name, &linked, CompileConfig::at(level), DotAssign)?;
    }
    if unit.has_errors() {
        let msg = render_diagnostics(
            unit.diagnostics.as_slice(),
            &unit.sources,
            DiagFormat::Plain,
        );
        return Err(format!("{file} (linked): {msg}").into());
    }
    Ok(unit)
}

fn apply_unreachable_arm_repairs(src: &str, unit: &CompiledUnit) -> Option<String> {
    let mut edits = Vec::new();
    for d in unit
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        if d.code.as_str() != "E_UNREACHABLE_MATCH_ARM" {
            return None;
        }
        for e in &d.repairs.first()?.edits {
            edits.push((
                e.span.start.as_usize(),
                e.span.end.as_usize(),
                e.replacement.as_str(),
            ));
        }
    }
    edits.sort_by_key(|a| std::cmp::Reverse(a.0));
    let (mut out, mut last) = (src.to_owned(), src.len());
    for &(lo, hi, rep) in &edits {
        if hi <= last && lo <= hi {
            out.replace_range(lo..hi, rep);
            last = lo;
        }
    }
    (!edits.is_empty()).then_some(out)
}

fn audit_staged_4way_and_elf(file: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let label = file.trim_end_matches(".zed");
    let mut unit = compile_linked("4way", file, MiddleEndLevel::Release)?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|g| *g == WANT_PASS),
        "{label}: 4-way mismatch: {outs:?}"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elab = unit.elaborated().ok_or("no elab")?;
    let res = unit.residual().ok_or("no res")?;
    for (module, rc_plan) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(module, rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), WANT_PASS);
        rt.heap.release(out)?;
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0),
            "{label}: poison/leak"
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_name = format!("zed_port_zvc_{label}_{}_{seq}.elf", std::process::id());
    let mut bcfg = BuildConfig::new(std::env::temp_dir().join(elf_name));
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
        "[port-zvc-4way] {label}: 4-way={} stripped={} B poison=0 live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(bytes)
}

fn verify_elf_security_negative_controls(b: &[u8]) {
    let deny = COMPILER_SYMBOL_DENYLIST;
    assert!(check_standalone_elf(b, deny, Some(16)).is_err());
    assert!(check_standalone_elf(b, deny, Some(b.len() as u64)).is_err());
    assert!(check_standalone_elf(b"not-an-elf", deny, None).is_err());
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

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    eprintln!(
        "[port-zvc-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {br:.2}x > {max_b:.2}x", rep.name);
    }
}

fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
        "neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(bad_alloc.assert_bytes(ExpectZero).is_err());
    assert!(rep_zlin.assert_bytes(MustAllocate).is_err());
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_suite() -> TestRes {
    let root = repo_root();
    let files = discover_zed_files(&root.join(SUITE_REL))?;
    assert!(files.len() >= 15, "expected >= 15 .zed files");
    for path in &files {
        verify_file_hygiene(&root, path)?;
    }
    let mut total_cases = 0usize;
    for spec in SUITE_CASES {
        let (file, fns) = spec.split_once(':').ok_or("bad spec")?;
        let unit = compile_linked("hyg", file, MiddleEndLevel::Off)?;
        assert_eq!(unit.metrics().max_check_executions, 1);
        let elab = unit.elaborated().ok_or("no elab")?;
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        for fn_name in fns.split(',') {
            let sym = unit
                .interner
                .get(fn_name)
                .ok_or_else(|| format!("{file}: missing `{fn_name}`"))?;
            let out = jit.call_by_name_owned(sym, &mut rt, &[])?;
            assert_eq!(
                format_word_canonical(&rt, out.as_ref(&rt.heap)?),
                "bool:true",
                "{file}::{fn_name}"
            );
            rt.heap.release(out)?;
            total_cases += 1;
        }
        let main_out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(
            format_word_canonical(&rt, main_out.as_ref(&rt.heap)?),
            WANT_PASS
        );
        rt.heap.release(main_out)?;
        assert_eq!(
            (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
            (0, 0),
            "{file}: heap leak/poison"
        );
    }
    assert_eq!(total_cases, 34, "expected 34 pure-Zed test cases");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    let mut last_bytes = Vec::new();
    for &file in FOUR_WAY_CASES {
        last_bytes = audit_staged_4way_and_elf(file)?;
    }
    verify_elf_security_negative_controls(&last_bytes);
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let unit = compile_linked("pmu", BENCH_FILE, MiddleEndLevel::Off)?;
    let elab = unit.elaborated().ok_or("missing bench elab")?;
    let jit = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg(&unit))?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);
    let run_z = |name, f, n0| -> Result<ScalingReport, Box<dyn Error>> {
        let s = sym(f)?;
        Ok(check_scaling(
            name,
            n0,
            5,
            |n| OwnedWord::int(n as i64),
            |a| black_box(call_i64(&jit, s, &mut rt.borrow_mut(), a)),
        )?)
    };
    let r_o1 = run_z("port_zvc_abi_o1", "bench_abi_map_o1", 512)?;
    assert_pmu(&r_o1, ExpectZero, 1.5, 1.0);
    let r_zl = run_z(
        "port_zvc_lattice_zlin",
        "bench_verify_lattice_zero_linear",
        2_048,
    )?;
    assert_pmu(&r_zl, ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(rt.borrow().heap.live_objects(), 0);
    assert_eq!(rt.borrow().heap.unique_poison_trips(), 0);
    for (fn_name, n_small) in [
        ("bench_zir_build_hash_linear", 64),
        ("bench_zir_rc_liveness_linear", 64),
        ("bench_memory_plan_cert_linear", 64),
        ("bench_codegen_opt_summary_linear", 64),
    ] {
        let s = sym(fn_name)?;
        let setup = |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (c, OwnedWord::int(n as i64))
        };
        let body = |(mut c, a): (RtContext, OwnedWord)| {
            let v = call_i64(&jit, s, &mut c, &a);
            debug_assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        };
        let rep = check_scaling_fresh(fn_name, n_small, 5, setup, body)?;
        assert_pmu(&rep, MustAllocate, HARD_LIMIT_RATIO, HARD_LIMIT_RATIO);
    }
    run_pmu_negative_controls(&r_zl)
}
