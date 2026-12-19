//! Pure-Zed Port Harness for `zed-syntax`, `zed-resolve`, and `zed-types`
//! (`zed/tests/port_rust_suites/syntax_resolve_types/**`):
//! - Hygiene (`OVER_500 = 0`, `OVER_110 = 0`, zero `.filter(`, zero host paths).
//! - `CanonFmt(DotAssign)` 0-drift, idempotence (`canon(canon(x)) == canon(x)`), and AST equality.
//! - Direct parity between `zed/selfhost/{syntax,resolve,types}/**` and Rust crates.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_domains::{Congruence, Interval};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    verify_unit_differential,
};
use zed_intern::{StringInterner, SymId};
use zed_num::Int;
use zed_resolve::{ImportSpec, ImportTarget, UnitGraph, canonical_import_cycles};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::{format_source_canonical_with_mode, verify_formatted_ast_equality};
use zed_types::{TypeArena, is_disjoint, is_equiv, is_subtype};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/syntax_resolve_types";
const SELFHOST_PKGS: [&str; 11] = [
    "syntax", "resolve", "types", "domains", "diag", "ds", "hash", "intern", "span", "num", "cli",
];
const BENCH_FILE: &str = "t04_pmu_scaling_kernels.zed";
const SUITE_CASES: &[(&str, &str, &str)] = &[
    (
        "t01_syntax_lexer_parser_canonfmt.zed",
        "int:42",
        "test_lexer_and_bimap_arrows,test_lexer_packed_imports_and_dot_assign,\
         test_native_dot_assign_and_bimap_surface,test_syntax_negative_controls",
    ),
    (
        "t02_resolve_scopes_tarjan_cycles.zed",
        "int:42",
        "test_scope_stack_undo_trail_shadowing,test_scope_duplicate_and_type_bindings,\
         test_tarjan_scc_import_cycles",
    ),
    (
        "t03_types_intdomain_facet_subtype.zed",
        "int:42",
        "test_int_domain_span_and_congruence_lattice,test_unit_facet_lattice",
    ),
    (
        "t04_pmu_scaling_kernels.zed",
        "int:42",
        "test_pmu_kernels_smoke",
    ),
    (
        "t05_subtype_lattice.zed",
        "int:42",
        "test_refinement_and_subtype_lattice",
    ),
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
struct StagedSuite {
    root: PathBuf,
}

impl StagedSuite {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir_name = format!("zed-port-srt-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(dir_name);
        fs::create_dir_all(&root)?;
        let suite = repo_root().join(SUITE_REL);
        fs::copy(suite.join("zed.manifest"), root.join("zed.manifest"))?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            copy_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        copy_tree(&suite, &suite, &root)?;
        Ok(Self { root })
    }
}

impl Drop for StagedSuite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_tree(base: &Path, dir: &Path, dst_root: &Path) -> TestRes {
    for src in discover_zed_files(dir)? {
        let dst = dst_root.join(src.strip_prefix(base)?);
        fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
        fs::copy(&src, &dst)?;
    }
    Ok(())
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(!src.is_empty() && lines.len() <= 500, "{}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let bad = line.chars().count() > 110
            || line.contains(".filter(")
            || line.contains(concat!("/", "home/"))
            || line.to_ascii_lowercase().contains(concat!("zed", "lang"));
        assert!(!bad, "hygiene {}:{}", rel.display(), idx + 1);
    }
    let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: fmt1 {e:?}", rel.display()))?;
    assert_eq!(f1.formatted, src, "drift {}", rel.display());
    let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, DotAssign)
        .map_err(|e| format!("{}: fmt2 {e:?}", rel.display()))?;
    assert_eq!(f2.formatted, f1.formatted, "idemp {}", rel.display());
    verify_formatted_ast_equality(FileId(0), &src, &f1.formatted)
        .map_err(|e| format!("{}: ast {e:?}", rel.display()))?;
    Ok(())
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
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

fn audit_staged_4way_and_elf(staged: &StagedSuite, file: &str, want: &str) -> TestRes {
    let label = file.trim_end_matches(".zed");
    let ws = compile_workspace_file(
        &staged.root.join(file),
        dot_pkg_cfg(MiddleEndLevel::Release),
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want, "{label}: 4-way mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (elab, res) = (
        unit.elaborated().ok_or("no elab")?,
        unit.residual().ok_or("no res")?,
    );
    for (module, rc_plan) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(module, rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), want);
        rt.heap.release(out)?;
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_name = format!("zed_port_srt_{label}_{}_{seq}.elf", std::process::id());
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
        "[4way+elf] {label}: {} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {:.2}x", rep.name, br);
    }
}

fn run_pmu_negative_controls(z: &ScalingReport, a: &ScalingReport) -> TestRes {
    assert!(z.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(a.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let quad = check_scaling(
        "port_srt_neg_quad",
        128,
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
    assert!(
        matches!(
            quad,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ),
        "expected WorkLimitExceeded, got {quad:?}"
    );
    Ok(())
}

#[test]
fn test_01_hygiene_canonfmt_and_pure_zed_suites() -> TestRes {
    let root = repo_root();
    let dir = root.join(SUITE_REL);
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let files = discover_zed_files(&dir)?;
    assert_eq!(files.len(), 5, "expected 5 pure-Zed suite files");
    for path in &files {
        verify_file_hygiene(&root, path)?;
    }
    let staged = StagedSuite::new("hygiene")?;
    let mut total = 0usize;
    for &(file, want, fns) in SUITE_CASES {
        let cw = compile_workspace_file(&staged.root.join(file), dot_pkg_cfg(MiddleEndLevel::Off))?;
        assert!(
            !cw.has_errors(),
            "{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0, "{file}: warnings");
        let unit = cw.require_compiled()?;
        assert_eq!(unit.metrics().max_check_executions, 1);
        let elab = unit.elaborated().ok_or("no elab")?;
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg(unit))?;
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
            total += 1;
        }
        let main_out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, main_out.as_ref(&rt.heap)?), want);
        rt.heap.release(main_out)?;
        assert_eq!(
            (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
            (0, 0),
            "{file}: heap leak/poison"
        );
    }
    assert_eq!(total, 11, "expected 11 pure-Zed test functions");
    Ok(())
}

#[test]
fn test_02_rust_crate_parity_syntax_resolve_types() -> TestRes {
    let messy = concat!(
        "import beta.{b};\n\nimport alpha.{a};\n\n",
        "sum_dot(n: int) -> int {\n  frame = loop i { initial .acc = 0; while i < n; acc' = acc + i; };\n",
        "  frame.acc\n}\n",
        "bi_demo() -> int <-> Utf8String = { 1 <-> \"one\", 2 <-> \"two\" };\n",
    );
    let c1 = format_source_canonical_with_mode(FileId(0), messy, DotAssign)
        .map_err(|e| format!("CanonFmt pass 1: {e:?}"))?;
    let c2 = format_source_canonical_with_mode(FileId(0), &c1.formatted, DotAssign)
        .map_err(|e| format!("CanonFmt pass 2: {e:?}"))?;
    assert_eq!(c1.formatted, c2.formatted, "canon(canon(x)) != canon(x)");
    assert!(
        c1.formatted.contains("import beta.{b};\nimport alpha.{a};"),
        "consecutive imports must be packed without blank lines: {}",
        c1.formatted
    );
    verify_formatted_ast_equality(FileId(0), messy, &c1.formatted)
        .map_err(|e| format!("AST equality: {e:?}"))?;
    assert!(
        format_source_canonical_with_mode(FileId(0), "x = \"unterminated", DotAssign).is_err(),
        "negative control: unterminated string must fail closed"
    );

    let build_cycles = |order: [&str; 4]| {
        let mut it = StringInterner::new();
        let mut g = UnitGraph::new();
        let mut ids = std::collections::BTreeMap::new();
        for name in order {
            let sym = it.intern(name);
            ids.insert(name, (g.add_unit(vec![sym]), sym));
        }
        let mk = |sym, off| ImportSpec {
            path: vec![sym],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::new(FileId(0), BytePos(off), BytePos(off + 4)),
        };
        g.add_import(ids["gamma"].0, mk(ids["alpha"].1, 10));
        g.add_import(ids["alpha"].0, mk(ids["beta"].1, 20));
        g.add_import(ids["beta"].0, mk(ids["gamma"].1, 30));
        g.add_import(ids["self_mod"].0, mk(ids["self_mod"].1, 40));
        canonical_import_cycles(&g, &it)
            .iter()
            .map(|r| r.format_chain(&it))
            .collect::<Vec<_>>()
    };
    let cyc_fwd = build_cycles(["gamma", "alpha", "beta", "self_mod"]);
    let cyc_rev = build_cycles(["self_mod", "beta", "alpha", "gamma"]);
    assert_eq!(cyc_fwd, cyc_rev, "SCC cycles order-invariant");
    assert_eq!(cyc_fwd.len(), 2);

    let mut a = TypeArena::new();
    let t2 = a.int_singleton(Int::from(2_i64));
    let t05 = a.int_interval(Interval::from_i64(0, 5));
    let t610 = a.int_interval(Interval::from_i64(6, 10));
    let t010 = a.int_interval(Interval::from_i64(0, 10));
    let teven = a.int_congruence(Congruence::new(Int::from(2_i64), Int::from(0_i64)));
    let tu = a.union([t05, t610]);
    let ti = a.inter([t010, teven]);
    let td = a.diff(t010, t610);
    let ta = a.atom(SymId(7));
    assert!(is_subtype(&a, t2, t05)? && is_subtype(&a, t05, t010)? && !is_subtype(&a, t010, t05)?);
    assert!(is_equiv(&a, tu, t010)? && is_equiv(&a, td, t05)? && is_subtype(&a, t2, ti)?);
    assert!(is_disjoint(&a, t05, t610)? && is_disjoint(&a, t010, ta)?);
    Ok(())
}

#[test]
fn test_03_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let staged = StagedSuite::new("fourway")?;
    for file in [
        "t01_syntax_lexer_parser_canonfmt.zed",
        "t02_resolve_scopes_tarjan_cycles.zed",
        "t04_pmu_scaling_kernels.zed",
    ] {
        audit_staged_4way_and_elf(&staged, file, "int:42")?;
    }
    Ok(())
}

#[test]
fn test_04_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let staged = StagedSuite::new("pmu")?;
    let ws = compile_workspace_file(
        &staged.root.join(BENCH_FILE),
        dot_pkg_cfg(MiddleEndLevel::Off),
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws.compiled.ok_or("missing bench unit")?;
    let res = unit.residual().ok_or("missing bench residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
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
    let r_o1 = run_z("port_srt_bimap_o1", "bench_o1_bimap_arrow_zero", 512)?;
    assert_pmu(&r_o1, BytesExpectation::ExpectZero, 1.5, 1.0);
    let r_zlin = run_z("port_srt_span_zlin", "bench_linear_span_scan_zero", 2_048)?;
    assert_pmu(&r_zlin, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(rt.borrow().heap.live_objects(), 0);
    assert_eq!(rt.borrow().heap.unique_poison_trips(), 0);

    let mut last_alloc: Option<ScalingReport> = None;
    for (fn_name, n_small) in [
        ("bench_alloc_scope_undo_trail", 128),
        ("bench_alloc_int_span_merge", 128),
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
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        );
        last_alloc = Some(rep);
    }
    let alloc_rep = last_alloc.ok_or("missing alloc PMU report")?;
    run_pmu_negative_controls(&r_zlin, &alloc_rep)
}
