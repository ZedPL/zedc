//! Pure-Zed test port harness for `zed/tests/port_rust_suites/cli_lsp_mcp_doc/**`:
//! 1. Native Cranelift JIT execution of all inline `test { ... }` / `test_*` cases (`run_tests_file`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATH, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`) across standalone suites AND direct `zed/selfhost/zedc/` +
//!    `zed/tooling/` probes.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//!    controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_tests_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_FILES: &[(&str, &str)] = &[
    ("t01_cli_switches.zed", "int:5"),
    ("t02_lsp_dirty_cone.zed", "int:4"),
    ("t03_mcp_19tools_framing.zed", "int:4"),
    ("t04_doc_markdown_extract.zed", "int:3"),
    ("t05_cli_lsp_mcp_doc_scaling_kernels.zed", "int:128"),
];

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
);

const DIRECT_SELFHOST_PROBE: &str = r#"
import zedc.commands.{default_stack_limit, normalize_top_level_format_args};
import zedc.core.json_writer.{jw_begin_obj, jw_end_obj, jw_finish, jw_new};
import zedc.lsp_diagnostics.{byte_offset_to_lsp_pos};
import zedc.mcp_schemas.{
  MCP_PROTOCOL_VERSION, URI_AUTHORING_PROMPT, URI_SKILLS_INDEX, write_mcp_initialize_result,
  write_mcp_prompts_list_result, write_mcp_resources_list_result, write_mcp_tools_list_result,
};

main() -> int {
  norm = normalize_top_level_format_args(["zedc", "--format=json", "check", "a.zed"]);
  cli_ok = default_stack_limit() == 4096 && norm.len >= 4;
  pos = byte_offset_to_lsp_pos("a = 1;\r\nb = 2;", 8);
  lsp_ok = pos.line == 1 && pos.character == 0;
  ver_ok = MCP_PROTOCOL_VERSION == "2024-11-05"
    && URI_AUTHORING_PROMPT == "zed://prompt/authoring"
    && URI_SKILLS_INDEX == "zed://skills/index";
  init_j = jw_finish(jw_end_obj(write_mcp_initialize_result(jw_begin_obj(jw_new()))));
  tools_j = jw_finish(jw_end_obj(write_mcp_tools_list_result(jw_begin_obj(jw_new()))));
  res_j = jw_finish(jw_end_obj(write_mcp_resources_list_result(jw_begin_obj(jw_new()))));
  prompts_j = jw_finish(jw_end_obj(write_mcp_prompts_list_result(jw_begin_obj(jw_new()))));
  mcp_ok = init_j.byte_len > 40 && tools_j.byte_len > 200 && res_j.byte_len > 40 && prompts_j.byte_len > 40;
  (if cli_ok then 1 else 0) + (if lsp_ok then 2 else 0) + (if ver_ok then 4 else 0) + (if mcp_ok then 8 else 0)
}
"#;

const SELFHOST_ZEDC_FILES: &[&str] = &[
    "zedc/commands.zed",
    "zedc/core/json_writer.zed",
    "zedc/core/text.zed",
    "zedc/lsp_diagnostics.zed",
    "zedc/lsp_json.zed",
    "zedc/lsp_json_lex.zed",
    "zedc/lsp_json_parse.zed",
    "zedc/lsp_reflow.zed",
    "zedc/mcp_schemas.zed",
];

const DIRECT_TOOLING_PROBE: &str = r#"
import doc_cover.doc_gen.{DocDecl, DocFence, doc_check_fences, doc_filter_public_decls, doc_render_markdown};
import lsp_core.dag.{dag_apply_edit, dag_build_workspace_linear, dag_ok, dag_validate, dom_types};

main() -> int {
  dag = dag_build_workspace_linear(6);
  e_res = dag_apply_edit(dag, 0, 99999, 88888, dom_types());
  dag_ok_all = dag_validate(dag) == dag_ok() && e_res.ok && e_res.evaluated >= 1;
  decls = [
    DocDecl(name: "f", signature: "f() -> int", source_text: "f() -> int = 1;", summary: "Pub.", public: true, doc_hidden: false),
    DocDecl(name: "h", signature: "h() -> int", source_text: "h() -> int = 2;", summary: "Hid.", public: true, doc_hidden: true),
  ];
  fences = [
    DocFence(id: 0, kind: #run, code: "1 + 1", expected_diag_or_val: "2", actual_diag_or_val: "2", compiled_ok: true, executed_ok: true),
    DocFence(id: 1, kind: #pseudo, code: "...", expected_diag_or_val: "", actual_diag_or_val: "", compiled_ok: false, executed_ok: false),
  ];
  frep = doc_check_fences(fences);
  doc_ok = doc_filter_public_decls(decls).len == 1 && doc_render_markdown("demo", decls).byte_len > 20
    && frep.passed == 1 && frep.skipped == 1 && frep.errors.len == 0;
  (if dag_ok_all then 1 else 0) + (if doc_ok then 2 else 0)
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_port_clmd_{tag}_{}_{seq}", std::process::id()));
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

fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/cli_lsp_mcp_doc")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_clmd_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_tree_entry(
    tag: &str,
    base: &Path,
    libs: &[&str],
    extra_files: &[&str],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    for &lib in libs {
        copy_zed_tree(&base.join(lib), &tmp.0.join(lib))?;
    }
    for &rel in extra_files {
        let dst = tmp.0.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::copy(base.join(rel), dst)?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    if !want.is_empty() {
        assert_eq!(report.kernel_canonical, want, "{name} kernel mismatch");
    }
    let k = &report.kernel_canonical;
    assert_eq!(&report.jit_pre_pe_canonical, k, "{name} pre-PE != kernel");
    assert_eq!(&report.jit_post_pe_canonical, k, "{name} post-PE != kernel");
    assert_eq!(&report.aot_canonical, k, "{name} AOT != kernel");

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name} compile errors");
    let res = unit.residual().ok_or("missing residual")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{name} leaked heap objects");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{name} tripped unique poison"
    );

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port_clmd_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_clmd_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn run_jit_kernel(
    jit: &JitModule,
    fn_sym: zed_intern::SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        label,
        n_small,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    Ok(rep)
}

#[test]
fn port_suite_cli_lsp_mcp_doc_pure_zed_test_blocks() -> TestRes {
    let dir = suite_dir();
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, _) in SUITE_FILES {
        let rep = run_tests_file(&dir.join(file), &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_clmd_tests] {file}: passed={}", rep.passed);
    }
    assert!(total_passed >= 20, "expected >= 20 pure-Zed test cases");
    Ok(())
}

#[test]
fn port_suite_cli_lsp_mcp_doc_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_4way_and_stripped_elf(file.trim_end_matches(".zed"), &src, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_cli_lsp_mcp_doc_direct_selfhost_and_tooling_4way() -> TestRes {
    let selfhost_src = link_tree_entry(
        "selfhost_zedc",
        &repo_root().join("zed/selfhost"),
        &["diag", "ds", "hash", "intern", "span", "syntax"],
        SELFHOST_ZEDC_FILES,
        DIRECT_SELFHOST_PROBE,
    )?;
    audit_4way_and_stripped_elf("direct_selfhost_zedc", &selfhost_src, "int:15")?;

    let tooling_src = link_tree_entry(
        "tooling_lsp_doc",
        &repo_root().join("zed/tooling"),
        &["lsp_core", "doc_cover"],
        &[],
        DIRECT_TOOLING_PROBE,
    )?;
    audit_4way_and_stripped_elf("direct_tooling_lsp_doc", &tooling_src, "int:3")?;
    Ok(())
}

#[test]
fn port_suite_cli_lsp_mcp_doc_hygiene_and_fmt_check() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        assert!(src.lines().count() <= 500, "{file} exceeds 500 LOC");
        assert!(
            src.lines().map(str::len).max().unwrap_or(0) <= 110,
            "{file} exceeds 110 cols"
        );
        assert!(!src.contains(".filter("), "{file} uses .filter(");
        assert!(
            !src.contains(concat!("/", "home", "/")),
            "{file} contains forbidden host path"
        );
        assert!(src.contains("test {"), "{file} missing inline test block");
        let canon = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("canonical fmt failed for {file}: {e}"))?;
        assert!(
            !canon.changed && src == canon.formatted,
            "{file} has CanonFmt(DotAssign) drift"
        );
    }
    Ok(())
}

#[test]
fn pmu_cli_lsp_mcp_doc_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join("t05_cli_lsp_mcp_doc_scaling_kernels.zed"))?;
    let unit = compile_source_with_mode(
        "t05_cli_lsp_mcp_doc_scaling_kernels",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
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

    for (fn_name, label) in [
        ("bench_cli_eq_expand_linear", "cli_eq_expand_256_to_2048"),
        ("bench_lsp_dirty_cone_linear", "lsp_dirty_cone_256_to_2048"),
        ("bench_mcp_json_frame_linear", "mcp_json_frame_256_to_2048"),
        ("bench_doc_fence_scan_linear", "doc_fence_scan_256_to_2048"),
    ] {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_kernel(&jit, sym, label, 256)?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    }

    let sym_o1 = unit
        .interner
        .get("bench_mcp_tool_lookup_o1")
        .ok_or("missing o1 fn")?;
    let rep_o1 = run_jit_kernel(&jit, sym_o1, "mcp_tool_lookup_o1", 64)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "clmd_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_v = check_scaling_allocating(
        "clmd_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "clmd_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
