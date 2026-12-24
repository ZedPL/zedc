//! Configurable/4-space `CanonFmt` engine prep (`docs/TODO.md §1.2`):
//! Rust `zed-syntax` == Pure-Zed `zed/selfhost/syntax/fmt_config.zed` bit-identical parity,
//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler syms, `0` leaks),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x`) + fail-closed negative controls.
//!
//! Run: `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test feat_canon_fmt_4space_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, CanonFmtConfig, CanonicalFormatError, canon4, canon4_imports_packed,
    canon4_max_line_cols, check_modules_structurally_equal_with_mode, format_source_4space,
    format_source_canonical, format_source_with_config, parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_selfhost_entry(label: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_fmt4sp_{label}_{}_{id}", std::process::id()));
    fs::create_dir(&dir)?;
    let tmp = TempDirGuard(fs::canonicalize(&dir)?);
    let src_root = repo_root().join("zed/selfhost");
    if src_root.join("zed.manifest").exists() {
        fs::copy(src_root.join("zed.manifest"), tmp.0.join("zed.manifest"))?;
    }
    let mut dirs: Vec<PathBuf> = ["span", "intern", "hash", "ds", "syntax"]
        .into_iter()
        .map(|sub| src_root.join(sub))
        .collect();
    while let Some(dir) = dirs.pop() {
        fs::create_dir_all(tmp.0.join(dir.strip_prefix(&src_root)?))?;
        for item in fs::read_dir(dir)? {
            let path = item?.path();
            let dst = tmp.0.join(path.strip_prefix(&src_root)?);
            if path.is_dir() {
                fs::create_dir_all(&dst)?;
                dirs.push(path);
            } else {
                fs::copy(path, dst)?;
            }
        }
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_pruned_jit(linked: &str, entry: &str) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
        FileId(0),
        linked,
        &mut interner,
        zed_check::CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
    assert_eq!(
        (typed.diags.error_count(), typed.diags.warning_count()),
        (0, 0)
    );
    let suffix = format!("_pub_{entry}");
    let (def_id, sym) = resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| {
            let raw = interner.resolve_or_empty(d.name);
            d.is_top && (raw == entry || (raw.starts_with("__zed_u") && raw.ends_with(&suffix)))
        })
        .map(|(id, d)| (id, d.name))
        .ok_or_else(|| format!("missing entry `{entry}`"))?;
    let elab = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::Explicit(vec![def_id]),
        &interner,
    )?;
    let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Fast,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x bytes={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
}

const PARITY_PROBE_SRC: &str = r#"//! Rust <-> Pure-Zed `fmt_config` bit-identical 4-space parity probe.
import span.types.{file_id_new};
import syntax.fmt_config.{canon_fmt_config_custom, format_source_4space, format_source_with_config};

probe_cfg(src: Utf8String, max_col: int) -> Utf8String {
  res = if max_col == 110 then format_source_4space(file_id_new(0), src) else format_source_with_config(
    file_id_new(0),
    src,
    canon_fmt_config_custom(4, max_col, #dotAssign),
  );
  match res {
    #parseFailed(_) -> "__ERR_PARSE__",
    #reparseFailed(_) -> "__ERR_REPARSE__",
    #astMismatch(_) -> "__ERR_AST__",
    #commentRelocated(_) -> "__ERR_COMMENT__",
    out -> out.formatted,
  }
}

main() -> int = 0;
"#;

const FOUR_WAY_CONFIG_SRC: &str = r#"//! 4-way differential parity kernel for `CanonFmtConfig` 4-space scaling & packed-import invariants.
struct Cfg { indent_spaces: int, max_col: int }

scale_step(cfg: Cfg, raw: int) -> int {
  eff = if cfg.indent_spaces == 4 then 4 else 2;
  if raw <= 0 { 0 } else if raw == 2 { eff } else { raw * eff div 2 }
}

max_cols(text: Utf8String) -> int {
  lines = text.split("\n");
  loop i {
    initial .best = 0;
    while i < lines.len;
    line = lines[i];
    best' = max(best, line.len);
  }.best
}

main() -> int {
  cfg4 = Cfg(indent_spaces: 4, max_col: 110);
  cfg2 = Cfg(indent_spaces: 2, max_col: 110);
  s4 = scale_step(cfg4, 2) + scale_step(cfg4, 4);
  s2 = scale_step(cfg2, 2) + scale_step(cfg2, 4);
  sample = "import a.{x};\nimport b.{y};\n\nf(v: int) -> int {\n    res = v + 1;\n    res\n}\n";
  if s4 == 12 && s2 == 6 && max_cols(sample) <= cfg4.max_col then 42 else 1
}
"#;

fn assert_ast_eq(name: &str, orig: &str, formatted: &str) -> TestRes {
    let (mut it_a, mut it_b) = (Interner::new(), Interner::new());
    let pa = parse_module_with_mode(FileId(0), orig, &mut it_a, SyntaxMode::DotAssign);
    let pb = parse_module_with_mode(FileId(0), formatted, &mut it_b, SyntaxMode::DotAssign);
    assert!(
        pa.errors.is_empty() && pb.errors.is_empty(),
        "[{name}] parse errors"
    );
    check_modules_structurally_equal_with_mode(
        &pa.arena,
        &it_a,
        &pa.top_decls,
        &pb.arena,
        &it_b,
        &pb.top_decls,
        SyntaxMode::DotAssign,
    )
    .map_err(|m| format!("[{name}] AST mismatch: {m:?}").into())
}

fn call_probe(
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    src: &str,
    max_col: i64,
    label: &str,
) -> Result<String, Box<dyn Error>> {
    let a0 = kernel_to_word(ctx, &Value::Str(src.to_owned()))?;
    let a1 = kernel_to_word(ctx, &Value::Int(max_col.into()))?;
    let out = jit.call_by_name_owned(sym, ctx, &[&a0, &a1])?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    ctx.heap.release(a1)?;
    ctx.heap.release(a0)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "[{label}] leak/poison"
    );
    match val {
        Value::Str(ref s) => Ok(s.clone()),
        other => Err(format!("[{label}] expected Str, got {other:?}").into()),
    }
}

#[test]
fn test_01_canon_fmt_4space_rust_vs_selfhost_bit_identical_parity() -> TestRes {
    let linked = stage_selfhost_entry("parity", PARITY_PROBE_SRC)?;
    let (jit, probe_sym) = compile_pruned_jit(&linked, "probe_cfg")?;

    let samples: [(&str, &str); 5] = [
        (
            "packed_imports_and_multiline_docs",
            "//! Module docstring line 1.\n//!\n//! Module docstring line 2.\n\nimport alpha.one.{a, b};\n\n\nimport beta.two.{c, d};\n\n/// Function doc line 1.\n///\n/// Function doc line 2.\nid(x: int) -> int = x;\n",
        ),
        (
            "const_map_and_bimap",
            "TAG_CODES = {\n  #alpha -> 1,\n  #beta -> 2,\n  #gamma -> 3,\n  #delta -> 4,\n  #epsilon -> 5,\n  #zeta -> 6,\n  #eta -> 7,\n  #theta -> 8,\n};\n\nOP_BI: (#plus | #minus | #star | #slash | #percent | #caret) <-> Utf8String = {\n  #plus <-> \"plus_op\",\n  #minus <-> \"minus_op\",\n  #star <-> \"star_op\",\n  #slash <-> \"slash_op\",\n  #percent <-> \"percent_op\",\n  #caret <-> \"caret_op\",\n};\n",
        ),
        (
            "records_and_dot_assign_chains",
            "struct Acc { sum: int, count: int, label: Utf8String }\n\nfold_chain(xs: [int], init: Acc) -> Acc {\n  step0 = init with { sum = init.sum + 1, count = init.count + 1 };\n  res = loop i {\n    initial .cur = step0;\n    while i < xs.len;\n    v = xs[i] else #outOfBounds -> 0;\n    cur' = cur with { sum = cur.sum + v, count = cur.count + 1 };\n  }.cur;\n  res\n}\n",
        ),
        (
            "nested_match_if_for_loop",
            "analyze(xs: [int]) -> int {\n  mapped = for x in xs {\n    if x > 0 {\n      match x {\n        1 -> 10,\n        2 -> 20,\n        n -> n * 3,\n      }\n    } else {\n      0\n    }\n  };\n  loop i {\n    initial .total = 0;\n    while i < mapped.len;\n    total' = total + (mapped[i] else #outOfBounds -> 0);\n  }.total\n}\n",
        ),
        (
            "boundary_110_wrapping",
            "compute_weighted_accumulator(first_parameter: int, second_parameter: int, third_parameter: int, fourth_parameter: int) -> int {\n  partial_sum = first_parameter + second_parameter + third_parameter + fourth_parameter;\n  partial_sum * 2\n}\n",
        ),
    ];

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (name, src) in samples {
        let r1 = format_source_4space(FileId(0), src)?;
        let r2 = format_source_4space(FileId(0), &r1.formatted)?;
        assert!(
            !r2.changed && r2.formatted == r1.formatted,
            "[{name}] not idempotent"
        );
        assert_eq!(canon4(src)?, r1.formatted, "[{name}] canon4 mismatch");
        assert!(
            canon4_imports_packed(&r1.formatted),
            "[{name}] imports not packed"
        );
        assert!(
            canon4_max_line_cols(&r1.formatted) <= CANON_LINE_WIDTH,
            "[{name}] > 110 cols"
        );
        assert_ast_eq(name, src, &r1.formatted)?;
        let r_def = format_source_canonical(FileId(0), src)?;
        assert_eq!(
            format_source_with_config(FileId(0), src, CanonFmtConfig::default())?.formatted,
            r_def.formatted
        );
        let zed_out = call_probe(&jit, probe_sym, &mut ctx, src, 110, name)?;
        assert_eq!(r1.formatted, zed_out, "[{name}] Rust != Pure-Zed 4-space");
    }

    let rust_n = format_source_with_config(FileId(0), samples[4].1, CanonFmtConfig::new(4, 72)?)?;
    assert!(canon4_max_line_cols(&rust_n.formatted) <= 72);
    assert_eq!(
        rust_n.formatted,
        call_probe(&jit, probe_sym, &mut ctx, samples[4].1, 72, "narrow72")?
    );

    let ws = load_workspace_from_file(
        &repo_root().join("zed/selfhost/syntax/fmt_indent4_tests.zed"),
        &dot_pkg_config(),
    )?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let (jit_t, main_t) = compile_pruned_jit(&link_workspace_to_source(&ws), "main")?;
    let res_t = jit_t.call_by_name_owned(main_t, &mut ctx, &[])?;
    assert_eq!(res_t.as_ref(&ctx.heap)?.as_word().as_int(), Some(0));
    ctx.heap.release(res_t)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    eprintln!(
        "[feat_canon_fmt_4space_pmu] Rust == Pure-Zed parity PASS (5 suites + narrow72) + 32/32 selfhost tests PASS"
    );
    Ok(())
}

#[test]
fn test_02_four_way_differential_parity_and_aot_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "canon_fmt_4space_4way",
        FOUR_WAY_CONFIG_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        (rep.max_check_executions, rep.kernel_canonical.as_str()),
        (1, "int:42")
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES, "ELF >= 1 MB");

    let unit = compile_source_with_mode(
        "canon_fmt_4space_4way_aot",
        FOUR_WAY_CONFIG_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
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
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(42));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_fmt4sp_4way_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let audit = check_standalone_elf(
        &fs::read(&built.binary.path)?,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:42");
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[feat_canon_fmt_4space_pmu] 4-way PASS (int:42), stripped ELF={} B (< 1 MB), 0 compiler syms, 0 leaks",
        audit.total_bytes
    );
    Ok(())
}

fn synth_rich_module(n_items: usize) -> String {
    let mut src = String::with_capacity(n_items.saturating_mul(220));
    src.push_str("//! Synthetic rich module for 4-space CanonFmt PMU scaling.\n\nimport a.one.{alpha};\nimport b.two.{beta};\n\nstruct Rec { x: int, y: int }\n\n");
    for i in 0..n_items {
        src.push_str(&format!(
            "/// Doc line 1 for item {i}.\n///\n/// Doc line 2 for item {i}.\nfn_{i}(xs: [int], r: Rec) -> int {{\n  u = r with {{ x = r.x + {i} }};\n  ys = for v in xs {{ if v > 0 {{ v + 1 }} else {{ 0 }} }};\n  loop k {{\n    initial .acc = u.x;\n    while k < ys.len;\n    acc' = match (ys[k] else #outOfBounds -> 0) {{\n      0 -> acc,\n      n -> acc + n,\n    }};\n  }}.acc\n}}\n\n"
        ));
    }
    src
}

#[test]
fn test_03_core0_pmu_linear_scaling_and_negative_controls() -> TestRes {
    for (label, use_cfg) in [
        ("format_source_4space_rich_linear", false),
        ("format_source_with_config_4space_linear", true),
    ] {
        let rep = check_scaling(label, 24, 5, synth_rich_module, |src| {
            let out = if use_cfg {
                format_source_with_config(FileId(0), black_box(src), CanonFmtConfig::FOUR_SPACE)
            } else {
                format_source_4space(FileId(0), black_box(src))
            };
            black_box(out.map(|o| o.formatted.len()).unwrap_or(0))
        })?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.work_ratio <= 9.0,
            "{label}: {:.2}x > 9.0x",
            rep.work_ratio
        );
    }

    let rep_o1 = check_scaling(
        "canon_fmt_config_o1_zero_alloc",
        64,
        7,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..4096usize {
                acc = acc
                    .wrapping_add(CanonFmtConfig::FOUR_SPACE.scale_indent(black_box((i + n) & 6)));
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let neg_quad = check_scaling(
        "neg_control_quadratic_must_fail",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_control_unexpected_alloc_must_fail",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        format_source_4space(FileId(0), "f(x: int -> int = {\n"),
        Err(CanonicalFormatError::ParseFailed(_))
    ));
    assert!(CanonFmtConfig::from_cli_args(&["--indent", "3"]).is_err());
    assert!(CanonFmtConfig::from_cli_args(&["--max-col=0"]).is_err());
    Ok(())
}
