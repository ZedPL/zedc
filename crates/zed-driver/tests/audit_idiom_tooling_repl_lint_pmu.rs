//! Hygiene audit, zero bare-magic-number verification, 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `debug_bytes == 0`,
//! `0` compiler symbols, `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `zed/tooling/lint/**`, `zed/tooling/repl/**`, and `zed/tooling/repl.zed`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, format_source_with_mode, verify_differential_with_mode,
    verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const REFACTORED_ZED_FILES: &[&str] = &[
    "zed/tooling/lint/json_depth.zed",
    "zed/tooling/lint/split_assert.zed",
    "zed/tooling/repl.zed",
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/futamura_parse.zed",
    "zed/tooling/repl/futamura_parse_expr.zed",
    "zed/tooling/repl/futamura_dispatch.zed",
];

const REPL_STACK_FILES: &[&str] = &[
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/session.zed",
    "zed/tooling/repl/session_commit.zed",
    "zed/tooling/repl.zed",
    "zed/tooling/repl/futamura_parse.zed",
    "zed/tooling/repl/futamura_parse_expr.zed",
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/repl/futamura_zir_wx.zed",
    "zed/tooling/repl/futamura_native.zed",
    "zed/tooling/repl/futamura.zed",
    "zed/tooling/repl/futamura_redef.zed",
    "zed/tooling/repl/futamura_bench.zed",
    "zed/tooling/repl/futamura_dispatch.zed",
];

const BANNED_ASCII_COMPARISONS: &[&str] = &[
    "== 10", "!= 10", "== 34", "!= 34", "== 35", "== 36", "== 38", "== 40", "== 41", "== 42",
    "== 44", "== 45", "== 47", "== 58", "!= 58", "== 59", "== 60", "== 61", "== 62", "== 91",
    "== 92", "== 93", "== 95", "== 123", "== 124", "== 125",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_idiom_repl_lint_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn assert_no_bare_ascii_magic(rel: &str, src: &str) -> TestRes {
    for (idx, raw_line) in src.lines().enumerate() {
        let code = raw_line.split("//").next().unwrap_or("");
        for pat in BANNED_ASCII_COMPARISONS {
            if code.contains(pat) {
                return Err(format!("{rel}:{}: bare ASCII `{pat}`", idx + 1).into());
            }
        }
        if code.contains("Bytes(") {
            return Err(format!("{rel}:{}: raw `Bytes(...)` literal", idx + 1).into());
        }
    }
    Ok(())
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let mut in_fn: Option<(&str, usize)> = None;
    let mut depth: i32 = 0;
    for (idx, line) in lines.iter().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if in_fn.is_none() {
            let cand = trimmed
                .strip_prefix("local ")
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            if let Some(open) = cand.find('(') {
                let name = &cand[..open];
                let ok_ident = !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !matches!(name, "if" | "while" | "match" | "loop" | "import" | "type");
                if ok_ident && trimmed.contains("->") && trimmed.contains('{') {
                    let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
                    if delta > 0 {
                        in_fn = Some((name, lineno));
                        depth = delta;
                    }
                }
            }
        } else if let Some((name, start)) = in_fn {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                let flen = lineno - start + 1;
                if flen > 80 && !name.starts_with("test_") {
                    return Err(format!("{rel}:{start}: fn `{name}` is {flen} LOC (> 80)").into());
                }
                in_fn = None;
            }
        }
    }
    Ok(())
}

#[test]
fn hygiene_and_zero_bare_magic_numbers() -> TestRes {
    let root = repo_root();
    for rel in REFACTORED_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(lines.len() <= 500, "OVER_500: {rel} has {}", lines.len());
        for (i, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "OVER_110: {rel}:{}", i + 1);
            assert!(!line.contains(".filter("), "STALE_FILTER: {rel}:{}", i + 1);
        }
        check_prod_fn_len(rel, &lines)?;
        assert_no_bare_ascii_magic(rel, &src)?;
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    }

    let jd = fs::read_to_string(root.join("zed/tooling/lint/json_depth.zed"))?;
    let sa = fs::read_to_string(root.join("zed/tooling/lint/split_assert.zed"))?;
    assert!(jd.contains("int_to_dec(") && !jd.contains("jd_int_str"));
    assert!(sa.contains("int_to_dec(") && !sa.contains("sa_int_str"));

    let repl = fs::read_to_string(root.join("zed/tooling/repl.zed"))?;
    assert!(repl.contains("<->") && repl.contains("#unclosedComment"));

    // Negative controls: checker MUST fail closed on raw ASCII comparisons and Bytes(...).
    assert!(assert_no_bare_ascii_magic("neg.zed", "if b == 92 { 1 }").is_err());
    assert!(assert_no_bare_ascii_magic("neg.zed", "x = Bytes(116, 121);").is_err());

    let mut stack = String::new();
    for rel in REPL_STACK_FILES {
        stack.push_str(&fs::read_to_string(root.join(rel))?);
        stack.push('\n');
    }
    let cu = compile_source_with_mode(
        "repl_stack.zed",
        &stack,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !cu.has_errors() && cu.diagnostics.warning_count() == 0,
        "composed 13-file REPL stack diagnostics: {}",
        cu.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

fn verify_stripped_elf(unit: &CompiledUnit, tag: &str, expected_canonical: &str) -> TestRes {
    let elf_path = temp_elf_path(tag);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug_bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "[{tag}] AOT ELF exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_canonical);
    eprintln!(
        "[idiom_repl_lint_4way] {tag}: stripped_elf={} B (< 1 MB), debug_bytes=0, rpaths=0",
        elf_bytes.len()
    );
    Ok(())
}

fn compile_jit(tag: &str, src: &str) -> Result<(JitModule, CompiledUnit), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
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
    Ok((jit, unit))
}

fn verify_inline_four_way(tag: &str, src: &str, expected: i64) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let (jit, unit) = compile_jit(tag, src)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "[{tag}] poison trip");
    verify_stripped_elf(&unit, tag, &rep.kernel_canonical)
}

#[test]
fn four_way_parity_lint_and_repl_stripped_elf() -> TestRes {
    let root = repo_root();

    let lint_entry = root.join("zed/tooling/lint/tests.zed");
    let ws = compile_workspace_file(&lint_entry, PackageConfig::default())?;
    let mut lint_unit = ws.compiled.ok_or("missing lint compiled unit")?;
    assert!(!lint_unit.has_errors() && lint_unit.diagnostics.warning_count() == 0);
    let rep = verify_unit_differential("lint_tests", &mut lint_unit, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:0");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    verify_stripped_elf(&lint_unit, "lint_tests", &rep.kernel_canonical)?;

    let repl_src = format!(
        "{}\nmain() -> int = repl_facade_self_check();\n",
        fs::read_to_string(root.join("zed/tooling/repl.zed"))?
    );
    verify_inline_four_way("repl_facade", &repl_src, 42)?;

    let parse_src = format!(
        "{}\nmain() -> int = rparse_self_check();\n",
        fs::read_to_string(root.join("zed/tooling/repl/parse.zed"))?
    );
    verify_inline_four_way("repl_parse", &parse_src, 42)?;

    let fparse_src = format!(
        "{}\n{}\nmain() -> int = fparse_self_check();\n",
        fs::read_to_string(root.join("zed/tooling/repl/futamura_parse.zed"))?,
        fs::read_to_string(root.join("zed/tooling/repl/futamura_parse_expr.zed"))?
    );
    verify_inline_four_way("futamura_parse", &fparse_src, 42)
}

struct RtOwnedFixture {
    ctx: RefCell<RtContext>,
    arg: Option<OwnedWord>,
}

impl Drop for RtOwnedFixture {
    fn drop(&mut self) {
        if let Some(val) = self.arg.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(val);
            assert_eq!(ctx.heap.live_objects(), 0, "RtOwnedFixture leak");
            assert_eq!(ctx.heap.unique_poison_trips(), 0, "RtOwnedFixture poison");
        }
    }
}

fn eval_jit_1arg(jit: &JitModule, sym: SymId, fx: &RtOwnedFixture) -> i64 {
    let mut ctx = fx.ctx.borrow_mut();
    let Some(arg) = fx.arg.as_ref() else {
        return -1;
    };
    let before_live = ctx.heap.live_objects();
    let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[arg]) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    debug_assert_eq!(ctx.heap.live_objects(), before_live);
    debug_assert_eq!(ctx.heap.unique_poison_trips(), 0);
    val
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[idiom_repl_lint_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[idiom_repl_lint_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < 10.5,
            "bytes ratio {br:.2}x >= 10.5x for `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_repl_parse_zero_alloc() -> TestRes {
    let root = repo_root();
    let parse_src = format!(
        "{}\nmain() -> int = rparse_self_check();\n",
        fs::read_to_string(root.join("zed/tooling/repl/parse.zed"))?
    );
    let (jit, unit) = compile_jit("pmu_rparse", &parse_src)?;
    let build_sym = unit
        .interner
        .get("rparse_build_script_buf")
        .ok_or("no build")?;
    let scan_sym = unit
        .interner
        .get("rparse_scan_script_buf")
        .ok_or("no scan")?;

    let rep = check_scaling(
        "rparse_scan_script_buf_1x_to_8x",
        64,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_word = OwnedWord::int(n as i64);
            let buf = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_word]).ok();
            RtOwnedFixture {
                ctx: RefCell::new(ctx),
                arg: buf,
            }
        },
        |fx| black_box(eval_jit_1arg(&jit, scan_sym, fx)),
    )?;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_scaling_1x_to_8x_lint_json_depth_linear() -> TestRes {
    let root = repo_root();
    let jd_src = format!(
        "{}\n\
         mk_json(n: int) -> Utf8String = loop i {{ while i < n; initial .s = \"{{\"; s' = s ++ \"\\\"a\\\":1,\"; }}.s ++ \"\\\"z\\\":0}}\";\n\
         run_jd(s: Utf8String) -> int = lint_json_depth(s, 64).max_depth_seen;\n\
         main() -> int = run_jd(mk_json(4));\n",
        fs::read_to_string(root.join("zed/tooling/lint/json_depth.zed"))?
    );
    let (jit, unit) = compile_jit("pmu_jd", &jd_src)?;
    let mk_sym = unit.interner.get("mk_json").ok_or("no mk_json")?;
    let run_sym = unit.interner.get("run_jd").ok_or("no run_jd")?;

    let rep = check_scaling(
        "lint_json_depth_1x_to_8x",
        64,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_word = OwnedWord::int(n as i64);
            let s = jit.call_by_name_owned(mk_sym, &mut ctx, &[&n_word]).ok();
            RtOwnedFixture {
                ctx: RefCell::new(ctx),
                arg: s,
            }
        },
        |fx| black_box(eval_jit_1arg(&jit, run_sym, fx)),
    )?;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "idiom_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let rep = check_scaling(
        "idiom_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
