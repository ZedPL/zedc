//! Verification oracle for Wave 27 `CanonFmt` fuzzing:
//! - Strict 2-space & 4-space idempotence + cross-indent round-trips:
//!   `canon2(canon2(x)) == canon2(x)`, `canon4(canon4(x)) == canon4(x)`,
//!   `canon2(canon4(x)) == canon2(x)`, `canon4(canon2(x)) == canon4(x)`.
//! - Lossless AST & comment-anchor equivalence via `verify_formatted_ast_equality`
//!   and direct `check_modules_structurally_equal`.
//! - 110-column line wrapping bound and packed consecutive `import` check.
//! - 4-way differential execution equivalence across original, `canon2`, and `canon4`
//!   (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF `< 1 MB`,
//!   `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
//!   `unique_poison_trips() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode as DriverSyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::format::doc::{CANON_LINE_WIDTH, IndentWidth, format_source_canonical_with_indent};
use zed_syntax::{
    CanonicalFormatError, SyntaxMode, check_modules_structurally_equal, parse_module_with_mode,
    verify_formatted_ast_equality,
};

use super::prng::FuzzCase;

/// Common fallible test result alias.
pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary statistics for a verified batch of fuzz cases.
#[derive(Clone, Copy, Debug, Default)]
pub struct BatchStats {
    pub cases: usize,
    pub max_cols_indent2: usize,
    pub max_cols_indent4: usize,
    pub lines_wrapped_4: usize,
}

/// Computes the maximum Unicode scalar column width across all lines in `text`.
#[must_use]
pub fn max_line_cols(text: &str) -> usize {
    text.split('\n')
        .map(|line| line.chars().count())
        .max()
        .unwrap_or(0)
}

fn find_overlong_line(text: &str, limit: usize) -> Option<(usize, usize, &str)> {
    for (idx, line) in text.split('\n').enumerate() {
        let cols = line.chars().count();
        if cols > limit {
            return Some((idx + 1, cols, line));
        }
    }
    None
}

fn assert_packed_imports(label: &str, formatted: &str) -> TestRes {
    let lines: Vec<&str> = formatted.lines().collect();
    let mut prev_import_idx: Option<usize> = None;
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("import ") {
            if let Some(prev) = prev_import_idx {
                let between = &lines[prev + 1..idx];
                let all_blank = between.iter().all(|l| l.trim().is_empty());
                if !between.is_empty() && all_blank {
                    return Err(format!(
                        "[{label}] blank line between consecutive imports at lines {}..{}:\n{formatted}",
                        prev + 1,
                        idx + 1
                    )
                    .into());
                }
            }
            prev_import_idx = Some(idx);
        } else if !trimmed.is_empty() && !trimmed.starts_with("//") {
            prev_import_idx = None;
        }
    }
    Ok(())
}

fn verify_fresh_ast_eq(label: &str, lhs: &str, rhs: &str) -> TestRes {
    let mut lhs_int = Interner::new();
    let lhs_out = parse_module_with_mode(FileId(0), lhs, &mut lhs_int, SyntaxMode::DotAssign);
    if !lhs_out.errors.is_empty() {
        return Err(format!("[{label}] lhs parse failed: {:?}", lhs_out.errors).into());
    }
    let mut rhs_int = Interner::new();
    let rhs_out = parse_module_with_mode(FileId(0), rhs, &mut rhs_int, SyntaxMode::DotAssign);
    if !rhs_out.errors.is_empty() {
        return Err(format!("[{label}] rhs parse failed: {:?}", rhs_out.errors).into());
    }
    check_modules_structurally_equal(
        &lhs_out.arena,
        &lhs_int,
        &lhs_out.top_decls,
        &rhs_out.arena,
        &rhs_int,
        &rhs_out.top_decls,
    )
    .map_err(|m| format!("[{label}] AST structural mismatch: {m:?}"))?;
    Ok(())
}

/// Verifies all formatting invariants for a single [`FuzzCase`], returning
/// `(canon2, canon4)` on success.
pub fn verify_case_formatting(case: &FuzzCase) -> Result<(String, String), Box<dyn Error>> {
    let fid = FileId(0);
    let c2 =
        format_source_canonical_with_indent(fid, &case.source, IndentWidth::Two).map_err(|e| {
            format!(
                "[{}] canon2 failed: {e:?}\n---SRC---\n{}",
                case.name, case.source
            )
        })?;
    let c4 =
        format_source_canonical_with_indent(fid, &case.source, IndentWidth::Four).map_err(|e| {
            format!(
                "[{}] canon4 failed: {e:?}\n---SRC---\n{}",
                case.name, case.source
            )
        })?;

    // Strict idempotence under both --indent 2 and --indent 4.
    let c2_again = format_source_canonical_with_indent(fid, &c2.formatted, IndentWidth::Two)?;
    assert!(
        !c2_again.changed && c2_again.formatted == c2.formatted,
        "[{}] canon2(canon2(x)) != canon2(x)",
        case.name
    );

    let c4_again = format_source_canonical_with_indent(fid, &c4.formatted, IndentWidth::Four)?;
    assert!(
        !c4_again.changed && c4_again.formatted == c4.formatted,
        "[{}] canon4(canon4(x)) != canon4(x)",
        case.name
    );

    // Cross-indent idempotence: canon2(canon4(x)) == canon2(x) and canon4(canon2(x)) == canon4(x).
    let c2_from_4 = format_source_canonical_with_indent(fid, &c4.formatted, IndentWidth::Two)?;
    assert_eq!(
        c2_from_4.formatted, c2.formatted,
        "[{}] canon2(canon4(x)) != canon2(x)",
        case.name
    );
    let c4_from_2 = format_source_canonical_with_indent(fid, &c2.formatted, IndentWidth::Four)?;
    assert_eq!(
        c4_from_2.formatted, c4.formatted,
        "[{}] canon4(canon2(x)) != canon4(x)",
        case.name
    );

    // Lossless AST + comment-anchor equivalence across original, canon2, and canon4.
    verify_formatted_ast_equality(fid, &case.source, &c2.formatted)
        .map_err(|e| format!("[{}] verify orig vs canon2: {e:?}", case.name))?;
    verify_formatted_ast_equality(fid, &case.source, &c4.formatted)
        .map_err(|e| format!("[{}] verify orig vs canon4: {e:?}", case.name))?;
    verify_formatted_ast_equality(fid, &c2.formatted, &c4.formatted)
        .map_err(|e| format!("[{}] verify canon2 vs canon4: {e:?}", case.name))?;
    verify_fresh_ast_eq(&case.name, &c2.formatted, &c4.formatted)?;

    // Packed consecutive imports invariant.
    assert_packed_imports(&format!("{}:indent2", case.name), &c2.formatted)?;
    assert_packed_imports(&format!("{}:indent4", case.name), &c4.formatted)?;

    // 110-column line wrapping bound.
    if case.expect_max_110 {
        if let Some((ln, cols, text)) = find_overlong_line(&c2.formatted, CANON_LINE_WIDTH) {
            return Err(format!(
                "[{}] canon2 line {ln} has {cols} > {} cols: {text:?}",
                case.name, CANON_LINE_WIDTH
            )
            .into());
        }
        if let Some((ln, cols, text)) = find_overlong_line(&c4.formatted, CANON_LINE_WIDTH) {
            return Err(format!(
                "[{}] canon4 line {ln} has {cols} > {} cols: {text:?}",
                case.name, CANON_LINE_WIDTH
            )
            .into());
        }
    }

    Ok((c2.formatted, c4.formatted))
}

/// Verifies a full batch of [`FuzzCase`]s and returns aggregate stats.
pub fn verify_format_batch(family: &str, cases: &[FuzzCase]) -> Result<BatchStats, Box<dyn Error>> {
    let mut stats = BatchStats::default();
    for case in cases {
        let (c2, c4) = verify_case_formatting(case)?;
        stats.cases += 1;
        stats.max_cols_indent2 = stats.max_cols_indent2.max(max_line_cols(&c2));
        stats.max_cols_indent4 = stats.max_cols_indent4.max(max_line_cols(&c4));
        if c4.lines().count() > c2.lines().count() {
            stats.lines_wrapped_4 += 1;
        }
    }
    eprintln!(
        "[wave27:{family}] PASS {} cases (max_cols indent2={}, indent4={}, extra_wrap_4={})",
        stats.cases, stats.max_cols_indent2, stats.max_cols_indent4, stats.lines_wrapped_4
    );
    Ok(stats)
}

/// Verifies 4-way execution equivalence (`zed-kernel` == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF `< 1 MB`, `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
/// `unique_poison_trips() == 0`) across original, `canon2`, and `canon4` outputs.
pub fn verify_4way_formatted_equivalence(case: &FuzzCase) -> TestRes {
    assert!(
        case.executable,
        "[{}] case is not marked executable",
        case.name
    );
    let (c2, c4) = verify_case_formatting(case)?;

    let rep_orig = verify_differential_with_mode(
        &format!("{}_orig", case.name),
        &case.source,
        &OracleConfig::default(),
        DriverSyntaxMode::DotAssign,
    )?;
    let rep_c2 = verify_differential_with_mode(
        &format!("{}_c2", case.name),
        &c2,
        &OracleConfig::default(),
        DriverSyntaxMode::DotAssign,
    )?;
    let rep_c4 = verify_differential_with_mode(
        &format!("{}_c4", case.name),
        &c4,
        &OracleConfig::default(),
        DriverSyntaxMode::DotAssign,
    )?;

    for (tag, rep) in [
        ("orig", &rep_orig),
        ("canon2", &rep_c2),
        ("canon4", &rep_c4),
    ] {
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{}:{tag}] pre-PE mismatch",
            case.name
        );
        assert_eq!(
            rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
            "[{}:{tag}] post-PE mismatch",
            case.name
        );
        assert_eq!(
            rep.jit_post_pe_canonical, rep.aot_canonical,
            "[{}:{tag}] AOT mismatch",
            case.name
        );
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{}:{tag}] ELF >= 1 MB",
            case.name
        );
    }
    assert_eq!(
        rep_orig.kernel_canonical, rep_c2.kernel_canonical,
        "[{}] orig != canon2 execution result",
        case.name
    );
    assert_eq!(
        rep_orig.kernel_canonical, rep_c4.kernel_canonical,
        "[{}] orig != canon4 execution result",
        case.name
    );

    // Explicitly audit the canon4 Release AOT ELF + zero-leak JIT execution.
    let unit = compile_source_with_mode(
        &format!("{}_c4_audit", case.name),
        &c4,
        CompileConfig::at(MiddleEndLevel::Release),
        DriverSyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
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
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{}] JIT heap leak", case.name);
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[{}] unique poison trip",
        case.name
    );

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_wave27_4way_{}_{}_{seq}",
        case.name,
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        audit.debug_bytes, 0,
        "[{}] stripped ELF has debug bytes",
        case.name
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[{}] AOT exited with {run:?}",
        case.name
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep_c4.aot_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

/// Fail-closed negative control proving `verify_formatted_ast_equality` rejects
/// semantic AST mutations.
pub fn verify_ast_mismatch_negative_control() -> TestRes {
    let orig = "f(x: int) -> int {\n  x + 1\n}\n";
    let mutated = "f(x: int) -> int {\n    x + 2\n}\n";
    let res = verify_formatted_ast_equality(FileId(0), orig, mutated);
    assert!(
        matches!(res, Err(CanonicalFormatError::AstMismatch { .. })),
        "expected AstMismatch negative control to fail closed, got {res:?}"
    );
    Ok(())
}
