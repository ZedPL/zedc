//! Audit & Core-0 Hardware-PMU `1x -> 8x` scaling suite for `docs/ZED_STYLE_GUIDE.md`,
//! MCP style-guide refactor (`zed://docs/style-guide` + `zed-style-guide`), and selfhost
//! MCP mirror hygiene (`zed/selfhost/zedc/{mcp_schemas,protocol_commands}.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::OptLevel;
use zed_diag::Severity;
use zed_driver::{
    CompileConfig, DiagFormat, OracleConfig, RunConfig, compile_source_with_mode,
    format_source_with_mode, run_jit, verify_unit_differential,
};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[derive(Clone, Debug)]
struct StyleSnippet {
    start_line: usize,
    index: usize,
    code: String,
}

fn repo_root() -> Result<PathBuf, Box<dyn Error>> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .ok_or_else(|| "unable to locate workspace root".into())
}

fn extract_zed_fences(markdown: &str) -> Vec<StyleSnippet> {
    let mut out = Vec::new();
    let lines: Vec<&str> = markdown.lines().collect();
    let mut i = 0usize;
    let mut index = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed == "```zed" {
            let start_line = i + 1;
            i += 1;
            let mut body = Vec::new();
            while i < lines.len() && lines[i].trim() != "```" {
                body.push(lines[i]);
                i += 1;
            }
            index += 1;
            let mut code = body.join("\n");
            code.push('\n');
            out.push(StyleSnippet {
                start_line,
                index,
                code,
            });
        }
        i += 1;
    }
    out
}

fn verify_style_snippet(snip: &StyleSnippet) -> Result<(), String> {
    let label = format!(
        "docs/ZED_STYLE_GUIDE.md:{} (#{})",
        snip.start_line, snip.index
    );
    for (off, line) in snip.code.lines().enumerate() {
        let cols = line.chars().count();
        if cols > 92 {
            return Err(format!(
                "{label}+L{}: line has {cols} cols (max 92 for GFM)",
                off + 1
            ));
        }
    }
    let name = format!("style_guide_{}_{}", snip.index, snip.start_line);
    let mut unit = compile_source_with_mode(
        &format!("{name}.zed"),
        &snip.code,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("{label}: compile err: {e}"))?;
    if unit.has_errors() {
        return Err(format!(
            "{label}: compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        ));
    }
    let warnings: Vec<String> = unit
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| {
            d.severity == Severity::Warning
                && (d.labels.is_empty()
                    || d.labels.iter().any(|l| {
                        l.span.file == unit.file_id && l.span.start.as_usize() < snip.code.len()
                    }))
        })
        .map(|d| format!("{}: {}", d.code.as_str(), d.headline))
        .collect();
    if !warnings.is_empty() {
        return Err(format!("{label}: --deny-warnings violations: {warnings:?}"));
    }
    let fmt_out =
        format_source_with_mode(&format!("{name}.zed"), &snip.code, SyntaxMode::DotAssign)
            .map_err(|e| format!("{label}: fmt error: {e}"))?;
    if fmt_out.formatted != snip.code {
        return Err(format!(
            "{label}: canonical zedc fmt drift detected\n--- actual ---\n{}\n--- expected ---\n{}",
            snip.code, fmt_out.formatted
        ));
    }
    if snip
        .code
        .lines()
        .any(|l| l.trim_start().starts_with("main()"))
    {
        verify_unit_differential(&name, &mut unit, &OracleConfig::default())
            .map_err(|e| format!("{label}: 4-way differential parity failed: {e}"))?;
        let pre_cfg = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            use_residual: false,
            ..RunConfig::default()
        };
        let r_pre = run_jit(&unit, &pre_cfg, None).map_err(|e| format!("{label}: pre JIT: {e}"))?;
        let r_post = run_jit(&unit, &RunConfig::default(), None)
            .map_err(|e| format!("{label}: post JIT: {e}"))?;
        if r_pre.canonical != r_post.canonical {
            return Err(format!(
                "{label}: pre vs post JIT mismatch: {} != {}",
                r_pre.canonical, r_post.canonical
            ));
        }
        if r_pre.live_objects != 0 || r_post.live_objects != 0 {
            return Err(format!(
                "{label}: RC leak (pre={}, post={})",
                r_pre.live_objects, r_post.live_objects
            ));
        }
    }
    Ok(())
}

fn assert_linear_pmu(rep: &ScalingReport, expect: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_mcp_style_guide_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(expect)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > preferred {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "bytes ratio {:.2}x > hard limit {:.2}x",
            br,
            HARD_LIMIT_RATIO
        );
    }
    Ok(())
}

#[test]
fn t01_style_guide_hygiene_fmt_check_and_4way_elf_parity() -> TestRes {
    let root = repo_root()?;
    let md = fs::read_to_string(root.join("docs/ZED_STYLE_GUIDE.md"))?;
    let loc = md.lines().count();
    assert!(loc <= 495, "docs/ZED_STYLE_GUIDE.md has {loc} LOC (> 495)");
    assert!(!md.contains(concat!("/", "home/")), "host path leak");
    assert!(
        !md.to_ascii_lowercase().contains(concat!("zed", "lang")),
        "branding leak"
    );

    let fences = extract_zed_fences(&md);
    assert!(
        fences.len() >= 8,
        "expected >= 8 runnable zed fences in docs/ZED_STYLE_GUIDE.md, got {}",
        fences.len()
    );
    for snip in &fences {
        verify_style_snippet(snip)?;
    }
    Ok(())
}

#[test]
fn t02_selfhost_mcp_schemas_and_protocol_hygiene_and_fmt() -> TestRes {
    let root = repo_root()?;
    for rel in [
        "zed/selfhost/zedc/mcp_schemas.zed",
        "zed/selfhost/zedc/protocol_commands.zed",
    ] {
        let src = fs::read_to_string(root.join(rel))?;
        assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: banned .filter(");
        assert!(
            !src.contains(concat!("/", "home/")),
            "{rel}: host path leak"
        );
        assert!(
            !src.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "{rel}: branding leak"
        );
        assert!(
            src.contains("URI_STYLE_GUIDE") && src.contains("zed-style-guide"),
            "{rel}: missing style-guide MCP exposure"
        );
        for (idx, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", idx + 1);
        }
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt drift detected");
    }
    Ok(())
}

#[test]
fn t03_fail_closed_negative_controls_reject_drift_warnings_and_errors() -> TestRes {
    let bad_cases = [
        ("retired_local", "main() -> int { local x = 1; x }\n"),
        ("unhandled_div", "main() -> int = 10 div 0;\n"),
        ("fmt_drift", "main() -> int = { 1 };\n"),
        ("unused_warn", "main() -> int { dead = 1 + 2; 0 }\n"),
        (
            "wide_93",
            "main() -> int = 1;  // 0123456789012345678901234567890123456789012345678901234567890123456789\n",
        ),
    ];
    for (tag, code) in bad_cases {
        let snip = StyleSnippet {
            start_line: 1,
            index: 1,
            code: code.to_owned(),
        };
        assert!(
            verify_style_snippet(&snip).is_err(),
            "negative control `{tag}` unexpectedly passed style snippet verifier"
        );
    }
    Ok(())
}

#[test]
fn t04_core0_pmu_style_guide_extraction_scan_and_fmt_1x_to_8x() -> TestRes {
    let root = repo_root()?;
    let style_md = fs::read_to_string(root.join("docs/ZED_STYLE_GUIDE.md"))?;
    let unit_src = "REG = { #fp <-> 29, #lr <-> 30 };\nmain() -> int = REG[REG.inv[30]];\n";

    let rep_scan = check_scaling(
        "style_guide_zero_alloc_line_scan_1x_8x",
        16,
        5,
        |n| n,
        |&n| {
            let mut count = 0usize;
            for _ in 0..n {
                for line in style_md.lines() {
                    if line.starts_with("## ") {
                        count = count.wrapping_add(line.len());
                    }
                }
            }
            black_box(count)
        },
    )?;
    assert_linear_pmu(&rep_scan, BytesExpectation::ExpectZero)?;

    let rep_extract = check_scaling_allocating(
        "style_guide_fence_extract_1x_8x",
        8,
        5,
        |n| n,
        |&n| {
            let mut total = 0usize;
            for _ in 0..n {
                let fences = extract_zed_fences(&style_md);
                total = total.wrapping_add(fences.len());
                keep(&fences);
            }
            black_box(total)
        },
    )?;
    assert_linear_pmu(&rep_extract, BytesExpectation::MustAllocate)?;

    let rep_fmt = check_scaling_allocating(
        "style_guide_snippet_fmt_1x_8x",
        4,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..n {
                if let Ok(out) =
                    format_source_with_mode("style_pmu.zed", unit_src, SyntaxMode::DotAssign)
                {
                    acc = acc.wrapping_add(out.formatted.len());
                    keep(&out.formatted);
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear_pmu(&rep_fmt, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn t05_core0_pmu_fail_closed_quadratic_negative_control() -> TestRes {
    let res = check_scaling(
        "style_guide_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected BenchError::WorkLimitExceeded negative control, got {res:?}"
    );
    Ok(())
}
