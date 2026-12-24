//! Core-0 Hardware-PMU `1x -> 8x` `O(n)` scaling benchmarks and fail-closed
//! negative controls for Wave 27 `CanonFmt` (`--indent 2` & `--indent 4`).

#![forbid(unsafe_code)]

use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, ScalingReport, WorkExpectation, check_scaling};
use zed_span::FileId;
use zed_syntax::format::doc::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, DocArena, DocId, IndentWidth,
    format_source_canonical_with_indent,
};

use super::oracle::{TestRes, verify_ast_mismatch_negative_control};

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[fuzz_wave27_canonfmt_indent4_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

/// Synthesizes a structurally rich Zed module with `n_blocks` varied functions
/// exercising packed imports, nested closures, `match`, `loop`, `for ... where`,
/// `BiMap`, UFCS chains, and comments.
fn synth_rich_module(n_blocks: usize) -> String {
    let mut src = String::with_capacity(n_blocks.saturating_mul(320) + 128);
    src.push_str(
        "//! Wave 27 PMU scaling module.\n\nimport a.one.{alpha};\nimport b.two.{beta};\n\n",
    );
    for i in 0..n_blocks {
        match i % 4 {
            0 => src.push_str(&format!(
                "/// Closure + UFCS block {i}.\n\
                 fn_u_{i}(x: int) -> int {{\n\
                   xs = [1, 2, 3, 4, 5];\n\
                   xs.where((v: int) -> v > 1).map((v: int) -> v + x + {i}).fold(0, (a: int, b: int) -> a + b)\n\
                 }}\n\n"
            )),
            1 => src.push_str(&format!(
                "fn_m_{i}(x: int) -> int {{\n\
                   // Nested match block.\n\
                   match x % 3 {{\n\
                     0 -> x + {i},\n\
                     n where n > 1 -> n * 2,\n\
                     _ -> 0,\n\
                   }}\n\
                 }}\n\n"
            )),
            2 => src.push_str(&format!(
                "fn_l_{i}(n: int) -> int {{\n\
                   loop k {{\n\
                     initial .acc = {i};\n\
                     while k < n;\n\
                     acc' = acc + k;\n\
                   }}.acc\n\
                 }}\n\n"
            )),
            _ => src.push_str(&format!(
                "fn_c_{i}(xs: [int]) -> [int] {{\n\
                   for j -> v in xs where v > 0 {{ v + j + {i} }}\n\
                 }}\n\n"
            )),
        }
    }
    src
}

fn synth_doc_arena(n_groups: usize) -> (DocArena, DocId) {
    let mut arena = DocArena::new();
    let mut items = Vec::with_capacity(n_groups);
    for i in 0..n_groups {
        let head = arena.text(&format!("fn_{i}(a, b) {{"));
        let body = arena.text(&format!("val_{i} = a + b;"));
        let nl = arena.hard_line();
        let inner = arena.concat(&[nl, body]);
        let nested = arena.nest(CANON_INDENT_WIDTH, inner);
        let rb = arena.static_text("}");
        let block = arena.concat(&[head, nested, nl, rb, nl]);
        items.push(arena.group(block));
    }
    let root = arena.concat(&items);
    (arena, root)
}

/// Runs all Core-0 PMU `1x -> 8x` scaling checks (`IndentWidth::Two`,
/// `IndentWidth::Four`, `DocArena::render_with_indent`, `O(1)` zero-alloc)
/// and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_i4 = check_scaling(
        "wave27_canonfmt_indent4_rich_linear",
        16,
        5,
        synth_rich_module,
        |src| {
            let out =
                format_source_canonical_with_indent(FileId(0), black_box(src), IndentWidth::Four);
            black_box(out.map(|o| o.formatted.len()).unwrap_or(0))
        },
    )?;
    log_rep(&rep_i4);
    rep_i4.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_i4.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_i4.work_ratio < 10.5,
        "indent4 work_ratio {} >= 10.5",
        rep_i4.work_ratio
    );

    let rep_i2 = check_scaling(
        "wave27_canonfmt_indent2_rich_linear",
        16,
        5,
        synth_rich_module,
        |src| {
            let out =
                format_source_canonical_with_indent(FileId(0), black_box(src), IndentWidth::Two);
            black_box(out.map(|o| o.formatted.len()).unwrap_or(0))
        },
    )?;
    log_rep(&rep_i2);
    rep_i2.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_i2.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_i2.work_ratio < 10.5,
        "indent2 work_ratio {} >= 10.5",
        rep_i2.work_ratio
    );

    let rep_doc = check_scaling(
        "wave27_doc_render_indent4_linear",
        256,
        7,
        synth_doc_arena,
        |(arena, root)| {
            black_box(
                arena
                    .render_with_indent(*root, CANON_LINE_WIDTH, IndentWidth::Four)
                    .len(),
            )
        },
    )?;
    log_rep(&rep_doc);
    rep_doc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_doc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_doc.work_ratio < 10.5,
        "doc render work_ratio {} >= 10.5",
        rep_doc.work_ratio
    );

    let rep_o1 = check_scaling(
        "wave27_indent_width_o1_zero_alloc",
        64,
        7,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..4096usize {
                let raw = (i + n) & 6;
                acc = acc
                    .wrapping_add(IndentWidth::Four.scale_indent(black_box(raw)))
                    .wrapping_add(IndentWidth::Two.encode_render_width(CANON_LINE_WIDTH));
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative control 1: deliberate O(n^2) loop MUST fail WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave27_neg_control_quadratic_must_fail",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // Fail-closed negative control 2: deliberate heap alloc MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "wave27_neg_control_unexpected_alloc_must_fail",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    let alloc_check = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "unexpected heap alloc must fail ExpectZero, got {alloc_check:?}"
    );

    // Fail-closed negative control 3: semantic AST mutation MUST fail AstMismatch.
    verify_ast_mismatch_negative_control()?;
    Ok(())
}
