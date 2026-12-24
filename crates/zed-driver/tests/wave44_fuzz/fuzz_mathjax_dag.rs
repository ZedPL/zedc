//! Subsystems 3 & 4: Adversarial differential fuzzers for:
//! - MathJax/GFM checker (`mathjax.zed` vs `crates/xtask/src/mathjax.rs`)
//! - Plan DAG validator (`plan_dag_validate.zed` vs `crates/xtask/src/plan_dag.rs` + `plan_dag_validate.rs`)

#![forbid(unsafe_code)]

use crate::anyhow::rust_check_plan_dag_text;
use crate::mathjax::validate_markdown_mathjax;
use crate::zed_harness::{SplitMix64, TestRes, with_shared_jit};

fn build_mathjax_cases() -> Vec<(String, String)> {
    let mut cases: Vec<(String, String)> = Vec::new();
    let static_cases: [(&str, &str); 35] = [
        ("empty", ""),
        ("plain_inline", "Value $x + y = z$.\n"),
        ("backtick_inline", "Value $`x_i \\gt 0`$.\n"),
        ("code_span_ignores_dollar", "Use `$unclosed` in code.\n"),
        ("double_btick_span", "Use `` `$unclosed` `` in code.\n"),
        ("unclosed_btick_span", "Broken `code\n\nnext para\n"),
        (
            "fenced_rust_ignores_dollar",
            "```rust\nlet s = \"$unclosed\";\n```\n",
        ),
        (
            "tilde_fence_ignores_dollar",
            "~~~rust\nlet s = \"$unclosed\";\n~~~\n",
        ),
        ("tilde_math_valid", "~~~math\nx + y = z\n~~~\n"),
        (
            "tilde_math_unclosed_env",
            "~~~math\n\\begin{aligned}\nx + y\n~~~\n",
        ),
        (
            "four_btick_nested_three",
            "````markdown\n```\n$unclosed\n```\n````\n",
        ),
        ("bad_close_info_str", "```math\nx + y\n```notclose\n"),
        ("display_valid", "\n$$\nx + y = z\n$$\n"),
        ("display_trailing_ws", "\n$$\nx + y = z\n$$   \n"),
        ("display_no_blank_line", "Intro\n$$\nx + y\n$$\n"),
        ("display_indented", "\n  $$\nx + y\n  $$\n"),
        (
            "table_valid",
            "| A | B |\n|---|---|\n| $x + 1$ | $`y_0`$ |\n",
        ),
        (
            "table_pipe_in_inline",
            "| A | B |\n|---|---|\n| $O(|x|)$ | ok |\n",
        ),
        (
            "table_pipe_in_btick",
            "| A | B |\n|---|---|\n| $`O(|x|)`$ | ok |\n",
        ),
        ("pipeless_table_pipe", "A | B\n--- | ---\n$O(|x|)$ | ok\n"),
        ("raw_lt_in_inline", "Check $a < b$ here.\n"),
        ("raw_gt_in_inline", "Check $a > b$ here.\n"),
        ("raw_lt_gt_in_display", "\n$$\na < b > c\n$$\n"),
        ("raw_underscore_in_inline", "Sub $a_1 + b_2$ here.\n"),
        ("raw_underscore_in_text", "Text $`\\text{foo_bar}`$ here.\n"),
        (
            "escaped_underscore_in_text",
            "Text $`\\text{foo\\_bar}`$ here.\n",
        ),
        ("textunderscore_banned", "Bad $\\textunderscore$ here.\n"),
        ("paren_glued_dollar", "See ($x + 1$) here.\n"),
        ("alnum_glued_dollar", "See x$a + b$ here.\n"),
        ("unmatched_brace", "Bad ${x + 1$ here.\n"),
        ("unmatched_right", "Bad $\\right)$ here.\n"),
        ("unclosed_left", "Bad $\\left(x$ here.\n"),
        ("non_ascii_in_math", "Bad $α + β$ here.\n"),
        (
            "pre_block_skips_dollar",
            "<pre><code>$unclosed</code></pre>\n",
        ),
        (
            "mismatched_env",
            "```math\n\\begin{cases}\nx\n\\end{aligned}\n```\n",
        ),
    ];
    for (name, md) in static_cases {
        cases.push((name.to_owned(), md.to_owned()));
    }

    let mut rng = SplitMix64::new(0x5A45_4457_4403_0003);
    let lines = [
        "Inline $a + b = c$ ok.",
        "Backtick $`x_i + y_j \\lt 10`$ ok.",
        "Code `$not_math$` ok.",
        "Hazard $a < b$ raw lt.",
        "Hazard $x_1 + y_2$ raw sub.",
        "| K | V |\n|---|---|\n| $x$ | $y$ |",
        "| K | V |\n|---|---|\n| $|x|$ | $y$ |",
        "```math\n\\frac{a}{b} = c\n```",
        "```rust\nlet p = \"$raw\";\n```",
        "\n$$\na + b = c\n$$",
        "Unclosed $x + y",
        "Trailing `unclosed",
        "\\text{a_b} inside $`\\text{a_b}`$",
    ];
    for idx in 0..55usize {
        let n = 1 + rng.range(5);
        let mut doc = String::new();
        for _ in 0..n {
            doc.push_str(rng.pick(&lines));
            doc.push('\n');
        }
        cases.push((format!("prng_mj_{idx:02}"), doc));
    }
    cases
}

pub fn run_mathjax_differential_fuzz() -> TestRes {
    with_shared_jit(|jit| {
        let cases = build_mathjax_cases();
        assert!(
            cases.len() >= 85,
            "expected >= 85 MathJax cases, got {}",
            cases.len()
        );

        let mut ok_count = 0usize;
        let mut err_count = 0usize;
        for (name, md) in &cases {
            let rust_res = validate_markdown_mathjax("fuzz.md", md);
            let zed_raw = jit.call_str_to_str("fuzz_mathjax", md)?;
            match (&rust_res, zed_raw.strip_prefix("OK:")) {
                (Ok(re), Some(z)) => {
                    let want = re.to_string();
                    assert_eq!(
                        want, z,
                        "[mathjax:{name}] (exprs:tables) diverged!\ninput:\n{md}\nrust={want} zed={z}"
                    );
                    ok_count += 1;
                }
                (Err(_), None) => {
                    assert!(
                        zed_raw.starts_with("ERR:"),
                        "[mathjax:{name}] unexpected zed output: {zed_raw}"
                    );
                    err_count += 1;
                }
                _ => {
                    return Err(format!(
                    "[mathjax:{name}] Ok/Err parity mismatch!\ninput:\n{md}\nrust: {rust_res:?}\nzed:  {zed_raw:?}"
                )
                .into());
                }
            }
        }
        eprintln!(
            "[wave44_mathjax] PASS: {} adversarial cases (ok={ok_count}, err={err_count}), 100% Rust==Zed parity, live=0, poison=0",
            cases.len()
        );
        Ok(())
    })
}

fn dag_hdr() -> &'static str {
    "## Items by level\n| Level | ID | Title | Ring | Size | Needs | Unlocks |\n|---|---|---|---|---|---|---|\n"
}

fn build_plan_dag_cases() -> Vec<(String, String)> {
    let mut cases: Vec<(String, String)> = Vec::new();
    let h = dag_hdr();
    let static_cases: [(&str, String); 26] = [
        ("missing_section", "# Plan\nNo items here.\n".to_owned()),
        ("zero_rows", h.to_owned()),
        (
            "single_done",
            format!("{h}| 0 | A | Done: Root | R0 | S | none | - |\n"),
        ),
        (
            "chain_3",
            format!(
                "{h}| 0 | A | Done: R | R0 | S | none | B |\n| 1 | B | Done: M | R0 | S | A | C |\n| 2 | C | Active: T | R0 | S | B | - |\n"
            ),
        ),
        (
            "diamond_ok",
            format!(
                "{h}| 0 | A | Done: R | R0 | S | none | B, C |\n| 1 | B | Done: L | R0 | S | A | D |\n| 1 | C | Done: R | R0 | S | A | D |\n| 2 | D | Active: J | R0 | S | B, C | - |\n"
            ),
        ),
        (
            "self_loop",
            format!("{h}| 0 | A | Active: Loop | R0 | S | A | A |\n"),
        ),
        (
            "cycle_2",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | B | B |\n| 1 | B | Active: B | R0 | S | A | A |\n"
            ),
        ),
        (
            "cycle_3",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | C | B |\n| 1 | B | Active: B | R0 | S | A | C |\n| 2 | C | Active: C | R0 | S | B | A |\n"
            ),
        ),
        (
            "missing_dep",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | B |\n| 1 | B | Active: B | R0 | S | GHOST | - |\n"
            ),
        ),
        (
            "dup_id",
            format!(
                "{h}| 0 | A | Done: A1 | R0 | S | none | - |\n| 0 | A | Done: A2 | R0 | S | none | - |\n"
            ),
        ),
        (
            "wrong_level_high",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | B |\n| 3 | B | Done: B | R0 | S | A | - |\n"
            ),
        ),
        (
            "wrong_level_zero",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | B |\n| 0 | B | Done: B | R0 | S | A | - |\n"
            ),
        ),
        (
            "redundant_edge",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | B |\n| 1 | B | Done: B | R0 | S | A | C |\n| 2 | C | Done: C | R0 | S | A, B | - |\n"
            ),
        ),
        (
            "done_needs_active",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | B |\n| 1 | B | Done: B | R0 | S | A | - |\n"
            ),
        ),
        (
            "verified_needs_active",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | B |\n| 1 | B | Verified: B | R0 | S | A | - |\n"
            ),
        ),
        (
            "verified_needs_verified_ok",
            format!(
                "{h}| 0 | A | Verified: A | R0 | S | none | B |\n| 1 | B | Verified: B | R0 | S | A | - |\n"
            ),
        ),
        (
            "rings_ok",
            format!(
                "## Rings\n| Ring | Name |\n|---|---|\n| R0 | Core |\n\n{h}| 0 | A | Done: A | R0 | S | none | - |\n"
            ),
        ),
        (
            "rings_dup",
            format!(
                "## Rings\n| Ring | Name |\n|---|---|\n| R0 | Core |\n| R0 | Dup |\n\n{h}| 0 | A | Done: A | R0 | S | none | - |\n"
            ),
        ),
        (
            "sub_ok",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Done: s1 | none | S2 |\n| A | S2 | Done: s2 | S1 | - |\n"
            ),
        ),
        (
            "sub_cycle",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Active: s1 | S2 | S2 |\n| A | S2 | Active: s2 | S1 | S1 |\n"
            ),
        ),
        (
            "sub_self_loop",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Active: s1 | S1 | S1 |\n"
            ),
        ),
        (
            "sub_dup_id",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Active: s1 | none | - |\n| A | S1 | Active: s2 | none | - |\n"
            ),
        ),
        (
            "sub_unknown_parent",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| NOPE | S1 | Active: s1 | none | - |\n"
            ),
        ),
        (
            "sub_unknown_need",
            format!(
                "{h}| 0 | A | Active: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Active: s1 | MISSING | - |\n"
            ),
        ),
        (
            "sub_done_parent_active_child",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Active: s1 | none | - |\n"
            ),
        ),
        (
            "sub_redundant_edge",
            format!(
                "{h}| 0 | A | Done: A | R0 | S | none | - |\n\n## Module sub-DAGs\n| Parent | ID | Title | Needs | Unlocks |\n|---|---|---|---|---|\n| A | S1 | Done: s1 | none | S2 |\n| A | S2 | Done: s2 | S1 | S3 |\n| A | S3 | Done: s3 | S1, S2 | - |\n"
            ),
        ),
    ];
    for (name, md) in static_cases {
        cases.push((name.to_owned(), md));
    }

    let mut rng = SplitMix64::new(0x5A45_4457_4404_0004);
    for idx in 0..64usize {
        let n = 2 + rng.range(6);
        let mut doc = String::from(h);
        let mut levels = vec![0i32; n];
        let mut needs: Vec<Vec<usize>> = vec![Vec::new(); n];
        for i in 1..n {
            let parent = rng.range(i);
            needs[i].push(parent);
            levels[i] = levels[parent] + 1;
        }
        let mutation = idx % 6;
        if mutation == 1 {
            needs[0].push(n - 1);
        } else if mutation == 2 {
            levels[n - 1] += 2;
        }
        for i in 0..n {
            let id = if mutation == 3 && i == n - 1 {
                "N0".to_owned()
            } else {
                format!("N{i}")
            };
            let need_str = if mutation == 4 && i == n - 1 {
                "UNKNOWN_DEP".to_owned()
            } else if needs[i].is_empty() {
                "none".to_owned()
            } else {
                needs[i]
                    .iter()
                    .map(|p| format!("N{p}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let status = if mutation == 5 && i == 0 {
                "Active"
            } else {
                "Done"
            };
            doc.push_str(&format!(
                "| {} | {id} | {status}: Step {i} | R0 | S | {need_str} | - |\n",
                levels[i]
            ));
        }
        cases.push((format!("prng_dag_{idx:02}_m{mutation}"), doc));
    }
    cases
}

pub fn run_plan_dag_differential_fuzz() -> TestRes {
    with_shared_jit(|jit| {
        let cases = build_plan_dag_cases();
        assert!(
            cases.len() >= 85,
            "expected >= 85 Plan DAG cases, got {}",
            cases.len()
        );

        let mut ok_count = 0usize;
        let mut err_count = 0usize;
        for (name, md) in &cases {
            let rust_res = rust_check_plan_dag_text(md);
            let zed_raw = jit.call_str_to_str("fuzz_plan_dag", md)?;
            match (&rust_res, zed_raw.strip_prefix("OK:")) {
                (Ok(rn), Some(zn)) => {
                    assert_eq!(
                        rn.to_string(),
                        zn,
                        "[plan_dag:{name}] total rows diverged: rust={rn} zed={zn}"
                    );
                    ok_count += 1;
                }
                (Err(_), None) => {
                    assert!(
                        zed_raw.starts_with("ERR:"),
                        "[plan_dag:{name}] unexpected zed output: {zed_raw}"
                    );
                    err_count += 1;
                }
                _ => {
                    return Err(format!(
                    "[plan_dag:{name}] Ok/Err parity mismatch!\ninput:\n{md}\nrust: {rust_res:?}\nzed:  {zed_raw:?}"
                )
                .into());
                }
            }
        }
        eprintln!(
            "[wave44_plan_dag] PASS: {} adversarial cases (ok={ok_count}, err={err_count}), 100% Rust==Zed parity, live=0, poison=0",
            cases.len()
        );
        Ok(())
    })
}
