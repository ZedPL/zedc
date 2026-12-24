//! Structure-aware Zed AST generators for syntax-rich & layout-stress families:
//! - Family 5: `BiMap` (`K <-> V`) literals, `.inv`, `.inv.inv`, and type annotations
//! - Family 6: `struct ... grammar { ... }` bijective grammar declarations
//! - Family 7: Packed consecutive `import`s + module/doc/inline/reflow comments
//! - Family 8: Long UFCS chains, 110-column boundary stress & composite nesting

#![forbid(unsafe_code)]

use super::prng::{FuzzCase, Rng, perturb_whitespace};

/// Family 5: `BiMap` literals (atoms, ints, strings), `.inv` / `.inv.inv`,
/// membership `in`, and `K <-> V` type annotations.
pub fn gen_family5_bimap(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let base = rng.gen_i64_range(10, 120);
        let v0 = base * 2 + 1;
        let v1 = base * 2 + 3;
        let v2 = base * 2 + 5;
        let v3 = base * 2 + 7;
        let raw = match idx % 3 {
            0 => format!(
                "local CODES_{idx}: (#alpha | #beta | #gamma | #delta) <-> ({v0} | {v1} | {v2} | {v3}) = {{\n\
                   #alpha <-> {v0},\n\
                   #beta <-> {v1},\n\
                   #gamma <-> {v2},\n\
                   #delta <-> {v3}\n\
                 }};\n\n\
                 main() -> int {{\n\
                   inv_map = CODES_{idx}.inv;\n\
                   ok = inv_map[{v1}] == #beta && (#alpha in CODES_{idx}) && ({v2} in inv_map);\n\
                   round = CODES_{idx}.inv.inv[#delta];\n\
                   if ok {{ CODES_{idx}[#alpha] + round + CODES_{idx}.len }} else {{ -1 }}\n\
                 }}\n"
            ),
            1 => format!(
                "make_table_{idx}() -> ({base} | {} | {}) <-> ({v0} | {v1} | {v2}) = {{\n\
                   {base} <-> {v0},\n\
                   {} <-> {v1},\n\
                   {} <-> {v2}\n\
                 }};\n\n\
                 main() -> int {{\n\
                   bm = make_table_{idx}();\n\
                   rev = bm.inv;\n\
                   rev[bm[{base}]] + bm.keys.len + bm.values.len\n\
                 }}\n",
                base + 1,
                base + 2,
                base + 1,
                base + 2
            ),
            _ => format!(
                "/// String-keyed BiMap lookup with fallback.\n\
                 main() -> int {{\n\
                   tbl = {{ \"k0_{idx}\" <-> {v0}, \"k1_{idx}\" <-> {v1}, \"k2_{idx}\" <-> {v2} }};\n\
                   hit = tbl[\"k1_{idx}\"] else #notFound -> 0;\n\
                   miss = tbl[\"absent_{idx}\"] else #notFound -> -1;\n\
                   back = tbl.inv[{v2}] else #notFound -> \"\";\n\
                   if back == \"k2_{idx}\" {{ hit + miss + tbl.len }} else {{ 0 }}\n\
                 }}\n"
            ),
        };
        let source = if idx % 2 == 0 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f5_bimap_{idx:02}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}

/// Family 6: `struct ... grammar { ... }` declarations with repetition,
/// separators, literals, optional fields, and accompanying functions/comments.
pub fn gen_family6_struct_grammar(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let sep = *rng.pick(&[",", ";", ":"]);
        let kw = *rng.pick(&["get", "put", "set", "cmd"]);
        let raw = format!(
            "//! Grammar fuzzer case {idx}.\n\
             /// Key-value pair grammar.\n\
             struct Pair_{idx} grammar {{ key: Word \"=\" value: Count }}\n\n\
             /// Sequence grammar with separator.\n\
             struct Packet_{idx} grammar {{ \"[\" items: Pair_{idx}* sep \"{sep}\" \"]\" }}\n\n\
             /// Command grammar with literal prefix.\n\
             struct Req_{idx} grammar {{ \"{kw}\" target: Word count: Count }}\n\n\
             helper_{idx}(n: int) -> int {{\n\
               // Keep helper alongside grammar decls.\n\
               if n > 0 {{ n + {idx} }} else {{ 0 }}\n\
             }}\n"
        );
        let source = if idx % 2 == 1 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f6_grammar_{idx:02}"),
            source,
            expect_max_110: true,
            executable: false,
        });
    }
    out
}

/// Family 7: Packed consecutive `import`s (with messy extra blank lines),
/// module doc comments `//!`, item doc comments `///`, inline `//`, trailing
/// comments, UTF-8 text, and long comment paragraphs exercising 110-col reflow.
pub fn gen_family7_imports_and_comments(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let n_imp = 3 + (idx % 5);
        let mut src = format!(
            "//! Module {idx} header with UTF-8 café & λ notes and enough prose to exercise canonical comment reflow cleanly across lines.\n\n"
        );
        for j in 0..n_imp {
            let blank_noise = if j % 2 == 0 { "\n\n\n" } else { "\n\n" };
            src.push_str(&format!(
                "import pkg_{idx}.sub_{j}.{{alpha_{j}, beta_{j}, gamma_{j}}};{blank_noise}"
            ));
        }
        let long_comment = "This is a deliberately long documentation comment explaining how canonical formatting reflows paragraphs cleanly at the 110-column boundary under both 2-space and 4-space indentation without relocating anchors.";
        let k = rng.gen_i64_range(1, 30);
        src.push_str(&format!(
            "/// {long_comment}\n\
             compute_item_{idx}(x: int, y: int) -> int {{\n\
               // Inline prose comment that also exceeds one hundred ten columns when nested inside a four-space indented block body so reflow triggers deterministically.\n\
               a = x + {k}; // trailing note {idx}\n\
               b = match a {{\n\
                 // Leading comment inside match.\n\
                 0 -> y + 1,\n\
                 n -> {{\n\
                   // Deeply indented comment: café, π, and λ.\n\
                   n + y\n\
                 }},\n\
               }};\n\
               b\n\
             }}\n"
        ));
        let source = if idx % 3 == 0 {
            perturb_whitespace(&src, rng)
        } else {
            src
        };
        out.push(FuzzCase {
            name: format!("f7_imports_comments_{idx:02}"),
            source,
            expect_max_110: true,
            executable: false,
        });
    }
    out
}

/// Family 8: Long UFCS chains (`.where`, `.map`, `.fold`) and deep composite
/// nesting designed to cross the 110-column line-wrapping boundary at BOTH
/// `--indent 2` and `--indent 4`.
pub fn gen_family8_ufcs_and_110col(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let lo = rng.gen_i64_range(1, 3);
        let mul_a = rng.gen_i64_range(2, 5);
        let add_b = rng.gen_i64_range(1, 7);
        let raw = format!(
            "//! Wave 27 Family 8 long UFCS & 110-col stress case {idx}.\n\
             combine_four_named_arguments(first_alpha_val: int, second_beta_val: int, third_gamma_val: int, fourth_delta_val: int) -> int {{\n\
               first_alpha_val + second_beta_val + third_gamma_val + fourth_delta_val\n\
             }}\n\n\
             pipeline_{idx}(seed_offset: int) -> int {{\n\
               source_items = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10];\n\
               // Long UFCS chain crossing 110 columns under both indent 2 and indent 4.\n\
               chained_total = source_items.where((elem: int) -> elem > {lo}).map((elem: int) -> elem * {mul_a} + seed_offset).where((elem: int) -> elem mod 2 == 0).map((elem: int) -> elem + {add_b}).fold(0, (acc: int, cur: int) -> acc + cur);\n\
               nested_call = match chained_total mod 2 {{\n\
                 0 -> {{\n\
                   loop step {{\n\
                     initial .sum = 0;\n\
                     while step < 3;\n\
                     sum' = sum + combine_four_named_arguments(chained_total, step + 1, seed_offset + 2, {mul_a} + {add_b});\n\
                   }}.sum\n\
                 }},\n\
                 _ -> combine_four_named_arguments(chained_total, seed_offset, {lo}, {add_b}),\n\
               }};\n\
               nested_call\n\
             }}\n\n\
             main() -> int = pipeline_{idx}({add_b});\n"
        );
        let source = if idx % 2 == 0 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f8_ufcs_110col_{idx:02}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}
