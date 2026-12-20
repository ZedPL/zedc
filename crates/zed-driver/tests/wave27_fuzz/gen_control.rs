//! Structure-aware Zed AST generators for control-flow families:
//! - Family 1: Deeply nested closures & higher-order combinators
//! - Family 2: Deeply nested `match` with guards, tuples, atoms, and block arms
//! - Family 3: Deeply nested `loop` with primed accumulators & bounds
//! - Family 4: `for ... where` and `for ... where match` comprehensions

#![forbid(unsafe_code)]

use super::prng::{FuzzCase, Rng, perturb_whitespace};

const BIN_OPS: &[&str] = &["+", "-", "*"];

fn gen_nested_closure_expr(rng: &mut Rng, depth: usize, var_idx: usize) -> String {
    let op = *rng.pick(BIN_OPS);
    let k = rng.gen_i64_range(1, 9);
    if depth == 0 {
        return format!("(v{var_idx} {op} {k})");
    }
    let next = var_idx + 1;
    let inner = gen_nested_closure_expr(rng, depth - 1, next);
    let arg_k = rng.gen_i64_range(1, 7);
    if rng.chance(50) {
        format!(
            "((v{next}: int) -> {{\n  step_{next} = v{var_idx} + {arg_k};\n  res_{next} = {inner};\n  res_{next} + step_{next}\n}})(v{var_idx} + 1)"
        )
    } else {
        format!("((v{next}: int) -> {inner})(v{var_idx} + {arg_k})")
    }
}

/// Family 1: Deeply nested closures (depths 2..=5), curried lambdas, and
/// closure-returning helper functions.
pub fn gen_family1_closures(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let depth = 2 + (idx % 4);
        let init_v = rng.gen_i64_range(1, 20);
        let body = gen_nested_closure_expr(rng, depth, 0);
        let raw = format!(
            "//! Wave 27 Family 1 closure case {idx}.\n\
             /// Applies a binary callback twice.\n\
             apply_twice(x: int, f: (int) -> int) -> int {{\n\
               // Nested call inside helper.\n\
               f(f(x))\n\
             }}\n\n\
             compute_{idx}(v0: int) -> int {{\n\
               base = apply_twice(v0, (n: int) -> n + 3);\n\
               nested = {body};\n\
               base + nested\n\
             }}\n\n\
             main() -> int = compute_{idx}({init_v});\n"
        );
        let source = if idx % 3 == 0 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f1_closure_{idx:02}_d{depth}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}

fn gen_nested_match_expr(rng: &mut Rng, depth: usize, scrut: &str) -> String {
    let k0 = rng.gen_i64_range(0, 4);
    let k1 = k0 + 1;
    let c0 = rng.gen_i64_range(1, 15);
    let c1 = rng.gen_i64_range(2, 19);
    if depth == 0 {
        return format!(
            "match {scrut} {{\n  {k0} -> {c0},\n  n where n > {k1} -> n + {c1},\n  _ -> {scrut} * 2 + 1,\n}}"
        );
    }
    let inner_a = gen_nested_match_expr(rng, depth - 1, &format!("a_{depth}"));
    let inner_b = gen_nested_match_expr(rng, depth - 1, &format!("b_{depth}"));
    format!(
        "match ({scrut} mod 4, {scrut} > {k0}) {{\n\
           (0, true) -> {{\n\
             a_{depth} = {scrut} + {c0};\n\
             {inner_a}\n\
           }},\n\
           (m, false) where m == 1 || m == 2 -> {{\n\
             b_{depth} = {scrut} + m + {c1};\n\
             {inner_b}\n\
           }},\n\
           (r, _) -> r + {c0},\n\
         }}"
    )
}

/// Family 2: Deeply nested `match` expressions with guards, tuple patterns,
/// atom tags, and block arms.
pub fn gen_family2_match(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let depth = 1 + (idx % 3);
        let x0 = rng.gen_i64_range(0, 12);
        let body = gen_nested_match_expr(rng, depth, "x");
        let raw = format!(
            "/// Classifies integer via nested match.\n\
             tag_of(v: int) -> #low | #mid | #high {{\n\
               if v < 5 {{ #low }} else if v < 15 {{ #mid }} else {{ #high }}\n\
             }}\n\n\
             eval_match_{idx}(x: int) -> int {{\n\
               // Outer tag dispatch.\n\
               t = tag_of(x);\n\
               bonus = match t {{\n\
                 #low -> 1,\n\
                 #mid -> 2,\n\
                 #high -> 3,\n\
               }};\n\
               {body} + bonus\n\
             }}\n\n\
             main() -> int = eval_match_{idx}({x0});\n"
        );
        let source = if idx % 2 == 0 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f2_match_{idx:02}_d{depth}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}

/// Family 3: Deeply nested `loop` constructs with multiple primed state
/// variables, `while` conditions, and inner `match`/`if`.
pub fn gen_family3_loops(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let outer_n = rng.gen_i64_range(3, 7);
        let inner_n = rng.gen_i64_range(2, 5);
        let bias = rng.gen_i64_range(1, 9);
        let third_level = idx % 2 == 1;
        let inner_body = if third_level {
            format!(
                "sub = loop k {{\n\
                   initial .s = 0;\n\
                   while k < 3;\n\
                   s' = s + i + j + k;\n\
                 }}.s;\n\
                 inner_acc' = inner_acc + sub + {bias};"
            )
        } else {
            format!(
                "delta = match (i + j) mod 3 {{\n\
                   0 -> {bias},\n\
                   1 -> j + 1,\n\
                   _ -> i + 2,\n\
                 }};\n\
                 inner_acc' = inner_acc + delta;"
            )
        };
        let raw = format!(
            "//! Nested loop fuzzer case {idx}.\n\
             run_loops_{idx}(n: int, m: int) -> int {{\n\
               res = loop i {{\n\
                 initial .total = 0;
                 initial .weight = 1;\n\
                 while i < n;\n\
                 // Inner accumulation loop.\n\
                 row = loop j {{\n\
                   initial .inner_acc = 0;\n\
                   while j < m;\n\
                   {inner_body}\n\
                 }}.inner_acc;\n\
                 total' = total + row * weight;\n\
                 weight' = if i mod 2 == 0 {{ weight + 1 }} else {{ weight }};\n\
               }};\n\
               res.total + res.weight\n\
             }}\n\n\
             main() -> int = run_loops_{idx}({outer_n}, {inner_n});\n"
        );
        let source = if idx % 3 == 1 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f3_loop_{idx:02}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}

/// Family 4: `for ... where` comprehensions (indexed, multi-generator, nested,
/// and `for ... where match`).
pub fn gen_family4_for_where(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let thresh = rng.gen_i64_range(1, 5);
        let scale = rng.gen_i64_range(2, 6);
        let mode = idx % 3;
        let body = match mode {
            0 => format!(
                "xs = [1, 2, 3, 4, 5, 6, 7, 8];\n\
                 ys = for i -> v in xs where v > {thresh} && i < 7 {{ v * {scale} + i }};\n\
                 ys.fold(0, (a: int, b: int) -> a + b)"
            ),
            1 => format!(
                "xs = [1, 2, 3, 4];\n\
                 ys = [2, 3, 4, 5];\n\
                 pairs = for x in xs, y in ys where (x + y) > {thresh} + 2 {{\n\
                   x * {scale} + y\n\
                 }};\n\
                 pairs.fold(0, (a: int, b: int) -> a + b)"
            ),
            _ => format!(
                "xs = [0, 1, 2, 3, 4, 5, 6];\n\
                 kept = for x in xs where match {{\n\
                   0 -> 10,\n\
                   n where n > {thresh} -> n * {scale},\n\
                 }};\n\
                 kept.fold(0, (a: int, b: int) -> a + b)"
            ),
        };
        let raw = format!(
            "/// Comprehension fuzzer case {idx}.\n\
             comp_{idx}() -> int {{\n\
               {body}\n\
             }}\n\n\
             main() -> int = comp_{idx}();\n"
        );
        let source = if idx % 2 == 1 {
            perturb_whitespace(&raw, rng)
        } else {
            raw
        };
        out.push(FuzzCase {
            name: format!("f4_for_where_{idx:02}_m{mode}"),
            source,
            expect_max_110: true,
            executable: true,
        });
    }
    out
}
