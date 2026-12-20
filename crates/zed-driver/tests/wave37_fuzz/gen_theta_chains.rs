//! Cat 5 & Cat 6 generators for Wave 37 `leaf_inline` `ValueRepr` boundary fuzzer:
//! - Cat 5: `Theta` loop boundaries (`loop i { ... }` and tail-recursive hot loops,
//!   depth 1 & depth 2) with loop-carried `UnboxedScalar`, `HeapRc`, `NichedPtr`, and
//!   `Mixed` state + `else _ -> xs` restitution.
//! - Cat 6: Nested small-leaf chains (`l0 -> l1 -> l2 -> l3`), diamond polymorphic
//!   call graphs, and cold-vs-hot node-cap boundary chains.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Cat 5: 20 programs exercising `Theta` loop boundaries with hot-loop `leaf_inline`
/// across `UnboxedScalar`, `HeapRc`, `NichedPtr`, and `Mixed` loop-carried state.
pub fn generate_theta_loop_boundary_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let steps = rng.range_i64(6, 20);
        let stride = rng.range_i64(3, 9);
        let bias = rng.range_i64(-2, 3);
        let s1 = rng.ascii_word_range(2, 6);
        let arr_len = rng.range_usize(3, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -15, 15));
        let tag = format!("w37_cat5_theta_loop_{idx:02}");
        let source = match idx % 4 {
            0 => gen_theta_int_none_acc(steps, stride, bias),
            1 => gen_theta_niched_str_err_loop(steps, stride, &s1),
            2 => gen_theta_vec_restitute_leaf_loop(steps, stride, bias, &arr),
            _ => gen_nested_theta_depth2_mixed_leaves(steps.clamp(4, 10), stride, &s1),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat5_theta_loop_boundaries",
            source,
            min_inlines: 2,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_theta_int_none_acc(steps: i64, stride: i64, bias: i64) -> String {
    format!(
        r#"
step_opt(i: int, acc: int | #none) -> int | #none = match acc {{
    #none -> if i mod {stride} == 0 {{ #none }} else {{ i * 3 + {bias} }},
    n -> if (i + n) mod {stride} == 0 {{ #none }} else {{ n + i + 1 }}
}};

unwrap_acc(v: int | #none) -> int = v else #none -> -13;

run_loop(n: int) -> int = {{
    final_acc = loop i {{
        initial .acc: int | #none = #none;
        while i < n;
        acc' = step_opt(i, acc);
    }}.acc;
    unwrap_acc(final_acc)
}};

main() -> int = run_loop({steps}) + run_loop(0);
"#
    )
}

fn gen_theta_niched_str_err_loop(steps: i64, stride: i64, s1: &str) -> String {
    format!(
        r#"
tick_str(i: int, cur: Utf8String | #err) -> Utf8String | #err =
    if i mod {stride} == 0 {{
        #err
    }} else {{
        base = cur else #err -> "{s1}";
        if len(base) > 18 {{ "{s1}" }} else {{ base ++ "a" }}
    }};

str_or_zero(v: Utf8String | #err) -> int = match v {{
    #err -> 0,
    s -> len(s)
}};

main() -> int = {{
    out = loop i {{
        initial .st: Utf8String | #err = "{s1}";
        initial .sum = 0;
        while i < {steps};
        st' = tick_str(i, st);
        sum' = sum + str_or_zero(st');
    }};
    out.sum + str_or_zero(out.st)
}};
"#
    )
}

fn gen_theta_vec_restitute_leaf_loop(steps: i64, stride: i64, bias: i64, arr: &str) -> String {
    format!(
        r#"
leaf_idx(i: int) -> int = (i mod {stride}) + {bias};

leaf_val(i: int, cur: int) -> int = cur + i * 2 + 1;

loop_vec(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {{
        xs
    }} else {{
        idx = leaf_idx(n);
        old = xs[idx] else _ -> 0;
        xs2 = xs.set(idx, leaf_val(n, old)) else _ -> xs;
        loop_vec(n - 1, xs2)
    }};

main() -> int = {{
    res = loop_vec({steps}, {arr});
    (res[0] else _ -> 0) + (res[1] else _ -> 0) + len(res)
}};
"#
    )
}

fn gen_nested_theta_depth2_mixed_leaves(steps: i64, stride: i64, s1: &str) -> String {
    format!(
        r#"
inner_leaf(i: int, j: int) -> int | #none =
    if (i + j) mod {stride} == 0 {{ #none }} else {{ i * 5 + j * 3 }};

outer_tag(x: int | #none) -> Utf8String | #err = match x {{
    #none -> #err,
    n -> if n mod 2 == 0 {{ "{s1}" ++ "+" }} else {{ "{s1}" }}
}};

step_bias(k: int) -> int = (k mod 5) + 1;

inner_sum(i: int, m: int) -> int = loop j {{
    initial .acc = 0;
    while j < m;
    v = inner_leaf(i, j);
    t = outer_tag(v) else #err -> "";
    acc' = acc + (v else #none -> 0) + len(t) + step_bias(j);
}}.acc;

main() -> int = loop i {{
    initial .total = 0;
    while i < {steps};
    total' = total + inner_sum(i, {steps});
}}.total;
"#
    )
}

/// Cat 6: 20 programs exercising nested small-leaf chains (`l0 -> l1 -> l2 -> l3`),
/// diamond polymorphic call graphs, and hot-vs-cold node-cap boundaries.
pub fn generate_nested_small_leaf_chain_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let a = rng.range_i64(-35, 35);
        let b = rng.range_i64(1, 20);
        let s1 = rng.ascii_word_range(3, 8);
        let s2 = rng.ascii_word_range(3, 8);
        let arr_len = rng.range_usize(2, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -20, 20));
        let tag = format!("w37_cat6_leaf_chain_{idx:02}");
        let source = match idx % 4 {
            0 => gen_four_level_repr_chain(a, b, &s1, &s2),
            1 => gen_diamond_poly_leaf_graph(a, b, &s1, &s2, &arr),
            2 => gen_vec_niched_three_level_chain(a, b, &arr),
            _ => gen_hot_vs_cold_budget_chain(a, b, &s1),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat6_nested_small_leaf_chains",
            source,
            min_inlines: 3,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_four_level_repr_chain(a: i64, b: i64, s1: &str, s2: &str) -> String {
    format!(
        r#"
l3_scalar_to_opt(n: int) -> int | #none =
    if n == 0 {{ #none }} else {{ n * 3 + 1 }};

l2_opt_to_niched(v: int | #none) -> Utf8String | #err = match v {{
    #none -> #err,
    n -> if n < 0 {{ "{s1}" }} else {{ "{s2}" ++ "!" }}
}};

l1_niched_to_mixed(r: Utf8String | #err, k: int) -> int | Utf8String | #none = match r {{
    #err -> if k mod 2 == 0 {{ #none }} else {{ k }},
    s -> s
}};

l0_mixed_to_scalar(m: int | Utf8String | #none) -> int = match m {{
    #none -> -5,
    rest -> if rest is int {{ rest * 2 }} else {{ len(rest) * 7 }}
}};

main() -> int = {{
    x1 = l0_mixed_to_scalar(l1_niched_to_mixed(l2_opt_to_niched(l3_scalar_to_opt({a})), {b}));
    x2 = l0_mixed_to_scalar(l1_niched_to_mixed(l2_opt_to_niched(l3_scalar_to_opt(0)), {b}));
    x3 = l0_mixed_to_scalar(l1_niched_to_mixed(l2_opt_to_niched(l3_scalar_to_opt(-{b})), {a}));
    x1 + x2 + x3
}};
"#
    )
}

fn gen_diamond_poly_leaf_graph(a: i64, b: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
leaf_id(x: int | Utf8String) -> int | Utf8String = x;

leaf_choose(flag: bool, x: int | Utf8String, y: int | Utf8String) -> int | Utf8String =
    if flag {{ leaf_id(x) }} else {{ leaf_id(y) }};

eval_leaf(v: int | Utf8String) -> int =
    if v is int {{ v }} else {{ len(v) * 5 }};

vec_choose(flag: bool, xs: Vec(int), ys: Vec(int)) -> Vec(int) =
    if flag {{ xs }} else {{ ys }};

vec_branch(xs: Vec(int), v: int) -> int = {{
    ys = vec_choose(v >= 0, xs.push(v), xs);
    (ys[0] else _ -> 0) + len(ys)
}};

main() -> int = {{
    xs = {arr};
    a = eval_leaf(leaf_choose({a} > 0, {a} * 4, -{a})) + eval_leaf(leaf_id(3));
    b = eval_leaf(leaf_choose({b} mod 2 == 0, "{s1}" ++ "-L", "{s2}"));
    c = vec_branch(xs, {a});
    a + b + c
}};
"#
    )
}

fn gen_vec_niched_three_level_chain(a: i64, b: i64, arr: &str) -> String {
    format!(
        r#"
l3_get(xs: Vec(int), idx: int) -> int | #none =
    xs[idx] else _ -> #none;

l2_push_if(xs: Vec(int), v: int | #none) -> Vec(int) | #none = match v {{
    #none -> #none,
    n -> xs.push(n + {b})
}};

l1_sum_or(r: Vec(int) | #none, fb: int) -> int = match r {{
    #none -> fb + 1,
    ys -> (ys[0] else _ -> 0) + (ys[len(ys) - 1] else _ -> 0) + len(ys)
}};

main() -> int = {{
    xs = {arr};
    r1 = l1_sum_or(l2_push_if(xs, l3_get(xs, 0)), 9);
    r2 = l1_sum_or(l2_push_if(xs, l3_get(xs, 99)), 17);
    r3 = l1_sum_or(l2_push_if(xs, l3_get(xs, {a} mod 2)), 23);
    r1 + r2 + r3
}};
"#
    )
}

fn gen_hot_vs_cold_budget_chain(a: i64, b: i64, s1: &str) -> String {
    format!(
        r#"
tiny_a(x: int) -> int = x + 3;

tiny_b(x: int) -> int | #none =
    if tiny_a(x) mod 5 == 0 {{ #none }} else {{ tiny_a(x) * 2 }};

med_hot_leaf(x: int, y: int) -> int = {{
    v1 = tiny_b(x) else #none -> y;
    v2 = v1 + (x mod 7);
    v3 = v2 * 3 - (y mod 5);
    v4 = v3 + tiny_a(y);
    if v4 > 200 {{ v4 - 197 }} else {{ v4 + 11 }}
}};

cold_str_leaf(s: Utf8String) -> Utf8String | #err =
    if len(s) == 0 {{ #err }} else {{ s ++ ":{s1}" }};

main() -> int = {{
    cold = (cold_str_leaf("{s1}") else #err -> "e");
    hot = loop i {{
        initial .acc = {a};
        while i < 16;
        acc' = (acc + med_hot_leaf(i, {b})) mod 1000003;
    }}.acc;
    hot + len(cold)
}};
"#
    )
}
