//! Family 4 generator: generic/union payloads and exception/`else` exits
//! combined with `RemapReducerKind::CustomFn` (`as`/`into`) and block-local
//! `Decl::Method` closures (stressing Perceus RC balance under `ZED_RT_ASSERT_UNIQUE=1`
//! on early-exit and error-payload paths).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use super::prng::{FuzzCase, Rng};

const FAMILY: &str = "f4_unions_else";

/// Generates `count` adversarial Family 4 programs combining generics/unions,
/// `else` exits, `CustomFn` remaps, and block-local `Decl::Method` closures.
pub fn gen_family4_unions_and_else(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let source = match idx % 4 {
            0 => gen_local_method_returning_union_with_else(rng, idx),
            1 => gen_heap_union_payload_and_custom_remap(rng, idx),
            2 => gen_generic_helper_with_local_method_and_else(rng, idx),
            _ => gen_combined_remap_method_union_loop(rng, idx),
        };
        out.push(FuzzCase {
            name: format!("w28_f4_{idx:02}"),
            family: FAMILY,
            source,
        });
    }
    out
}

fn gen_local_method_returning_union_with_else(rng: &mut Rng, idx: usize) -> String {
    let thresh = rng.range_i64(5, 12);
    let base = rng.range_i64(3, 17);
    let x1 = rng.range_i64(1, 4);
    let x2 = rng.range_i64(13, 22);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F4 case {idx}: block-local method returning union + else exits"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    base = {base};");
    let _ = writeln!(s, "    pad = [base, base + 2, base + 4];");
    let _ = writeln!(
        s,
        "    int.checked_eval(limit: int) -> int | #tooSmall(int) | #tooLarge(int) = \
         if this < 3 then #tooSmall(this + base) \
         else if this > limit then #tooLarge(this - limit + pad.len) \
         else this * 2 + pad[1];"
    );
    let _ = writeln!(
        s,
        "    r1 = {x1}.checked_eval({thresh}) else {{ #tooSmall(e) -> @sentinel (e + 100), #tooLarge(e) -> @sentinel (e + 200) }};"
    );
    let _ = writeln!(
        s,
        "    r2 = ({thresh} - 1).checked_eval({thresh}) else {{ #tooSmall(e) -> @sentinel (e + 100), #tooLarge(e) -> @sentinel (e + 200) }};"
    );
    let _ = writeln!(
        s,
        "    r3 = {x2}.checked_eval({thresh}) else {{ #tooSmall(e) -> @sentinel (e + 100), #tooLarge(e) -> @sentinel (e + 200) }};"
    );
    let _ = writeln!(s, "    r1 + r2 + r3 + pad.len");
    let _ = writeln!(s, "}};");
    s
}

fn gen_heap_union_payload_and_custom_remap(rng: &mut Rng, idx: usize) -> String {
    let bias = rng.range_i64(2, 9);
    let v0 = rng.range_i64(5, 25);
    let v1 = rng.range_i64(5, 25);
    let v2 = rng.range_i64(5, 25);
    let trigger_empty = rng.coin();

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F4 case {idx}: heap union payload + CustomFn remap + else fallback"
    );
    let _ = writeln!(
        s,
        "maybe_arr(flag: bool, b: int) -> [int] | #badArr([int]) = \
         if flag then [b, b + 1, b + 2] else #badArr([b * 2, b * 3]);"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    bias = {bias};");
    let _ = writeln!(
        s,
        "    arr = maybe_arr({trigger_empty}, bias) else #badArr(xs) -> @sentinel xs.push(bias);"
    );
    let _ = writeln!(
        s,
        "    red(a: int, b: int) -> int = a + b + arr.len + bias;"
    );
    let _ = writeln!(
        s,
        "    m = Map((0, {v0}), (1, {v1}), (2, {v2}), (3, {v0} + {v1}));"
    );
    let _ = writeln!(
        s,
        "    remapped = (m as k -> v into (k mod 2) -> (v + (arr[0] else #outOfBounds -> @sentinel 0)) >< red) else #empty -> @sentinel Map((0, -1));"
    );
    let _ = writeln!(s, "    emp: Map(int, int) = Map();");
    let _ = writeln!(
        s,
        "    fb = (emp as k -> v into (k mod 2) -> v >< red) else #empty -> @sentinel remapped;"
    );
    let _ = writeln!(
        s,
        "    (remapped[0] else #notFound -> @sentinel 0) + (fb[1] else #notFound -> @sentinel 0) + arr.len"
    );
    let _ = writeln!(s, "}};");
    s
}

fn gen_generic_helper_with_local_method_and_else(rng: &mut Rng, idx: usize) -> String {
    let a = rng.range_i64(4, 19);
    let b = rng.range_i64(4, 19);
    let tag = rng.range_i64(1, 5);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F4 case {idx}: generic wrapper + block-local method + else"
    );
    let _ = writeln!(s, "struct Boxed(T) {{ val: T, tag: int }}");
    let _ = writeln!(
        s,
        "unwrap_or(x: int | #missing(int), d: int) -> int = x else #missing(code) -> @sentinel (code + d);"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    b1 = Boxed(val: {a}, tag: {tag});");
    let _ = writeln!(s, "    b2 = Boxed(val: [{a}, {b}], tag: {tag} + 1);");
    let _ = writeln!(
        s,
        "    int.probe(salt: int) -> int | #missing(int) = \
         if this + salt < 15 then #missing(this + b1.tag) else this + b1.val + b2.val.len;"
    );
    let _ = writeln!(s, "    u1 = unwrap_or(3.probe(2), 10);");
    let _ = writeln!(s, "    u2 = unwrap_or(20.probe(5), 10);");
    let _ = writeln!(s, "    u1 + u2 + b2.tag");
    let _ = writeln!(s, "}};");
    s
}

fn gen_combined_remap_method_union_loop(rng: &mut Rng, idx: usize) -> String {
    let rounds = rng.range_i64(3, 5);
    let bias = rng.range_i64(1, 8);
    let c0 = rng.range_i64(2, 14);
    let c1 = rng.range_i64(2, 14);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F4 case {idx}: combined loop + block-local method + CustomFn remap + else"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    bias = {bias};");
    let _ = writeln!(
        s,
        "    mat: Map(int, Map(int, int)) = Map(\
            (0, Map((0, {c0}), (1, {c1}))),\
            (1, Map((0, {c0} + 3), (1, {c1} + 5)))\
        );"
    );
    let _ = writeln!(s, "    sim = loop t {{");
    let _ = writeln!(s, "        initial .acc = 0;");
    let _ = writeln!(s, "        while t < {rounds};");
    let _ = writeln!(s, "        v = {{");
    let _ = writeln!(
        s,
        "            red(a: int, b: int) -> int = if a > b then a + t + bias else b + t;"
    );
    let _ = writeln!(
        s,
        "            int.fold_row(k: int) -> int | #miss = {{ \
             folded = (mat as r -> c -> v into r -> (v + this) >< red) else #empty -> @sentinel Map((0, 0)); \
             folded[k] else #notFound -> #miss \
             }};"
    );
    let _ = writeln!(
        s,
        "            t.fold_row(t mod 2) else #miss -> @sentinel -1"
    );
    let _ = writeln!(s, "        }};");
    let _ = writeln!(s, "        acc' = acc + v;");
    let _ = writeln!(s, "    }};");
    let _ = writeln!(s, "    sim.acc");
    let _ = writeln!(s, "}};");
    s
}
