//! Family 1 generator: adversarial surface `as`/`into` remaps with
//! `RemapReducerKind::CustomFn` (`>< f`, inline lambdas, capturing local
//! reducers, 1/2/3-level nested maps, empty maps, and closure-wrapped remaps).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use super::prng::{FuzzCase, Rng};

const FAMILY: &str = "f1_custom_fn_remap";

/// Generates `count` adversarial Family 1 programs stressing `RemapReducerKind::CustomFn`.
pub fn gen_family1_custom_fn_remaps(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let source = match idx % 5 {
            0 => gen_1level_colliding_custom_reducer(rng, idx),
            1 => gen_2level_nested_custom_reducer(rng, idx),
            2 => gen_3level_deep_custom_reducer(rng, idx),
            3 => gen_closure_capturing_remap_and_heap(rng, idx),
            _ => gen_empty_and_singleton_custom_remap(rng, idx),
        };
        out.push(FuzzCase {
            name: format!("w28_f1_{idx:02}"),
            family: FAMILY,
            source,
        });
    }
    out
}

fn gen_1level_colliding_custom_reducer(rng: &mut Rng, idx: usize) -> String {
    let mod_k = rng.range_i64(2, 4);
    let bias = rng.range_i64(-7, 13);
    let scale = rng.range_i64(2, 5);
    let n_entries = rng.range_usize(4) + 4;
    let use_inline = rng.coin();

    let mut pairs = Vec::with_capacity(n_entries);
    for k in 0..n_entries {
        let val = rng.range_i64(-20, 40);
        pairs.push(format!("({}, {val})", k as i64 + 1));
    }
    let map_lit = format!("Map({})", pairs.join(", "));
    let red_expr = if use_inline {
        format!("((a: int, b: int) -> a * {scale} + b + bias)")
    } else {
        "local_red".to_string()
    };

    let mut s = String::new();
    let _ = writeln!(s, "// Wave 28 F1 case {idx}: 1-level colliding CustomFn");
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    bias = {bias};");
    if !use_inline {
        let _ = writeln!(
            s,
            "    local_red(a: int, b: int) -> int = if a > b then a + b + bias else b * {scale} - a;"
        );
    }
    let _ = writeln!(s, "    m = {map_lit};");
    let _ = writeln!(
        s,
        "    r = (m as k -> v into (k mod {mod_k}) -> (v + bias) >< {red_expr}) else #empty -> @sentinel Map((0, bias));"
    );
    let _ = writeln!(s, "    ks = r.keys;");
    let _ = writeln!(s, "    loop i {{");
    let _ = writeln!(s, "        initial .acc = r.len;");
    let _ = writeln!(s, "        while i < ks.len;");
    let _ = writeln!(s, "        kk = ks[i];");
    let _ = writeln!(s, "        vv = r[kk] else #notFound -> @sentinel 0;");
    let _ = writeln!(s, "        acc' = acc + kk * 17 + vv;");
    let _ = writeln!(s, "    }}.acc");
    let _ = writeln!(s, "}};");
    s
}

fn gen_2level_nested_custom_reducer(rng: &mut Rng, idx: usize) -> String {
    let rows = rng.range_usize(2) + 2;
    let cols = rng.range_usize(3) + 2;
    let salt = rng.range_i64(1, 9);
    let use_top_fn = rng.coin();

    let mut row_entries = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut col_entries = Vec::with_capacity(cols);
        for c in 0..cols {
            let v = rng.range_i64(-15, 35);
            col_entries.push(format!("({}, {v})", (c + 1) as i64));
        }
        row_entries.push(format!("({}, Map({}))", r as i64, col_entries.join(", ")));
    }
    let mat_lit = format!("Map({})", row_entries.join(", "));
    let reducer = if use_top_fn {
        "top_mix".to_string()
    } else {
        "((a: int, b: int) -> if a >= b then a + salt else b + salt * 2)".to_string()
    };

    let mut s = String::new();
    let _ = writeln!(s, "// Wave 28 F1 case {idx}: 2-level nested CustomFn");
    let _ = writeln!(
        s,
        "top_mix(a: int, b: int) -> int = a + b * 2 - (if a < b then a else b);"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    salt = {salt};");
    let _ = writeln!(s, "    m: Map(int, Map(int, int)) = {mat_lit};");
    let _ = writeln!(
        s,
        "    out = (m as r -> c -> v into r -> (v + c + salt) >< {reducer}) else #empty -> @sentinel Map((0, -1));"
    );
    let _ = writeln!(s, "    ks = out.keys;");
    let _ = writeln!(s, "    loop i {{");
    let _ = writeln!(s, "        initial .total = 0;");
    let _ = writeln!(s, "        while i < ks.len;");
    let _ = writeln!(s, "        rk = ks[i];");
    let _ = writeln!(s, "        rv = out[rk] else #notFound -> @sentinel 0;");
    let _ = writeln!(s, "        total' = total + rk * 31 + rv;");
    let _ = writeln!(s, "    }}.total");
    let _ = writeln!(s, "}};");
    s
}

fn gen_3level_deep_custom_reducer(rng: &mut Rng, idx: usize) -> String {
    let shift = rng.range_i64(1, 7);
    let collapse_two = rng.coin();
    let v000 = rng.range_i64(1, 20);
    let v001 = rng.range_i64(1, 20);
    let v010 = rng.range_i64(1, 20);
    let v100 = rng.range_i64(1, 20);
    let v101 = rng.range_i64(1, 20);

    let mut s = String::new();
    let _ = writeln!(s, "// Wave 28 F1 case {idx}: 3-level CustomFn");
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    shift = {shift};");
    let _ = writeln!(s, "    comb(a: int, b: int) -> int = a + b + shift;");
    let _ = writeln!(
        s,
        "    m: Map(int, Map(int, Map(int, int))) = Map(\
            (0, Map((0, Map((0, {v000}), (1, {v001}))), (1, Map((0, {v010}))))),\
            (1, Map((0, Map((0, {v100}), (1, {v101})))))\
        );"
    );
    if collapse_two {
        let _ = writeln!(
            s,
            "    r = (m as a -> b -> c -> v into a -> (v + b + c) >< comb) else #empty -> @sentinel Map((0, 0));"
        );
        let _ = writeln!(s, "    v0 = r[0] else #notFound -> @sentinel -1;");
        let _ = writeln!(s, "    v1 = r[1] else #notFound -> @sentinel -2;");
        let _ = writeln!(s, "    v0 * 13 + v1 + r.len");
    } else {
        let _ = writeln!(
            s,
            "    r = (m as a -> b -> c -> v into a -> b -> (v + c) >< comb) else #empty -> @sentinel Map((0, Map((0, 0))));"
        );
        let _ = writeln!(s, "    m0 = r[0] else #notFound -> @sentinel Map((0, -1));");
        let _ = writeln!(s, "    m1 = r[1] else #notFound -> @sentinel Map((0, -2));");
        let _ = writeln!(s, "    a00 = m0[0] else #notFound -> @sentinel 0;");
        let _ = writeln!(s, "    a01 = m0[1] else #notFound -> @sentinel 0;");
        let _ = writeln!(s, "    a10 = m1[0] else #notFound -> @sentinel 0;");
        let _ = writeln!(s, "    a00 * 7 + a01 * 11 + a10");
    }
    let _ = writeln!(s, "}};");
    s
}

fn gen_closure_capturing_remap_and_heap(rng: &mut Rng, idx: usize) -> String {
    let bias = rng.range_i64(2, 11);
    let w0 = rng.range_i64(1, 15);
    let w1 = rng.range_i64(1, 15);
    let w2 = rng.range_i64(1, 15);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F1 case {idx}: closure-captured CustomFn + heap capture"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    weights = [{w0}, {w1}, {w2}];");
    let _ = writeln!(s, "    bias = {bias};");
    let _ = writeln!(
        s,
        "    m = Map((0, 10), (1, 20), (2, 30), (3, 40), (4, 50));"
    );
    let _ = writeln!(
        s,
        "    w_red(a: int, b: int) -> int = a + b + weights[1] + bias;"
    );
    let _ = writeln!(
        s,
        "    run_remap = (tag: int) -> (m as k -> v into (k mod 2) -> (v + tag + weights.len) >< w_red) else #empty -> @sentinel Map((0, tag));"
    );
    let _ = writeln!(s, "    r1 = run_remap(3);");
    let _ = writeln!(s, "    r2 = run_remap(7);");
    let _ = writeln!(
        s,
        "    s1 = (r1[0] else #notFound -> @sentinel 0) + (r1[1] else #notFound -> @sentinel 0);"
    );
    let _ = writeln!(
        s,
        "    s2 = (r2[0] else #notFound -> @sentinel 0) + (r2[1] else #notFound -> @sentinel 0);"
    );
    let _ = writeln!(s, "    s1 + s2 + weights.len");
    let _ = writeln!(s, "}};");
    s
}

fn gen_empty_and_singleton_custom_remap(rng: &mut Rng, idx: usize) -> String {
    let k0 = rng.range_i64(1, 9);
    let v0 = rng.range_i64(10, 50);
    let fallback = rng.range_i64(100, 200);

    let mut s = String::new();
    let _ = writeln!(s, "// Wave 28 F1 case {idx}: empty + singleton CustomFn");
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    empty_m: Map(int, int) = Map();");
    let _ = writeln!(s, "    single_m = Map(({k0}, {v0}));");
    let _ = writeln!(
        s,
        "    pick_hi(a: int, b: int) -> int = if a > b then a else b;"
    );
    let _ = writeln!(
        s,
        "    r_empty = (empty_m as k -> v into (k mod 2) -> v >< pick_hi) else #empty -> @sentinel Map((0, {fallback}));"
    );
    let _ = writeln!(
        s,
        "    r_single = (single_m as k -> v into (k mod 2) -> (v + 1) >< pick_hi) else #empty -> @sentinel Map((0, -1));"
    );
    let _ = writeln!(s, "    a = r_empty[0] else #notFound -> @sentinel 0;");
    let _ = writeln!(
        s,
        "    b = r_single[{k0} mod 2] else #notFound -> @sentinel 0;"
    );
    let _ = writeln!(s, "    a + b + r_empty.len + r_single.len");
    let _ = writeln!(s, "}};");
    s
}
