//! Category 5 (20 programs): Parallel `&&&` and `|||` boolean operators —
//! pure trees, fallible branches with lowest-index error precedence, parallel
//! reductions `>< (&&&)` / `>< (|||)` vs `.all`/`.any`, `@cryptosafe` isolation,
//! early short-circuiting, and integration with collection quantifiers.

use super::prng::{FuzzProgram, SeedRng, fmt_bool_arr, fmt_int_arr};

fn gen_parbool_trees_and_quantifiers(rng: &mut SeedRng, idx: usize) -> String {
    let len = if idx % 3 == 0 {
        0
    } else {
        6 + rng.gen_range(10)
    };
    let vals = rng.gen_i64_vec(len, -10, 30);
    let arr = fmt_int_arr(&vals);
    let cut1 = rng.gen_i64(-5, 15);
    let cut2 = rng.gen_i64(5, 25);
    let b0 = rng.gen_bool();
    let b1 = rng.gen_bool();
    format!(
        r#"
main() -> (bool, bool, bool, bool, bool) = {{
    xs: [int] = {arr};
    q1 = xs.any(v -> v > {cut1});
    q2 = xs.all(v -> v > -50);
    q3 = xs.none(v -> v > {cut2});
    r1 = (q1 &&& q2) &&& ({b0} ||| q3);
    r2 = (q1 ||| q3) &&& ({b1} ||| q2);
    r3 = !(q1 &&& q3) ||| (q2 &&& {b0});
    seq1 = (q1 && q2) && ({b0} || q3);
    seq2 = (q1 || q3) && ({b1} || q2);
    (r1, r2, r3, r1 == seq1, r2 == seq2)
}};
"#
    )
}

fn gen_fallible_precedence(rng: &mut SeedRng) -> String {
    let m0 = rng.gen_range(3);
    let m1 = rng.gen_range(3);
    let m2 = rng.gen_range(3);
    let op = if rng.gen_bool() { "|||" } else { "&&&" };
    format!(
        r#"
probe(mode: int, tag: int) -> bool | #errA | #errB | #errC =
    if mode == 0 {{
        false
    }} else if mode == 1 {{
        true
    }} else if tag == 0 {{
        #errA
    }} else if tag == 1 {{
        #errB
    }} else {{
        #errC
    }};

code_of(x: bool | #errA | #errB | #errC) -> int =
    (if x {{ 1 }} else {{ 0 }}) else {{
        #errA -> 10,
        #errB -> 20,
        #errC -> 30
    }};

main() -> (int, int, int) = {{
    v1 = probe({m0}, 0) {op} probe({m1}, 1);
    v2 = probe({m0}, 0) {op} probe({m1}, 1) {op} probe({m2}, 2);
    v3 = probe(2, 0) {op} probe(2, 1);
    (code_of(v1), code_of(v2), code_of(v3))
}};
"#
    )
}

fn gen_par_reduce_vs_quantifiers(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        _ => 4 + rng.gen_range(12),
    };
    let mut bs = Vec::with_capacity(len);
    for _ in 0..len {
        let b = match idx % 3 {
            0 => true,
            1 => false,
            _ => rng.gen_bool(),
        };
        bs.push(b);
    }
    let arr = fmt_bool_arr(&bs);
    format!(
        r#"
main() -> (bool, bool, bool, bool) = {{
    bs: [bool] = {arr};
    r_and = (bs >< (&&&)) else {{ #empty -> true }};
    r_or = (bs >< (|||)) else {{ #empty -> false }};
    q_all = bs.all;
    q_any = bs.any;
    (r_and, r_or, r_and == q_all, r_or == q_any)
}};
"#
    )
}

fn gen_cryptosafe_and_short_circuit(rng: &mut SeedRng) -> String {
    let n = 25 + rng.gen_range(60);
    let lim = rng.gen_i64(5, 40);
    let a = rng.gen_i64(0, 60);
    let b = rng.gen_i64(0, 60);
    let c = rng.gen_i64(0, 60);
    format!(
        r#"
@cryptosafe
ct_combo(a: int, b: int, c: int, lim: int) -> bool =
    ((a < lim) &&& (b < lim)) ||| (c == lim);

heavy_scan(n: int, lim: int) -> bool = {{
    tot = loop i {{
        initial .acc = 0;
        while i < n;
        acc' = acc + (i mod 7);
    }}.acc;
    tot > lim
}};

main() -> (bool, bool, bool, bool) = {{
    s1 = false &&& heavy_scan({n}, {lim});
    s2 = true ||| heavy_scan({n}, {lim});
    c1 = ct_combo({a}, {b}, {c}, {lim});
    p1 = (({a} < {lim}) &&& ({b} < {lim})) ||| ({c} == {lim});
    (s1, s2, c1, c1 == p1)
}};
"#
    )
}

/// Generates 20 deterministic Category 5 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_parbool_trees_and_quantifiers(rng, i),
            1 => gen_fallible_precedence(rng),
            2 => gen_par_reduce_vs_quantifiers(rng, i),
            _ => gen_cryptosafe_and_short_circuit(rng),
        };
        out.push(FuzzProgram {
            category: "cat5_parbool_and_quantifiers",
            tag: format!("wave33_c5_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
