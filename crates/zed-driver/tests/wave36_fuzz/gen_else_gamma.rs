//! Wave 36 Categories 5 & 6 (40 programs):
//! - Cat 5 (20 programs): `ElseHandle` restitution (`else _ -> xs`, `else #outOfBounds -> ...`,
//!   `else #fuelExhausted -> ...`) combined with `RegionArena` allocations inside `ElseBody`
//!   and outer regions, covering both success and unwind paths.
//! - Cat 6 (20 programs): Multi-branch `Gamma` merges (`if`/`else if`) mixing `RegionArena`
//!   allocations, tail calls, `ElseHandle` recovery, and outer heap/arena interactions.

use super::prng::{FuzzProgram, SeedRng};

/// Category 5: 20 adversarial programs targeting `ElseHandle` restitution + `RegionArena`.
pub fn generate_else_handle_arena_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(6, 20);
        let salt = rng.range_i64(1, 15);
        let fuel = rng.range_i64(2, 5);
        let source = match idx % 4 {
            0 => gen_else_oob_arena_unwind(n, salt),
            1 => gen_else_restitute_vec_with_arena(n, salt),
            2 => gen_nested_else_arena_fuel(n, fuel, salt),
            _ => gen_else_inside_mutual_tail_arena(n, salt),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat5_else_arena_{idx:02}"),
            category: "cat5_else_handle_restitution_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 6: 20 adversarial programs targeting `Gamma` merges + multi-region nested stress.
pub fn generate_gamma_merge_arena_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(6, 22);
        let salt = rng.range_i64(1, 17);
        let fuel = rng.range_i64(3, 6);
        let source = match idx % 4 {
            0 => gen_deep_gamma_merge_arena(n, salt),
            1 => gen_gamma_tail_or_value_arena(n, salt),
            2 => gen_gamma_closure_and_fuel_arena(n, fuel, salt),
            _ => gen_gamma_theta_else_arena_combo(n, salt),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat6_gamma_arena_{idx:02}"),
            category: "cat6_gamma_merge_multi_region_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_else_oob_arena_unwind(n: i64, salt: i64) -> String {
    format!(
        r#"
probe_oob(i: int) -> int | #outOfBounds = {{
    a = [i, i + {salt}, i * 2];
    t = (a, i + 1);
    idx = if (i mod 3) == 0 {{ 9 }} else {{ i mod 3 }};
    match t {{ (xs, y) -> xs[idx] + len(xs) + y }}
}};

run_all(n: int) -> int =
    loop i {{
        while i < n;
        initial .acc = 0;
        outer = [i, {salt}];
        got = probe_oob(i) else #outOfBounds -> outer[0] + len(outer);
        acc' = acc + got;
    }}.acc;

main() -> int = run_all({n});
"#
    )
}

fn gen_else_restitute_vec_with_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
update_with_arena(k: int, xs: Vec(int)) -> Vec(int) =
    if k <= 0 {{
        xs
    }} else {{
        tmp = [k, k + {salt}, k * 2];
        tup = (tmp, len(tmp));
        idx = (k mod 7) - 2;
        val = match tup {{ (a, y) -> a[0] + y }};
        xs2 = xs.set(idx, val) else _ -> xs;
        update_with_arena(k - 1, xs2)
    }};

main() -> int = {{
    v = update_with_arena({n}, [1, 2, 3, 4]);
    (v[0] else _ -> 0) + (v[3] else _ -> 0) + len(v)
}};
"#
    )
}

fn gen_nested_else_arena_fuel(n: i64, fuel: i64, salt: i64) -> String {
    format!(
        r#"
@fuel({fuel}) inner_risky(k: int) -> int | #fuelExhausted | #outOfBounds = {{
    a = [k, k + {salt}];
    t = (a, k + 1);
    if k <= 0 {{
        match t {{ (xs, _) -> xs[5] }}
    }} else {{
        inner_risky(k - 1)
    }}
}};

run_nested(n: int) -> int =
    loop i {{
        while i < n;
        initial .s = 0;
        oa = [i, i + 1, {salt}];
        r = (inner_risky(i) else #outOfBounds -> oa[1])
            else #fuelExhausted -> len(oa) + {salt};
        s' = s + r;
    }}.s;

main() -> int = run_nested({n});
"#
    )
}

fn gen_else_inside_mutual_tail_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
fallible_read(i: int) -> int | #outOfBounds = {{
    a = [i, i + {salt}];
    idx = if (i mod 2) == 0 {{ 0 }} else {{ 4 }};
    a[idx]
}};

m_even(n: int, acc: int) -> int =
    if n <= 0 {{
        acc
    }} else {{
        arr = [n, n + 1, {salt}];
        tup = (arr, n);
        fb = match tup {{ (a, y) -> a[0] + y }};
        r = fallible_read(n) else _ -> fb;
        m_odd(n - 1, acc + r + len(arr))
    }};

m_odd(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {salt}
    }} else {{
        arr = [n + 2, {salt}];
        r = fallible_read(n) else #outOfBounds -> arr[1];
        m_even(n - 1, acc + r + len(arr))
    }};

main() -> int = m_even({n}, 0);
"#
    )
}

fn gen_deep_gamma_merge_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
classify(k: int) -> int = {{
    top = [k, k + {salt}];
    tlen = len(top);
    mid = if (k mod 4) == 0 {{
        a = [k, k + 1, k + 2];
        t = (a, k + tlen);
        match t {{ (xs, y) -> xs[2] + y }}
    }} else if (k mod 4) == 1 {{
        b = [k * 2, {salt}];
        if k > 5 {{
            c = [k, len(b), {salt}];
            c[0] + c[1]
        }} else {{
            b[0] + tlen
        }}
    }} else if (k mod 4) == 2 {{
        d = [k + 3, k + 4];
        t = (d, k);
        match t {{ (xs, y) -> xs[1] + len(xs) + y }}
    }} else {{
        top[0] + top[1]
    }};
    mid + tlen
}};

main() -> int =
    loop i {{
        while i < {n};
        initial .s = 0;
        s' = s + classify(i);
    }}.s;
"#
    )
}

fn gen_gamma_tail_or_value_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
branch_tail(n: int, acc: int) -> int = {{
    oa = [n, n + {salt}];
    ov = oa[0] + len(oa);
    if n <= 0 {{
        acc + ov
    }} else if n == 3 {{
        ba = [n, n + 1, n + 2];
        bt = (ba, ov);
        acc + match bt {{ (xs, y) -> xs[1] + y }}
    }} else if (n mod 2) == 0 {{
        ea = [n + {salt}, ov];
        branch_other(n - 1, acc + ea[0] + len(ea))
    }} else {{
        branch_tail(n - 1, acc + ov)
    }}
}};

branch_other(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {salt}
    }} else {{
        a = [n, {salt}];
        branch_tail(n - 1, acc + a[1] + len(a))
    }};

main() -> int = branch_tail({n}, 0);
"#
    )
}

fn gen_gamma_closure_and_fuel_arena(n: i64, fuel: i64, salt: i64) -> String {
    format!(
        r#"
type Kont = (int, int) -> int;

@fuel({fuel}) fueled_sub(k: int, acc: int) -> int | #fuelExhausted =
    if k <= 0 {{
        acc
    }} else {{
        a = [k, k + {salt}];
        fueled_sub(k - 1, acc + a[0] + len(a))
    }};

make_kont(bias: int) -> Kont =
    (x: int, acc: int) -> {{
        a = [x, bias, {salt}];
        t = (a, x + bias);
        acc + match t {{ (xs, y) -> xs[0] + len(xs) + y }}
    }};

drive(n: int, acc: int, k1: Kont, k2: Kont) -> int = {{
    oa = [n, {salt}];
    if n <= 0 {{
        acc + len(oa)
    }} else if (n mod 3) == 0 {{
        v = fueled_sub(n, 0) else #fuelExhausted -> oa[0];
        k1(n, acc + v)
    }} else if (n mod 3) == 1 {{
        k2(n, acc + oa[1])
    }} else {{
        drive(n - 1, acc + oa[0] + len(oa), k1, k2)
    }}
}};

main() -> int = {{
    k1 = make_kont({salt});
    k2 = make_kont({salt} + 3);
    drive({n}, 0, k1, k2)
}};
"#
    )
}

fn gen_gamma_theta_else_arena_combo(n: i64, salt: i64) -> String {
    format!(
        r#"
combo_step(i: int, xs: Vec(int)) -> Vec(int) = {{
    oa = [i, i + {salt}, i * 2];
    ot = (oa, len(oa));
    idx = (i mod 6) - 1;
    val = match ot {{ (a, y) -> a[0] + y }};
    if (i mod 2) == 0 {{
        xs.set(idx, val) else _ -> xs
    }} else {{
        ia = [val, {salt}];
        xs.set(idx, ia[0] + len(ia)) else #outOfBounds -> xs
    }}
}};

main() -> int = {{
    res = loop i {{
        while i < {n};
        initial .xs = [10, 20, 30, 40];
        xs' = combo_step(i, xs);
    }}.xs;
    (res[0] else _ -> 0) + (res[2] else _ -> 0) + len(res)
}};
"#
    )
}
