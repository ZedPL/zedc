//! Wave 36 Categories 3 & 4 (40 programs):
//! - Cat 3 (20 programs): `RegionArena` allocations inside self-tail loops and nested `Theta`
//!   (`loop`) constructs with multi-branch `Gamma` merges.
//! - Cat 4 (20 programs): `@fuel` exhaustion inside nested `Theta` / `Apply` (self-recursion,
//!   mutual recursion, and `loop` bodies) while `RegionArena` allocations are active, including
//!   `else #fuelExhausted -> fallback` recovery.

use super::prng::{FuzzProgram, SeedRng};

/// Category 3: 20 adversarial programs targeting `RegionArena` + self-tail loops & nested `Theta`.
pub fn generate_self_tail_and_theta_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(8, 28);
        let inner_m = rng.range_i64(3, 8);
        let salt = rng.range_i64(1, 15);
        let source = match idx % 4 {
            0 => gen_self_tail_arena(n, salt),
            1 => gen_nested_theta_arena(n / 2 + 2, inner_m, salt),
            2 => gen_self_tail_calling_theta_arena(n / 2 + 3, inner_m, salt),
            _ => gen_theta_with_gamma_arena(n, salt),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat3_self_theta_{idx:02}"),
            category: "cat3_self_tail_and_theta_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 4: 20 adversarial programs targeting `@fuel` exhaustion inside nested `Theta`/`Apply`
/// with active `RegionArena` frames.
pub fn generate_fuel_exhaustion_arena_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let fuel = rng.range_i64(2, 7);
        let overshot = fuel + rng.range_i64(3, 12);
        let salt = rng.range_i64(1, 13);
        let recover = rng.next_bool();
        let source = match idx % 4 {
            0 => gen_fuel_self_tail_arena(fuel, overshot, salt, recover),
            1 => gen_fuel_mutual_tail_arena(fuel, overshot, salt, recover),
            2 => gen_fuel_theta_loop_arena(fuel, overshot, salt, recover),
            _ => gen_fuel_nested_theta_apply_arena(fuel, overshot, salt),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat4_fuel_arena_{idx:02}"),
            category: "cat4_fuel_exhaustion_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_self_tail_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
self_loop(n: int, acc: int) -> int =
    if n <= 0 {{
        acc
    }} else {{
        arr = [n, n + 1, n + {salt}];
        tup = (arr, n * 3);
        v = match tup {{ (a, y) -> a[0] + a[2] + len(a) + y }};
        self_loop(n - 1, acc + v)
    }};

main() -> int = self_loop({n}, 0);
"#
    )
}

fn gen_nested_theta_arena(outer_n: i64, inner_m: i64, salt: i64) -> String {
    format!(
        r#"
nested_loops(on: int, im: int) -> int =
    loop i {{
        while i < on;
        initial .total = 0;
        oa = [i, i + {salt}, on];
        ot = (oa, i * 2);
        inner_sum = loop j {{
            while j < im;
            initial .s = 0;
            ia = [i + j, j + 1, {salt}];
            it = (ia, j + len(ia));
            iv = match it {{ (a, y) -> a[0] + y }};
            s' = s + iv;
        }}.s;
        ov = match ot {{ (a, y) -> a[1] + len(a) + y }};
        total' = total + inner_sum + ov;
    }}.total;

main() -> int = nested_loops({outer_n}, {inner_m});
"#
    )
}

fn gen_self_tail_calling_theta_arena(n: i64, inner_m: i64, salt: i64) -> String {
    format!(
        r#"
walk_tail(n: int, acc: int) -> int =
    if n <= 0 {{
        acc
    }} else {{
        outer_arr = [n, n + {salt}];
        chunk = loop k {{
            while k < {inner_m};
            initial .s = 0;
            a = [n + k, k + 1, {salt}];
            t = (a, k * 2);
            v = match t {{ (xs, y) -> xs[1] + len(xs) + y }};
            s' = s + v;
        }}.s;
        walk_tail(n - 1, acc + chunk + outer_arr[0] + len(outer_arr))
    }};

main() -> int = walk_tail({n}, 0);
"#
    )
}

fn gen_theta_with_gamma_arena(n: i64, salt: i64) -> String {
    format!(
        r#"
theta_gamma(n: int) -> int =
    loop i {{
        while i < n;
        initial .acc = 0;
        base = [i, i + {salt}];
        step = if (i mod 3) == 0 {{
            a = [i, i + 1, i + 2];
            t = (a, len(base));
            match t {{ (xs, y) -> xs[2] + y }}
        }} else if (i mod 3) == 1 {{
            a = [i + {salt}, i * 2];
            a[0] + len(a)
        }} else {{
            base[1] + i
        }};
        acc' = acc + step + base[0];
    }}.acc;

main() -> int = theta_gamma({n});
"#
    )
}

fn gen_fuel_self_tail_arena(fuel: i64, overshot: i64, salt: i64, recover: bool) -> String {
    if recover {
        format!(
            r#"
@fuel({fuel}) burn_self(n: int, acc: int) -> int | #fuelExhausted =
    if n <= 0 {{
        acc
    }} else {{
        arr = [n, n + {salt}, n + 2];
        tup = (arr, n * 2);
        v = match tup {{ (a, y) -> a[0] + len(a) + y }};
        burn_self(n - 1, acc + v)
    }};

main() -> (int, int) = (
    burn_self({ok_n}, 0) else #fuelExhausted -> -1,
    burn_self({overshot}, 0) else #fuelExhausted -> -99,
);
"#,
            ok_n = (fuel - 1).max(1),
        )
    } else {
        format!(
            r#"
@fuel({fuel}) burn_self(n: int, acc: int) -> int | #fuelExhausted =
    if n <= 0 {{
        acc
    }} else {{
        arr = [n, n + {salt}, n + 1];
        tup = (arr, n);
        v = match tup {{ (a, y) -> a[1] + len(a) + y }};
        burn_self(n - 1, acc + v)
    }};

main() -> int | #fuelExhausted = burn_self({overshot}, 0);
"#
        )
    }
}

fn gen_fuel_mutual_tail_arena(fuel: i64, overshot: i64, salt: i64, recover: bool) -> String {
    let body = format!(
        r#"
@fuel({fuel}) f_ping(n: int, acc: int) -> int | #fuelExhausted =
    if n <= 0 {{
        acc + 10
    }} else {{
        arr = [n, n + {salt}, n + 3];
        tup = (arr, n);
        v = match tup {{ (a, y) -> a[0] + len(a) + y }};
        f_pong(n - 1, acc + v)
    }};

@fuel({fuel}) f_pong(n: int, acc: int) -> int | #fuelExhausted =
    if n <= 0 {{
        acc + 20
    }} else {{
        arr = [n + 1, n + {salt}];
        v = arr[1] + len(arr);
        f_ping(n - 1, acc + v)
    }};
"#
    );
    if recover {
        format!(
            "{body}\nmain() -> (int, int) = (\n    f_ping({ok_n}, 0) else #fuelExhausted -> -1,\n    f_ping({overshot}, 0) else #fuelExhausted -> -2,\n);\n",
            ok_n = (fuel - 1).max(1),
        )
    } else {
        format!("{body}\nmain() -> int | #fuelExhausted = f_ping({overshot}, 0);\n")
    }
}

fn gen_fuel_theta_loop_arena(fuel: i64, overshot: i64, salt: i64, recover: bool) -> String {
    let body = format!(
        r#"
@fuel({fuel}) loop_burn(n: int) -> int | #fuelExhausted =
    loop i {{
        while i < n;
        initial .s = 0;
        arr = [i, i + {salt}, n];
        tup = (arr, i * 2);
        v = match tup {{ (a, y) -> a[1] + len(a) + y }};
        s' = s + v;
    }}.s;
"#
    );
    if recover {
        format!(
            "{body}\nmain() -> (int, int) = (\n    loop_burn({ok_n}) else #fuelExhausted -> -1,\n    loop_burn({overshot}) else #fuelExhausted -> -7,\n);\n",
            ok_n = fuel.max(1),
        )
    } else {
        format!("{body}\nmain() -> int | #fuelExhausted = loop_burn({overshot});\n")
    }
}

fn gen_fuel_nested_theta_apply_arena(fuel: i64, overshot: i64, salt: i64) -> String {
    format!(
        r#"
@fuel({fuel}) inner_step(k: int, acc: int) -> int | #fuelExhausted =
    if k <= 0 {{
        acc
    }} else {{
        a = [k, k + {salt}];
        t = (a, k + 1);
        v = match t {{ (xs, y) -> xs[0] + len(xs) + y }};
        inner_step(k - 1, acc + v)
    }};

@fuel({fuel}) outer_loop_call(n: int) -> int | #fuelExhausted =
    loop i {{
        while i < n;
        initial .s = 0;
        oa = [i, i + 1, {salt}];
        ot = (oa, i);
        sub = inner_step(i + 2, 0) else #fuelExhausted -> {salt};
        ov = match ot {{ (xs, y) -> xs[0] + y }};
        s' = s + sub + ov;
    }}.s;

main() -> int = outer_loop_call({overshot}) else #fuelExhausted -> -42;
"#
    )
}
