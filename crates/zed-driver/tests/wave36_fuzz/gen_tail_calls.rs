//! Wave 36 Categories 1 & 2 (40 programs):
//! - Cat 1 (20 programs): `RegionArena` allocations inside functions with direct cross-function
//!   `return_call` (2-way mutual recursion `ping`/`pong`, 3-way `step_a`/`step_b`/`step_c`,
//!   and `Gamma`-branched direct tail calls).
//! - Cat 2 (20 programs): `RegionArena` allocations inside closures with indirect
//!   `return_call_indirect` (CPS state-machine closures and closure-returning steppers).

use super::prng::{FuzzProgram, SeedRng};

/// Category 1: 20 adversarial programs targeting `RegionArena` + direct `return_call`.
pub fn generate_direct_return_call_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(6, 28);
        let bias = rng.range_i64(1, 13);
        let salt = rng.range_i64(2, 19);
        let pick_idx = rng.range_usize(0, 2);
        let source = match idx % 4 {
            0 => gen_mutual_two_way_arena(n, bias, salt, pick_idx),
            1 => gen_mutual_three_way_arena(n, bias, salt, pick_idx),
            2 => gen_gamma_branch_direct_tail_arena(n, bias, salt),
            _ => gen_nested_arena_before_direct_tail(n, bias, salt),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat1_direct_rc_{idx:02}"),
            category: "cat1_direct_return_call_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 2: 20 adversarial programs targeting `RegionArena` + indirect `return_call_indirect`.
pub fn generate_indirect_return_call_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(6, 24);
        let bias_a = rng.range_i64(1, 11);
        let bias_b = rng.range_i64(3, 17);
        let flip = rng.next_bool();
        let source = match idx % 4 {
            0 => gen_cps_ping_pong_arena(n, bias_a, bias_b),
            1 => gen_closure_gamma_dispatch_arena(n, bias_a, bias_b, flip),
            2 => gen_closure_factory_tail_arena(n, bias_a, bias_b),
            _ => gen_closure_to_direct_tail_arena(n, bias_a, bias_b),
        };
        out.push(FuzzProgram {
            tag: format!("w36_cat2_indirect_rc_{idx:02}"),
            category: "cat2_indirect_return_call_arena",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_mutual_two_way_arena(n: i64, bias: i64, salt: i64, pick: usize) -> String {
    format!(
        r#"
ping(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {bias}
    }} else {{
        arr = [n, n + {bias}, n + {salt}];
        tup = (arr, n * 2);
        v = match tup {{ (a, y) -> a[{pick}] + len(a) + y }};
        pong(n - 1, acc + v)
    }};

pong(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {salt}
    }} else {{
        arr = [n + 1, n + 2, n + 3];
        tup = (arr, n + {bias});
        v = match tup {{ (a, y) -> a[0] + len(a) + y }};
        ping(n - 1, acc + v)
    }};

main() -> int = ping({n}, 0);
"#
    )
}

fn gen_mutual_three_way_arena(n: i64, bias: i64, salt: i64, pick: usize) -> String {
    format!(
        r#"
step_a(n: int, acc: int) -> int =
    if n <= 0 {{
        acc
    }} else {{
        arr = [n, n + 1, n + {bias}];
        tup = (arr, n + {salt});
        v = match tup {{ (a, y) -> a[{pick}] + len(a) + y }};
        step_b(n - 1, acc + v)
    }};

step_b(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + 1
    }} else {{
        arr = [n + {salt}, n * 2, n + 3];
        v = arr[1] + len(arr);
        step_c(n - 1, acc + v)
    }};

step_c(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + 2
    }} else {{
        arr = [n, {bias}, {salt}];
        tup = (arr, len(arr));
        v = match tup {{ (a, y) -> a[2] + y }};
        step_a(n - 1, acc + v)
    }};

main() -> int = step_a({n}, 0);
"#
    )
}

fn gen_gamma_branch_direct_tail_arena(n: i64, bias: i64, salt: i64) -> String {
    format!(
        r#"
route_a(n: int, acc: int) -> int = {{
    outer = [n, n + {bias}];
    olen = len(outer) + outer[0];
    if n <= 0 {{
        acc + olen
    }} else if (n mod 2) == 0 {{
        inner = [n, n + 1, n + 2];
        tup = (inner, olen);
        v = match tup {{ (a, y) -> a[1] + y }};
        route_b(n - 1, acc + v)
    }} else {{
        inner = [n + {salt}, n + 4];
        route_b(n - 1, acc + inner[0] + olen)
    }}
}};

route_b(n: int, acc: int) -> int = {{
    arr = [n + 1, n + {salt}];
    tup = (arr, n);
    if n <= 0 {{
        acc + match tup {{ (_, y) -> y }}
    }} else {{
        v = match tup {{ (a, _) -> a[0] + len(a) }};
        route_a(n - 1, acc + v)
    }}
}};

main() -> int = route_a({n}, 0);
"#
    )
}

fn gen_nested_arena_before_direct_tail(n: i64, bias: i64, salt: i64) -> String {
    format!(
        r#"
helper_tail(n: int, acc: int) -> int =
    if n <= 0 {{
        acc
    }} else {{
        a1 = [n, n + 1, n + 2];
        t1 = (a1, n + {bias});
        v1 = match t1 {{ (a, y) -> y + a[0] }};
        a2 = [v1, n + 1, {salt}];
        v = len(a2) + a2[1] + a2[2];
        entry_tail(n - 1, acc + v)
    }};

entry_tail(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {bias}
    }} else {{
        a0 = [n, {salt}];
        s = a0[0] + len(a0);
        helper_tail(n - 1, acc + s)
    }};

main() -> int = entry_tail({n}, 0);
"#
    )
}

fn gen_cps_ping_pong_arena(n: i64, bias_a: i64, bias_b: i64) -> String {
    format!(
        r#"
type Step = (int, int, Step, Step) -> int;

make_even(bias: int) -> Step =
    (n: int, acc: int, ev: Step, od: Step) ->
        if n <= 0 {{
            acc + bias
        }} else {{
            arr = [n, n + bias, n + 1];
            tup = (arr, n * 2);
            v = match tup {{ (a, y) -> a[0] + len(a) + y }};
            od(n - 1, acc + v, ev, od)
        }};

make_odd(bias: int) -> Step =
    (n: int, acc: int, ev: Step, od: Step) ->
        if n <= 0 {{
            acc + bias
        }} else {{
            arr = [n + 2, n + bias];
            v = arr[1] + len(arr);
            ev(n - 1, acc + v, ev, od)
        }};

run_cps(n: int, a: Step, b: Step) -> int = a(n, 0, a, b);

main() -> int = {{
    ev = make_even({bias_a});
    od = make_odd({bias_b});
    run_cps({n}, ev, od)
}};
"#
    )
}

fn gen_closure_gamma_dispatch_arena(n: i64, bias_a: i64, bias_b: i64, flip: bool) -> String {
    let start = if flip { "od" } else { "ev" };
    format!(
        r#"
type Step = (int, int, Step, Step) -> int;

make_node(delta: int) -> Step =
    (n: int, acc: int, ev: Step, od: Step) -> {{
        base = [n, delta, n + delta];
        bval = base[1] + len(base);
        if n <= 0 {{
            acc + bval
        }} else if (n mod 2) == 0 {{
            sub = [n, bval];
            t = (sub, n + 1);
            v = match t {{ (a, y) -> a[0] + y }};
            od(n - 1, acc + v, ev, od)
        }} else {{
            sub = [bval, n + delta];
            ev(n - 1, acc + sub[1] + len(sub), ev, od)
        }}
    }};

main() -> int = {{
    ev = make_node({bias_a});
    od = make_node({bias_b});
    {start}({n}, 0, ev, od)
}};
"#
    )
}

fn gen_closure_factory_tail_arena(n: i64, bias_a: i64, bias_b: i64) -> String {
    format!(
        r#"
type NextStep = (int, int) -> int;

make_stepper(k: int) -> NextStep =
    (n: int, acc: int) ->
        if n <= 0 {{
            acc + k
        }} else {{
            arr = [n, k, n + {bias_a}];
            tup = (arr, k + {bias_b});
            v = match tup {{ (a, y) -> a[2] + len(a) + y }};
            nxt = make_stepper(k + 1);
            nxt(n - 1, acc + v)
        }};

main() -> int = {{
    f = make_stepper(1);
    f({n}, 0)
}};
"#
    )
}

fn gen_closure_to_direct_tail_arena(n: i64, bias_a: i64, bias_b: i64) -> String {
    format!(
        r#"
type Step = (int, int, Step) -> int;

finish_direct(n: int, acc: int) -> int =
    if n <= 0 {{
        acc + {bias_b}
    }} else {{
        arr = [n, n + {bias_a}];
        v = arr[0] + len(arr);
        finish_direct(n - 1, acc + v)
    }};

make_bridge(limit: int) -> Step =
    (n: int, acc: int, self_k: Step) -> {{
        arr = [n, limit, n + 1];
        tup = (arr, n + {bias_a});
        v = match tup {{ (a, y) -> a[0] + len(a) + y }};
        if n <= limit {{
            finish_direct(n, acc + v)
        }} else {{
            self_k(n - 1, acc + v, self_k)
        }}
    }};

main() -> int = {{
    br = make_bridge({half});
    br({n}, 0, br)
}};
"#,
        half = (n / 2).max(2),
    )
}
