//! Categories 5 & 6 (40 programs):
//! - Cat 5 (20): Closures, higher-order functions, `.where`, `.map`, `.foldl`, nested captures.
//! - Cat 6 (20): `Array`, `Map`, and bijective `BiMap` forward/inverse operations.

use super::prng::{FuzzProgram, SeedRng};

/// Generates 20 deterministic programs exercising closures, HOFs, `.where`, `.map`, and `.foldl`.
pub fn generate_closures_hof_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let bias = rng.range_i64(2, 19);
        let scale = rng.range_i64(2, 9);
        let thresh = rng.range_i64(4, 20);
        let n = rng.range_i64(6, 16);
        let src = match idx % 4 {
            0 => format!(
                r#"apply_twice(f: (int) -> int, x: int) -> int = f(f(x));
make_adder(base: int) -> (int) -> int = (x: int) -> x + base;
main() -> int {{
  bias = {bias};
  bump = (x: int) -> x * {scale} + bias;
  a = apply_twice(bump, {n});
  adder = make_adder(bias * 3);
  b = adder({thresh}) + adder(5);
  nested = (k: int) -> {{
    inner = (m: int) -> m + k * 2 + bias;
    inner(k + {scale})
  }};
  a + b + nested({n})
}}
"#
            ),
            1 => format!(
                r#"main() -> int {{
  xs = for i in 1..={n} {{ i * {scale} + {bias} }};
  kept = xs.where((v: int) -> v > {thresh} && v mod 2 == 1);
  mapped = kept.map((v: int) -> v * 2 - {bias});
  sum = mapped.foldl(0, (acc: int, v: int) -> acc + v);
  sum + kept.len * 10 + mapped.len
}}
"#
            ),
            2 => format!(
                r#"fold_custom(xs: [int], init: int, step: (int, int) -> int) -> int = loop i {{
  initial acc = init;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = step(acc, v);
  acc'
}};
main() -> int {{
  factor = {scale};
  offset = {bias};
  xs = for i in 0..<{n} {{ i + 1 }};
  evens = xs.where((x: int) -> x mod 2 == 0);
  s1 = fold_custom(xs, offset, (acc: int, v: int) -> acc + v * factor);
  s2 = evens.foldl(1, (acc: int, v: int) -> acc + v + offset);
  s1 + s2 + evens.len * 100
}}
"#
            ),
            _ => format!(
                r#"compose(f: (int) -> int, g: (int) -> int, x: int) -> int = f(g(x));
main() -> int {{
  k = {scale};
  b = {bias};
  f1 = (x: int) -> x * k + 1;
  f2 = (x: int) -> x + b;
  xs = for i in 1..={n} {{ compose(f1, f2, i) }};
  hi = xs.where((v: int) -> v >= {thresh});
  tot = hi.foldl(0, (acc: int, v: int) -> acc + (v mod 97));
  tot + hi.len * 7
}}
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat5_closures_hof",
            format!("w22_c5_clo_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}

/// Generates 20 deterministic programs exercising `Array`, `Map`, and bijective `BiMap` operations.
pub fn generate_collections_bimap_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(5, 14);
        let k0 = rng.range_i64(1, 25);
        let mul = rng.range_i64(3, 13);
        let bias = rng.range_i64(5, 31);
        let src = match idx % 4 {
            0 => format!(
                r#"build_arr(n: int) -> [int] = loop i {{
  initial .xs: [int] = [];
  while i < n;
  xs' = xs.push((i * {mul} + {bias}) mod 101);
}}.xs;
main() -> int {{
  xs = build_arr({n});
  ys = xs.push({k0}).push({k0} + 7);
  filtered = ys.where((v: int) -> v > 15);
  tot = filtered.foldl(0, (acc: int, v: int) -> acc + v);
  first = ys[0] else #outOfBounds -> -1;
  last = ys[ys.len - 1] else #outOfBounds -> -1;
  tot + first + last + xs.len * 10 + ys.len
}}
"#
            ),
            1 => format!(
                r#"main() -> int {{
  m = loop i {{
    initial .mp = Map();
    while i < {n};
    mp' = mp.set(i + {k0}, (i + 1) * {mul} + {bias});
  }}.mp;
  hit = m.get({k0} + 2) else #notFound -> -1;
  hit2 = m.get({k0}) else #notFound -> -1;
  miss = if m.contains(9999) then 17 else -17;
  has_hit = if m.contains({k0} + 1) then 10 else 0;
  has_miss = if m.contains(8888) then 100 else 0;
  m2 = m.remove({k0});
  hit + hit2 + miss + has_hit + has_miss + m.len * 5 + m2.len * 3
}}
"#
            ),
            2 => format!(
                r#"check_eq(a: int, b: int) -> int = if a == b then 1000 else 0;
main() -> int {{
  fwd = loop i {{
    initial .m = Map();
    while i < {n};
    k = i + {k0};
    v = i * {mul} + {bias};
    m' = m.set(k, v);
  }}.m;
  rev = loop i {{
    initial .m = Map();
    while i < {n};
    k = i + {k0};
    v = i * {mul} + {bias};
    m' = m.set(v, k);
  }}.m;
  k_probe = {k0} + 2;
  v_probe = fwd.get(k_probe) else #notFound -> -1;
  k_back = rev.get(v_probe) else #notFound -> -1;
  miss = if rev.contains(99999) then 1 else -1;
  rt_ok = check_eq(k_back, k_probe);
  rt_ok + v_probe + k_back + miss + fwd.len * 7 + rev.len * 3
}}
"#
            ),
            _ => format!(
                r#"main() -> int {{
  fwd = Map()
    .set(1, {bias})
    .set(2, {bias} + {mul})
    .set(3, {bias} + {mul} * 2)
    .set(4, {bias} + {mul} * 3);
  rev = Map()
    .set({bias}, 1)
    .set({bias} + {mul}, 2)
    .set({bias} + {mul} * 2, 3)
    .set({bias} + {mul} * 3, 4);
  v2 = fwd.get(2) else #notFound -> -1;
  k2 = rev.get(v2) else #notFound -> -1;
  v3 = fwd.get(3) else #notFound -> -1;
  xs = [v2, k2, v3, {k0}];
  s = xs.where((x: int) -> x > 0).foldl(0, (a: int, b: int) -> a + b);
  s + fwd.len * 10 + rev.len
}}
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat6_collections_bimap",
            format!("w22_c6_coll_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}
