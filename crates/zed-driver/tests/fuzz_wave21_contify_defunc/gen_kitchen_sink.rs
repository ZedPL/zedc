//! Family 6 (`wave21_kitchen_sink`): combined multi-pass adversarial programs
//! uniting `contify_scc` + `closure_defunc` (0/1/2/3/5-capture switch) +
//! `vmap_batch_lift` (`Sub`/`Add`/`Shl`/`BitXor` 2D nest) + `MayFailPure`/`BigInt`
//! `ArrayPush` + shared-DAG `promote_reuse_owned_params` in a single module.

use super::{FuzzCase, Rng};

/// Generates `count` combined kitchen-sink adversarial programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = gen_kitchen_sink(&mut sub, idx);
            FuzzCase {
                seed,
                family: "wave21_kitchen_sink",
                name: format!("w21_sink_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_kitchen_sink(rng: &mut Rng, idx: usize) -> String {
    let rows = rng.i64_range(3, 6);
    let cols = 4i64;
    let salt = rng.i64_range(1, 11);
    let mask = rng.i64_range(1, 3);
    let sel = i64::try_from(idx % 5).unwrap_or(0);
    let depth = rng.i64_range(2, 4);
    format!(
        r#"
type Tree = #leaf | (int, Tree, Tree);

local mk_tree(d: int, s: int) -> Tree {{
  if d <= 0 {{ #leaf }} else {{ (s, mk_tree(d - 1, s + 1), mk_tree(d - 1, s + 2)) }}
}}

local bump_tree(t: Tree, d: int) -> Tree = match t {{
  #leaf -> #leaf,
  (v, l, r) -> (v + d, bump_tree(l, d), bump_tree(r, d)),
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (v, l, r) -> v + sum_tree(l) + sum_tree(r),
}};

local scc_even(xs: [int], i: int, acc: int) -> int {{
  if i >= xs.len {{
    acc + {salt}
  }} else {{
    v = xs[i] else #outOfBounds -> -1;
    q = (acc + v) div (i mod 3) else #divByZero -> (acc + 9);
    if q < 0 {{ q }} else {{ scc_odd(xs, i + 1, q) }}
  }}
}}

local scc_odd(xs: [int], i: int, acc: int) -> int {{
  if i >= xs.len {{
    acc * 2
  }} else {{
    v = xs[i] else #outOfBounds -> 0;
    if v mod 5 == 0 {{ acc + v }} else {{ scc_even(xs, i + 1, acc + v) }}
  }}
}}

local build_xs(sel: int, a: int, b: int, c: int, d: int, e: int, n: int) -> [int] {{
  // 1. Asymmetric 0/1/2/3/5-capture closure switch
  op: int -> int =
    if sel == 0 {{ (x -> x + 3) }}
    else if sel == 1 {{ (x -> x + a) }}
    else if sel == 2 {{ (x -> x * a + b) }}
    else if sel == 3 {{ (x -> x * a + b - c) }}
    else {{ (x -> x * a + b - c + d - e) }};

  // 2. FlatI64 -> BigInt overflow + MayFailPure push
  loop k {{
    initial .arr: [int] = [];
    while k < n;
    raw = if k == n - 1 {{ shl(1, 62) * 4 + k }} else {{ op(k) }};
    q = raw div ((k + 1) mod 4) else #divByZero -> (raw + 17);
    arr' = arr.push(q);
  }}.arr
}}

main() -> int {{
  a = {salt};
  b = {salt} + 2;
  c = {salt} + 4;
  d = {salt} + 6;
  e = {salt} + 8;
  n = {rows} * {cols};
  xs = build_xs({sel}, a, b, c, d, e, n);

  // 3. 2D affine Shl/Sub + non-affine BitXor nest
  vmap_sum = loop i {{
    initial .tot = 0;
    while i < {rows};
    rs = loop j {{
      initial .s = 0;
      while j < {cols};
      i_shl = shl(i, 2) + j;
      i_sub = ({rows} - 1 - i) * {cols} + ({cols} - 1 - j);
      i_xor = bitXor(i_shl, {mask}) mod n;
      v1 = (xs[i_shl] else #outOfBounds -> 0) mod 997;
      v2 = (xs[i_sub] else #outOfBounds -> 0) mod 997;
      v3 = (xs[i_xor] else #outOfBounds -> 0) mod 997;
      s' = s + v1 + v2 - v3;
    }}.s;
    tot' = tot + rs;
  }}.tot;

  // 4. Shared-DAG promote_reuse_owned_params + contify_scc mutual TCO
  sub = mk_tree({depth}, {salt});
  dag: Tree = (11, sub, sub);
  bumped = bump_tree(dag, 3);
  small_xs = loop k {{
    initial .sarr: [int] = [];
    while k < 10;
    sarr' = sarr.push((xs[k] else #outOfBounds -> k) mod 23);
  }}.sarr;
  scc_out = scc_even(small_xs, 0, 1);

  vmap_sum + scc_out + sum_tree(bumped) + sum_tree(sub) * 2
}}
"#
    )
}
