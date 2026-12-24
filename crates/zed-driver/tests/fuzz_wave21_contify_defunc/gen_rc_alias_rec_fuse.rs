//! Family 5 (`rc_alias`, `promote_reuse_owned_params`, `rec_fuse`):
//! algebraic-union tree/list dismantlers & rebuilders triggering
//! `promote_reuse_owned_params`, shared DAG (`RC=2`) CoW fallback, callers
//! retaining live aliases across reuse-promoted calls, and `rec_fuse` pipelines
//! with `MayFailPure` barriers and failure-atom-propagating borrowed reads.

use super::{FuzzCase, Rng};

/// Generates `count` adversarial `rc_alias` / `promote_reuse_owned_params` / `rec_fuse` programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = match idx % 4 {
                0 => gen_shared_dag_reuse_owned_param(&mut sub),
                1 => gen_live_alias_after_reuse_callee(&mut sub),
                2 => gen_rec_fuse_list_mayfail(&mut sub),
                _ => gen_failure_atom_borrowed_read_reuse(&mut sub),
            };
            FuzzCase {
                seed,
                family: "rc_alias_reuse_rec_fuse",
                name: format!("w21_rcalias_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_shared_dag_reuse_owned_param(rng: &mut Rng) -> String {
    let depth = rng.i64_range(3, 5);
    let delta = rng.i64_range(1, 13);
    let mirror = rng.coin();
    let body = if mirror {
        format!("(v + {delta}, bump_tree(r), bump_tree(l))")
    } else {
        format!("(v + {delta}, bump_tree(l), bump_tree(r))")
    };
    format!(
        r#"
type Tree = #leaf | (int, Tree, Tree);

local mk_tree(d: int, seed: int) -> Tree {{
  if d <= 0 {{ #leaf }} else {{
    (seed, mk_tree(d - 1, seed * 2 + 1), mk_tree(d - 1, seed * 2 + 2))
  }}
}}

local bump_tree(t: Tree) -> Tree = match t {{
  #leaf -> #leaf,
  (v, l, r) -> {body},
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (v, l, r) -> v + sum_tree(l) + sum_tree(r),
}};

main() -> int {{
  // Shared DAG (sub has RC=2 in dag) + live alias after bump_tree(dag):
  // promote_reuse_owned_params MUST NOT mutate sub or dag in-place when RC > 1!
  sub = mk_tree({depth} - 1, 3);
  dag: Tree = (42, sub, sub);
  b1 = bump_tree(dag);
  u = mk_tree({depth}, 1);
  b2 = bump_tree(bump_tree(u));
  sum_tree(b1) + sum_tree(dag) * 2 + sum_tree(sub) * 3 + sum_tree(b2)
}}
"#
    )
}

fn gen_live_alias_after_reuse_callee(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 16);
    let k1 = rng.i64_range(2, 9);
    let k2 = rng.i64_range(3, 11);
    format!(
        r#"
type Node = #nil | (int, Node);

local mk_list(n: int, seed: int) -> Node {{
  if n <= 0 {{ #nil }} else {{ (seed, mk_list(n - 1, seed + {k1})) }}
}}

local map_inc(xs: Node, d: int) -> Node = match xs {{
  #nil -> #nil,
  (h, t) -> (h + d, map_inc(t, d)),
}};

local sum_list(xs: Node) -> int = match xs {{
  #nil -> 0,
  (h, t) -> h + sum_list(t),
}};

main() -> int {{
  orig = mk_list({n}, {k2});
  // Caller keeps `orig` alive across TWO reuse-promoted calls!
  m1 = map_inc(orig, {k1});
  m2 = map_inc(orig, {k2});
  // Plus a unique chain where in-place Perceus reuse is legal.
  uniq = map_inc(mk_list({n}, 1), 5);
  sum_list(orig) + sum_list(m1) * 2 + sum_list(m2) * 3 + sum_list(uniq)
}}
"#
    )
}

fn gen_rec_fuse_list_mayfail(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 18);
    let k = rng.i64_range(2, 7);
    let zero_at = rng.i64_range(1, n - 1);
    format!(
        r#"
type Lst = #nil | (int, Lst);

local build(n: int) -> Lst {{
  if n <= 0 {{ #nil }} else {{ (n - {zero_at}, build(n - 1)) }}
}}

local transform(xs: Lst) -> Lst = match xs {{
  #nil -> #nil,
  (h, t) -> {{
    q = (h * {k} + 19) div h else #divByZero -> -13;
    (q, transform(t))
  }},
}};

local fold_sum(xs: Lst, acc: int) -> int = match xs {{
  #nil -> acc,
  (h, t) -> fold_sum(t, acc + h),
}};

main() -> int {{
  xs = build({n});
  ys = transform(xs);
  fold_sum(ys, 0) + fold_sum(xs, 0)
}}
"#
    )
}

fn gen_failure_atom_borrowed_read_reuse(rng: &mut Rng) -> String {
    let n = rng.i64_range(4, 12);
    let salt = rng.i64_range(2, 13);
    format!(
        r#"
type BoxRec = {{ tag: int, vals: [int] }};

local tweak_box(b: BoxRec, k: int) -> BoxRec {{
  h = b.vals[0] else #outOfBounds -> 0;
  {{ .tag = b.tag + h + k; .vals = b.vals.push(k); }}
}}

local read_maybe(flag: bool, b: BoxRec) -> BoxRec | #missing {{
  if flag {{ b }} else {{ #missing }}
}}

main() -> int {{
  arr = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push(i + {salt});
  }}.a;
  b0: BoxRec = {{ .tag = {salt}; .vals = arr; }};
  b1 = tweak_box(b0, 7);
  b2 = tweak_box(b0, 11);
  m1 = read_maybe(true, b1);
  m2 = read_maybe(false, b2);
  v1 = match m1 {{ #missing -> -1, r -> r.tag + r.vals.len }};
  v2 = match m2 {{ #missing -> 19, r -> r.tag + r.vals.len }};
  v1 + v2 + b0.tag + b0.vals.len
}}
"#
    )
}
