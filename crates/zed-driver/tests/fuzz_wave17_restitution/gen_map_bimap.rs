//! Categories 5 & 6 (40 programs):
//! - Cat 5 (20): `Map` checked mutations (`update_checked`, `remove_checked`), transitive
//!   passthrough wrappers exercising `inline_restitute_guard`, unique vs shared `Map`,
//!   and partial error handling (`else #notFound -> m` letting `#badKey` propagate).
//! - Cat 6 (20): `BiMap` (`{ k <-> v }`, `.inv`, `.inv.inv`) driving checked `Map`/`Vec`
//!   mutations and dynamic `BiMap`/`Map` restitution under unique and shared (`rc >= 2`) inputs.

use super::prng::{FuzzProgram, SeedRng, fmt_map_lit};

/// Generates 20 deterministic programs for Cat 5 (`Map` checked restitution & wrappers).
pub fn generate_map_restitute_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c5_map_restitute_{idx:02}");
        let src = match idx % 4 {
            0 => gen_map_transitive_wrapper_loop(rng),
            1 => gen_map_shared_vs_unique_cow(rng),
            2 => gen_map_remove_and_reinsert_loop(rng),
            _ => gen_map_partial_error_propagate(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "map_restitution",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Generates 20 deterministic programs for Cat 6 (`BiMap` `.inv` + `Map`/`Vec` restitution).
pub fn generate_bimap_restitute_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c6_bimap_restitute_{idx:02}");
        let src = match idx % 4 {
            0 => gen_static_bimap_drives_vec_restitute(rng),
            1 => gen_dynamic_bimap_inv_map_restitute(rng),
            2 => gen_shared_bimap_set_remove_restitute(rng),
            _ => gen_bimap_inv_inv_record_restitute(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "bimap_restitution",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_map_transitive_wrapper_loop(rng: &mut SeedRng) -> String {
    let pairs: Vec<(i64, i64)> = (0..4).map(|k| (k, rng.range_i64(1, 50))).collect();
    let m_lit = fmt_map_lit(&pairs);
    let steps = rng.range_usize(10, 20);
    format!(
        r#"
local update_checked(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound | #badKey =
  if k < 0 {{
    #badKey
  }} else if k in m {{
    m.set(k, v)
  }} else {{
    #notFound
  }};

local wrap_update(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound | #badKey =
  update_checked(m, k, v);

local loop_map(n: int, m: Map(int, int)) -> Map(int, int) =
  if n <= 0 {{
    m
  }} else {{
    k = (n mod 7) - 1;
    m2 = wrap_update(m, k, n * 5 + 1) else #notFound -> m, #badKey -> m;
    loop_map(n - 1, m2)
  }};

main() -> (int, int, int) {{
  m1 = loop_map({steps}, {m_lit});
  v0 = m1[0] else #notFound -> -1;
  v2 = m1[2] else #notFound -> -1;
  (v0, v2, m1.len)
}}
"#
    )
}

fn gen_map_shared_vs_unique_cow(rng: &mut SeedRng) -> String {
    let pairs: Vec<(i64, i64)> = (0..4).map(|k| (k, rng.range_i64(20, 90))).collect();
    let m_lit = fmt_map_lit(&pairs);
    let steps = rng.range_usize(8, 16);
    format!(
        r#"
local set_if_present(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local drive(n: int, m: Map(int, int)) -> Map(int, int) =
  if n <= 0 {{
    m
  }} else {{
    m2 = set_if_present(m, n mod 6, n * 13) else #notFound -> m;
    drive(n - 1, m2)
  }};

main() -> (int, int, int, int) {{
  orig = {m_lit};
  mut_m = drive({steps}, orig);
  o0 = orig[0] else #notFound -> -1;
  o1 = orig[1] else #notFound -> -1;
  m0 = mut_m[0] else #notFound -> -1;
  m1 = mut_m[1] else #notFound -> -1;
  (o0, o1, m0, m1)
}}
"#
    )
}

fn gen_map_remove_and_reinsert_loop(rng: &mut SeedRng) -> String {
    let pairs: Vec<(i64, i64)> = (0..5).map(|k| (k, rng.range_i64(10, 60))).collect();
    let m_lit = fmt_map_lit(&pairs);
    let steps = rng.range_usize(8, 16);
    format!(
        r#"
local remove_checked(m: Map(int, int), k: int) -> Map(int, int) | #notFound =
  if k in m {{ m.remove(k) }} else {{ #notFound }};

local churn(n: int, m: Map(int, int)) -> Map(int, int) =
  if n <= 0 {{
    m
  }} else {{
    k = n mod 7;
    m1 = remove_checked(m, k) else #notFound -> m;
    m2 = if n mod 2 == 0 {{ m1.set(k, n * 7) }} else {{ m1 }};
    churn(n - 1, m2)
  }};

main() -> (int, int, int) {{
  orig = {m_lit};
  fin = churn({steps}, orig);
  v0 = fin[0] else #notFound -> -1;
  o0 = orig[0] else #notFound -> -1;
  (v0, o0, fin.len)
}}
"#
    )
}

fn gen_map_partial_error_propagate(rng: &mut SeedRng) -> String {
    let v_init = rng.range_i64(5, 45);
    let bad_k = -rng.range_i64(1, 9);
    let miss_k = rng.range_i64(10, 20);
    format!(
        r#"
local upd(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound | #badKey =
  if k < 0 {{ #badKey }} else if k in m {{ m.set(k, v) }} else {{ #notFound }};

local partial(m: Map(int, int), k: int, v: int) -> Map(int, int) | #badKey =
  upd(m, k, v) else #notFound -> m;

main() -> (int, int, int) {{
  base = Map((1, {v_init}), (2, {v_init} + 10));
  r_hit = partial(base, 1, 99) else #badKey -> Map((0, 0));
  r_miss = partial(base, {miss_k}, 88) else #badKey -> Map((0, 0));
  p_bad = match partial(base, {bad_k}, 77) {{ #badKey -> 7, _ -> 0 }};
  h1 = r_hit[1] else #notFound -> -1;
  m1 = r_miss[1] else #notFound -> -1;
  (h1, m1, p_bad)
}}
"#
    )
}

fn gen_static_bimap_drives_vec_restitute(rng: &mut SeedRng) -> String {
    let steps = rng.range_usize(8, 16);
    let base = rng.range_i64(1, 20);
    format!(
        r#"
local SLOTS = {{ #s0 <-> 0, #s1 <-> 1, #s2 <-> 2, #s3 <-> 3 }};

local step_slots(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    code = n mod 6;
    idx = match SLOTS.inv[code] {{
      #s0 -> SLOTS[#s0],
      #s1 -> SLOTS[#s1],
      #s2 -> SLOTS[#s2],
      #s3 -> SLOTS[#s3],
      #outOfBounds -> 99
    }};
    xs2 = xs.set(idx, n * 4 + {base}) else #outOfBounds -> xs;
    step_slots(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  u = step_slots({steps}, [{base}, {base} + 1, {base} + 2, {base} + 3]);
  a = u[0] else #outOfBounds -> -1;
  b = u[3] else #outOfBounds -> -1;
  (a, b, SLOTS.inv.inv[#s2])
}}
"#
    )
}

fn gen_dynamic_bimap_inv_map_restitute(rng: &mut SeedRng) -> String {
    let k0 = rng.range_i64(10, 30);
    let k1 = k0 + rng.range_i64(1, 15);
    let k2 = k1 + rng.range_i64(1, 15);
    let steps = rng.range_usize(6, 14);
    format!(
        r#"
local BI = {{ 0 <-> {k0}, 1 <-> {k1}, 2 <-> {k2} }};

local upd_map(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local drive(n: int, acc: Map(int, int)) -> Map(int, int) =
  if n <= 0 {{
    acc
  }} else {{
    probe = if n mod 3 == 0 {{ {k0} }} else if n mod 3 == 1 {{ {k1} }} else {{ 999 }};
    mapped = BI.inv[probe] else #outOfBounds -> -1;
    acc2 = upd_map(acc, mapped, n * 11) else #notFound -> acc;
    drive(n - 1, acc2)
  }};

main() -> (int, int, int) {{
  res = drive({steps}, Map((0, 1), (1, 2), (2, 3)));
  v0 = res[0] else #notFound -> -1;
  v1 = res[1] else #notFound -> -1;
  back = BI.inv.inv[2];
  (v0, v1, back)
}}
"#
    )
}

fn gen_shared_bimap_set_remove_restitute(rng: &mut SeedRng) -> String {
    let a = rng.range_i64(10, 40);
    let b = a + 7;
    let c = b + 9;
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local BM = {{ {a} <-> 1, {b} <-> 2, {c} <-> 3 }};

local checked_set(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local loop_bm(n: int, m: Map(int, int)) -> Map(int, int) =
  if n <= 0 {{
    m
  }} else {{
    k = if n mod 4 == 0 {{ {a} }} else if n mod 4 == 1 {{ {b} }} else {{ 777 }};
    m2 = checked_set(m, k, n * 3) else #notFound -> m;
    loop_bm(n - 1, m2)
  }};

main() -> (int, int, int, int) {{
  sh = Map(({a}, BM[{a}]), ({b}, BM[{b}]), ({c}, BM[{c}]));
  updated = loop_bm({steps}, sh);
  orig_a = sh[{a}] else #notFound -> -1;
  inv_2 = BM.inv[2];
  upd_a = updated[{a}] else #notFound -> -1;
  upd_c = updated[{c}] else #notFound -> -1;
  (orig_a, inv_2, upd_a, upd_c)
}}
"#
    )
}

fn gen_bimap_inv_inv_record_restitute(rng: &mut SeedRng) -> String {
    let base = rng.range_i64(5, 25);
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local ROUTES = {{ #east <-> 0, #west <-> 1, #north <-> 2 }};

local tick(n: int, st: {{ xs: Vec(int), hits: int }}) -> {{ xs: Vec(int), hits: int }} =
  if n <= 0 {{
    st
  }} else {{
    idx = match ROUTES.inv[n mod 4] {{
      #east -> ROUTES.inv.inv[#east],
      #west -> ROUTES.inv.inv[#west],
      #north -> ROUTES.inv.inv[#north],
      #outOfBounds -> 8
    }};
    tick(
      n - 1,
      st with {{
        xs = st.xs.set(idx, n * 2 + {base}) else #outOfBounds -> st.xs,
        hits = st.hits + 1
      }}
    )
  }};

main() -> (int, int, int) {{
  fin = tick({steps}, {{ xs: [1, 2, 3], hits: 0 }});
  x0 = fin.xs[0] else #outOfBounds -> -1;
  x2 = fin.xs[2] else #outOfBounds -> -1;
  (x0, x2, fin.hits)
}}
"#
    )
}
