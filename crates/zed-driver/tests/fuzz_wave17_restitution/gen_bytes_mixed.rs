//! Categories 7 & 8 (40 programs):
//! - Cat 7 (20): `Bytes` (`SmallBytes <= 14 B` vs heap `>= 15 B`, `slice`, `concat`,
//!   `Vec(Bytes)` `.set(i, b) else #outOfBounds -> bs`, and `utf8Text().decode` restitution)
//!   under unique and shared (`rc >= 2`) ownership.
//! - Cat 8 (20): Kitchen-sink adversarial composed restitution combining `Array`, `Map`,
//!   `BiMap`, `Bytes`, and records inside nested loops with mixed unique/shared snapshots.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit, fmt_int_vec, fmt_map_lit};

/// Generates 20 deterministic programs for Cat 7 (`Bytes` & `Vec(Bytes)` restitution).
pub fn generate_bytes_restitute_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c7_bytes_restitute_{idx:02}");
        let src = match idx % 4 {
            0 => gen_vec_bytes_small_heap_restitute(rng),
            1 => gen_bytes_checked_slice_concat_restitute(rng),
            2 => gen_shared_vec_bytes_cow_restitute(rng),
            _ => gen_bytes_utf8_and_vec_set_restitute(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "bytes_restitution",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Generates 20 deterministic programs for Cat 8 (kitchen-sink composed restitution).
pub fn generate_kitchen_sink_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c8_kitchen_sink_{idx:02}");
        let src = match idx % 4 {
            0 => gen_all_four_collections_record_loop(rng),
            1 => gen_nested_shared_snap_all_collections(rng),
            2 => gen_pop_set_map_bimap_bytes_pipeline(rng),
            _ => gen_record_dismantle_multi_collection_cow(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "kitchen_sink_restitution",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_vec_bytes_small_heap_restitute(rng: &mut SeedRng) -> String {
    let b_small = fmt_bytes_lit(&rng.bytes_vec(8));
    let b_b14 = fmt_bytes_lit(&rng.bytes_vec(14));
    let b_b16 = fmt_bytes_lit(&rng.bytes_vec(16));
    let steps = rng.range_usize(8, 16);
    format!(
        r#"
local step_chunks(n: int, bs: Vec(Bytes)) -> Vec(Bytes) =
  if n <= 0 {{
    bs
  }} else {{
    chunk = if n mod 2 == 0 {{ {b_b14} }} else {{ {b_b16} }};
    bs2 = bs.set((n mod 6) - 1, chunk) else #outOfBounds -> bs;
    step_chunks(n - 1, bs2)
  }};

main() -> (int, int, int) {{
  res = step_chunks({steps}, [{b_small}, {b_b14}, {b_b16}]);
  c0 = res[0] else #outOfBounds -> Bytes();
  c2 = res[2] else #outOfBounds -> Bytes();
  b0 = c0[0] else #outOfBounds -> 0;
  (c0.len, c2.len, b0)
}}
"#
    )
}

fn gen_bytes_checked_slice_concat_restitute(rng: &mut SeedRng) -> String {
    let seed = fmt_bytes_lit(&rng.bytes_vec(18));
    let pad = fmt_bytes_lit(&rng.bytes_vec(4));
    let steps = rng.range_usize(6, 14);
    format!(
        r#"
local rotate_checked(b: Bytes, cut: int) -> Bytes | #badCut =
  if cut <= 0 || cut >= b.len {{
    #badCut
  }} else {{
    b.slice(cut, b.len) ++ b.slice(0, cut)
  }};

local spin(n: int, bs: Vec(Bytes), b: Bytes) -> (Vec(Bytes), Bytes) =
  if n <= 0 {{
    (bs, b)
  }} else {{
    cut = (n mod 24) - 2;
    b2 = rotate_checked(b, cut) else #badCut -> b;
    bs2 = bs.set(n mod 5, b2) else #outOfBounds -> bs;
    spin(n - 1, bs2, b2)
  }};

main() -> (int, int, int) {{
  orig = {seed};
  res = spin({steps}, [orig, {pad}], orig);
  match res {{
    (bs, rot) -> {{
      ext = rot ++ {pad};
      a = orig[0] else #outOfBounds -> -1;
      b = rot[0] else #outOfBounds -> -1;
      (a + bs.len, b, ext.len)
    }}
  }}
}}
"#
    )
}

fn gen_shared_vec_bytes_cow_restitute(rng: &mut SeedRng) -> String {
    let b0 = fmt_bytes_lit(&rng.bytes_vec(15));
    let b1 = fmt_bytes_lit(&rng.bytes_vec(10));
    let rep = fmt_bytes_lit(&rng.bytes_vec(17));
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local patch_vec(n: int, bs: Vec(Bytes)) -> Vec(Bytes) =
  if n <= 0 {{
    bs
  }} else {{
    bs2 = bs.set(n mod 5, {rep}) else #outOfBounds -> bs;
    patch_vec(n - 1, bs2)
  }};

main() -> (int, int, int) {{
  orig = [{b0}, {b1}];
  mut_bs = patch_vec({steps}, orig);
  o0 = orig[0] else #outOfBounds -> Bytes();
  m0 = mut_bs[0] else #outOfBounds -> Bytes();
  (o0.len, m0.len, mut_bs.len)
}}
"#
    )
}

fn gen_bytes_utf8_and_vec_set_restitute(rng: &mut SeedRng) -> String {
    let ascii: Vec<u8> = (0..12)
        .map(|i| b'a' + ((rng.next_u64() as usize + i) % 26) as u8)
        .collect();
    let good_lit = fmt_bytes_lit(&ascii);
    let mut bad = ascii;
    bad.push(0xFF);
    bad.push(0xFE);
    let bad_lit = fmt_bytes_lit(&bad);
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local step_utf8(n: int, bs: Vec(Bytes), acc: int) -> (Vec(Bytes), int) =
  if n <= 0 {{
    (bs, acc)
  }} else {{
    cand = if n mod 2 == 0 {{ {good_lit} }} else {{ {bad_lit} }};
    s = utf8Text().decode(cand) else #badEncoding(_) -> "", #invalid -> "";
    bs2 = bs.set(n mod 5, cand) else #outOfBounds -> bs;
    step_utf8(n - 1, bs2, acc + s.byte_len)
  }};

main() -> (int, int) {{
  res = step_utf8({steps}, [{good_lit}, {good_lit}], 0);
  match res {{ (bs, acc) -> (bs.len, acc) }}
}}
"#
    )
}

fn gen_all_four_collections_record_loop(rng: &mut SeedRng) -> String {
    let arr = fmt_int_vec(&rng.int_vec(4, 1, 30));
    let mp = fmt_map_lit(&[(0, rng.range_i64(1, 20)), (1, rng.range_i64(21, 40))]);
    let b16 = fmt_bytes_lit(&rng.bytes_vec(16));
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local IDX = {{ #a <-> 0, #b <-> 1, #c <-> 2 }};

local upd_m(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local step_all(
  n: int,
  st: {{ xs: Vec(int), mp: Map(int, int), buf: Bytes }}
) -> {{ xs: Vec(int), mp: Map(int, int), buf: Bytes }} =
  if n <= 0 {{
    st
  }} else {{
    slot = match IDX.inv[n mod 4] {{
      #a -> IDX[#a],
      #b -> IDX[#b],
      #c -> IDX[#c],
      #outOfBounds -> 9
    }};
    xs2 = st.xs.set(slot, n * 5) else #outOfBounds -> st.xs;
    mp2 = upd_m(st.mp, slot, n * 7) else #notFound -> st.mp;
    b2 = st.buf.slice(1, st.buf.len) ++ st.buf.slice(0, 1);
    step_all(n - 1, st with {{ xs = xs2, mp = mp2, buf = b2 }})
  }};

main() -> (int, int, int) {{
  fin = step_all({steps}, {{ xs: {arr}, mp: {mp}, buf: {b16} }});
  x0 = fin.xs[0] else #outOfBounds -> -1;
  m0 = fin.mp[0] else #notFound -> -1;
  b0 = fin.buf[0] else #outOfBounds -> -1;
  (x0, m0, b0)
}}
"#
    )
}

fn gen_nested_shared_snap_all_collections(rng: &mut SeedRng) -> String {
    let arr = fmt_int_vec(&rng.int_vec(4, 5, 25));
    let mp = fmt_map_lit(&[(0, 10), (1, 20), (2, 30)]);
    let b15 = fmt_bytes_lit(&rng.bytes_vec(15));
    let outer = rng.range_usize(3, 5);
    format!(
        r#"
local set_m(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local inner_arr(j: int, xs: Vec(int)) -> Vec(int) =
  if j <= 0 {{ xs }} else {{
    xs2 = xs.set(j mod 6, j * 9) else #outOfBounds -> xs;
    inner_arr(j - 1, xs2)
  }};

local run_all(orig_xs: Vec(int), orig_mp: Map(int, int), orig_b: Bytes) -> (int, int, int, int) {{
  fin = loop o {{
    initial .xs = orig_xs;
    initial .mp = orig_mp;
    initial .b = orig_b;
    while o < {outer};
    xs' = inner_arr(4, xs);
    mp' = set_m(mp, o mod 5, o * 17) else #notFound -> mp;
    b' = b.slice(1, b.len) ++ Bytes(65 + o);
  }};
  o_x0 = orig_xs[0] else #outOfBounds -> -1;
  f_x0 = fin.xs[0] else #outOfBounds -> -1;
  o_m0 = orig_mp[0] else #notFound -> -1;
  f_m0 = fin.mp[0] else #notFound -> -1;
  (o_x0, f_x0, o_m0 + f_m0, fin.b.len)
}}

main() -> (int, int, int, int) = run_all({arr}, {mp}, {b15});
"#
    )
}

fn gen_pop_set_map_bimap_bytes_pipeline(rng: &mut SeedRng) -> String {
    let arr = fmt_int_vec(&rng.int_vec(5, 1, 40));
    let b12 = fmt_bytes_lit(&rng.bytes_vec(12));
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local pop_keep(s: Vec(int)) -> Vec(int) =
  match s.pop() {{
    #empty -> s,
    (rest, _) -> rest
  }};

local upd(m: Map(int, int), k: int, v: int) -> Map(int, int) | #notFound =
  if k in m {{ m.set(k, v) }} else {{ #notFound }};

local run(n: int, xs: Vec(int), mp: Map(int, int), bs: Vec(Bytes)) -> (Vec(int), Map(int, int), Vec(Bytes)) =
  if n <= 0 {{
    (xs, mp, bs)
  }} else {{
    xs1 = xs.set(n mod 7, n * 3) else #outOfBounds -> xs;
    xs2 = if n mod 4 == 0 {{ pop_keep(xs1) }} else {{ xs1 }};
    mp2 = upd(mp, n mod 4, n * 8) else #notFound -> mp;
    bs2 = bs.set(n mod 4, {b12}) else #outOfBounds -> bs;
    run(n - 1, xs2, mp2, bs2)
  }};

main() -> (int, int, int) {{
  res = run({steps}, {arr}, Map((0, 1), (1, 2)), [{b12}, Bytes(1, 2, 3)]);
  match res {{ (xs, mp, bs) -> (xs.len, mp[0] else #notFound -> -1, bs.len) }}
}}
"#
    )
}

fn gen_record_dismantle_multi_collection_cow(rng: &mut SeedRng) -> String {
    let arr = fmt_int_vec(&rng.int_vec(4, 2, 35));
    let b16 = fmt_bytes_lit(&rng.bytes_vec(16));
    let steps = rng.range_usize(6, 12);
    format!(
        r#"
local step_rec(
  n: int,
  st: {{ xs: Vec(int), bs: Vec(Bytes), acc: int }}
) -> {{ xs: Vec(int), bs: Vec(Bytes), acc: int }} =
  if n <= 0 {{
    st
  }} else {{
    step_rec(
      n - 1,
      st with {{
        xs = st.xs.set(n mod 6, n * 11) else #outOfBounds -> st.xs,
        bs = st.bs.set(n mod 4, {b16}) else #outOfBounds -> st.bs,
        acc = st.acc + 1
      }}
    )
  }};

main() -> (int, int, int) {{
  sh = {{ xs: {arr}, bs: [Bytes(1, 2), {b16}], acc: 0 }};
  fin = step_rec({steps}, sh);
  o0 = sh.xs[0] else #outOfBounds -> -1;
  f0 = fin.xs[0] else #outOfBounds -> -1;
  (o0, f0, fin.acc)
}}
"#
    )
}
