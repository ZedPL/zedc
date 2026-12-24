//! Categories 1 & 2 (40 programs):
//! - Cat 1 (20): BiMaps (`K <-> V`), `.inv` / `.inv.inv` / `.inv.inv.inv` involution,
//!   `.inv` UFCS non-shadowing & constant folding, `BiMap | #none` union boxing (Bug #10).
//! - Cat 2 (20): BiMap collision overwrite, bidirectional eviction, and dynamic
//!   `Map.inverse else #collision` across RC=1 and RC=2 aliased snapshots.

use super::prng::{FuzzProgram, SeedRng};

/// Category 1 (20 programs): BiMap literals, `.inv` UFCS constant folding, involution, union boxing.
pub fn generate_bimap_inv_ufcs_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_bimap_ufcs_const_fold(rng, idx),
            1 => gen_bimap_dynamic_loop_inv(rng, idx),
            2 => gen_bimap_union_none_boxing(rng, idx),
            3 => gen_bimap_chained_involution_and_fn(rng, idx),
            _ => gen_bimap_string_and_tuple_values(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c1_bimap_inv_{idx:02}"),
            category: "cat1_bimap_inv_ufcs_fold",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 2 (20 programs): BiMap collision overwrite, eviction, and dynamic `.inverse else #collision`.
pub fn generate_bimap_collision_overwrite_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_bimap_put_double_eviction(rng, idx),
            1 => gen_bimap_loop_collision_overwrites(rng, idx),
            2 => gen_bimap_aliased_snapshot_overwrite(rng, idx),
            _ => gen_bimap_dynamic_inverse_collision(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c2_bimap_coll_{idx:02}"),
            category: "cat2_bimap_collision_overwrite",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_bimap_ufcs_const_fold(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(2, 30);
    let v1 = v0 + 7;
    let v2 = v1 + 11;
    let v3 = v2 + 13;
    let wv = rng.range_i64(3, 25);
    format!(
        r#"struct Boxed {{ v: int }}
inv(b: Boxed) -> int = b.v * 9 + {idx};

local CODE = {{ #add <-> {v0}, #sub <-> {v1}, #mul <-> {v2}, #div <-> {v3} }};

main() -> int {{
  f = CODE[#add] + CODE[#mul];
  r = match CODE.inv[{v1}] {{ #add -> 10, #sub -> 20, #mul -> 30, #div -> 40 }};
  d = CODE.inv.inv[#div];
  c1 = if CODE.contains(#sub) then 1 else 0;
  c2 = if CODE.inv.contains({v2}) then 1 else 0;
  c3 = if CODE.inv.contains(99999) then 1 else 0;
  ufcs = Boxed(v: {wv}).inv;
  f + r + d + c1 + c2 + c3 + ufcs + CODE.len + CODE.inv.len + CODE.keys.len + CODE.values.len
}}
"#
    )
}

fn gen_bimap_dynamic_loop_inv(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(6, 18);
    let stride = rng.range_i64(3, 7);
    format!(
        r#"dyn_bimap_acc(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  v0 = i * {stride} + 1;
  v1 = i * {stride} + 2;
  v2 = i * {stride} + 3;
  bm = {{ #k0 <-> v0, #k1 <-> v1, #k2 <-> v2 }};
  probe_a = if i mod 2 == 0 {{ v0 }} else {{ v1 }};
  probe_b = if i mod 3 == 0 {{ v2 }} else {{ v2 + 500 }};
  hit = match bm.inv[probe_a] {{ #k0 -> 1, #k1 -> 2, #k2 -> 3, #notFound -> 0 }};
  miss = match bm.inv[probe_b] {{ #k0 -> 1, #k1 -> 2, #k2 -> 3, #notFound -> 9 }};
  fwd = bm.inv.inv[#k2] else #notFound -> 0;
  acc' = acc + hit + miss + fwd + bm.inv.len;
}}.acc;

main() -> int = dyn_bimap_acc({n}) + {idx};
"#
    )
}

fn gen_bimap_union_none_boxing(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(10, 40);
    let b = a + 6;
    let c = b + 6;
    let flag = if idx % 2 == 0 { "true" } else { "false" };
    format!(
        r#"maybe_bm(ok: bool) -> ((#p | #q | #r) <-> ({a} | {b} | {c})) | #none =
  if ok then {{ #p <-> {a}, #q <-> {b}, #r <-> {c} }} else #none;

eval_bm(ok: bool) -> int = match maybe_bm(ok) {{
  #none -> 41 + {idx},
  bm -> {{
    v = bm[#q];
    back = bm.inv[{c}];
    dbl = bm.inv.inv[back];
    v + dbl + bm.len + bm.inv.len
  }},
}};

main() -> int = eval_bm({flag}) + eval_bm(!{flag}) + eval_bm({flag});
"#
    )
}

fn gen_bimap_chained_involution_and_fn(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(5, 25);
    let v1 = v0 + 4;
    let v2 = v1 + 4;
    format!(
        r#"make_const_bm() -> (#x | #y | #z) <-> ({v0} | {v1} | {v2}) = {{
  #x <-> {v0},
  #y <-> {v1},
  #z <-> {v2}
}};

as_map_get(m: Map(#x | #y | #z, {v0} | {v1} | {v2})) -> {v0} | {v1} | {v2} | #notFound = m[#y];

main() -> int {{
  bm = make_const_bm();
  m1 = bm.inv;
  m2 = bm.inv.inv;
  m3 = bm.inv.inv.inv;
  k = match m3[{v2}] {{ #x -> 10, #y -> 20, #z -> 30 }};
  v = m2[#x];
  mv = as_map_get(bm) else #notFound -> 0;
  has_v = if ({v1} in m1) && (#z in m2) then 1 else 0;
  k + v + mv + has_v + m1.len + m3.len + {idx}
}}
"#
    )
}

fn gen_bimap_string_and_tuple_values(rng: &mut SeedRng, idx: usize) -> String {
    let w0 = rng.ascii_word(4);
    let w1 = format!("{w0}_1");
    let w2 = format!("{w0}_2");
    let a = rng.range_i64(1, 20);
    let b = a + 5;
    format!(
        r#"local STR_BM = {{ "{w0}" <-> 10, "{w1}" <-> 20, "{w2}" <-> 30 }};
local TUP_BM = {{ #u <-> ({a}, 1), #v <-> ({b}, 2) }};

main() -> (int, Utf8String, bool, int) {{
  s_val = STR_BM["{w1}"] else #notFound -> -1;
  s_miss = STR_BM["nope"] else #notFound -> -7;
  k_back = STR_BM.inv[30] else #notFound -> "none";
  t_hit = TUP_BM[#v];
  t_back = TUP_BM.inv[({a}, 1)];
  ok = (t_back == #u) && (t_hit == ({b}, 2));
  (s_val + s_miss + {idx}, k_back, ok, STR_BM.inv.len + TUP_BM.len)
}}
"#
    )
}

fn gen_bimap_put_double_eviction(rng: &mut SeedRng, idx: usize) -> String {
    let base = rng.range_i64(10, 80);
    let (k0, k1, k2, k3) = (base, base + 1, base + 2, base + 3);
    let (v0, v1, v2, v3) = (base * 3 + 1, base * 3 + 2, base * 3 + 3, base * 3 + 4);
    format!(
        r#"bimap_put(
  fwd: Map(int, int),
  rev: Map(int, int),
  k: int,
  v: int
) -> (Map(int, int), Map(int, int)) {{
  rev1 = match fwd[k] {{
    #notFound -> rev,
    old_v -> rev.remove(old_v)
  }};
  fwd1 = match rev1[v] {{
    #notFound -> fwd,
    old_k -> fwd.remove(old_k)
  }};
  (fwd1.set(k, v), rev1.set(v, k))
}}

main() -> (int, int, bool, int) {{
  f0 = {{ {k0} -> {v0}, {k1} -> {v1}, {k2} -> {v2} }};
  r0 = {{ {v0} -> {k0}, {v1} -> {k1}, {v2} -> {k2} }};
  (f1, r1) = bimap_put(f0, r0, {k0}, {v1});
  (f2, r2) = bimap_put(f1, r1, {k3}, {v3});
  (f3, r3) = bimap_put(f2, r2, {k2}, {v3});
  evicted = !({k1} in f3) && !({v0} in r3) && !({k3} in f3) && !({v2} in r3);
  rt_ok = (r3[f3[{k0}] else #notFound -> 0] else #notFound -> -1) == {k0}
    && (r3[f3[{k2}] else #notFound -> 0] else #notFound -> -1) == {k2};
  (f3.len, r3.len, evicted && rt_ok, {idx})
}}
"#
    )
}

fn gen_bimap_loop_collision_overwrites(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(10, 24);
    let m_mod = rng.range_i64(4, 7);
    format!(
        r#"bimap_put(
  fwd: Map(int, int),
  rev: Map(int, int),
  k: int,
  v: int
) -> (Map(int, int), Map(int, int)) {{
  rev1 = match fwd[k] {{ #notFound -> rev, old_v -> rev.remove(old_v) }};
  fwd1 = match rev1[v] {{ #notFound -> fwd, old_k -> fwd.remove(old_k) }};
  (fwd1.set(k, v), rev1.set(v, k))
}}

main() -> (int, int, bool) {{
  st = loop i {{
    initial .f: Map(int, int) = Map();
    initial .r: Map(int, int) = Map();
    while i < {n};
    k = i mod {m_mod};
    v = ((i * 3 + {idx}) mod {m_mod}) + 100;
    (f2, r2) = bimap_put(f, r, k, v);
    f' = f2;
    r' = r2;
  }};
  inv_check = st.f.inverse else #collision -> Map();
  same_len = (st.f.len == st.r.len) && (inv_check.len == st.r.len);
  (st.f.len, st.r.len, same_len)
}}
"#
    )
}

fn gen_bimap_aliased_snapshot_overwrite(rng: &mut SeedRng, idx: usize) -> String {
    let base = rng.range_i64(5, 40);
    format!(
        r#"bimap_put(
  fwd: Map(int, int),
  rev: Map(int, int),
  k: int,
  v: int
) -> (Map(int, int), Map(int, int)) {{
  rev1 = match fwd[k] {{ #notFound -> rev, old_v -> rev.remove(old_v) }};
  fwd1 = match rev1[v] {{ #notFound -> fwd, old_k -> fwd.remove(old_k) }};
  (fwd1.set(k, v), rev1.set(v, k))
}}

main() -> (int, int, int, bool) {{
  f0 = Map((1, {base} + 10), (2, {base} + 20), (3, {base} + 30), (4, {base} + 40));
  r0 = f0.inverse else #collision -> Map();
  (f1, r1) = bimap_put(f0, r0, 1, {base} + 20);
  (f2, r2) = bimap_put(f1, r1, 4, {base} + 30);
  orig_ok = f0[2] == ({base} + 20)
    && (r0[{base} + 10] else #notFound -> -1) == 1;
  upd_ok = !(2 in f2) && !(3 in f2)
    && (r2[{base} + 20] else #notFound -> -1) == 1
    && (r2[{base} + 30] else #notFound -> -1) == 4;
  (f0.len, f2.len, r2.len + {idx}, orig_ok && upd_ok)
}}
"#
    )
}

fn gen_bimap_dynamic_inverse_collision(rng: &mut SeedRng, idx: usize) -> String {
    let base = rng.range_i64(20, 90);
    let w = rng.ascii_word(4);
    let dup_target = if idx % 2 == 0 { base } else { base + 5 };
    format!(
        r#"main() -> (int, int, bool, bool) {{
  bij = Map(("{w}_a", {base}), ("{w}_b", {base} + 5), ("{w}_c", {base} + 10));
  inv_ok = bij.inverse else #collision -> Map();
  back = inv_ok[{base} + 5] else #notFound -> "miss";
  col = bij.set("{w}_d", {dup_target});
  hit_col = match col.inverse {{
    #collision -> true,
    _ -> false
  }};
  fixed = col.set("{w}_d", {base} + 15);
  inv_fixed = fixed.inverse else #collision -> Map();
  (inv_ok.len, inv_fixed.len, back == "{w}_b", hit_col)
}}
"#
    )
}
