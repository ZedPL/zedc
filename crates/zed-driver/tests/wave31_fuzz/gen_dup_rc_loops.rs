//! Categories 5 & 6 (40 programs):
//! - Cat 5 (20): Duplicate-key last-write-wins overwrites in map literals, `Map(...)`
//!   constructors, duplicate tuple keys (`dedup_map_make_indexed`), chained `.set`
//!   overwrites on constant maps, and promotion-boundary overwrites.
//! - Cat 6 (20): Mixed `RC=1` unique-owner and `RC=2` aliased persistent map loops
//!   under `ZED_RT_ASSERT_UNIQUE=1` poisoned-heap verification (multi-snapshot CoW,
//!   record-of-map updates, heap-allocated string/tuple keys & values, BiMap + Map loops).

use super::prng::{FuzzProgram, SeedRng};

/// Category 5 (20 programs): Duplicate-key last-write-wins overwrites.
pub fn generate_dup_key_last_write_wins_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_dup_scalar_literal_and_inverse(rng, idx),
            1 => gen_dup_tuple_key_literal_and_lookup(rng, idx),
            2 => gen_chained_const_map_set_overwrites(rng, idx),
            _ => gen_loop_dup_overwrite_promotion_boundary(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c5_dup_lww_{idx:02}"),
            category: "cat5_dup_key_last_write_wins",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 6 (20 programs): Mixed `RC=1` / `RC=2` map loops under poisoned heap.
pub fn generate_mixed_rc1_rc2_map_loop_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_rc1_to_rc2_to_rc1_lifecycle(rng, idx),
            1 => gen_multi_snapshot_heap_keys_and_vals(rng, idx),
            2 => gen_record_of_map_rc1_vs_rc2_loop(rng, idx),
            _ => gen_interleaved_bimap_and_cow_map_loop(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c6_rc1_rc2_map_{idx:02}"),
            category: "cat6_mixed_rc1_rc2_map_loops",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_dup_scalar_literal_and_inverse(rng: &mut SeedRng, idx: usize) -> String {
    let a0 = rng.range_i64(1, 30);
    let a1 = a0 + 50;
    let b0 = a0 + 100;
    let w = rng.ascii_word(4);
    format!(
        r#"main() -> (int, int, int, bool) {{
  m_int = Map((1, {a0}), (2, {b0}), (1, {a1}));
  m_atom = Map((#a, 10), (#b, 20), (#a, 30), (#c, 40), (#b, 25));
  m_str = Map(("{w}", 1), ("other", 2), ("{w}", 9 + {idx}));
  // Overwritten value {a0} is gone; {a1} != {b0} so inverse must succeed without collision.
  inv_int = m_int.inverse else #collision -> Map();
  v_int = m_int[1];
  v_atom = m_atom[#a] + m_atom[#b] + m_atom[#c];
  v_str = m_str["{w}"];
  inv_ok = (inv_int[{a1}] else #notFound -> -1) == 1 && !({a0} in inv_int);
  (v_int + v_str, v_atom, m_int.len + m_atom.len + m_str.len, inv_ok)
}}
"#
    )
}

fn gen_dup_tuple_key_literal_and_lookup(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(10, 40);
    let v1 = v0 + 11;
    let v2 = v1 + 13;
    let v3 = v2 + 17;
    let n = rng.range_usize(6, 14);
    format!(
        r#"main() -> (int, int, int) {{
  dup_tup = Map(
    ((1, #a), {v0}),
    ((2, #b), {v1}),
    ((1, #a), {v2}),
    ((3, #c), {v3}),
    ((2, #b), {v1} + 5),
  );
  s_a = dup_tup[(1, #a)];
  s_b = dup_tup[(2, #b)];
  dyn_acc = loop i {{
    initial .acc = 0;
    while i < {n};
    k = match i mod 4 {{
      0 -> (1, #a),
      1 -> (2, #b),
      2 -> (3, #c),
      _ -> (4, #a),
    }};
    acc' = acc + (dup_tup[k] else #notFound -> 0);
  }}.acc;
  (s_a + s_b + {idx}, dyn_acc, dup_tup.len)
}}
"#
    )
}

fn gen_chained_const_map_set_overwrites(rng: &mut SeedRng, idx: usize) -> String {
    let x0 = rng.range_i64(5, 30);
    let x1 = x0 + 9;
    let x2 = x1 + 9;
    format!(
        r#"local BASE = {{ #k0 -> {x0}, #k1 -> {x1}, #k2 -> {x2} }};

main() -> (int, int, int, bool) {{
  m1 = BASE.set(#k0, {x0} + 100).set(#k1, {x1} + 200).set(#k0, {x0} + 300);
  m2 = m1.remove(#k2).set(#k2, {x2} + 400).set(#k2, {x2} + 500 + {idx});
  b0 = BASE[#k0];
  u0 = m2[#k0];
  u1 = m2[#k1];
  u2 = m2[#k2];
  ok = m1[#k0] == ({x0} + 300) && (b0 == {x0});
  (b0 + u0, u1 + u2, BASE.len + m1.len + m2.len, ok)
}}
"#
    )
}

fn gen_loop_dup_overwrite_promotion_boundary(rng: &mut SeedRng, idx: usize) -> String {
    let n = [16, 20, 34, 48][idx % 4];
    let keys = [12, 16, 17, 24][idx % 4];
    let step = rng.range_i64(3, 9);
    format!(
        r#"main() -> (int, int) {{
  m = loop i {{
    initial .acc: Map(int, int) = Map();
    while i < {n};
    k = (i * {step}) mod {keys};
    acc' = acc.set(k, i * 10 + {idx});
  }}.acc;
  m2 = loop i {{
    initial .acc = m;
    while i < {keys};
    acc' = if (i mod 3) == 0 then acc.remove(i) else acc.set(i, i * 100 + 1);
  }}.acc;
  sum = loop i {{
    initial .s = 0;
    while i < {keys};
    s' = s + (m2[i] else #notFound -> 0);
  }}.s;
  (sum, m.len + m2.len)
}}
"#
    )
}

fn gen_rc1_to_rc2_to_rc1_lifecycle(rng: &mut SeedRng, idx: usize) -> String {
    let pre = [14, 16, 17, 22][idx % 4];
    let loops = rng.range_usize(16, 36);
    format!(
        r#"main() -> (int, int, int) {{
  // Phase 1: RC=1 unique build.
  m1 = loop i {{
    initial .m: Map(int, int) = Map();
    while i < {pre};
    m' = m.set(i, i * 3 + 1);
  }}.m;
  // Phase 2: RC=2 aliased snapshot retained while mutating branch.
  snap = m1;
  m2 = loop i {{
    initial .m = m1;
    while i < {loops};
    k = i mod ({pre} + 4);
    m' = if (i mod 5) == 0 then m.remove(k) else m.set(k, i * 7 + {idx});
  }}.m;
  // Phase 3: Read snap then continue unique RC=1 updates on m2.
  snap_sum = (snap[0] else #notFound -> -1) + (snap[{pre} - 1] else #notFound -> -1) + snap.len;
  m3 = loop i {{
    initial .m = m2;
    while i < 12;
    m' = m.set(i, (m[i] else #notFound -> 0) + 1);
  }}.m;
  s3 = (m3[0] else #notFound -> -1) + (m3[5] else #notFound -> -1);
  (snap_sum, s3, m3.len)
}}
"#
    )
}

fn gen_multi_snapshot_heap_keys_and_vals(rng: &mut SeedRng, idx: usize) -> String {
    let w = rng.ascii_word(4);
    let n = rng.range_usize(10, 20);
    format!(
        r#"main() -> (int, int, bool) {{
  base = Map(
    ("{w}_0", (1, "{w}_v0")),
    ("{w}_1", (2, "{w}_v1")),
    ("{w}_2", (3, "{w}_v2")),
    ("{w}_3", (4, "{w}_v3"))
  );
  s1 = base.set("{w}_1", (20 + {idx}, "{w}_new1"));
  s2 = s1.remove("{w}_2").set("{w}_4", (40, "{w}_v4"));
  s3 = loop i {{
    initial .m = s2;
    while i < {n};
    k = if (i mod 2) == 0 then "{w}_0" else "{w}_4";
    m' = m.set(k, (i * 5 + {idx}, "{w}_loop"));
  }}.m;
  (b1, _) = base["{w}_1"];
  (u1, _) = s1["{w}_1"];
  (u0, _) = s3["{w}_0"] else #notFound -> (-1, "");
  ok = ("{w}_2" in base) && ("{w}_2" not in s2) && ("{w}_4" in s3);
  (b1 + u1, u0 + base.len + s1.len + s2.len + s3.len, ok)
}}
"#
    )
}

fn gen_record_of_map_rc1_vs_rc2_loop(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(14, 28);
    let mod_k = rng.range_i64(6, 12);
    format!(
        r#"type State = {{ m: Map(int, int), hits: int }};

step_state(n: int, st: State) -> State =
  if n <= 0 {{
    st
  }} else {{
    k = n mod {mod_k};
    prev = st.m[k] else #notFound -> 0;
    next_m = if (n mod 4) == 0 {{ st.m.remove(k) }} else {{ st.m.set(k, prev + n + {idx}) }};
    step_state(n - 1, st with {{ m = next_m, hits = st.hits + 1 }})
  }};

main() -> (int, int, int) {{
  init_st = {{ m: Map((0, 10), (1, 20), (2, 30)), hits: 0 }};
  // RC=1 path.
  r1 = step_state({n}, init_st);
  // RC=2 aliased path: keep orig_m alive across step_state.
  orig_m = Map((0, 10), (1, 20), (2, 30));
  r2 = step_state({n}, {{ m: orig_m, hits: 0 }});
  s1 = (r1.m[1] else #notFound -> 0) + r1.hits;
  s2 = (r2.m[1] else #notFound -> 0) + orig_m[1];
  (s1, s2, r1.m.len + r2.m.len + orig_m.len)
}}
"#
    )
}

fn gen_interleaved_bimap_and_cow_map_loop(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(12, 24);
    let base = rng.range_i64(10, 40);
    format!(
        r#"local TAG_BM = {{ #t0 <-> {base}, #t1 <-> {base} + 1, #t2 <-> {base} + 2, #t3 <-> {base} + 3 }};

main() -> (int, int, int) {{
  snap = loop i {{
    initial .m: Map((int, #t0 | #t1 | #t2 | #t3), int) = Map();
    while i < 8;
    code = {base} + (i mod 4);
    tag = TAG_BM.inv[code];
    m' = m.set((i mod 3, tag), TAG_BM[tag] + i);
  }}.m;
  upd = loop i {{
    initial .m = snap;
    while i < {n};
    code = {base} + (i mod 4);
    tag = TAG_BM.inv[code];
    k = (i mod 3, tag);
    prev = m[k] else #notFound -> 0;
    m' = if (i mod 5) == 0 then m.remove(k) else m.set(k, prev + TAG_BM.inv.inv[tag] + {idx});
  }}.m;
  v_snap = snap[(0, #t0)] else #notFound -> 0;
  v_upd = upd[(0, #t0)] else #notFound -> 0;
  (v_snap + v_upd, snap.len, upd.len)
}}
"#
    )
}
