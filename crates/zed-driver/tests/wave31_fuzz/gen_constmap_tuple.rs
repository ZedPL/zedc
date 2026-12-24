//! Categories 3 & 4 (40 programs):
//! - Cat 3 (20): Auto-total singleton constant maps (`{ #a -> 1, ... }`, contiguous int
//!   ranges, affine int maps, `Utf8String` literal maps, 0-arg const-map helpers) and
//!   mixed total + wider-key `#notFound` fallback paths.
//! - Cat 4 (20): Nested record-key & tuple-key constant and dynamic maps exercising
//!   tuple-key dynamic lowering bailout (`ConstMapTupleKeySound`), nested tuples,
//!   records-of-maps, and `.where` filtering.

use super::prng::{FuzzProgram, SeedRng};

/// Category 3 (20 programs): Auto-total singleton constant maps + wider-key `#notFound`.
pub fn generate_auto_total_constmap_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_total_atom_map_loop(rng, idx),
            1 => gen_total_contiguous_and_affine_int_map(rng, idx),
            2 => gen_total_string_and_wider_fallback(rng, idx),
            3 => gen_total_zero_arg_helper_and_param_trace(rng, idx),
            _ => gen_mixed_total_and_wider_union_map(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c3_constmap_{idx:02}"),
            category: "cat3_auto_total_const_maps",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 4 (20 programs): Nested record/tuple-key constant & dynamic maps.
pub fn generate_nested_record_tuple_key_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_const_tuple_key_dynamic_lookup(rng, idx),
            1 => gen_nested_tuple_of_tuple_key_map(rng, idx),
            2 => gen_record_value_and_tuple_key_pipeline(rng, idx),
            _ => gen_mixed_scalar_and_tuple_key_loop(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w31_c4_tuple_rec_{idx:02}"),
            category: "cat4_nested_record_tuple_keys",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_total_atom_map_loop(rng: &mut SeedRng, idx: usize) -> String {
    let c0 = rng.range_i64(1, 30);
    let c1 = rng.range_i64(31, 60);
    let c2 = rng.range_i64(61, 90);
    let c3 = rng.range_i64(91, 120);
    let n = rng.range_usize(10, 26);
    format!(
        r#"local WEIGHT = {{
  #add -> {c0},
  #sub -> {c1},
  #mul -> {c2},
  #xor -> {c3},
}};

type Op = #add | #sub | #mul | #xor;

pick_op(i: int) -> Op = match i mod 4 {{
  0 -> #add,
  1 -> #sub,
  2 -> #mul,
  _ -> #xor,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = WEIGHT[#add] + WEIGHT[#xor] + {idx};
    while i < {n};
    op = pick_op(i);
    acc' = acc + WEIGHT[op];
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn gen_total_contiguous_and_affine_int_map(rng: &mut SeedRng, idx: usize) -> String {
    let base = rng.range_i64(10, 50);
    let v0 = rng.range_i64(5, 25);
    let v1 = rng.range_i64(26, 55);
    let v2 = rng.range_i64(56, 85);
    let v3 = rng.range_i64(86, 115);
    let n = rng.range_usize(12, 24);
    format!(
        r#"local AFFINE = {{
  0 -> {base},
  1 -> {base} + 1,
  2 -> {base} + 2,
  3 -> {base} + 3,
}};

local NON_AFFINE = {{
  -1 -> {v0},
  0 -> {v1},
  1 -> {v2},
  2 -> {v3},
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = {idx};
    while i < {n};
    k_aff = i mod 4;
    k_na = (i mod 4) - 1;
    hit = if (k_aff in AFFINE) && !((k_aff + 9) in AFFINE) then 1 else 0;
    v_na = NON_AFFINE[k_na];
    acc' = acc + AFFINE[k_aff] + v_na + hit;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn gen_total_string_and_wider_fallback(rng: &mut SeedRng, idx: usize) -> String {
    let a = rng.range_i64(1, 25);
    let b = rng.range_i64(26, 50);
    let c = rng.range_i64(51, 75);
    let miss = rng.range_i64(-15, -1);
    let rand_key = rng.ascii_word(5);
    format!(
        r#"local VERB = {{
  "GET" -> {a},
  "POST" -> {b},
  "PUT" -> {c},
}};

main() -> (int, bool) {{
  h0 = VERB["GET"];
  h1 = VERB["POST"];
  h2 = VERB["PUT"];
  m0 = VERB["{rand_key}"] else #notFound -> ({miss});
  m1 = VERB["PATCH"] else #notFound -> 13;
  ok = ("GET" in VERB) && ("{rand_key}" not in VERB);
  (h0 + h1 + h2 + m0 + m1 + {idx}, ok)
}}
"#
    )
}

fn gen_total_zero_arg_helper_and_param_trace(rng: &mut SeedRng, idx: usize) -> String {
    let a0 = rng.range_i64(2, 18);
    let a1 = rng.range_i64(19, 36);
    let a2 = rng.range_i64(37, 54);
    let n = rng.range_usize(8, 20);
    format!(
        r#"type Tier = #low | #mid | #high;

tier_table() -> Map(Tier, int) = {{
  #low -> {a0},
  #mid -> {a1},
  #high -> {a2},
}};

pick_tier(i: int) -> Tier = match i mod 3 {{
  0 -> #low,
  1 -> #mid,
  _ -> #high,
}};

main() -> int {{
  tbl = tier_table();
  loop {{
    initial i = 0;
    initial .acc = {idx};
    while i < {n};
    t = pick_tier(i);
    acc' = acc + (tbl[t] else #notFound -> 0);
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn gen_mixed_total_and_wider_union_map(rng: &mut SeedRng, idx: usize) -> String {
    let fb = rng.range_i64(3, 19);
    let n = rng.range_usize(10, 22);
    format!(
        r#"local REG = {{
  #r0 -> 11,
  #r1 -> 22,
  #r2 -> 33,
}};

type CoreReg = #r0 | #r1 | #r2;
type WideReg = CoreReg | #sp | #lr;

pick_core(i: int) -> CoreReg = match i mod 3 {{
  0 -> #r0,
  1 -> #r1,
  _ -> #r2,
}};

pick_wide(i: int) -> WideReg = match i mod 5 {{
  0 -> #r0,
  1 -> #r1,
  2 -> #r2,
  3 -> #sp,
  _ -> #lr,
}};

main() -> int {{
  loop {{
    initial i = 0;
    initial .acc = {idx};
    while i < {n};
    t_v = REG[pick_core(i)];
    w_v = REG[pick_wide(i)] else #notFound -> {fb};
    acc' = acc + t_v + w_v;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn gen_const_tuple_key_dynamic_lookup(rng: &mut SeedRng, idx: usize) -> String {
    let v0 = rng.range_i64(10, 40);
    let v1 = rng.range_i64(41, 80);
    let v2 = rng.range_i64(81, 120);
    let v3 = rng.range_i64(121, 160);
    let n = rng.range_usize(10, 22);
    format!(
        r#"local TUP_LUT = {{
  (0, #a) -> {v0},
  (1, #a) -> {v1},
  (0, #b) -> {v2},
  (1, #b) -> {v3},
}};

main() -> (int, bool) {{
  static_sum = TUP_LUT[(0, #a)] + TUP_LUT[(1, #b)];
  dyn_sum = loop i {{
    initial .acc = 0;
    while i < {n};
    tag = if (i mod 2) == 0 then #a else #b;
    k = (i mod 3, tag);
    v = TUP_LUT[k] else #notFound -> -5;
    acc' = acc + v;
  }}.acc;
  ok = ((1, #a) in TUP_LUT) && ((2, #a) not in TUP_LUT);
  (static_sum + dyn_sum + {idx}, ok)
}}
"#
    )
}

fn gen_nested_tuple_of_tuple_key_map(rng: &mut SeedRng, idx: usize) -> String {
    let w = rng.ascii_word(3);
    let a = rng.range_i64(1, 30);
    let b = a + 17;
    let c = b + 19;
    format!(
        r#"main() -> (int, bool, int) {{
  m = {{
    ((1, true), "{w}_x") -> {a},
    ((1, false), "{w}_y") -> {b},
    ((2, true), "{w}_z") -> {c},
  }};
  m2 = m.set(((2, false), "{w}_w"), {c} + 7);
  h0 = m2[((1, true), "{w}_x")];
  h1 = m2[((2, false), "{w}_w")];
  miss = m2[((9, true), "{w}_x")] else #notFound -> -3;
  ok = (((1, false), "{w}_y") in m2) && (((2, false), "{w}_w") not in m);
  (h0 + h1 + miss + {idx}, ok, m.len + m2.len)
}}
"#
    )
}

fn gen_record_value_and_tuple_key_pipeline(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(8, 18);
    let scale = rng.range_i64(2, 6);
    format!(
        r#"type Entry = {{ score: int, tag: #lo | #hi }};

main() -> (int, int) {{
  st = loop i {{
    initial .m: Map((int, int), Entry) = Map();
    while i < {n};
    k = (i mod 4, i div 4);
    tag = if (i mod 2) == 0 then #lo else #hi;
    m' = m.set(k, {{ score: i * {scale} + {idx}, tag: tag }});
  }};
  total = loop i {{
    initial .acc = 0;
    while i < {n};
    k = (i mod 4, i div 4);
    s = match st.m[k] {{
      #notFound -> 0,
      e -> e.score + (match e.tag {{ #lo -> 1, #hi -> 2 }})
    }};
    acc' = acc + s;
  }}.acc;
  hi_vals = st.m.values.where(e -> e.score >= 10).len;
  (total, hi_vals + st.m.len)
}}
"#
    )
}

fn gen_mixed_scalar_and_tuple_key_loop(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(10, 20);
    let bias = rng.range_i64(3, 15);
    format!(
        r#"local SCALAR = {{ 0 -> 10, 1 -> 20, 2 -> 30 }};
local PAIRS = {{ (0, 0) -> 100, (0, 1) -> 200, (1, 0) -> 300, (1, 1) -> 400 }};

main() -> int {{
  dyn_p = loop i {{
    initial .m = PAIRS;
    while i < {n};
    k = (i mod 2, (i + 1) mod 2);
    prev = m[k];
    m' = m.set(k, prev + SCALAR[i mod 3] + {bias});
  }}.m;
  s0 = dyn_p[(0, 1)];
  s1 = dyn_p[(1, 0)];
  orig0 = PAIRS[(0, 1)];
  s0 + s1 + orig0 + dyn_p.len + {idx}
}}
"#
    )
}
