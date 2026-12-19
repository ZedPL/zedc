#![forbid(unsafe_code)]

//! Family B (`24` deterministic seeded programs):
//! `IsAnyAtom` (`is #_`) and `AtomIs` (`is #tag` / `== #tag` / `match`) checks on
//! constant maps, `BiMap.inv`, and non-bijective `#collision` maps.

use std::error::Error;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_and_poison_free, assert_deep_elf_audit,
};

fn gen_const_map_is_any_atom(rng: &mut SeededRng, idx: usize) -> String {
    let v0 = rng.gen_i64_range(1, 100);
    let v1 = rng.gen_i64_range(101, 200);
    let v2 = rng.gen_i64_range(201, 300);
    let probe = match idx % 4 {
        0 => v0,
        1 => v1,
        2 => v2,
        _ => 9999,
    };
    format!(
        r#"
local CONST_M = {{
  #x -> {v0},
  #y -> {v1},
  #z -> {v2}
}};

local CONST_BM: (#x | #y | #z) <-> ({v0} | {v1} | {v2}) = {{
  #x <-> {v0},
  #y <-> {v1},
  #z <-> {v2}
}};

local check_any_atom(v: int | #notFound | #collision) -> bool = v is #_;
local check_is_not_found(v: int | #notFound | #collision) -> bool = v is #notFound;

main() -> (int, bool, bool, bool) {{
  rev = CONST_BM.inv[{probe}];
  is_atom_rev = rev is #_;
  is_nf_rev = rev is #notFound;
  dyn_m = Map((1, {v0}), (2, {v1}));
  hit = dyn_m[1];
  miss = dyn_m[99];
  ok_atoms = !check_any_atom(hit) && check_any_atom(miss) && check_is_not_found(miss);
  val = CONST_M[#x] + CONST_M[#y] + CONST_M[#z];
  (val, is_atom_rev, is_nf_rev, ok_atoms)
}}
"#
    )
}

fn gen_non_bijective_collision_is_atom(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(10, 60);
    let v0 = base;
    let v1 = base + 7;
    let v2 = base + 14;
    let dup = if idx.is_multiple_of(2) { v0 } else { v1 };
    format!(
        r#"
local check_inv_any_atom(m: Map(int, int) | #collision) -> bool = m is #_;
local check_inv_collision(m: Map(int, int) | #collision) -> bool = m is #collision;

main() -> (bool, bool, bool, bool, int) {{
  bij = Map((1, {v0}), (2, {v1}), (3, {v2}));
  col = Map((1, {v0}), (2, {v1}), (3, {dup}));
  r_bij = bij.inverse;
  r_col = col.inverse;
  a_bij = check_inv_any_atom(r_bij);
  c_bij = check_inv_collision(r_bij);
  a_col = check_inv_any_atom(r_col);
  c_col = check_inv_collision(r_col);
  m_ok = bij.inverse else #collision -> Map();
  m_fb = col.inverse else #collision -> Map((77, 77));
  got = (m_ok[{v1}] else #notFound -> -1) + (m_fb[77] else #notFound -> -1);
  (a_bij, c_bij, a_col, c_col, got)
}}
"#
    )
}

fn gen_const_map_non_bijective_inverse(rng: &mut SeededRng, idx: usize) -> String {
    let a = rng.gen_i64_range(10, 40);
    let b = a + 10;
    let c = if idx.is_multiple_of(2) { a } else { a + 20 };
    format!(
        r#"
local is_any(x: Map(int, #p | #q | #r) | #collision) -> bool = x is #_;
local is_col(x: Map(int, #p | #q | #r) | #collision) -> bool = x is #collision;

main() -> (bool, bool, int) {{
  m = {{ #p -> {a}, #q -> {b}, #r -> {c} }};
  inv_raw = m.inverse;
  got_any = is_any(inv_raw);
  got_col = is_col(inv_raw);
  inv_m = m.inverse else #collision -> Map();
  v = match inv_m[{b}] {{
    #q -> 10,
    #notFound -> -5,
    _ -> 1
  }};
  (got_any, got_col, v + m[#p] + m[#q] + m[#r])
}}
"#
    )
}

fn gen_theta_atom_collision_mix(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(5, 30);
    let iters = 8 + (idx % 4) * 3;
    format!(
        r#"
local BM: (#u0 | #u1 | #u2) <-> ({b0} | {b1} | {b2}) = {{
  #u0 <-> {b0},
  #u1 <-> {b1},
  #u2 <-> {b2}
}};

local classify_atom(x: #u0 | #u1 | #u2 | #notFound) -> int {{
  if !(x is #_) {{
    -100
  }} else if x is #notFound {{
    0
  }} else if x is #u0 {{
    1
  }} else if x is #u1 {{
    2
  }} else {{
    3
  }}
}}

main() -> (int, int) {{
  st = loop i {{
    initial .sum = 0;
    initial .cols = 0;
    while i < {iters};
    q = if (i mod 4) == 0 {{ {b0} }}
      else if (i mod 4) == 1 {{ {b1} }}
      else if (i mod 4) == 2 {{ {b2} }}
      else {{ {b2} + 50 }};
    c = classify_atom(BM.inv[q]);
    m = if (i mod 2) == 0 {{
      Map((1, 10), (2, 10))
    }} else {{
      Map((1, 10), (2, 20))
    }};
    inv = m.inverse;
    hit_c = if inv is #collision {{ 1 }} else {{ 0 }};
    sum' = sum + c;
    cols' = cols + hit_c;
  }};
  (st.sum, st.cols)
}}
"#,
        b0 = base,
        b1 = base + 5,
        b2 = base + 10
    )
}

pub fn run_family_b() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5742_4154_4F4D_0002);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let src = match i % 4 {
            0 => gen_const_map_is_any_atom(&mut rng, i),
            1 => gen_non_bijective_collision_is_atom(&mut rng, i),
            2 => gen_const_map_non_bijective_inverse(&mut rng, i),
            _ => gen_theta_atom_collision_mix(&mut rng, i),
        };
        let tag = format!("w42_b_atom_collision_{i:02}");
        let rep = assert_4way_and_poison_free(&tag, &src)?;
        if i.is_multiple_of(6) {
            let elf = assert_deep_elf_audit(&tag, &src, &rep.kernel_canonical)?;
            summary.record(elf);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    Ok(summary)
}
