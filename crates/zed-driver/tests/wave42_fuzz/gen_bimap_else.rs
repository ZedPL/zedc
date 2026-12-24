#![forbid(unsafe_code)]

//! Family A (`24` deterministic seeded programs):
//! `BiMap` (`{ #a <-> 1, ... }`) `.inv[k]` and `.inv.inv[k]` inside nested `else`
//! handlers, `Gamma` (`if`/`else`) branches, `match` arms, and counted `Theta` loops.

use std::error::Error;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_and_poison_free, assert_deep_elf_audit,
};

fn gen_bimap_nested_else(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(10, 80) * 10;
    let v0 = base + 1;
    let v1 = base + 3;
    let v2 = base + 5;
    let v3 = base + 7;
    let miss0 = base + 99;
    let miss1 = base + 101;
    let probe = match idx % 4 {
        0 => v0,
        1 => v2,
        2 => miss0,
        _ => miss1,
    };
    format!(
        r#"
local CODE: (#a | #b | #c | #d) <-> ({v0} | {v1} | {v2} | {v3}) = {{
  #a <-> {v0},
  #b <-> {v1},
  #c <-> {v2},
  #d <-> {v3}
}};

local decode_tag(k: int) -> #a | #b | #c | #d | #notFound {{
  CODE.inv[k]
}}

local nested_recover(k0: int, k1: int, k2: int) -> int {{
  t = decode_tag(k0) else #notFound -> (
    decode_tag(k1) else #notFound -> (
      decode_tag(k2) else #notFound -> #d
    )
  );
  CODE.inv.inv[t]
}}

main() -> (int, int, bool) {{
  r0 = nested_recover({probe}, {miss0}, {v1});
  r1 = nested_recover({miss1}, {v3}, {v0});
  ok = (CODE.inv[r0] else #notFound -> #a) in CODE;
  (r0, r1, ok)
}}
"#
    )
}

fn gen_bimap_gamma_match(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(20, 90) * 10;
    let v0 = base + 2;
    let v1 = base + 4;
    let v2 = base + 6;
    let v3 = base + 8;
    let sel = (idx as i64) % 5;
    format!(
        r#"
local OP_MAP: (#add | #sub | #mul | #div) <-> ({v0} | {v1} | {v2} | {v3}) = {{
  #add <-> {v0},
  #sub <-> {v1},
  #mul <-> {v2},
  #div <-> {v3}
}};

local classify_gamma_match(x: int) -> (int, int) {{
  k = if (x mod 3) == 0 {{
    {v0}
  }} else if (x mod 3) == 1 {{
    if x > 2 {{ {v2} }} else {{ {v1} }}
  }} else {{
    {v3} + 77
  }};
  tag = OP_MAP.inv[k] else #notFound -> #sub;
  w = match tag {{
    #add -> OP_MAP.inv.inv[#add] + 1,
    #sub -> OP_MAP[#sub] + 2,
    #mul -> if OP_MAP.inv[{v2}] == #mul {{ OP_MAP[#mul] }} else {{ 0 }},
    #div -> OP_MAP[#div] + 4
  }};
  (w, OP_MAP[tag])
}}

main() -> (int, int, int) {{
  (a0, b0) = classify_gamma_match({sel});
  (a1, b1) = classify_gamma_match({sel} + 1);
  (a2, b2) = classify_gamma_match({sel} + 2);
  (a0 + a1 + a2, b0 + b1 + b2, OP_MAP.len)
}}
"#
    )
}

fn gen_bimap_theta_loop_else(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(5, 50) * 10;
    let v0 = base + 1;
    let v1 = base + 2;
    let v2 = base + 3;
    let v3 = base + 4;
    let iters = 8 + (idx % 6) * 4;
    format!(
        r#"
local TOK: (#t0 | #t1 | #t2 | #t3) <-> ({v0} | {v1} | {v2} | {v3}) = {{
  #t0 <-> {v0},
  #t1 <-> {v1},
  #t2 <-> {v2},
  #t3 <-> {v3}
}};

main() -> (int, int) {{
  st = loop i {{
    initial .acc = 0;
    initial .misses = 0;
    while i < {iters};
    q = if (i mod 5) == 0 {{ {v0} }}
      else if (i mod 5) == 1 {{ {v1} }}
      else if (i mod 5) == 2 {{ {v2} }}
      else if (i mod 5) == 3 {{ {v3} }}
      else {{ {v3} + 50 }};
    resolved = TOK.inv[q] else #outOfBounds -> #t0;
    is_miss = (TOK.inv[q] else #outOfBounds -> #miss) == #miss;
    bonus = match resolved {{
      #t0 -> 1,
      #t1 -> 2,
      #t2 -> 3,
      #t3 -> 4
    }};
    acc' = acc + TOK[resolved] + bonus;
    misses' = misses + (if is_miss {{ 1 }} else {{ 0 }});
  }};
  (st.acc, st.misses)
}}
"#
    )
}

fn gen_bimap_heap_else_gamma_theta(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(30, 120);
    let v0 = base;
    let v1 = base + 11;
    let v2 = base + 22;
    let v3 = base + 33;
    let n = 6 + (idx % 5) * 2;
    format!(
        r#"
struct Entry {{ tag_val: int, note: Utf8String, xs: [int] }}

local KIND: (#k0 | #k1 | #k2 | #k3) <-> ({v0} | {v1} | {v2} | {v3}) = {{
  #k0 <-> {v0},
  #k1 <-> {v1},
  #k2 <-> {v2},
  #k3 <-> {v3}
}};

local step_entry(e: Entry, code: int) -> Entry | #badCode {{
  t = KIND.inv[code] else #notFound -> #badCode;
  match t {{
    #badCode -> #badCode,
    #k0 -> Entry(tag_val: e.tag_val + KIND.inv.inv[#k0], note: e.note, xs: e.xs.push(KIND[#k0])),
    #k1 -> Entry(tag_val: e.tag_val + KIND.inv.inv[#k1], note: e.note, xs: e.xs.push(KIND[#k1])),
    #k2 -> Entry(tag_val: e.tag_val + KIND.inv.inv[#k2], note: e.note, xs: e.xs.push(KIND[#k2])),
    #k3 -> Entry(tag_val: e.tag_val + KIND.inv.inv[#k3], note: e.note, xs: e.xs.push(KIND[#k3]))
  }}
}}

main() -> (int, int) {{
  st = loop i {{
    initial .cur: Entry = Entry(tag_val: 0, note: "w42_{idx}", xs: [1]);
    while i < {n};
    code = if (i mod 4) == 0 {{ {v0} }}
      else if (i mod 4) == 1 {{ {v1} }}
      else if (i mod 4) == 2 {{ {v2} + 99 }}
      else {{ {v3} }};
    next = step_entry(cur, code) else #badCode -> (
      Entry(tag_val: cur.tag_val + 7, note: cur.note, xs: cur.xs)
    );
    cur' = next;
  }};
  (st.cur.tag_val, st.cur.xs.len)
}}
"#
    )
}

pub fn run_family_a() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5742_4249_4D41_0001);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let src = match i % 4 {
            0 => gen_bimap_nested_else(&mut rng, i),
            1 => gen_bimap_gamma_match(&mut rng, i),
            2 => gen_bimap_theta_loop_else(&mut rng, i),
            _ => gen_bimap_heap_else_gamma_theta(&mut rng, i),
        };
        let tag = format!("w42_a_bimap_else_{i:02}");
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
