#![forbid(unsafe_code)]

//! Family D (`24` deterministic seeded programs):
//! `s with { field = ... }` RC=1 (unique in-place reuse) vs RC=2 (shared CoW clone)
//! update patterns, plus combined mega-interactions uniting `BiMap.inv`, `ElseHandle`,
//! `IsAnyAtom` / `#collision`, counted `Theta` `ArrayGet`, and `s with` RC=1/RC=2.

use std::error::Error;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_and_poison_free, assert_deep_elf_audit,
};

fn gen_struct_with_rc1_loop(rng: &mut SeededRng, idx: usize) -> String {
    let init_tag = rng.gen_i64_range(1, 40);
    let n = 8 + (idx % 5) * 3;
    format!(
        r#"
struct State {{ tag: int, count: int, xs: [int], name: Utf8String }}

main() -> (int, int, int) {{
  st = loop i {{
    initial .s: State = State(tag: {init_tag}, count: 0, xs: [1, 2, 3], name: "rc1_{idx}");
    while i < {n};
    slot = i mod 3;
    cur = s.xs[slot] else #outOfBounds -> 0;
    s1 = s with {{
      tag = s.tag + cur,
      count = s.count + 1,
      xs = s.xs.set(slot, cur + 2) else #outOfBounds -> s.xs
    }};
    s' = s1;
  }}.s;
  (st.tag, st.count, st.xs[0] else #outOfBounds -> -1)
}}
"#
    )
}

fn gen_struct_with_rc2_shared_cow(rng: &mut SeededRng, idx: usize) -> String {
    let a = rng.gen_i64_range(10, 80);
    let b = rng.gen_i64_range(10, 80);
    let n = 6 + (idx % 4) * 2;
    format!(
        r#"
struct Rec {{ x: int, y: int, buf: [int], label: Utf8String }}

main() -> (int, int, int, int) {{
  orig = Rec(x: {a}, y: {b}, buf: [10, 20, 30], label: "shared_{idx}");
  st = loop i {{
    initial .acc_orig = 0;
    initial .acc_mod = 0;
    while i < {n};
    // RC=2: `orig` stays live across `orig with {{ ... }}` and subsequent reads.
    forked = orig with {{
      x = orig.x + i + 1,
      buf = orig.buf.set(i mod 3, 99 + i)
    }};
    o0 = orig.buf[0];
    f0 = forked.buf[i mod 3];
    acc_orig' = acc_orig + orig.x + o0;
    acc_mod' = acc_mod + forked.x + f0;
  }};
  // Verify original struct remained completely untouched after all RC=2 CoW updates.
  orig_sum = orig.x + orig.y + orig.buf[0];
  (st.acc_orig, st.acc_mod, orig_sum, orig.buf.len)
}}
"#
    )
}

fn gen_struct_with_rc1_rc2_else_branch(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(5, 50);
    let mode = (idx as i64) % 3;
    format!(
        r#"
struct Node {{ id: int, val: int, items: [int] }}

local maybe_bump(n: Node, fail: bool) -> Node | #rejected {{
  if fail {{
    #rejected
  }} else {{
    n with {{ val = n.val + 7, items = n.items.push(n.val) }}
  }}
}}

main() -> (int, int, int) {{
  // Path 1: RC=2 shared baseline kept live across else handler.
  base_node = Node(id: 1, val: {base}, items: [1, 2]);
  live_upd = maybe_bump(base_node, {mode} == 0) else #rejected -> (
    base_node with {{ val = base_node.val + 100 }}
  );
  // Path 2: RC=1 unique node consumed by else handler.
  uniq_node = Node(id: 2, val: {base} + 3, items: [3, 4]);
  uniq_upd = maybe_bump(uniq_node, {mode} == 1) else #rejected -> (
    uniq_node with {{ val = uniq_node.val + 50 }}
  );
  (base_node.val + base_node.items.len, live_upd.val + live_upd.items.len, uniq_upd.val)
}}
"#
    )
}

fn gen_wave42_mega_interaction(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(10, 60) * 10;
    let v0 = base + 1;
    let v1 = base + 2;
    let v2 = base + 3;
    let n = 8 + (idx % 4) * 2;
    format!(
        r#"
struct Ctx {{ acc: int, misses: int, table: [int], tag: Utf8String }}

local OP: (#inc | #dec | #mul) <-> ({v0} | {v1} | {v2}) = {{
  #inc <-> {v0},
  #dec <-> {v1},
  #mul <-> {v2}
}};

main() -> (int, int, int, bool) {{
  anchor = Ctx(acc: 1, misses: 0, table: [5, 10, 15], tag: "anchor_{idx}");
  st = loop i {{
    initial .cur: Ctx = Ctx(acc: 0, misses: 0, table: [2, 4, 6], tag: "loop_{idx}");
    while i < {n};
    code = if (i mod 4) == 0 {{ {v0} }}
      else if (i mod 4) == 1 {{ {v1} }}
      else if (i mod 4) == 2 {{ {v2} }}
      else {{ {v2} + 88 }};
    raw_tag = OP.inv[code];
    is_miss = raw_tag is #outOfBounds;
    op = raw_tag else #outOfBounds -> #inc;
    elem = cur.table[i mod 5] else #outOfBounds -> (
      anchor.table[i mod 4] else #outOfBounds -> 1
    );
    delta = match op {{
      #inc -> elem + OP[#inc],
      #dec -> elem - 1,
      #mul -> elem * 2
    }};
    // RC=2 CoW snapshot on anchor + RC=1 update on cur.
    snap = anchor with {{ acc = anchor.acc + delta }};
    m_test = if (i mod 2) == 0 {{ Map((1, 7), (2, 7)) }} else {{ Map((1, 7), (2, 8)) }};
    col_bonus = if m_test.inverse is #collision {{ 1 }} else {{ 0 }};
    cur' = cur with {{
      acc = cur.acc + snap.acc + col_bonus,
      misses = cur.misses + (if is_miss {{ 1 }} else {{ 0 }}),
      table = cur.table.set(i mod 3, elem + 1) else #outOfBounds -> cur.table
    }};
  }}.cur;
  (st.acc, st.misses, anchor.acc + anchor.table[0], anchor.table.len == 3)
}}
"#
    )
}

pub fn run_family_d() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5742_5749_5448_0004);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let src = match i % 4 {
            0 => gen_struct_with_rc1_loop(&mut rng, i),
            1 => gen_struct_with_rc2_shared_cow(&mut rng, i),
            2 => gen_struct_with_rc1_rc2_else_branch(&mut rng, i),
            _ => gen_wave42_mega_interaction(&mut rng, i),
        };
        let tag = format!("w42_d_struct_rc_{i:02}");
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
