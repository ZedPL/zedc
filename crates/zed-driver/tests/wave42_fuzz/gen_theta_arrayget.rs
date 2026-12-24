#![forbid(unsafe_code)]

//! Family C (`24` deterministic seeded programs):
//! Counted `Theta` loops (`loop i { initial ...; while i < n; ... }`) with `ArrayGet`
//! inside `else #outOfBounds -> ...` handlers, including nested OOB recovery,
//! negative/upper-bound probes, `ArraySet` + `ArrayGet` interplay, and `BiMap.inv`.

use std::error::Error;

use super::harness::{
    FamilySummary, SeededRng, assert_4way_and_poison_free, assert_deep_elf_audit,
};

fn gen_theta_arrayget_nested_oob(rng: &mut SeededRng, idx: usize) -> String {
    let a0 = rng.gen_i64_range(1, 50);
    let a1 = rng.gen_i64_range(1, 50);
    let a2 = rng.gen_i64_range(1, 50);
    let b0 = rng.gen_i64_range(51, 100);
    let b1 = rng.gen_i64_range(51, 100);
    let n = 10 + (idx % 5) * 3;
    format!(
        r#"
main() -> (int, int) {{
  primary = [{a0}, {a1}, {a2}];
  backup = [{b0}, {b1}];
  st = loop i {{
    initial .acc = 0;
    initial .oob_hits = 0;
    while i < {n};
    probe = if (i mod 4) == 0 {{ -1 }} else {{ i mod 5 }};
    v = primary[probe] else #outOfBounds -> (
      backup[i mod 3] else #outOfBounds -> (i * 2 + 1)
    );
    is_oob = (primary[probe] else #outOfBounds -> -999) == -999;
    acc' = acc + v;
    oob_hits' = oob_hits + (if is_oob {{ 1 }} else {{ 0 }});
  }};
  (st.acc, st.oob_hits)
}}
"#
    )
}

fn gen_theta_arrayget_in_else_with_bimap(rng: &mut SeededRng, idx: usize) -> String {
    let base = rng.gen_i64_range(10, 60) * 10;
    let v0 = base + 1;
    let v1 = base + 2;
    let v2 = base + 3;
    let n = 12 + (idx % 4) * 4;
    format!(
        r#"
local IDX_MAP: (#i0 | #i1 | #i2) <-> ({v0} | {v1} | {v2}) = {{
  #i0 <-> {v0},
  #i1 <-> {v1},
  #i2 <-> {v2}
}};

main() -> (int, int) {{
  xs = [10, 20, 30, 40];
  fb = [7, 14, 21];
  st = loop i {{
    initial .sum = 0;
    initial .fb_sum = 0;
    while i < {n};
    raw_idx = (i * 3) mod 7 - 1;
    val = xs[raw_idx] else #outOfBounds -> {{
      key = if (i mod 3) == 0 {{ {v0} }} else if (i mod 3) == 1 {{ {v1} }} else {{ {v2} + 9 }};
      tag = IDX_MAP.inv[key] else #outOfBounds -> #i2;
      fb_i = match tag {{
        #i0 -> 0,
        #i1 -> 1,
        #i2 -> 3
      }};
      fb[fb_i] else #outOfBounds -> 0
    }};
    extra = fb[raw_idx] else #outOfBounds -> xs[0];
    sum' = sum + val;
    fb_sum' = fb_sum + extra;
  }};
  (st.sum, st.fb_sum)
}}
"#
    )
}

fn gen_theta_array_mutate_and_oob_read(rng: &mut SeededRng, idx: usize) -> String {
    let seed_v = rng.gen_i64_range(3, 30);
    let n = 10 + (idx % 6) * 2;
    format!(
        r#"
main() -> (int, int) {{
  st = loop i {{
    initial .arr: [int] = [{seed_v}, {seed_v} + 1, {seed_v} + 2, {seed_v} + 3];
    initial .acc = 0;
    while i < {n};
    slot = if (i mod 3) == 0 {{ i + 5 }} else {{ i mod 4 }};
    cur = arr[slot] else #outOfBounds -> (arr[i mod 4] else #outOfBounds -> 0);
    next_arr = arr.set(i mod 4, cur + 1) else #outOfBounds -> arr;
    arr' = next_arr;
    acc' = acc + cur;
  }};
  tail = st.arr[3] else #outOfBounds -> -1;
  (st.acc, tail)
}}
"#
    )
}

fn gen_theta_nested_loop_arrayget_else(rng: &mut SeededRng, idx: usize) -> String {
    let k0 = rng.gen_i64_range(2, 20);
    let k1 = rng.gen_i64_range(21, 40);
    let outer_n = 4 + (idx % 4);
    let inner_n = 5 + (idx % 3);
    format!(
        r#"
main() -> (int, int) {{
  grid = [{k0}, {k1}, {k0} + {k1}];
  res = loop i {{
    initial .total = 0;
    initial .guard = 0;
    while i < {outer_n};
    inner = loop j {{
      initial .s = 0;
      while j < {inner_n};
      ix = i + j - 1;
      v = grid[ix] else #outOfBounds -> (
        if ix < 0 {{ grid[0] }} else {{ grid[2] }}
      );
      s' = s + v;
    }}.s;
    total' = total + inner;
    guard' = guard + (grid[i] else #outOfBounds -> 11);
  }};
  (res.total, res.guard)
}}
"#
    )
}

pub fn run_family_c() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0x5742_5448_4554_0003);
    let mut summary = FamilySummary::default();
    for i in 0..24 {
        let src = match i % 4 {
            0 => gen_theta_arrayget_nested_oob(&mut rng, i),
            1 => gen_theta_arrayget_in_else_with_bimap(&mut rng, i),
            2 => gen_theta_array_mutate_and_oob_read(&mut rng, i),
            _ => gen_theta_nested_loop_arrayget_else(&mut rng, i),
        };
        let tag = format!("w42_c_theta_arr_{i:02}");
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
