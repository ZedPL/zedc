//! Family 1 (`contify_scc`): 2-way, 3-way, and 4-way mutual-TCO recursion with
//! early `Return` inside nested `Gamma` (`if`/`else`) and `ElseHandle`
//! (`else #outOfBounds -> ...`, `else #divByZero -> ...`), carrying both scalar
//! accumulators and heap-allocated arrays/records under `ZED_RT_ASSERT_UNIQUE=1`.

use super::{FuzzCase, Rng};

/// Generates `count` adversarial `contify_scc` programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = match idx % 4 {
                0 => gen_two_way_nested_gamma_else(&mut sub),
                1 => gen_three_way_array_else_return(&mut sub),
                2 => gen_four_way_div_else_return(&mut sub),
                _ => gen_three_way_heap_record_scc(&mut sub),
            };
            FuzzCase {
                seed,
                family: "contify_scc_gamma_else",
                name: format!("w21_contify_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_two_way_nested_gamma_else(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 22);
    let stop_mod = rng.i64_range(3, 9);
    let div_off = rng.i64_range(0, 4);
    let salt = rng.i64_range(1, 17);
    format!(
        r#"
local step_a(xs: [int], idx: int, acc: int) -> int {{
  if idx >= xs.len {{
    acc + {salt}
  }} else {{
    v = xs[idx] else #outOfBounds -> -99;
    if v mod {stop_mod} == 0 {{
      q = (acc + v) div (idx - {div_off}) else #divByZero -> (acc * 2 + 7);
      if q < 0 {{ q - 3 }} else {{ step_b(xs, idx + 1, q + 1) }}
    }} else {{
      step_b(xs, idx + 1, acc + v)
    }}
  }}
}}

local step_b(xs: [int], idx: int, acc: int) -> int {{
  if idx >= xs.len {{
    acc * 3 - {salt}
  }} else {{
    cur = xs[idx + 1] else #outOfBounds -> 5;
    if cur == 5 {{
      acc + idx * 11
    }} else if (cur + idx) mod 2 == 0 {{
      step_a(xs, idx + 1, acc + cur)
    }} else {{
      step_b(xs, idx + 2, acc - cur + 2)
    }}
  }}
}}

main() -> int {{
  arr = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push((i * 5 + {salt}) mod 19 - 3);
  }}.a;
  step_a(arr, 0, {salt}) + step_b(arr, 0, 1)
}}
"#
    )
}

fn gen_three_way_array_else_return(rng: &mut Rng) -> String {
    let n = rng.i64_range(5, 20);
    let k1 = rng.i64_range(2, 11);
    let k2 = rng.i64_range(3, 13);
    let oob_bias = rng.i64_range(0, 3);
    format!(
        r#"
local s_scan(buf: [int], i: int, acc: int, mode: int) -> int {{
  if i < 0 || i >= buf.len {{
    acc + mode * 7
  }} else {{
    x = buf[i + {oob_bias}] else #outOfBounds -> -1;
    if x < 0 {{
      acc + i * 13 + mode
    }} else if (x mod 3) == 0 {{
      s_emit(buf, i + 1, acc + x, mode + 1)
    }} else {{
      s_skip(buf, i + 1, acc + x * 2, mode)
    }}
  }}
}}

local s_emit(buf: [int], i: int, acc: int, mode: int) -> int {{
  if i >= buf.len {{
    acc + {k1}
  }} else {{
    y = buf[i] else #outOfBounds -> 0;
    if y == 0 {{
      acc * 2 + {k2}
    }} else {{
      s_scan(buf, i + 1, acc + y + mode, mode)
    }}
  }}
}}

local s_skip(buf: [int], i: int, acc: int, mode: int) -> int {{
  if i >= buf.len {{
    acc - {k2}
  }} else {{
    z = buf[i] else #outOfBounds -> 0;
    if (z + i) mod 4 == 0 {{
      if mode > 2 {{ acc + z }} else {{ s_emit(buf, i + 1, acc + 1, mode + 1) }}
    }} else {{
      s_scan(buf, i + 1, acc + z, mode)
    }}
  }}
}}

main() -> int {{
  buf = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push((i * {k1} + {k2}) mod 17);
  }}.a;
  s_scan(buf, 0, 0, 1) + s_emit(buf, 0, 3, 0)
}}
"#
    )
}

fn gen_four_way_div_else_return(rng: &mut Rng) -> String {
    let limit = rng.i64_range(8, 24);
    let m = rng.i64_range(3, 8);
    let c = rng.i64_range(1, 9);
    format!(
        r#"
local f0(n: int, acc: int) -> int {{
  if n <= 0 {{
    acc + {c}
  }} else {{
    r = (acc + n) div (n mod {m}) else #divByZero -> (acc + 41);
    if r == acc + 41 {{
      r + n
    }} else {{
      f1(n - 1, r + 1)
    }}
  }}
}}

local f1(n: int, acc: int) -> int {{
  if n <= 0 {{
    acc * 2
  }} else if n mod 2 == 0 {{
    f2(n - 1, acc + n)
  }} else {{
    f3(n - 1, acc - n + 5)
  }}
}}

local f2(n: int, acc: int) -> int {{
  if n <= 0 {{
    acc - {c}
  }} else {{
    q = (acc * 3 + 1) div (n - 2) else #divByZero -> -7;
    if q == -7 {{
      acc + 100
    }} else {{
      f3(n - 1, q)
    }}
  }}
}}

local f3(n: int, acc: int) -> int {{
  if n <= 0 {{
    acc + 19
  }} else if acc mod 5 == 0 {{
    acc + n * 3
  }} else {{
    f0(n - 1, acc + 2)
  }}
}}

main() -> int {{
  f0({limit}, 5) + f1({limit}, 3)
}}
"#
    )
}

fn gen_three_way_heap_record_scc(rng: &mut Rng) -> String {
    let steps = rng.i64_range(5, 16);
    let seed_v = rng.i64_range(2, 15);
    format!(
        r#"
type Acc = {{ sum: int, tag: int, log: [int] }};

local r_alpha(n: int, st: Acc) -> Acc {{
  if n <= 0 {{
    st
  }} else {{
    v = st.log[st.log.len - 1] else #outOfBounds -> {seed_v};
    if v mod 7 == 0 {{
      res: Acc = {{ .sum = st.sum + v + 10; .tag = st.tag + 1; .log = st.log.push(v + 1); }};
      res
    }} else {{
      r_beta(n - 1, {{ .sum = st.sum + v; .tag = 2; .log = st.log.push(v + n); }})
    }}
  }}
}}

local r_beta(n: int, st: Acc) -> Acc {{
  if n <= 0 {{
    res: Acc = {{ .sum = st.sum + 3; .tag = st.tag; .log = st.log; }};
    res
  }} else {{
    d = (st.sum + n) div (n mod 4) else #divByZero -> -1;
    if d < 0 {{
      st
    }} else {{
      r_gamma(n - 1, {{ .sum = st.sum + d; .tag = 3; .log = st.log.push(d); }})
    }}
  }}
}}

local r_gamma(n: int, st: Acc) -> Acc {{
  if n <= 0 {{
    st
  }} else if n mod 2 == 0 {{
    r_alpha(n - 1, {{ .sum = st.sum + 1; .tag = 1; .log = st.log; }})
  }} else {{
    r_beta(n - 1, {{ .sum = st.sum + n; .tag = 2; .log = st.log.push(n); }})
  }}
}}

main() -> int {{
  init: Acc = {{ .sum = 1; .tag = 0; .log = [{seed_v}]; }};
  out = r_alpha({steps}, init);
  out.sum + out.tag * 17 + out.log.len * 31
}}
"#
    )
}
