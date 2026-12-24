//! Family 4 (`MayFailPure` + `BigInt` -> `ArrayPush`/`FlatI64` / `ssa_flat_push`):
//! pushes `#divByZero` failure atoms (both handled and union-typed `[int | #divByZero]`)
//! and 64+ bit `BigInt` overflow values into initially `FlatI64` arrays under both
//! unique (`RC=1`) and shared (`RC=2` CoW snapshot) growth with `ZED_RT_ASSERT_UNIQUE=1`.

use super::{FuzzCase, Rng};

/// Generates `count` adversarial `ssa_flat_push` / `MayFailPure` / `BigInt` programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = match idx % 4 {
                0 => gen_mayfail_union_array_push(&mut sub),
                1 => gen_bigint_overflow_flat_push(&mut sub),
                2 => gen_bigint_shared_cow_push(&mut sub),
                _ => gen_mixed_div_and_bigint_push(&mut sub),
            };
            FuzzCase {
                seed,
                family: "mayfail_bigint_flat_push",
                name: format!("w21_flatpush_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_mayfail_union_array_push(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 18);
    let zero_at = rng.i64_range(1, n - 1);
    let num_bias = rng.i64_range(10, 50);
    format!(
        r#"
main() -> int {{
  // Starts with small ints, then pushes a MayFailPure `#divByZero` atom into the array!
  xs = loop i {{
    initial .a: [int | #divByZero] = [1, 2, 3];
    while i < {n};
    v: int | #divByZero = (i * 17 + {num_bias}) div (i - {zero_at});
    a' = a.push(v);
  }}.a;
  loop j {{
    initial .acc = 0;
    while j < xs.len;
    elem = xs[j] else #outOfBounds -> 0;
    w = match elem {{
      #divByZero -> -77,
      k -> k,
    }};
    acc' = acc + w;
  }}.acc
}}
"#
    )
}

fn gen_bigint_overflow_flat_push(rng: &mut Rng) -> String {
    let n = rng.i64_range(8, 20);
    let step = rng.i64_range(2, 7);
    let trigger = rng.i64_range(2, n - 2);
    format!(
        r#"
main() -> int {{
  // Initially FlatI64 [int]; mid-loop pushes values exceeding 63-bit SmallInt -> BigInt!
  big_base = 4611686018427387900;
  xs = loop i {{
    initial .a: [int] = [10, 20];
    while i < {n};
    val = if i < {trigger} {{
      i * {step} + 1
    }} else {{
      big_base * 4 + i * 1000000000000 + {step}
    }};
    a' = a.push(val);
  }}.a;
  last = xs[xs.len - 1] else #outOfBounds -> 0;
  first = xs[0] else #outOfBounds -> 0;
  mid = xs[{trigger} + 2] else #outOfBounds -> 0;
  ((last - mid) mod 1000003) + first + xs.len
}}
"#
    )
}

fn gen_bigint_shared_cow_push(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 14);
    let k = rng.i64_range(3, 11);
    format!(
        r#"
main() -> int {{
  // Build FlatI64, snapshot (RC=2), then push BigInt overflow into one branch only.
  base = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push(i * {k} + 5);
  }}.a;
  snap = base;
  huge = shl(1, 62) * 8 + {k};
  grown = loop j {{
    initial .g = base;
    while j < 5;
    v = if j mod 2 == 0 {{ huge + j * 999999999999 }} else {{ j + 1 }};
    g' = g.push(v);
  }}.g;
  // Verify snapshot `snap` remained untouched while `grown` holds exact BigInt values.
  s_sum = loop i {{
    initial .s = 0;
    while i < snap.len;
    s' = s + (snap[i] else #outOfBounds -> 0);
  }}.s;
  g_last = grown[grown.len - 1] else #outOfBounds -> 0;
  s_sum + (g_last mod 999983) + grown.len * 13 + snap.len * 7
}}
"#
    )
}

fn gen_mixed_div_and_bigint_push(rng: &mut Rng) -> String {
    let n = rng.i64_range(7, 16);
    let mod_d = rng.i64_range(2, 5);
    let salt = rng.i64_range(1, 9);
    format!(
        r#"
main() -> int {{
  // Combines MayFailPure `div` (handled via ElseHandle) + BigInt doubling into ArrayPush.
  res = loop i {{
    initial .a: [int] = [];
    initial .p = 1000000000000;
    while i < {n};
    q = (p + i * {salt}) div (i mod {mod_d}) else #divByZero -> (p * 3 + 7);
    a' = a.push(q);
    p' = p * 2 + {salt};
  }};
  xs = res.a;
  loop j {{
    initial .acc = 0;
    while j < xs.len;
    v = xs[j] else #outOfBounds -> 0;
    acc' = (acc + (v mod 100003)) mod 1000000007;
  }}.acc + xs.len
}}
"#
    )
}
