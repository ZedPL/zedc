//! Family 3 (`vmap_batch_lift`): 2D and 3D loop nests with affine `Add`, `Sub`,
//! and `Shl` indices alongside non-affine `BitXor` indices, mixed `ElseHandle`
//! bounds fallbacks, and both zero-alloc reductions and `RC=1` flat updates.

use super::{FuzzCase, Rng};

/// Generates `count` adversarial `vmap_batch_lift` programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = match idx % 4 {
                0 => gen_2d_affine_sub_add_shl(&mut sub),
                1 => gen_3d_affine_shl_sub_f64(&mut sub),
                2 => gen_2d_non_affine_bitxor(&mut sub),
                _ => gen_3d_mixed_affine_and_bitxor_update(&mut sub),
            };
            FuzzCase {
                seed,
                family: "vmap_batch_lift_affine_xor",
                name: format!("w21_vmap_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_2d_affine_sub_add_shl(rng: &mut Rng) -> String {
    let shift = rng.i64_range(2, 4);
    let cols = 1i64 << shift;
    let rows = rng.i64_range(4, 10);
    let bias = rng.i64_range(0, 3);
    let salt = rng.i64_range(1, 13);
    format!(
        r#"
main() -> int {{
  rows = {rows};
  cols = {cols};
  xs = loop k {{
    initial .a: [int] = [];
    while k < rows * cols;
    a' = a.push((k * 7 + {salt}) mod 29 - 5);
  }}.a;
  loop i {{
    initial .acc = 0;
    while i < rows;
    row_s = loop j {{
      initial .s = 0;
      while j < cols;
      // Affine Shl + Add index
      idx_shl = shl(i, {shift}) + j;
      // Affine Sub reverse-row and reverse-col index
      idx_sub = (rows - 1 - i) * cols + (cols - 1 - j) - {bias};
      v1 = xs[idx_shl] else #outOfBounds -> 3;
      v2 = xs[idx_sub] else #outOfBounds -> -2;
      s' = s + v1 * 2 - v2;
    }}.s;
    acc' = acc + row_s;
  }}.acc
}}
"#
    )
}

fn gen_3d_affine_shl_sub_f64(rng: &mut Rng) -> String {
    let batches = rng.i64_range(3, 6);
    let s1 = 3i64; // 8 elements per batch
    let s2 = 2i64; // 4 elements per row (2 rows of 4)
    let m = 2i64;
    let k = 4i64;
    let salt = rng.i64_range(1, 11);
    format!(
        r#"
main() -> int {{
  batches = {batches};
  m = {m};
  k = {k};
  total_len = batches * m * k;
  buf = loop idx {{
    initial .a: [f64] = [];
    while idx < total_len;
    a' = a.push(f64((idx * 5 + {salt}) mod 23) * 0.25);
  }}.a;
  res = loop b {{
    initial .tot = 0.0;
    while b < batches;
    b_sum = loop i {{
      initial .rs = 0.0;
      while i < m;
      dot = loop p {{
        initial .d = 0.0;
        while p < k;
        // 3D affine Shl + Add
        idx_fwd = shl(b, {s1}) + shl(i, {s2}) + p;
        // 3D affine Sub
        idx_rev = shl(batches - 1 - b, {s1}) + shl(m - 1 - i, {s2}) + (k - 1 - p);
        av = buf[idx_fwd] else #outOfBounds -> 0.5;
        bv = buf[idx_rev] else #outOfBounds -> 1.0;
        d' = d + av * bv;
      }}.d;
      rs' = rs + dot;
    }}.rs;
    tot' = tot + b_sum;
  }}.tot;
  trunc(res * 16.0)
}}
"#
    )
}

fn gen_2d_non_affine_bitxor(rng: &mut Rng) -> String {
    let rows = rng.i64_range(4, 9);
    let cols = rng.i64_range(4, 9);
    let mask = rng.i64_range(1, 7);
    let salt = rng.i64_range(2, 15);
    format!(
        r#"
main() -> int {{
  rows = {rows};
  cols = {cols};
  n = rows * cols;
  xs = loop k {{
    initial .a: [int] = [];
    while k < n;
    a' = a.push((k * 11 + {salt}) mod 31);
  }}.a;
  loop i {{
    initial .acc = 0;
    while i < rows;
    row_v = loop j {{
      initial .s = 0;
      while j < cols;
      // Non-affine BitXor indices MUST NOT be mis-lifted as affine strides.
      x_idx = (bitXor(i, j) + shl(bitXor(i, {mask}), 1)) mod n;
      y_idx = bitXor(i * cols + j, {mask});
      vx = xs[x_idx] else #outOfBounds -> -5;
      vy = xs[y_idx] else #outOfBounds -> 7;
      s' = s + vx + vy * 3;
    }}.s;
    acc' = acc + row_v;
  }}.acc
}}
"#
    )
}

fn gen_3d_mixed_affine_and_bitxor_update(rng: &mut Rng) -> String {
    let batches = rng.i64_range(2, 5);
    let rows = 4i64;
    let cols = 4i64;
    let mask = rng.i64_range(1, 5);
    let salt = rng.i64_range(1, 9);
    format!(
        r#"
main() -> int {{
  batches = {batches};
  n = batches * 16;
  arr0 = loop k {{
    initial .a: [int] = [];
    while k < n;
    a' = a.push((k + {salt}) mod 19);
  }}.a;
  out = loop b {{
    initial .a = arr0;
    initial .acc = 0;
    while b < batches;
    step = loop i {{
      initial .a2 = a;
      initial .s2 = 0;
      while i < {rows};
      inner = loop j {{
        initial .a3 = a2;
        initial .s3 = 0;
        while j < {cols};
        idx_aff = shl(b, 4) + shl(i, 2) + j;
        idx_xor = shl(b, 4) + bitXor(shl(i, 2) + j, {mask});
        v_aff = a3[idx_aff] else #outOfBounds -> 0;
        v_xor = a3[idx_xor] else #outOfBounds -> 1;
        nv = (v_aff + v_xor + b - i) mod 97;
        a3' = a3.set(idx_aff, nv) else #outOfBounds -> a3;
        s3' = s3 + nv;
      }};
      a2' = inner.a3;
      s2' = s2 + inner.s3;
    }};
    a' = step.a2;
    acc' = acc + step.s2;
  }};
  out.acc + (out.a[n - 1] else #outOfBounds -> 0)
}}
"#
    )
}
