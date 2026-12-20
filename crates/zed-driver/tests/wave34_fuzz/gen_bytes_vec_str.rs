//! Wave 34 Categories 1 & 2 (40 deterministic adversarial Zed programs):
//! - Cat 1 (20 programs): Unique (`RC == 1`) vs shared/aliased (`RC >= 2`) `Bytes`,
//!   `Vec(int)`, `String`, and `Record` mutations across loops & helper calls.
//! - Cat 2 (20 programs): Counted-loop peeling edge cases (`0`-iter, negative-iter,
//!   `1`-iter, `2`/`3`/`4`/`5`-iter unroll boundaries, and multi-iter) mutating
//!   unique and shared `Bytes`/`Vec`/`String`/`Record` carriers.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit, fmt_int_arr};

/// Category 1: 20 programs stressing unique vs shared `Bytes`/`Vec`/`String`/`Record`
/// mutations with CoW isolation checks and `else #outOfBounds` recovery.
pub fn generate_unique_vs_shared_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w34_cat1_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat1_bytes_unique_shared(rng, idx),
            1 => gen_cat1_vec_unique_shared(rng, idx),
            2 => gen_cat1_string_unique_shared(rng, idx),
            _ => gen_cat1_record_mixed_shared(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat1_unique_vs_shared_bytes_vec_str",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat1_bytes_unique_shared(rng: &mut SeedRng, variant: usize) -> String {
    let init_bytes = rng.byte_vec_range(2, 6);
    let n = rng.range_i64(2, 10);
    let step = rng.range_i64(3, 19);
    let slice_lo = rng.range_i64(0, 2);
    let slice_hi = slice_lo + rng.range_i64(1, 4);
    let b_lit = fmt_bytes_lit(&init_bytes);
    let keep_alias = variant % 2 == 1;
    let alias_check = if keep_alias {
        "  orig_b = orig.get(0) else #outOfBounds -> 0;\n  orig_len = orig.len();\n"
    } else {
        "  orig_b = 0;\n  orig_len = 0;\n"
    };
    let pass_expr = if keep_alias { "orig" } else { &b_lit };
    format!(
        r#"mutate_bytes(n: int, b0: Bytes) -> Bytes = loop i {{
  initial .b = b0;
  while i < n;
  v = (i * {step} + 41) mod 251;
  b' = if i mod 3 == 0 {{ b.concat(Bytes(v)) }} else {{ b ++ Bytes(v, (v + 7) mod 251) }};
}}.b;

main() -> int {{
  orig = {b_lit};
  res = mutate_bytes({n}, {pass_expr});
  sub = res.slice({slice_lo}, {slice_hi});
  g0 = res.get(0) else #outOfBounds -> 0;
  glast = res.get(res.len() - 1) else #outOfBounds -> 0;
  goob = res.get(res.len() + 2) else #outOfBounds -> 13;
  gs = sub.get(0) else #outOfBounds -> 5;
{alias_check}  g0 + glast + goob + gs + res.len() * 17 + sub.len() * 3 + orig_b + orig_len
}}
"#
    )
}

fn gen_cat1_vec_unique_shared(rng: &mut SeedRng, variant: usize) -> String {
    let init_len = rng.range_usize(3, 8);
    let vals = rng.int_vec(init_len, -30, 50);
    let arr_lit = fmt_int_arr(&vals);
    let n = rng.range_i64(3, 12);
    let mul = rng.range_i64(2, 9);
    let keep_alias = variant % 2 == 0;
    let alias_tail = if keep_alias {
        "  a0 = base[0] else #outOfBounds -> 0;\n  a1 = base[base.len - 1] else #outOfBounds -> 0;\n  sum_u + a0 * 5 + a1 * 7 + base.len\n"
    } else {
        "  sum_u\n"
    };
    format!(
        r#"mutate_vec(n: int, xs0: [int]) -> [int] = loop i {{
  initial .xs = xs0;
  while i < n;
  idx = (i * 3) mod (xs.len + 2) - 1;
  xs1: [int] = xs.set(idx, i * {mul} + 11) else #outOfBounds -> xs;
  xs' = if i mod 4 == 0 {{ xs1.push(i + 1) }} else {{ xs1 }};
}}.xs;

sum_vec(xs: [int]) -> int = loop i {{
  initial .acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * (i + 1);
}}.acc;

main() -> int {{
  base = {arr_lit};
  upd = mutate_vec({n}, base);
  sum_u = sum_vec(upd) + upd.len * 13;
{alias_tail}}}
"#
    )
}

fn gen_cat1_string_unique_shared(rng: &mut SeedRng, variant: usize) -> String {
    let base_word = rng.ascii_word_range(3, 7);
    let frag_a = rng.ascii_word_range(1, 3);
    let frag_b = rng.ascii_word_range(1, 3);
    let n = rng.range_i64(2, 9);
    let keep_alias = variant % 2 == 1;
    let alias_expr = if keep_alias {
        "  (orig.byte_at(0) else #outOfBounds -> 0) + orig.byte_len() * 11"
    } else {
        "  0"
    };
    format!(
        r#"grow_str(n: int, s0: String) -> String = loop i {{
  initial .s = s0;
  while i < n;
  s' = if i mod 2 == 0 {{ s ++ "{frag_a}" }} else {{ s ++ "{frag_b}" }};
}}.s;

main() -> int {{
  orig = "{base_word}";
  out = grow_str({n}, orig);
  sl = out.slice(1, out.len());
  b0 = out.byte_at(0) else #outOfBounds -> 0;
  boob = out.byte_at(out.byte_len() + 3) else #outOfBounds -> 29;
  c0 = sl.char_at(0) else #outOfBounds -> "";
  bs = out.bytes();
  gb = bs.get(bs.len() - 1) else #outOfBounds -> 0;
  alias_v = {alias_expr};
  b0 + boob + gb + c0.byte_len() * 19 + out.len() * 7 + sl.len() * 3 + alias_v
}}
"#
    )
}

fn gen_cat1_record_mixed_shared(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(3, 6, -15, 35);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 4));
    let w = rng.ascii_word_range(2, 5);
    let n = rng.range_i64(3, 10);
    let keep_alias = variant % 2 == 0;
    let alias_tail = if keep_alias {
        "  orig_v = (st0.xs[0] else #outOfBounds -> 0) + st0.buf.len() + st0.tag.len();\n  score + orig_v\n"
    } else {
        "  score\n"
    };
    format!(
        r#"step_rec(n: int, s0: {{ xs: [int], buf: Bytes, tag: String, acc: int }}) -> {{ xs: [int], buf: Bytes, tag: String, acc: int }} = loop i {{
  initial .st = s0;
  while i < n;
  idx = i mod (st.xs.len + 1);
  xs1: [int] = st.xs.set(idx, st.acc + i * 5) else #outOfBounds -> st.xs;
  b1 = st.buf ++ Bytes((i * 11 + 65) mod 251);
  t1 = if i mod 3 == 0 {{ st.tag ++ "x" }} else {{ st.tag }};
  cur = xs1[0] else #outOfBounds -> 0;
  st' = st with {{ xs = xs1, buf = b1, tag = t1, acc = st.acc + cur + b1.len() }};
}}.st;

main() -> int {{
  st0 = {{ xs: {arr_lit}, buf: {b_lit}, tag: "{w}", acc: 1 }};
  st1 = step_rec({n}, st0);
  h0 = st1.xs[0] else #outOfBounds -> 0;
  hb = st1.buf.get(st1.buf.len() - 1) else #outOfBounds -> 0;
  hs = st1.tag.byte_at(0) else #outOfBounds -> 0;
  score = st1.acc + h0 * 3 + hb + hs + st1.xs.len * 5 + st1.buf.len() * 7 + st1.tag.len() * 11;
{alias_tail}}}
"#
    )
}

/// Category 2: 20 programs stressing counted-loop peeling edge cases:
/// `0`-iter, negative-iter, `1`-iter, `2`/`3`/`4`/`5`-iter unroll boundaries,
/// and multi-iter loops over unique and shared `Bytes`/`Vec`/`String`/`Record`.
pub fn generate_counted_loop_peel_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    const TRIP_COUNTS: [i64; 20] = [
        0, -1, 1, 2, 3, 4, 5, 0, 1, 4, 7, 8, -3, 1, 2, 4, 9, 12, 16, 21,
    ];
    let mut out = Vec::with_capacity(20);
    for (idx, &trips) in TRIP_COUNTS.iter().enumerate() {
        let tag = format!("w34_cat2_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat2_peel_vec_and_bytes(rng, trips, idx % 2 == 1),
            1 => gen_cat2_peel_record_cow(rng, trips, idx % 2 == 0),
            2 => gen_cat2_peel_string_and_bytes(rng, trips, idx % 2 == 1),
            _ => gen_cat2_peel_two_phase(rng, trips),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat2_counted_loop_peeling_0_1_multi",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat2_peel_vec_and_bytes(rng: &mut SeedRng, trips: i64, keep_alias: bool) -> String {
    let vals = rng.int_vec_range(2, 6, -20, 40);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(1, 4));
    let mult = rng.range_i64(2, 11);
    let alias_sum = if keep_alias {
        "  (v0[0] else #outOfBounds -> 0) + b0.len() * 3"
    } else {
        "  0"
    };
    format!(
        r#"peel_vb(n: int, xs0: [int], b0: Bytes) -> {{ xs: [int], b: Bytes, hits: int }} = loop i {{
  initial .xs = xs0;
  initial .b = b0;
  initial .hits = 0;
  while i < n;
  idx = i mod (xs.len + 1);
  xs' = xs.set(idx, i * {mult} + 3) else #outOfBounds -> xs.push(i);
  b' = b ++ Bytes((i * 13 + 50) mod 251);
  hits' = hits + (b'.get(i) else #outOfBounds -> 1);
}};

main() -> int {{
  v0 = {arr_lit};
  b0 = {b_lit};
  r = peel_vb({trips}, v0, b0);
  x0 = r.xs[0] else #outOfBounds -> 0;
  xl = r.xs[r.xs.len - 1] else #outOfBounds -> 0;
  bl = r.b.get(r.b.len() - 1) else #outOfBounds -> 0;
  al = {alias_sum};
  r.hits + x0 * 5 + xl * 7 + bl + r.xs.len * 13 + r.b.len() * 17 + al
}}
"#
    )
}

fn gen_cat2_peel_record_cow(rng: &mut SeedRng, trips: i64, keep_alias: bool) -> String {
    let vals = rng.int_vec_range(3, 7, -10, 30);
    let arr_lit = fmt_int_arr(&vals);
    let delta = rng.range_i64(1, 9);
    let alias_part = if keep_alias {
        "  (seed.xs[0] else #outOfBounds -> 0) + seed.sum"
    } else {
        "  0"
    };
    format!(
        r#"peel_rec(n: int, r0: {{ xs: [int], sum: int, tag: String }}) -> {{ xs: [int], sum: int, tag: String }} = loop i {{
  initial .st = r0;
  while i < n;
  pos = (i * 2) mod (st.xs.len + 1) - 1;
  xs1: [int] = st.xs.set(pos, st.sum + {delta}) else #outOfBounds -> st.xs;
  v = xs1[i mod (xs1.len + 1)] else #outOfBounds -> 0;
  st' = st with {{ xs = xs1, sum = st.sum + v + i, tag = if i == 0 {{ st.tag ++ "0" }} else {{ st.tag }} }};
}}.st;

main() -> int {{
  seed = {{ xs: {arr_lit}, sum: 7, tag: "p" }};
  fin = peel_rec({trips}, seed);
  al = {alias_part};
  fin.sum + (fin.xs[0] else #outOfBounds -> 0) * 3 + fin.tag.byte_len() * 19 + al
}}
"#
    )
}

fn gen_cat2_peel_string_and_bytes(rng: &mut SeedRng, trips: i64, keep_alias: bool) -> String {
    let w0 = rng.ascii_word_range(1, 4);
    let tok = rng.ascii_word_range(1, 2);
    let alias_part = if keep_alias { "s0.byte_len() * 7" } else { "0" };
    format!(
        r#"peel_sb(n: int, s0: String) -> {{ s: String, b: Bytes }} = loop i {{
  initial .s = s0;
  initial .b = s0.bytes();
  while i < n;
  s' = s ++ "{tok}";
  b' = b ++ Bytes((65 + i) mod 122);
}};

main() -> int {{
  s0 = "{w0}";
  res = peel_sb({trips}, s0);
  c0 = res.s.byte_at(0) else #outOfBounds -> 0;
  cl = res.s.byte_at(res.s.byte_len() - 1) else #outOfBounds -> 0;
  b0 = res.b.get(0) else #outOfBounds -> 0;
  bl = res.b.get(res.b.len() - 1) else #outOfBounds -> 0;
  c0 + cl + b0 + bl + res.s.len() * 11 + res.b.len() * 13 + {alias_part}
}}
"#
    )
}

fn gen_cat2_peel_two_phase(rng: &mut SeedRng, trips: i64) -> String {
    let vals = rng.int_vec_range(2, 5, 1, 25);
    let arr_lit = fmt_int_arr(&vals);
    let second_trips = if trips <= 0 { 1 } else { trips - 1 };
    format!(
        r#"phase_a(n: int, xs0: [int]) -> [int] = loop i {{
  initial .xs = xs0;
  while i < n;
  xs' = xs.push(i * 3 + 2);
}}.xs;

phase_b(n: int, xs0: [int]) -> [int] = loop i {{
  initial .xs = xs0;
  while i < n;
  idx = i mod (xs.len + 2);
  xs' = xs.set(idx, (xs[idx] else #outOfBounds -> 0) + i + 1) else #outOfBounds -> xs;
}}.xs;

main() -> int {{
  a = phase_a({trips}, {arr_lit});
  b = phase_b({second_trips}, a);
  (b[0] else #outOfBounds -> 0) + (b[b.len - 1] else #outOfBounds -> 0) * 5 + b.len * 17
}}
"#
    )
}
