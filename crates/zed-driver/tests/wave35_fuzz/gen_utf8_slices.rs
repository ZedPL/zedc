//! Generators for Wave 35 Category 1 (multi-byte UTF-8 codepoints, `SmallStr` vs
//! `Rope` boundary, `from_codepoint`, `char_at`/`byte_at` with `else #outOfBounds`)
//! and Category 2 (codepoint-indexed `.slice(lo, hi)` and chained `++` ropes).

use super::prng::{FuzzProgram, SeedRng, zed_raw_utf8_lit, zed_str_lit};

/// Cat 1 (20 programs): 1..=4-byte UTF-8 codepoints, `SmallStr`/`Rope` transitions,
/// `from_codepoint`, `char_at` & `byte_at` with in-bounds and `#outOfBounds` edges.
pub fn generate_codepoints_and_indexing_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_smallstr_vs_rope_indexing(rng, idx),
            1 => gen_from_codepoint_width_matrix(rng, idx),
            2 => gen_raw_utf8_oob_probe_loop(rng, idx),
            _ => gen_empty_and_boundary_index_program(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c1_p{idx:02}"),
            category: "cat1_multibyte_utf8_codepoints_and_indexing",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_smallstr_vs_rope_indexing(rng: &mut SeedRng, idx: usize) -> String {
    let short_s = rng.mixed_utf8_range(1, 3);
    let long_s = rng.all_widths_utf8_range(4, 12);
    let lit_a = if idx % 2 == 0 {
        zed_str_lit(&short_s)
    } else {
        zed_raw_utf8_lit(&short_s)
    };
    let lit_b = zed_str_lit(&long_s);
    let c_in = rng.range_i64(0, 3);
    let c_oob = (long_s.chars().count() as i64) + rng.range_i64(0, 5);
    let b_in = rng.range_i64(0, 6);
    let b_oob = (long_s.len() as i64) + rng.range_i64(0, 4);
    format!(
        r#"probe_idx(s: Utf8String, ci: int, bi: int) -> int = {{
  ch = s.char_at(ci) else #outOfBounds -> "";
  bn = s.byte_at(bi) else #outOfBounds -> -7;
  cn = s.char_at(-1) else #outOfBounds -> "Z";
  bo = s.byte_at(-2) else #outOfBounds -> -11;
  s.len * 1000 + s.byte_len * 100 + ch.byte_len * 17 + bn + cn.byte_len * 3 + bo
}};

main() -> int = {{
  a = {lit_a};
  b = {lit_b};
  ab = a ++ b;
  p1 = probe_idx(a, {c_in}, {b_in});
  p2 = probe_idx(b, {c_oob}, {b_oob});
  p3 = probe_idx(ab, a.len, a.byte_len);
  p1 + p2 * 3 + p3 * 5
}};
"#
    )
}

fn gen_from_codepoint_width_matrix(rng: &mut SeedRng, idx: usize) -> String {
    let c1 = rng.pick_utf8_char(1) as u32;
    let c2 = rng.pick_utf8_char(2) as u32;
    let c3 = rng.pick_utf8_char(3) as u32;
    let c4 = rng.pick_utf8_char(4) as u32;
    let extra = rng.range_usize(1, 3);
    let tail = zed_str_lit(&rng.mixed_utf8_string(extra));
    let neg_probe = -(idx as i64 + 1);
    format!(
        r#"main() -> int = {{
  s1 = from_codepoint({c1});
  s2 = from_codepoint({c2});
  s3 = from_codepoint({c3});
  s4 = from_codepoint({c4});
  full = s1 ++ s2 ++ s3 ++ s4 ++ {tail};
  ok_w = if s1.byte_len == 1 && s2.byte_len == 2 && s3.byte_len == 3 && s4.byte_len == 4 then 1 else 0;
  c0 = full.char_at(0) else #outOfBounds -> "";
  c3 = full.char_at(3) else #outOfBounds -> "";
  co = full.char_at(full.len) else #outOfBounds -> "OOB";
  cn = full.char_at({neg_probe}) else #outOfBounds -> "NEG";
  b0 = full.byte_at(0) else #outOfBounds -> -1;
  blast = full.byte_at(full.byte_len - 1) else #outOfBounds -> -2;
  boob = full.byte_at(full.byte_len) else #outOfBounds -> -3;
  ok_eq = if c0 == s1 && c3 == s4 && co == "OOB" && cn == "NEG" then 1 else 0;
  ok_w * 100000 + ok_eq * 10000 + full.len * 100 + full.byte_len + b0 + blast + boob
}};
"#
    )
}

fn gen_raw_utf8_oob_probe_loop(rng: &mut SeedRng, idx: usize) -> String {
    let s = rng.all_widths_utf8_range(5, 10);
    let lit = zed_raw_utf8_lit(&s);
    let steps = rng.range_i64(6, 16);
    let shift = (idx % 5) as i64 - 2;
    format!(
        r#"scan_bytes(s: Utf8String, i: int, lim: int, acc: int) -> int =
  if i >= lim {{
    acc
  }} else {{
    b = s.byte_at(i) else #outOfBounds -> 31;
    c = s.char_at(i) else #outOfBounds -> "";
    scan_bytes(s, i + 1, lim, acc + b * 7 + c.byte_len * 13)
  }};

main() -> int = {{
  s = {lit};
  scan_bytes(s, {shift}, {steps}, 0) + s.len * 11 + s.byte_len * 19
}};
"#
    )
}

fn gen_empty_and_boundary_index_program(rng: &mut SeedRng, _idx: usize) -> String {
    let single4 = zed_str_lit(&rng.pick_utf8_char(4).to_string());
    let mixed = zed_str_lit(&rng.all_widths_utf8_range(2, 6));
    format!(
        r#"main() -> int = {{
  empty = "";
  e_c = empty.char_at(0) else #outOfBounds -> "E";
  e_b = empty.byte_at(0) else #outOfBounds -> -9;
  one = {single4};
  o0 = one.char_at(0) else #outOfBounds -> "";
  o1 = one.char_at(1) else #outOfBounds -> "END";
  ob3 = one.byte_at(3) else #outOfBounds -> -1;
  ob4 = one.byte_at(4) else #outOfBounds -> -4;
  m = {mixed};
  mlast = m.char_at(m.len - 1) else #outOfBounds -> "";
  ok = if e_c == "E" && o0 == one && o1 == "END" && empty.len == 0 && empty.byte_len == 0 then 1 else 0;
  ok * 10000 + e_b + ob3 + ob4 + mlast.byte_len * 17 + m.byte_len
}};
"#
    )
}

/// Cat 2 (20 programs): Multi-byte `.slice(lo, hi)` over concatenated ropes,
/// clamped negative/inverted/oversized bounds, nested slices, and split-rejoin parity.
pub fn generate_slices_and_concat_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_slice_rejoin_identity(rng, idx),
            1 => gen_clamped_edge_slices(rng, idx),
            2 => gen_nested_rope_slices(rng, idx),
            _ => gen_recursive_concat_slice_fold(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c2_p{idx:02}"),
            category: "cat2_multibyte_slices_and_concat_ropes",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_slice_rejoin_identity(rng: &mut SeedRng, idx: usize) -> String {
    let p1 = zed_str_lit(&rng.all_widths_utf8_range(2, 6));
    let p2 = zed_raw_utf8_lit(&rng.all_widths_utf8_range(2, 6));
    let p3 = zed_str_lit(&rng.mixed_utf8_range(1, 5));
    let cut1 = rng.range_i64(1, 6);
    let cut2 = cut1 + rng.range_i64(1, 5) + (idx % 2) as i64;
    format!(
        r#"main() -> int = {{
  s = {p1} ++ {p2} ++ {p3};
  a = s.slice(0, {cut1});
  b = s.slice({cut1}, {cut2});
  c = s.slice({cut2}, s.len);
  rebuilt = a ++ b ++ c;
  ok = if rebuilt == s && rebuilt.byte_len == s.byte_len && rebuilt.len == s.len then 1 else 0;
  ch = b.char_at(0) else #outOfBounds -> "";
  bt = b.byte_at(b.byte_len - 1) else #outOfBounds -> -1;
  ok * 100000 + a.byte_len * 100 + b.byte_len * 10 + c.len + ch.byte_len + bt
}};
"#
    )
}

fn gen_clamped_edge_slices(rng: &mut SeedRng, _idx: usize) -> String {
    let s = zed_str_lit(&rng.all_widths_utf8_range(3, 8));
    let hi_over = rng.range_i64(25, 60);
    let neg_lo = -rng.range_i64(1, 8);
    let inv_lo = rng.range_i64(3, 6);
    let inv_hi = rng.range_i64(0, 2);
    format!(
        r#"main() -> int = {{
  s = {s};
  full_clamped = s.slice({neg_lo}, {hi_over});
  inv_empty = s.slice({inv_lo}, {inv_hi});
  eq_empty = s.slice(2, 2);
  past_empty = s.slice({hi_over}, {hi_over} + 5);
  small_sub = s.slice(1, 2);
  ok = if full_clamped == s && inv_empty == "" && eq_empty == "" && past_empty == "" then 1 else 0;
  c0 = small_sub.char_at(0) else #outOfBounds -> "";
  c1 = small_sub.char_at(1) else #outOfBounds -> "NONE";
  ok * 10000 + small_sub.byte_len * 100 + c0.byte_len * 10 + c1.len + s.byte_len
}};
"#
    )
}

fn gen_nested_rope_slices(rng: &mut SeedRng, _idx: usize) -> String {
    let a = zed_str_lit(&rng.all_widths_utf8_range(3, 7));
    let b = zed_str_lit(&rng.all_widths_utf8_range(3, 7));
    let l1 = rng.range_i64(1, 4);
    let r1 = l1 + rng.range_i64(5, 9);
    let l2 = rng.range_i64(1, 3);
    let r2 = l2 + rng.range_i64(1, 4);
    format!(
        r#"main() -> int = {{
  big = ({a} ++ {b}) ++ ({b} ++ {a});
  s1 = big.slice({l1}, {r1});
  s2 = s1.slice({l2}, {r2});
  direct = big.slice({l1} + {l2}, {l1} + {r2});
  ok = if s2 == direct && s2.byte_len == direct.byte_len then 1 else 0;
  b0 = s2.byte_at(0) else #outOfBounds -> -5;
  bo = s2.byte_at(s2.byte_len) else #outOfBounds -> -9;
  ok * 10000 + s1.len * 100 + s2.byte_len * 10 + b0 + bo
}};
"#
    )
}

fn gen_recursive_concat_slice_fold(rng: &mut SeedRng, _idx: usize) -> String {
    let chunk = zed_str_lit(&rng.all_widths_utf8_range(1, 3));
    let reps = rng.range_i64(4, 10);
    format!(
        r#"build_rope(k: int, unit: Utf8String, acc: Utf8String) -> Utf8String =
  if k <= 0 {{ acc }} else {{ build_rope(k - 1, unit, acc ++ unit) }};

window_sum(s: Utf8String, i: int, acc: int) -> int =
  if i >= s.len {{
    acc
  }} else {{
    w = s.slice(i, i + 3);
    b = w.byte_at(0) else #outOfBounds -> 0;
    window_sum(s, i + 2, acc + w.byte_len * 3 + b)
  }};

main() -> int = {{
  r = build_rope({reps}, {chunk}, "");
  window_sum(r, 0, 0) + r.len * 7 + r.byte_len
}};
"#
    )
}
