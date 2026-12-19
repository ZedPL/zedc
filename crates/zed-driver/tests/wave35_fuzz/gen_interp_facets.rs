//! Generators for Wave 35 Category 3 (multi-byte and nested string interpolation
//! `${...}` with slices, `from_codepoint`, and `else #outOfBounds`) and Category 4
//! (`ReadFacet` views `::u8`, `::codepoints`, `::chars`, and `str_from_bytes` roundtrips
//! plus mid-codepoint `#badEncoding` byte-slice handling).

use super::prng::{FuzzProgram, SeedRng, zed_raw_utf8_lit, zed_str_lit};

/// Cat 3 (20 programs): Multi-byte string interpolation `${...}`, escaped `\${...}`,
/// nested interpolations, sliced holes, and recursive interpolated rope building.
pub fn generate_string_interp_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_basic_multibyte_interp(rng, idx),
            1 => gen_nested_and_escaped_interp(rng, idx),
            2 => gen_interp_with_oob_and_slices(rng, idx),
            _ => gen_recursive_interp_builder(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c3_p{idx:02}"),
            category: "cat3_string_interp_multibyte_and_nested",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_basic_multibyte_interp(rng: &mut SeedRng, idx: usize) -> String {
    let a = zed_str_lit(&rng.all_widths_utf8_range(1, 4));
    let b = zed_raw_utf8_lit(&rng.all_widths_utf8_range(1, 4));
    let sep_ch = rng.pick_utf8_char(3);
    let cp4 = rng.pick_utf8_char(4) as u32;
    let esc_sep = format!("\\u{{{:04X}}}", sep_ch as u32);
    let cut = (idx % 3 + 1) as i64;
    format!(
        r#"main() -> int = {{
  a = {a};
  b = {b};
  c4 = from_codepoint({cp4});
  msg = "{esc_sep}${{a}}:{esc_sep}${{b.slice(0, {cut})}}:${{c4}}";
  manual = "{esc_sep}" ++ a ++ ":{esc_sep}" ++ b.slice(0, {cut}) ++ ":" ++ c4;
  ok = if msg == manual && msg.byte_len == manual.byte_len && msg.len == manual.len then 1 else 0;
  b0 = msg.byte_at(0) else #outOfBounds -> -1;
  ch = msg.char_at(msg.len - 1) else #outOfBounds -> "";
  ok * 100000 + msg.len * 100 + msg.byte_len + b0 + ch.byte_len
}};
"#
    )
}

fn gen_nested_and_escaped_interp(rng: &mut SeedRng, _idx: usize) -> String {
    let x = zed_str_lit(&rng.all_widths_utf8_range(1, 3));
    let y = zed_str_lit(&rng.mixed_utf8_range(2, 5));
    let tag2 = format!("\\u{{{:04X}}}", rng.pick_utf8_char(2) as u32);
    let tag4 = format!("\\u{{{:04X}}}", rng.pick_utf8_char(4) as u32);
    format!(
        r#"wrap(u: Utf8String, v: Utf8String) -> Utf8String =
  "{tag2}\${{lit}}[${{"{tag4}${{u}}|${{v.slice(1, 4)}}"}}]{tag2}";

main() -> int = {{
  s = wrap({x}, {y});
  sub = s.slice(0, 6);
  c0 = s.char_at(0) else #outOfBounds -> "";
  co = s.char_at(s.len + 2) else #outOfBounds -> "OOB";
  b2 = s.byte_at(2) else #outOfBounds -> -1;
  s.len * 1000 + s.byte_len * 10 + sub.byte_len + c0.byte_len + co.len + b2
}};
"#
    )
}

fn gen_interp_with_oob_and_slices(rng: &mut SeedRng, _idx: usize) -> String {
    let s = zed_str_lit(&rng.all_widths_utf8_range(2, 6));
    let probe_in = rng.range_i64(0, 3);
    let probe_oob = rng.range_i64(20, 40);
    format!(
        r#"pick_or_star(s: Utf8String, i: int) -> Utf8String =
  s.char_at(i) else #outOfBounds -> "\u{{2605}}";

main() -> int = {{
  s = {s};
  h1 = pick_or_star(s, {probe_in});
  h2 = pick_or_star(s, {probe_oob});
  h3 = pick_or_star(s, -3);
  joined = "<${{h1}}|${{h2}}|${{h3}}|${{s.slice(1, 3)}}>";
  bs = joined::u8;
  cps = joined::codepoints;
  ok = if bs.len == joined.byte_len && cps.len == joined.len then 1 else 0;
  b_last = joined.byte_at(joined.byte_len - 1) else #outOfBounds -> -1;
  ok * 10000 + joined.len * 100 + joined.byte_len + b_last
}};
"#
    )
}

fn gen_recursive_interp_builder(rng: &mut SeedRng, _idx: usize) -> String {
    let seed = zed_str_lit(&rng.all_widths_utf8_range(1, 2));
    let step = zed_str_lit(&rng.mixed_utf8_range(1, 3));
    let rounds = rng.range_i64(3, 6);
    format!(
        r#"grow(k: int, cur: Utf8String, tok: Utf8String) -> Utf8String =
  if k <= 0 {{
    cur
  }} else {{
    nxt = "${{cur.slice(0, 8)}}-${{tok}}";
    grow(k - 1, nxt, tok)
  }};

main() -> int = {{
  res = grow({rounds}, {seed}, {step});
  c = res.char_at(res.len - 1) else #outOfBounds -> "";
  b = res.byte_at(res.byte_len - 1) else #outOfBounds -> -1;
  res.len * 1000 + res.byte_len * 10 + c.byte_len + b
}};
"#
    )
}

/// Cat 4 (20 programs): `ReadFacet` views `::u8`, `::codepoints`, `::chars` on
/// multi-byte strings, slices, interpolations, plus `str_from_bytes` valid roundtrip
/// and mid-codepoint `#badEncoding` byte-slice checks.
pub fn generate_readfacet_views_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_u8_and_codepoints_parity(rng, idx),
            1 => gen_bytes_slice_mid_codepoint_err(rng, idx),
            2 => gen_codepoints_chars_fold_parity(rng, idx),
            _ => gen_sliced_interp_readfacet_chain(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c4_p{idx:02}"),
            category: "cat4_readfacet_u8_codepoints_chars_views",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_u8_and_codepoints_parity(rng: &mut SeedRng, _idx: usize) -> String {
    let s = zed_str_lit(&rng.all_widths_utf8_range(3, 8));
    let probe = rng.range_i64(0, 5);
    format!(
        r#"main() -> int = {{
  s = {s};
  u8v = s::u8;
  bm = s.bytes();
  cps = s::codepoints;
  chs = s::chars;
  rt = str_from_bytes(u8v) else #badEncoding -> "";
  b_facet = u8v[{probe}] else #outOfBounds -> -1;
  b_meth = s.byte_at({probe}) else #outOfBounds -> -1;
  b_oob = u8v[u8v.len] else #outOfBounds -> -9;
  cp0 = cps[0] else #outOfBounds -> -1;
  cp_oob = cps[cps.len] else #outOfBounds -> -5;
  ok = if u8v == bm && cps == chs && rt == s && b_facet == b_meth && u8v.len == s.byte_len && cps.len == s.len then 1 else 0;
  ok * 100000 + cp0 + b_facet + b_oob + cp_oob + u8v.len
}};
"#
    )
}

fn gen_bytes_slice_mid_codepoint_err(rng: &mut SeedRng, _idx: usize) -> String {
    let c4 = zed_str_lit(&rng.pick_utf8_char(4).to_string());
    let c3 = zed_str_lit(&rng.pick_utf8_char(3).to_string());
    let c2 = zed_str_lit(&rng.pick_utf8_char(2).to_string());
    let c1 = zed_str_lit(&rng.pick_utf8_char(1).to_string());
    format!(
        r#"main() -> int = {{
  s = {c4} ++ {c3} ++ {c2} ++ {c1};
  bs = s::u8;
  valid_sub = str_from_bytes(bs.slice(0, 7)) else #badEncoding -> "ERR";
  bad_mid4 = str_from_bytes(bs.slice(1, 4)) else #badEncoding -> "BAD4";
  bad_mid3 = str_from_bytes(bs.slice(4, 6)) else #badEncoding -> "BAD3";
  bad_mid2 = str_from_bytes(bs.slice(7, 8)) else #badEncoding -> "BAD2";
  valid_tail = str_from_bytes(bs.slice(7, bs.len)) else #badEncoding -> "ERR";
  ok = if valid_sub == ({c4} ++ {c3}) && bad_mid4 == "BAD4" && bad_mid3 == "BAD3" && bad_mid2 == "BAD2" && valid_tail == ({c2} ++ {c1}) then 1 else 0;
  ok * 10000 + bs.len * 10 + valid_sub.len + valid_tail.byte_len
}};
"#
    )
}

fn gen_codepoints_chars_fold_parity(rng: &mut SeedRng, _idx: usize) -> String {
    let s = zed_str_lit(&rng.all_widths_utf8_range(4, 9));
    format!(
        r#"sum_cps(xs: Vec(int), i: int, acc: int) -> int =
  if i >= xs.len {{
    acc
  }} else {{
    v = xs[i] else #outOfBounds -> 0;
    sum_cps(xs, i + 1, acc + (v mod 997))
  }};

rebuild_from_cps(xs: Vec(int), i: int, acc: Utf8String) -> Utf8String =
  if i >= xs.len {{
    acc
  }} else {{
    v = xs[i] else #outOfBounds -> 65;
    ch = if v >= 0 && v <= 55295 {{
      from_codepoint(v)
    }} else if v >= 57344 && v <= 1114111 {{
      from_codepoint(v)
    }} else {{
      ""
    }};
    rebuild_from_cps(xs, i + 1, acc ++ ch)
  }};

main() -> int = {{
  s = {s};
  cps = s::codepoints;
  chs = s::chars;
  rebuilt = rebuild_from_cps(cps, 0, "");
  ok = if rebuilt == s && cps == chs then 1 else 0;
  ok * 100000 + sum_cps(cps, 0, 0) + s::u8.len
}};
"#
    )
}

fn gen_sliced_interp_readfacet_chain(rng: &mut SeedRng, idx: usize) -> String {
    let a = zed_str_lit(&rng.all_widths_utf8_range(2, 5));
    let b = zed_str_lit(&rng.all_widths_utf8_range(2, 5));
    let lo = (idx % 3) as i64;
    let hi = lo + rng.range_i64(3, 7);
    format!(
        r#"main() -> int = {{
  a = {a};
  b = {b};
  full = "[${{a}}::${{b}}]";
  sub = full.slice({lo}, {hi});
  bs = sub::u8;
  cps = sub::codepoints;
  rt = str_from_bytes(bs) else #badEncoding -> "";
  ok = if rt == sub && bs.len == sub.byte_len && cps.len == sub.len then 1 else 0;
  b0 = bs[0] else #outOfBounds -> -1;
  c_last = cps[cps.len - 1] else #outOfBounds -> -2;
  ok * 100000 + b0 + (c_last mod 1000) + bs.len * 7
}};
"#
    )
}
