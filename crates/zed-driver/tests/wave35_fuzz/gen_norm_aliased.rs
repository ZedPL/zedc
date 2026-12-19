//! Generators for Wave 35 Category 5 (`ReadFacet` UAX #15 normalization views
//! `::nfc`, `::nfd`, `::nfkc`, `::nfkd` combined with slices, concat, and interp)
//! and Category 6 (`split`, `lower`, `upper`, `trim` + aliased `RC >= 2` views/slices).

use super::prng::{FuzzProgram, SeedRng, zed_str_lit};

/// Cat 5 (20 programs): `::nfc`, `::nfd`, `::nfkc`, `::nfkd` `ReadFacet` views
/// composed with multi-byte slices, `++` concat, `${...}` interp, and `::u8`/`::codepoints`.
pub fn generate_unicode_norm_slice_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_norm_idempotence_and_views(rng, idx),
            1 => gen_norm_concat_and_slice_parity(rng, idx),
            2 => gen_norm_interp_and_indexing(rng, idx),
            _ => gen_norm_hangul_and_compat_matrix(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c5_p{idx:02}"),
            category: "cat5_readfacet_unicode_norm_and_slices",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_norm_idempotence_and_views(rng: &mut SeedRng, _idx: usize) -> String {
    let p1 = zed_str_lit(rng.pick_norm_snippet());
    let p2 = zed_str_lit(rng.pick_norm_snippet());
    let extra = zed_str_lit(&rng.all_widths_utf8_range(1, 3));
    format!(
        r#"main() -> int = {{
  s = {p1} ++ " " ++ {p2} ++ {extra};
  c = s::nfc;
  d = s::nfd;
  kc = s::nfkc;
  kd = s::nfkd;
  idem = if c::nfc == c && d::nfd == d && kc::nfkc == kc && kd::nfkd == kd && d::nfc == c && c::nfd == d then 1 else 0;
  rt = str_from_bytes(c::u8) else #badEncoding -> "";
  ok_rt = if rt == c && c::codepoints.len == c.len && d::u8.len == d.byte_len then 1 else 0;
  idem * 100000 + ok_rt * 10000 + c.byte_len * 100 + d.byte_len + kc.len + kd.len
}};
"#
    )
}

fn gen_norm_concat_and_slice_parity(rng: &mut SeedRng, idx: usize) -> String {
    let p1 = zed_str_lit(rng.pick_norm_snippet());
    let p2 = zed_str_lit(&rng.all_widths_utf8_range(2, 5));
    let lo = (idx % 3) as i64;
    let hi = lo + rng.range_i64(2, 6);
    format!(
        r#"main() -> int = {{
  raw = {p1} ++ {p2};
  nfc = raw::nfc;
  nfd = raw::nfd;
  sc = nfc.slice({lo}, {hi});
  sd = nfd.slice({lo}, {hi});
  b0 = sc.byte_at(0) else #outOfBounds -> -1;
  c0 = sd.char_at(0) else #outOfBounds -> "";
  bo = sc.byte_at(sc.byte_len) else #outOfBounds -> -3;
  sc.byte_len * 1000 + sd.byte_len * 10 + sc::u8.len + c0.byte_len + b0 + bo
}};
"#
    )
}

fn gen_norm_interp_and_indexing(rng: &mut SeedRng, _idx: usize) -> String {
    let p1 = zed_str_lit(rng.pick_norm_snippet());
    let p2 = zed_str_lit(rng.pick_norm_snippet());
    format!(
        r#"main() -> int = {{
  a = {p1};
  b = {p2};
  msg = "${{a::nfc}}|${{b::nfkc}}|${{a::nfd.slice(0, 3)}}";
  cps = msg::chars;
  bs = msg::u8;
  c_last = msg.char_at(msg.len - 1) else #outOfBounds -> "";
  c_oob = msg.char_at(msg.len) else #outOfBounds -> "END";
  b_first = bs[0] else #outOfBounds -> -1;
  ok = if cps.len == msg.len && bs.len == msg.byte_len && c_oob == "END" then 1 else 0;
  ok * 100000 + msg.len * 100 + msg.byte_len + c_last.byte_len + b_first
}};
"#
    )
}

fn gen_norm_hangul_and_compat_matrix(rng: &mut SeedRng, idx: usize) -> String {
    let extra = zed_str_lit(&rng.all_widths_utf8_range(1, 4));
    let probe = (idx % 4) as i64;
    format!(
        r#"main() -> int = {{
  h = "\u{{D55C}}\u{{AE00}}" ++ {extra};
  hd = h::nfd;
  hc = hd::nfc;
  lig = "\u{{FB01}}\u{{FF21}}\u{{FF22}}";
  lkc = lig::nfkc;
  ok = if hc == h && lkc == "fiAB" && hd.len > h.len then 1 else 0;
  ch = hd.char_at({probe}) else #outOfBounds -> "";
  bt = hd.byte_at({probe}) else #outOfBounds -> -1;
  ok * 100000 + hd.len * 100 + hc.byte_len + ch.byte_len * 7 + bt
}};
"#
    )
}

/// Cat 6 (20 programs): `split`, `lower`, `upper`, `trim` combined with aliased
/// `RC >= 2` shared ropes/slices/views and recursive multi-byte folds.
pub fn generate_split_case_aliased_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let source = match idx % 4 {
            0 => gen_split_multibyte_sep(rng, idx),
            1 => gen_case_trim_and_facets(rng, idx),
            2 => gen_aliased_rc2_slices_and_views(rng, idx),
            _ => gen_recursive_split_slice_pipeline(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w35_c6_p{idx:02}"),
            category: "cat6_split_case_trim_aliased_rc",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_split_multibyte_sep(rng: &mut SeedRng, _idx: usize) -> String {
    let sep = zed_str_lit(&rng.pick_utf8_char(3).to_string());
    let p1 = zed_str_lit(&rng.mixed_utf8_range(2, 4));
    let p2 = zed_str_lit(&rng.mixed_utf8_range(1, 4));
    let p3 = zed_str_lit(&rng.mixed_utf8_range(2, 5));
    format!(
        r#"sum_parts(ps: Vec(Utf8String), i: int, acc: int) -> int =
  if i >= ps.len {{
    acc
  }} else {{
    p = ps[i] else #outOfBounds -> "";
    b0 = p.byte_at(0) else #outOfBounds -> 0;
    sum_parts(ps, i + 1, acc + p.len * 13 + p.byte_len * 7 + b0)
  }};

main() -> int = {{
  sep = {sep};
  full = {p1} ++ sep ++ {p2} ++ sep ++ {p3};
  parts = full.split(sep);
  p_oob = parts[parts.len] else #outOfBounds -> "OOB";
  sum_parts(parts, 0, 0) + parts.len * 100 + p_oob.len
}};
"#
    )
}

fn gen_case_trim_and_facets(rng: &mut SeedRng, _idx: usize) -> String {
    let mid = zed_str_lit(&rng.all_widths_utf8_range(2, 6));
    format!(
        r#"main() -> int = {{
  raw = "  \tAbC\u{{00E9}}\u{{03A9}}" ++ {mid} ++ "XyZ \n ";
  tr = raw.trim;
  lo = tr.lower;
  up = tr.upper;
  ok = if lo::u8.len == lo.byte_len && up::u8.len == up.byte_len && lo::codepoints.len == lo.len then 1 else 0;
  s_lo = lo.slice(0, 5);
  s_up = up.slice(0, 5);
  b_lo = s_lo.byte_at(0) else #outOfBounds -> -1;
  b_up = s_up.byte_at(0) else #outOfBounds -> -1;
  ok * 100000 + tr.len * 100 + s_lo.byte_len * 10 + s_up.byte_len + b_lo + b_up
}};
"#
    )
}

fn gen_aliased_rc2_slices_and_views(rng: &mut SeedRng, _idx: usize) -> String {
    let a = zed_str_lit(&rng.all_widths_utf8_range(3, 6));
    let b = zed_str_lit(&rng.all_widths_utf8_range(3, 6));
    format!(
        r#"main() -> int = {{
  shared = {a} ++ {b};
  alias1 = shared;
  alias2 = shared;
  s1 = alias1.slice(1, 5);
  s2 = alias2.slice(2, 7);
  cat = s1 ++ s2 ++ shared;
  u1 = shared::u8;
  u2 = alias1::u8;
  c1 = alias2::codepoints;
  rt = str_from_bytes(u1) else #badEncoding -> "";
  ok = if rt == shared && u1 == u2 && c1.len == shared.len && cat.len == s1.len + s2.len + shared.len then 1 else 0;
  b0 = cat.byte_at(0) else #outOfBounds -> -1;
  b_oob = cat.byte_at(cat.byte_len) else #outOfBounds -> -7;
  ok * 100000 + cat.byte_len * 10 + b0 + b_oob
}};
"#
    )
}

fn gen_recursive_split_slice_pipeline(rng: &mut SeedRng, _idx: usize) -> String {
    let a = zed_str_lit(&rng.all_widths_utf8_range(1, 3));
    let b = zed_str_lit(rng.pick_norm_snippet());
    let reps = rng.range_i64(3, 6);
    format!(
        r#"build_csv(k: int, tok: Utf8String, acc: Utf8String) -> Utf8String =
  if k <= 0 {{ acc }} else {{ build_csv(k - 1, tok, "${{acc}},${{tok}}") }};

fold_tokens(ts: Vec(Utf8String), i: int, acc: int) -> int =
  if i >= ts.len {{
    acc
  }} else {{
    t = ts[i] else #outOfBounds -> "";
    n = (t.trim)::nfc;
    sl = n.slice(0, 3);
    c = sl.char_at(0) else #outOfBounds -> "";
    fold_tokens(ts, i + 1, acc + sl.byte_len * 5 + c.byte_len * 3 + n::u8.len)
  }};

main() -> int = {{
  csv = build_csv({reps}, {a} ++ {b}, {a});
  toks = csv.split(",");
  fold_tokens(toks, 0, 0) + toks.len * 17
}};
"#
    )
}
