//! Seeded structure-aware generators for:
//! - Cat 4: Unicode `::chars`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd` ReadFacet invariants
//!   (idempotence, canonical equivalence, Hangul, ligatures, fullwidth, ASCII fast path).
//! - Cat 5: `BiMap` (`K <-> V`) `.inv`, `.inv.inv`, `.inv.inv.inv`, UFCS non-shadowing,
//!   const & dynamic BiMap round-trips, aliased BiMaps, and `#notFound` misses.

use super::prng::{FuzzProgram, SeedRng};

struct UnicodePair {
    s1: &'static str,
    s2: &'static str,
    expect_nfc_eq: bool,
    expect_nfkc_eq: bool,
}

const UNICODE_PAIRS: &[UnicodePair] = &[
    UnicodePair {
        s1: r#"caf\u{00E9}"#,
        s2: r#"cafe\u{0301}"#,
        expect_nfc_eq: true,
        expect_nfkc_eq: true,
    },
    UnicodePair {
        s1: r#"\u{D55C}\u{AE00}"#,
        s2: r#"\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}"#,
        expect_nfc_eq: true,
        expect_nfkc_eq: true,
    },
    UnicodePair {
        s1: r#"\u{0065}\u{0302}\u{0323}"#,
        s2: r#"\u{0065}\u{0323}\u{0302}"#,
        expect_nfc_eq: true,
        expect_nfkc_eq: true,
    },
    UnicodePair {
        s1: r#"\u{FB01}le"#,
        s2: r#"file"#,
        expect_nfc_eq: false,
        expect_nfkc_eq: true,
    },
    UnicodePair {
        s1: r#"\u{FF21}\u{FF22}\u{FF23}"#,
        s2: r#"ABC"#,
        expect_nfc_eq: false,
        expect_nfkc_eq: true,
    },
    UnicodePair {
        s1: r#"plain_ascii_01234567"#,
        s2: r#"plain_ascii_01234567"#,
        expect_nfc_eq: true,
        expect_nfkc_eq: true,
    },
];

fn gen_unicode_facet_case(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let p = rng.pick(UNICODE_PAIRS);
    let prefix = *rng.pick(&["", "x_", "zed:", "01_"]);
    let suffix = *rng.pick(&["", "_y", "!", "99"]);
    let exp_nfc = if p.expect_nfc_eq { "true" } else { "false" };
    let exp_nfkc = if p.expect_nfkc_eq { "true" } else { "false" };
    let aliased = rng.coin();
    let alias_code = if aliased {
        "s1_copy = s1; alias_bonus = s1_copy::chars.len;"
    } else {
        "alias_bonus = 0;"
    };
    let source = format!(
        r#"
main() -> int {{
  s1 = "{prefix}{s1}{suffix}";
  s2 = "{prefix}{s2}{suffix}";
  {alias_code}
  c1 = s1::nfc;
  d1 = s1::nfd;
  kc1 = s1::nfkc;
  kd1 = s1::nfkd;
  idem_c = if c1::nfc == c1 then 1 else 0;
  idem_d = if d1::nfd == d1 then 2 else 0;
  idem_kc = if kc1::nfkc == kc1 then 4 else 0;
  idem_kd = if kd1::nfkd == kd1 then 8 else 0;
  eq_nfc = if (c1 == s2::nfc) == {exp_nfc} then 16 else 0;
  eq_nfd = if (d1 == s2::nfd) == {exp_nfc} then 32 else 0;
  eq_nfkc = if (kc1 == s2::nfkc) == {exp_nfkc} then 64 else 0;
  eq_nfkd = if (kd1 == s2::nfkd) == {exp_nfkc} then 128 else 0;
  ch_len = c1::chars.len + d1::chars.len + kc1::chars.len + kd1::chars.len;
  idem_c + idem_d + idem_kc + idem_kd + eq_nfc + eq_nfd + eq_nfkc + eq_nfkd + ch_len + alias_bonus
}}
"#,
        s1 = p.s1,
        s2 = p.s2,
    );
    FuzzProgram {
        category: "cat4_unicode_facets",
        tag: format!("w16_c4_unicode_{idx:02}"),
        source,
        audit_elf_deep: idx % 8 == 0,
    }
}

/// Generates 16 seeded programs verifying Unicode ReadFacet (`::chars`, `::nfc`,
/// `::nfd`, `::nfkc`, `::nfkd`) idempotence, equivalence, and aliasing invariants.
pub fn generate_unicode_facet_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..16).map(|i| gen_unicode_facet_case(rng, i)).collect()
}

fn gen_const_bimap_case(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let v0 = rng.range_i64(1, 50);
    let v1 = v0 + rng.range_i64(1, 30);
    let v2 = v1 + rng.range_i64(1, 30);
    let v3 = v2 + rng.range_i64(1, 30);
    let wrap_v = rng.range_i64(2, 15);
    let source = format!(
        r#"
struct Wrap {{ v: int }}
inv(w: Wrap) -> int = w.v * 10 + 3;

OPS = {{ #k0 <-> {v0}, #k1 <-> {v1}, #k2 <-> {v2}, #k3 <-> {v3} }};

main() -> int {{
  f0 = OPS[#k0];
  f2 = OPS[#k2];
  r1 = match OPS.inv[{v1}] {{ #k0 -> 1, #k1 -> 2, #k2 -> 3, #k3 -> 4 }};
  r3 = match OPS.inv.inv.inv[{v3}] {{ #k0 -> 10, #k1 -> 20, #k2 -> 30, #k3 -> 40 }};
  d2 = OPS.inv.inv[#k2];
  c_fwd = if OPS.contains(#k1) then 1 else 0;
  c_inv = if OPS.inv.contains({v0}) then 1 else 0;
  ufcs = Wrap(v: {wrap_v}).inv;
  f0 + f2 + r1 + r3 + d2 + c_fwd + c_inv + ufcs + OPS.len + OPS.keys.len + OPS.values.len
}}
"#
    );
    FuzzProgram {
        category: "cat5_bimap_inv",
        tag: format!("w16_c5_const_bimap_{idx:02}"),
        source,
        audit_elf_deep: idx % 8 == 0,
    }
}

fn gen_dynamic_bimap_case(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let a = rng.range_i64(10, 100);
    let b = a + rng.range_i64(1, 80);
    let c = b + rng.range_i64(1, 80);
    let miss = c + rng.range_i64(10, 50);
    let aliased = rng.coin();
    let alias_code = if aliased {
        "m_alias = m; a_len = m_alias.len + m_alias.inv.len;"
    } else {
        "a_len = 0;"
    };
    let source = format!(
        r#"
check_dyn(x: int, y: int, z: int) -> int {{
  m = {{ #a <-> x, #b <-> y, #c <-> z }};
  {alias_code}
  k_hit = match m.inv[y] {{ #a -> 10, #b -> 20, #c -> 30, #notFound -> -1 }};
  k_miss = match m.inv[{miss}] {{ #a -> 10, #b -> 20, #c -> 30, #notFound -> 5 }};
  v_rt = m.inv.inv[#c] else #notFound -> -100;
  k_inv3 = match m.inv.inv.inv[x] {{ #a -> 7, #b -> 8, #c -> 9, #notFound -> -1 }};
  k_hit + k_miss + v_rt + k_inv3 + m.len + m.keys.len + m.values.len + a_len
}}

main() -> int = check_dyn({a}, {b}, {c});
"#
    );
    FuzzProgram {
        category: "cat5_bimap_inv",
        tag: format!("w16_c5_dyn_bimap_{idx:02}"),
        source,
        audit_elf_deep: idx == 15,
    }
}

/// Generates 16 seeded programs verifying const & dynamic `BiMap` `.inv` round-trips,
/// `.inv.inv` / `.inv.inv.inv` involutions, `#notFound` misses, and UFCS non-shadowing.
pub fn generate_bimap_inv_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(16);
    for i in 0..16 {
        if i % 2 == 0 {
            out.push(gen_const_bimap_case(rng, i));
        } else {
            out.push(gen_dynamic_bimap_case(rng, i));
        }
    }
    out
}
