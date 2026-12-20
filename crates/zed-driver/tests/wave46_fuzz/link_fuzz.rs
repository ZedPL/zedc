//! Adversarial differential fuzzer for `zed/backend/link/`:
//! - 100+ deterministic adversarial relocation table cases covering `x64Pc32`, `x64Plt32`,
//!   `x64Gotpcrel`, `x64Abs64`, `a64Call26`, `a64Jump26`, `a64Page21`, `a64Pageoff12`,
//!   `a64Gotpage21`, `a64Gotpageoff12`, `a64Abs64`, `a64Ldst64Lo12` at exact signed
//!   displacement, alignment, addend, and buffer-bounds overflow edges.
//! - Verifies fail-closed `#relocOverflow` and `#linkError`, exact byte-for-byte parity
//!   against an independent Rust relocation oracle, and valid ELF64 / Mach-O 64 / PE32+ /
//!   Wasm32-WASI container headers & magic bytes.

use std::fmt::Write as _;

use super::harness::{
    SeedRng, TestRes, ZED_HASH_HELPERS, call_jit_i64_clean, compile_backend_jit, hash_bytes,
    hash_step,
};

const LINK_SEED: u64 = 0x5A45_4450_4C46_4604;

#[derive(Clone, Copy)]
struct RelocCase(usize, i64, i64, i64, i64, i64);

fn page_of(addr: i64) -> i64 {
    addr & !0xFFF
}

/// Independent Rust reference relocation patcher matching `reloc_apply.zed`.
fn rust_reloc_patch(c: RelocCase) -> Option<Vec<u8>> {
    let RelocCase(buf_len, pos_i, p, kind, s, a) = c;
    let width = if kind == 3 || kind == 11 { 8i64 } else { 4i64 };
    if pos_i < 0 || pos_i + width > buf_len as i64 {
        return None;
    }
    let mut buf = vec![0u8; buf_len];
    let pos = pos_i as usize;
    let v = s.wrapping_add(a).wrapping_sub(p);
    let sa = s.wrapping_add(a);
    match kind {
        1 | 2 | 4 => {
            if !(-2_147_483_648..=2_147_483_647).contains(&v) {
                return None;
            }
            buf[pos..pos + 4].copy_from_slice(&(v as u32).to_le_bytes());
            Some(buf)
        }
        3 | 11 => {
            buf[pos..pos + 8].copy_from_slice(&(sa as u64).to_le_bytes());
            Some(buf)
        }
        5 | 6 => {
            if (v & 3) != 0 || !(-134_217_728..134_217_728).contains(&v) {
                return None;
            }
            let cur = u32::from_le_bytes(buf[pos..pos + 4].try_into().ok()?);
            let patched = (cur & 0xFC00_0000) | (((v >> 2) as u32) & 0x03FF_FFFF);
            buf[pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
            Some(buf)
        }
        7 | 9 => {
            if kind == 9 && a != 0 {
                return None;
            }
            let imm = (page_of(sa) - page_of(p)) >> 12;
            if !(-1_048_576..1_048_576).contains(&imm) {
                return None;
            }
            let immlo = ((imm as u32) & 3) << 29;
            let immhi = (((imm >> 2) as u32) & 0x0007_FFFF) << 5;
            let cur = u32::from_le_bytes(buf[pos..pos + 4].try_into().ok()?);
            let patched = (cur & 0x9F00_001F) | immlo | immhi;
            buf[pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
            Some(buf)
        }
        8 => {
            let cur = u32::from_le_bytes(buf[pos..pos + 4].try_into().ok()?);
            let patched = (cur & 0xFFC0_03FF) | (((sa as u32) & 0xFFF) << 10);
            buf[pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
            Some(buf)
        }
        10 | 12 => {
            if (kind == 10 && a != 0) || (sa & 7) != 0 {
                return None;
            }
            let cur = u32::from_le_bytes(buf[pos..pos + 4].try_into().ok()?);
            let patched = (cur & 0xFFC0_03FF) | ((((sa as u32) & 0xFFF) >> 3) << 10);
            buf[pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
            Some(buf)
        }
        _ => None,
    }
}

fn push_x64_a64_reloc_edges(cases: &mut Vec<RelocCase>) {
    let x64_disps = [
        -2_147_483_649,
        -2_147_483_648,
        -4096,
        -4,
        0,
        4,
        2_147_483_647,
        2_147_483_648,
    ];
    for (i, &d) in x64_disps.iter().enumerate() {
        for &kind in &[1i64, 2, 4] {
            let p = 0x40_1000 + (i as i64) * 16;
            cases.push(RelocCase(16, 4, p, kind, p + d, 0));
        }
    }
    let a64_b26 = [
        -134_217_732,
        -134_217_728,
        -4,
        0,
        4,
        134_217_724,
        134_217_728,
        2,
        -3,
    ];
    for &d in &a64_b26 {
        cases.push(RelocCase(16, 0, 0x1000_0000, 5, 0x1000_0000 + d, 0));
        cases.push(RelocCase(16, 8, 0x1000_0000, 6, 0x1000_0000 + d, 0));
    }
    for &pd in &[-1_048_577i64, -1_048_576, -1, 0, 1, 1_048_575, 1_048_576] {
        let p = 0x1_0000_0000i64;
        let s = p + pd * 4096;
        cases.push(RelocCase(16, 4, p, 7, s, 0));
        cases.push(RelocCase(16, 4, p, 9, s, 0));
    }
}

fn push_page_and_rand_relocs(cases: &mut Vec<RelocCase>) {
    cases.extend_from_slice(&[
        RelocCase(16, 4, 0x10000, 9, 0x20000, 8),
        RelocCase(16, 4, 0x10000, 8, 0x12345, 0),
        RelocCase(16, 4, 0x10000, 12, 0x12348, 0),
        RelocCase(16, 4, 0x10000, 12, 0x12344, 0),
        RelocCase(16, 4, 0x10000, 10, 0x12348, 0),
        RelocCase(16, 4, 0x10000, 10, 0x12348, 8),
        RelocCase(16, 4, 0x10000, 10, 0x12341, 0),
        RelocCase(16, 4, 0x10000, 99, 0x10000, 0),
        RelocCase(16, 8, 0x401000, 3, 0x1234_5678_9ABC, 16),
        RelocCase(16, 9, 0x401000, 3, 0x1234, 0),
        RelocCase(16, -1, 0x401000, 1, 0x401000, 0),
        RelocCase(16, 13, 0x401000, 1, 0x401000, 0),
        RelocCase(16, 8, 0x401000, 11, 0xDEAD_BEEF_0000, 0),
    ]);
    let mut rng = SeedRng::new(LINK_SEED);
    for _ in 0..35 {
        let kind = rng.range_i64(1, 12);
        let p = 0x10_0000 + rng.range_i64(0, 0x10_0000) * 4;
        let delta = rng.range_i64(-0x200_0000, 0x200_0000) * 4;
        let a = if kind == 9 || kind == 10 {
            0
        } else {
            rng.range_i64(-64, 64) * 8
        };
        cases.push(RelocCase(
            16,
            rng.range_i64(0, 8),
            p,
            kind,
            (p + delta) & !7,
            a,
        ));
    }
}

const LINK_ZED_PRELUDE: &str = r#"
import elf64_link.{elf64_link};
import macho64_link.{macho64_link};
import pe_coff_link.{pe_coff_link};
import reloc_apply.{reloc_patch};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};
import wasm32_wasi_link.{demo_wasm32_wasi, wasm32_wasi_link};
"#;

const LINK_ZED_BODY: &str = r#"
struct LinkSt { h: int, ok: int, rej: int }

zeros16() -> [int] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

step_reloc(st: LinkSt, pos: int, p: int, kind: int, s: int, a: int) -> LinkSt =
  match reloc_patch(zeros16(), pos, p, kind, s, a) {
    #relocOverflow -> st with { h = h_step(st.h, -1), rej = st.rej + 1 },
    bs -> st with { h = h_bytes(st.h, bs), ok = st.ok + 1 },
  };

b_at(bs: [int], i: int) -> int = bs[i] else #outOfBounds -> -1;

check_all_four_linkers() -> int {
  e_img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], [184, 60, 0, 0, 0, 15, 5], 16, 0), 0);
  e_bs = elf64_link(e_img) else #linkError -> [];
  e_ok = e_bs.len > 400 && b_at(e_bs, 0) == 127 && b_at(e_bs, 1) == 69 && b_at(e_bs, 2) == 76 && b_at(e_bs, 3) == 70;
  m_img = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "_main", UI_SEC[#text], [0, 0, 128, 210, 192, 3, 95, 214], 16, 0), 0);
  m_bs = macho64_link(m_img, "wave46") else #linkError -> [];
  m_ok = m_bs.len > 400 && b_at(m_bs, 0) == 207 && b_at(m_bs, 1) == 250 && b_at(m_bs, 2) == 237 && b_at(m_bs, 3) == 254;
  p_img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", UI_SEC[#text], [184, 42, 0, 0, 0, 195], 16, 0), 0);
  p_bs = pe_coff_link(p_img) else #linkError -> [];
  p_ok = p_bs.len > 512 && b_at(p_bs, 0) == 77 && b_at(p_bs, 1) == 90;
  w_bs = wasm32_wasi_link(demo_wasm32_wasi()) else #linkError -> [];
  w_ok = w_bs.len > 32 && b_at(w_bs, 0) == 0 && b_at(w_bs, 1) == 97 && b_at(w_bs, 2) == 115 && b_at(w_bs, 3) == 109;
  bad_empty = match elf64_link(unit_image_new(#x86_64)) { #linkError -> true, _ -> false };
  if e_ok && m_ok && p_ok && w_ok && bad_empty then 1 else 0
}

run_reloc_corpus() -> LinkSt {
  st_0 = LinkSt(h: 0, ok: 0, rej: 0);
"#;

pub fn run_link_adversarial_fuzz() -> TestRes {
    let mut cases = Vec::with_capacity(112);
    push_x64_a64_reloc_edges(&mut cases);
    push_page_and_rand_relocs(&mut cases);
    assert!(
        cases.len() >= 100,
        "need >= 100 link cases, got {}",
        cases.len()
    );
    let (mut want_hash, mut want_ok, mut want_rej) = (0i64, 0i64, 0i64);
    for &c in &cases {
        if let Some(bytes) = rust_reloc_patch(c) {
            want_hash = hash_bytes(want_hash, &bytes);
            want_ok += 1;
        } else {
            want_hash = hash_step(want_hash, -1);
            want_rej += 1;
        }
    }
    let mut src = String::with_capacity(18 * 1024);
    src.push_str(LINK_ZED_PRELUDE);
    src.push_str(ZED_HASH_HELPERS);
    src.push_str(LINK_ZED_BODY);
    for (idx, &RelocCase(_, pos, p, kind, s, a)) in cases.iter().enumerate() {
        let next = idx + 1;
        let _ = writeln!(
            src,
            "  st_{next} = step_reloc(st_{idx}, {pos}, {p}, {kind}, {s}, {a});"
        );
    }
    let last_st = cases.len();
    let _ = writeln!(src, "  st_{last_st}");
    src.push_str(
        "}\ncheck_reloc_hash() -> int = run_reloc_corpus().h;\n\
         check_reloc_counts() -> int { st = run_reloc_corpus(); st.ok * 1000000 + st.rej }\n\
         main() -> int = check_all_four_linkers();\n",
    );
    let (jit, syms) = compile_backend_jit(
        "link",
        "link_fuzz",
        &src,
        &[
            "check_reloc_hash",
            "check_reloc_counts",
            "check_all_four_linkers",
        ],
    )?;
    let got_hash = call_jit_i64_clean("link_hash", &jit, syms[0], &[])?;
    let packed = call_jit_i64_clean("link_counts", &jit, syms[1], &[])?;
    let four_ok = call_jit_i64_clean("link_4fmt", &jit, syms[2], &[])?;
    assert_eq!(
        packed / 1_000_000,
        want_ok,
        "link reloc accepted count mismatch"
    );
    assert_eq!(
        packed % 1_000_000,
        want_rej,
        "link reloc reject count mismatch"
    );
    assert_eq!(
        got_hash, want_hash,
        "link reloc Rust-vs-Zed exact byte digest mismatch"
    );
    assert_eq!(
        four_ok, 1,
        "ELF64/Mach-O/PE32+/Wasm32-WASI linker header check failed"
    );
    eprintln!(
        "[wave46-link] {} reloc cases + 4 linkers PASS (ok={}, rej={}, hash={})",
        cases.len(),
        want_ok,
        want_rej,
        got_hash
    );
    Ok(())
}
