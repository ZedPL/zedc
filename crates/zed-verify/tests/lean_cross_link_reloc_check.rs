//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/CrossLinkRelocSound.lean`:
//! (1) x86_64 `R_X86_64_PC32` / `R_X86_64_PLT32` signed 32-bit PC-relative range & overflow check,
//! (2) AArch64 `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`), `LDST64_LO12`, and `CALL26` arithmetic,
//! (3) PE32+ `IMAGE_REL_BASED_DIR64` delta invariance and Mach-O 4 KiB CodeDirectory slot bijection.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

const A64_ADRP_IMM_LIMIT: i64 = 1_048_576;
const A64_BRANCH26_LIMIT: i64 = 134_217_728;
const A64_ADRP_KEEP: u32 = 0x9F00_001F;
const A64_IMM12_KEEP: u32 = 0xFFC0_03FF;
const A64_BRANCH26_KEEP: u32 = 0xFC00_0000;
const PE_DIR64_HI: u16 = 0xA000;
const CS_PAGE: usize = 4096;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/CrossLinkRelocSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    for rel in [".local/lean436/bin/lean", ".elan/bin/lean"] {
        let cand = home.join(rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_cross_link_reloc_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    let stripped = strip_lean_comments(&raw);
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ];
    for tok in FORBIDDEN {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 35,
        "expected >= 35 theorems, got {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.CrossLinkRelocSound.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "lean failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

// --- Part 1: x86_64 R_X86_64_PC32 / R_X86_64_PLT32 Mirror ---

const fn reloc_x64_pc32(s: i64, a: i64, p: i64) -> Option<u32> {
    let v = s + a - p;
    if v < i32::MIN as i64 || v > i32::MAX as i64 {
        None
    } else {
        Some((v as i32) as u32)
    }
}

#[test]
fn x86_64_pc32_plt32_conformance_and_fail_closed() -> TestRes {
    let cases = [
        (0x40_1000i64, -4i64, 0x40_1004i64),
        (0x40_5000, 0, 0x40_1000),
        (0x40_1000, -4, 0x40_9000),
        (0, i32::MIN as i64, 0),
        (0, i32::MAX as i64, 0),
    ];
    for (s, a, p) in cases {
        let w = reloc_x64_pc32(s, a, p).ok_or("in-range x64 PC32")?;
        assert_eq!(p + (w as i32) as i64, s + a);
    }
    assert_eq!(reloc_x64_pc32(0, i32::MIN as i64 - 1, 0), None);
    assert_eq!(reloc_x64_pc32(0, i32::MAX as i64 + 1, 0), None);
    assert_eq!(reloc_x64_pc32(0x1_0000_0000, 0, 0), None);
    Ok(())
}

// --- Part 2: AArch64 ADRP (PAGE21) + ADD (PAGEOFF12), LDST64_LO12 & CALL26 ---

const fn page_of(x: i64) -> i64 {
    x & !0xFFF
}

const fn patch_adrp(base_insn: u32, s: i64, a: i64, p: i64) -> Option<u32> {
    let imm = (page_of(s + a) - page_of(p)) >> 12;
    if imm < -A64_ADRP_IMM_LIMIT || imm >= A64_ADRP_IMM_LIMIT {
        return None;
    }
    let u = (imm as u32) & 0x1F_FFFF;
    let immlo = u & 0x3;
    let immhi = (u >> 2) & 0x7_FFFF;
    Some((base_insn & A64_ADRP_KEEP) | (immlo << 29) | (immhi << 5))
}

const fn decode_adrp_imm21(insn: u32) -> i64 {
    let u = (((insn >> 5) & 0x7_FFFF) << 2) | ((insn >> 29) & 0x3);
    if u < 0x10_0000 {
        u as i64
    } else {
        u as i64 - 0x20_0000
    }
}

const fn patch_pageoff12(base_insn: u32, s: i64, a: i64) -> u32 {
    let off = ((s + a) & 0xFFF) as u32;
    (base_insn & A64_IMM12_KEEP) | (off << 10)
}

const fn decode_imm12(insn: u32) -> u32 {
    (insn >> 10) & 0xFFF
}

const fn exec_adrp_add(p: i64, adrp_insn: u32, add_insn: u32) -> i64 {
    page_of(p) + (decode_adrp_imm21(adrp_insn) << 12) + decode_imm12(add_insn) as i64
}

const fn patch_ldst64_lo12(base_insn: u32, s: i64, a: i64) -> Option<u32> {
    let sa = s + a;
    if (sa & 7) != 0 {
        return None;
    }
    let scaled = (((sa & 0xFFF) as u32) >> 3) << 10;
    Some((base_insn & A64_IMM12_KEEP) | scaled)
}

const fn patch_call26(base_insn: u32, s: i64, a: i64, p: i64) -> Option<u32> {
    let v = s + a - p;
    if (v & 3) != 0 || v < -A64_BRANCH26_LIMIT || v >= A64_BRANCH26_LIMIT {
        return None;
    }
    let imm26 = ((v >> 2) as u32) & 0x03FF_FFFF;
    Some((base_insn & A64_BRANCH26_KEEP) | imm26)
}

const fn decode_call26_disp(insn: u32) -> i64 {
    let u = insn & 0x03FF_FFFF;
    (if u < 0x0200_0000 {
        u as i64
    } else {
        u as i64 - 0x0400_0000
    }) << 2
}

#[test]
fn aarch64_adrp_add_ldst64_call26_conformance_and_fail_closed() -> TestRes {
    let (adrp_base, add_base, ldst_base, bl_base) = (
        0x9000_0010u32,
        0x9100_0210u32,
        0xF940_0210u32,
        0x9400_0000u32,
    );

    for (s, a, p) in [
        (0x1_0000_4321i64, 0x10i64, 0x1_0000_0004i64),
        (0x1_0000_0008, -0x2000, 0x1_0000_4FF8),
        (0x2_0000_0FFF, 0, 0x1_0000_1000),
        (0x0000_0000, 0x123, (A64_ADRP_IMM_LIMIT - 1) << 12),
    ] {
        let adrp = patch_adrp(adrp_base, s, a, p).ok_or("in-range ADRP")?;
        let add = patch_pageoff12(add_base, s, a);
        assert_eq!(adrp & A64_ADRP_KEEP, adrp_base & A64_ADRP_KEEP);
        assert_eq!(add & A64_IMM12_KEEP, add_base & A64_IMM12_KEEP);
        assert_eq!(exec_adrp_add(p, adrp, add), s + a);
    }
    assert_eq!(patch_adrp(adrp_base, A64_ADRP_IMM_LIMIT << 12, 0, 0), None);
    assert_eq!(
        patch_adrp(adrp_base, -(A64_ADRP_IMM_LIMIT + 1) << 12, 0, 0),
        None
    );

    let ldr = patch_ldst64_lo12(ldst_base, 0x40_1238, 0).ok_or("aligned LDST64_LO12")?;
    assert_eq!(decode_imm12(ldr) * 8, 0x238);
    assert_eq!(patch_ldst64_lo12(ldst_base, 0x40_1234, 0), None);

    for (s, a, p) in [
        (0x40_2000i64, 0i64, 0x40_1000i64),
        (0x40_1000, 0, 0x40_2000),
        (0, -A64_BRANCH26_LIMIT, 0),
        (0, A64_BRANCH26_LIMIT - 4, 0),
    ] {
        let bl = patch_call26(bl_base, s, a, p).ok_or("valid CALL26")?;
        assert_eq!(bl & A64_BRANCH26_KEEP, bl_base);
        assert_eq!(p + decode_call26_disp(bl), s + a);
    }
    assert_eq!(patch_call26(bl_base, 0x1002, 0, 0x1000), None);
    assert_eq!(patch_call26(bl_base, A64_BRANCH26_LIMIT, 0, 0), None);
    assert_eq!(patch_call26(bl_base, -A64_BRANCH26_LIMIT - 4, 0, 0), None);
    Ok(())
}

// --- Part 3: PE32+ IMAGE_REL_BASED_DIR64 & Mach-O 4 KiB CodeDirectory ---

const fn pe_dir64_entry(rva: u32) -> (u32, u16) {
    (rva & !0xFFF, PE_DIR64_HI | (rva & 0xFFF) as u16)
}

const fn apply_dir64_u64(stored: u64, pref: u64, load: u64) -> u64 {
    stored.wrapping_add(load.wrapping_sub(pref))
}

fn emit_pe_reloc_blocks(sorted_rvas: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(sorted_rvas.len() * 4 + 16);
    let mut i = 0usize;
    while i < sorted_rvas.len() {
        let page = sorted_rvas[i] & !0xFFF;
        let page_end = page + 4096;
        let start = i;
        while i < sorted_rvas.len() && sorted_rvas[i] < page_end {
            i += 1;
        }
        let cnt = i - start;
        let padded = cnt + (cnt & 1);
        let block_size = (8 + 2 * padded) as u32;
        out.extend_from_slice(&page.to_le_bytes());
        out.extend_from_slice(&block_size.to_le_bytes());
        for &rva in &sorted_rvas[start..i] {
            let entry = PE_DIR64_HI | ((rva & 0xFFF) as u16);
            out.extend_from_slice(&entry.to_le_bytes());
        }
        if (cnt & 1) == 1 {
            out.extend_from_slice(&0u16.to_le_bytes());
        }
    }
    out
}

const fn codesign_slots(code_limit: usize) -> usize {
    code_limit.div_ceil(CS_PAGE)
}

const fn codesign_size(code_limit: usize, ident_len: usize) -> usize {
    let raw = 20 + 88 + ident_len + 1 + 32 * codesign_slots(code_limit);
    raw.div_ceil(16) * 16
}

#[test]
fn pe32plus_dir64_and_macho_codesign_conformance() {
    let (pref, b1, b2) = (
        0x0001_4000_0000u64,
        0x0007_FF60_0000u64,
        0x0007_FF90_1000u64,
    );
    for (rva, tgt1, tgt2) in [(0x1000u32, 0x3020u64, 0x5080u64), (0x2FFF, 0x9000, 0x1010)] {
        let (page, entry) = pe_dir64_entry(rva);
        assert_eq!(entry >> 12, 10);
        assert_eq!(page + u32::from(entry & 0xFFF), rva);
        let p1 = pref.wrapping_add(tgt1);
        let p2 = pref.wrapping_add(tgt2);
        let r1 = apply_dir64_u64(p1, pref, b1);
        let r2 = apply_dir64_u64(p2, pref, b1);
        assert_eq!(r1, b1.wrapping_add(tgt1));
        assert_eq!(apply_dir64_u64(r1, b1, b2), apply_dir64_u64(p1, pref, b2));
        assert_eq!(apply_dir64_u64(p1, pref, pref), p1);
        assert_eq!(r1.wrapping_sub(r2), p1.wrapping_sub(p2));
    }
    let blocks = emit_pe_reloc_blocks(&[0x1008, 0x1020, 0x1040, 0x2008]);
    assert_eq!(blocks.len() % 4, 0);

    assert_eq!(codesign_slots(0), 0);
    for limit in [1usize, 4095, 4096, 4097, 8192, 16385] {
        let slots = codesign_slots(limit);
        assert!(limit <= slots * CS_PAGE);
        assert!((slots - 1) * CS_PAGE < limit);
        assert_eq!(codesign_size(limit, 8) % 16, 0);
        for off in [0usize, limit / 2, limit - 1] {
            let (slot, page_off) = (off / CS_PAGE, off % CS_PAGE);
            let slice_len = CS_PAGE.min(limit - slot * CS_PAGE);
            assert!(slot < slots && page_off < slice_len);
            assert_eq!(slot * CS_PAGE + page_off, off);
        }
    }
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_reloc_and_codesign_linear_scaling() -> TestRes {
    let pe_rep = check_scaling(
        "pe_dir64_reloc_blocks_256_to_2048",
        256,
        RUNS,
        |n| {
            (0..n as u32)
                .map(|i| 0x1000 + i * 256)
                .collect::<Vec<u32>>()
        },
        |rvas| {
            let bytes = emit_pe_reloc_blocks(rvas);
            black_box((bytes.len(), bytes.last().copied().unwrap_or(0)))
        },
    )?;
    pe_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("pe_dir64_reloc_blocks_256_to_2048", &pe_rep)?;

    let scan_rep = check_scaling(
        "cross_link_reloc_verify_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| (0x40_0000 + i * 16, 0x40_8000 + i * 24, (i * 137) as usize))
                .collect::<Vec<(i64, i64, usize)>>()
        },
        |sites| {
            let mut acc = 0u64;
            for &(p, s, off) in sites {
                let pc = reloc_x64_pc32(s, -4, p).unwrap_or(0);
                let adrp = patch_adrp(0x9000_0010, s, 0, p).unwrap_or(0);
                let add = patch_pageoff12(0x9100_0210, s, 0);
                let call = patch_call26(0x9400_0000, s, 0, p).unwrap_or(0);
                let slot_re = ((off / CS_PAGE) * CS_PAGE + (off % CS_PAGE)) as u64;
                acc = acc.wrapping_add(
                    u64::from(pc ^ adrp ^ add ^ call)
                        ^ (exec_adrp_add(p, adrp, add) as u64)
                        ^ slot_re,
                );
            }
            black_box(acc)
        },
    )?;
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("cross_link_reloc_verify_2048_to_16384", &scan_rep)
}

#[test]
fn pmu_reloc_o1_and_negative_controls() -> TestRes {
    let reloc_o1 = check_scaling(
        "reloc_single_site_o1_1024_to_8192",
        1_024,
        RUNS,
        |n| n as i64,
        |&seed| {
            let mut acc = 0u64;
            for i in 0..256i64 {
                let p = 0x10_0000 + ((seed ^ i) & 0xFFFF) * 4;
                let s = p + (i - 128) * 64;
                let adrp = patch_adrp(0x9000_0010, s, 0, p).unwrap_or(0);
                let add = patch_pageoff12(0x9100_0210, s, 0);
                let call = patch_call26(0x9400_0000, s, 0, p).unwrap_or(0);
                acc = acc.wrapping_add(u64::from(adrp ^ add ^ call));
            }
            black_box(acc)
        },
    )?;
    reloc_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        reloc_o1.work_ratio <= CONST_HARD_LIMIT,
        "O(1) {:.2}x",
        reloc_o1.work_ratio
    );

    let quad = check_scaling(
        "neg_ctrl_quadratic_exceeds_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        128,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
