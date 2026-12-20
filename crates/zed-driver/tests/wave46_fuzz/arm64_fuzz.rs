//! Adversarial differential fuzzer for `zed/backend/arm64_full/`:
//! - 120+ deterministic adversarial instruction sequences across ALU, MUL, signed
//!   `imm19` (`B.cond`, `CBZ`, `CBNZ`) and `imm26` (`B`, `BL`) exact boundary edges,
//!   64-bit logical immediate bitmasks + invalid mask rejections, and `branch_relax`.
//! - Verifies `decode_word(encode_inst(i)) == i` round-trips, fail-closed `-1`/`#invalidMask`,
//!   zero panics, and exact 32-bit word parity against an independent Rust AArch64 oracle.

use std::fmt::Write as _;

use super::harness::{
    SeedRng, TestRes, ZED_HASH_HELPERS, call_jit_i64_clean, compile_backend_jit, hash_step,
};

const ARM64_SEED: u64 = 0x5A45_4450_4C46_4602;

#[derive(Clone, Copy)]
enum ArmCase {
    AddImm(i64, i64, i64),
    SubImm(i64, i64, i64),
    AddReg(i64, i64, i64),
    Mul(i64, i64, i64),
    B(i64),
    Bl(i64),
    BCond(i64, i64),
    Cbz(bool, i64, i64),
    Bad(i64, i64, i64, i64, i64, i64),
}

fn in_signed(val: i64, bits: u32) -> bool {
    let half = 1i64 << (bits - 1);
    val >= -half && val < half
}

fn sbf(val: i64, shift: u32, bits: u32) -> u32 {
    let mask = (1u64 << bits) - 1;
    (((val as u64) & mask) << shift) as u32
}

/// Independent Rust reference AArch64 32-bit instruction encoder.
fn rust_encode_arm64(c: ArmCase) -> Option<u32> {
    let ok_r = |r: i64| (0..=31).contains(&r);
    match c {
        ArmCase::AddImm(rd, rn, imm) if ok_r(rd) && ok_r(rn) && (0..=4095).contains(&imm) => {
            Some(0x9100_0000 | ((imm as u32) << 10) | ((rn as u32) << 5) | (rd as u32))
        }
        ArmCase::SubImm(rd, rn, imm) if ok_r(rd) && ok_r(rn) && (0..=4095).contains(&imm) => {
            Some(0xD100_0000 | ((imm as u32) << 10) | ((rn as u32) << 5) | (rd as u32))
        }
        ArmCase::AddReg(rd, rn, rm) if ok_r(rd) && ok_r(rn) && ok_r(rm) => {
            Some(0x8B00_0000 | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32))
        }
        ArmCase::Mul(rd, rn, rm) if ok_r(rd) && ok_r(rn) && ok_r(rm) => {
            Some(0x9B00_7C00 | ((rm as u32) << 16) | ((rn as u32) << 5) | (rd as u32))
        }
        ArmCase::B(d) if d % 4 == 0 && in_signed(d / 4, 26) => {
            Some(0x1400_0000 | sbf(d / 4, 0, 26))
        }
        ArmCase::Bl(d) if d % 4 == 0 && in_signed(d / 4, 26) => {
            Some(0x9400_0000 | sbf(d / 4, 0, 26))
        }
        ArmCase::BCond(cond, d)
            if (0..=14).contains(&cond) && d % 4 == 0 && in_signed(d / 4, 19) =>
        {
            Some(0x5400_0000 | sbf(d / 4, 5, 19) | (cond as u32))
        }
        ArmCase::Cbz(nz, rd, d) if ok_r(rd) && d % 4 == 0 && in_signed(d / 4, 19) => {
            let base = if nz { 0xB500_0000 } else { 0xB400_0000 };
            Some(base | sbf(d / 4, 5, 19) | (rd as u32))
        }
        _ => None,
    }
}

/// Independent Rust reference AArch64 64-bit logical immediate bitmask encoder.
fn rust_encode_bitmask64(val: u64) -> Option<u32> {
    if val == 0 || val == u64::MAX {
        return None;
    }
    let mut size = 64u32;
    while size > 2 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if (val & mask) == ((val >> half) & mask) {
            size = half;
        } else {
            break;
        }
    }
    let elem_mask = if size == 64 {
        u64::MAX
    } else {
        (1u64 << size) - 1
    };
    let elem = val & elem_mask;
    for rot in 0..size {
        let r = if rot == 0 {
            elem
        } else {
            ((elem >> rot) | (elem << (size - rot))) & elem_mask
        };
        let ones = r.count_ones();
        if ones > 0 && ones < size && r == ((1u64 << ones) - 1) {
            let immr = (size - rot) % size;
            let n = u32::from(size == 64);
            let imms = if size == 64 {
                ones - 1
            } else {
                ((!((size << 1) - 1)) & 0x3F) | (ones - 1)
            };
            return Some((n << 12) | (immr << 6) | imms);
        }
    }
    None
}

fn build_arm64_cases(rng: &mut SeedRng) -> Vec<ArmCase> {
    let mut cases = Vec::with_capacity(110);
    for i in 0..16 {
        let imm = if i == 0 {
            0
        } else if i == 1 {
            4095
        } else {
            rng.range_i64(0, 4095)
        };
        cases.push(ArmCase::AddImm(
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
            imm,
        ));
        cases.push(ArmCase::SubImm(
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
            rng.range_i64(0, 4095),
        ));
    }
    for _ in 0..16 {
        cases.push(ArmCase::AddReg(
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
        ));
        cases.push(ArmCase::Mul(
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
            rng.range_i64(0, 30),
        ));
    }
    for &d in &[-134_217_728, -4, 0, 4, 1024, 134_217_724] {
        cases.push(ArmCase::B(d));
        cases.push(ArmCase::Bl(d));
    }
    for (i, &d) in [-1_048_576, -4, 0, 4, 4096, 1_048_572].iter().enumerate() {
        cases.push(ArmCase::BCond((i % 14) as i64, d));
        cases.push(ArmCase::Cbz(i % 2 == 1, (i % 31) as i64, d));
    }
    cases.extend_from_slice(&[
        ArmCase::Bad(65, 0, 0, 0, 134_217_728, 0),
        ArmCase::Bad(65, 0, 0, 0, -134_217_732, 0),
        ArmCase::Bad(65, 0, 0, 0, 2, 0),
        ArmCase::Bad(66, 0, 0, 0, 134_217_728, 0),
        ArmCase::Bad(66, 0, 0, 0, -134_217_732, 0),
        ArmCase::Bad(66, 0, 0, 0, 3, 0),
        ArmCase::Bad(67, 0, 0, 0, 1_048_576, 0),
        ArmCase::Bad(67, 0, 0, 0, -1_048_580, 0),
        ArmCase::Bad(67, 0, 0, 0, 1, 0),
        ArmCase::Bad(67, 0, 0, 0, 0, 15),
        ArmCase::Bad(68, 0, 0, 0, 1_048_576, 0),
        ArmCase::Bad(68, 0, 0, 0, -1_048_580, 0),
        ArmCase::Bad(69, 32, 0, 0, 0, 0),
        ArmCase::Bad(0, 0, 0, 0, 4096, 0),
        ArmCase::Bad(0, 0, 0, 0, -1, 0),
        ArmCase::Bad(5, 32, 0, 0, 0, 0),
        ArmCase::Bad(999, 0, 0, 0, 0, 0),
        ArmCase::Bad(-1, 0, 0, 0, 0, 0),
    ]);
    cases
}

fn build_arm64_masks(rng: &mut SeedRng) -> Vec<u64> {
    let mut masks = vec![
        0u64,
        u64::MAX,
        1,
        0x5555_5555_5555_5555,
        0xAAAA_AAAA_AAAA_AAAA,
        0x3333_3333_3333_3333,
        0x0F0F_0F0F_0F0F_0F0F,
        0x00FF_00FF_00FF_00FF,
        0x0000_FFFF_0000_FFFF,
        0x0000_0000_FFFF_FFFF,
        0xFFFF_FFFF_0000_0000,
        0x8000_0000_0000_0001,
        0x7FFF_FFFF_FFFF_FFFE,
        0x0000_0000_0000_0005,
        0x1234_5678_9ABC_DEF0,
        0x8000_0000_0000_0000,
    ];
    for _ in 0..16 {
        let sz = [2u32, 4, 8, 16, 32, 64][(rng.next_u64() % 6) as usize];
        let ones = (rng.next_u64() % (sz as u64 - 1)) as u32 + 1;
        let rot = (rng.next_u64() % sz as u64) as u32;
        let mask = if sz == 64 { u64::MAX } else { (1u64 << sz) - 1 };
        let mut pat = ((1u64 << ones) - 1).rotate_left(rot) & mask;
        let mut w = sz;
        while w < 64 {
            pat |= pat << w;
            w *= 2;
        }
        masks.push(pat);
    }
    masks
}

fn emit_arm_case_call(out: &mut String, idx: usize, c: ArmCase) {
    let args = match c {
        ArmCase::AddImm(rd, rn, imm) => format!("0, {rd}, {rn}, 0, 0, {imm}, 0, 0"),
        ArmCase::SubImm(rd, rn, imm) => format!("1, {rd}, {rn}, 0, 0, {imm}, 0, 0"),
        ArmCase::AddReg(rd, rn, rm) => format!("5, {rd}, {rn}, {rm}, 0, 0, 0, 0"),
        ArmCase::Mul(rd, rn, rm) => format!("11, {rd}, {rn}, {rm}, 31, 0, 0, 0"),
        ArmCase::B(d) => format!("65, 0, 0, 0, 0, {d}, 0, 0"),
        ArmCase::Bl(d) => format!("66, 0, 0, 0, 0, {d}, 0, 0"),
        ArmCase::BCond(cond, d) => format!("67, 0, 0, 0, 0, {d}, {cond}, 0"),
        ArmCase::Cbz(nz, rd, d) => {
            format!("{}, {rd}, 0, 0, 0, {d}, 0, 0", if nz { 69 } else { 68 })
        }
        ArmCase::Bad(op, rd, rn, rm, imm, cond) => {
            format!("{op}, {rd}, {rn}, {rm}, 0, {imm}, {cond}, 0")
        }
    };
    let next = idx + 1;
    let _ = writeln!(out, "  st_{next} = step_arm(st_{idx}, mk_inst({args}));");
}

const ARM_ZED_HELPERS: &str = r#"
import bitmask_imm.{decode_bitmask_imm64, encode_bitmask_imm64_signed, pack_bitmask_imm};
import branch_relax.{test_a64_branch_relax_cascading_chain, test_a64_branch_relax_exact_boundaries};
import decode.{decode_word, inst_eq};
import encode.{ArmInst, encode_inst, mk_inst};
"#;

const ARM_ZED_BODY: &str = r#"
struct ArmSt { h: int, ok: int, rej: int, rt_fail: int }

step_arm(st: ArmSt, ins: ArmInst) -> ArmSt {
  w = encode_inst(ins);
  if w < 0 {
    st with { h = h_step(st.h, -1), rej = st.rej + 1 }
  } else {
    dec = decode_word(w);
    st with {
      h = h_step(st.h, w),
      ok = st.ok + 1,
      rt_fail = if inst_eq(dec, ins) then st.rt_fail else st.rt_fail + 1,
    }
  }
}

step_bm(acc: int, v: int) -> int = match encode_bitmask_imm64_signed(v) {
  #invalidMask -> h_step(acc, -1),
  bm -> match decode_bitmask_imm64(bm) {
    #invalidMask -> h_step(acc, -999),
    dv -> {
      uv = if v < 0 then v + shl(1, 64) else v;
      if dv == uv then h_step(acc, pack_bitmask_imm(bm)) else h_step(acc, -888)
    },
  },
};

run_arm_corpus() -> ArmSt {
  st_0 = ArmSt(h: 0, ok: 0, rej: 0, rt_fail: 0);
"#;

pub fn run_arm64_adversarial_fuzz() -> TestRes {
    let mut rng = SeedRng::new(ARM64_SEED);
    let cases = build_arm64_cases(&mut rng);
    let masks = build_arm64_masks(&mut rng);
    assert!(cases.len() + masks.len() >= 120);
    let (mut want_hash, mut want_ok, mut want_rej) = (0i64, 0i64, 0i64);
    for &c in &cases {
        if let Some(w) = rust_encode_arm64(c) {
            want_hash = hash_step(want_hash, w as i64);
            want_ok += 1;
        } else {
            want_hash = hash_step(want_hash, -1);
            want_rej += 1;
        }
    }
    let want_bm = masks.iter().fold(0i64, |acc, &m| {
        hash_step(acc, rust_encode_bitmask64(m).map_or(-1i64, i64::from))
    });
    let mut src = String::with_capacity(18 * 1024);
    src.push_str(ARM_ZED_HELPERS);
    src.push_str(ZED_HASH_HELPERS);
    src.push_str(ARM_ZED_BODY);
    for (idx, &c) in cases.iter().enumerate() {
        emit_arm_case_call(&mut src, idx, c);
    }
    let last_st = cases.len();
    let _ = writeln!(
        src,
        "  st_{last_st}\n}}\nrun_bitmask_corpus() -> int {{\n  h_0 = 0;"
    );
    for (idx, &m) in masks.iter().enumerate() {
        let next = idx + 1;
        let s = m as i64;
        if s == i64::MIN {
            let _ = writeln!(
                src,
                "  h_{next} = step_bm(h_{idx}, -9223372036854775807 - 1);"
            );
        } else {
            let _ = writeln!(src, "  h_{next} = step_bm(h_{idx}, {s});");
        }
    }
    let last_h = masks.len();
    let _ = writeln!(src, "  h_{last_h}");
    src.push_str(
        "}\ncheck_arm_hash() -> int = run_arm_corpus().h;\n\
         check_arm_counts() -> int { st = run_arm_corpus(); st.ok * 1000000 + st.rej * 1000 + st.rt_fail }\n\
         check_arm_relax() -> int = if test_a64_branch_relax_exact_boundaries() && test_a64_branch_relax_cascading_chain() then 1 else 0;\n\
         main() -> int = check_arm_relax();\n",
    );
    let (jit, syms) = compile_backend_jit(
        "arm64_full",
        "arm64_fuzz",
        &src,
        &[
            "check_arm_hash",
            "check_arm_counts",
            "run_bitmask_corpus",
            "check_arm_relax",
        ],
    )?;
    let got_hash = call_jit_i64_clean("arm64_hash", &jit, syms[0], &[])?;
    let packed = call_jit_i64_clean("arm64_counts", &jit, syms[1], &[])?;
    let got_bm = call_jit_i64_clean("arm64_bm", &jit, syms[2], &[])?;
    let relax_ok = call_jit_i64_clean("arm64_relax", &jit, syms[3], &[])?;
    assert_eq!(packed % 1_000, 0, "arm64 decode(encode(i)) != i failures");
    assert_eq!(packed / 1_000_000, want_ok, "arm64 accepted count mismatch");
    assert_eq!(
        (packed / 1_000) % 1_000,
        want_rej,
        "arm64 reject count mismatch"
    );
    assert_eq!(
        got_hash, want_hash,
        "arm64 Rust-vs-Zed exact word digest mismatch"
    );
    assert_eq!(
        got_bm, want_bm,
        "arm64 bitmask_imm Rust-vs-Zed digest mismatch"
    );
    assert_eq!(relax_ok, 1, "arm64 branch relaxation boundary check failed");
    eprintln!(
        "[wave46-arm64] {} cases PASS (inst_ok={}, inst_rej={}, bitmasks={}, rt_fail=0, hash={})",
        cases.len() + masks.len(),
        want_ok,
        want_rej,
        masks.len(),
        got_hash
    );
    Ok(())
}
