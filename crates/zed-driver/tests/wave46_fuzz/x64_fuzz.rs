//! Adversarial differential fuzzer for `zed/backend/x64_full/`:
//! - 120+ deterministic adversarial instruction sequences across GPR ALU, imm8/imm32,
//!   movabs, SIB memory, branches (`rel8`/`rel32`), and branch relaxation at exact
//!   `-128, -129, 127, 128` and `i32::MIN/MAX ± 1` boundary edges.
//! - Verifies `decode_inst(encode_inst(i)) == i` round-trips, fail-closed `#invalidInst` /
//!   `#invalidBranch` rejection, zero panics, and exact byte-for-byte parity against an
//!   independent Rust x86-64 encoder oracle.

use std::fmt::Write as _;

use super::harness::{
    SeedRng, TestRes, ZED_HASH_HELPERS, call_jit_i64_clean, compile_backend_jit, hash_bytes,
    hash_step,
};

const X64_SEED: u64 = 0x5A45_4450_4C46_4601;

#[derive(Clone, Copy)]
enum X64Case {
    Rr(i64, i64, i64),
    Ri(i64, i64, i64),
    JmpRel32(i64),
    JccRel32(i64, i64),
    CallRel32(i64),
    Movabs(i64, i64),
    SibLoad(i64, i64, i64, i64, i64),
    Bad(i64, i64, i64, i64, i64, i64),
}

fn fits_i8(v: i64) -> bool {
    (-128..=127).contains(&v)
}

fn fits_i32(v: i64) -> bool {
    (-2_147_483_648..=2_147_483_647).contains(&v)
}

fn rex(w: u8, r: i64, x: i64, b: i64) -> u8 {
    0x40 | (w << 3)
        | (((r >> 3) as u8 & 1) << 2)
        | (((x >> 3) as u8 & 1) << 1)
        | ((b >> 3) as u8 & 1)
}

fn modrm_rr(reg: i64, rm: i64) -> u8 {
    0xC0 | (((reg & 7) as u8) << 3) | ((rm & 7) as u8)
}

fn push_u32_le(out: &mut Vec<u8>, v: i64) {
    out.extend_from_slice(&(v as u32).to_le_bytes());
}

fn rust_enc_sib(out: &mut Vec<u8>, dst: i64, base: i64, idx: i64, scale: i64, disp: i64) -> bool {
    if !(0..=15).contains(&dst)
        || !(0..=15).contains(&base)
        || !(0..=15).contains(&idx)
        || idx == 4
        || !(0..=3).contains(&scale)
        || !fits_i32(disp)
    {
        return false;
    }
    out.push(rex(1, dst, idx, base));
    out.push(0x8B);
    let sib = ((scale as u8) << 6) | (((idx & 7) as u8) << 3) | ((base & 7) as u8);
    if disp == 0 && (base & 7) != 5 {
        out.push((((dst & 7) as u8) << 3) | 4);
        out.push(sib);
    } else if fits_i8(disp) {
        out.push(0x40 | (((dst & 7) as u8) << 3) | 4);
        out.push(sib);
        out.push((disp & 0xFF) as u8);
    } else {
        out.push(0x80 | (((dst & 7) as u8) << 3) | 4);
        out.push(sib);
        push_u32_le(out, disp);
    }
    true
}

/// Independent Rust reference x86-64 encoder for exact byte-for-byte parity.
fn rust_encode_x64(c: X64Case) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(16);
    match c {
        X64Case::Rr(op, dst, src) if (0..=15).contains(&dst) && (0..=15).contains(&src) => {
            if op == 2 {
                out.extend_from_slice(&[rex(1, dst, 0, src), 0x0F, 0xAF, modrm_rr(dst, src)]);
            } else {
                let opc = match op {
                    0 => 0x01,
                    1 => 0x29,
                    3 => 0x21,
                    4 => 0x09,
                    5 => 0x31,
                    6 => 0x39,
                    7 => 0x85,
                    8 => 0x89,
                    _ => return None,
                };
                out.extend_from_slice(&[rex(1, src, 0, dst), opc, modrm_rr(src, dst)]);
            }
            Some(out)
        }
        X64Case::Ri(op, dst, imm) if (0..=15).contains(&dst) && fits_i32(imm) => {
            let ext = match op {
                9 => 0,
                10 => 5,
                11 => 7,
                12 => 4,
                13 => 6,
                _ => return None,
            };
            out.push(rex(1, 0, 0, dst));
            if fits_i8(imm) {
                out.extend_from_slice(&[0x83, modrm_rr(ext, dst), (imm & 0xFF) as u8]);
            } else {
                out.extend_from_slice(&[0x81, modrm_rr(ext, dst)]);
                push_u32_le(&mut out, imm);
            }
            Some(out)
        }
        X64Case::JmpRel32(disp) if fits_i32(disp) => {
            out.push(0xE9);
            push_u32_le(&mut out, disp);
            Some(out)
        }
        X64Case::JccRel32(cc, disp) if (0..=15).contains(&cc) && fits_i32(disp) => {
            out.extend_from_slice(&[0x0F, 0x80 + cc as u8]);
            push_u32_le(&mut out, disp);
            Some(out)
        }
        X64Case::CallRel32(disp) if fits_i32(disp) => {
            out.push(0xE8);
            push_u32_le(&mut out, disp);
            Some(out)
        }
        X64Case::Movabs(dst, imm) if (0..=15).contains(&dst) => {
            out.extend_from_slice(&[rex(1, 0, 0, dst), 0xB8 + (dst & 7) as u8]);
            out.extend_from_slice(&(imm as u64).to_le_bytes());
            Some(out)
        }
        X64Case::SibLoad(d, b, i, s, disp) => {
            rust_enc_sib(&mut out, d, b, i, s, disp).then_some(out)
        }
        _ => None,
    }
}

fn build_x64_valid_cases(rng: &mut SeedRng, cases: &mut Vec<X64Case>) {
    let rr_ops = [0, 1, 2, 3, 4, 5, 6, 7, 8];
    for i in 0..32 {
        cases.push(X64Case::Rr(
            rr_ops[i % rr_ops.len()],
            rng.range_i64(0, 15),
            rng.range_i64(0, 15),
        ));
    }
    let ri_edges = [
        -2_147_483_648,
        -129,
        -128,
        -1,
        0,
        1,
        127,
        128,
        2_147_483_647,
    ];
    let ri_ops = [9, 10, 11, 12, 13];
    for (i, &imm) in ri_edges.iter().enumerate() {
        cases.push(X64Case::Ri(ri_ops[i % ri_ops.len()], (i % 16) as i64, imm));
    }
    for i in 0..16 {
        cases.push(X64Case::Ri(
            ri_ops[i % ri_ops.len()],
            rng.range_i64(0, 15),
            rng.range_i64(-100_000, 100_000),
        ));
    }
    let rel32 = [
        -2_147_483_648,
        -32768,
        -129,
        -128,
        -1,
        0,
        1,
        127,
        128,
        32767,
        2_147_483_647,
    ];
    for (i, &disp) in rel32.iter().enumerate() {
        cases.push(X64Case::JmpRel32(disp));
        cases.push(X64Case::JccRel32((i % 16) as i64, disp));
        cases.push(X64Case::CallRel32(disp));
    }
    for i in 0..12 {
        cases.push(X64Case::Movabs((i % 16) as i64, rng.next_u64() as i64));
    }
    let sib_disps = [0, -128, 127, -129, 128, -2_147_483_648, 2_147_483_647];
    for i in 0..14 {
        let mut idx = rng.range_i64(0, 15);
        if idx == 4 {
            idx = 5;
        }
        let base = if i % 3 == 0 { 5 } else { rng.range_i64(0, 15) };
        cases.push(X64Case::SibLoad(
            rng.range_i64(0, 15),
            base,
            idx,
            (i % 4) as i64,
            sib_disps[i % sib_disps.len()],
        ));
    }
}

fn push_x64_bad_cases(cases: &mut Vec<X64Case>) {
    cases.extend_from_slice(&[
        X64Case::Bad(62, 0, 0, 0, 2_147_483_648, 0),
        X64Case::Bad(62, 0, 0, 0, -2_147_483_649, 0),
        X64Case::Bad(63, 0, 0, 0, 2_147_483_648, 0),
        X64Case::Bad(63, 0, 0, 0, -2_147_483_649, 0),
        X64Case::Bad(63, 0, 0, 16, 0, 0),
        X64Case::Bad(63, 0, 0, -1, 0, 0),
        X64Case::Bad(64, 0, 0, 0, 2_147_483_648, 0),
        X64Case::Bad(64, 0, 0, 0, -2_147_483_649, 0),
        X64Case::Bad(9, 0, 0, 0, 0, 2_147_483_648),
        X64Case::Bad(9, 0, 0, 0, 0, -2_147_483_649),
        X64Case::Bad(0, 16, 0, 0, 0, 0),
        X64Case::Bad(0, -1, 0, 0, 0, 0),
        X64Case::Bad(0, 0, 16, 0, 0, 0),
        X64Case::Bad(20, 0, 0, 0, 0, 64),
        X64Case::Bad(20, 0, 0, 0, 0, -1),
        X64Case::Bad(36, 0, 0, 0, 2_147_483_648, 0),
        X64Case::Bad(24, 0, 0, 0, 0, 2_147_483_648),
        X64Case::Bad(25, 1, 0, 0, 0, 1),
        X64Case::Bad(999, 0, 0, 0, 0, 0),
        X64Case::Bad(-7, 0, 0, 0, 0, 0),
    ]);
}

fn emit_zed_case_call(out: &mut String, idx: usize, c: X64Case) {
    let args = match c {
        X64Case::Rr(op, dst, src) => format!("{op}, {dst}, {src}, 0, 0, 0, 0, 0"),
        X64Case::Ri(op, dst, imm) => format!("{op}, {dst}, 0, 0, 0, 0, 0, {imm}"),
        X64Case::JmpRel32(disp) => format!("62, 0, 0, 0, 0, 0, {disp}, 0"),
        X64Case::JccRel32(cc, disp) => format!("63, 0, 0, 0, 0, {cc}, {disp}, 0"),
        X64Case::CallRel32(disp) => format!("64, 0, 0, 0, 0, 0, {disp}, 0"),
        X64Case::Movabs(dst, imm) => format!("23, {dst}, 0, 0, 0, 0, 0, {imm}"),
        X64Case::SibLoad(d, b, i, s, disp) => format!("36, {d}, {b}, {i}, {s}, 0, {disp}, 0"),
        X64Case::Bad(op, dst, src, cc, disp, imm) => {
            format!("{op}, {dst}, {src}, 0, 0, {cc}, {disp}, {imm}")
        }
    };
    let next = idx + 1;
    let _ = writeln!(out, "  st_{next} = step_case(st_{idx}, mk_inst({args}));");
}

const X64_ZED_PRELUDE: &str = r#"
import branch_relax.{test_x64_branch_relax_cascading_chain, test_x64_branch_relax_exact_boundaries, test_x64_branch_relax_missing_label_fail_closed, x64_bbuf_jcc, x64_bbuf_jmp, x64_bbuf_label, x64_bbuf_new, x64_bbuf_push_nops, x64_relax_and_emit, verify_x64_relaxed};
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{X64Inst, mk_inst, x64_inst_eq};
"#;

const X64_ZED_HELPERS: &str = r#"
struct FuzzSt { h: int, ok: int, rej: int, rt_fail: int }

step_case(st: FuzzSt, ins: X64Inst) -> FuzzSt = match encode_inst(ins) {
  #invalidInst -> st with { h = h_step(st.h, -1), rej = st.rej + 1 },
  bs -> {
    rt_ok = match decode_inst(bs, 0) {
      #decodeError -> false,
      dec -> dec.next_off == bs.len && x64_inst_eq(dec.inst, ins),
    };
    st with {
      h = h_bytes(st.h, bs),
      ok = st.ok + 1,
      rt_fail = if rt_ok then st.rt_fail else st.rt_fail + 1,
    }
  },
};

check_rel8_edges() -> int {
  b_in = x64_bbuf_label(x64_bbuf_push_nops(x64_bbuf_jmp(x64_bbuf_new(1), 0), 127), 0);
  b_out = x64_bbuf_label(x64_bbuf_push_nops(x64_bbuf_jmp(x64_bbuf_new(1), 0), 128), 0);
  b_neg_in = x64_bbuf_jmp(x64_bbuf_push_nops(x64_bbuf_label(x64_bbuf_new(1), 0), 126), 0);
  b_neg_out = x64_bbuf_jmp(x64_bbuf_push_nops(x64_bbuf_label(x64_bbuf_new(1), 0), 127), 0);
  b_jcc_out = x64_bbuf_label(x64_bbuf_push_nops(x64_bbuf_jcc(x64_bbuf_new(1), 4, 0), 128), 0);
  ok1 = match x64_relax_and_emit(b_in) { #invalidBranch -> false, r -> r.short_count == 1 && verify_x64_relaxed(b_in, r) };
  ok2 = match x64_relax_and_emit(b_out) { #invalidBranch -> false, r -> r.long_count == 1 && verify_x64_relaxed(b_out, r) };
  ok3 = match x64_relax_and_emit(b_neg_in) { #invalidBranch -> false, r -> r.short_count == 1 && verify_x64_relaxed(b_neg_in, r) };
  ok4 = match x64_relax_and_emit(b_neg_out) { #invalidBranch -> false, r -> r.long_count == 1 && verify_x64_relaxed(b_neg_out, r) };
  ok5 = match x64_relax_and_emit(b_jcc_out) { #invalidBranch -> false, r -> r.long_count == 1 && verify_x64_relaxed(b_jcc_out, r) };
  ok6 = test_x64_branch_relax_exact_boundaries()
    && test_x64_branch_relax_cascading_chain()
    && test_x64_branch_relax_missing_label_fail_closed();
  if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 then 1 else 0
}

run_corpus() -> FuzzSt {
  st_0 = FuzzSt(h: 0, ok: 0, rej: 0, rt_fail: 0);
"#;

pub fn run_x64_adversarial_fuzz() -> TestRes {
    let mut rng = SeedRng::new(X64_SEED);
    let mut cases = Vec::with_capacity(136);
    build_x64_valid_cases(&mut rng, &mut cases);
    push_x64_bad_cases(&mut cases);
    assert!(
        cases.len() >= 120,
        "need >= 120 x64 cases, got {}",
        cases.len()
    );
    let (mut want_hash, mut want_ok, mut want_rej) = (0i64, 0i64, 0i64);
    for &c in &cases {
        if let Some(bytes) = rust_encode_x64(c) {
            want_hash = hash_bytes(want_hash, &bytes);
            want_ok += 1;
        } else {
            want_hash = hash_step(want_hash, -1);
            want_rej += 1;
        }
    }
    let mut src = String::with_capacity(16 * 1024);
    src.push_str(X64_ZED_PRELUDE);
    src.push_str(ZED_HASH_HELPERS);
    src.push_str(X64_ZED_HELPERS);
    for (idx, &c) in cases.iter().enumerate() {
        emit_zed_case_call(&mut src, idx, c);
    }
    let last_st = cases.len();
    let _ = writeln!(src, "  st_{last_st}");
    src.push_str(
        "}\ncheck_hash() -> int = run_corpus().h;\n\
         check_counts() -> int { st = run_corpus(); st.ok * 1000000 + st.rej * 1000 + st.rt_fail }\n\
         main() -> int = check_rel8_edges();\n",
    );
    let (jit, syms) = compile_backend_jit(
        "x64_full",
        "x64_fuzz",
        &src,
        &["check_hash", "check_counts", "check_rel8_edges"],
    )?;
    let got_hash = call_jit_i64_clean("x64_hash", &jit, syms[0], &[])?;
    let packed = call_jit_i64_clean("x64_counts", &jit, syms[1], &[])?;
    let rel8_ok = call_jit_i64_clean("x64_rel8", &jit, syms[2], &[])?;
    assert_eq!(packed % 1_000, 0, "x64 decode(encode(i)) != i failures");
    assert_eq!(packed / 1_000_000, want_ok, "x64 accepted count mismatch");
    assert_eq!(
        (packed / 1_000) % 1_000,
        want_rej,
        "x64 reject count mismatch"
    );
    assert_eq!(
        got_hash, want_hash,
        "x64 Rust-vs-Zed exact byte digest mismatch"
    );
    assert_eq!(rel8_ok, 1, "x64 rel8/rel32 branch relaxation check failed");
    eprintln!(
        "[wave46-x64] {} cases PASS (ok={}, rej={}, rt_fail=0, rel8/rel32=PASS, hash={})",
        cases.len(),
        want_ok,
        want_rej,
        got_hash
    );
    Ok(())
}
