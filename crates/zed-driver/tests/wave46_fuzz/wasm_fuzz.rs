//! Adversarial differential fuzzer for `zed/backend/wasm_full/`:
//! - 100+ deterministic adversarial LEB128 (`u32`, `s32`, `s64`) encodings at exact
//!   7-bit/32-bit/64-bit boundary edges, out-of-range fail-closed `#lebBoundsError`,
//!   overlong/truncated `#lebDecodeError`, section framing, and `parse_wasm_module_meta`
//!   valid & malformed module rejection.
//! - Verifies `decode(encode(v)) == v` round-trips, zero panics, and exact byte-for-byte
//!   parity against an independent Rust LEB128 reference encoder.

use std::fmt::Write as _;

use super::harness::{
    SeedRng, TestRes, ZED_HASH_HELPERS, call_jit_i64_clean, compile_backend_jit, hash_bytes,
    hash_step,
};

const WASM_SEED: u64 = 0x5A45_4450_4C46_4603;

#[derive(Clone, Copy)]
enum LebCase {
    U32(i64),
    S32(i64),
    S64(i64),
}

fn rust_encode_uleb(mut v: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(10);
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
    out
}

fn rust_encode_sleb(mut v: i64) -> Vec<u8> {
    let mut out = Vec::with_capacity(10);
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
    out
}

fn rust_eval_leb(c: LebCase) -> Option<Vec<u8>> {
    match c {
        LebCase::U32(v) if (0..=4_294_967_295).contains(&v) => Some(rust_encode_uleb(v as u64)),
        LebCase::S32(v) if (-2_147_483_648..=2_147_483_647).contains(&v) => {
            Some(rust_encode_sleb(v))
        }
        LebCase::S64(v) => Some(rust_encode_sleb(v)),
        _ => None,
    }
}

fn build_wasm_corpus() -> Vec<LebCase> {
    let mut rng = SeedRng::new(WASM_SEED);
    let mut cases = Vec::with_capacity(108);
    let u32_edges = [
        -1,
        0,
        1,
        127,
        128,
        16_383,
        16_384,
        2_097_151,
        2_097_152,
        268_435_455,
        268_435_456,
        4_294_967_295,
        4_294_967_296,
        -1_000_000,
    ];
    for &v in &u32_edges {
        cases.push(LebCase::U32(v));
    }
    for _ in 0..24 {
        cases.push(LebCase::U32(rng.range_i64(0, 4_294_967_295)));
    }
    let s32_edges = [
        -2_147_483_649,
        -2_147_483_648,
        -134_217_729,
        -134_217_728,
        -8_193,
        -8_192,
        -65,
        -64,
        -1,
        0,
        1,
        63,
        64,
        8_191,
        8_192,
        134_217_727,
        134_217_728,
        2_147_483_647,
        2_147_483_648,
    ];
    for &v in &s32_edges {
        cases.push(LebCase::S32(v));
    }
    for _ in 0..24 {
        cases.push(LebCase::S32(rng.range_i64(-2_147_483_648, 2_147_483_647)));
    }
    let s64_edges = [
        i64::MIN + 1,
        -1_000_000_000_000,
        -65_536,
        -64,
        -1,
        0,
        63,
        65_535,
        1_000_000_000_000,
        i64::MAX,
    ];
    for &v in &s64_edges {
        cases.push(LebCase::S64(v));
    }
    for _ in 0..17 {
        let mut v = rng.next_u64() as i64;
        if v == i64::MIN {
            v += 1;
        }
        cases.push(LebCase::S64(v));
    }
    cases
}

const WASM_ZED_PRELUDE: &str = r#"
import leb128.{append_bytes, decode_sleb32, decode_sleb64, decode_uleb32, encode_sleb32, encode_sleb64, encode_uleb32};
import sections.{emit_function_section, emit_type_section, encode_func_type, frame_section, wasm_core_header};
import validate_mod.{parse_wasm_module_meta};
"#;

const WASM_ZED_BODY: &str = r#"
struct WasmSt { h: int, ok: int, rej: int, rt_fail: int }

step_u32(st: WasmSt, v: int) -> WasmSt = match encode_uleb32(v) {
  #lebBoundsError -> st with { h = h_step(st.h, -1), rej = st.rej + 1 },
  bs -> {
    rt_ok = match decode_uleb32(bs, 0) {
      #lebDecodeError -> false,
      d -> d.value == v && d.next_pos == bs.len,
    };
    st with { h = h_bytes(st.h, bs), ok = st.ok + 1, rt_fail = if rt_ok then st.rt_fail else st.rt_fail + 1 }
  },
};

step_s32(st: WasmSt, v: int) -> WasmSt = match encode_sleb32(v) {
  #lebBoundsError -> st with { h = h_step(st.h, -1), rej = st.rej + 1 },
  bs -> {
    rt_ok = match decode_sleb32(bs, 0) {
      #lebDecodeError -> false,
      d -> d.value == v && d.next_pos == bs.len,
    };
    st with { h = h_bytes(st.h, bs), ok = st.ok + 1, rt_fail = if rt_ok then st.rt_fail else st.rt_fail + 1 }
  },
};

step_s64(st: WasmSt, v: int) -> WasmSt = match encode_sleb64(v) {
  #lebBoundsError -> st with { h = h_step(st.h, -1), rej = st.rej + 1 },
  bs -> {
    rt_ok = match decode_sleb64(bs, 0) {
      #lebDecodeError -> false,
      d -> d.value == v && d.next_pos == bs.len,
    };
    st with { h = h_bytes(st.h, bs), ok = st.ok + 1, rt_fail = if rt_ok then st.rt_fail else st.rt_fail + 1 }
  },
};

check_wasm_adversarial_modules() -> int {
  hdr = wasm_core_header();
  m_valid = parse_wasm_module_meta(hdr);
  bad_hdr = parse_wasm_module_meta([0, 97, 115, 108, 1, 0, 0, 0]);
  bad_trunc = parse_wasm_module_meta(append_bytes(hdr, [1, 10, 0]));
  bad_sec = parse_wasm_module_meta(append_bytes(hdr, [99, 0]));
  bad_order = parse_wasm_module_meta(append_bytes(append_bytes(hdr, emit_function_section([0])), emit_type_section(1, encode_func_type([], []))));
  overlong_u32 = match decode_uleb32([128, 128, 128, 128, 128, 0], 0) { #lebDecodeError -> true, _ -> false };
  trunc_leb = match decode_sleb32([128, 128], 0) { #lebDecodeError -> true, _ -> false };
  sec_ok = match frame_section(1, [0]) { #wasmSectionBounds -> false, bs -> bs.len == 3 };
  if m_valid.ok && !bad_hdr.ok && !bad_trunc.ok && !bad_sec.ok && !bad_order.ok && overlong_u32 && trunc_leb && sec_ok then 1 else 0
}

run_wasm_corpus() -> WasmSt {
  st_0 = WasmSt(h: 0, ok: 0, rej: 0, rt_fail: 0);
"#;

pub fn run_wasm_adversarial_fuzz() -> TestRes {
    let cases = build_wasm_corpus();
    assert!(
        cases.len() >= 100,
        "need >= 100 wasm cases, got {}",
        cases.len()
    );
    let (mut want_hash, mut want_ok, mut want_rej) = (0i64, 0i64, 0i64);
    for &c in &cases {
        if let Some(bytes) = rust_eval_leb(c) {
            want_hash = hash_bytes(want_hash, &bytes);
            want_ok += 1;
        } else {
            want_hash = hash_step(want_hash, -1);
            want_rej += 1;
        }
    }
    let mut src = String::with_capacity(16 * 1024);
    src.push_str(WASM_ZED_PRELUDE);
    src.push_str(ZED_HASH_HELPERS);
    src.push_str(WASM_ZED_BODY);
    for (idx, &c) in cases.iter().enumerate() {
        let next = idx + 1;
        match c {
            LebCase::U32(v) => {
                let _ = writeln!(src, "  st_{next} = step_u32(st_{idx}, {v});");
            }
            LebCase::S32(v) => {
                let _ = writeln!(src, "  st_{next} = step_s32(st_{idx}, {v});");
            }
            LebCase::S64(v) => {
                let _ = writeln!(src, "  st_{next} = step_s64(st_{idx}, {v});");
            }
        }
    }
    let last_st = cases.len();
    let _ = writeln!(src, "  st_{last_st}");
    src.push_str(
        "}\ncheck_wasm_hash() -> int = run_wasm_corpus().h;\n\
         check_wasm_counts() -> int { st = run_wasm_corpus(); st.ok * 1000000 + st.rej * 1000 + st.rt_fail }\n\
         main() -> int = check_wasm_adversarial_modules();\n",
    );
    let (jit, syms) = compile_backend_jit(
        "wasm_full",
        "wasm_fuzz",
        &src,
        &[
            "check_wasm_hash",
            "check_wasm_counts",
            "check_wasm_adversarial_modules",
        ],
    )?;
    let got_hash = call_jit_i64_clean("wasm_hash", &jit, syms[0], &[])?;
    let packed = call_jit_i64_clean("wasm_counts", &jit, syms[1], &[])?;
    let mod_ok = call_jit_i64_clean("wasm_mods", &jit, syms[2], &[])?;
    assert_eq!(packed % 1_000, 0, "wasm LEB128 round-trip failures");
    assert_eq!(packed / 1_000_000, want_ok, "wasm accepted count mismatch");
    assert_eq!(
        (packed / 1_000) % 1_000,
        want_rej,
        "wasm reject count mismatch"
    );
    assert_eq!(
        got_hash, want_hash,
        "wasm Rust-vs-Zed exact byte digest mismatch"
    );
    assert_eq!(
        mod_ok, 1,
        "wasm adversarial module/section validation failed"
    );
    eprintln!(
        "[wave46-wasm] {} cases PASS (ok={}, rej={}, rt_fail=0, mod_checks=PASS, hash={})",
        cases.len(),
        want_ok,
        want_rej,
        got_hash
    );
    Ok(())
}
