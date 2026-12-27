#!/usr/bin/env node
// Real-compiler taint / `#untrusted` / `@cryptosafe` fuzz oracle (w132_11, addressing audit finding D178).
//
// Generates 50 deterministic positive & negative Zed v0.9.1 programs (24 must-pass, 26 must-reject)
// spanning `@cryptosafe` constant-time rules, unbounded secret integer width checks, `#untrusted`
// parameter/return/binding/sink propagation, `@sanitizer` boundaries, and `without taint` refusal.
// Every case is compiled by a REAL `zedc check` subprocess and verified against exact diagnostic
// codes (zero fake text-search certificates). Includes a fail-closed meta-oracle negative control
// proving that a permissive or wrong-diagnostic checker cannot pass certification.

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");

function parseArgs(argv) {
  let seed = 20261227;
  let zedcArg = process.env.ZEDC || "";
  let jsonOut = false;
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--seed" && i + 1 < argv.length) {
      seed = Number.parseInt(argv[i + 1], 10);
      i += 1;
    } else if (a === "--zedc" && i + 1 < argv.length) {
      zedcArg = argv[i + 1];
      i += 1;
    } else if (a === "--json") {
      jsonOut = true;
    }
  }
  if (!Number.isInteger(seed) || seed <= 0) {
    throw new Error(`Invalid --seed value: ${seed}`);
  }
  return { seed, zedcArg, jsonOut };
}

function canExecuteZedc(binPath) {
  if (!binPath) return false;
  const res = spawnSync(binPath, ["--version"], { encoding: "utf8" });
  return !res.error && res.status === 0;
}

function resolveZedc(zedcArg) {
  const candidates = [];
  if (zedcArg) candidates.push(zedcArg);
  candidates.push(
    "/working_dir/zedc",
    "/working_dir/stage2_latest",
    path.join(repoRoot, "build/zedc"),
    path.join(repoRoot, "zedc"),
    "zedc",
  );
  for (const cand of candidates) {
    if (canExecuteZedc(cand)) return cand;
  }
  throw new Error(
    `No executable zedc binary found (checked: ${candidates.join(", ")}). Pass --zedc <path> or set ZEDC.`,
  );
}

function makeRng(initialSeed) {
  let s = initialSeed & 0x7fffffff;
  if (s <= 0) s = 1;
  return {
    nextInt() {
      s = (Math.imul(s, 1103515245) + 12345) & 0x7fffffff;
      return s === 0 ? 1 : s;
    },
    range(lo, hi) {
      const span = hi - lo + 1;
      return lo + (this.nextInt() % span);
    },
  };
}

function buildCorpus(seed) {
  const rng = makeRng(seed);
  const k1 = rng.range(3, 19);
  const k2 = rng.range(1, 7);
  const loopN = rng.range(4, 12);
  const tagNum = rng.range(10, 99);
  const pfx = `pfx_${tagNum}_`;

  /** @type {Array<{id: string, axis: string, expect: "pass"|"reject", acceptedDiags: string[], source: string}>} */
  const cases = [
    // =========================================================================
    // POSITIVE @cryptosafe CASES (12) — MUST PASS (rc === 0)
    // =========================================================================
    {
      id: "pos_cs_01_ct_select_u8",
      axis: "cryptosafe_branchless",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_sel(
    flag: int[0..=1] with taint(#secret),
    a: int[0..=255] with taint(#secret),
    b: int[0..=255] with taint(#secret),
) -> int {
    mask = 0 - bitAnd(flag, 1);
    bitOr(bitAnd(mask, a), bitAnd(bitXor(mask, -1), b))
}
`,
    },
    {
      id: "pos_cs_02_ct_cswap_u8",
      axis: "cryptosafe_branchless",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_cswap(
    sw: int[0..=1] with taint(#secret),
    a: int[0..=255] with taint(#secret),
    b: int[0..=255] with taint(#secret),
) -> (int[0..=255], int[0..=255]) {
    mask = 0 - bitAnd(sw, 1);
    diff = bitAnd(mask, bitXor(a, b));
    (bitAnd(bitXor(a, diff), 255), bitAnd(bitXor(b, diff), 255))
}
`,
    },
    {
      id: "pos_cs_03_ct_eq_u8",
      axis: "cryptosafe_branchless",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_eq(x: int[0..=255] with taint(#secret), y: int[0..=255] with taint(#secret)) -> int {
    d = bitXor(x, y);
    d1 = bitOr(d, shr(d, 4));
    d2 = bitOr(d1, shr(d1, 2));
    d3 = bitOr(d2, shr(d2, 1));
    bitXor(bitAnd(d3, 1), 1)
}
`,
    },
    {
      id: "pos_cs_04_bounded_xor_and_or",
      axis: "cryptosafe_width",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_bitmix(a: int[0..=255] with taint(#secret), b: int[0..=255] with taint(#secret)) -> int {
    t = bitXor(a, b);
    bitAnd(bitOr(t, ${k1}), 255)
}
`,
    },
    {
      id: "pos_cs_05_public_const_shift",
      axis: "cryptosafe_shift",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_rot_mix(k: int[0..=255] with taint(#secret)) -> int {
    lo = shr(k, ${k2});
    hi = bitAnd(shl(k, 1), 255);
    bitXor(lo, hi)
}
`,
    },
    {
      id: "pos_cs_06_public_bound_loop",
      axis: "cryptosafe_loop",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_fixed_loop(k: int[0..=255] with taint(#secret)) -> int = loop t {
    initial .x = 0;
    while t < ${loopN};
    x' = bitAnd(bitXor(x, k) + ${k1}, 255);
}.x;
`,
    },
    {
      id: "pos_cs_07_ct_mix4_rounds",
      axis: "cryptosafe_width",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_mix4(
    k: int[0..=255] with taint(#secret),
    m0: int[0..=255],
    m1: int[0..=255],
) -> int {
    s0 = bitAnd(bitXor(k, m0) * ${k1} + 5, 255);
    bitAnd(bitXor(s0, m1) * ${k1} + 5, 255)
}
`,
    },
    {
      id: "pos_cs_08_struct_public_field_branch",
      axis: "cryptosafe_struct",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
struct KeyBox { tag: int[0..=255], secret_byte: int[0..=255] with taint(#secret) }
@cryptosafe
ct_tag_check(b: KeyBox) -> int = if b.tag == ${k1} { 1 } else { 0 };
`,
    },
    {
      id: "pos_cs_09_public_table_index_with_secret_xor",
      axis: "cryptosafe_index",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_pub_lookup(tbl: [int], pub_idx: int[0..=3], k: int[0..=255] with taint(#secret)) -> int {
    v = tbl[pub_idx] else #outOfBounds -> 0;
    bitAnd(bitXor(bitAnd(v, 255), k), 255)
}
`,
    },
    {
      id: "pos_cs_10_multi_interval_membership",
      axis: "cryptosafe_branchless",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_ctrl_check(b: int[0..=255] with taint(#secret)) -> bool = b is int[0..<32, 92, 127];
`,
    },
    {
      id: "pos_cs_11_interproc_ct_helper",
      axis: "cryptosafe_interproc",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_mask_byte(x: int[0..=255] with taint(#secret)) -> int = bitXor(x, ${k1});
@cryptosafe
ct_wrap(k: int[0..=255] with taint(#secret)) -> int = ct_mask_byte(k);
`,
    },
    {
      id: "pos_cs_12_dead_secret_index_pruned",
      axis: "cryptosafe_index",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@cryptosafe
ct_dead_idx(tbl: [int], k: int[0..=3] with taint(#secret)) -> int = if false {
    tbl[k] else #outOfBounds -> 0
} else { 0 };
`,
    },

    // =========================================================================
    // POSITIVE TAINT / #untrusted / @sanitizer CASES (12) — MUST PASS (rc === 0)
    // =========================================================================
    {
      id: "pos_tnt_13_sanitizer_to_clean_param",
      axis: "taint_sanitizer",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@sanitizer
clean_txt(raw: Utf8String) -> Utf8String with taint(#clean) = if raw.len == 0 { "empty" } else { raw };
consume_clean(s: Utf8String with taint(#clean)) -> int = s.len;
run(q: Utf8String with taint(#untrusted)) -> int = consume_clean(clean_txt(q));
`,
    },
    {
      id: "pos_tnt_14_sanitizer_to_clean_return",
      axis: "taint_sanitizer",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@sanitizer
clean_txt(raw: Utf8String) -> Utf8String with taint(#clean) = "${pfx}" ++ raw;
render(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = clean_txt(q);
`,
    },
    {
      id: "pos_tnt_15_sanitizer_to_stdout_sink",
      axis: "taint_sink",
      expect: "pass",
      acceptedDiags: [],
      source: `@sanitizer
clean_txt(raw: Utf8String) -> Utf8String with taint(#clean) = raw;
send_clean(m: MainArgs, q: Utf8String with taint(#untrusted)) -> int {
    c = clean_txt(q);
    m.stdout <- c;
    0
}
`,
    },
    {
      id: "pos_tnt_16_preserve_untrusted_return",
      axis: "taint_return",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
echo_raw(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#untrusted) = q;
`,
    },
    {
      id: "pos_tnt_17_preserve_untrusted_concat_return",
      axis: "taint_return",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
wrap_raw(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#untrusted) = "${pfx}" ++ q;
`,
    },
    {
      id: "pos_tnt_18_clean_to_clean_passthrough",
      axis: "taint_param",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
consume_clean(s: Utf8String with taint(#clean)) -> int = s.len;
fwd_clean(s: Utf8String with taint(#clean)) -> int = consume_clean(s);
`,
    },
    {
      id: "pos_tnt_19_local_untrusted_binding",
      axis: "taint_binding",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
keep_raw(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#untrusted) {
    tmp: Utf8String with taint(#untrusted) = q;
    tmp
}
`,
    },
    {
      id: "pos_tnt_20_interproc_untrusted_param",
      axis: "taint_param",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
raw_len(s: Utf8String with taint(#untrusted)) -> int = s.len;
measure(q: Utf8String with taint(#untrusted)) -> int = raw_len(q);
`,
    },
    {
      id: "pos_tnt_21_sanitizer_branch_norm",
      axis: "taint_sanitizer",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@sanitizer
norm_id(raw: Utf8String) -> Utf8String with taint(#clean) = if raw.len > 32 { "trunc" } else { raw };
sqlQuery(s: Utf8String) -> Utf8String = s;
exec_safe(q: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(norm_id(q));
`,
    },
    {
      id: "pos_tnt_22_two_stage_concat_then_sanitize",
      axis: "taint_sanitizer",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
@sanitizer
scrub(raw: Utf8String) -> Utf8String with taint(#clean) = raw;
consume_clean(s: Utf8String with taint(#clean)) -> int = s.len;
pipeline(q: Utf8String with taint(#untrusted)) -> int {
    tagged = "${pfx}" ++ q;
    consume_clean(scrub(tagged))
}
`,
    },
    {
      id: "pos_tnt_23_preserve_secret_return",
      axis: "taint_return",
      expect: "pass",
      acceptedDiags: [],
      source: `PortCaps = [];
keep_secret(k: int[0..=255] with taint(#secret)) -> int with taint(#secret) = k;
`,
    },
    {
      id: "pos_tnt_24_clean_literal_to_stdout",
      axis: "taint_sink",
      expect: "pass",
      acceptedDiags: [],
      source: `send_const(m: MainArgs) -> int {
    m.stdout <- "${pfx}ok";
    0
}
`,
    },

    // =========================================================================
    // NEGATIVE @cryptosafe CASES (14) — MUST REJECT WITH EXACT DIAGNOSTIC
    // =========================================================================
    {
      id: "neg_cs_25_unbounded_int_add",
      axis: "cryptosafe_width",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_UNBOUNDED_INT"],
      source: `PortCaps = [];
@cryptosafe
bad_add(a: int with taint(#secret), b: int with taint(#secret)) -> int = a + b;
`,
    },
    {
      id: "neg_cs_26_unbounded_int_mul",
      axis: "cryptosafe_width",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_UNBOUNDED_INT"],
      source: `PortCaps = [];
@cryptosafe
bad_mul(a: int with taint(#secret), b: int with taint(#secret)) -> int = a * b;
`,
    },
    {
      id: "neg_cs_27_unbounded_int_bitxor_d178",
      axis: "cryptosafe_width",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_UNBOUNDED_INT"],
      source: `PortCaps = [];
@cryptosafe
bad_xor(a: int with taint(#secret), b: int with taint(#secret)) -> int = bitXor(a, b);
`,
    },
    {
      id: "neg_cs_28_unbounded_int_sub",
      axis: "cryptosafe_width",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_UNBOUNDED_INT"],
      source: `PortCaps = [];
@cryptosafe
bad_sub(a: int with taint(#secret), b: int with taint(#secret)) -> int = a - b;
`,
    },
    {
      id: "neg_cs_29_unbounded_int_index",
      axis: "cryptosafe_width",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_UNBOUNDED_INT", "E_CRYPTOSAFE_SECRET_INDEX"],
      source: `PortCaps = [];
@cryptosafe
bad_unbounded_idx(tbl: [int], k: int with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;
`,
    },
    {
      id: "neg_cs_30_bounded_secret_index",
      axis: "cryptosafe_index",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_INDEX", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_idx(tbl: [int], k: int[0..=3] with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;
`,
    },
    {
      id: "neg_cs_31_bounded_secret_loop",
      axis: "cryptosafe_loop",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_LOOP", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_loop(k: int[0..=15] with taint(#secret)) -> int = loop t {
    initial .x = 0;
    while t < k;
    x' = x + 1;
}.x;
`,
    },
    {
      id: "neg_cs_32_bounded_secret_div",
      axis: "cryptosafe_div",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_DIV", "E_CRYPTOSAFE_UNBOUNDED_INT", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_div(a: int[1..=255] with taint(#secret), b: int[1..=255] with taint(#secret)) -> int = a div b;
`,
    },
    {
      id: "neg_cs_33_bounded_secret_mod",
      axis: "cryptosafe_div",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_DIV", "E_CRYPTOSAFE_UNBOUNDED_INT", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_mod(a: int[1..=255] with taint(#secret), b: int[1..=255] with taint(#secret)) -> int = a mod b;
`,
    },
    {
      id: "neg_cs_34_bounded_secret_shl",
      axis: "cryptosafe_shift",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_SHIFT", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_shl(a: int[0..=255] with taint(#secret), s: int[0..=7] with taint(#secret)) -> int = shl(a, s);
`,
    },
    {
      id: "neg_cs_35_bounded_secret_shr",
      axis: "cryptosafe_shift",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_SHIFT", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_shr(a: int[0..=255] with taint(#secret), s: int[0..=7] with taint(#secret)) -> int = shr(a, s);
`,
    },
    {
      id: "neg_cs_36_bounded_secret_match",
      axis: "cryptosafe_branch",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_BRANCH", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_match(k: int[0..=2] with taint(#secret)) -> int = match k { 0 -> ${k1}, 1 -> ${k1 + 1}, _ -> 0 };
`,
    },
    {
      id: "neg_cs_37_bounded_secret_branch_alloc",
      axis: "cryptosafe_branch",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_BRANCH", "E_CRYPTOSAFE_SECRET_ALLOC", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
bad_branch_arr(k: int[0..=1] with taint(#secret)) -> [int] = if k == 1 { [${k1}, 2] } else { [3, 4] };
`,
    },
    {
      id: "neg_cs_38_bounded_secret_branch_call",
      axis: "cryptosafe_branch",
      expect: "reject",
      acceptedDiags: ["E_CRYPTOSAFE_SECRET_BRANCH", "CRYPTOSAFE_VIOLATION"],
      source: `PortCaps = [];
@cryptosafe
step(x: int[0..=255]) -> int = x + 1;
@cryptosafe
bad_branch_call(k: int[0..=1] with taint(#secret), x: int[0..=255]) -> int = if k == 1 { step(x) } else { x };
`,
    },

    // =========================================================================
    // NEGATIVE TAINT / #untrusted / without CASES (12) — MUST REJECT WITH EXACT CODE
    // =========================================================================
    {
      id: "neg_tnt_39_untrusted_to_clean_param",
      axis: "taint_param",
      expect: "reject",
      acceptedDiags: ["E_TAINT_PARAM_VIOLATION"],
      source: `PortCaps = [];
clean_len(s: Utf8String with taint(#clean)) -> int = s.len;
bad_call(q: Utf8String with taint(#untrusted)) -> int = clean_len(q);
`,
    },
    {
      id: "neg_tnt_40_untrusted_to_sqlquery",
      axis: "taint_param",
      expect: "reject",
      acceptedDiags: ["E_TAINT_PARAM_VIOLATION", "E_TAINT_SINK_VIOLATION"],
      source: `PortCaps = [];
sqlQuery(s: Utf8String) -> Utf8String = s;
bad_sql(q: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(q);
`,
    },
    {
      id: "neg_tnt_41_derived_concat_to_clean_param",
      axis: "taint_param",
      expect: "reject",
      acceptedDiags: ["E_TAINT_PARAM_VIOLATION"],
      source: `PortCaps = [];
clean_len(s: Utf8String with taint(#clean)) -> int = s.len;
bad_concat(q: Utf8String with taint(#untrusted)) -> int {
    msg = "${pfx}" ++ q;
    clean_len(msg)
}
`,
    },
    {
      id: "neg_tnt_42_untrusted_to_clean_binding",
      axis: "taint_binding",
      expect: "reject",
      acceptedDiags: ["E_TAINT_PARAM_VIOLATION"],
      source: `PortCaps = [];
bad_bind(q: Utf8String with taint(#untrusted)) -> Utf8String {
    clean: Utf8String with taint(#clean) = q;
    clean
}
`,
    },
    {
      id: "neg_tnt_43_derived_concat_to_clean_binding",
      axis: "taint_binding",
      expect: "reject",
      acceptedDiags: ["E_TAINT_PARAM_VIOLATION"],
      source: `PortCaps = [];
bad_bind2(q: Utf8String with taint(#untrusted)) -> Utf8String {
    clean: Utf8String with taint(#clean) = "${pfx}" ++ q;
    clean
}
`,
    },
    {
      id: "neg_tnt_44_untrusted_return_as_clean",
      axis: "taint_return",
      expect: "reject",
      acceptedDiags: ["E_TAINT_RETURN_VIOLATION"],
      source: `PortCaps = [];
bad_ret(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = q;
`,
    },
    {
      id: "neg_tnt_45_derived_concat_return_as_clean",
      axis: "taint_return",
      expect: "reject",
      acceptedDiags: ["E_TAINT_RETURN_VIOLATION"],
      source: `PortCaps = [];
bad_ret_concat(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = "${pfx}" ++ q;
`,
    },
    {
      id: "neg_tnt_46_conditional_untrusted_return_as_clean",
      axis: "taint_return",
      expect: "reject",
      acceptedDiags: ["E_TAINT_RETURN_VIOLATION"],
      source: `PortCaps = [];
bad_ret_cond(flag: bool, q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = if flag {
    q
} else { "safe" };
`,
    },
    {
      id: "neg_tnt_47_without_taint_direct",
      axis: "taint_without",
      expect: "reject",
      acceptedDiags: ["E_FACET_INVALID_WITHOUT", "E_TAINT_NOT_REMOVABLE"],
      source: `PortCaps = [];
bad_strip(s: Utf8String with taint(#untrusted)) -> Utf8String = s without taint;
`,
    },
    {
      id: "neg_tnt_48_without_taint_derived",
      axis: "taint_without",
      expect: "reject",
      acceptedDiags: ["E_FACET_INVALID_WITHOUT", "E_TAINT_NOT_REMOVABLE"],
      source: `PortCaps = [];
bad_strip2(s: Utf8String with taint(#untrusted)) -> Utf8String = ("${pfx}" ++ s) without taint;
`,
    },
    {
      id: "neg_tnt_49_untrusted_push_stdout_sink",
      axis: "taint_sink",
      expect: "reject",
      acceptedDiags: ["E_TAINT_SINK_VIOLATION"],
      source: `bad_sink(m: MainArgs, s: Utf8String with taint(#untrusted)) -> int {
    m.stdout <- s;
    0
}
`,
    },
    {
      id: "neg_tnt_50_derived_untrusted_push_stdout_sink",
      axis: "taint_sink",
      expect: "reject",
      acceptedDiags: ["E_TAINT_SINK_VIOLATION"],
      source: `bad_sink2(m: MainArgs, s: Utf8String with taint(#untrusted)) -> int {
    m.stdout <- ("${pfx}" ++ s);
    0
}
`,
    },
  ];

  return cases;
}

/**
 * Extracts exact diagnostic codes emitted by `zedc check`.
 * Never falls back to text-searching generated source.
 */
function extractObservedDiags(output) {
  const found = new Set();
  const codeRe = /\b(E_(?:CRYPTOSAFE|TAINT|FACET)[A-Z0-9_]*)\b/g;
  for (const m of output.matchAll(codeRe)) {
    found.add(m[1]);
  }
  if (/cryptosafe error:\s*@cryptosafe violation in\s+`[^`]+`/.test(output)) {
    found.add("CRYPTOSAFE_VIOLATION");
  }
  if (/ir_validate rejected @cryptosafe violation in\s+`[^`]+`/.test(output)) {
    found.add("CRYPTOSAFE_VIOLATION");
  }
  return [...found].sort();
}

function evaluateBatch(cases, runner) {
  let truePass = 0;
  let trueReject = 0;
  let falseNegatives = 0;
  let falsePositives = 0;
  let wrongDiag = 0;
  const failures = [];

  for (const tc of cases) {
    const { rc, output } = runner(tc);
    const diags = extractObservedDiags(output);
    if (tc.expect === "pass") {
      if (rc === 0) {
        truePass += 1;
      } else {
        falsePositives += 1;
        failures.push({ id: tc.id, reason: "false_positive", rc, diags, output: output.trim() });
      }
    } else {
      if (rc === 0) {
        falseNegatives += 1;
        failures.push({ id: tc.id, reason: "false_negative", rc, diags, output: output.trim() });
      } else {
        const matched = diags.some((d) => tc.acceptedDiags.includes(d));
        if (matched) {
          trueReject += 1;
        } else {
          wrongDiag += 1;
          failures.push({
            id: tc.id,
            reason: "wrong_diag",
            rc,
            expected: tc.acceptedDiags,
            observed: diags,
            output: output.trim(),
          });
        }
      }
    }
  }

  const certified =
    cases.length >= 40 &&
    falseNegatives === 0 &&
    falsePositives === 0 &&
    wrongDiag === 0 &&
    truePass > 0 &&
    trueReject > 0;

  return {
    total: cases.length,
    truePass,
    trueReject,
    falseNegatives,
    falsePositives,
    wrongDiag,
    certified,
    failures,
  };
}

function runMetaOracleNegativeControls(cases) {
  // 1. Permissive checker (accepts everything -> D178 failure mode): MUST fail certification.
  const permissive = evaluateBatch(cases, () => ({ rc: 0, output: "ok: permissive-stub" }));
  assert.equal(permissive.certified, false, "permissive checker must NOT be certified");
  assert.equal(
    permissive.falseNegatives,
    cases.filter((c) => c.expect === "reject").length,
    "permissive checker must record every reject case as a false negative",
  );

  // 2. Wrong-diagnostic checker (rejects with parse error): MUST fail certification.
  const wrongDiag = evaluateBatch(cases, (tc) =>
    tc.expect === "pass"
      ? { rc: 0, output: "ok" }
      : { rc: 1, output: "parse error: unexpected token" },
  );
  assert.equal(wrongDiag.certified, false, "wrong-diagnostic checker must NOT be certified");
  assert.equal(
    wrongDiag.wrongDiag,
    cases.filter((c) => c.expect === "reject").length,
    "wrong-diagnostic checker must record every reject case as wrong_diag",
  );

  // 3. Over-rejecting checker (rejects positive cases): MUST fail certification.
  const overReject = evaluateBatch(cases, () => ({
    rc: 1,
    output: "check error: E_TAINT_PARAM_VIOLATION: bogus",
  }));
  assert.equal(overReject.certified, false, "over-rejecting checker must NOT be certified");
  assert.equal(
    overReject.falsePositives,
    cases.filter((c) => c.expect === "pass").length,
    "over-rejecting checker must record every pass case as false_positive",
  );
}

function main() {
  const { seed, zedcArg, jsonOut } = parseArgs(process.argv.slice(2));
  const zedcBin = resolveZedc(zedcArg);
  const cases = buildCorpus(seed);
  assert.ok(cases.length >= 40, `Expected >= 40 cases, got ${cases.length}`);

  // Run D178 meta-oracle negative controls first.
  runMetaOracleNegativeControls(cases);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "zed_fuzz_taint_cs_"));
  let report;
  try {
    report = evaluateBatch(cases, (tc) => {
      const filePath = path.join(tmpDir, `${tc.id}.zed`);
      fs.writeFileSync(filePath, tc.source, "utf8");
      const res = spawnSync(zedcBin, ["check", filePath], {
        cwd: repoRoot,
        encoding: "utf8",
      });
      if (res.error) {
        return { rc: -1, output: `spawn error: ${res.error.message}` };
      }
      return { rc: res.status ?? -1, output: `${res.stdout || ""}\n${res.stderr || ""}` };
    });
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  if (jsonOut) {
    console.log(JSON.stringify({ seed, zedcBin, ...report }, null, 2));
  } else {
    console.log(
      `[fuzz_taint_cryptosafe_oracle_rtg] zedc=${zedcBin} seed=${seed} total=${report.total} ` +
        `true_pass=${report.truePass} true_reject=${report.trueReject} ` +
        `fn=${report.falseNegatives} fp=${report.falsePositives} wrong_diag=${report.wrongDiag} ` +
        `certified=${report.certified}`,
    );
    for (const f of report.failures) {
      console.error(`FAIL ${f.id} (${f.reason}): rc=${f.rc} ${JSON.stringify(f)}`);
    }
  }

  if (!report.certified) {
    process.exit(1);
  }
}

main();
