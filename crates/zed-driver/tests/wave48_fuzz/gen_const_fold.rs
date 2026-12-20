//! Category 2 (32 seeded PRNG instances): Constant-fold edge-case differential fuzzer
//! exercising pure-Zed selfhost `opt.deep_part_a_kernels` + `kernel.prim` + `num.int.ops`:
//! - Signed `i64` overflow boundaries (`i64::MAX + 1`, `i64::MIN - 1`, `i64::MIN * -1`, `i64::MIN / -1`)
//!   promoting cleanly to arbitrary-precision `Int` without wraparound or UB
//! - Division-by-zero & modulo-by-zero (`#divByZero` / `#err`)
//! - Euclidean division & modulo (`q * d + r == a`, `0 <= r < |d|`) on negative dividends & divisors
//! - Strength-reduced `compute_fast_div_const_plan` / `fast_div_eval_div` / `fast_div_eval_mod`
//!   parity against exact Euclidean division/modulo
//! - `KnownBits` transfer soundness (`kb_const`, `kb_from_bounds`, `kb_meet`, `kb_transfer_bitop`)
//! - Static `Gamma` arm selection (`static_gamma_arm`, `gamma_prim_tag_is_total_pure`).

use super::harness::{JitRunner, TestRes, link_selfhost_driver, verify_program_4way};
use super::prng::{FuzzProgram, SeedRng};

const CONST_FOLD_AOT_DRIVER_SRC: &str = r#"
import num.int.{int_add, int_as_small, int_from_zed, int_mul, int_sub, int_to_zed};
import num.int.ops.{int_div_euclid, int_rem_positive};
import opt.deep_part_a_kernels.{
  compute_fast_div_const_plan,
  fast_div_eval_div,
  fast_div_eval_mod,
  gamma_prim_tag_is_total_pure,
  kb_const,
  kb_exact,
  kb_from_bounds,
  kb_meet,
  kb_transfer_bitop,
  static_gamma_arm,
};

is_bigint_add(a: int, b: int) -> int {
  match int_as_small(int_add(int_from_zed(a), int_from_zed(b))) {
    #none -> 2,
    _ -> 1,
  }
}

is_bigint_sub(a: int, b: int) -> int {
  match int_as_small(int_sub(int_from_zed(a), int_from_zed(b))) {
    #none -> 2,
    _ -> 1,
  }
}

is_bigint_mul(a: int, b: int) -> int {
  match int_as_small(int_mul(int_from_zed(a), int_from_zed(b))) {
    #none -> 2,
    _ -> 1,
  }
}

eval_euclid_aot(a: int, d: int, want_rem: int) -> int {
  ia = int_from_zed(a);
  id = int_from_zed(d);
  if want_rem == 0 {
    (match int_div_euclid(ia, id) {
      #divByZero -> -999999,
      q -> int_to_zed(q),
    }) else (#nonPositiveModulus | #negativeExponent | #negativeRoot | #nonPositiveDegree | #exponentOverflow | #modulusOverflow | #invalidFloat) -> -999997
  } else {
    (match int_rem_positive(ia, id) {
      #divByZero -> -999999,
      r -> int_to_zed(r),
    }) else (#nonPositiveModulus | #negativeExponent | #negativeRoot | #nonPositiveDegree | #exponentOverflow | #modulusOverflow | #invalidFloat) -> -999997
  }
}

main() -> int {
  dz = eval_euclid_aot(42, 0, 0);
  mz = eval_euclid_aot(42, 0, 1);
  ov_add = is_bigint_add(9223372036854775807, 1);
  ov_sub = is_bigint_sub(-9223372036854775807 - 1, 1);
  ov_mul = is_bigint_mul(-9223372036854775807 - 1, -1);
  ed = eval_euclid_aot(-7, 3, 0);
  em = eval_euclid_aot(-7, 3, 1);
  fdiv_ok = match compute_fast_div_const_plan(117, 7) {
    #none -> false,
    #some(p) -> fast_div_eval_div(p, 100) == 14 && fast_div_eval_mod(p, 100, 7) == 2,
  };
  k_xor = kb_transfer_bitop(#bitXor, kb_const(13), kb_const(27));
  k_rng = kb_from_bounds(13, 27);
  k_mt = kb_meet(kb_const(13), kb_const(27));
  kb_ok = (match kb_exact(k_xor) { #some(v) -> v == bitXor(13, 27), #none -> false })
    && bitAnd(k_rng.zeros, k_rng.ones) == 0
    && bitAnd(k_mt.zeros, k_mt.ones) == 0;
  arm_ok = static_gamma_arm(#boolVal(true), 2) == 1
    && static_gamma_arm(#intVal(1), 3) == 1
    && gamma_prim_tag_is_total_pure(0)
    && !gamma_prim_tag_is_total_pure(99);
  if dz == -999999 && mz == -999997 && ov_add == 2 && ov_sub == 2 && ov_mul == 2 && ed == -3 && em == 2 && fdiv_ok && kb_ok && arm_ok {
    4802
  } else { -1 }
}
"#;

const CONST_FOLD_DRIVER_SRC: &str = r#"
import intern.interner.{interner_new};
import kernel.error.{builtin_atoms_from_interner};
import kernel.prim.{eval_prim_scalar};
import kernel.value_types.{val_arena_new, val_get, val_i64};
import num.int.{int_as_small, int_from_zed, int_to_zed};
import num.int.ops.{int_div_euclid, int_rem_euclid};
import opt.deep_part_a_kernels.{
  compute_fast_div_const_plan,
  fast_div_eval_div,
  fast_div_eval_mod,
  gamma_prim_tag_is_total_pure,
  kb_const,
  kb_exact,
  kb_from_bounds,
  kb_meet,
  kb_transfer_bitop,
  static_gamma_arm,
};

/// Evaluates binary scalar primitive `op_code` (`0=add, 1=sub, 2=mul, 3=div, 4=mod`)
/// through `kernel.prim.eval_prim_scalar`.
/// Returns `1` if `#ok(#int(v))` with small `i64`, `2` if `#ok(#int(bigint))` (overflow promotion),
/// `0` if `#ok(#atom(divByZero))` or `#err`, and `-1` on unexpected tag.
eval_prim_class(op_code: int, lhs: int, rhs: int) -> int {
  (_, atoms) = builtin_atoms_from_interner(interner_new());
  (va1, id_l) = val_i64(val_arena_new(), lhs);
  (va2, id_r) = val_i64(va1, rhs);
  prim = match op_code {
    0 -> #add,
    1 -> #sub,
    2 -> #mul,
    3 -> #div,
    _ -> #mod,
  };
  match eval_prim_scalar(va2, prim, [id_l, id_r], atoms) {
    #err(_) -> 0,
    #ok(va3, vid) -> match val_get(va3, vid) {
      #int(n) -> match int_as_small(n) {
        #none -> 2,
        _ -> 1,
      },
      #atom((sym, _)) -> if sym.raw == atoms.div_by_zero.raw { 0 } else { -1 },
      _ -> -1,
    },
  }
}

/// Evaluates Euclidean `(q, r)` via `num.int.ops` and returns `q` (`want_rem == 0`) or `r` (`want_rem == 1`),
/// or `-999999` on `#err` / div-by-zero.
eval_euclid(a: int, d: int, want_rem: int) -> int {
  ia = int_from_zed(a);
  id = int_from_zed(d);
  if want_rem == 0 {
    (match int_div_euclid(ia, id) {
      #divByZero -> -999999,
      q -> int_to_zed(q),
    }) else (#nonPositiveModulus | #negativeExponent | #negativeRoot | #nonPositiveDegree | #exponentOverflow | #modulusOverflow | #invalidFloat) -> -999997
  } else {
    (match int_rem_euclid(ia, id) {
      #divByZero -> -999999,
      r -> int_to_zed(r),
    }) else (#nonPositiveModulus | #negativeExponent | #negativeRoot | #nonPositiveDegree | #exponentOverflow | #modulusOverflow | #invalidFloat) -> -999997
  }
}

/// Verifies `fast_div_const_plan` parity, `KnownBits` soundness, and `static_gamma_arm`
/// for a seeded `(x, d, a_kb, b_kb, scrut_kind, scrut_val, num_arms)` tuple.
fuzz_const_fold_case(
  x: int,
  d: int,
  a_kb: int,
  b_kb: int,
  scrut_kind: int,
  scrut_val: int,
  num_arms: int,
) -> int {
  // 1. Fast-div strength-reduction parity against Euclidean division/modulo.
  fdiv_ok = if d >= 2 && x >= 0 {
    match compute_fast_div_const_plan(x + 17, d) {
      #none -> true,
      #some(plan) -> {
        fq = fast_div_eval_div(plan, x);
        fr = fast_div_eval_mod(plan, x, d);
        eq = eval_euclid(x, d, 0);
        er = eval_euclid(x, d, 1);
        fq == eq && fr == er && fq * d + fr == x && fr >= 0 && fr < d
      },
    }
  } else {
    match compute_fast_div_const_plan(100, d) {
      #none -> d < 2,
      #some(_) -> d >= 2,
    }
  };

  // 2. KnownBits soundness: exact constants preserve bit ops; meet is sound over [lo, hi].
  ka = kb_const(a_kb);
  kb = kb_const(b_kb);
  k_and = kb_transfer_bitop(#bitAnd, ka, kb);
  k_or = kb_transfer_bitop(#bitOr, ka, kb);
  k_xor = kb_transfer_bitop(#bitXor, ka, kb);
  lo = if a_kb < b_kb { a_kb } else { b_kb };
  hi = if a_kb < b_kb { b_kb } else { a_kb };
  k_rng = kb_from_bounds(lo, hi);
  k_mt = kb_meet(ka, kb);
  kb_ok = (match kb_exact(k_and) { #some(v) -> v == bitAnd(a_kb, b_kb), #none -> false })
    && (match kb_exact(k_or) { #some(v) -> v == bitOr(a_kb, b_kb), #none -> false })
    && (match kb_exact(k_xor) { #some(v) -> v == bitXor(a_kb, b_kb), #none -> false })
    && bitAnd(k_rng.zeros, k_rng.ones) == 0
    && bitAnd(k_mt.zeros, k_mt.ones) == 0;

  // 3. Static Gamma arm selection & pure prim tag check.
  fact = if scrut_kind == 0 {
    #boolVal(scrut_val != 0)
  } else if scrut_kind == 1 {
    #intVal(scrut_val)
  } else {
    #none
  };
  arm = static_gamma_arm(fact, num_arms);
  arm_ok = if num_arms <= 0 {
    arm == -1
  } else if num_arms == 1 {
    arm == 0
  } else if scrut_kind == 0 {
    arm == (if num_arms == 2 { if scrut_val != 0 { 1 } else { 0 } } else { -1 })
  } else if scrut_kind == 1 {
    arm == (if scrut_val >= 0 && scrut_val < num_arms { scrut_val } else { -1 })
  } else {
    arm == -1
  };
  pure_ok = gamma_prim_tag_is_total_pure(0) && !gamma_prim_tag_is_total_pure(99);

  if fdiv_ok && kb_ok && arm_ok && pure_ok { 1 } else { -1 }
}

main() -> int {
  // Div-zero & mod-zero fail closed (class 0).
  dz = eval_prim_class(3, 42, 0);
  mz = eval_prim_class(4, 42, 0);
  // Signed i64::MAX + 1 promotes to bigint (class 2) without UB wraparound.
  ov = eval_prim_class(0, 9223372036854775807, 1);
  // Euclidean (-7) div 3 == -3, (-7) mod 3 == 2.
  ed = eval_euclid(-7, 3, 0);
  em = eval_euclid(-7, 3, 1);
  // Fast-div, KnownBits, and Gamma fold check.
  c0 = fuzz_const_fold_case(100, 7, 13, 27, 0, 1, 2);
  c1 = fuzz_const_fold_case(255, 8, -12, 5, 1, 1, 3);
  if dz == 0 && mz == 0 && ov == 2 && ed == -3 && em == 2 && c0 == 1 && c1 == 1 {
    4802
  } else { -1 }
}
"#;

/// Runs 32 deterministic seeded PRNG constant-fold edge cases (signed overflow,
/// div-zero, Euclidean modulo, fast-div strength reduction, `KnownBits`, and `Gamma`
/// static arm selection) cross-checked against Rust reference semantics + 4-way AOT ELF parity.
pub fn run_const_fold_fuzz_32(rng: &mut SeedRng) -> TestRes {
    let linked_aot =
        link_selfhost_driver("wave48_const_fold_aot", &[], &[], CONST_FOLD_AOT_DRIVER_SRC)?;
    let linked = link_selfhost_driver("wave48_const_fold", &[], &[], CONST_FOLD_DRIVER_SRC)?;

    // 1. Full 4-way differential parity + deep stripped AOT ELF audit (< 1 MB).
    let prog = FuzzProgram {
        category: "cat2_const_fold",
        tag: "wave48_selfhost_const_fold_4way".to_string(),
        source: linked_aot,
        expected_canonical: Some("int:4802".to_string()),
        audit_elf_deep: true,
    };
    let out = verify_program_4way(&prog)?;

    // 2. Run 32 seeded PRNG edge cases through poisoned-heap Post-PE JIT and cross-check
    //    every outcome against Rust reference semantics.
    let runner = JitRunner::compile("wave48_const_fold_jit", &linked)?;
    let f_cls = runner.fid("eval_prim_class")?;
    let f_euc = runner.fid("eval_euclid")?;
    let f_case = runner.fid("fuzz_const_fold_case")?;

    // Explicit signed-overflow & div-zero boundary matrix (8 instances).
    let overflow_cases: &[(i64, i64, i64, i64)] = &[
        (0, i64::MAX, 1, 2),  // MAX + 1 -> bigint
        (1, i64::MIN, 1, 2),  // MIN - 1 -> bigint
        (2, i64::MIN, -1, 2), // MIN * -1 -> bigint
        (3, i64::MIN, -1, 2), // MIN / -1 -> bigint
        (3, 0, 0, 0),         // 0 / 0 -> #divByZero
        (4, 0, 0, 0),         // 0 mod 0 -> #divByZero
        (3, -12345, 0, 0),    // -12345 / 0 -> #divByZero
        (4, i64::MAX, 0, 0),  // MAX mod 0 -> #divByZero
    ];
    for (idx, &(op, lhs, rhs, want_cls)) in overflow_cases.iter().enumerate() {
        let got = runner.call_ints_i64(f_cls, &[op, lhs, rhs])?;
        if got != want_cls {
            return Err(format!(
                "[cat2_const_fold boundary {idx}] op={op} lhs={lhs} rhs={rhs}: got class {got}, want {want_cls}"
            )
            .into());
        }
    }

    // 24 seeded PRNG instances covering Euclidean div/mod, fast-div plans, KnownBits, and Gamma fold.
    let divs: &[i64] = &[-13, -7, -3, -1, 0, 1, 2, 3, 5, 7, 8, 13, 16, 255];
    for case_idx in 0..24_usize {
        let a = rng.range_i64(-100_000, 100_000);
        let d = *rng.pick(divs);
        let got_q = runner.call_ints_i64(f_euc, &[a, d, 0])?;
        let got_r = runner.call_ints_i64(f_euc, &[a, d, 1])?;
        if d == 0 {
            if got_q != -999_999 || got_r != -999_999 {
                return Err(format!(
                    "[cat2_const_fold case {case_idx}] div/mod by zero did not fail closed: q={got_q} r={got_r}"
                )
                .into());
            }
        } else {
            let want_q = a.div_euclid(d);
            let want_r = a.rem_euclid(d);
            if got_q != want_q || got_r != want_r {
                return Err(format!(
                    "[cat2_const_fold case {case_idx}] Euclidean ({a}, {d}): got ({got_q}, {got_r}), want ({want_q}, {want_r})"
                )
                .into());
            }
        }

        let x_pos = rng.range_i64(0, 50_000);
        let d_pos = d.abs();
        let a_kb = rng.range_i64(-1024, 1024);
        let b_kb = rng.range_i64(-1024, 1024);
        let scrut_kind = rng.range_i64(0, 2);
        let scrut_val = rng.range_i64(-1, 4);
        let num_arms = rng.range_i64(0, 4);
        let ok = runner.call_ints_i64(
            f_case,
            &[x_pos, d_pos, a_kb, b_kb, scrut_kind, scrut_val, num_arms],
        )?;
        if ok != 1 {
            return Err(format!(
                "[cat2_const_fold case {case_idx}] kernel check failed: x={x_pos} d={d_pos} ok={ok}"
            )
            .into());
        }
    }

    eprintln!(
        "[wave48-cat2] selfhost opt+kernel const-fold: 32/32 seeded instances PASS | 4-way={} | stripped_elf={} B (< 1 MB) | live=0 | poison=0",
        out.canonical, out.aot_size_bytes
    );
    Ok(())
}
