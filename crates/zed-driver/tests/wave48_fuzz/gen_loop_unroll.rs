//! Category 3 (32 seeded PRNG instances): Counted loop unroll/peel bounds & profitability
//! differential fuzzer exercising pure-Zed `opt.deep_part_a_kernels` (`loop_unroll_default_config`,
//! `certify_within_growth_cap`, `bounds_interval_in_range`, `assoc_tre_monoid_tag_eligible`,
//! `assoc_tre_eval_1level_sum`, `dead_arg_live_count`) plus 4-way differential parity on live
//! counted-loop boundary programs (`trip = 0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 32, 33`, strides
//! `1, 2`, and `@cryptosafe` loop isolation).

use super::harness::{JitRunner, TestRes, link_selfhost_driver, verify_program_4way};
use super::prng::{FuzzProgram, SeedRng};

const LOOP_UNROLL_DRIVER_SRC: &str = r#"
import opt.deep_part_a_kernels.{
  IdxInterval,
  assoc_tre_eval_1level_sum,
  assoc_tre_monoid_tag_eligible,
  bounds_elim_changed,
  bounds_elim_report_empty,
  bounds_interval_in_range,
  certify_within_growth_cap,
  dead_arg_live_count,
  loop_unroll_default_config,
};

/// Evaluates counted-loop unroll factor policy, growth cap certification, bounds-interval
/// proof safety, and associative TRE sum for one seeded PRNG instance.
fuzz_unroll_policy_case(
  body_nodes: int,
  before_nodes: int,
  extra_nodes: int,
  iv_lo: int,
  iv_hi: int,
  arr_len: int,
  tre_n: int,
  tre_base: int,
) -> int {
  cfg = loop_unroll_default_config();
  // Select factor according to `loop_unroll_default_config()` (`max_unroll4_nodes=12`, `max_body_nodes=24`).
  factor = if !cfg.enabled || body_nodes <= 0 || body_nodes > cfg.max_body_nodes {
    0
  } else if body_nodes <= cfg.max_unroll4_nodes {
    4
  } else {
    2
  };
  cap_ok = certify_within_growth_cap(before_nodes, before_nodes, extra_nodes);
  // Growth cap is `extra_nodes * 100 <= before_nodes * 35` (135% ceiling).
  want_cap = if before_nodes <= 0 {
    true
  } else {
    (before_nodes + extra_nodes) * 100 <= before_nodes * 135
  };
  iv = IdxInterval(ok: iv_lo <= iv_hi, lo: iv_lo, hi: iv_hi);
  in_rng = bounds_interval_in_range(iv, arr_len);
  want_rng = iv.ok && iv_lo >= 0 && iv_hi < arr_len && arr_len > 0;
  tre_v = assoc_tre_eval_1level_sum(tre_n, tre_base);
  want_tre = if tre_n <= 0 { tre_base } else { tre_base + tre_n * (tre_n + 1) div 2 };
  meta_ok = cfg.max_body_nodes == 24
    && cfg.max_unroll4_nodes == 12
    && !bounds_elim_changed(bounds_elim_report_empty())
    && assoc_tre_monoid_tag_eligible(0)
    && !assoc_tre_monoid_tag_eligible(9)
    && dead_arg_live_count(21, 5) == 3;
  if cap_ok == want_cap && in_rng == want_rng && tre_v == want_tre && meta_ok {
    factor
  } else {
    -1
  }
}

/// Live counted-loop peel/remainder kernel exercising `0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 33`.
counted_sum_stride(n: int, stride: int, bias: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + (i * stride + bias);
}.acc;

@cryptosafe
ct_counted_sum(n: int, secret: int) -> int = loop i {
  initial .acc = secret;
  while i < n;
  acc' = acc + i;
}.acc;

main() -> int {
  p0 = fuzz_unroll_policy_case(8, 100, 35, 0, 9, 10, 5, 10);
  p1 = fuzz_unroll_policy_case(18, 100, 36, 0, 10, 10, 0, 7);
  p2 = fuzz_unroll_policy_case(25, 100, 0, -1, 5, 10, 4, 1);
  s_peel = counted_sum_stride(0, 1, 3)
    + counted_sum_stride(1, 1, 3)
    + counted_sum_stride(4, 1, 3)
    + counted_sum_stride(5, 1, 3)
    + counted_sum_stride(17, 2, 1);
  s_ct = ct_counted_sum(8, 11);
  if p0 == 4 && p1 == 2 && p2 == 0 && s_peel == 335 && s_ct == 39 {
    4803
  } else { -1 }
}
"#;

/// Runs 32 deterministic seeded PRNG loop-unroll/peel boundary instances on
/// `zed/selfhost/opt/deep_part_a_kernels.zed` + live counted loops and verifies
/// full 4-way differential parity + stripped `< 1 MB` AOT ELF.
pub fn run_loop_unroll_fuzz_32(rng: &mut SeedRng) -> TestRes {
    let linked = link_selfhost_driver("wave48_loop_unroll", &[], &[], LOOP_UNROLL_DRIVER_SRC)?;

    // 1. Full 4-way differential parity + deep stripped AOT ELF audit (< 1 MB).
    let prog = FuzzProgram {
        category: "cat3_loop_unroll",
        tag: "wave48_selfhost_loop_unroll_4way".to_string(),
        source: linked.clone(),
        expected_canonical: Some("int:4803".to_string()),
        audit_elf_deep: true,
    };
    let out = verify_program_4way(&prog)?;

    // 2. Run 32 seeded PRNG instances through poisoned-heap Post-PE JIT verifying
    //    exact unroll factor boundaries (`<= 12 -> 4x`, `13..=24 -> 2x`, `> 24 -> 0x`),
    //    growth cap, bounds intervals, and counted-loop peel/remainder parity.
    let runner = JitRunner::compile("wave48_loop_unroll_jit", &linked)?;
    let f_pol = runner.fid("fuzz_unroll_policy_case")?;
    let f_sum = runner.fid("counted_sum_stride")?;
    let f_ct = runner.fid("ct_counted_sum")?;

    let trip_bounds: &[i64] = &[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 24, 25, 31, 32, 33];
    for case_idx in 0..32_usize {
        let body_nodes = match case_idx {
            0 => 1,
            1 => 12,
            2 => 13,
            3 => 24,
            4 => 25,
            _ => rng.range_i64(0, 36),
        };
        let before_nodes = rng.range_i64(10, 500);
        let extra_nodes = rng.range_i64(0, 220);
        let arr_len = rng.range_i64(1, 64);
        let iv_lo = rng.range_i64(-2, arr_len);
        let iv_hi = rng.range_i64(iv_lo, arr_len + 2);
        let tre_n = rng.range_i64(0, 40);
        let tre_base = rng.range_i64(-100, 100);

        let want_factor = if body_nodes <= 0 || body_nodes > 24 {
            0
        } else if body_nodes <= 12 {
            4
        } else {
            2
        };
        let got_factor = runner.call_ints_i64(
            f_pol,
            &[
                body_nodes,
                before_nodes,
                extra_nodes,
                iv_lo,
                iv_hi,
                arr_len,
                tre_n,
                tre_base,
            ],
        )?;
        if got_factor != want_factor {
            return Err(format!(
                "[cat3_loop_unroll case {case_idx}] body={body_nodes} got={got_factor} want={want_factor}"
            )
            .into());
        }

        // Cross-check live counted-loop & @cryptosafe loop peel/remainder sum against closed form.
        let n = *rng.pick(trip_bounds);
        let stride = rng.range_i64(1, 5);
        let bias = rng.range_i64(-7, 7);
        let got_sum = runner.call_ints_i64(f_sum, &[n, stride, bias])?;
        let want_sum = (0..n).map(|i| i * stride + bias).sum::<i64>();
        if got_sum != want_sum {
            return Err(format!(
                "[cat3_loop_unroll case {case_idx}] counted_sum_stride({n}, {stride}, {bias}): got {got_sum}, want {want_sum}"
            )
            .into());
        }
        let secret = rng.range_i64(-50, 50);
        let got_ct = runner.call_ints_i64(f_ct, &[n, secret])?;
        let want_ct = secret + n * (n - 1) / 2;
        if got_ct != want_ct {
            return Err(format!(
                "[cat3_loop_unroll case {case_idx}] ct_counted_sum({n}, {secret}): got {got_ct}, want {want_ct}"
            )
            .into());
        }
    }

    eprintln!(
        "[wave48-cat3] selfhost opt.loop_unroll: 32/32 seeded instances PASS | 4-way={} | stripped_elf={} B (< 1 MB) | live=0 | poison=0",
        out.canonical, out.aot_size_bytes
    );
    Ok(())
}
