//! Category 5 (24 seeded PRNG standalone Zed programs): End-to-end 4-way differential
//! fuzzing (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `ZED_RT_ASSERT_UNIQUE=1`, `live=0`, `poison=0`) exercising live `opt` + `stage`
//! passes across:
//! - E-graph algebraic simplification & tie-breaking (6 programs)
//! - Constant-fold overflow / guarded div-zero / Euclidean modulo (6 programs)
//! - Counted loop unroll/peel boundary trip counts (`0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 33`) (6 programs)
//! - PE binding-time specialization, dedup, and `@cryptosafe` isolation (6 programs).

use super::harness::{TestRes, verify_program_4way};
use super::prng::{FuzzProgram, SeedRng};

/// Generates and 4-way verifies 24 seeded PRNG standalone Zed programs.
pub fn run_e2e_opt_stage_fuzz_24(rng: &mut SeedRng) -> TestRes {
    let mut progs = Vec::with_capacity(24);
    gen_egraph_algebraic_6(rng, &mut progs);
    gen_const_fold_div_mod_6(rng, &mut progs);
    gen_loop_unroll_bounds_6(rng, &mut progs);
    gen_pe_spec_dedup_6(rng, &mut progs);
    assert_eq!(progs.len(), 24);

    let mut max_elf = 0u64;
    let mut deep_count = 0usize;
    for prog in &progs {
        let out = verify_program_4way(prog)?;
        if out.aot_size_bytes > max_elf {
            max_elf = out.aot_size_bytes;
        }
        if out.deep_elf_audited {
            deep_count += 1;
        }
    }
    eprintln!(
        "[wave48-cat5] e2e opt+stage standalone: 24/24 PASS | max_elf={} B (< 1 MB) | deep_elf_audits={} | live=0 | poison=0",
        max_elf, deep_count
    );
    Ok(())
}

fn gen_egraph_algebraic_6(rng: &mut SeedRng, out: &mut Vec<FuzzProgram>) {
    for i in 0..6_usize {
        let a = rng.range_i64(-500, 500);
        let b = rng.range_i64(-500, 500);
        let c = rng.range_i64(-50, 50);
        let src = format!(
            r#"
alg_kernel(x: int, y: int, z: int) -> int {{
  t0 = (x + 0) * 1 + (0 + y) * 1;
  t1 = (y + x) * z;
  t2 = x * z + y * z;
  t3 = (t1 - t2) + t0;
  t4 = ((x - x) + (y * 0)) + t3;
  t4 + (z * 1)
}}

main() -> int = alg_kernel({a}, {b}, {c}) + alg_kernel({b}, {a}, {c});
"#
        );
        out.push(FuzzProgram {
            category: "cat5_egraph_alg",
            tag: format!("w48_e2e_egraph_{i}"),
            source: src,
            expected_canonical: None,
            audit_elf_deep: i == 0,
        });
    }
}

fn gen_const_fold_div_mod_6(rng: &mut SeedRng, out: &mut Vec<FuzzProgram>) {
    let divs: &[i64] = &[-7, -3, -1, 1, 3, 7, 13, -13];
    for i in 0..6_usize {
        let a = rng.range_i64(-10_000, 10_000);
        let d = *rng.pick(divs);
        let z_guard = rng.range_i64(0, 1);
        let src = format!(
            r#"
safe_div(x: int, y: int) -> int = (x div y) else #divByZero -> -999;
safe_mod(x: int, y: int) -> int = (x mod y) else #divByZero -> -888;

main() -> int {{
  q1 = safe_div({a}, {d});
  r1 = safe_mod({a}, {d});
  q0 = safe_div({a}, 0);
  r0 = safe_mod({a}, 0);
  chk = if q1 * {d} + r1 == {a} && r1 >= 0 {{ 1 }} else {{ -100000 }};
  guard_term = if {z_guard} == 0 {{ q0 + r0 + (q1 + r1) * 0 }} else {{ q1 + r1 + (q0 + r0) * 0 }};
  chk + guard_term
}}
"#
        );
        out.push(FuzzProgram {
            category: "cat5_const_div_mod",
            tag: format!("w48_e2e_divmod_{i}"),
            source: src,
            expected_canonical: None,
            audit_elf_deep: i == 0,
        });
    }
}

fn gen_loop_unroll_bounds_6(rng: &mut SeedRng, out: &mut Vec<FuzzProgram>) {
    let trip_sets: &[[i64; 3]] = &[
        [0, 1, 2],
        [3, 4, 5],
        [7, 8, 9],
        [15, 16, 17],
        [31, 32, 33],
        [0, 13, 29],
    ];
    for (i, &[n0, n1, n2]) in trip_sets.iter().enumerate() {
        let k = rng.range_i64(1, 9);
        let src = format!(
            r#"
sum_counted(n: int, k: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  acc' = acc + (i * k + 1);
}}.acc;

main() -> int = sum_counted({n0}, {k}) + sum_counted({n1}, {k}) + sum_counted({n2}, {k});
"#
        );
        out.push(FuzzProgram {
            category: "cat5_loop_unroll",
            tag: format!("w48_e2e_unroll_{i}"),
            source: src,
            expected_canonical: None,
            audit_elf_deep: i == 0,
        });
    }
}

fn gen_pe_spec_dedup_6(rng: &mut SeedRng, out: &mut Vec<FuzzProgram>) {
    for i in 0..6_usize {
        let mode_a = rng.range_i64(0, 2);
        let dyn_x = rng.range_i64(-200, 200);
        let dyn_y = rng.range_i64(-200, 200);
        let src = format!(
            r#"
poly_eval(mode: int, unused: int, x: int) -> int =
  if mode == 0 {{
    x * 3 + 7
  }} else if mode == 1 {{
    x * 5 - 11
  }} else {{
    (x + 1) * (x - 1)
  }};

@cryptosafe
ct_mix(secret: int, mask: int) -> int =
  if mask == 0 {{ secret + 1 }} else {{ secret + 2 }};

main() -> int {{
  // Two call sites with identical relevant `mode` and distinct irrelevant `unused` -> dedup!
  a = poly_eval({mode_a}, 111, {dyn_x});
  b = poly_eval({mode_a}, 222, {dyn_y});
  c = poly_eval(0, 333, {dyn_x});
  d = ct_mix({dyn_x}, {mode_a});
  a + b + c + d
}}
"#
        );
        out.push(FuzzProgram {
            category: "cat5_pe_spec_dedup",
            tag: format!("w48_e2e_pe_dedup_{i}"),
            source: src,
            expected_canonical: None,
            audit_elf_deep: i == 0,
        });
    }
}
