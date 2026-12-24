//! Adversarial seed-driven property + differential fuzzer for PLDI 2025
//! `LabeledUf` (`x = y + c`) against `DiffGraph` and exact `i128` ground-truth
//! models: long offset chains, contradictory cycles, `i64`/`i128` overflow
//! boundaries, path-compression aliasing, and `meet`/`join` lattice soundness.

use zed_domains::{
    DiffConstraint, DiffGraph, DiffSolution, LabeledUf, UfContradiction, UnionOutcome, VarId,
};
use zed_num::Int;

use super::harness::TestRes;
use super::prng::SeedRng;

/// Fuzzes long offset chains `x_i = x_{i-1} + c_i` with random permutations,
/// cross-checking exact `i128` prefix sums, `canonical_repr` consistency,
/// `DiffGraph` parity, and `prove_le`/`prove_lt`/`prove_in_bounds`.
pub fn fuzz_long_offset_chains(rng: &mut SeedRng, trials: usize) -> TestRes {
    for trial in 0..trials {
        let n = rng.range_usize(16, 160);
        let base_val = i128::from(rng.range_i64(0, 500));
        let mut model = Vec::with_capacity(n);
        model.push(base_val);
        let mut steps = Vec::with_capacity(n - 1);
        for _ in 1..n {
            let step = i128::from(rng.range_i64(-13, 19));
            let prev = *model.last().ok_or("non-empty model")?;
            model.push(prev + step);
            steps.push(step);
        }

        let mut uf = LabeledUf::new(n);
        let mut dg = DiffGraph::new(n);
        let anchor = rng.range_usize(0, n - 1);
        assert_eq!(
            uf.bind_const(VarId(anchor as u32), model[anchor]),
            UnionOutcome::Merged
        );
        dg.add(DiffConstraint::lower(
            VarId(anchor as u32),
            Int::from(model[anchor] as i64),
        ))?;
        dg.add(DiffConstraint::upper(
            VarId(anchor as u32),
            Int::from(model[anchor] as i64),
        ))?;

        // Insert edges in shuffled order to stress arbitrary union directions & path compression.
        let mut order: Vec<usize> = (0..(n - 1)).collect();
        for i in (1..order.len()).rev() {
            let j = rng.range_usize(0, i);
            order.swap(i, j);
        }
        for &idx in &order {
            let u = VarId(idx as u32);
            let v = VarId((idx + 1) as u32);
            let step = steps[idx];
            let out = if rng.coin(1, 2) {
                uf.union_offset(v, u, step)
            } else {
                uf.union_offset(u, v, -step)
            };
            assert_eq!(out, UnionOutcome::Merged, "trial {trial} edge {idx}");
            dg.add(DiffConstraint::diff(v, u, Int::from(step as i64)))?;
            dg.add(DiffConstraint::diff(u, v, Int::from((-step) as i64)))?;
        }

        let DiffSolution::Sat {
            model: dg_model, ..
        } = dg.solve()?
        else {
            return Err(format!("trial {trial}: DiffGraph unexpectedly Unsat").into());
        };
        for i in 0..n {
            let vi = VarId(i as u32);
            let dg_v = i128::from(dg_model[i].to_i64().ok_or("dg model i64")?);
            assert_eq!(dg_v, model[i], "trial {trial} dg model mismatch at {i}");
            assert_eq!(
                uf.const_of(vi),
                Some(model[i]),
                "trial {trial} const_of {i}"
            );
        }
        verify_pairwise_queries(&mut uf, &model, rng, trial)?;
    }
    Ok(())
}

fn verify_pairwise_queries(
    uf: &mut LabeledUf,
    model: &[i128],
    rng: &mut SeedRng,
    trial: usize,
) -> TestRes {
    let n = model.len();
    for _ in 0..32 {
        let a = rng.range_usize(0, n - 1);
        let b = rng.range_usize(0, n - 1);
        let va = VarId(a as u32);
        let vb = VarId(b as u32);
        let expected_diff = model[a] - model[b];
        assert_eq!(uf.diff(va, vb), Some(expected_diff), "trial {trial}");
        let (ra, oa) = uf.canonical_repr(va).ok_or("repr a")?;
        let (rb, ob) = uf.canonical_repr(vb).ok_or("repr b")?;
        assert_eq!(ra, rb);
        assert_eq!(oa - ob, expected_diff);
        assert_eq!(uf.are_equal(va, vb), model[a] == model[b]);
        assert_eq!(uf.prove_le(va, vb), model[a] <= model[b]);
        assert_eq!(uf.prove_lt(va, vb), model[a] < model[b]);
        assert_eq!(
            uf.prove_in_bounds(va, vb),
            model[a] >= 0 && model[a] < model[b]
        );
        // Redundant re-assertion must stay Redundant and not corrupt state.
        assert_eq!(
            uf.union_offset(va, vb, expected_diff),
            UnionOutcome::Redundant
        );
    }
    Ok(())
}

/// Fuzzes contradictory offset cycles and cross-class bound conflicts, verifying
/// exact `UfContradiction` witnesses, `DiffGraph::Unsat` parity, and post-bottom invariants.
pub fn fuzz_contradictory_cycles_and_bounds(rng: &mut SeedRng, trials: usize) -> TestRes {
    for trial in 0..trials {
        let n = rng.range_usize(6, 48);
        let mut model = vec![0i128; n];
        for i in 1..n {
            model[i] = model[i - 1] + i128::from(rng.range_i64(-25, 25));
        }
        let mut uf = LabeledUf::new(n);
        let mut dg = DiffGraph::new(n);
        for i in 1..n {
            let parent = rng.range_usize(0, i - 1);
            let off = model[i] - model[parent];
            assert_eq!(
                uf.union_offset(VarId(i as u32), VarId(parent as u32), off),
                UnionOutcome::Merged
            );
            dg.add(DiffConstraint::diff(
                VarId(i as u32),
                VarId(parent as u32),
                Int::from(off as i64),
            ))?;
            dg.add(DiffConstraint::diff(
                VarId(parent as u32),
                VarId(i as u32),
                Int::from((-off) as i64),
            ))?;
        }
        assert!(matches!(dg.solve()?, DiffSolution::Sat { .. }));

        // Inject a closing contradictory edge between two random nodes.
        let x = rng.range_usize(0, n - 1);
        let y = rng.range_usize(0, n - 1);
        let actual = model[x] - model[y];
        let mut perturb = i128::from(rng.range_i64(-15, 15));
        if perturb == 0 {
            perturb = 1;
        }
        let bad_off = actual + perturb;
        let out = uf.union_offset(VarId(x as u32), VarId(y as u32), bad_off);
        assert_eq!(
            out,
            UnionOutcome::Contradiction(UfContradiction::OffsetMismatch {
                lhs: VarId(x as u32),
                rhs: VarId(y as u32),
                existing_offset: actual,
                new_offset: bad_off,
            }),
            "trial {trial} offset mismatch witness"
        );
        verify_bottom_invariants(&mut uf, out)?;

        dg.add(DiffConstraint::diff(
            VarId(x as u32),
            VarId(y as u32),
            Int::from(bad_off as i64),
        ))?;
        dg.add(DiffConstraint::diff(
            VarId(y as u32),
            VarId(x as u32),
            Int::from((-bad_off) as i64),
        ))?;
        assert!(
            matches!(dg.solve()?, DiffSolution::Unsat(_)),
            "trial {trial} dg unsat"
        );

        // Also test cross-class bound conflict on merge.
        fuzz_cross_class_bound_conflict(rng, trial)?;
    }
    Ok(())
}

fn fuzz_cross_class_bound_conflict(rng: &mut SeedRng, trial: usize) -> TestRes {
    let mut uf = LabeledUf::new(4);
    let mut dg = DiffGraph::new(4);
    let lo_a = rng.range_i64(-100, 50);
    let hi_a = lo_a + rng.range_i64(0, 20);
    let lo_b = rng.range_i64(-100, 50);
    let hi_b = lo_b + rng.range_i64(0, 20);
    assert_eq!(
        uf.constrain_bounds(VarId(0), Some(i128::from(lo_a)), Some(i128::from(hi_a))),
        UnionOutcome::Merged
    );
    assert_eq!(
        uf.constrain_bounds(VarId(1), Some(i128::from(lo_b)), Some(i128::from(hi_b))),
        UnionOutcome::Merged
    );
    dg.add(DiffConstraint::lower(VarId(0), Int::from(lo_a)))?;
    dg.add(DiffConstraint::upper(VarId(0), Int::from(hi_a)))?;
    dg.add(DiffConstraint::lower(VarId(1), Int::from(lo_b)))?;
    dg.add(DiffConstraint::upper(VarId(1), Int::from(hi_b)))?;

    // Force v1 - v0 = hi_b - lo_a + gap (with gap >= 1) => v0 <= hi_a, v1 >= lo_b
    // Actually v1 = v0 + off => v0 in [lo_b - off, hi_b - off]. Make hi_b - off < lo_a.
    let gap = rng.range_i64(1, 30);
    let off = (hi_b - lo_a) + gap;
    let out = uf.union_offset(VarId(1), VarId(0), i128::from(off));
    assert!(
        matches!(
            out,
            UnionOutcome::Contradiction(UfContradiction::BoundConflict { .. })
        ),
        "trial {trial}: expected BoundConflict, got {out:?}"
    );
    verify_bottom_invariants(&mut uf, out)?;
    dg.add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(off)))?;
    dg.add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(-off)))?;
    assert!(matches!(dg.solve()?, DiffSolution::Unsat(_)));
    Ok(())
}

fn verify_bottom_invariants(uf: &mut LabeledUf, witness: UnionOutcome) -> TestRes {
    assert!(uf.is_bottom());
    assert!(uf.contradiction().is_some());
    assert_eq!(uf.union_offset(VarId(0), VarId(1), 0), witness);
    assert_eq!(uf.constrain_bounds(VarId(0), Some(0), Some(1)), witness);
    assert_eq!(uf.canonical_repr(VarId(0)), None);
    assert_eq!(uf.diff(VarId(0), VarId(1)), None);
    assert_eq!(uf.bounds_of(VarId(0)), None);
    assert_eq!(uf.const_of(VarId(0)), None);
    assert!(uf.are_equal(VarId(0), VarId(1)));
    assert!(uf.prove_le(VarId(0), VarId(1)));
    assert!(uf.prove_lt(VarId(0), VarId(1)));
    assert!(uf.prove_in_bounds(VarId(0), VarId(1)));
    Ok(())
}

/// Fuzzes `i64::MIN`/`i64::MAX` exactness and `i128::MIN`/`i128::MAX` fail-closed
/// overflow guards, proving prior facts are NEVER corrupted on `UnionOutcome::Overflow`.
pub fn fuzz_overflow_saturation_boundaries(rng: &mut SeedRng, trials: usize) -> TestRes {
    // 1. i64::MIN / i64::MAX exact arithmetic inside i128 must NEVER spuriously overflow.
    for trial in 0..trials {
        let mut uf = LabeledUf::new(6);
        let a = i128::from(rng.pick_i64_edge());
        let b = i128::from(rng.pick_i64_edge());
        let c = i128::from(rng.pick_i64_edge());
        assert_eq!(uf.bind_const(VarId(0), a), UnionOutcome::Merged);
        assert_eq!(
            uf.union_offset(VarId(1), VarId(0), b - a),
            UnionOutcome::Merged
        );
        assert_eq!(
            uf.union_offset(VarId(2), VarId(1), c - b),
            UnionOutcome::Merged
        );
        assert_eq!(uf.const_of(VarId(0)), Some(a), "trial {trial}");
        assert_eq!(uf.const_of(VarId(1)), Some(b), "trial {trial}");
        assert_eq!(uf.const_of(VarId(2)), Some(c), "trial {trial}");
        assert_eq!(uf.diff(VarId(2), VarId(0)), Some(c - a), "trial {trial}");
        assert_eq!(uf.prove_le(VarId(0), VarId(2)), a <= c);
        assert_eq!(uf.prove_lt(VarId(0), VarId(2)), a < c);
    }

    // 2. Adversarial i128 extreme edges: on Overflow, state MUST remain non-bottom & intact.
    for _ in 0..trials {
        let mut uf = LabeledUf::new(6);
        // Seed a valid known anchor relationship: v1 = v0 + 7, v0 in [10, 20].
        assert_eq!(uf.union_offset(VarId(1), VarId(0), 7), UnionOutcome::Merged);
        assert_eq!(
            uf.constrain_bounds(VarId(0), Some(10), Some(20)),
            UnionOutcome::Merged
        );

        // Apply extreme i128 edges between fresh/existing nodes and verify non-corruption.
        let mut uf_ov = uf.clone();
        let edge = rng.pick_i128_edge();
        let _ = uf_ov.union_offset(VarId(2), VarId(0), i128::MAX);
        let out = uf_ov.union_offset(VarId(3), VarId(2), edge);
        if out == UnionOutcome::Overflow {
            assert!(!uf_ov.is_bottom());
            assert_eq!(uf_ov.diff(VarId(1), VarId(0)), Some(7));
            assert_eq!(uf_ov.bounds_of(VarId(0)), Some((Some(10), Some(20))));
            assert_eq!(uf_ov.bounds_of(VarId(1)), Some((Some(17), Some(27))));
        }

        // Extreme bound shift on a shifted node must fail closed without corrupting bounds.
        let mut uf_b = uf.clone();
        let b_out = uf_b.constrain_bounds(VarId(1), Some(i128::MIN), Some(i128::MAX));
        if b_out == UnionOutcome::Overflow {
            assert!(!uf_b.is_bottom());
            assert_eq!(uf_b.bounds_of(VarId(0)), Some((Some(10), Some(20))));
            assert_eq!(uf_b.bounds_of(VarId(1)), Some((Some(17), Some(27))));
        }
    }
    Ok(())
}

/// Fuzzes path-compression aliasing, rank-merge direction alternation, `ensure_var`,
/// `reset()`, and `meet`/`join` lattice soundness against concrete `i128` models.
pub fn fuzz_aliasing_compression_and_lattice(rng: &mut SeedRng, trials: usize) -> TestRes {
    let mut reusable = LabeledUf::new(4);
    for trial in 0..trials {
        let n = rng.range_usize(10, 40);
        let mut m1 = vec![0i128; n];
        let mut m2 = vec![0i128; n];
        for i in 0..n {
            m1[i] = i128::from(rng.range_i64(-50, 50));
            m2[i] = i128::from(rng.range_i64(-50, 50));
        }
        // Share a subset of exact offsets between m1 and m2 so join preserves non-trivial classes.
        let shared = n / 3;
        for i in 1..shared {
            let delta = i128::from(rng.range_i64(-5, 5));
            m1[i] = m1[i - 1] + delta;
            m2[i] = m2[i - 1] + delta;
        }

        let b1 = build_random_uf_for_model(&m1, rng, true);
        let b2 = build_random_uf_for_model(&m2, rng, false);

        // Verify join soundness: every implied diff/bound in join holds in BOTH m1 and m2.
        let mut joined = b1.join(&b2);
        assert!(
            !joined.is_bottom(),
            "trial {trial}: join of two SAT models must not be bottom"
        );
        for i in 0..n {
            let vi = VarId(i as u32);
            if let Some((lo, hi)) = joined.bounds_of(vi) {
                if let Some(l) = lo {
                    assert!(m1[i] >= l && m2[i] >= l, "trial {trial}: join lo unsound");
                }
                if let Some(h) = hi {
                    assert!(m1[i] <= h && m2[i] <= h, "trial {trial}: join hi unsound");
                }
            }
            for j in (i + 1)..n {
                let vj = VarId(j as u32);
                if let Some(d) = joined.diff(vi, vj) {
                    assert_eq!(m1[i] - m1[j], d, "trial {trial}: join diff unsound on m1");
                    assert_eq!(m2[i] - m2[j], d, "trial {trial}: join diff unsound on m2");
                }
            }
        }

        // Verify meet soundness on two states derived from the SAME model m1.
        let b1_alt = build_random_uf_for_model(&m1, rng, false);
        let mut met = b1.meet(&b1_alt);
        assert!(
            !met.is_bottom(),
            "trial {trial}: meet of compatible states must be SAT"
        );
        for (i, &val) in m1.iter().enumerate() {
            let vi = VarId(i as u32);
            if let Some((lo, hi)) = met.bounds_of(vi) {
                if let Some(l) = lo {
                    assert!(val >= l);
                }
                if let Some(h) = hi {
                    assert!(val <= h);
                }
            }
        }

        // Stress reset() + auto-grow ensure_var without leaking stale aliases.
        reusable.reset();
        assert!(!reusable.is_bottom());
        let hi_var = VarId((n + 5) as u32);
        assert_eq!(
            reusable.union_offset(hi_var, VarId(0), 11),
            UnionOutcome::Merged
        );
        assert_eq!(reusable.diff(hi_var, VarId(0)), Some(11));
        assert_eq!(reusable.diff(VarId(1), VarId(0)), None);
    }
    Ok(())
}

fn build_random_uf_for_model(
    model: &[i128],
    rng: &mut SeedRng,
    grow_from_small: bool,
) -> LabeledUf {
    let n = model.len();
    let mut uf = LabeledUf::new(if grow_from_small { 2 } else { n });
    let edges = n.saturating_mul(2);
    for _ in 0..edges {
        let a = rng.range_usize(0, n - 1);
        let b = rng.range_usize(0, n - 1);
        let out = uf.union_offset(VarId(a as u32), VarId(b as u32), model[a] - model[b]);
        assert!(matches!(
            out,
            UnionOutcome::Merged | UnionOutcome::Redundant
        ));
        if rng.coin(1, 3) {
            // Trigger interleaved path compression.
            let q = rng.range_usize(0, n - 1);
            let _ = uf.canonical_repr(VarId(q as u32));
        }
    }
    for (i, &val) in model.iter().enumerate() {
        if rng.coin(1, 2) {
            let pad_lo = i128::from(rng.range_i64(0, 10));
            let pad_hi = i128::from(rng.range_i64(0, 10));
            let out = uf.constrain_bounds(VarId(i as u32), Some(val - pad_lo), Some(val + pad_hi));
            assert!(matches!(
                out,
                UnionOutcome::Merged | UnionOutcome::Redundant
            ));
        }
    }
    uf
}
