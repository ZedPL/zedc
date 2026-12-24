//! Categories 3 & 4 (40 programs): Surface 2D bilinear `nested_fix(edges, seeds, fuel)`
//! cyclic edge/seed insertion, retraction, re-insertion, and under-fueled `#boundary` recovery,
//! cross-checked with `zed_rt::dbsp::MutableReach`.

use zed_rt::dbsp::{FixTerminationWitness, MutableReach};
use zed_rt::{FixConfig, WaveStamp, ZBatch, ZEntry, ZSetError};

use super::harness::TestRes;
use super::prng::{FuzzProgram, SeedRng, fmt_zset_triples};

type Batch = ZBatch<i64, i64>;

fn zb(xs: &[(i64, i64, i64)]) -> Result<Batch, ZSetError> {
    ZBatch::from_unsorted(xs.iter().map(|&(k, v, w)| ZEntry::new(k, v, w)))
}

/// Runs 20 seeded `MutableReach` 2D bilinear `nested_fix` cyclic waves and verifies
/// non-negative distinct snapshots and rollback-free fuel exhaustion atomicity.
pub fn verify_runtime_nested_fix_bilinear(rng: &mut SeedRng) -> TestRes {
    for idx in 0..20usize {
        let fuel = FixConfig::with_witness(32, FixTerminationWitness::ExplicitFuel { fuel: 32 })?;
        let mut r = MutableReach::new(&ZBatch::empty(), fuel)?;
        let n_nodes = rng.range_i64(4, 7);
        let mut edges_w0 = Vec::new();
        for u in 1..n_nodes {
            edges_w0.push((u, u + 1, 1));
        }
        edges_w0.push((n_nodes, 2, 1)); // cycle back to 2
        let seed_w0 = vec![(1, 0, 1)];
        let o0 = r.step(WaveStamp::root(0), &zb(&seed_w0)?, &zb(&edges_w0)?)?;
        assert!(o0.iterations > 0, "reach {idx} wave 0 must iterate");
        assert!(
            r.distinct_snapshot()
                .entries()
                .iter()
                .all(|e| e.weight == 1),
            "reach {idx} distinct snapshot must have unit positive weights"
        );

        // Wave 1: retract bridge edge (1, 2) -> cycle nodes 2..=n_nodes must retract cleanly!
        let _ = r.step(WaveStamp::root(1), &zb(&[])?, &zb(&[(1, 2, -1)])?)?;
        assert_eq!(r.distinct_snapshot(), zb(&[(1, 0, 1)])?);

        // Wave 2: re-insert bridge edge (1, 2) + add second seed -> all nodes reachable again!
        let _ = r.step(
            WaveStamp::root(2),
            &zb(&[(n_nodes + 1, 0, 1)])?,
            &zb(&[(1, 2, 1), (n_nodes + 1, 3, 1)])?,
        )?;
        assert!(r.distinct_snapshot().len() >= n_nodes as usize);

        // Wave 3: under-fueled MutableReach must fail closed without mutating snapshot.
        let tiny = FixConfig::with_witness(1, FixTerminationWitness::ExplicitFuel { fuel: 1 })?;
        let mut r_tiny = MutableReach::new(&ZBatch::empty(), tiny)?;
        let before = r_tiny.distinct_snapshot();
        let chain = zb(&[(1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1)])?;
        assert!(
            r_tiny
                .step(WaveStamp::root(0), &zb(&[(1, 0, 1)])?, &chain)
                .is_err()
        );
        assert_eq!(r_tiny.distinct_snapshot(), before);
    }
    Ok(())
}

/// Generates 20 deterministic Zed 4-way programs calling surface `nested_fix` with cyclic
/// signed edge + seed waves, retractions, and re-insertions.
pub fn generate_nested_fix_cyclic_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let cyc_len = rng.range_i64(3, 5);
            let alt_root = cyc_len + 2;
            let mut e0 = Vec::new();
            for u in 1..cyc_len {
                e0.push((u, u + 1, 1));
            }
            e0.push((cyc_len, 2, 1));
            let e1 = vec![(1, 2, -1)];
            let e2 = vec![(1, 2, 1)];
            let e3 = vec![(1, 2, -1), (alt_root, 3, 1)];
            let s0 = vec![(1, 0, 1)];
            let s3 = vec![(1, 0, -1), (alt_root, 0, 1)];
            let fuel = rng.range_i64(16, 32);

            let source = format!(
                r#"
main() -> Stream(ZSet(int, int)) {{
  edges = [
    {e0},
    {e1},
    {e2},
    {e3},
  ];
  seeds = [
    {s0},
    zset([]),
    zset([]),
    {s3},
  ];
  nested_fix(edges, seeds, {fuel}) else #boundary -> []
}}
"#,
                e0 = fmt_zset_triples(&e0),
                e1 = fmt_zset_triples(&e1),
                e2 = fmt_zset_triples(&e2),
                e3 = fmt_zset_triples(&e3),
                s0 = fmt_zset_triples(&s0),
                s3 = fmt_zset_triples(&s3),
            );
            FuzzProgram {
                tag: format!("w19_c3_nested_fix_cyc_{i:02}"),
                category: "cat3_nested_fix_2d_bilinear_cycles",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}

/// Generates 20 deterministic Zed 4-way programs hammering under-fueled `#boundary` recovery
/// and full retraction cascades back to empty Z-sets in `nested_fix`.
pub fn generate_nested_fix_boundary_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let hops = rng.range_i64(4, 6);
            let mut chain = Vec::new();
            let mut retract = Vec::new();
            for u in 1..hops {
                chain.push((u, u + 1, 1));
                retract.push((u, u + 1, -1));
            }
            let tiny_fuel = rng.range_i64(1, 2);
            let full_fuel = hops * 4 + 4;
            let source = format!(
                r#"
run_underfueled() -> Stream(ZSet(int, int)) {{
  edges = [{chain}];
  seeds = [zset([(1, 0, 1)])];
  nested_fix(edges, seeds, {tiny_fuel}) else #boundary -> []
}}

run_full_retract() -> Stream(ZSet(int, int)) {{
  edges = [{chain}, {retract}];
  seeds = [zset([(1, 0, 1)]), zset([(1, 0, -1)])];
  nested_fix(edges, seeds, {full_fuel}) else #boundary -> []
}}

main() -> int {{
  b = run_underfueled();
  c = run_full_retract();
  b.len * 100 + c.len
}}
"#,
                chain = fmt_zset_triples(&chain),
                retract = fmt_zset_triples(&retract),
            );
            FuzzProgram {
                tag: format!("w19_c4_nested_fix_bnd_{i:02}"),
                category: "cat4_nested_fix_fuel_boundary_retract",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}
