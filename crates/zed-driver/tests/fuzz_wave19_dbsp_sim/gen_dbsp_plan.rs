//! Categories 1 & 2 (40 programs): DBSP `DbspPlanHandle` (`stage` / `prepare` / `commit` /
//! `rollback` / `prepare_with(StepControl::Abort)`) differential verification + 4-way Zed
//! bilinear Z-set & epoch staging programs.

use std::collections::BTreeMap;

use zed_rt::abi_dbsp_ops::MAP_MUL_VAL;
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspPlanBuilder, JoinColumn, JoinProjection, PlanNode, PlanOp, StepControl,
};
use zed_rt::{DbspError, ZBatch, ZEntry, ZSetError};

use super::harness::TestRes;
use super::prng::{FuzzProgram, SeedRng, fmt_int_vec};

type Batch = ZBatch<i64, i64>;
type ZMap = BTreeMap<(i64, i64), i64>;

fn zb(xs: &[(i64, i64, i64)]) -> Result<Batch, ZSetError> {
    ZBatch::from_unsorted(xs.iter().map(|&(k, v, w)| ZEntry::new(k, v, w)))
}

fn build_witness_answer_plan(const_key: i64) -> Result<(CompiledDbspPlan, PlanNode), DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let proj = JoinProjection {
        key: JoinColumn::Const(const_key),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: MAP_MUL_VAL,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let _ = b.output("witness", w)?;
    let _ = b.output("answer", a)?;
    Ok((b.build()?, w))
}

fn integrate_map(acc: &mut ZMap, batch: &Batch) {
    for e in batch.entries() {
        let slot = acc.entry((e.key, e.val)).or_insert(0);
        *slot += e.weight;
        if *slot == 0 {
            acc.remove(&(e.key, e.val));
        }
    }
}

fn batch_oracle_eval(const_key: i64, l: &ZMap, r: &ZMap) -> (ZMap, ZMap) {
    let mut w = ZMap::new();
    for (&(k, _), &wl) in l {
        for (_, &wr) in r.range((k, i64::MIN)..=(k, i64::MAX)) {
            let slot = w.entry((const_key, k)).or_insert(0);
            *slot += wl * wr;
        }
    }
    w.retain(|_, v| *v != 0);
    let total: i64 = w.values().sum();
    let mut a = ZMap::new();
    if total > 0 {
        a.insert((const_key, 0), 1);
    }
    (w, a)
}

fn map_to_batch(m: &ZMap) -> Result<Batch, ZSetError> {
    let xs: Vec<(i64, i64, i64)> = m.iter().map(|(&(k, v), &w)| (k, v, w)).collect();
    zb(&xs)
}

fn random_delta_batch(
    rng: &mut SeedRng,
    max_key: i64,
    max_entries: usize,
) -> Result<Batch, ZSetError> {
    let count = rng.range_usize(1, max_entries);
    let mut xs = Vec::with_capacity(count);
    for _ in 0..count {
        let k = rng.range_i64(1, max_key);
        let w = if rng.next_bool() { 1 } else { -1 };
        xs.push((k, 0, w));
    }
    zb(&xs)
}

/// Runs 20 seeded `DbspPlanHandle` `stage`/`prepare`/`commit` sequences against the batch oracle.
pub fn verify_runtime_plan_prepare_commit(rng: &mut SeedRng) -> TestRes {
    for idx in 0..20usize {
        let const_key = rng.range_i64(3, 19);
        let (plan, _) = build_witness_answer_plan(const_key)?;
        let wp = plan.output_port("witness").ok_or("missing witness port")?;
        let ap = plan.output_port("answer").ok_or("missing answer port")?;
        let mut h = plan.instantiate()?;
        let (mut l_acc, mut r_acc) = (ZMap::new(), ZMap::new());
        let waves = rng.range_usize(3, 6);
        for _ in 0..waves {
            let dl1 = random_delta_batch(rng, 5, 3)?;
            let dr1 = random_delta_batch(rng, 5, 3)?;
            let dl2 = random_delta_batch(rng, 5, 2)?;
            let dr2 = random_delta_batch(rng, 5, 2)?;
            h.stage(&[dl1.clone(), dr1.clone()])?;
            h.stage(&[dl2.clone(), dr2.clone()])?;
            assert!(
                h.has_pending(),
                "plan {idx} must have pending staged deltas"
            );
            let prepared: Vec<Batch> = h.prepare()?.iter().cloned().collect();
            assert!(h.is_prepared(), "plan {idx} must be prepared");
            let committed: Vec<Batch> = h.commit()?.iter().cloned().collect();
            assert_eq!(
                prepared, committed,
                "plan {idx} prepare/commit delta mismatch"
            );
            integrate_map(&mut l_acc, &dl1);
            integrate_map(&mut l_acc, &dl2);
            integrate_map(&mut r_acc, &dr1);
            integrate_map(&mut r_acc, &dr2);
            let (bw, ba) = batch_oracle_eval(const_key, &l_acc, &r_acc);
            assert_eq!(h.output_snapshot(wp), Some(map_to_batch(&bw)?));
            assert_eq!(h.output_snapshot(ap), Some(map_to_batch(&ba)?));
        }
        assert_eq!(h.epoch(), waves as u64);
    }
    Ok(())
}

/// Runs 20 seeded `DbspPlanHandle` `prepare_with(Abort)` / `rollback()` / `PlanPhase` sequences.
pub fn verify_runtime_plan_rollback_abort(rng: &mut SeedRng) -> TestRes {
    for idx in 0..20usize {
        let const_key = rng.range_i64(5, 23);
        let (plan, join_node) = build_witness_answer_plan(const_key)?;
        let mut h = plan.instantiate()?;
        let d0 = [
            random_delta_batch(rng, 4, 3)?,
            random_delta_batch(rng, 4, 3)?,
        ];
        let _ = h.step(&d0)?;
        let before = h.snapshot_state();

        // 1. Mid-wave abort hook leaves state bit-identical.
        let d1 = [
            random_delta_batch(rng, 4, 3)?,
            random_delta_batch(rng, 4, 3)?,
        ];
        h.stage(&d1)?;
        let err = h.prepare_with(&mut |n| {
            if n == join_node {
                StepControl::Abort
            } else {
                StepControl::Continue
            }
        });
        assert_eq!(
            err.err(),
            Some(DbspError::StepAborted {
                node: join_node.index()
            })
        );
        assert!(!h.is_prepared() && !h.has_pending());
        assert_eq!(
            h.snapshot_state(),
            before,
            "abort mutated state on plan {idx}"
        );

        // 2. Full prepare followed by explicit rollback preserves state bit-identically.
        h.stage(&d1)?;
        let staged: Vec<Batch> = h.prepare()?.iter().cloned().collect();
        assert!(matches!(h.prepare(), Err(DbspError::PlanPhase { .. })));
        h.rollback();
        assert!(!h.is_prepared() && !h.has_pending());
        assert_eq!(
            h.snapshot_state(),
            before,
            "rollback mutated state on plan {idx}"
        );

        // 3. Clean retry after rollback matches staged preview exactly.
        let retry: Vec<Batch> = h.step(&d1)?.iter().cloned().collect();
        assert_eq!(retry, staged, "retry diverged after rollback on plan {idx}");
        assert!(matches!(h.commit(), Err(DbspError::PlanPhase { .. })));
    }
    Ok(())
}

/// Generates 20 deterministic Zed 4-way programs hammering DBSP bilinear join & staging commits.
pub fn generate_dbsp_prepare_commit_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let k = rng.range_usize(4, 7);
            let da0: Vec<i64> = (0..k).map(|_| rng.range_i64(-3, 4)).collect();
            let db0: Vec<i64> = (0..k).map(|_| rng.range_i64(-3, 4)).collect();
            let da1: Vec<i64> = (0..k).map(|_| rng.range_i64(-3, 4)).collect();
            let db1: Vec<i64> = (0..k).map(|_| rng.range_i64(-3, 4)).collect();
            let source = format!(
                r#"
zadd(a: [int], b: [int]) -> [int] = loop i {{
  initial out: [int] = [];
  while i < a.len;
  av = a[i] else #outOfBounds -> 0;
  bv = b[i] else #outOfBounds -> 0;
  out' = out.push(av + bv);
  out'
}};

zmul(a: [int], b: [int]) -> [int] = loop i {{
  initial out: [int] = [];
  while i < a.len;
  av = a[i] else #outOfBounds -> 0;
  bv = b[i] else #outOfBounds -> 0;
  out' = out.push(av * bv);
  out'
}};

bilinear_delta(ap: [int], bp: [int], da: [int], db: [int]) -> [int] {{
  t1 = zmul(da, bp);
  t2 = zmul(ap, db);
  t3 = zmul(da, db);
  zadd(zadd(t1, t2), t3)
}}

zsum(xs: [int]) -> int = loop i {{
  initial .acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * (i + 1);
}}.acc;

main() -> int {{
  z0 = for _ in 0..<{k} {{ 0 }};
  da0 = {da0};
  db0 = {db0};
  da1 = {da1};
  db1 = {db1};
  dw0 = bilinear_delta(z0, z0, da0, db0);
  a1 = zadd(z0, da0);
  b1 = zadd(z0, db0);
  dw1 = bilinear_delta(a1, b1, da1, db1);
  a2 = zadd(a1, da1);
  b2 = zadd(b1, db1);
  inc_w = zadd(dw0, dw1);
  batch_w = zmul(a2, b2);
  diff = zsum(inc_w) - zsum(batch_w);
  if diff == 0 {{ zsum(inc_w) * 10 + 1 }} else {{ -999 }}
}}
"#,
                da0 = fmt_int_vec(&da0),
                db0 = fmt_int_vec(&db0),
                da1 = fmt_int_vec(&da1),
                db1 = fmt_int_vec(&db1),
            );
            FuzzProgram {
                tag: format!("w19_c1_dbsp_commit_{i:02}"),
                category: "cat1_dbsp_plan_prepare_commit",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}

/// Generates 20 deterministic Zed 4-way programs hammering two-phase prepare/rollback/abort recovery.
pub fn generate_dbsp_rollback_abort_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let k = rng.range_usize(4, 7);
            let base: Vec<i64> = (0..k).map(|_| rng.range_i64(-4, 5)).collect();
            let bad_d: Vec<i64> = (0..k).map(|_| rng.range_i64(2, 9)).collect();
            let ok_d: Vec<i64> = (0..k).map(|_| rng.range_i64(-2, 3)).collect();
            let cap = rng.range_i64(5, 12);
            let source = format!(
                r#"
struct PlanState {{
  epoch: int,
  committed: [int],
  staged: [int],
  prepared: bool,
}}

zadd(a: [int], b: [int]) -> [int] = loop i {{
  initial out: [int] = [];
  while i < a.len;
  av = a[i] else #outOfBounds -> 0;
  bv = b[i] else #outOfBounds -> 0;
  out' = out.push(av + bv);
  out'
}};

max_abs(xs: [int]) -> int = loop i {{
  initial .m = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  av = if v < 0 {{ -v }} else {{ v }};
  m' = if av > m {{ av }} else {{ m }};
}}.m;

prepare_tx(st: PlanState, delta: [int], limit: int) -> PlanState | #abort {{
  cand = zadd(st.committed, delta);
  if max_abs(cand) > limit {{ #abort }}
  else {{ PlanState(epoch: st.epoch, committed: st.committed, staged: cand, prepared: true) }}
}}

commit_tx(st: PlanState) -> PlanState {{
  if st.prepared {{
    PlanState(epoch: st.epoch + 1, committed: st.staged, staged: [], prepared: false)
  }} else {{ st }}
}}

rollback_tx(st: PlanState) -> PlanState {{
  PlanState(epoch: st.epoch, committed: st.committed, staged: [], prepared: false)
}}

checksum(xs: [int]) -> int = loop i {{
  initial .acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * (i + 3);
}}.acc;

main() -> int {{
  s0 = PlanState(epoch: 0, committed: {base}, staged: [], prepared: false);
  s_aborted = prepare_tx(s0, {bad_d}, {cap}) else #abort -> rollback_tx(s0);
  s_prep = prepare_tx(s_aborted, {ok_d}, 999) else #abort -> rollback_tx(s_aborted);
  s_rb = rollback_tx(s_prep);
  s_ok = prepare_tx(s_rb, {ok_d}, 999) else #abort -> rollback_tx(s_rb);
  s_done = commit_tx(s_ok);
  s_done.epoch * 10000 + checksum(s_done.committed) + checksum(s_rb.committed)
}}
"#,
                base = fmt_int_vec(&base),
                bad_d = fmt_int_vec(&bad_d),
                ok_d = fmt_int_vec(&ok_d),
            );
            FuzzProgram {
                tag: format!("w19_c2_dbsp_rollback_{i:02}"),
                category: "cat2_dbsp_plan_rollback_abort",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}
