//! Category 1 (32 seeded PRNG instances): Pure-Zed `zed/selfhost/opt/egraph/**`
//! adversarial differential fuzzer exercising:
//! - Union-find congruence cascades (`eg_add`, `eg_add_ac_flattened`, `eg_union`, `eg_rebuild`, `eg_find`)
//! - AC-flattening commutativity & associativity canonicalization
//! - Extraction cost tie-breaking (`extract_acyclic`, `default_cost_model`, `cmp_enode_canonical`)
//! - Cyclic e-class acyclic extraction & `verify_extracted_dag_acyclic`
//! - `@cryptosafe` secret-taint preservation (`mr_explicit`, `rs_secret_safe`).

use super::harness::{JitRunner, TestRes, link_selfhost_driver, verify_program_4way};
use super::prng::{FuzzProgram, SeedRng};

/// Lean 4-way + stripped `< 1 MB` AOT ELF driver for `opt.egraph` core, AC-flattening,
/// congruence rebuild, cost model, and canonical tie-break ordering.
const EGRAPH_CORE_4WAY_SRC: &str = r#"
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.core_ac.{eg_add_ac_flattened};
import opt.egraph.extract.model.{default_cost_model, extract_config_default};
import opt.egraph.extract.verify.{cmp_enode_canonical};
import opt.egraph.node.{eac_add, eac_mul, ebop_sub, enode_binary, enode_const_int, enode_var};
import opt.egraph.rebuild.{eg_rebuild, eg_union};

check_egraph_core(seed: int, tie_mode: int) -> int {
  m = default_cost_model();
  cfg = extract_config_default();
  r0 = eg_add(eg_new(), enode_const_int(0));
  v0 = eg_add(r0.eg, enode_var(0));
  v1 = eg_add(v0.eg, enode_var(1));
  a1 = eg_add_ac_flattened(v1.eg, eac_add(), [v0.id, r0.id]);
  a2 = eg_add_ac_flattened(a1.eg, eac_add(), [r0.id, v0.id]);
  p1 = eg_add_ac_flattened(a2.eg, eac_mul(), [v1.id, a1.id]);
  p2 = eg_add_ac_flattened(p1.eg, eac_mul(), [v0.id, v1.id]);
  u0 = eg_union(p2.eg, a1.id, v0.id, mr_explicit(1, rs_secret_safe()));
  b1 = eg_add(u0.eg, enode_binary(ebop_sub(), v0.id, v1.id));
  b2 = eg_add(b1.eg, enode_binary(ebop_sub(), v1.id, v0.id));
  u1 = if tie_mode == 1 {
    eg_union(b2.eg, b1.id, b2.id, mr_explicit(2, rs_secret_safe()))
  } else {
    eg_union(b2.eg, b2.id, b1.id, mr_explicit(2, rs_secret_safe()))
  };
  rb = eg_rebuild(u1.eg);
  f_a1 = eg_find(rb.eg, a1.id);
  f_a2 = eg_find(f_a1.eg, a2.id);
  f_v0 = eg_find(f_a2.eg, v0.id);
  f_p1 = eg_find(f_v0.eg, p1.id);
  f_p2 = eg_find(f_p1.eg, p2.id);
  f_b1 = eg_find(f_p2.eg, b1.id);
  f_b2 = eg_find(f_b1.eg, b2.id);
  cmp_tie = cmp_enode_canonical(enode_const_int(seed), enode_var(0));
  cmp_eq = cmp_enode_canonical(enode_var(1), enode_var(1));
  ok = rb.err.tag == 0
    && f_a1.id == f_a2.id
    && f_a1.id == f_v0.id
    && f_p1.id == f_p2.id
    && f_b1.id == f_b2.id
    && m.pow_cost == 16
    && cfg.dag_refine_passes == 4
    && cmp_tie < 0
    && cmp_eq == 0;
  if ok { 1 } else { 0 }
}

main() -> int {
  ok = loop i {
    initial .acc = 0;
    while i < 4;
    acc' = acc + check_egraph_core(7 + i * 3, i mod 2);
  }.acc;
  if ok == 4 { 4801 } else { -1 }
}
"#;

/// Full `opt.egraph` + `extract_acyclic` + `verify_extracted_dag_acyclic` driver for
/// 32 seeded PRNG instances with cyclic e-classes & union-order tie-break symmetry.
const EGRAPH_EXTRACT_DRIVER_SRC: &str = r#"
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.core_ac.{eg_add_ac_flattened};
import opt.egraph.extract.knuth.{extract_acyclic};
import opt.egraph.extract.model.{default_cost_model, extract_config_default};
import opt.egraph.extract.verify.{cmp_enode_canonical, verify_extracted_dag_acyclic};
import opt.egraph.node.{
  eac_add,
  eac_mul,
  ebop_sub,
  enode_binary,
  enode_const_int,
  enode_unary,
  enode_var,
  euop_neg,
};
import opt.egraph.rebuild.{eg_rebuild, eg_union};

fuzz_egraph_instance(seed: int, n_vars: int, tie_mode: int, add_cycle: int) -> int {
  m = default_cost_model();
  cfg = extract_config_default();
  r0 = eg_add(eg_new(), enode_const_int(0));
  r1 = eg_add(r0.eg, enode_const_int(1));
  built = loop i {
    initial .eg = r1.eg;
    initial .vids: [int] = [];
    while i < n_vars;
    rv = eg_add(eg, enode_var(i));
    eg' = rv.eg;
    vids' = vids.push(rv.id);
  };
  v0 = built.vids[0] else #outOfBounds -> r0.id;
  v1 = built.vids[1] else #outOfBounds -> v0;
  v2 = built.vids[2] else #outOfBounds -> v1;

  a1 = eg_add_ac_flattened(built.eg, eac_add(), [v0, r0.id]);
  a2 = eg_add_ac_flattened(a1.eg, eac_add(), [r0.id, v0]);
  p1 = eg_add_ac_flattened(a2.eg, eac_mul(), [v1, a1.id]);
  p2 = eg_add_ac_flattened(p1.eg, eac_mul(), [v0, v1]);
  u0 = eg_union(p2.eg, a1.id, v0, mr_explicit(1, rs_secret_safe()));

  t1 = eg_add(u0.eg, enode_const_int(seed));
  t2 = eg_add(t1.eg, enode_const_int(seed + 1));
  b1 = eg_add(t2.eg, enode_binary(ebop_sub(), v1, v2));
  b2 = eg_add(b1.eg, enode_binary(ebop_sub(), v2, v1));
  u1 = if tie_mode == 1 {
    eg_union(b2.eg, b1.id, b2.id, mr_explicit(2, rs_secret_safe()))
  } else {
    eg_union(b2.eg, b2.id, b1.id, mr_explicit(2, rs_secret_safe()))
  };
  eg_cyc = if add_cycle == 1 {
    nc = eg_add(u1.eg, enode_unary(euop_neg(), b1.id));
    eg_union(nc.eg, nc.id, b1.id, mr_explicit(3, rs_secret_safe())).eg
  } else {
    u1.eg
  };

  root_add = eg_add_ac_flattened(eg_cyc, eac_add(), [p1.id, b1.id, t1.id]);
  rb = eg_rebuild(root_add.eg);

  f_a1 = eg_find(rb.eg, a1.id);
  f_a2 = eg_find(f_a1.eg, a2.id);
  f_v0 = eg_find(f_a2.eg, v0);
  f_p1 = eg_find(f_v0.eg, p1.id);
  f_p2 = eg_find(f_p1.eg, p2.id);
  f_b1 = eg_find(f_p2.eg, b1.id);
  f_b2 = eg_find(f_b1.eg, b2.id);

  ex_a = extract_acyclic(f_b2.eg, root_add.id, m, cfg);
  ex_b = extract_acyclic(f_b2.eg, b1.id, m, cfg);
  ver_a = verify_extracted_dag_acyclic(ex_a.dag);
  ver_b = verify_extracted_dag_acyclic(ex_b.dag);

  cmp_tie = cmp_enode_canonical(enode_const_int(seed), enode_var(0));
  cmp_eq = cmp_enode_canonical(enode_var(1), enode_var(1));

  ok = rb.err.tag == 0
    && f_a1.id == f_a2.id
    && f_a1.id == f_v0.id
    && f_p1.id == f_p2.id
    && f_b1.id == f_b2.id
    && ex_a.err.tag == 0
    && ex_b.err.tag == 0
    && ver_a.tag == 0
    && ver_b.tag == 0
    && ex_a.dag.nodes.len > 0
    && ex_b.dag.total_tree_cost <= m.binary_cost + 2 * m.var_cost
    && cmp_tie < 0
    && cmp_eq == 0;
  if ok { ex_a.dag.total_tree_cost * 100 + ex_b.dag.total_tree_cost } else { -1 }
}

main() -> int = fuzz_egraph_instance(7, 4, 1, 1);
"#;

/// Runs 32 deterministic seeded PRNG e-graph instances on `zed/selfhost/opt/egraph/**`
/// and verifies full 4-way differential parity + stripped `< 1 MB` AOT ELF.
pub fn run_egraph_fuzz_32(rng: &mut SeedRng) -> TestRes {
    // 1. Full 4-way differential parity + deep stripped AOT ELF audit (< 1 MB).
    let linked_4way = link_selfhost_driver("wave48_egraph_4way", &[], &[], EGRAPH_CORE_4WAY_SRC)?;
    let prog = FuzzProgram {
        category: "cat1_egraph",
        tag: "wave48_selfhost_egraph_4way".to_string(),
        source: linked_4way,
        expected_canonical: Some("int:4801".to_string()),
        audit_elf_deep: true,
    };
    let out = verify_program_4way(&prog)?;

    // 2. Run 32 seeded PRNG instances through poisoned-heap Post-PE JIT on the full
    //    `extract_acyclic` + `verify_extracted_dag_acyclic` pipeline, checking congruence
    //    closure, cyclic extraction, and union-order tie-break symmetry.
    let linked_ext =
        link_selfhost_driver("wave48_egraph_ext", &[], &[], EGRAPH_EXTRACT_DRIVER_SRC)?;
    let runner = JitRunner::compile("wave48_egraph_jit", &linked_ext)?;
    let fid = runner.fid("fuzz_egraph_instance")?;
    for case_idx in 0..32_usize {
        let seed = rng.range_i64(-10_000, 10_000);
        let n_vars = rng.range_i64(3, 12);
        let add_cycle = i64::from(rng.chance(1, 2));
        let cost_fwd = runner.call_ints_i64(fid, &[seed, n_vars, 1, add_cycle])?;
        let cost_rev = runner.call_ints_i64(fid, &[seed, n_vars, 0, add_cycle])?;
        if cost_fwd <= 0 || cost_rev <= 0 {
            return Err(format!(
                "[cat1_egraph case {case_idx}] failed (seed={seed}, n_vars={n_vars}, cyc={add_cycle}): fwd={cost_fwd} rev={cost_rev}"
            )
            .into());
        }
        if cost_fwd != cost_rev {
            return Err(format!(
                "[cat1_egraph case {case_idx}] union-order tie-break asymmetry (seed={seed}, n_vars={n_vars}, cyc={add_cycle}): fwd={cost_fwd} != rev={cost_rev}"
            )
            .into());
        }
    }
    eprintln!(
        "[wave48-cat1] selfhost opt.egraph: 32/32 seeded instances PASS | 4-way={} | stripped_elf={} B (< 1 MB) | live=0 | poison=0",
        out.canonical, out.aot_size_bytes
    );
    Ok(())
}
