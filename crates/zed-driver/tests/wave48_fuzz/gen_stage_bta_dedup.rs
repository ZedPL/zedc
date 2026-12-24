//! Category 4 (32 seeded PRNG instances): Pure-Zed `zed/selfhost/stage/**` PE caching,
//! constant canonicalization, collision-free specialization key hashing, and residual
//! topological ordering fuzzer exercising:
//! - `stage.core_const`: `const_val_eq`, `const_val_mem_bytes`, `hash_const_val`
//! - `stage.eval_cache`: `pe_cache_new`, `pe_cache_key_for_call`, `pe_cache_insert`,
//!   `pe_cache_get`, `pe_cache_contains_hex` (hit/miss accounting & collision freedom)
//! - `stage.residual_topo_kahn`: `kahn_sort_slot_graph` (deterministic topological ordering)
//! - `stage.p2_core.limits`: `stage_limits_default`.

use super::harness::{JitRunner, TestRes, link_selfhost_driver, verify_program_4way};
use super::prng::{FuzzProgram, SeedRng};

const STAGE_DEDUP_DRIVER_SRC: &str = r#"
import hash.digest.{digest_eq};
import hash.hasher.{hasher_with_domain};
import intern.interner.{interner_intern, interner_new};
import resolve.model.{DefId};
import intern.interner.{SymId};
import stage.core_const.{const_val_eq, const_val_mem_bytes, hash_const_val};
import zir.ir_ops.{ConstVal};
import stage.eval_cache.{
  pe_cache_contains_hex,
  pe_cache_get,
  pe_cache_insert,
  pe_cache_key_for_call,
  pe_cache_new,
};
import stage.p2_core.limits.{stage_limits_default};
import stage.residual_topo_kahn.{kahn_sort_slot_graph};

mk_cv_int(x: int) -> ConstVal = #int(x);
mk_cv_bool(b: bool) -> ConstVal = #bool(b);
mk_cv_unit() -> ConstVal = #unit;
mk_cv_atom(s: SymId) -> ConstVal = #atom(s);

/// Runs one seeded PRNG specialization-key & PE-cache deduplication instance.
fuzz_stage_dedup_case(def_a: int, def_b: int, arg0: int, arg1: int, flip_bool: int) -> int {
  (it0, s_tag) = interner_intern(interner_new(), "spec_key_tag");
  v0 = mk_cv_int(arg0);
  v1 = mk_cv_int(arg1);
  vb = mk_cv_bool(flip_bool != 0);
  v_unit = mk_cv_unit();
  v_atom = mk_cv_atom(s_tag);

  // 1. `const_val_eq` reflexivity, symmetry, and hash determinism.
  eq_ok = const_val_eq(v0, mk_cv_int(arg0))
    && const_val_eq(v_unit, mk_cv_unit())
    && const_val_eq(v_atom, mk_cv_atom(s_tag))
    && (const_val_eq(v0, v1) == (arg0 == arg1));
  h_a = hash_const_val(hasher_with_domain("wave48_value"), v0, #some(it0)).finish;
  h_b = hash_const_val(hasher_with_domain("wave48_value"), mk_cv_int(arg0), #some(it0)).finish;
  h_c = hash_const_val(hasher_with_domain("wave48_value"), mk_cv_int(arg0 + 1), #some(it0)).finish;
  hash_ok = digest_eq(h_a, h_b) && !digest_eq(h_a, h_c);
  mem_ok = const_val_mem_bytes(v_unit) > 0
    && const_val_mem_bytes(vb) > 0
    && const_val_mem_bytes(v0) > 0
    && const_val_mem_bytes(v_atom) > 0;

  // 2. `pe_cache_key_for_call` collision-freedom & `PeCache` hit/miss dedup accounting.
  k1 = pe_cache_key_for_call(DefId(raw: def_a), [v0, vb], it0);
  k1_dup = pe_cache_key_for_call(DefId(raw: def_a), [mk_cv_int(arg0), vb], it0);
  k2 = pe_cache_key_for_call(DefId(raw: def_a), [mk_cv_int(arg0 + 1), vb], it0);
  k3 = pe_cache_key_for_call(DefId(raw: def_b), [v0, vb], it0);
  keys_ok = digest_eq(k1, k1_dup)
    && !digest_eq(k1, k2)
    && (digest_eq(k1, k3) == (def_a == def_b));

  c0 = pe_cache_new();
  (c1, miss1) = pe_cache_get(c0, k1);
  c2 = pe_cache_insert(c1, k1, #evaluated(v0));
  c3 = pe_cache_insert(c2, k2, #residualized(#nonStaticOperand));
  (c4, hit1) = pe_cache_get(c3, k1);
  (c5, hit2) = pe_cache_get(c4, k2);
  cache_ok = (match miss1 { #none -> true, _ -> false })
    && (match hit1 { #evaluated(cv) -> const_val_eq(cv, v0), _ -> false })
    && (match hit2 { #residualized(#nonStaticOperand) -> true, _ -> false })
    && pe_cache_contains_hex(c5, k1.to_hex)
    && pe_cache_contains_hex(c5, k2.to_hex)
    && c5.misses == 1
    && c5.hits == 2;

  // 3. Deterministic residual Kahn topological sort on a 4-node diamond DAG (0 -> 1, 0 -> 2, 1 & 2 -> 3).
  topo = kahn_sort_slot_graph([0, 1, 2, 3], [[], [0], [0], [1, 2]]);
  t0 = topo[0] else #outOfBounds -> -1;
  t3 = topo[3] else #outOfBounds -> -1;
  lim = stage_limits_default();
  topo_ok = topo.len == 4 && t0 == 0 && t3 == 3 && lim.work_limit > 0 && lim.mem_limit_bytes > 0;

  if eq_ok && hash_ok && mem_ok && keys_ok && cache_ok && topo_ok { 1 } else { -1 }
}

main() -> int {
  c0 = fuzz_stage_dedup_case(7, 9, 13, 21, 0);
  c1 = fuzz_stage_dedup_case(7, 7, -42, -42, 1);
  c2 = fuzz_stage_dedup_case(11, 12, 0, 1, 1);
  if c0 == 1 && c1 == 1 && c2 == 1 { 4804 } else { -1 }
}
"#;

/// Runs 32 deterministic seeded PRNG instances on `zed/selfhost/stage/{core_const,eval_cache,
/// residual_topo_kahn,p2_core.limits}` and verifies 4-way differential parity + stripped `< 1 MB` ELF.
pub fn run_stage_bta_dedup_fuzz_32(rng: &mut SeedRng) -> TestRes {
    let linked = link_selfhost_driver("wave48_stage_dedup", &[], &[], STAGE_DEDUP_DRIVER_SRC)?;

    // 1. Full 4-way differential parity + deep stripped AOT ELF audit (< 1 MB).
    let prog = FuzzProgram {
        category: "cat4_stage_bta_dedup",
        tag: "wave48_selfhost_stage_dedup_4way".to_string(),
        source: linked.clone(),
        expected_canonical: Some("int:4804".to_string()),
        audit_elf_deep: true,
    };
    let out = verify_program_4way(&prog)?;

    // 2. Run 32 seeded PRNG instances through poisoned-heap Post-PE JIT.
    let runner = JitRunner::compile("wave48_stage_dedup_jit", &linked)?;
    let fid = runner.fid("fuzz_stage_dedup_case")?;
    for case_idx in 0..32_usize {
        let def_a = rng.range_i64(1, 500);
        let def_b = if rng.chance(1, 4) {
            def_a
        } else {
            def_a + rng.range_i64(1, 50)
        };
        let arg0 = rng.range_i64(-10_000, 10_000);
        let arg1 = if rng.chance(1, 3) {
            arg0
        } else {
            rng.range_i64(-10_000, 10_000)
        };
        let flip_bool = i64::from(rng.chance(1, 2));
        let ok = runner.call_ints_i64(fid, &[def_a, def_b, arg0, arg1, flip_bool])?;
        if ok != 1 {
            return Err(format!(
                "[cat4_stage_dedup case {case_idx}] failed (def_a={def_a}, def_b={def_b}, arg0={arg0}, arg1={arg1}): ok={ok}"
            )
            .into());
        }
    }

    eprintln!(
        "[wave48-cat4] selfhost stage.eval_cache+core_const+topo: 32/32 seeded instances PASS | 4-way={} | stripped_elf={} B (< 1 MB) | live=0 | poison=0",
        out.canonical, out.aot_size_bytes
    );
    Ok(())
}
