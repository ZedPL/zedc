//! Pure-Zed selfhost oracle harness for Wave 49 (`memory_plan_classify`, `memory_plan_check`,
//! `memory_plan_arena_check`, `rc_verify`, and `verify_combined`).

/// Pure-Zed oracle harness importing `zir.*` and `verify.*` mirrors directly.
/// Compiled once per test category and invoked across all 120+ generated binary ZIR workloads.
pub const PROBE_ORACLE_SRC: &str = r#"import hash.digest.{digest_zero};
import intern.interner.{StringInterner, interner_new};
import verify.cert_codec.{decode_verify_cert};
import verify.cert_replay.{combined_context_strict, verify_combined_cert, verify_combined_trace};
import verify.memory_plan_arena_check.{verify_region_arena_placements};
import verify.memory_plan_check.{
  build_memory_plan_cert,
  card_is_sound_demotion,
  placement_is_sound_demotion,
  verify_borrowed_atom_guard_sound,
  verify_memory_plan_cert_against_truth,
};
import zir.codec_bin.{decode_binary};
import zir.facts_repr.{edge_fact_needs_rc};
import zir.ir.{Node, Region, ZirModule, zir_edge_fact, zir_node_inputs, zir_node_outputs};
import zir.ir_ops.{IdSpan};
import zir.memory_plan.{
  NodeElisionPlan,
  RegionElisionPlan,
  StaticCard,
  StaticMemoryPlan,
  StaticPlacement,
  node_elision_plan_empty,
  region_elision_plan_empty,
  static_card_tag,
};
import zir.memory_plan_classify.{
  allows_branch_drop_stack_local,
  borrowed_slot_may_retain,
  is_fresh_unique_node_output,
  is_record_only_ty,
  is_stack_local_eligible_node,
};
import zir.memory_plan_run.{analyze_static_memory};
import zir.rc_insert.{plan_module_rc};
import zir.rc_model.{ModuleRcPlan, NodeRcOps, RcOp, RegionRcPlan, node_rc_ops_empty, region_rc_plan_empty};
import zir.rc_verify.{verify_rc_balance};

local bytes_to_ints(bs: Bytes) -> [int] = loop i {
  initial .acc: [int] = [];
  while i < bs.len;
  acc' = acc.push(bs[i]);
}.acc;

local mix_fp(acc: int, bit: bool) -> int = (acc * 131 + if bit { 1 } else { 0 }) mod 1000000007;

local check_demotion_matrix() -> bool = card_is_sound_demotion(#dynamic, #unique)
  && card_is_sound_demotion(#dynamic, #borrowed)
  && card_is_sound_demotion(#dynamic, #knownShared)
  && !card_is_sound_demotion(#dynamic, #scalar)
  && !card_is_sound_demotion(#unique, #dynamic)
  && !card_is_sound_demotion(#borrowed, #dynamic)
  && placement_is_sound_demotion(#heap, #stackLocal(0))
  && placement_is_sound_demotion(#heap, #regionArena(0))
  && !placement_is_sound_demotion(#heap, #register)
  && !placement_is_sound_demotion(#register, #heap)
  && !placement_is_sound_demotion(#stackLocal(0), #heap)
  && !placement_is_sound_demotion(#regionArena(0), #heap)
  && verify_borrowed_atom_guard_sound(true, true, true)
  && verify_borrowed_atom_guard_sound(false, false, true)
  && !verify_borrowed_atom_guard_sound(true, false, true);

w49_check_classify(bs: Bytes) -> int = if !check_demotion_matrix() { -1 } else {
  match decode_binary(bytes_to_ints(bs), interner_new()) {
    #err(_) -> -2,
    (_, m) -> {
      fp1 = loop nid {
        initial .acc = 17;
        while nid < m.nodes.len;
        node = m.nodes[nid];
        ins = match zir_node_inputs(m, nid) { #none -> [], #some(xs) -> xs };
        outs = match zir_node_outputs(m, nid) { #none -> [], #some(xs) -> xs };
        a1 = mix_fp(acc, is_fresh_unique_node_output(m, node.kind, ins, outs));
        a2 = mix_fp(a1, is_stack_local_eligible_node(m, node.kind, ins, outs));
        acc' = loop s {
          initial .sa = a2;
          while s < ins.len;
          sa' = mix_fp(sa, borrowed_slot_may_retain(m, node.kind, s, ins, outs));
        }.sa;
      }.acc;
      loop vid {
        initial .acc = fp1;
        while vid < m.values.len;
        a1 = mix_fp(acc, allows_branch_drop_stack_local(m, vid));
        acc' = mix_fp(a1, is_record_only_ty(m, vid));
      }.acc
    },
  }
};

local forge_card_rejected(m: ZirModule, it: StringInterner, plan: StaticMemoryPlan) -> bool {
  if plan.value_card.len == 0 { true } else {
    c0 = plan.value_card[0] else #outOfBounds -> #dynamic;
    forged: StaticCard = if static_card_tag(c0) == 0 { #unique } else { #scalar };
    vc = plan.value_card.set(0, forged) else #outOfBounds -> [];
    bad_plan = plan with { value_card = vc };
    match build_memory_plan_cert(m, it, bad_plan) {
      #err(_) -> false,
      #ok(bc) -> match verify_memory_plan_cert_against_truth(m, it, bad_plan, plan, bc) {
        #err(#unsoundCardClaim(_, _, _)) -> true,
        _ -> false,
      },
    }
  }
}

local forge_place_rejected(m: ZirModule, it: StringInterner, plan: StaticMemoryPlan) -> bool {
  if plan.value_placement.len == 0 { true } else {
    p0 = plan.value_placement[0] else #outOfBounds -> #heap;
    forged: StaticPlacement = match p0 { #register -> #regionArena(0), _ -> #register };
    vp = plan.value_placement.set(0, forged) else #outOfBounds -> [];
    bad_plan = plan with { value_placement = vp };
    match build_memory_plan_cert(m, it, bad_plan) {
      #err(_) -> false,
      #ok(bc) -> match verify_memory_plan_cert_against_truth(m, it, bad_plan, plan, bc) {
        #err(#unsoundPlacementClaim(_, _, _)) -> true,
        _ -> false,
      },
    }
  }
}

local forge_elision_rejected(m: ZirModule, it: StringInterner, plan: StaticMemoryPlan) -> bool {
  n_ok = if plan.node_elisions.len == 0 { true } else {
    ne0 = plan.node_elisions[0] else #outOfBounds -> node_elision_plan_empty();
    bad_ne: NodeElisionPlan = ne0 with {
      elide_cow_check = true,
      unconditional_reuse = true,
      unconditional_dismantle = true,
      unique_pre_drop_mask = 1073741823,
    };
    nes = plan.node_elisions.set(0, bad_ne) else #outOfBounds -> [];
    bp = plan with { node_elisions = nes };
    match build_memory_plan_cert(m, it, bp) {
      #err(_) -> false,
      #ok(bc) -> match verify_memory_plan_cert_against_truth(m, it, bp, plan, bc) {
        #err(#unsoundNodeElision(_, _)) -> true,
        _ -> false,
      },
    }
  };
  r_ok = if plan.region_elisions.len == 0 { true } else {
    re0 = plan.region_elisions[0] else #outOfBounds -> region_elision_plan_empty();
    bad_re: RegionElisionPlan = re0 with { unique_exit_drop_mask = 1073741823 };
    res = plan.region_elisions.set(0, bad_re) else #outOfBounds -> [];
    bp = plan with { region_elisions = res };
    match build_memory_plan_cert(m, it, bp) {
      #err(_) -> false,
      #ok(bc) -> match verify_memory_plan_cert_against_truth(m, it, bp, plan, bc) {
        #err(#unsoundRegionElision(_, _)) -> true,
        _ -> false,
      },
    }
  };
  n_ok && r_ok
}

w49_check_mem_plan_cert(bs: Bytes) -> [int] = match decode_binary(bytes_to_ints(bs), interner_new()) {
  #err(_) -> [],
  (it, m) -> match plan_module_rc(m) {
    #err(_) -> [],
    #ok(rc) -> {
      empty_seeds: [[StaticCard]] = [];
      plan = analyze_static_memory(m, rc, empty_seeds);
      match build_memory_plan_cert(m, it, plan) {
        #err(_) -> [],
        #ok(cert) -> {
          v_ok = match verify_memory_plan_cert_against_truth(m, it, plan, plan, cert) {
            #ok -> true,
            #err(_) -> false,
          };
          bad_c = match verify_memory_plan_cert_against_truth(
            m,
            it,
            plan,
            plan,
            cert with { cert_digest = digest_zero() },
          ) {
            #err(#certMismatch(_)) -> true,
            _ -> false,
          };
          bad_m = match verify_memory_plan_cert_against_truth(
            m,
            it,
            plan,
            plan,
            cert with { module_digest = digest_zero() },
          ) {
            #err(#certMismatch(_)) -> true,
            _ -> false,
          };
          bad_p = match verify_memory_plan_cert_against_truth(
            m,
            it,
            plan,
            plan,
            cert with { plan_digest = digest_zero() },
          ) {
            #err(#certMismatch(_)) -> true,
            _ -> false,
          };
          if v_ok
            && bad_c
            && bad_m
            && bad_p
            && forge_card_rejected(m, it, plan)
            && forge_place_rejected(m, it, plan)
            && forge_elision_rejected(m, it, plan) {
            out1 = loop i {
              initial .acc: [int] = [];
              while i < cert.module_digest.bytes.len;
              acc' = acc.push(cert.module_digest.bytes[i]);
            }.acc;
            out2 = loop i {
              initial .acc = out1;
              while i < cert.plan_digest.bytes.len;
              acc' = acc.push(cert.plan_digest.bytes[i]);
            }.acc;
            loop i {
              initial .acc = out2;
              while i < cert.cert_digest.bytes.len;
              acc' = acc.push(cert.cert_digest.bytes[i]);
            }.acc
          } else { [] }
        },
      }
    },
  },
};

local arena_claim_rejected(
  m: ZirModule,
  rc: ModuleRcPlan,
  plan: StaticMemoryPlan,
  vid: int,
  enc: int,
) -> bool = if vid < 0 || vid >= plan.value_placement.len { true } else {
  vp = plan.value_placement.set(vid, #regionArena(enc));
  match verify_region_arena_placements(m, rc, plan with { value_placement = vp }) {
    #err(#unsoundPlacementClaim(_, _, _)) -> true,
    _ -> false,
  }
};

w49_check_arena_escape(bs: Bytes) -> int = match decode_binary(bytes_to_ints(bs), interner_new()) {
  #err(_) -> -1,
  (_, m) -> match plan_module_rc(m) {
    #err(_) -> -2,
    #ok(rc) -> {
      empty_seeds: [[StaticCard]] = [];
      plan = analyze_static_memory(m, rc, empty_seeds);
      match verify_region_arena_placements(m, rc, plan) {
        #err(_) -> -3,
        #ok(rep) -> {
          oob_rej = arena_claim_rejected(m, rc, plan, 0, 999999);
          res_rej = if m.regions.len == 0 { true } else {
            empty_ids: [int] = [];
            def_r: Region = Region(kind: #function, params: empty_ids, nodes: empty_ids, results: empty_ids);
            r0: Region = m.regions[0] else #outOfBounds -> def_r;
            loop i {
              initial .ok = true;
              while i < r0.results.len && ok;
              rv = r0.results[i];
              ok' = arena_claim_rejected(m, rc, plan, rv, 0);
            }.ok
          };
          param_rej = if m.regions.len == 0 { true } else {
            empty_ids: [int] = [];
            def_r: Region = Region(kind: #function, params: empty_ids, nodes: empty_ids, results: empty_ids);
            r0: Region = m.regions[0] else #outOfBounds -> def_r;
            loop i {
              initial .ok = true;
              while i < r0.params.len && ok;
              pv = r0.params[i];
              ok' = arena_claim_rejected(m, rc, plan, pv, 0);
            }.ok
          };
          scalar_rej = loop vid {
            initial .ok = true;
            initial .tested = 0;
            while vid < m.values.len && ok && tested < 3;
            needs = match zir_edge_fact(m, vid) { #none -> false, #some(ef) -> edge_fact_needs_rc(ef) };
            if !needs {
              ok' = arena_claim_rejected(m, rc, plan, vid, 0);
              tested' = tested + 1;
            };
          }.ok;
          if oob_rej && res_rej && param_rej && scalar_rej {
            rep.verified_arena_values * 10000 + rep.verified_arena_regions + 1
          } else { -4 }
        },
      }
    },
  },
};

w49_check_rc_tamper(bs: Bytes) -> int = match decode_binary(bytes_to_ints(bs), interner_new()) {
  #err(_) -> -1,
  (_, m) -> match plan_module_rc(m) {
    #err(_) -> -2,
    #ok(rc) -> match verify_rc_balance(m, rc) {
      #err(_) -> -3,
      #ok -> {
        miss_reg = if rc.regions_present.len == 0 { true } else {
          rp = rc.regions_present.set(0, false) else #outOfBounds -> [];
          match verify_rc_balance(m, rc with { regions_present = rp }) { #err(_) -> true, #ok -> false }
        };
        bad_order = if rc.regions.len == 0 { true } else {
          r0 = rc.regions[0] else #outOfBounds -> region_rc_plan_empty(0);
          if r0.node_order.len == 0 { true } else {
            empty_no: [int] = [];
            rs = rc.regions.set(0, r0 with { node_order = empty_no }) else #outOfBounds -> [];
            match verify_rc_balance(m, rc with { regions = rs }) { #err(_) -> true, #ok -> false }
          }
        };
        bad_drop = if rc.regions.len == 0 || m.values.len == 0 { true } else {
          r0 = rc.regions[0] else #outOfBounds -> region_rc_plan_empty(0);
          ops: [RcOp] = r0.exit_ops.push(#drop(0));
          rs = rc.regions.set(0, r0 with { exit_ops = ops }) else #outOfBounds -> [];
          match verify_rc_balance(m, rc with { regions = rs }) { #err(_) -> true, #ok -> false }
        };
        bad_reuse = if rc.node_ops.len == 0 || m.values.len == 0 { true } else {
          n0 = rc.node_ops[0] else #outOfBounds -> node_rc_ops_empty();
          pre1: [RcOp] = n0.pre.push(#tryReuse(0, 0));
          nos = rc.node_ops.set(0, n0 with { pre = pre1 }) else #outOfBounds -> [];
          match verify_rc_balance(m, rc with { node_ops = nos }) { #err(_) -> true, #ok -> false }
        };
        if miss_reg && bad_order && bad_drop && bad_reuse { 1 } else { -4 }
      },
    },
  },
};

w49_check_combined_cert(bs: Bytes, ok_cert_bs: Bytes, bad_cert_bs: Bytes) -> int = match decode_binary(
  bytes_to_ints(bs),
  interner_new(),
) {
  #err(_) -> -1,
  (it, m) -> match decode_verify_cert(bytes_to_ints(ok_cert_bs)) {
    #err(_) -> -2,
    #ok(ok_c) -> match decode_verify_cert(bytes_to_ints(bad_cert_bs)) {
      #err(_) -> -3,
      #ok(bad_c) -> {
        ctx = combined_context_strict();
        empty_states: [ZirModule] = [];
        ok1 = match verify_combined_cert(m, m, ok_c, it, ctx) { #ok(_) -> true, #err(_) -> false };
        ok2 = match verify_combined_trace(m, empty_states, ok_c, it, ctx) {
          #ok(_) -> true,
          #err(_) -> false,
        };
        rej_bad = match verify_combined_cert(m, m, bad_c, it, ctx) { #err(_) -> true, #ok(_) -> false };
        rej_init = match verify_combined_cert(
          m,
          m,
          ok_c with { initial_addr = digest_zero(), final_addr = digest_zero() },
          it,
          ctx,
        ) {
          #err(#initialHashMismatch) -> true,
          _ -> false,
        };
        rej_fin = match verify_combined_cert(m, m, ok_c with { final_addr = digest_zero() }, it, ctx) {
          #err(#invalidCert(_)) -> true,
          _ -> false,
        };
        if ok1 && ok2 && rej_bad && rej_init && rej_fin { 1 } else { -4 }
      },
    },
  },
};

main() -> int = if check_demotion_matrix() { 42 } else { 0 };
"#;
