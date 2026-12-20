//! Pure-Zed selfhost 4-way `< 1 MB` stripped ELF probe and Core-0 Hardware-PMU `1x -> 8x`
//! scaling benchmark kernels for Wave 49.

/// Self-contained 4-way differential parity & `< 1 MB` stripped ELF probe exercising
/// `zir.memory_plan_classify` across `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`
/// without pulling in heavy hash/replay tables so the stripped ELF stays strictly `< 1 MB`.
pub const PROBE_FOURWAY_SRC: &str = r#"import zir.memory_plan_classify.{MAX_STACK_LOCAL_TUPLE_ARITY, prim_links_slot0_only};

local score_classify(k: int) -> int {
  ok1 = MAX_STACK_LOCAL_TUPLE_ARITY == 16;
  ok2 = prim_links_slot0_only(#arrayGet)
    && prim_links_slot0_only(#arraySlice)
    && prim_links_slot0_only(#bytesSlice)
    && prim_links_slot0_only(#strSlice);
  ok3 = !prim_links_slot0_only(#arrayLen)
    && !prim_links_slot0_only(#arrayPush)
    && !prim_links_slot0_only(#tupleMake);
  if ok1 && ok2 && ok3 { k + MAX_STACK_LOCAL_TUPLE_ARITY } else { 0 }
}

main() -> int {
  xs = [1, 2, 3, 4];
  ys = xs.push(5);
  s = score_classify(26);
  if ys.len == 5 && s == 42 { s } else { 0 }
}
"#;

/// Zero-allocation Core-0 Hardware-PMU kernels (`O(1)` and `O(n)` zero-alloc + `O(n^2)` negative
/// control) isolated from heavy hash constant tables so `BytesExpectation::ExpectZero` holds
/// strictly at `0` bytes.
pub const PROBE_PMU_ZALLOC_SRC: &str = r#"import zir.memory_plan_classify.{MAX_STACK_LOCAL_TUPLE_ARITY, prim_links_slot0_only};

w49_bench_o1_guards(n: int) -> int {
  ok = MAX_STACK_LOCAL_TUPLE_ARITY == 16
    && prim_links_slot0_only(#arrayGet)
    && !prim_links_slot0_only(#arrayLen);
  if ok && n >= 0 { 1 } else { 0 }
}

w49_bench_zalloc_linear_guards(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  ok = MAX_STACK_LOCAL_TUPLE_ARITY == 16
    && prim_links_slot0_only(#arrayGet)
    && !prim_links_slot0_only(#arrayLen);
  acc' = acc + if ok { 1 } else { 0 };
}.acc;

w49_bench_neg_quadratic(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = loop j {
    initial .inner = acc;
    while j < n;
    inner' = (inner + i + j + 1) mod 1000003;
  }.inner;
}.acc;

main() -> int = w49_bench_o1_guards(8) + w49_bench_zalloc_linear_guards(8);
"#;

/// Core-0 Hardware-PMU `1x -> 8x` heap-allocating `O(n)` scaling benchmark kernels exercising
/// `memory_plan_check` + `memory_plan_arena_check` + `rc_verify`.
pub const PROBE_PMU_SRC: &str = r#"import hash.digest.{digest_zero};
import intern.interner.{interner_new, sym_id};
import span.types.{span_synthetic};
import verify.memory_plan_arena_check.{verify_region_arena_placements};
import verify.memory_plan_check.{
  build_memory_plan_cert,
  placement_is_sound_demotion,
  verify_memory_plan_cert_against_truth,
};
import zir.ir.{FuncDef, Region, ZirModule, zir_module_new};
import zir.memory_plan.{
  NodeElisionPlan,
  RegionElisionPlan,
  StaticCard,
  StaticMemoryPlan,
  StaticMemoryPlanStats,
  StaticPlacement,
  node_elision_plan_empty,
  region_elision_plan_empty,
  static_memory_plan_digest,
};
import zir.rc_insert.{plan_module_rc};
import zir.rc_verify.{verify_rc_balance};

w49_bench_alloc_mem_plan_cert(n: int) -> int {
  cards: [StaticCard] = loop i {
    initial .acc: [StaticCard] = [];
    while i < n;
    acc' = acc.push(if i mod 2 == 0 { #unique } else { #dynamic });
  }.acc;
  places: [StaticPlacement] = loop i {
    initial .acc: [StaticPlacement] = [];
    while i < n;
    acc' = acc.push(#heap);
  }.acc;
  nes: [NodeElisionPlan] = loop i {
    initial .acc: [NodeElisionPlan] = [];
    while i < n;
    acc' = acc.push(node_elision_plan_empty());
  }.acc;
  res: [RegionElisionPlan] = [region_elision_plan_empty()];
  plan = StaticMemoryPlan(
    value_card: cards,
    value_placement: places,
    node_elisions: nes,
    region_elisions: res,
    func_return_cards: [],
    func_param_seeds: [],
    stats: StaticMemoryPlanStats(
      unique_values: n div 2,
      known_shared_values: 0,
      borrowed_values: 0,
      stack_local_values: 0,
      elided_cow_checks: 0,
      unconditional_reuses: 0,
      unconditional_dismantles: 0,
      unique_drops: 0,
      shared_drops: 0,
    ),
  );
  m0 = zir_module_new();
  it = interner_new();
  dig = static_memory_plan_digest(plan);
  p_ok = placement_is_sound_demotion(#heap, #regionArena(0));
  match build_memory_plan_cert(m0, it, plan) {
    #err(_) -> 0,
    #ok(cert) -> match verify_memory_plan_cert_against_truth(m0, it, plan, plan, cert) {
      #ok -> if p_ok { dig.bytes.len + cards.len } else { 0 },
      #err(_) -> 0,
    },
  }
}

w49_bench_alloc_rc_arena_linear(n: int) -> int {
  m0 = zir_module_new();
  regs: [Region] = loop i {
    initial .acc: [Region] = [];
    while i < n;
    acc' = acc.push(Region(kind: #function, params: [], nodes: [], results: []));
  }.acc;
  funcs: [FuncDef] = loop i {
    initial .acc: [FuncDef] = [];
    while i < n;
    acc' = acc.push(FuncDef(name: sym_id(i + 1), body: i, exported: i == 0, span: span_synthetic()));
  }.acc;
  m: ZirModule = m0 with { regions = regs, funcs = funcs };
  match plan_module_rc(m) {
    #err(_) -> 0,
    #ok(rc) -> match verify_rc_balance(m, rc) {
      #err(_) -> 0,
      #ok -> {
        empty_plan = StaticMemoryPlan(
          value_card: [],
          value_placement: [],
          node_elisions: [],
          region_elisions: [],
          func_return_cards: [],
          func_param_seeds: [],
          stats: StaticMemoryPlanStats(
            unique_values: 0,
            known_shared_values: 0,
            borrowed_values: 0,
            stack_local_values: 0,
            elided_cow_checks: 0,
            unconditional_reuses: 0,
            unconditional_dismantles: 0,
            unique_drops: 0,
            shared_drops: 0,
          ),
        );
        match verify_region_arena_placements(m, rc, empty_plan) {
          #ok(rep) -> funcs.len + rep.verified_arena_values + digest_zero().bytes.len,
          #err(_) -> 0,
        }
      },
    },
  }
}

main() -> int = w49_bench_alloc_mem_plan_cert(4) + w49_bench_alloc_rc_arena_linear(4);
"#;
