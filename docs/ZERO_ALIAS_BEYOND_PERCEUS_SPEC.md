# Zero-Aliasing & Algebraic Beyond-Perceus Compiler Optimization Specification

**Status:** Normative Compiler-Engineering Specification (`ZedPL/zedc`, pure-Zed self-hosted compiler)
**Scope:** Catalog of compiler optimizations, static invariants, tiny trusted-computing-base (TCB) verification gates, and zero-trust Lean 4 soundness theorems unlocked beyond Koka and Lean 4 Perceus by Zed's impossibility of value aliasing and its algebraic/category-theoretic core.
**Normative Cross-References:** [design/05-compilation-and-runtime/01-zir-and-memory.md](../design/05-compilation-and-runtime/01-zir-and-memory.md), [design/05-compilation-and-runtime/03-optimization-and-certs.md](../design/05-compilation-and-runtime/03-optimization-and-certs.md), [design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md](../design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md), [design/05-compilation-and-runtime/10-unified-memory-plan.md](../design/05-compilation-and-runtime/10-unified-memory-plan.md).

---

## 1. Architectural Premise: Why Zed Surpasses Koka & Lean 4 Perceus

Classical Perceus (Koka, Lean 4 functional-but-in-place, FBIP) solves garbage-free functional memory management by inserting exact reference-count (`dup`/`drop`) operations and pairing last-use drops with same-shape reuse tokens (`reset`/`reuse`) checked dynamically at runtime (`if rc == 1`). Zed inherits exact Perceus reference counting as its **fail-closed fallback floor**, then systematically compiles away headers, `rc == 1` branches, interior RC traffic, intermediate heap allocations, coordination barriers, and runtime alias checks via two structural axioms enforced across the entire language and IR:

1. **Axiom Z1 — Impossibility of Value Aliasing ("No Current Value of a Mutable Place"):**
   - Zed has no mutable references, no interior mutability (`RefCell`/`IORef`), and no cyclic value pointers. Every heap cell is born strictly after all children it points to (`SingleOriginDag` / `HeapDAG`: $\forall p, c.\; \text{ChildEdge}(H, p, c) \implies c < p$).
   - Under well-formed Perceus heaps (`WellFormed`: `HeapBounded`, `HeapDAG`, and `RcExact` where $\text{rc}(p) = \text{rootRefs}(E, p) + \text{heapRefs}(H, p)$), the absence of any other live root or heap-internal alias is **logically equivalent** to runtime uniqueness:
     $$\text{NoMutablePlaceAlias}(H, E, p) \iff \text{rc}(p) = 1$$
     (mechanized as `noMutablePlaceAlias_iff_rc_eq_one` in `verify/lean/PerceusNoAliasStaticReuseSound.lean`).
   - Consequently, any consumed `rc == 1` buffer is **provably address-disjoint** from every simultaneously live read-only input buffer (`rc1_output_disjoint_backing_addrs` in `verify/lean/NoAliasVectorLoadSound.lean`), eliminating C/LLVM-style pointer-aliasing uncertainty by theorem.

2. **Axiom Z2 — Algebraic & Category-Theoretic Core:**
   - ZIR (`zed/selfhost/zir/`) is a Regionalized Value-State Dependence Graph (RVSDG) with explicit structured regions (`Theta`, `Gamma`, `ElseHandle`, `ParFork`) and $\alpha$-invariant BLAKE3 content addressing.
   - Collections, loops, and distributed operators carry verifiable algebraic witnesses: injective key maps, homomorphic reducers, idempotent sets, bounded join-semilattices with finite-height ascending-chain-condition (ACC) ranks, and typed Low-ZIR representations.
   - Every optimization lowering is **strictly fail-closed** behind an independent tiny-TCB certificate checker (`zed/selfhost/verify/`, `zed/backend/mop_verify/`) and zero-trust Lean 4 proofs (`lean --trust=0 -DwarningAsError=true`) containing explicit negative-control counterexample theorems.

### 1.1 Comparative Taxonomy: Koka vs. Lean 4 Perceus vs. ZedPL Beyond-Perceus

| Optimization Axis | Koka Perceus / FBIP | Lean 4 Perceus / FBIP | ZedPL Beyond-Perceus (UMP + Passes #1–#9) |
|---|---|---|---|
| `rc == 1` uniqueness checks | Dynamic `if rc == 1` at reuse/copy-on-write (CoW) | Dynamic `isExclusive` at reuse/CoW | **Static `UNIQ=1` branch & CoW slow-path elision** + loop-preheader hoisting (`ir_opt_arr_uniq.zed`, `ssa_ump_elide.zed`) |
| Header overhead on linear values | Full RC header on all heap objects | Full RC header on all heap objects | **Pass #1: 16 B `S1RcHdr` elided (`16 -> 0` B)** on non-escaping `#card1Linear` values (`card1_elision.zed`) |
| Multi-consumer shared lifetimes | Per-consumer `dup`/`drop` pairs | Borrow inference for calls; RC in forks | **Pass #2: Region-dominated borrow elision** (`0` interior RC ops across `ParFork`/`Gamma` joins, `region_borrow.zed`) |
| Fallible update ownership | Conservative `dup` before fallible call | Conservative `dup` on error arms | **Outcome-conditioned argument restitution** ($O(P \cdot (V+E))$) + residual-shell `DismantleTake` (`outcome_disjoint.zed`) |
| Borrowed interior pointers & slices | Heap slice or boxed view with RC | Subarray wrapper with RC | **Pass #6: 2-register `(ptr, len)` `BorrowedSlice`** + `ir_verify_no_interior_uaf` (`ir_opt_borrow_slice.zed`) |
| Loop-carried aggregate boxing | Boxed per iteration or reuse token | Boxed per iteration or reuse token | **Multi-block diamond PHI & `Theta` nested-record SROA** + inter-procedural `UMP-3A` SROA (`ir_opt_escape_sroa.zed`, `loop_record_sroa.zed`) |
| Slot reuse across types / sizes | Same-constructor / same-size reuse | Same-size constructor reuse | **Pass #4: Cross-type size-class reuse (`16..=4096` B)** with 2-way split & adjacent coalesce (`size_class_reuse.zed`) |
| Subgraph / tree reclamation | Per-node recursive/iterative drop | Per-node drop | **Passes #3 & #5: single-entry single-exit (SESE) bump-arena mark-reset** (`O(1)` bulk drop + `@cryptosafe` wipe, `bump_frame.zed`, `ir_opt_bump_arena.zed`) |
| Multi-stage collection & codec pipelines | Local stream fusion | Local array/list fusion | **Laws `M1`–`M6`: Algebraic map/set deforestation & $k$-stage push-automaton codec fusion** (`cross_fn_fuse/`, `carrier_fuse/`, `codec_fuse/`) |
| Distributed / fixpoint coordination | N/A | N/A | **CALM monotone `fix` (pen-lane) vs. `gen` (commitment-lane) minimal barrier elision** (`calm_verdict.zed`, `ir_opt_monotone_fix.zed`) |
| Vectorization alias checks & codegen safety | Backend heuristic / none | C/LLVM backend alias analysis | **Pass #8: Zero-overlap-check AVX2/NEON `NoAlias`** + typed Low-ZIR/RC/MOP verifier (`noalias_vec.zed`, `mop_verify/`) |

### 1.2 The Unified Memory Plan (UMP) Cost-Tier Descent

Every SSA value $v$ in ZIR receives a certified triple $\text{MemoryPlan}(v) = (\text{Materialization}(v), \text{Ownership}(v), \text{Algebra}(v))$ driven monotonically down the cost hierarchy (`zed/selfhost/zir/memory_plan.zed`, `design/05-compilation-and-runtime/10-unified-memory-plan.md`):

| Tier | `StaticPlacement` / Materialization | `StaticCard` / Ownership | Runtime Heap & RC Cost |
|---|---|---|---|
| **Tier 0** | `Elided::FusedStream` | `Scalar` / vanished | `0` B heap, `0` B stack, `0` RC ops |
| **Tier 1** | `Elided::Scalarized` (SROA / niche) | `Scalar` (SSA registers) | `0` B heap, `0` B stack, `0` RC ops |
| **Tier 2** | `Placed::StackLocal` / `REFCOUNT_FRAME` | `Unique` (frame-scoped) | `0` B heap, `0` RC header, `0` `free()` |
| **Tier 3** | `Placed::RegionArena(r)` (Passes #3/#5) | `RegionScoped(r)` | Bump alloc, $O(1)$ bulk `resetTop`, `0` RC ops |
| **Tier 4a** | `Placed::Heap` | `Borrowed` (Pass #2 / Pass #6) | Existing heap, `0` `Dup`, `0` `Drop` |
| **Tier 4b** | `Placed::Heap` | `Unique` (`Card == 1`, Pass #1) | `0` `rc == 1` branches, `0` CoW paths, headerless or direct `free` |
| **Tier 4c** | `Placed::Heap` | `KnownShared` (`rc >= 2`) | Bare `rc -= 1` (`0` free branch), direct allocate-new |
| **Tier 4d** | `Placed::Heap` | `Dynamic` (`rc >= 1`) | General Perceus exact RC / `TryReuse` / CoW fallback |

---

## 2. Static `UNIQ=1` Branch Elision, Headerless Linear Values & Polyvariant Specialization

### 2.1 Static Ownership-Cardinality Lattice & Sound Demotion

`zed/selfhost/zir/memory_plan.zed`, `zed/selfhost/zir/rc_alias.zed`, and `zed/selfhost/opt/rc_specialize/mem_plan.zed` compute an $O(V + E)$ forward dataflow analysis over the height-2 bounded lattice:
$$\bot \sqsubset \{\text{Unique}(\text{rc}=1),\; \text{Borrowed},\; \text{KnownShared}(\text{rc} \ge 2)\} \sqsubset \text{Dynamic}(\text{rc} \ge 1)$$
Transfer rules preserve exact concretization (`CardEnvSound` in `verify/lean/PerceusNoAliasStaticReuseSound.lean`):
- **Fresh allocation** (`is_fresh_alloc_prim`: `ArrayMake`, `MapMake`, `SetMake`, `RecordMake`, `TupleMake`, `ClosureMake`, `RopeConcat`) originates at `Unique`.
- **Linear in-place mutators** (`is_linear_cow_mutator`: `ArrayPush`, `ArraySet`, `MapSet`, `RecordWith`, `TryReuse`) map `Unique -> Unique` with zero runtime check.
- **`RcOp::Dup(v)`** promotes both source and duplicate to `KnownShared` (or `Dynamic` across joins).
- **`Gamma` merges** take the lattice join ($\text{Unique} \sqcup \text{Unique} = \text{Unique}$; $\text{Unique} \sqcup \text{KnownShared} = \text{Dynamic}$).
- **`Theta` loop-carried slots** iterate at most twice per slot: a `Unique` accumulator threaded linearly through the loop body with zero `Dup` remains `Unique` on every iteration (`genLoop_static_zero_checks_and_exact_gen`).
- **Tiny-TCB Certification (`zed/selfhost/verify/memory_plan_check.zed`):** `verify_memory_plan_cert_against_truth` checks domain-separated BLAKE3-256 commitments, `card_is_sound_demotion` (forbidding promotion of `Dynamic`/`KnownShared` to `Unique`, verified by `neg_ctrl_demote_dynamic_to_unique_unsound`), and subset elision bitmasks in $O(V + E)$ time.

### 2.2 Pass #1: Header-Free `Card == 1` Elision, CoW Removal & Loop-Preheader Uniqueness Hoisting

When a value is certified `Unique` (`Card == 1`), three cascading elisions trigger:

1. **16-Byte Header Elimination (`zed/selfhost/opt/rc_specialize/card1_elision.zed`):** Non-escaping `#card1Linear` heap allocations strip the 16-byte `S1RcHdr` (`S1_RC_HDR_BYTES = 16 -> 0`), perform direct in-place updates, and emit an unconditional `free` at the unique last use (`card1_header_elision_sound` in `verify/lean/BeyondPerceusSound.lean`). Declined sites record structured `OptFallback` telemetry; `verify_card1_plan` fails closed on any escaping alias (`neg_card1_escaping_alias_uaf`).
2. **Post-Perceus Lowering (`zed/selfhost/codegen/ssa_ump_elide.zed`, `zed/backend/{x64,arm64,wasm}_full/ump_elide.zed`):**
   - `should_elide_cow` deletes the `FLAT_RC_OFF` load, `cmp rc, 1`, and cold CoW clone block on `ArrayPush`/`ArraySet`/`MapSet`/`RecordWith`.
   - `RcOp::TryReuse` lowers to unconditional in-place overwrite (`0` `rc` check, `0` alloc fallback).
   - `RcOp::DismantleTake` lowers to a bare field word load (`0` `rc` check, `0` `inc_rc`, `0` C-ABI `rt_restitute` call).
   - `RcOp::DropResidual` and `RcOp::Drop` lower to unconditional `drop_unique` (`0` `rc` load/decrement/branch).
   - In debug/verification builds (`ZED_RT_ASSERT_UNIQUE=1`), `emit_ump_assert_unique_if_poison` asserts every `Unique`-marked header actually holds runtime `rc == 1` (`unique_poison_trips() == 0`).
3. **Multi-Site Loop-Carried Array Uniqueness Hoisting (`zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed`):** For single-preheader natural loops (`find_natural_loops`) carrying a non-aliased array lineage across `emit_fast_flat_arr_set` and `emit_fast_flat_arr_get_*` sites, hoists `arr_init != 0`, flat non-RC `meta` (`#flat = 16384`, `#mask = 16392`), `rc == 1` (`OFF[#rc] = -16`), `len` (`OFF[#len] = 0`), and `data_p` (`OFF[#data] = 16`) out of the loop body, threading paired `uniq` block-parameters validated fail-closed via `ir_validate` (`ArrUniqCowElideSound.lean`, `FlatArrCowUniqSound.lean`, `AcyclicArrayUniqueChainSound.lean`).

### 2.3 Polyvariant Ownership Specialization (`UMP-2`), Outcome Restitution, `@inPlace` (Pass #7) & Cross-Type Reuse (Pass #4)

- **Polyvariant Specialization (`zed/selfhost/opt/rc_specialize/pass.zed`, `verify/rc_spec_check.zed`):** Direct call sites passing `Unique` or `Borrowed` arguments to a callee whose default signature is `Dynamic` trigger bounded specialization ($K_{\text{spec\_rc}} = 4$ clones per function) with `verify_param_seeds_inductive` for self-recursive callees and profitability rollback (`profit.zed`), emitting an `RcSpecCert`.
- **Outcome-Conditioned Argument Restitution (`zed/selfhost/zir/rc/outcome_disjoint.zed`, `verify/outcome_disjoint_verify.zed`):** Solves independent two-point per-parameter rows (`present_p < spent_p`) in $O(P \cdot (V + E))$ time (avoiding $2^P$ subset blowup) to certify `can_restitute_default_arm` (`!may_return_unknown && all t in possible_atoms: t in covered || t in untouched`, `ZedVerify/OutcomeDisjointRestitution.lean`). Fallible updates (`xs.set(i, v) else #outOfBounds -> xs`) pass `xs` at `rc == 1` with **zero speculative `Dup`**; the error arm restitutes untouched ownership. Combined with residual-shell `DismantleTake`/`DropResidual` (`ir_opt_field_steal.zed`, `FieldStealFipReuseSound.lean`), nested field updates (`state with { map = state.map.patch(d) }`) execute in place at `rc == 1`.
- **Opt-In `@inPlace` (`fip`) Contract Verifier (Pass #7 — `zed/selfhost/opt/rc_specialize/inplace_contract.zed`, `zed/selfhost/stage1_driver/ir_opt_inplace_contract.zed`, `ir_opt_fip_reuse.zed`):** On `@inPlace`-annotated functions, statically verifies every update operates on `Card == 1` and every allocation pairs with a dominated `ReusePair` token (`match_perceus_reuse_pairs`), rejecting violations with an exact `InPlaceWitness` (`AliasCause`: `#escapedToReturn`, `#capturedInClosure`, `#aliasedByConsumer`, `#storedInSharedContainer`, `#parBranchShared`) or `FipDiag` (`#fipAllocLeak`, `#fipSharedEscapes`). Unannotated functions never fail compilation (`InPlaceContractFipSound.lean`, `ZeroAliasPerceusFipReuseSound.lean`).
- **Cross-Type Universal Size-Class & Split/Coalesce Reuse (Pass #4 — `zed/selfhost/opt/rc_specialize/size_class_reuse.zed`):** Pairs any dying unique slot (`16..=4096` B) with any subsequent allocation of matching size class across unrelated types (e.g., `AstExpr(32B) -> IrNode(32B)`), plus deterministic 2-way split (`64B -> 32B + 32B`) and adjacent-slot coalesce (`32B + 32B -> 64B`), enforcing `align_new <= align_old`, child pointer drop before overwrite, and `@cryptosafe` zero-scrubbing (`cross_type_size_class_reuse_sound`, `neg_reuse_shared_slot_corrupts_alias`, `neg_reuse_unscrubbed_cryptosafe_leaks_secret`).

---

## 3. Borrow-Dominated Interior-Pointer Safety & Zero-Copy Views

### 3.1 Whole-Program Borrow Inference & Pass #2 Region-Dominated Borrow Elision

1. **Whole-Program Greatest-Fixpoint Borrow Inference (`zed/selfhost/zir/rc_borrow.zed`, `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`):**
   - `rc_infer_borrow_masks` computes a monotone greatest fixpoint over the workspace call graph, refining parameter masks (`init_borrow_mask`, `inst_forces_owned`, `refine_fn_mask`, `enforce_tail_calls`) while respecting read-only non-escaping callee bodies and `@cryptosafe`/exported-ABI boundaries.
   - Under call-site zero-aliasing (borrowed arguments do not alias owned arguments) and caller liveness ($\text{rc} > 0$ on entry), eliding caller `s1_rc_dup` and callee `s1_rc_drop` saves exactly $2k$ RC operations per call with $k$ borrowed pointer arguments while preserving a compositional refcount-shift simulation (`HeapRcShifted` in `verify/lean/ZeroAliasBorrowInferSound.lean`) across arbitrary call depths, guaranteeing $\text{rc} > 0$ and bit-identical CoW decisions on all non-borrowed objects.
2. **Region-Dominated Borrow Elision (Pass #2 — `zed/selfhost/opt/rc_specialize/region_borrow.zed`):**
   - When a read-only allocation has $K > 1$ consumers all strictly enclosed beneath a single dominating join (`DomJoinKind`: `#parForkJoin`, `#gammaJoin`, or `#blockExit`), Pass #2 replaces all $K$ `dup` + $K$ `drop` pairs ($2K$ atomic RMWs under `ParFork`) with **$0$ interior RC operations** and a single unconditional `free` after the dominating join (`region_dominated_borrow_elision_sound`, `neg_borrow_escape_past_join_uaf` in `verify/lean/BeyondPerceusSound.lean`).

### 3.2 Borrowed Interior-Pointer Owner Liveness & Fail-Closed `ir_verify_no_interior_uaf`

When optimizations derive interior pointers into heap arrays, structs, or BigInt buffers (via `IR_ADD`, `IR_LOAD_I64`, `IR_SELECT`, or `IR_LOAD_F64`/`IR_STORE_F64`), Perceus liveness must keep the **owning base object** live until after every interior-pointer dereference. `verify/lean/BorrowedInteriorPtrRcSound.lean` mechanizes all five soundness pillars mirrored in `zed/selfhost/stage1_driver/{rc_pass_live,ir_opt_pmu_helpers_ext}.zed`:

1. **Interior-Pointer Owner Derivation (`rcMemBaseOwners`, `rcInstMemOwners`):** Monotonically tracks the set of owning base heap objects through pointer arithmetic (`IR_ADD`), field/header loads (`IR_LOAD_I64`), and conditional selects (`IR_SELECT`), preserving frame safety.
2. **Floating-Point Memory Owner Liveness (`rc_pass_live.zed`):** Intra-block backward liveness treats `IR_LOAD_F64` and `IR_STORE_F64` as full owner-keeping uses so flat `f64` array loads/stores never trigger premature parent drops.
3. **Guarded BigInt `s1_int_dup` Owner Preservation:** Small-int fast paths execute as a zero-RC no-op while heap BigInts conserve exact refcounts under strict load-dup-drop ordering.
4. **Fail-Closed `ir_verify_no_interior_uaf`:** Independent post-pass verifier rejecting any schedule where a base owner's `Drop` precedes or dominates an interior-pointer use, guaranteeing zero use-after-free (UAF) traps.
5. **`pmu_is_ro_call` `s1_int_drop` Exclusion (`ir_opt_pmu_helpers_ext.zed`):** Unconditionally excludes `s1_int_drop` from read-only call classification under all hints so GVN/CSE and load-forwarding treat drops as hard memory-write barriers.

### 3.3 Pass #6 Dominated-Lifetime `BorrowedSlice` & Passes #3/#5 Bump-Arena Mark-Reset Frames

- **Zero-Copy `BorrowedSlice` (`zed/selfhost/opt/rc_specialize/dom_slice.zed`, `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed`):**
  - Rewrites `s1_arr_slice`, `s1_bytes_slice`, `s1_str_slice`, and `s1_str_slice_cp` into a 2-register `(ptr, len)` view (`BorrowedSlice`: `heap_allocs = 0`, `rc_ops = 0`, `memcpy_bytes = 0`) whenever the static certificate proves: (a) `BoundsValid` ($0 \le \text{lo} \le \text{hi} \le \text{parent.len}$, $\text{parent.rc} \ge 1$), (b) `ParentLiveDominated` (all slice uses dominated by parent's live window; zero escaping stores, returns, phis, or unknown calls), and (c) `ZeroOverlappingWrites` (zero mutating calls or parent drops while live).
  - Mechanized in `verify/lean/DominatedBorrowSliceSound.lean` (`dominated_borrow_slice_elision_sound`, `nested_subslice_sound`, plus 4 negative controls: `neg_early_parent_drop_dangles`, `neg_aliasing_write_corrupts_slice`, `neg_invalid_bounds_hi_gt_len`, `neg_unbalanced_dup_leaks_refcount`).
- **Whole-Subgraph & Loop-Local Bump-Arena Frames (Passes #3 & #5 — `zed/selfhost/opt/rc_specialize/bump_frame.zed`, `zed/selfhost/stage1_driver/ir_opt_bump_arena.zed`):**
  - Runs a two-bit `(t, h)` taint fixpoint (`step_taint`, `propagate_taint`) over SESE regions (`sese_mask`) returning scalar or small unboxed outputs (`MAX_UNBOXED_OUTPUT_BYTES = 64`). Non-escaping interior allocations (`ALLOC_SET`) receive `IR_BUMP_ARENA_ALLOC`, framed by `IR_BUMP_ARENA_MARK` and `IR_BUMP_ARENA_RESET` (`BumpResetOp`: `#markTop` / `#resetTop(region, is_secret)`), reclaiming entire owned ASTs/trees in $O(1)$ with zero per-node RC traffic (`BorrowSliceBumpArenaSound.lean`, `bump_frame_mark_reset_sound`, `neg_bump_reset_escaping_ptr_dangles`).

---

## 4. Stack & Register Scalarization Across Loop Phis and Call Boundaries

### 4.1 Multi-Block Diamond PHI & Single-Latch Loop-Carried SROA

Because Zed values cannot be referenced by mutable interior pointers, any non-escaping aggregate whose field/slot offsets are statically known can be completely dismantled into scalar SSA registers across control-flow merges and loop back-edges:

1. **Multi-Block Diamond PHI & Loop SROA (`zed/selfhost/stage1_driver/{ir_opt_escape_sroa,ir_opt_sroa_phi_analyze,ir_opt_sroa_ext,ir_opt_sroa_rc}.zed`, `zed/selfhost/opt/loop_record_sroa.zed`):**
   - `sroa_analyze_phi_merge` and `plan_theta_scalar_struct_sroa` detect non-escaping 2/3-field structs, tuples, and multi-level nested records (e.g., `Body { pos: Vec3, vel: Vec3, tag: int }`) flowing through diamond `Gamma` PHIs or single-latch `Theta` loop headers.
   - `rewrite_phi_sroa` replaces the boxed aggregate PHI with per-field scalar PHIs (`plan_phi_vreg_map`, `emit_phi_jmp`), while `sroa_finish_rc` performs exact Perceus RC slot-stealing (`check_slot_steal`, `verify_drops`, `sroa_is_non_bi`) so refcounted child fields retain exact conservation without boxing the parent.
   - Mechanized via address-bijection heap bisimulation (`AddrBij`, `ValSim`, `HeapSim`) in `verify/lean/MultiBlockSroaPhiSound.lean`, `verify/lean/LoopRecordSroa.lean`, and `verify/lean/NestedRecordThetaSroa.lean` (proving `0` heap allocations inside the loop body for arbitrary iteration count $k$, plus fail-closed rejection on escape or dynamic field access).

### 4.2 Inter-Procedural SROA (`UMP-3A`), Niche Unboxing & Frame Callables (`REFCOUNT_FRAME`)

- **Inter-Procedural SROA (`zed/selfhost/opt/interproc_sroa/`, `zed/selfhost/verify/interproc_sroa_check.zed`):** Explodes statically known records, tuples, closures, and fixed-key small maps across direct call boundaries into unboxed scalar parameters and return values (`ZedVerify/InterprocSroa.lean`, `CallArgStructScalarSound.lean`, `SmallArraySroaSound.lean`).
- **Tagged-Union Scalarization & Compiler-Derived Safe Niches (`zed/selfhost/zir/niche.zed`, `TaggedUnionScalarizeSound.lean`):** Uses verified `EdgeFact.domain` intervals and `CarrierMask` to unbox ubiquitous failure-as-data unions into single registers with zero user `unsafe`: `NichedI64` (`int[0..=i64::MAX] | #a_1 | ...`), `NichedPtr` (`HeapRc | #a_1 | ... | #a_7` via low 3 tag bits `0b001..0b111` + `0`), `NichedF64` (`f64[nonNaN] | #atom` via `CANON_F64_NAN_BITS`), and `UnboxedSingleton` (`#tag(T)` erased to bare `T`).
- **Frame Callables (`REFCOUNT_FRAME = -1`, `u64::MAX`):** Non-escaping closures identified by the post-RC greatest-fixpoint `nonescaping_fn_params` bitmask allocate on the caller's stack frame with immortal sentinel header `REFCOUNT_FRAME` (excluded from `RC_ATOMIC_BIT`), making `Dup`/`Drop` no-ops and `TryReuse` false while preserving a single uniform closure ABI (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4.3).

### 4.3 Loop-Invariant Store Sinking & Scalar Accumulator Promotion

`zed/selfhost/stage1_driver/ir_opt_store_sink.zed` (mechanized in `verify/lean/StoreSinkAliasSound.lean`) promotes loop-invariant struct-field or array-element accumulators into a scalar register across arbitrary counted or conditional loops:
- **Side Conditions:** (1) `LoopInvariantAccess` (target address independent of loop-written registers), (2) `FreshAccReg` (disjoint accumulator register), and (3) `NoAliasingInterveningMem` (every intervening memory access is either exact `.mustAlias`, rewritten to `accReg`, or statically `.noAlias` via Axiom Z1).
- **Transform:** Preheader load hoist (`hoistLoad`) $\to$ register-only body (`promoteBody`) $\to$ exit store sink (`sinkStore`). Soundness proved by `store_sink_accumulator_promotion_sound` and `store_sink_counted_loop_sound` (including 0-trip loops), with 3 negative controls (`neg_aliasing_load_unsound`, `neg_aliasing_store_unsound`, `neg_non_invariant_target_unsound`).

---

## 5. Zero-Copy Producer–Consumer & Algebraic Multi-Carrier Fusion

Zero value aliasing guarantees that a non-escaping intermediate collection produced by region $A$ and consumed exclusively by region $B$ has **no external observers** during $A$'s execution. Combined with Zed's algebraic law catalog, this generalizes list/array deforestation to associative maps, sets, stateful automata, ropes, binary buffers, and multi-stage codecs (`zed/selfhost/opt/{cross_fn_fuse,carrier_fuse,codec_fuse,sm_fuse,online_reduce_fuse,string_builder_fuse}/`, `zed/selfhost/driver/middle_end/ump8_carrier_codec_pass.zed`):

| Law ID | Algebraic / Structural Precondition (`zed-verify`) | Fused Zero-Copy Lowering | Primary Proof / Module |
|---|---|---|---|
| **M1 — Injective Map Keys** | Producer $A$ emits pairwise distinct keys ($k = a \cdot i + b,\; a \neq 0$, distinct atoms, or `domains/injective` witness); $B$ folds commutatively/associatively or in emission order. | Hoist $B$'s per-entry body into every `MapSet(m, k, v)`; delete `MapMake`, `MapSet`, and $B$'s loop (`0` B heap). | `cross_fn_fuse/map_key_injective.zed`, `hoist_map.zed` |
| **M2a — Point-Query Inversion** | $B$ observes $m$ solely via $r \le 8$ loop-invariant `MapGet` queries $q_1, \dots, q_r$ (even with duplicate emitted keys). | Scalar slots `found_j = #notFound`; `MapSet` becomes `if k == q_j { found_j' = #some(v); }` (exact last-write-wins, `0` B heap). | `cross_fn_fuse/hoist_map.zed` |
| **M2b — Homomorphic Aggregation** | $A$ accumulates `m[k] = (m[k] else z) (+) delta`; $B$ reduces values via $h$ with $h(a \oplus b) = h(a) \otimes h(b)$ and $h(z) = e_\otimes$. | Replace map + final fold with scalar `acc = acc (x) h(delta)` inside $A$ (`0` B heap). | `online_reduce_fuse/`, `ZedVerify/OnlineCarrierFuseSound.lean` |
| **M2c — Map-to-Map Pipeline** | $B$ applies key-preserving or injective transform (`mapValues`, `where`, `rekey`) yielding $m_2 \to C$. | Fuse $B$ into $A$'s emission sites; recursively apply `M1`/`M2a`/`M2b`/`M3` to $m_2 \to C$. | `cross_fn_fuse/hoist_map_pipe.zed` |
| **M3 — Idempotent Set Elision** | $A$ builds `Set(T)` via `SetInsert`; $B$ folds with a commutative, associative, idempotent operator (`max`, `min`, `\|\|`, `&&`, `.contains`) or $A$ proves distinctness. | Hoist $B$ directly into `SetInsert(s, x)`; duplicate elements are algebraically invisible (`0` B heap). | `cross_fn_fuse/hoist_set.zed` |
| **M4 — State-Machine Product** | $A$ is a push automaton $(S_A, \text{step}_A)$ and $B$ is a consume automaton $(S_B, \text{feed}_B)$ with pure `EarlyStop` (no port/`@fuel` drift). | Co-specialize $S_A \times S_B$ into one flat `Theta` loop; `Yield(e)` invokes `feed_B` inline in registers; `EarlyStop` aborts producer immediately. | `opt/sm_fuse/`, `CrossFnStreamFusion.lean` |
| **M5 — Multi-Carrier Deforestation** | Linear non-escaping `[T]`, `Utf8String`, `Bytes`, or `StreamPlan` pipeline with order/boundary equivalence. | Register push cursor `(ptr, idx, len)`; nested slice collapse $\text{Slice}(\text{Slice}(xs,a,b),c,d) = \text{Slice}(xs,a+c,\min(a+d,b))$ and `Len(Concat(a,b)) = Len(a) + Len(b)`. | `carrier_fuse/`, `Ump8CarrierCodecFuse.lean` (`law_m5_nested_slice_collapse`) |
| **M6 — $k$-Stage Codec Composition** | Pipeline $\text{Stage}_1 \triangleright \dots \triangleright \text{Stage}_k \triangleright \text{Sink}$ (e.g., `Bytes` $\to$ UTF-8 $\to$ Tokenizer $\to$ Parser $\to$ Sink) of bounded-state push automata. | Fuse all $k$ automata into one flat `Theta` product + `UMP-3A` SROA on emitted tokens/records (`0` B intermediate heap, immediate failure-atom propagation). | `codec_fuse/`, `Ump8CarrierCodecFuse.lean`, `CodecGrammarZeroAlloc.lean` |

---

## 6. Monotone CALM Barrier Elision & Coordination-Free Execution

Zed's algebraic core extends beyond local memory to distributed and parallel fixpoint execution via the **CALM Theorem** (Consistency As Logical Monotonicity): monotone programs over bounded join-semilattices converge to the unique least fixed point under arbitrary asynchronous, out-of-order, or duplicate message delivery **without coordination barriers**.

### 6.1 Join-Semilattice Carriers, Finite-Height ACC Witnesses & Chaotic Confluence

`zed/lib/lattices/calm_lattices.zed` and `verify/lean/MonotoneCalmBarrierMinimalSound.lean` formalize bounded join-semilattices $(\alpha, \bot, \sqcup)$ equipped with finite-height ascending-chain-condition (`FiniteHeight`) rank witnesses:
- **Verified Concrete Carriers:** `BoolOr` (height $1$), `BoundedMax K` and `BoundedMin K` (height $K$), `FinSet N` (height $N$), `Prod α β` (height $h_1 + h_2$), and `BoundedMap N K` (pointwise max merge, height $N \cdot K$).
- **Chaotic Confluence Theorem (`chaotic_confluence_barrier_free`):** Because `bagJoin` over asynchronous message multisets is permutation- and duplicate-invariant (`bagJoin_perm_invariant`, `bagJoin_dedup_invariant`), any monotone inflationary operator over a `FiniteHeight` join-semilattice converges in at most `height` strict steps to the exact Kleene least fixed point (`kleene_lfp_unique`) with **zero synchronization barriers**.
- **Incremental DBSP Monotonicity:** `verify/lean/DbspEmptyDeltaMonotonic.lean` and `verify/lean/DbspZsetIncrementalSound.lean` pair monotone lattice propagation with exact Z-set incremental maintenance.

### 6.2 Static `fix` (Pen-Lane) vs. `gen` (Commitment-Lane) Classification & Minimal Barrier Placement

`zed/selfhost/check/calm_verdict.zed`, `zed/selfhost/stage1_driver/ir_opt_monotone_fix.zed`, and `zed/lib/cluster/naiad_ship.zed` statically partition every loop, reducer cone, and cluster edge into two execution lanes:

1. **Pen-Lane (`#penFix` / `MONO_LANE[#pen_monotone] = 0`):** Every operator in the loop/cone is monotone over verified finite-height join-semilattices (including cross-module `@monotone` `#evidence` arrows composed via `compose_monotone_arrows`). **All coordination barriers are elided**; parallel/cluster workers execute asynchronously and merge via $\sqcup$.
2. **Commitment-Lane (`#commitGen(kind, site, witness)`):** Triggered iff an operator requires sealing absence, ordering, or choice (`CommitKind`: `#absence`, `#ordering`, `#choice`, `#finalAggregation`), emitting an exact `GenWitness` (`#negationGuard`, `#countExact`, `#setDifference`, `#antiJoin`, `#elseNotFound`, `#nonMonotoneCall`, `#unboundedHeight`, `#orderingBarrier`) naming the offending IR instruction.
3. **Minimal Barrier Placement & Commitment-Signer Provenance (`calm_plan_barriers`):** Coordination barriers are inserted **only** at the minimal non-monotone cut edges (proved sound, complete, and minimal in `CalmMonotoneBarrierSignerSound.lean` and `MonotoneCalmBarrierMinimalSound.lean`, with dropped-barrier counterexamples). At commitment cuts, `CommitSigner` provenance enforces majority quorum intersection, single-owner ordering, and escrow conservation (`CommitmentSignerQuorumLatticeSound.lean`), while worker failures propagate deterministically as `#lost` failure atoms (`CalmMonotoneFixGenClassifierSound.lean`).

---

## 7. Provable-Safe Codegen Invariants, Vectorization & Tiny-TCB Verification

### 7.1 Pass #8: Theorem-Guaranteed `NoAlias` Vectorization & Load Hoisting

In C/C++/Rust-on-LLVM, auto-vectorizing `out[i] = f(a[i], b[i])` requires either `restrict` annotations or runtime pointer-overlap version checks (`out + n <= a || a + n <= out`) with scalar fallback loops. In Zed (`zed/selfhost/opt/rc_specialize/noalias_vec.zed`, mechanized in `verify/lean/NoAliasVectorLoadSound.lean`):
- **Disjointness by Theorem:** `rc1_output_disjoint_backing_addrs` proves that any `rc == 1` (`#uniqueOwned`) output buffer has an `ObjId` strictly distinct from every live `#readOnlyImmutable` input buffer (`unique_output_ne_readonly_input`), even when read-only inputs alias each other (`vec4_self_aliased_readonly_inputs_sound`).
- **Codegen Payoffs:** (1) Unconditional hoisting of loop-invariant buffer metadata (`len`, `data_p`) and constant input loads (`hoisted_loop_rc1_sound`), (2) **zero-overlap-check 4-wide AVX2/NEON vectorization** with exact tail equivalence (`vec4_rc1_zero_overlap_check_sound`, `execLoopVec4WithTail_equiv_unhoisted`), and (3) exact store-to-load forwarding legality verified fail-closed by `verify_noalias_facts`.

### 7.2 Fail-Closed Typed Low-ZIR, Dominance, Perceus & MOP Machine-Code Verification

Every compiled unit passes through a strictly fail-closed multi-stage verification boundary (`zed/selfhost/stage1_driver/verify_unit.zed`, `zed/backend/x64_full/`, `zed/backend/mop_verify/`, `zed/backend/link/stack_and_frames/stack_depth.zed`), mechanized in `verify/lean/IrRepVerifyStaticSafetySound.lean`, `verify/lean/TypedIrRepPhiSafetySound.lean`, and `verify/lean/ZedVerify/PostLinkStackDepthCert.lean`:

| Stage | Module | Checked Invariants (Fail-Closed) | Complexity |
|---|---|---|---|
| **1. Typed Low-ZIR & PHI** | `x64_full/ir_rep_types.zed`, `ir_validate.zed` | Exact `IrRep` (`Scalar`, `RcPtr`, `BigInt`, `Tagged`, `StructBox`, `VoidRep`) width/tag/family match on `phi_rep_check`, `PairRcPolicy` exactness, and dominating `TagGuard` before every tagged unwrap (17 negative controls in `TypedIrRepPhiSafetySound.lean`). | $O(V + E)$ |
| **2. Dominance & Reducibility** | `x64_full/ir_dom.zed` | Euler-tour $O(1)$ `ir_dom_dominates`, canonical reducible RPO (`cfg_edges_rpo_reducible`), and SSA def-before-use dominance (`dom_use_ok`). | $O(V + E)$ |
| **3. Linear Perceus Ownership** | `x64_full/rc_verify.zed` | Iterative worklist abstract interpreter over `{#untracked, #owned, #borrowed, #moved, #dead}` requiring exact predecessor state equality at joins, zero use of `#dead`/`#moved`, and zero leaks on exit (`verify_perceus_ownership`). | $O(V + E)$ |
| **4. Machine-Op (MOP) & `#secret` DOIT** | `mop_verify/`, `x64_full/mop_verify.zed` | Decoded machine-instruction verification (`verify_machine_code`): `Meets` stack-pointer delta & frame bounds (`is_bad_frame_load`/`store`), valid branch targets, and 1-bit `#secret` constant-time data-operand-independent-timing (DOIT) enforcement (`code_is_doit_safe`, `ct_inst_ok`). | $O(I)$ |
| **5. Whole-Program Stack Depth** | `link/stack_and_frames/stack_depth.zed` | Combines concrete `FrameMetric.mop_frame_depth`, call graph, iterative Tarjan SCC cycle extraction, and `TerminationCert` bounds to certify `@stack(bytes: N)` and the `8 MiB` global budget (`verify_stack_budget`). | $O(V + E)$ |

### 7.3 `@cryptosafe` & `@fuel` Isolation Invariants (Normative)

1. **`@cryptosafe` Non-Interference:** Every beyond-Perceus pass (`card1_elision`, `region_borrow`, `ir_opt_arr_uniq`, `ir_opt_borrow_slice`, `ir_opt_bump_arena`, `size_class_reuse`, `noalias_vec`, `ir_opt_monotone_fix`) **MUST** either skip `@cryptosafe` functions verbatim (`fns_skipped_cryptosafe`) or prove constant-time low-equivalence (`projectCtTrace`) with zero secret-dependent branches/timing and mandatory volatile `zed_wipe` zeroization before reuse, bump-arena reset, or `drop_unique`.
2. **`@fuel(n)` Determinism:** State-machine `EarlyStop` fusion (`M4`/`M6`) and speculative parallelization **MUST NOT** alter exact `@fuel` step accounting.
3. **4-Way Differential & Poisoned-Heap Parity:** Every optimization pass is gated on bit-identical parity across `zed-kernel == Pre-UMP JIT == Post-UMP JIT == stripped AOT ELF (< 1 MB)` with `live_objects() == 0` and `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`.

### 7.4 Zero-Trust Lean 4 Master Verification Matrix

All proofs below check under `lean --trust=0 -DwarningAsError=true` with `Init`-only imports, zero `sorry`/`admit`/custom axioms, and constructive negative-control counterexample theorems (`¬ ...`):

| Optimization Pillar | Live Compiler Pass(es) | Lean 4 Proof Module (`verify/lean/`) | Key Positive Theorem(s) | Fail-Closed Negative Control(s) |
|---|---|---|---|---|
| **Static `UNIQ=1` & Headerless `Card == 1`** | `opt/rc_specialize/card1_elision.zed`, `codegen/ssa_ump_elide.zed`, `stage1_driver/ir_opt_arr_uniq.zed` | `PerceusNoAliasStaticReuseSound.lean`, `BeyondPerceusSound.lean`, `ArrUniqCowElideSound.lean` | `noMutablePlaceAlias_iff_rc_eq_one`, `elideRcChecks_preserves_semantics`, `card1_header_elision_sound` | `neg_ctrl_staticDirect_after_dup_corrupts_alias`, `neg_ctrl_demote_dynamic_to_unique_unsound`, `neg_card1_escaping_alias_uaf` |
| **FIP `@inPlace` & Cross-Type Reuse** | `opt/rc_specialize/{inplace_contract,size_class_reuse}.zed`, `stage1_driver/ir_opt_{fip_reuse,field_steal}.zed` | `ZeroAliasPerceusFipReuseSound.lean`, `InPlaceContractFipSound.lean`, `FieldStealFipReuseSound.lean` | `singleOriginDag_acyclic`, `cross_type_size_class_reuse_sound`, `inplace_contract_sound` | `neg_reuse_shared_slot_corrupts_alias`, `neg_reuse_unscrubbed_cryptosafe_leaks_secret` |
| **Whole-Program & Region Borrow** | `zir/rc_borrow.zed`, `stage1_driver/rc_borrow_analyze.zed`, `opt/rc_specialize/region_borrow.zed` | `ZeroAliasBorrowInferSound.lean`, `BeyondPerceusBorrowMatchBoxSound.lean`, `BeyondPerceusSound.lean` | `HeapRcShifted` simulation ($2k$ RC elision), `region_dominated_borrow_elision_sound` | `neg_borrow_escape_past_join_uaf`, call-site aliasing / COW negative controls |
| **Interior-Pointer Liveness & `BorrowedSlice`** | `stage1_driver/{rc_pass_live,ir_opt_borrow_slice,ir_opt_bump_arena}.zed`, `opt/rc_specialize/{dom_slice,bump_frame}.zed` | `BorrowedInteriorPtrRcSound.lean`, `DominatedBorrowSliceSound.lean`, `BorrowSliceBumpArenaSound.lean` | `irVerifyNoInteriorUaf` soundness, `dominated_borrow_slice_elision_sound`, `bump_frame_mark_reset_sound` | 7 interior-UAF guards, `neg_early_parent_drop_dangles`, `neg_aliasing_write_corrupts_slice`, `neg_bump_reset_escaping_ptr_dangles` |
| **Loop-PHI & Inter-Procedural SROA** | `stage1_driver/ir_opt_{escape_sroa,sroa_phi_analyze,sroa_rc,store_sink}.zed`, `opt/{loop_record_sroa,interproc_sroa}/` | `MultiBlockSroaPhiSound.lean`, `LoopRecordSroa.lean`, `NestedRecordThetaSroa.lean`, `StoreSinkAliasSound.lean`, `ZedVerify/InterprocSroa.lean` | Diamond/loop `HeapSim` bisimulation, `store_sink_accumulator_promotion_sound` | `neg_aliasing_load_unsound`, `neg_aliasing_store_unsound`, escape/dynamic-field rejection |
| **Producer–Consumer & Codec Fusion (`M1`–`M6`)** | `opt/{cross_fn_fuse,carrier_fuse,codec_fuse,sm_fuse,online_reduce_fuse}/`, `driver/middle_end/ump8_carrier_codec_pass.zed` | `Ump8CarrierCodecFuse.lean`, `CrossFnStreamFusion.lean`, `CodecGrammarZeroAlloc.lean`, `ZedVerify/OnlineCarrierFuseSound.lean` | `law_m5_nested_slice_collapse`, `law_m5_concat_len_fold`, 0-alloc multi-stage equivalence | Fallible early-stop & non-injective key rejection |
| **Monotone CALM Barrier Elision** | `check/calm_verdict.zed`, `stage1_driver/ir_opt_monotone_fix.zed`, `lib/lattices/calm_lattices.zed`, `lib/cluster/naiad_ship.zed` | `MonotoneCalmBarrierMinimalSound.lean`, `CalmMonotoneBarrierSignerSound.lean`, `CalmMonotoneFixGenClassifierSound.lean` | `chaotic_confluence_barrier_free`, `classifyLoop_penFix_iff`, barrier minimality & quorum intersection | Per-category retraction & dropped-barrier counterexamples |
| **`NoAlias` Vectorization & Codegen Safety** | `opt/rc_specialize/noalias_vec.zed`, `backend/x64_full/{ir_rep_types,ir_dom,ir_validate,rc_verify}.zed`, `backend/mop_verify/` | `NoAliasVectorLoadSound.lean`, `IrRepVerifyStaticSafetySound.lean`, `TypedIrRepPhiSafetySound.lean`, `ZedVerify/PostLinkStackDepthCert.lean` | `rc1_output_disjoint_backing_addrs`, `vec4_rc1_zero_overlap_check_sound`, `verify_machine_code` soundness | 17 typed-PHI/tag-guard counterexamples, `neg_cyclic_pointer_leaks_cell` |
