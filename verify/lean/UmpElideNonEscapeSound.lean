/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Unique-Mutation-Path Perceus RC Check Elision for Non-Escaping Uniquely-Owned
  Buffers (`UMP-1B` / `ump_elide.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/UmpElideNonEscapeSound.lean
  Mirrors:
    - `zed/backend/x64_full/ump_elide.zed`
        (`UMP_K`, `UmpNodeElision`, `UmpRegionElision`, `UmpEmitOut`,
         `classify_drop_kind`, `emit_x64_assert_unique`, `emit_x64_drop`,
         `emit_x64_cow_guard`, `emit_x64_try_reuse`, `emit_x64_dismantle_take`,
         `lower_x64_drop_list`, `lower_x64_node_drops`, `lower_x64_region_drops`)
    - `zed/backend/arm64_full/ump_elide.zed`
        (`UMP_DROP`, `UmpNodeElision`, `UmpRegionElision`, `UmpArm64Out`)
    - `zed/backend/wasm_full/ump_elide.zed`
        (`UmpDropKind`, `UMP_CFG`, `mask_has_bit`, `classify_drop_kind`)
    - `zed/selfhost/codegen/ssa_ump_elide.zed`
        (`UmpElisionStats`, `UmpDropMasks`, `UmpLowerState`, `UmpElideCtx`,
         `ump_lower_state_build_certified`, `can_elide_flag`, `can_elide_cow`,
         `can_elide_dismantle`, `ump_mask_select_slot`, `emit_ump_drop_if_eligible`,
         `emit_rc_ops_ump`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs
  only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Perceus Buffer Heap, Storage Classes, Register File & Machine State
      - `VReg`, `Addr`, `SlotIdx`, `NodeId`, `RegionId`, `StorageClass`, `Val`
      - `BufCell`, `Heap`, `RegFile`, `Fault`, `Telemetry`, `MachineState`
      - Buffer update/allocation/cloning primitives and full algebraic laws
      - `HeapWellFormed`, `RegsValid`, `StateObsEq` (exact heap/regs/nextAddr/fault)

    Part 2 — UMP-1B Certified Plans, 62-Bit Drop-Mask Classification & Exclusion Gates
      - `UmpDropKind`, `UmpNodeElision`, `UmpRegionElision`, `UmpElideCtx`
      - `maxDropMaskSlots := 62`, `maskHasBit`, `classifyDropKind`, `isElisionBlocked`
      - `canElideCow`, `canElideReuse`, `canElideDismantle`, `effectiveDropKind`
      - Complete fail-closed theorems for `@cryptosafe`, invalid UMP-6 certificates,
        `STACK_UNIQ_RC`, `ct_vids`, `atomic_vids`, `non_word_vids`, `restitute_guarded`,
        and slot indices `≥ 62`

    Part 3 — Low-ZIR / UMP Buffer IR, Full Dynamic Semantics & Elided UMP-1B Semantics
      - `UmpOp` (`allocBuf`, `readBuf`, `cowWrite`, `tryReuse`, `dismantleTake`,
        `dropOp`, `dupOp`, `escapeOp`, `pureArith`)
      - `stepDynamic`, `stepElided`, `execDynamic`, `execElided`
      - Structural laws (`execDynamic_append`, `execElided_append`, fault stickiness)

    Part 4 — Non-Escape Unique-Mutation-Path Invariants & Per-Operation Soundness
      - `UniquelyOwnedNonEscaping` (live, `rc = 1`, `heapOwned`, `escaped = false`,
        unique live register handle) and `KnownSharedHeapCell` (`rc ≥ 2`)
      - `PlanCertifiedAt` per-operation certificate predicate
      - Exact semantic equivalence (`StateObsEq`) + telemetry reduction proofs for
        `cowWrite`, `tryReuse`, `dismantleTake`, `dropOp` (unique & shared), and
        bit-identical fallback for unelided/blocked ops
      - Unique-mutation-path preservation across `allocBuf`, `cowWrite`, `readBuf`,
        `pureArith`, `tryReuse`, and arbitrary `n`-step mutation chains
      - `CertifiedTrace` multi-step soundness and zero-fault `ZED_RT_ASSERT_UNIQUE` proof

    Part 5 — Executable Static Non-Escape Unique-Path Verifier & Drop-List Lowering
      - `AbsOwn`, `AbsEnv`, `verifyOp`, `verifyProg`, `EnvSound`
      - End-to-end static verifier soundness (`verifyOp_sound`, `verifyProg_sound`)
      - `lowerDropList` matching `lower_x64_drop_list` / `emit_rc_ops_ump` with
        slot-index preservation and `@cryptosafe` zero-elision guarantee

    Part 6 — 10 Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - Proving strict necessity of uniqueness (`rc = 1`), non-escape, `TryReuse`
        uniqueness, `DismantleTake` uniqueness, `Unique` vs `KnownShared` drop
        classification, `STACK_UNIQ_RC` exclusion, `@cryptosafe` isolation,
        `ZED_RT_ASSERT_UNIQUE` poison trapping, and the 62-bit drop-mask bound

    Part 7 — Kernel-Checked Executable Positive Witnesses & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/UmpElideNonEscapeSound.lean
-/

namespace ZedVerify.UmpElideNonEscapeSound

/-! ============================================================================
    Part 1: Perceus Buffer Heap, Storage Classes, Register File & Machine State
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Perceus heap allocation address. -/
abbrev Addr := Nat

/-- Drop-slot bit index (`0..61`, matching `UMP_K[#max_drop_mask_slots] = 62`). -/
abbrev SlotIdx := Nat

/-- ZIR node identifier. -/
abbrev NodeId := Nat

/-- ZIR region identifier. -/
abbrev RegionId := Nat

/-- Storage and exclusion classification of a runtime object (mirroring `UmpElideCtx`). -/
inductive StorageClass where
  | heapOwned        : StorageClass
  | stackResident    : StorageClass  -- `STACK_UNIQ_RC` / `o15b_stack_uniq` / `frame_excluded`
  | ctSecret         : StorageClass  -- `ct_vids` (constant-time secret buffer)
  | atomicShared     : StorageClass  -- `atomic_vids` (atomic/thread-shared RC)
  | nonWord          : StorageClass  -- `non_word_vids`
  | restituteGuarded : StorageClass  -- `restitute_guarded`
  deriving DecidableEq, Repr

/-- Runtime values held in virtual registers. -/
inductive Val where
  | vInt  (n : Int)  : Val
  | vNull            : Val
  | vPtr  (a : Addr) : Val
  deriving DecidableEq, Repr

/-- Extracts the heap address if `v` is a pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _       => none

/-- Returns `true` iff `v` is a heap pointer. -/
def Val.isPtr : Val → Bool
  | .vPtr _ => true
  | _       => false

/-- Extracts the integer payload if `v` is an unboxed integer (default `0`). -/
def Val.asInt : Val → Int
  | .vInt n => n
  | _       => 0

/-- A Perceus-managed mutable buffer cell in the heap store. -/
structure BufCell where
  live    : Bool
  rc      : Nat
  storage : StorageClass
  buf     : List Int
  escaped : Bool
  child   : Option Addr := none
  deriving DecidableEq, Repr

/-- Total functional heap map from addresses to optional buffer cells. -/
abbrev Heap := Addr → Option BufCell

/-- Total functional register file map from virtual registers to values. -/
abbrev RegFile := VReg → Val

/-- Runtime fault outcomes (including `ZED_RT_ASSERT_UNIQUE` poison traps). -/
inductive Fault where
  | none                          : Fault
  | useAfterFree       (a : Addr) : Fault
  | doubleFree         (a : Addr) : Fault
  | nullDeref                     : Fault
  | assertUniqueFailed (a : Addr) : Fault
  | oobAccess                     : Fault
  | wrongStorage       (a : Addr) : Fault
  | typeMismatch                  : Fault
  deriving DecidableEq, Repr

/-- Static and dynamic lowering telemetry (mirroring `UmpEmitOut` / `UmpElisionStats`). -/
structure Telemetry where
  cmpRcCount        : Nat := 0
  branchCount       : Nat := 0
  uniqueElisions    : Nat := 0
  sharedElisions    : Nat := 0
  cowElisions       : Nat := 0
  reuseElisions     : Nat := 0
  dismantleElisions : Nat := 0
  assertUniqueCalls : Nat := 0
  cowClones         : Nat := 0
  fallbackAllocs    : Nat := 0
  incRcCalls        : Nat := 0
  deriving DecidableEq, Repr

/-- Zeroed telemetry counters (mirroring `ump_emit_empty` / `ump_elision_stats_zero`). -/
def Telemetry.zero : Telemetry := {}

/-- Total count of statically elided RC checks across all UMP-1B categories. -/
def Telemetry.totalElisions (t : Telemetry) : Nat :=
  t.cowElisions + t.reuseElisions + t.dismantleElisions + t.uniqueElisions + t.sharedElisions

/-- Complete operational machine state for Low-ZIR / UMP buffer execution. -/
structure MachineState where
  heap     : Heap
  regs     : RegFile
  nextAddr : Addr
  fault    : Fault
  tel      : Telemetry

/-- Updates heap at address `a` to cell `c`. -/
def heapSet (h : Heap) (a : Addr) (c : Option BufCell) : Heap :=
  fun x => if x = a then c else h x

/-- Updates register file at register `r` to value `v`. -/
def regSet (rf : RegFile) (r : VReg) (v : Val) : RegFile :=
  fun x => if x = r then v else rf x

/-- Empty heap with no allocated cells. -/
def emptyHeap : Heap := fun _ => none

/-- Zeroed register file mapping every register to `.vInt 0`. -/
def emptyRegs : RegFile := fun _ => .vInt 0

/-- Clean initial machine state. -/
def initState : MachineState :=
  { heap := emptyHeap, regs := emptyRegs, nextAddr := 0, fault := .none, tel := Telemetry.zero }

@[simp] theorem heapSet_same (h : Heap) (a : Addr) (c : Option BufCell) :
    heapSet h a c a = c := by
  simp [heapSet]

@[simp] theorem heapSet_other (h : Heap) (a b : Addr) (c : Option BufCell) (hne : b ≠ a) :
    heapSet h a c b = h b := by
  simp [heapSet, hne]

@[simp] theorem regSet_same (rf : RegFile) (r : VReg) (v : Val) :
    regSet rf r v r = v := by
  simp [regSet]

@[simp] theorem regSet_other (rf : RegFile) (r1 r2 : VReg) (v : Val) (hne : r2 ≠ r1) :
    regSet rf r1 v r2 = rf r2 := by
  simp [regSet, hne]

theorem regSet_overwrite (rf : RegFile) (r : VReg) (v1 v2 : Val) :
    regSet (regSet rf r v1) r v2 = regSet rf r v2 := by
  funext x
  by_cases hx : x = r <;> simp [regSet, hx]

theorem heapSet_overwrite (h : Heap) (a : Addr) (c1 c2 : Option BufCell) :
    heapSet (heapSet h a c1) a c2 = heapSet h a c2 := by
  funext x
  by_cases hx : x = a <;> simp [heapSet, hx]

/-- Updates index `idx` of a buffer list `xs` to `v` if in bounds, returning `none` if OOB. -/
def bufWrite (xs : List Int) (idx : Nat) (v : Int) : Option (List Int) :=
  if idx < xs.length then some (xs.set idx v) else none

/-- Reads index `idx` of a buffer list `xs`, returning `none` if OOB. -/
def bufRead (xs : List Int) (idx : Nat) : Option Int :=
  xs[idx]?

theorem bufWrite_length (xs : List Int) (idx : Nat) (v : Int) (ys : List Int)
    (h : bufWrite xs idx v = some ys) : ys.length = xs.length := by
  unfold bufWrite at h
  split at h
  · injection h with hEq
    subst hEq
    simp
  · contradiction

theorem bufRead_bufWrite_same (xs : List Int) (idx : Nat) (v : Int) (ys : List Int)
    (h : bufWrite xs idx v = some ys) : bufRead ys idx = some v := by
  unfold bufWrite at h
  split at h
  · rename_i hlt
    injection h with hEq
    subst hEq
    simp [bufRead, hlt]
  · contradiction

theorem bufRead_bufWrite_other (xs : List Int) (idx j : Nat) (v : Int) (ys : List Int)
    (h : bufWrite xs idx v = some ys) (hne : j ≠ idx) :
    bufRead ys j = bufRead xs j := by
  unfold bufWrite at h
  split at h
  · injection h with hEq
    subst hEq
    simp [bufRead, List.getElem?_set_ne (Ne.symm hne)]
  · contradiction

/-- Heap well-formedness invariant:
    1. Every allocated address is strictly below `nextAddr`.
    2. Every live cell has strictly positive refcount (`rc ≥ 1`).
    3. Every dead (freed) cell has zero refcount (`rc = 0`). -/
structure HeapWellFormed (s : MachineState) : Prop where
  addrBound : ∀ a c, s.heap a = some c → a < s.nextAddr
  livePosRc : ∀ a c, s.heap a = some c → c.live = true → c.rc ≥ 1
  deadZeroRc : ∀ a c, s.heap a = some c → c.live = false → c.rc = 0

/-- Register validity: every pointer stored in a register points strictly below `nextAddr`. -/
def RegsValid (s : MachineState) : Prop :=
  ∀ r a, s.regs r = .vPtr a → a < s.nextAddr

theorem initState_heapWellFormed : HeapWellFormed initState := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c h; simp [initState, emptyHeap] at h
  · intro a c h; simp [initState, emptyHeap] at h
  · intro a c h; simp [initState, emptyHeap] at h

theorem initState_regsValid : RegsValid initState := by
  intro r a h; simp [initState, emptyRegs] at h

/-- Exact observable machine equivalence (heap, registers, allocation frontier, and fault),
    abstracting away only the lowering telemetry counters `tel`. -/
structure StateObsEq (s1 s2 : MachineState) : Prop where
  heapEq     : ∀ a, s1.heap a = s2.heap a
  regsEq     : ∀ r, s1.regs r = s2.regs r
  nextAddrEq : s1.nextAddr = s2.nextAddr
  faultEq    : s1.fault = s2.fault

theorem StateObsEq.refl (s : MachineState) : StateObsEq s s :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem StateObsEq.symm {s1 s2 : MachineState} (h : StateObsEq s1 s2) : StateObsEq s2 s1 :=
  ⟨fun a => (h.heapEq a).symm, fun r => (h.regsEq r).symm, h.nextAddrEq.symm, h.faultEq.symm⟩

theorem StateObsEq.trans {s1 s2 s3 : MachineState}
    (h12 : StateObsEq s1 s2) (h23 : StateObsEq s2 s3) : StateObsEq s1 s3 :=
  ⟨fun a => (h12.heapEq a).trans (h23.heapEq a),
   fun r => (h12.regsEq r).trans (h23.regsEq r),
   h12.nextAddrEq.trans h23.nextAddrEq,
   h12.faultEq.trans h23.faultEq⟩

theorem StateObsEq.withTel (s : MachineState) (t : Telemetry) :
    StateObsEq s { s with tel := t } :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem StateObsEq.preserves_heapWellFormed {s1 s2 : MachineState}
    (heq : StateObsEq s1 s2) (hwf : HeapWellFormed s1) : HeapWellFormed s2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c hc
    rw [← heq.nextAddrEq]
    exact hwf.addrBound a c (by rw [heq.heapEq]; exact hc)
  · intro a c hc hlive
    exact hwf.livePosRc a c (by rw [heq.heapEq]; exact hc) hlive
  · intro a c hc hdead
    exact hwf.deadZeroRc a c (by rw [heq.heapEq]; exact hc) hdead

theorem StateObsEq.preserves_regsValid {s1 s2 : MachineState}
    (heq : StateObsEq s1 s2) (hrv : RegsValid s1) : RegsValid s2 := by
  intro r a hr
  rw [← heq.nextAddrEq]
  exact hrv r a (by rw [heq.regsEq]; exact hr)

/-! ============================================================================
    Part 2: UMP-1B Certified Plans, 62-Bit Drop-Mask Classification & Exclusion Gates
    ============================================================================ -/

/-- Drop lowering mode (exact mirror of `UMP_DROP_DYNAMIC = 0`, `UMP_DROP_UNIQUE = 1`,
    `UMP_DROP_SHARED = 2` in `x64_full`, `arm64_full`, and `wasm_full` `ump_elide.zed`). -/
inductive UmpDropKind where
  | dynamic : UmpDropKind
  | unique  : UmpDropKind
  | shared  : UmpDropKind
  deriving DecidableEq, Repr

/-- Per-node certified Perceus elision flags (exact mirror of `UmpNodeElision` in
    `zed/backend/{x64_full,arm64_full,wasm_full}/ump_elide.zed`). -/
structure UmpNodeElision where
  elideCowCheck          : Bool := false
  unconditionalReuse     : Bool := false
  unconditionalDismantle : Bool := false
  uniquePreDropMask      : Nat  := 0
  uniquePostDropMask     : Nat  := 0
  sharedPreDropMask      : Nat  := 0
  sharedPostDropMask     : Nat  := 0
  deriving DecidableEq, Repr

/-- Conservative all-dynamic node elision plan (mirroring `ump_node_dynamic`). -/
def umpNodeDynamic : UmpNodeElision := {}

/-- Per-region certified drop bitmasks (exact mirror of `UmpRegionElision`). -/
structure UmpRegionElision where
  uniqueEntryDropMask : Nat := 0
  sharedEntryDropMask : Nat := 0
  uniqueExitDropMask  : Nat := 0
  sharedExitDropMask  : Nat := 0
  deriving DecidableEq, Repr

/-- Per-function UMP-1B exclusion and firewall context (mirroring `UmpElideCtx`,
    `in_crypto`, `poison_assert`, and UMP-6 `ump_lower_state_build_certified`). -/
structure UmpElideCtx where
  certValid        : Bool := true
  inCrypto         : Bool := false
  poisonAssert     : Bool := false
  stackExcluded    : VReg → Bool := fun _ => false
  ctVids           : VReg → Bool := fun _ => false
  atomicVids       : VReg → Bool := fun _ => false
  nonWordVids      : VReg → Bool := fun _ => false
  restituteEnabled : Bool := false
  restituteGuarded : VReg → Bool := fun _ => false

/-- Default permissive non-crypto certified context with empty exclusion sets. -/
def defaultCtx : UmpElideCtx := {}

/-- Maximum number of drop-mask slots (`UMP_K[#max_drop_mask_slots] = 62`). -/
def maxDropMaskSlots : Nat := 62

/-- Returns `true` iff bit `idx` (`0 ≤ idx < 62`) is set in `mask`
    (mirroring `mask_has_bit` / `ump_mask_select_slot`). -/
def maskHasBit (mask : Nat) (idx : SlotIdx) : Bool :=
  decide (idx < maxDropMaskSlots) && decide ((mask / (2 ^ idx)) % 2 = 1)

/-- Classifies drop slot `idx` against `(uniqueMask, sharedMask)` under `inCrypto`
    (exact mirror of `classify_drop_kind` across `x64_full`, `arm64_full`, `wasm_full`). -/
def classifyDropKind (uniqueMask sharedMask : Nat) (idx : SlotIdx) (inCrypto : Bool) : UmpDropKind :=
  if inCrypto then
    .dynamic
  else if maskHasBit uniqueMask idx then
    .unique
  else if maskHasBit sharedMask idx then
    .shared
  else
    .dynamic

/-- Returns `true` iff UMP-1B elision on register `r` is blocked by any firewall or exclusion gate
    (mirroring `can_elide_flag` and `emit_ump_drop_if_eligible` in `ssa_ump_elide.zed`). -/
def isElisionBlocked (ctx : UmpElideCtx) (r : VReg) : Bool :=
  !ctx.certValid
    || ctx.inCrypto
    || ctx.stackExcluded r
    || ctx.ctVids r
    || ctx.atomicVids r
    || ctx.nonWordVids r
    || (ctx.restituteEnabled && ctx.restituteGuarded r)

/-- Certified static CoW `rc == 1` elision query (mirroring `can_elide_cow` / `emit_x64_cow_guard`). -/
def canElideCow (ctx : UmpElideCtx) (plan : UmpNodeElision) (ptr : VReg) : Bool :=
  !isElisionBlocked ctx ptr && plan.elideCowCheck

/-- Certified static `TryReuse` elision query (mirroring `emit_x64_try_reuse`). -/
def canElideReuse (ctx : UmpElideCtx) (plan : UmpNodeElision) (src : VReg) : Bool :=
  !isElisionBlocked ctx src && plan.unconditionalReuse

/-- Certified static `DismantleTake` elision query (mirroring `can_elide_dismantle`). -/
def canElideDismantle (ctx : UmpElideCtx) (plan : UmpNodeElision) (agg : VReg) : Bool :=
  !isElisionBlocked ctx agg && plan.unconditionalDismantle

/-- Effective drop lowering kind after applying both the 62-bit mask classifier and all
    UMP-1B exclusion gates (mirroring `emit_ump_drop_if_eligible` + `emit_x64_drop`). -/
def effectiveDropKind (ctx : UmpElideCtx) (uMask sMask : Nat) (idx : SlotIdx) (ptr : VReg) :
    UmpDropKind :=
  if isElisionBlocked ctx ptr then
    .dynamic
  else
    classifyDropKind uMask sMask idx ctx.inCrypto

/-! ### Bitmask Classification & Fail-Closed Theorems -/

theorem maskHasBit_oob (mask : Nat) (idx : SlotIdx) (h : idx ≥ maxDropMaskSlots) :
    maskHasBit mask idx = false := by
  have hnot : ¬ (idx < maxDropMaskSlots) := Nat.not_lt.mpr h
  simp [maskHasBit, hnot]

theorem maskHasBit_zero (idx : SlotIdx) : maskHasBit 0 idx = false := by
  simp [maskHasBit]

theorem maskHasBit_pow2_self (idx : SlotIdx) (hlt : idx < maxDropMaskSlots) :
    maskHasBit (2 ^ idx) idx = true := by
  have hpos : 0 < 2 ^ idx := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : 2 ^ idx / 2 ^ idx = 1 := Nat.div_self hpos
  simp [maskHasBit, hlt, hdiv]

theorem classifyDropKind_inCrypto (uMask sMask : Nat) (idx : SlotIdx) :
    classifyDropKind uMask sMask idx true = .dynamic := by
  simp [classifyDropKind]

theorem classifyDropKind_oob (uMask sMask : Nat) (idx : SlotIdx) (inCrypto : Bool)
    (h : idx ≥ maxDropMaskSlots) :
    classifyDropKind uMask sMask idx inCrypto = .dynamic := by
  unfold classifyDropKind
  by_cases hc : inCrypto = true
  · simp [hc]
  · simp [hc, maskHasBit_oob uMask idx h, maskHasBit_oob sMask idx h]

theorem classifyDropKind_zero_masks (idx : SlotIdx) (inCrypto : Bool) :
    classifyDropKind 0 0 idx inCrypto = .dynamic := by
  unfold classifyDropKind
  by_cases hc : inCrypto = true
  · simp [hc]
  · simp [hc, maskHasBit_zero]

theorem classifyDropKind_unique_priority (uMask sMask : Nat) (idx : SlotIdx)
    (hu : maskHasBit uMask idx = true) :
    classifyDropKind uMask sMask idx false = .unique := by
  simp [classifyDropKind, hu]

theorem classifyDropKind_shared_when_not_unique (uMask sMask : Nat) (idx : SlotIdx)
    (hu : maskHasBit uMask idx = false) (hs : maskHasBit sMask idx = true) :
    classifyDropKind uMask sMask idx false = .shared := by
  simp [classifyDropKind, hu, hs]

theorem isElisionBlocked_invalidCert (ctx : UmpElideCtx) (r : VReg) (h : ctx.certValid = false) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_inCrypto (ctx : UmpElideCtx) (r : VReg) (h : ctx.inCrypto = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_stack (ctx : UmpElideCtx) (r : VReg) (h : ctx.stackExcluded r = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_ct (ctx : UmpElideCtx) (r : VReg) (h : ctx.ctVids r = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_atomic (ctx : UmpElideCtx) (r : VReg) (h : ctx.atomicVids r = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_nonWord (ctx : UmpElideCtx) (r : VReg) (h : ctx.nonWordVids r = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, h]

theorem isElisionBlocked_restitute (ctx : UmpElideCtx) (r : VReg)
    (he : ctx.restituteEnabled = true) (hg : ctx.restituteGuarded r = true) :
    isElisionBlocked ctx r = true := by
  simp [isElisionBlocked, he, hg]

theorem canElideCow_blocked (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (hb : isElisionBlocked ctx r = true) :
    canElideCow ctx plan r = false := by
  simp [canElideCow, hb]

theorem canElideReuse_blocked (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (hb : isElisionBlocked ctx r = true) :
    canElideReuse ctx plan r = false := by
  simp [canElideReuse, hb]

theorem canElideDismantle_blocked (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (hb : isElisionBlocked ctx r = true) :
    canElideDismantle ctx plan r = false := by
  simp [canElideDismantle, hb]

theorem effectiveDropKind_blocked (ctx : UmpElideCtx) (uMask sMask : Nat) (idx : SlotIdx)
    (r : VReg) (hb : isElisionBlocked ctx r = true) :
    effectiveDropKind ctx uMask sMask idx r = .dynamic := by
  simp [effectiveDropKind, hb]

theorem canElideCow_dynamic_plan (ctx : UmpElideCtx) (r : VReg) :
    canElideCow ctx umpNodeDynamic r = false := by
  simp [canElideCow, umpNodeDynamic]

theorem canElideReuse_dynamic_plan (ctx : UmpElideCtx) (r : VReg) :
    canElideReuse ctx umpNodeDynamic r = false := by
  simp [canElideReuse, umpNodeDynamic]

theorem canElideDismantle_dynamic_plan (ctx : UmpElideCtx) (r : VReg) :
    canElideDismantle ctx umpNodeDynamic r = false := by
  simp [canElideDismantle, umpNodeDynamic]

theorem canElideCow_inCrypto (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (h : ctx.inCrypto = true) : canElideCow ctx plan r = false :=
  canElideCow_blocked ctx plan r (isElisionBlocked_inCrypto ctx r h)

theorem canElideReuse_inCrypto (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (h : ctx.inCrypto = true) : canElideReuse ctx plan r = false :=
  canElideReuse_blocked ctx plan r (isElisionBlocked_inCrypto ctx r h)

theorem canElideDismantle_inCrypto (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (h : ctx.inCrypto = true) : canElideDismantle ctx plan r = false :=
  canElideDismantle_blocked ctx plan r (isElisionBlocked_inCrypto ctx r h)

theorem effectiveDropKind_inCrypto (ctx : UmpElideCtx) (uMask sMask : Nat) (idx : SlotIdx)
    (r : VReg) (h : ctx.inCrypto = true) :
    effectiveDropKind ctx uMask sMask idx r = .dynamic :=
  effectiveDropKind_blocked ctx uMask sMask idx r (isElisionBlocked_inCrypto ctx r h)

theorem canElideCow_invalidCert (ctx : UmpElideCtx) (plan : UmpNodeElision) (r : VReg)
    (h : ctx.certValid = false) : canElideCow ctx plan r = false :=
  canElideCow_blocked ctx plan r (isElisionBlocked_invalidCert ctx r h)

theorem effectiveDropKind_invalidCert (ctx : UmpElideCtx) (uMask sMask : Nat) (idx : SlotIdx)
    (r : VReg) (h : ctx.certValid = false) :
    effectiveDropKind ctx uMask sMask idx r = .dynamic :=
  effectiveDropKind_blocked ctx uMask sMask idx r (isElisionBlocked_invalidCert ctx r h)

/-! ============================================================================
    Part 3: Low-ZIR / UMP Buffer IR, Dynamic Reference Semantics & Elided Semantics
    ============================================================================ -/

/-- Low-ZIR / UMP-1B buffer & Perceus RC operation language (mirroring `ump_elide.zed`
    and `ssa_ump_elide.zed`). -/
inductive UmpOp where
  | allocBuf      (dst : VReg) (init : List Int) (child : Option Addr) : UmpOp
  | readBuf       (dst : VReg) (src : VReg) (idx : Nat) : UmpOp
  | cowWrite      (ptr : VReg) (idx : Nat) (val : Int) (plan : UmpNodeElision) : UmpOp
  | tryReuse      (dst : VReg) (src : VReg) (newInit : List Int) (newChild : Option Addr) (plan : UmpNodeElision) : UmpOp
  | dismantleTake (dst : VReg) (agg : VReg) (plan : UmpNodeElision) : UmpOp
  | dropOp        (ptr : VReg) (slotIdx : SlotIdx) (uMask sMask : Nat) : UmpOp
  | dupOp         (dst : VReg) (src : VReg) : UmpOp
  | escapeOp      (src : VReg) : UmpOp
  | pureAdd       (dst r1 r2 : VReg) : UmpOp
  deriving DecidableEq, Repr

/-- Optional `ZED_RT_ASSERT_UNIQUE` poison-heap audit check (`emit_x64_assert_unique` /
    `emit_ump_assert_unique_if_poison`). When `ctx.poisonAssert` is `true`, asserts
    `c.live ∧ c.rc == 1 ∧ c.storage == .heapOwned` and increments `assertUniqueCalls`. -/
def runPoisonAssert (ctx : UmpElideCtx) (a : Addr) (c : BufCell) (s : MachineState) :
    MachineState :=
  if ctx.poisonAssert then
    let tel' := { s.tel with assertUniqueCalls := s.tel.assertUniqueCalls + 1 }
    if c.live && c.rc == 1 && c.storage == .heapOwned then
      { s with tel := tel' }
    else
      { s with fault := .assertUniqueFailed a, tel := tel' }
  else
    s

theorem runPoisonAssert_no_poison (ctx : UmpElideCtx) (a : Addr) (c : BufCell) (s : MachineState)
    (hp : ctx.poisonAssert = false) :
    runPoisonAssert ctx a c s = s := by
  simp [runPoisonAssert, hp]

theorem runPoisonAssert_unique_ok (ctx : UmpElideCtx) (a : Addr) (c : BufCell) (s : MachineState)
    (hl : c.live = true) (hrc : c.rc = 1) (hst : c.storage = .heapOwned) :
    StateObsEq s (runPoisonAssert ctx a c s) ∧
    (runPoisonAssert ctx a c s).tel.assertUniqueCalls =
      s.tel.assertUniqueCalls + (if ctx.poisonAssert then 1 else 0) ∧
    (runPoisonAssert ctx a c s).tel.cmpRcCount = s.tel.cmpRcCount ∧
    (runPoisonAssert ctx a c s).tel.branchCount = s.tel.branchCount := by
  unfold runPoisonAssert
  by_cases hp : ctx.poisonAssert = true
  · simp [hp, hl, hrc, hst]
    exact StateObsEq.withTel s _
  · simp [hp]
    exact StateObsEq.refl s

/-- Helper: increment RC of address `a` if present and live (`zed_rt_inc_rc`). -/
def incRcAddr (a : Addr) (s : MachineState) : MachineState :=
  match s.heap a with
  | none => { s with fault := .useAfterFree a }
  | some c =>
      if !c.live then
        { s with fault := .useAfterFree a }
      else
        let c' := { c with rc := c.rc + 1 }
        { s with
          heap := heapSet s.heap a (some c')
          tel  := { s.tel with incRcCalls := s.tel.incRcCalls + 1 } }

/-- Helper: full dynamic `RcOp::Drop` lowering (`emit_x64_drop` dynamic branch):
    loads RC, decrements by 1, compares against 0 (`cmpRcCount += 1`, `branchCount += 1`),
    and frees cell if RC reaches 0. For `.stackResident` objects, dynamic drop is a no-op
    on heap deallocation (leaving the stack frame intact). -/
def execDropDynamic (ptr : VReg) (s : MachineState) : MachineState :=
  match s.regs ptr with
  | .vNull   => s
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .doubleFree a }
          else
            let tel1 := { s.tel with
              cmpRcCount  := s.tel.cmpRcCount + 1
              branchCount := s.tel.branchCount + 1 }
            if c.storage == .stackResident then
              { s with tel := tel1 }
            else if c.rc <= 1 then
              let c' := { c with live := false, rc := 0 }
              { s with heap := heapSet s.heap a (some c'), tel := tel1 }
            else
              let c' := { c with rc := c.rc - 1 }
              { s with heap := heapSet s.heap a (some c'), tel := tel1 }

/-- Helper: UMP-1B elided `Unique` drop (`emit_x64_drop` `#drop_unique` branch):
    optional `zed_rt_assert_unique` poison check, then unconditional `zed_rt_drop_unique`
    with zero RC load, zero compare, zero branch (`uniqueElisions += 1`). -/
def execDropUnique (ctx : UmpElideCtx) (ptr : VReg) (s : MachineState) : MachineState :=
  match s.regs ptr with
  | .vNull   => s
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .doubleFree a }
          else
            let s0 := runPoisonAssert ctx a c s
            if s0.fault != .none then
              s0
            else if c.storage != .heapOwned then
              { s0 with fault := .wrongStorage a }
            else
              let c' := { c with live := false, rc := 0 }
              { s0 with
                heap := heapSet s0.heap a (some c')
                tel  := { s0.tel with uniqueElisions := s0.tel.uniqueElisions + 1 } }

/-- Helper: UMP-1B elided `KnownShared` drop (`emit_x64_drop` `#drop_shared` branch):
    bare non-branching `sub qword [ptr + 0], 1` with zero compare, zero branch, zero free
    (`sharedElisions += 1`). -/
def execDropShared (ptr : VReg) (s : MachineState) : MachineState :=
  match s.regs ptr with
  | .vNull   => s
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .doubleFree a }
          else if c.storage != .heapOwned then
            { s with fault := .wrongStorage a }
          else
            let c' := { c with rc := c.rc - 1 }
            { s with
              heap := heapSet s.heap a (some c')
              tel  := { s.tel with sharedElisions := s.tel.sharedElisions + 1 } }

/-- Helper: full dynamic CoW write (`emit_x64_cow_guard` dynamic branch):
    checks `rc == 1` (`cmpRcCount += 1`, `branchCount += 1`). If `rc == 1`, mutates
    in place; if `rc > 1`, decrements original RC, allocates a fresh clone at `nextAddr`
    (`cowClones += 1`), writes to clone, and updates `regs[ptr]`. -/
def execCowWriteDynamic (ptr : VReg) (idx : Nat) (val : Int) (s : MachineState) : MachineState :=
  match s.regs ptr with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let tel1 := { s.tel with
              cmpRcCount  := s.tel.cmpRcCount + 1
              branchCount := s.tel.branchCount + 1 }
            if c.rc == 1 then
              match bufWrite c.buf idx val with
              | none => { s with fault := .oobAccess, tel := tel1 }
              | some buf' =>
                  let c' := { c with buf := buf' }
                  { s with heap := heapSet s.heap a (some c'), tel := tel1 }
            else
              match bufWrite c.buf idx val with
              | none => { s with fault := .oobAccess, tel := tel1 }
              | some buf' =>
                  let aNew := s.nextAddr
                  let cOld := { c with rc := c.rc - 1 }
                  let cNew : BufCell :=
                    { live := true, rc := 1, storage := .heapOwned,
                      buf := buf', escaped := false, child := c.child }
                  let h1 := heapSet s.heap a (some cOld)
                  let h2 := heapSet h1 aNew (some cNew)
                  { s with
                    heap     := h2
                    regs     := regSet s.regs ptr (.vPtr aNew)
                    nextAddr := aNew + 1
                    tel      := { tel1 with cowClones := tel1.cowClones + 1 } }

/-- Helper: UMP-1B elided CoW write (`emit_x64_cow_guard` elided branch):
    runs optional `zed_rt_assert_unique` poison check, then mutates buffer in place
    with zero `cmp rc, 1`, zero branch, and zero clone (`cowElisions += 1`). -/
def execCowWriteElided (ctx : UmpElideCtx) (ptr : VReg) (idx : Nat) (val : Int)
    (s : MachineState) : MachineState :=
  match s.regs ptr with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let s0 := runPoisonAssert ctx a c s
            if s0.fault != .none then
              s0
            else if c.storage != .heapOwned then
              { s0 with fault := .wrongStorage a }
            else
              match bufWrite c.buf idx val with
              | none =>
                  { s0 with
                    fault := .oobAccess
                    tel   := { s0.tel with cowElisions := s0.tel.cowElisions + 1 } }
              | some buf' =>
                  let c' := { c with buf := buf' }
                  { s0 with
                    heap := heapSet s0.heap a (some c')
                    tel  := { s0.tel with cowElisions := s0.tel.cowElisions + 1 } }

/-- Helper: full dynamic `RcOp::TryReuse` (`emit_x64_try_reuse` dynamic branch):
    checks `rc == 1` (`cmpRcCount += 1`, `branchCount += 2`). If `rc == 1`, reuses
    allocation `a` in place with `(newInit, newChild)` and writes `.vPtr a` to `dst`.
    If `rc > 1`, decrements `a`'s RC and allocates fresh cell at `nextAddr` (`fallbackAllocs += 1`). -/
def execTryReuseDynamic (dst src : VReg) (newInit : List Int) (newChild : Option Addr)
    (s : MachineState) : MachineState :=
  match s.regs src with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let tel1 := { s.tel with
              cmpRcCount  := s.tel.cmpRcCount + 1
              branchCount := s.tel.branchCount + 2 }
            if c.rc == 1 then
              let c' := { c with buf := newInit, child := newChild }
              { s with
                heap := heapSet s.heap a (some c')
                regs := regSet s.regs dst (.vPtr a)
                tel  := tel1 }
            else
              let aNew := s.nextAddr
              let cOld := { c with rc := c.rc - 1 }
              let cNew : BufCell :=
                { live := true, rc := 1, storage := .heapOwned,
                  buf := newInit, escaped := false, child := newChild }
              let h1 := heapSet s.heap a (some cOld)
              let h2 := heapSet h1 aNew (some cNew)
              { s with
                heap     := h2
                regs     := regSet s.regs dst (.vPtr aNew)
                nextAddr := aNew + 1
                tel      := { tel1 with fallbackAllocs := tel1.fallbackAllocs + 1 } }

/-- Helper: UMP-1B elided `TryReuse` (`emit_x64_try_reuse` unconditional reuse branch):
    optional `zed_rt_assert_unique` poison check, then unconditional in-place reuse
    with zero `cmp rc, 1`, zero branches, zero fallback allocation (`reuseElisions += 1`). -/
def execTryReuseElided (ctx : UmpElideCtx) (dst src : VReg) (newInit : List Int)
    (newChild : Option Addr) (s : MachineState) : MachineState :=
  match s.regs src with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let s0 := runPoisonAssert ctx a c s
            if s0.fault != .none then
              s0
            else if c.storage != .heapOwned then
              { s0 with fault := .wrongStorage a }
            else
              let c' := { c with buf := newInit, child := newChild }
              { s0 with
                heap := heapSet s0.heap a (some c')
                regs := regSet s0.regs dst (.vPtr a)
                tel  := { s0.tel with reuseElisions := s0.tel.reuseElisions + 1 } }

/-- Helper: full dynamic `RcOp::DismantleTake` (`emit_x64_dismantle_take` dynamic branch):
    loads `c.child` into `dst`, checks `c.rc == 1` (`cmpRcCount += 1`, `branchCount += 1`),
    and if `c.rc > 1`, invokes `zed_rt_inc_rc` on the extracted child pointer. -/
def execDismantleDynamic (dst agg : VReg) (s : MachineState) : MachineState :=
  match s.regs agg with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let tel1 := { s.tel with
              cmpRcCount  := s.tel.cmpRcCount + 1
              branchCount := s.tel.branchCount + 1 }
            match c.child with
            | none =>
                { s with regs := regSet s.regs dst .vNull, tel := tel1 }
            | some childAddr =>
                let s1 := { s with regs := regSet s.regs dst (.vPtr childAddr), tel := tel1 }
                if c.rc == 1 then s1 else incRcAddr childAddr s1

/-- Helper: UMP-1B elided `DismantleTake` (`emit_x64_dismantle_take` unconditional branch):
    optional `zed_rt_assert_unique`, bare field load into `dst`, zero `cmp rc, 1`,
    zero branch, zero `inc_rc` (`dismantleElisions += 1`). -/
def execDismantleElided (ctx : UmpElideCtx) (dst agg : VReg) (s : MachineState) : MachineState :=
  match s.regs agg with
  | .vNull   => { s with fault := .nullDeref }
  | .vInt _  => { s with fault := .typeMismatch }
  | .vPtr a  =>
      match s.heap a with
      | none => { s with fault := .useAfterFree a }
      | some c =>
          if !c.live then
            { s with fault := .useAfterFree a }
          else
            let s0 := runPoisonAssert ctx a c s
            if s0.fault != .none then
              s0
            else if c.storage != .heapOwned then
              { s0 with fault := .wrongStorage a }
            else
              let vChild := match c.child with | none => Val.vNull | some ca => Val.vPtr ca
              { s0 with
                regs := regSet s0.regs dst vChild
                tel  := { s0.tel with dismantleElisions := s0.tel.dismantleElisions + 1 } }

/-- Common single-step execution for non-elidable operations (`allocBuf`, `readBuf`,
    `dupOp`, `escapeOp`, `pureAdd`). -/
def stepCommon (op : UmpOp) (s : MachineState) : MachineState :=
  match op with
  | .allocBuf dst init child =>
      let a := s.nextAddr
      let c : BufCell :=
        { live := true, rc := 1, storage := .heapOwned,
          buf := init, escaped := false, child := child }
      { s with
        heap     := heapSet s.heap a (some c)
        regs     := regSet s.regs dst (.vPtr a)
        nextAddr := a + 1 }
  | .readBuf dst src idx =>
      match s.regs src with
      | .vNull   => { s with fault := .nullDeref }
      | .vInt _  => { s with fault := .typeMismatch }
      | .vPtr a  =>
          match s.heap a with
          | none => { s with fault := .useAfterFree a }
          | some c =>
              if !c.live then
                { s with fault := .useAfterFree a }
              else
                match bufRead c.buf idx with
                | none   => { s with fault := .oobAccess }
                | some v => { s with regs := regSet s.regs dst (.vInt v) }
  | .dupOp dst src =>
      match s.regs src with
      | .vNull  => { s with regs := regSet s.regs dst .vNull }
      | .vInt n => { s with regs := regSet s.regs dst (.vInt n) }
      | .vPtr a =>
          let s1 := incRcAddr a s
          if s1.fault != .none then s1
          else { s1 with regs := regSet s1.regs dst (.vPtr a) }
  | .escapeOp src =>
      match s.regs src with
      | .vNull   => s
      | .vInt _  => s
      | .vPtr a  =>
          match s.heap a with
          | none => { s with fault := .useAfterFree a }
          | some c =>
              if !c.live then
                { s with fault := .useAfterFree a }
              else
                -- Escaping to an external/global/closure sink marks `escaped = true`
                -- and models an external reference bump (`rc := rc + 1`).
                let c' := { c with escaped := true, rc := c.rc + 1 }
                { s with heap := heapSet s.heap a (some c') }
  | .pureAdd dst r1 r2 =>
      let v := Val.asInt (s.regs r1) + Val.asInt (s.regs r2)
      { s with regs := regSet s.regs dst (.vInt v) }
  | _ => s

/-- Full unelided dynamic Perceus operational semantics (baseline reference). -/
def stepDynamic (_ctx : UmpElideCtx) (op : UmpOp) (s : MachineState) : MachineState :=
  if s.fault != .none then s
  else
    match op with
    | .cowWrite ptr idx val _ => execCowWriteDynamic ptr idx val s
    | .tryReuse dst src newInit newChild _ => execTryReuseDynamic dst src newInit newChild s
    | .dismantleTake dst agg _ => execDismantleDynamic dst agg s
    | .dropOp ptr _ _ _ => execDropDynamic ptr s
    | _ => stepCommon op s

/-- UMP-1B elided Perceus operational semantics (target lowering). -/
def stepElided (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState) : MachineState :=
  if s.fault != .none then s
  else
    match op with
    | .cowWrite ptr idx val plan =>
        if canElideCow ctx plan ptr then
          execCowWriteElided ctx ptr idx val s
        else
          execCowWriteDynamic ptr idx val s
    | .tryReuse dst src newInit newChild plan =>
        if canElideReuse ctx plan src then
          execTryReuseElided ctx dst src newInit newChild s
        else
          execTryReuseDynamic dst src newInit newChild s
    | .dismantleTake dst agg plan =>
        if canElideDismantle ctx plan agg then
          execDismantleElided ctx dst agg s
        else
          execDismantleDynamic dst agg s
    | .dropOp ptr slotIdx uMask sMask =>
        match effectiveDropKind ctx uMask sMask slotIdx ptr with
        | .unique  => execDropUnique ctx ptr s
        | .shared  => execDropShared ptr s
        | .dynamic => execDropDynamic ptr s
    | _ => stepCommon op s

/-- Multi-step execution under full dynamic Perceus semantics. -/
def execDynamic (ctx : UmpElideCtx) : List UmpOp → MachineState → MachineState
  | [], s        => s
  | op :: ops, s => execDynamic ctx ops (stepDynamic ctx op s)

/-- Multi-step execution under UMP-1B elided Perceus semantics. -/
def execElided (ctx : UmpElideCtx) : List UmpOp → MachineState → MachineState
  | [], s        => s
  | op :: ops, s => execElided ctx ops (stepElided ctx op s)

/-! ### Structural Execution Laws -/

@[simp] theorem execDynamic_nil (ctx : UmpElideCtx) (s : MachineState) :
    execDynamic ctx [] s = s := rfl

@[simp] theorem execElided_nil (ctx : UmpElideCtx) (s : MachineState) :
    execElided ctx [] s = s := rfl

theorem execDynamic_append (ctx : UmpElideCtx) (ops1 ops2 : List UmpOp) (s : MachineState) :
    execDynamic ctx (ops1 ++ ops2) s = execDynamic ctx ops2 (execDynamic ctx ops1 s) := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (stepDynamic ctx op s)

theorem execElided_append (ctx : UmpElideCtx) (ops1 ops2 : List UmpOp) (s : MachineState) :
    execElided ctx (ops1 ++ ops2) s = execElided ctx ops2 (execElided ctx ops1 s) := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (stepElided ctx op s)

theorem stepDynamic_fault_sticky (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState)
    (hf : s.fault ≠ .none) :
    stepDynamic ctx op s = s := by
  have hne : (s.fault != .none) = true := bne_iff_ne.mpr hf
  simp [stepDynamic, hne]

theorem stepElided_fault_sticky (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState)
    (hf : s.fault ≠ .none) :
    stepElided ctx op s = s := by
  have hne : (s.fault != .none) = true := bne_iff_ne.mpr hf
  simp [stepElided, hne]

theorem execDynamic_fault_sticky (ctx : UmpElideCtx) (ops : List UmpOp) (s : MachineState)
    (hf : s.fault ≠ .none) :
    execDynamic ctx ops s = s := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [execDynamic, stepDynamic_fault_sticky ctx op s hf]
      exact ih

theorem execElided_fault_sticky (ctx : UmpElideCtx) (ops : List UmpOp) (s : MachineState)
    (hf : s.fault ≠ .none) :
    execElided ctx ops s = s := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [execElided, stepElided_fault_sticky ctx op s hf]
      exact ih

/-- If `ctx.inCrypto = true`, `stepElided` is bit-identical to `stepDynamic` (including telemetry). -/
theorem stepElided_inCrypto_eq_dynamic (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState)
    (hc : ctx.inCrypto = true) :
    stepElided ctx op s = stepDynamic ctx op s := by
  unfold stepElided stepDynamic
  by_cases hf : (s.fault != .none) = true
  · simp [hf]
  · simp only [hf]
    cases op with
    | cowWrite ptr idx val plan =>
        simp [canElideCow_inCrypto ctx plan ptr hc]
    | tryReuse dst src newInit newChild plan =>
        simp [canElideReuse_inCrypto ctx plan src hc]
    | dismantleTake dst agg plan =>
        simp [canElideDismantle_inCrypto ctx plan agg hc]
    | dropOp ptr slotIdx uMask sMask =>
        simp [effectiveDropKind_inCrypto ctx uMask sMask slotIdx ptr hc]
    | _ => rfl

/-- If `ctx.inCrypto = true`, `execElided` is bit-identical to `execDynamic` for any program. -/
theorem execElided_inCrypto_eq_dynamic (ctx : UmpElideCtx) (ops : List UmpOp) (s : MachineState)
    (hc : ctx.inCrypto = true) :
    execElided ctx ops s = execDynamic ctx ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
      simp only [execElided, execDynamic, stepElided_inCrypto_eq_dynamic ctx op s hc]
      exact ih _

/-- If UMP-6 certificate validation fails (`ctx.certValid = false`), `stepElided` fails closed
    and is bit-identical to `stepDynamic`. -/
theorem stepElided_invalidCert_eq_dynamic (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState)
    (hinv : ctx.certValid = false) :
    stepElided ctx op s = stepDynamic ctx op s := by
  unfold stepElided stepDynamic
  by_cases hf : (s.fault != .none) = true
  · simp [hf]
  · simp only [hf]
    cases op with
    | cowWrite ptr idx val plan =>
        simp [canElideCow_invalidCert ctx plan ptr hinv]
    | tryReuse dst src newInit newChild plan =>
        simp [canElideReuse_blocked ctx plan src (isElisionBlocked_invalidCert ctx src hinv)]
    | dismantleTake dst agg plan =>
        simp [canElideDismantle_blocked ctx plan agg (isElisionBlocked_invalidCert ctx agg hinv)]
    | dropOp ptr slotIdx uMask sMask =>
        simp [effectiveDropKind_invalidCert ctx uMask sMask slotIdx ptr hinv]
    | _ => rfl

theorem execElided_invalidCert_eq_dynamic (ctx : UmpElideCtx) (ops : List UmpOp) (s : MachineState)
    (hinv : ctx.certValid = false) :
    execElided ctx ops s = execDynamic ctx ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
      simp only [execElided, execDynamic, stepElided_invalidCert_eq_dynamic ctx op s hinv]
      exact ih _

/-- Helper: `stepDynamic` respects observable state equivalence `StateObsEq`. -/
theorem stepDynamic_respects_obsEq (ctx : UmpElideCtx) (op : UmpOp) {s1 s2 : MachineState}
    (heq : StateObsEq s1 s2) :
    StateObsEq (stepDynamic ctx op s1) (stepDynamic ctx op s2) := by
  have hheap : s1.heap = s2.heap := funext heq.heapEq
  have hregs : s1.regs = s2.regs := funext heq.regsEq
  have hnext : s1.nextAddr = s2.nextAddr := heq.nextAddrEq
  have hfault : s1.fault = s2.fault := heq.faultEq
  cases s1 with | mk h1 r1 n1 f1 t1 =>
  cases s2 with | mk h2 r2 n2 f2 t2 =>
  simp only at hheap hregs hnext hfault
  subst hheap; subst hregs; subst hnext; subst hfault
  by_cases hf : f1 = .none
  · subst hf
    cases op with
    | allocBuf dst init child =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | readBuf dst src idx =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
            · cases bufRead c.buf idx <;> dsimp only <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | cowWrite ptr idx val _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execCowWriteDynamic]
        cases r1 ptr <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
            · by_cases hrc : (c.rc == 1) = true <;> simp only [hrc] <;>
                (cases bufWrite c.buf idx val <;> dsimp only <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
    | tryReuse dst src newInit newChild _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execTryReuseDynamic]
        cases r1 src <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
            · by_cases hrc : (c.rc == 1) = true <;> simp only [hrc] <;>
                exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | dismantleTake dst agg _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execDismantleDynamic]
        cases r1 agg <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
            · cases c.child <;> dsimp only
              · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
              · rename_i ca
                by_cases hrc : (c.rc == 1) = true <;> simp only [hrc, incRcAddr]
                · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
                · cases h1 ca <;> dsimp only
                  · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
                  · rename_i cc
                    by_cases hcl : (!cc.live) = true <;> simp only [hcl] <;>
                      exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | dropOp ptr _ _ _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execDropDynamic]
        cases r1 ptr <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
            · by_cases hst : (c.storage == .stackResident) = true <;> simp only [hst]
              · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
              · by_cases hrc : c.rc ≤ 1 <;> simp only [hrc] <;>
                  exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | dupOp dst src =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          simp only [incRcAddr]
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl] <;>
              exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | escapeOp src =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
        · rename_i a
          cases h1 a <;> dsimp only
          · exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl] <;>
              exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | pureAdd dst r1' r2' =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · have hne : (f1 != .none) = true := bne_iff_ne.mpr hf
    simp only [stepDynamic, hne, ↓reduceIte]
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-! ============================================================================
    Part 4: Non-Escape Unique-Mutation-Path Invariants & Per-Operation Soundness
    ============================================================================ -/

/-- Core UMP-1B unique-mutation-path invariant for a non-escaping uniquely-owned buffer:
    1. Register `r` holds `.vPtr a`.
    2. Heap cell `a` exists, is live, has exact refcount `rc = 1`, has `.heapOwned` storage,
       and has NOT escaped (`escaped = false`).
    3. No other register `r' ≠ r` holds `.vPtr a` (strictly unique live handle). -/
structure UniquelyOwnedNonEscaping (s : MachineState) (r : VReg) (a : Addr) : Prop where
  regIsPtr  : s.regs r = .vPtr a
  cellEx    : ∃ c, s.heap a = some c ∧ c.live = true ∧ c.rc = 1 ∧
                   c.storage = .heapOwned ∧ c.escaped = false
  noAlias   : ∀ r', r' ≠ r → s.regs r' ≠ .vPtr a

/-- Core UMP-1B known-shared invariant for branchless `sub qword [ptr], 1` drop lowering:
    register `r` holds `.vPtr a` pointing to a live `.heapOwned` cell with `rc ≥ 2`. -/
structure KnownSharedHeapCell (s : MachineState) (r : VReg) (a : Addr) : Prop where
  regIsPtr  : s.regs r = .vPtr a
  cellEx    : ∃ c, s.heap a = some c ∧ c.live = true ∧ c.rc ≥ 2 ∧ c.storage = .heapOwned

/-- Per-operation UMP-1B certificate condition at state `s`:
    whenever an elision decision fires under `ctx`, the corresponding runtime ownership
    invariant holds at `s`. -/
def PlanCertifiedAt (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState) : Prop :=
  match op with
  | .cowWrite ptr _ _ plan =>
      canElideCow ctx plan ptr = true → ∃ a, UniquelyOwnedNonEscaping s ptr a
  | .tryReuse _ src _ _ plan =>
      canElideReuse ctx plan src = true → ∃ a, UniquelyOwnedNonEscaping s src a
  | .dismantleTake _ agg plan =>
      canElideDismantle ctx plan agg = true → ∃ a, UniquelyOwnedNonEscaping s agg a
  | .dropOp ptr slotIdx uMask sMask =>
      (effectiveDropKind ctx uMask sMask slotIdx ptr = .unique →
        ∃ a, UniquelyOwnedNonEscaping s ptr a) ∧
      (effectiveDropKind ctx uMask sMask slotIdx ptr = .shared →
        ∃ a, KnownSharedHeapCell s ptr a)
  | _ => True

theorem UniquelyOwnedNonEscaping.obsEq {s1 s2 : MachineState} {r : VReg} {a : Addr}
    (hu : UniquelyOwnedNonEscaping s1 r a) (heq : StateObsEq s1 s2) :
    UniquelyOwnedNonEscaping s2 r a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq.regsEq]; exact hu.regIsPtr
  · obtain ⟨c, hc, hlive, hrc, hst, hesc⟩ := hu.cellEx
    exact ⟨c, by rw [← heq.heapEq]; exact hc, hlive, hrc, hst, hesc⟩
  · intro r' hne hptr
    exact hu.noAlias r' hne (by rw [heq.regsEq]; exact hptr)

theorem KnownSharedHeapCell.obsEq {s1 s2 : MachineState} {r : VReg} {a : Addr}
    (hs : KnownSharedHeapCell s1 r a) (heq : StateObsEq s1 s2) :
    KnownSharedHeapCell s2 r a := by
  refine ⟨?_, ?_⟩
  · rw [← heq.regsEq]; exact hs.regIsPtr
  · obtain ⟨c, hc, hlive, hrc, hst⟩ := hs.cellEx
    exact ⟨c, by rw [← heq.heapEq]; exact hc, hlive, hrc, hst⟩

theorem PlanCertifiedAt.obsEq {ctx : UmpElideCtx} {op : UmpOp} {s1 s2 : MachineState}
    (hcert : PlanCertifiedAt ctx op s1) (heq : StateObsEq s1 s2) :
    PlanCertifiedAt ctx op s2 := by
  cases op with
  | cowWrite ptr idx val plan =>
      intro hel
      obtain ⟨a, hu⟩ := hcert hel
      exact ⟨a, hu.obsEq heq⟩
  | tryReuse dst src newInit newChild plan =>
      intro hel
      obtain ⟨a, hu⟩ := hcert hel
      exact ⟨a, hu.obsEq heq⟩
  | dismantleTake dst agg plan =>
      intro hel
      obtain ⟨a, hu⟩ := hcert hel
      exact ⟨a, hu.obsEq heq⟩
  | dropOp ptr slotIdx uMask sMask =>
      constructor
      · intro hu
        obtain ⟨a, huniq⟩ := hcert.1 hu
        exact ⟨a, huniq.obsEq heq⟩
      · intro hs
        obtain ⟨a, hsh⟩ := hcert.2 hs
        exact ⟨a, hsh.obsEq heq⟩
  | _ => trivial

/-! ### Per-Operation Exact Soundness & Telemetry Reduction Theorems -/

/-- Exact soundness of elided `cowWrite` on a certified uniquely-owned non-escaping buffer:
    produces bit-identical heap, registers, `nextAddr`, and `fault` to full dynamic CoW,
    while saving 1 `cmp rc, 1`, saving 1 branch, incrementing `cowElisions` by 1,
    performing 0 clones, and never tripping `ZED_RT_ASSERT_UNIQUE`. -/
theorem step_cowWrite_elision_sound (ctx : UmpElideCtx) (ptr : VReg) (idx : Nat) (val : Int)
    (plan : UmpNodeElision) (s : MachineState)
    (hf : s.fault = .none)
    (hel : canElideCow ctx plan ptr = true)
    (hcert : ∃ a, UniquelyOwnedNonEscaping s ptr a) :
    let sd := stepDynamic ctx (.cowWrite ptr idx val plan) s
    let se := stepElided  ctx (.cowWrite ptr idx val plan) s
    StateObsEq sd se ∧
    se.tel.cmpRcCount = s.tel.cmpRcCount ∧
    sd.tel.cmpRcCount = s.tel.cmpRcCount + 1 ∧
    se.tel.branchCount = s.tel.branchCount ∧
    sd.tel.branchCount = s.tel.branchCount + 1 ∧
    se.tel.cowElisions = s.tel.cowElisions + 1 ∧
    se.tel.cowClones = s.tel.cowClones ∧
    se.tel.assertUniqueCalls = s.tel.assertUniqueCalls + (if ctx.poisonAssert then 1 else 0) := by
  obtain ⟨a, hu⟩ := hcert
  obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
  have hptr := hu.regIsPtr
  simp only [stepDynamic, stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             hel, execCowWriteDynamic, execCowWriteElided, hptr, hc, hlive, Bool.not_true,
             hrc, beq_self_eq_true, hst]
  by_cases hp : ctx.poisonAssert = true
  · simp only [runPoisonAssert, hp, hlive, hrc, hst, beq_self_eq_true, Bool.and_self,
               ↓reduceIte, hf, bne_self_eq_false, Bool.false_eq_true]
    cases bufWrite c.buf idx val with
    | none =>
        refine ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some buf' =>
        refine ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [runPoisonAssert, hp, Bool.false_eq_true, ↓reduceIte, hf, bne_self_eq_false]
    cases bufWrite c.buf idx val with
    | none =>
        refine ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some buf' =>
        refine ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact soundness of elided `TryReuse` on a certified uniquely-owned non-escaping buffer:
    saves 1 `cmp rc, 1` and 2 branches (`je` + `jmp`), performs 0 fallback allocations,
    and preserves exact `StateObsEq`. -/
theorem step_tryReuse_elision_sound (ctx : UmpElideCtx) (dst src : VReg) (newInit : List Int)
    (newChild : Option Addr) (plan : UmpNodeElision) (s : MachineState)
    (hf : s.fault = .none)
    (hel : canElideReuse ctx plan src = true)
    (hcert : ∃ a, UniquelyOwnedNonEscaping s src a) :
    let sd := stepDynamic ctx (.tryReuse dst src newInit newChild plan) s
    let se := stepElided  ctx (.tryReuse dst src newInit newChild plan) s
    StateObsEq sd se ∧
    se.tel.cmpRcCount = s.tel.cmpRcCount ∧
    sd.tel.cmpRcCount = s.tel.cmpRcCount + 1 ∧
    se.tel.branchCount = s.tel.branchCount ∧
    sd.tel.branchCount = s.tel.branchCount + 2 ∧
    se.tel.reuseElisions = s.tel.reuseElisions + 1 ∧
    se.tel.fallbackAllocs = s.tel.fallbackAllocs ∧
    se.nextAddr = s.nextAddr := by
  obtain ⟨a, hu⟩ := hcert
  obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
  have hptr := hu.regIsPtr
  simp only [stepDynamic, stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             hel, execTryReuseDynamic, execTryReuseElided, hptr, hc, hlive, Bool.not_true,
             hrc, beq_self_eq_true, hst]
  by_cases hp : ctx.poisonAssert = true
  · simp only [runPoisonAssert, hp, hlive, hrc, hst, beq_self_eq_true, Bool.and_self,
               ↓reduceIte, hf, bne_self_eq_false, Bool.false_eq_true]
    exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [runPoisonAssert, hp, Bool.false_eq_true, ↓reduceIte, hf, bne_self_eq_false]
    exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Exact soundness of elided `DismantleTake` on a certified uniquely-owned non-escaping aggregate:
    saves 1 `cmp rc, 1` and 1 branch, performs 0 `inc_rc` calls, and preserves exact `StateObsEq`. -/
theorem step_dismantleTake_elision_sound (ctx : UmpElideCtx) (dst agg : VReg)
    (plan : UmpNodeElision) (s : MachineState)
    (hf : s.fault = .none)
    (hel : canElideDismantle ctx plan agg = true)
    (hcert : ∃ a, UniquelyOwnedNonEscaping s agg a) :
    let sd := stepDynamic ctx (.dismantleTake dst agg plan) s
    let se := stepElided  ctx (.dismantleTake dst agg plan) s
    StateObsEq sd se ∧
    se.tel.cmpRcCount = s.tel.cmpRcCount ∧
    sd.tel.cmpRcCount = s.tel.cmpRcCount + 1 ∧
    se.tel.branchCount = s.tel.branchCount ∧
    sd.tel.branchCount = s.tel.branchCount + 1 ∧
    se.tel.dismantleElisions = s.tel.dismantleElisions + 1 ∧
    se.tel.incRcCalls = s.tel.incRcCalls := by
  obtain ⟨a, hu⟩ := hcert
  obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
  have hptr := hu.regIsPtr
  simp only [stepDynamic, stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             hel, execDismantleDynamic, execDismantleElided, hptr, hc, hlive, Bool.not_true,
             hrc, beq_self_eq_true, hst]
  by_cases hp : ctx.poisonAssert = true
  · simp only [runPoisonAssert, hp, hlive, hrc, hst, beq_self_eq_true, Bool.and_self,
               ↓reduceIte, hf, bne_self_eq_false, Bool.false_eq_true]
    cases c.child <;>
      exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, rfl, trivial, rfl, trivial, trivial⟩
  · simp only [runPoisonAssert, hp, Bool.false_eq_true, ↓reduceIte, hf, bne_self_eq_false]
    cases c.child <;>
      exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, rfl, trivial, rfl, trivial, trivial⟩

/-- Exact soundness of elided `Unique` drop (`zed_rt_drop_unique`):
    frees the buffer directly with 0 `cmp`, 0 branch, `uniqueElisions += 1`,
    and exact `StateObsEq` to full dynamic drop. -/
theorem step_dropOp_unique_elision_sound (ctx : UmpElideCtx) (ptr : VReg) (slotIdx : SlotIdx)
    (uMask sMask : Nat) (s : MachineState)
    (hf : s.fault = .none)
    (hdk : effectiveDropKind ctx uMask sMask slotIdx ptr = .unique)
    (hcert : ∃ a, UniquelyOwnedNonEscaping s ptr a) :
    let sd := stepDynamic ctx (.dropOp ptr slotIdx uMask sMask) s
    let se := stepElided  ctx (.dropOp ptr slotIdx uMask sMask) s
    StateObsEq sd se ∧
    se.tel.cmpRcCount = s.tel.cmpRcCount ∧
    sd.tel.cmpRcCount = s.tel.cmpRcCount + 1 ∧
    se.tel.branchCount = s.tel.branchCount ∧
    sd.tel.branchCount = s.tel.branchCount + 1 ∧
    se.tel.uniqueElisions = s.tel.uniqueElisions + 1 := by
  obtain ⟨a, hu⟩ := hcert
  obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
  have hptr := hu.regIsPtr
  simp only [stepDynamic, stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             hdk, execDropDynamic, execDropUnique, hptr, hc, hlive, Bool.not_true,
             hrc, hst]
  by_cases hp : ctx.poisonAssert = true
  · simp only [runPoisonAssert, hp, hlive, hrc, hst, beq_self_eq_true, Bool.and_self,
               ↓reduceIte, hf, bne_self_eq_false, Bool.false_eq_true]
    exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, rfl, trivial, rfl, trivial⟩
  · simp only [runPoisonAssert, hp, Bool.false_eq_true, ↓reduceIte, hf, bne_self_eq_false]
    exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, rfl, trivial, rfl, trivial⟩

/-- Exact soundness of elided `KnownShared` drop (branchless `sub qword [ptr], 1`):
    decrements `rc` without branching or freeing, saves 1 `cmp` and 1 branch,
    increments `sharedElisions` by 1, and preserves exact `StateObsEq`. -/
theorem step_dropOp_shared_elision_sound (ctx : UmpElideCtx) (ptr : VReg) (slotIdx : SlotIdx)
    (uMask sMask : Nat) (s : MachineState)
    (hf : s.fault = .none)
    (hdk : effectiveDropKind ctx uMask sMask slotIdx ptr = .shared)
    (hcert : ∃ a, KnownSharedHeapCell s ptr a) :
    let sd := stepDynamic ctx (.dropOp ptr slotIdx uMask sMask) s
    let se := stepElided  ctx (.dropOp ptr slotIdx uMask sMask) s
    StateObsEq sd se ∧
    se.tel.cmpRcCount = s.tel.cmpRcCount ∧
    sd.tel.cmpRcCount = s.tel.cmpRcCount + 1 ∧
    se.tel.branchCount = s.tel.branchCount ∧
    sd.tel.branchCount = s.tel.branchCount + 1 ∧
    se.tel.sharedElisions = s.tel.sharedElisions + 1 := by
  obtain ⟨a, hs⟩ := hcert
  obtain ⟨c, hc, hlive, hrc, hst⟩ := hs.cellEx
  have hptr := hs.regIsPtr
  have hnotle : ¬ (c.rc ≤ 1) := by omega
  simp only [stepDynamic, stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             hdk, execDropDynamic, execDropShared, hptr, hc, hlive, Bool.not_true,
             hst, hnotle]
  exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, trivial, rfl, trivial, rfl, trivial⟩

/-- Dynamic execution never alters any elision counter (`totalElisions` is invariant). -/
theorem stepDynamic_preserves_totalElisions (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState) :
    (stepDynamic ctx op s).tel.totalElisions = s.tel.totalElisions := by
  by_cases hf : s.fault = .none
  · have hne : (s.fault != .none) = false := by simp [hf]
    simp only [stepDynamic, hne, Bool.false_eq_true, ↓reduceIte]
    cases op with
    | allocBuf _ _ _ => rfl
    | readBuf dst src idx =>
        simp only [stepCommon]
        cases s.regs src with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split
                · rfl
                · cases bufRead c.buf idx <;> rfl
    | cowWrite ptr idx val _ =>
        simp only [execCowWriteDynamic]
        cases s.regs ptr with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split
                · rfl
                · split
                  · cases bufWrite c.buf idx val <;> rfl
                  · cases bufWrite c.buf idx val <;> rfl
    | tryReuse dst src newInit newChild _ =>
        simp only [execTryReuseDynamic]
        cases s.regs src with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split
                · rfl
                · split <;> rfl
    | dismantleTake dst agg _ =>
        simp only [execDismantleDynamic]
        cases s.regs agg with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split
                · rfl
                · cases c.child with
                  | none => rfl
                  | some ca =>
                      dsimp only
                      split
                      · rfl
                      · simp only [incRcAddr]
                        cases s.heap ca with
                        | none => rfl
                        | some cc =>
                            dsimp only
                            split <;> rfl
    | dropOp ptr _ _ _ =>
        simp only [execDropDynamic]
        cases s.regs ptr with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split
                · rfl
                · split
                  · rfl
                  · split <;> rfl
    | dupOp dst src =>
        simp only [stepCommon]
        cases s.regs src with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            have hinc : (incRcAddr a s).tel.totalElisions = s.tel.totalElisions := by
              unfold incRcAddr
              cases s.heap a with
              | none => rfl
              | some c =>
                  dsimp only
                  split <;> rfl
            split <;> exact hinc
    | escapeOp src =>
        simp only [stepCommon]
        cases s.regs src with
        | vNull => rfl
        | vInt _ => rfl
        | vPtr a =>
            dsimp only
            cases s.heap a with
            | none => rfl
            | some c =>
                dsimp only
                split <;> rfl
    | pureAdd _ _ _ => rfl
  · rw [stepDynamic_fault_sticky ctx op s hf]

/-- Unified single-step soundness theorem: under `PlanCertifiedAt ctx op s`, `stepElided`
    is observably identical to `stepDynamic`, and never increases `cmpRcCount` or `branchCount`
    (strictly reducing `cmpRcCount` by the exact delta in `totalElisions`). -/
theorem step_certified_sound (ctx : UmpElideCtx) (op : UmpOp) (s : MachineState)
    (hcert : PlanCertifiedAt ctx op s) :
    let sd := stepDynamic ctx op s
    let se := stepElided  ctx op s
    StateObsEq sd se ∧
    se.tel.cmpRcCount + (se.tel.totalElisions - s.tel.totalElisions) = sd.tel.cmpRcCount ∧
    se.tel.branchCount ≤ sd.tel.branchCount ∧
    s.tel.totalElisions ≤ se.tel.totalElisions := by
  have hfallback :
      stepElided ctx op s = stepDynamic ctx op s →
      StateObsEq (stepDynamic ctx op s) (stepElided ctx op s) ∧
      (stepElided ctx op s).tel.cmpRcCount +
        ((stepElided ctx op s).tel.totalElisions - s.tel.totalElisions) =
        (stepDynamic ctx op s).tel.cmpRcCount ∧
      (stepElided ctx op s).tel.branchCount ≤ (stepDynamic ctx op s).tel.branchCount ∧
      s.tel.totalElisions ≤ (stepElided ctx op s).tel.totalElisions := by
    intro heq
    rw [heq]
    have htel := stepDynamic_preserves_totalElisions ctx op s
    refine ⟨StateObsEq.refl _, ?_, Nat.le_refl _, ?_⟩ <;> omega
  by_cases hf : s.fault = .none
  · cases op with
    | cowWrite ptr idx val plan =>
        by_cases hel : canElideCow ctx plan ptr = true
        · have h := step_cowWrite_elision_sound ctx ptr idx val plan s hf hel (hcert hel)
          rcases h with ⟨hobs, hse_cmp, hsd_cmp, hse_br, hsd_br, _, _, _⟩
          have htot : (stepElided ctx (.cowWrite ptr idx val plan) s).tel.totalElisions =
              s.tel.totalElisions + 1 := by
            obtain ⟨a, hu⟩ := hcert hel
            obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
            have hptr := hu.regIsPtr
            simp only [stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                       hel, execCowWriteElided, hptr, hc, hlive, Bool.not_true, hrc, hst,
                       runPoisonAssert, Telemetry.totalElisions]
            by_cases hp : ctx.poisonAssert = true
            · simp only [hp, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                         bne_self_eq_false, Bool.false_eq_true]
              cases bufWrite c.buf idx val <;> simp <;> omega
            · simp only [hp, Bool.false_eq_true, ↓reduceIte, hf, bne_self_eq_false]
              cases bufWrite c.buf idx val <;> simp <;> omega
          refine ⟨hobs, ?_, ?_, ?_⟩ <;> omega
        · exact hfallback (by simp [stepDynamic, stepElided, hf, hel])
    | tryReuse dst src newInit newChild plan =>
        by_cases hel : canElideReuse ctx plan src = true
        · have h := step_tryReuse_elision_sound ctx dst src newInit newChild plan s hf hel (hcert hel)
          rcases h with ⟨hobs, hse_cmp, hsd_cmp, hse_br, hsd_br, _, _, _⟩
          have htot : (stepElided ctx (.tryReuse dst src newInit newChild plan) s).tel.totalElisions =
              s.tel.totalElisions + 1 := by
            obtain ⟨a, hu⟩ := hcert hel
            obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
            have hptr := hu.regIsPtr
            simp only [stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                       hel, execTryReuseElided, hptr, hc, hlive, Bool.not_true, hrc, hst,
                       runPoisonAssert, Telemetry.totalElisions]
            by_cases hp : ctx.poisonAssert = true
            · simp [hp]; omega
            · simp [hp, hf]; omega
          refine ⟨hobs, ?_, ?_, ?_⟩ <;> omega
        · exact hfallback (by simp [stepDynamic, stepElided, hf, hel])
    | dismantleTake dst agg plan =>
        by_cases hel : canElideDismantle ctx plan agg = true
        · have h := step_dismantleTake_elision_sound ctx dst agg plan s hf hel (hcert hel)
          rcases h with ⟨hobs, hse_cmp, hsd_cmp, hse_br, hsd_br, _, _⟩
          have htot : (stepElided ctx (.dismantleTake dst agg plan) s).tel.totalElisions =
              s.tel.totalElisions + 1 := by
            obtain ⟨a, hu⟩ := hcert hel
            obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
            have hptr := hu.regIsPtr
            simp only [stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                       hel, execDismantleElided, hptr, hc, hlive, Bool.not_true, hrc, hst,
                       runPoisonAssert, Telemetry.totalElisions]
            by_cases hp : ctx.poisonAssert = true
            · simp [hp]; omega
            · simp [hp, hf]; omega
          refine ⟨hobs, ?_, ?_, ?_⟩ <;> omega
        · exact hfallback (by simp [stepDynamic, stepElided, hf, hel])
    | dropOp ptr slotIdx uMask sMask =>
        cases hdk : effectiveDropKind ctx uMask sMask slotIdx ptr with
        | unique =>
            have h := step_dropOp_unique_elision_sound ctx ptr slotIdx uMask sMask s hf hdk (hcert.1 hdk)
            rcases h with ⟨hobs, hse_cmp, hsd_cmp, hse_br, hsd_br, _⟩
            have htot : (stepElided ctx (.dropOp ptr slotIdx uMask sMask) s).tel.totalElisions =
                s.tel.totalElisions + 1 := by
              obtain ⟨a, hu⟩ := hcert.1 hdk
              obtain ⟨c, hc, hlive, hrc, hst, _⟩ := hu.cellEx
              have hptr := hu.regIsPtr
              simp only [stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                         hdk, execDropUnique, hptr, hc, hlive, Bool.not_true, hrc, hst,
                         runPoisonAssert, Telemetry.totalElisions]
              by_cases hp : ctx.poisonAssert = true
              · simp [hp]; omega
              · simp [hp, hf]; omega
            refine ⟨hobs, ?_, ?_, ?_⟩ <;> omega
        | shared =>
            have h := step_dropOp_shared_elision_sound ctx ptr slotIdx uMask sMask s hf hdk (hcert.2 hdk)
            rcases h with ⟨hobs, hse_cmp, hsd_cmp, hse_br, hsd_br, _⟩
            have htot : (stepElided ctx (.dropOp ptr slotIdx uMask sMask) s).tel.totalElisions =
                s.tel.totalElisions + 1 := by
              obtain ⟨a, hs⟩ := hcert.2 hdk
              obtain ⟨c, hc, hlive, hrc, hst⟩ := hs.cellEx
              have hptr := hs.regIsPtr
              simp only [stepElided, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                         hdk, execDropShared, hptr, hc, hlive, Bool.not_true, hst,
                         Telemetry.totalElisions]
              omega
            refine ⟨hobs, ?_, ?_, ?_⟩ <;> omega
        | dynamic =>
            exact hfallback (by simp [stepDynamic, stepElided, hf, hdk])
    | allocBuf dst init child =>
        exact hfallback (by simp [stepDynamic, stepElided, hf])
    | readBuf dst src idx =>
        exact hfallback (by simp [stepDynamic, stepElided, hf])
    | dupOp dst src =>
        exact hfallback (by simp [stepDynamic, stepElided, hf])
    | escapeOp src =>
        exact hfallback (by simp [stepDynamic, stepElided, hf])
    | pureAdd dst r1 r2 =>
        exact hfallback (by simp [stepDynamic, stepElided, hf])
  · rw [stepDynamic_fault_sticky ctx op s hf, stepElided_fault_sticky ctx op s hf]
    refine ⟨StateObsEq.refl s, ?_, Nat.le_refl _, Nat.le_refl _⟩
    omega

/-! ### Multi-Step Certified Trace Soundness -/

/-- Inductive trace certificate: every operation in `ops` is certified at the dynamic
    state reached immediately before it. -/
inductive CertifiedTrace (ctx : UmpElideCtx) : List UmpOp → MachineState → Prop where
  | nil  (s : MachineState) : CertifiedTrace ctx [] s
  | cons (op : UmpOp) (ops : List UmpOp) (s : MachineState)
      (hcert : PlanCertifiedAt ctx op s)
      (hrest : CertifiedTrace ctx ops (stepDynamic ctx op s)) :
      CertifiedTrace ctx (op :: ops) s

/-- Helper: telemetry step delta depends only on the observable state, not on prior telemetry. -/
theorem stepDynamic_tel_delta (ctx : UmpElideCtx) (op : UmpOp) {s1 s2 : MachineState}
    (heq : StateObsEq s1 s2) :
    (stepDynamic ctx op s1).tel.cmpRcCount - s1.tel.cmpRcCount =
      (stepDynamic ctx op s2).tel.cmpRcCount - s2.tel.cmpRcCount ∧
    s1.tel.cmpRcCount ≤ (stepDynamic ctx op s1).tel.cmpRcCount ∧
    s2.tel.cmpRcCount ≤ (stepDynamic ctx op s2).tel.cmpRcCount ∧
    (stepDynamic ctx op s1).tel.branchCount - s1.tel.branchCount =
      (stepDynamic ctx op s2).tel.branchCount - s2.tel.branchCount ∧
    s1.tel.branchCount ≤ (stepDynamic ctx op s1).tel.branchCount ∧
    s2.tel.branchCount ≤ (stepDynamic ctx op s2).tel.branchCount := by
  have hheap : s1.heap = s2.heap := funext heq.heapEq
  have hregs : s1.regs = s2.regs := funext heq.regsEq
  have hnext : s1.nextAddr = s2.nextAddr := heq.nextAddrEq
  have hfault : s1.fault = s2.fault := heq.faultEq
  cases s1 with | mk h1 r1 n1 f1 t1 =>
  cases s2 with | mk h2 r2 n2 f2 t2 =>
  simp only at hheap hregs hnext hfault
  subst hheap; subst hregs; subst hnext; subst hfault
  by_cases hf : f1 = .none
  · subst hf
    cases op with
    | allocBuf dst init child =>
        simp [stepDynamic, stepCommon]
    | readBuf dst src idx =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · simp
            · cases bufRead c.buf idx <;> simp
    | cowWrite ptr idx val _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execCowWriteDynamic]
        cases r1 ptr <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · simp
            · by_cases hrc : (c.rc == 1) = true <;> simp only [hrc] <;>
                (cases bufWrite c.buf idx val <;> simp)
    | tryReuse dst src newInit newChild _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execTryReuseDynamic]
        cases r1 src <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · simp
            · by_cases hrc : (c.rc == 1) = true <;> simp [hrc]
    | dismantleTake dst agg _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execDismantleDynamic]
        cases r1 agg <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · simp
            · cases c.child <;> dsimp only
              · simp
              · rename_i ca
                by_cases hrc : (c.rc == 1) = true <;> simp only [hrc, incRcAddr]
                · simp
                · cases h1 ca <;> dsimp only
                  · simp
                  · rename_i cc
                    by_cases hcl : (!cc.live) = true <;> simp [hcl]
    | dropOp ptr _ _ _ =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execDropDynamic]
        cases r1 ptr <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp only [hl]
            · simp
            · by_cases hst : (c.storage == .stackResident) = true <;> simp only [hst]
              · simp
              · by_cases hrc : c.rc ≤ 1 <;> simp [hrc]
    | dupOp dst src =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · simp
        · simp
        · rename_i a
          simp only [incRcAddr]
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp [hl]
    | escapeOp src =>
        simp only [stepDynamic, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
        cases r1 src <;> dsimp only
        · simp
        · simp
        · rename_i a
          cases h1 a <;> dsimp only
          · simp
          · rename_i c
            by_cases hl : (!c.live) = true <;> simp [hl]
    | pureAdd dst r1' r2' =>
        simp [stepDynamic, stepCommon]
  · have hne : (f1 != .none) = true := bne_iff_ne.mpr hf
    simp only [stepDynamic, hne, ↓reduceIte]
    simp

/-- Master multi-step soundness theorem (generalized over two observably equivalent starting
    states `sd0` and `se0`):
    for ANY `CertifiedTrace`, elided execution produces an observably identical final state
    to full dynamic Perceus, and elides at least `se.tel.totalElisions - se0.tel.totalElisions`
    RC comparisons while never increasing branch count! -/
theorem exec_certified_trace_sound_gen (ctx : UmpElideCtx) (ops : List UmpOp)
    (sd0 se0 : MachineState)
    (heq : StateObsEq sd0 se0)
    (htrace : CertifiedTrace ctx ops sd0)
    (hcmp : se0.tel.cmpRcCount + se0.tel.totalElisions ≤ sd0.tel.cmpRcCount + sd0.tel.totalElisions)
    (hbr  : se0.tel.branchCount ≤ sd0.tel.branchCount) :
    let sd := execDynamic ctx ops sd0
    let se := execElided  ctx ops se0
    StateObsEq sd se ∧
    se.tel.cmpRcCount + se.tel.totalElisions ≤ sd.tel.cmpRcCount + sd.tel.totalElisions ∧
    se.tel.branchCount ≤ sd.tel.branchCount := by
  induction htrace generalizing se0 with
  | nil s =>
      exact ⟨heq, hcmp, hbr⟩
  | cons op rest s hcert hrest ih =>
      have hcert_se : PlanCertifiedAt ctx op se0 := hcert.obsEq heq
      have hstep := step_certified_sound ctx op se0 hcert_se
      rcases hstep with ⟨hobs_step, hcmp_step, hbr_step, htot_le⟩
      have hdyn_eq := stepDynamic_respects_obsEq ctx op heq
      have hobs_next : StateObsEq (stepDynamic ctx op s) (stepElided ctx op se0) :=
        hdyn_eq.trans hobs_step
      have htd := stepDynamic_tel_delta ctx op heq
      rcases htd with ⟨hcmp_delta, hcmp_s_le, hcmp_se_le, hbr_delta, hbr_s_le, hbr_se_le⟩
      have htot_dyn_eq := stepDynamic_preserves_totalElisions ctx op s
      exact ih (stepElided ctx op se0) hobs_next (by omega) (by omega)

/-- Master multi-step soundness theorem starting from a single state `s`:
    `execElided ctx ops s` is observably identical to `execDynamic ctx ops s` and
    satisfies the exact RC-check elision accounting inequality. -/
theorem exec_certified_trace_sound (ctx : UmpElideCtx) (ops : List UmpOp) (s : MachineState)
    (htrace : CertifiedTrace ctx ops s) :
    let sd := execDynamic ctx ops s
    let se := execElided  ctx ops s
    StateObsEq sd se ∧
    se.tel.cmpRcCount + se.tel.totalElisions ≤ sd.tel.cmpRcCount + sd.tel.totalElisions ∧
    se.tel.branchCount ≤ sd.tel.branchCount :=
  exec_certified_trace_sound_gen ctx ops s s (StateObsEq.refl s) htrace (Nat.le_refl _) (Nat.le_refl _)

/-! ### Unique-Mutation-Path Preservation & Arbitrary `n`-Step Mutation Chain Soundness -/

/-- Fresh `allocBuf` establishes `UniquelyOwnedNonEscaping` on `dst`, while preserving
    `HeapWellFormed` and `RegsValid`. -/
theorem allocBuf_establishes_unique_non_escaping (ctx : UmpElideCtx) (dst : VReg)
    (init : List Int) (child : Option Addr) (s : MachineState)
    (hf : s.fault = .none) (hwf : HeapWellFormed s) (hrv : RegsValid s) :
    let s' := stepDynamic ctx (.allocBuf dst init child) s
    UniquelyOwnedNonEscaping s' dst s.nextAddr ∧
    HeapWellFormed s' ∧
    RegsValid s' ∧
    s'.fault = .none := by
  dsimp only
  have hne : (s.fault != .none) = false := by simp [hf]
  simp only [stepDynamic, hne, Bool.false_eq_true, ↓reduceIte, stepCommon]
  refine ⟨?_, ?_, ?_, hf⟩
  · refine ⟨by simp [regSet], ?_, ?_⟩
    · exact ⟨{ live := true, rc := 1, storage := .heapOwned,
               buf := init, escaped := false, child := child },
             by simp [heapSet], rfl, rfl, rfl, rfl⟩
    · intro r' hne' hptr
      simp only [regSet, hne', ↓reduceIte] at hptr
      have hlt := hrv r' s.nextAddr hptr
      exact Nat.lt_irrefl _ hlt
  · refine ⟨?_, ?_, ?_⟩
    · intro a c hc
      by_cases ha : a = s.nextAddr
      · subst ha; exact Nat.lt_succ_self _
      · simp only [heapSet, ha, ↓reduceIte] at hc
        exact Nat.lt_succ_of_lt (hwf.addrBound a c hc)
    · intro a c hc hlive
      by_cases ha : a = s.nextAddr
      · simp only [heapSet, ha, ↓reduceIte] at hc
        injection hc with hEq; subst hEq; exact Nat.zero_lt_one
      · simp only [heapSet, ha, ↓reduceIte] at hc
        exact hwf.livePosRc a c hc hlive
    · intro a c hc hdead
      by_cases ha : a = s.nextAddr
      · simp only [heapSet, ha, ↓reduceIte] at hc
        injection hc with hEq; subst hEq; simp at hdead
      · simp only [heapSet, ha, ↓reduceIte] at hc
        exact hwf.deadZeroRc a c hc hdead
  · intro r a hr
    by_cases hreq : r = dst
    · simp only [regSet, hreq, ↓reduceIte] at hr
      injection hr with hEq; subst hEq; exact Nat.lt_succ_self _
    · simp only [regSet, hreq, ↓reduceIte] at hr
      exact Nat.lt_succ_of_lt (hrv r a hr)

/-- In-place `cowWrite` on a uniquely-owned non-escaping buffer preserves
    `UniquelyOwnedNonEscaping`, `HeapWellFormed`, `RegsValid`, and exact `buf.length`
    whenever `idx < c.buf.length`. -/
theorem cowWrite_preserves_unique_non_escaping (ctx : UmpElideCtx) (ptr : VReg)
    (idx : Nat) (val : Int) (plan : UmpNodeElision) (s : MachineState) (a : Addr)
    (hf : s.fault = .none) (hwf : HeapWellFormed s) (hrv : RegsValid s)
    (hu : UniquelyOwnedNonEscaping s ptr a)
    (hinb : ∀ c, s.heap a = some c → idx < c.buf.length) :
    let s' := stepDynamic ctx (.cowWrite ptr idx val plan) s
    UniquelyOwnedNonEscaping s' ptr a ∧
    HeapWellFormed s' ∧
    RegsValid s' ∧
    s'.fault = .none := by
  dsimp only
  obtain ⟨c, hc, hlive, hrc, hst, hesc⟩ := hu.cellEx
  have hptr := hu.regIsPtr
  have hlt : idx < c.buf.length := hinb c hc
  have hbw : bufWrite c.buf idx val = some (c.buf.set idx val) := by
    simp [bufWrite, hlt]
  have hne : (s.fault != .none) = false := by simp [hf]
  have hrcb : (c.rc == 1) = true := by simp [hrc]
  have hnl : (!c.live) = false := by simp [hlive]
  simp only [stepDynamic, hne, Bool.false_eq_true, ↓reduceIte,
             execCowWriteDynamic, hptr, hc, hnl, hrcb, hbw]
  refine ⟨?_, ?_, ?_, hf⟩
  · refine ⟨hptr, ?_, hu.noAlias⟩
    exact ⟨{ c with buf := c.buf.set idx val }, by simp [heapSet], hlive, hrc, hst, hesc⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x cx hcx
      by_cases hx : x = a
      · subst hx; exact hwf.addrBound x c hc
      · simp only [heapSet, hx, ↓reduceIte] at hcx
        exact hwf.addrBound x cx hcx
    · intro x cx hcx hxl
      by_cases hx : x = a
      · subst hx; simp only [heapSet, ↓reduceIte] at hcx
        injection hcx with hEq; subst hEq; dsimp only; omega
      · simp only [heapSet, hx, ↓reduceIte] at hcx
        exact hwf.livePosRc x cx hcx hxl
    · intro x cx hcx hxd
      by_cases hx : x = a
      · subst hx; simp only [heapSet, ↓reduceIte] at hcx
        injection hcx with hEq; subst hEq; dsimp only at hxd; simp [hlive] at hxd
      · simp only [heapSet, hx, ↓reduceIte] at hcx
        exact hwf.deadZeroRc x cx hcx hxd
  · exact hrv

/-- Reading an unboxed `Int` from a buffer into a register `dst ≠ ptr` preserves
    `UniquelyOwnedNonEscaping` on `ptr`. -/
theorem readBuf_preserves_unique_non_escaping (ctx : UmpElideCtx) (dst src : VReg)
    (idx : Nat) (s : MachineState) (ptr : VReg) (a : Addr)
    (hf : s.fault = .none) (hne : dst ≠ ptr)
    (hu : UniquelyOwnedNonEscaping s ptr a) :
    let s' := stepDynamic ctx (.readBuf dst src idx) s
    s'.fault = .none → UniquelyOwnedNonEscaping s' ptr a := by
  dsimp only
  intro hf'
  simp only [stepDynamic, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon] at hf' ⊢
  cases hreg : s.regs src with
  | vNull => simp [hreg] at hf'
  | vInt _ => simp [hreg] at hf'
  | vPtr aSrc =>
      simp only [hreg] at hf' ⊢
      cases hcell : s.heap aSrc with
      | none => simp [hcell] at hf'
      | some c =>
          simp only [hcell] at hf' ⊢
          by_cases hl : (!c.live) = true
          · simp [hl] at hf'
          · simp only [hl] at hf' ⊢
            cases hbr : bufRead c.buf idx with
            | none => simp [hbr] at hf'
            | some v =>
                refine ⟨?_, hu.cellEx, ?_⟩
                · simp [regSet, Ne.symm hne, hu.regIsPtr]
                · intro r' hr'
                  by_cases hrd : r' = dst
                  · subst hrd; simp [regSet]
                  · simp [regSet, hrd]; exact hu.noAlias r' hr'

/-- Pure scalar addition into `dst ≠ ptr` preserves `UniquelyOwnedNonEscaping` on `ptr`. -/
theorem pureAdd_preserves_unique_non_escaping (ctx : UmpElideCtx) (dst r1 r2 : VReg)
    (s : MachineState) (ptr : VReg) (a : Addr)
    (hf : s.fault = .none) (hne : dst ≠ ptr)
    (hu : UniquelyOwnedNonEscaping s ptr a) :
    UniquelyOwnedNonEscaping (stepDynamic ctx (.pureAdd dst r1 r2) s) ptr a := by
  simp only [stepDynamic, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stepCommon]
  refine ⟨by simp [regSet, Ne.symm hne, hu.regIsPtr], hu.cellEx, ?_⟩
  intro r' hr'
  by_cases hrd : r' = dst
  · subst hrd; simp [regSet]
  · simp [regSet, hrd]; exact hu.noAlias r' hr'

/-- A `cowWrite` mutation chain of arbitrary length `n` on a uniquely-owned non-escaping buffer
    (with in-bounds writes) is a valid `CertifiedTrace` and preserves `UniquelyOwnedNonEscaping`
    throughout the entire chain! -/
def mkCowChain (ptr : VReg) (plan : UmpNodeElision) : List (Nat × Int) → List UmpOp
  | [] => []
  | (idx, val) :: rest => .cowWrite ptr idx val plan :: mkCowChain ptr plan rest

theorem cowChain_certified_and_sound (ctx : UmpElideCtx) (ptr : VReg) (plan : UmpNodeElision)
    (writes : List (Nat × Int)) (s : MachineState) (a : Addr) (len : Nat)
    (hf : s.fault = .none) (hwf : HeapWellFormed s) (hrv : RegsValid s)
    (hu : UniquelyOwnedNonEscaping s ptr a)
    (hlen : ∀ c, s.heap a = some c → c.buf.length = len)
    (hbounds : ∀ p ∈ writes, p.1 < len) :
    CertifiedTrace ctx (mkCowChain ptr plan writes) s ∧
    let sd := execDynamic ctx (mkCowChain ptr plan writes) s
    let se := execElided  ctx (mkCowChain ptr plan writes) s
    StateObsEq sd se ∧
    UniquelyOwnedNonEscaping sd ptr a ∧
    sd.fault = .none := by
  induction writes generalizing s with
  | nil =>
      exact ⟨CertifiedTrace.nil s, StateObsEq.refl s, hu, hf⟩
  | cons p rest ih =>
      rcases p with ⟨idx, val⟩
      have hidx : idx < len := hbounds (idx, val) (List.Mem.head _)
      have hinb : ∀ c, s.heap a = some c → idx < c.buf.length := by
        intro c hc; rw [hlen c hc]; exact hidx
      have hcert1 : PlanCertifiedAt ctx (.cowWrite ptr idx val plan) s := fun _ => ⟨a, hu⟩
      have hpres := cowWrite_preserves_unique_non_escaping ctx ptr idx val plan s a hf hwf hrv hu hinb
      rcases hpres with ⟨hu', hwf', hrv', hf'⟩
      have hlen' : ∀ c, (stepDynamic ctx (.cowWrite ptr idx val plan) s).heap a = some c →
          c.buf.length = len := by
        obtain ⟨c0, hc0, hlive0, hrc0, _, _⟩ := hu.cellEx
        have hptr := hu.regIsPtr
        have hbw : bufWrite c0.buf idx val = some (c0.buf.set idx val) := by
          simp [bufWrite, hinb c0 hc0]
        intro c hc
        simp only [stepDynamic, hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                   execCowWriteDynamic, hptr, hc0, hlive0, Bool.not_true, hrc0,
                   beq_self_eq_true, hbw, heapSet] at hc
        injection hc with hEq; subst hEq
        simpa using hlen c0 hc0
      have hrest_bounds : ∀ q ∈ rest, q.1 < len := fun q hq => hbounds q (List.Mem.tail _ hq)
      have hrec := ih (stepDynamic ctx (.cowWrite ptr idx val plan) s) hf' hwf' hrv' hu' hlen' hrest_bounds
      rcases hrec with ⟨htrace_rest, _, hu_end, hf_end⟩
      have htrace_all : CertifiedTrace ctx (mkCowChain ptr plan ((idx, val) :: rest)) s :=
        CertifiedTrace.cons _ _ s hcert1 htrace_rest
      have hsound := exec_certified_trace_sound ctx (mkCowChain ptr plan ((idx, val) :: rest)) s htrace_all
      exact ⟨htrace_all, hsound.1, hu_end, hf_end⟩

/-- Full lifecycle theorem for a non-escaping uniquely-owned buffer:
    `allocBuf` → `n` elided `cowWrite`s → elided `Unique` `dropOp` is a certified trace
    whose elided execution is observably identical to full dynamic Perceus, frees the buffer
    with zero leaks (`live = false`, `rc = 0`), and achieves **0** RC checks and **0** RC branches! -/
theorem unique_mutation_lifecycle_sound (ctx : UmpElideCtx) (ptr : VReg)
    (init : List Int) (writes : List (Nat × Int))
    (hcertV : ctx.certValid = true) (hnc : ctx.inCrypto = false)
    (hnst : ctx.stackExcluded ptr = false) (hnct : ctx.ctVids ptr = false)
    (hnat : ctx.atomicVids ptr = false) (hnnw : ctx.nonWordVids ptr = false)
    (hnrs : (ctx.restituteEnabled && ctx.restituteGuarded ptr) = false)
    (hbounds : ∀ p ∈ writes, p.1 < init.length) :
    let plan : UmpNodeElision := { elideCowCheck := true }
    let prog : List UmpOp :=
      [.allocBuf ptr init none] ++ mkCowChain ptr plan writes ++ [.dropOp ptr 0 1 0]
    let sd := execDynamic ctx prog initState
    let se := execElided  ctx prog initState
    StateObsEq sd se ∧
    sd.fault = .none ∧
    se.fault = .none ∧
    (∃ c, se.heap 0 = some c ∧ c.live = false ∧ c.rc = 0) ∧
    se.tel.cmpRcCount = 0 ∧
    se.tel.branchCount = 0 := by
  intro plan prog
  have hnb : isElisionBlocked ctx ptr = false := by
    simp [isElisionBlocked, hcertV, hnc, hnst, hnct, hnat, hnnw, hnrs]
  have hcow_el : canElideCow ctx plan ptr = true := by
    simp [canElideCow, hnb, plan]
  have hdrop_el : effectiveDropKind ctx 1 0 0 ptr = .unique := by
    simp [effectiveDropKind, hnb, classifyDropKind, hnc, maskHasBit, maxDropMaskSlots]
  have halloc := allocBuf_establishes_unique_non_escaping ctx ptr init none initState
    rfl initState_heapWellFormed initState_regsValid
  rcases halloc with ⟨hu1, hwf1, hrv1, hf1⟩
  have hlen1 : ∀ c, (stepDynamic ctx (.allocBuf ptr init none) initState).heap 0 = some c →
      c.buf.length = init.length := by
    intro c hc
    simp [stepDynamic, stepCommon, initState, heapSet] at hc
    subst hc; rfl
  have hchain := cowChain_certified_and_sound ctx ptr plan writes
    (stepDynamic ctx (.allocBuf ptr init none) initState) 0 init.length
    hf1 hwf1 hrv1 hu1 hlen1 hbounds
  rcases hchain with ⟨htrace_chain, _, hu_after, hf_after⟩
  have htrace_drop : CertifiedTrace ctx [.dropOp ptr 0 1 0]
      (execDynamic ctx (mkCowChain ptr plan writes) (stepDynamic ctx (.allocBuf ptr init none) initState)) :=
    CertifiedTrace.cons _ [] _ ⟨fun _ => ⟨0, hu_after⟩, fun hsh => by rw [hdrop_el] at hsh; cases hsh⟩
      (CertifiedTrace.nil _)
  -- Helper: appending two CertifiedTraces
  have append_trace : ∀ (l1 l2 : List UmpOp) (st : MachineState),
      CertifiedTrace ctx l1 st → CertifiedTrace ctx l2 (execDynamic ctx l1 st) →
      CertifiedTrace ctx (l1 ++ l2) st := by
    intro l1 l2 st h1 h2
    induction h1 with
    | nil s0 => exact h2
    | cons op rest s0 hc hr ih => exact CertifiedTrace.cons op (rest ++ l2) s0 hc (ih h2)
  have htrace_all : CertifiedTrace ctx prog initState := by
    show CertifiedTrace ctx ([.allocBuf ptr init none] ++ mkCowChain ptr plan writes ++ [.dropOp ptr 0 1 0]) initState
    rw [List.append_assoc]
    exact CertifiedTrace.cons _ _ initState trivial (append_trace (mkCowChain ptr plan writes) [.dropOp ptr 0 1 0] _ htrace_chain htrace_drop)
  have hsound := exec_certified_trace_sound ctx prog initState htrace_all
  -- Show final cell is freed (`live = false`, `rc = 0`) and `fault = .none`
  have hsd_eq : execDynamic ctx prog initState =
      stepDynamic ctx (.dropOp ptr 0 1 0)
        (execDynamic ctx (mkCowChain ptr plan writes) (stepDynamic ctx (.allocBuf ptr init none) initState)) := by
    simp [prog, execDynamic_append, execDynamic]
  obtain ⟨cEnd, hcEnd, hliveEnd, hrcEnd, hstEnd, _⟩ := hu_after.cellEx
  have hptrEnd := hu_after.regIsPtr
  have hsd_final :
      (execDynamic ctx prog initState).fault = .none ∧
      ∃ c, (execDynamic ctx prog initState).heap 0 = some c ∧ c.live = false ∧ c.rc = 0 := by
    rw [hsd_eq]
    generalize execDynamic ctx (mkCowChain ptr plan writes)
      (stepDynamic ctx (.allocBuf ptr init none) initState) = sMid at hf_after hptrEnd hcEnd ⊢
    have hneM : (sMid.fault != .none) = false := by simp [hf_after]
    have hnlM : (!cEnd.live) = false := by simp [hliveEnd]
    have hstM : (cEnd.storage == .stackResident) = false := by simp [hstEnd]
    have hleM : cEnd.rc ≤ 1 := by omega
    simp only [stepDynamic, hneM, Bool.false_eq_true, ↓reduceIte,
               execDropDynamic, hptrEnd, hcEnd, hnlM, hstM, hleM]
    exact ⟨hf_after, { cEnd with live := false, rc := 0 }, by simp [heapSet], rfl, rfl⟩
  -- Show elided execution has `cmpRcCount = 0` and `branchCount = 0`
  have hse_zero_tel :
      (execElided ctx prog initState).tel.cmpRcCount = 0 ∧
      (execElided ctx prog initState).tel.branchCount = 0 := by
    have hchain_zero : ∀ (ws : List (Nat × Int)) (s0 : MachineState),
        s0.fault = .none → UniquelyOwnedNonEscaping s0 ptr 0 →
        (∀ c, s0.heap 0 = some c → c.buf.length = init.length) →
        (∀ p ∈ ws, p.1 < init.length) →
        s0.tel.cmpRcCount = 0 → s0.tel.branchCount = 0 →
        (execElided ctx (mkCowChain ptr plan ws) s0).tel.cmpRcCount = 0 ∧
        (execElided ctx (mkCowChain ptr plan ws) s0).tel.branchCount = 0 ∧
        (execElided ctx (mkCowChain ptr plan ws) s0).fault = .none ∧
        UniquelyOwnedNonEscaping (execElided ctx (mkCowChain ptr plan ws) s0) ptr 0 := by
      intro ws
      induction ws with
      | nil =>
          intro s0 hf0 hu0 _ _ hcmp0 hbr0
          exact ⟨hcmp0, hbr0, hf0, hu0⟩
      | cons p rest ih =>
          intro s0 hf0 hu0 hlen0 hb0 hcmp0 hbr0
          rcases p with ⟨idx, val⟩
          obtain ⟨c0, hc0, hl0, hrc0, hst0, hesc0⟩ := hu0.cellEx
          have hptr0 := hu0.regIsPtr
          have hidx0 : idx < c0.buf.length := by
            rw [hlen0 c0 hc0]; exact hb0 (idx, val) (List.Mem.head _)
          have hbw0 : bufWrite c0.buf idx val = some (c0.buf.set idx val) := by
            simp [bufWrite, hidx0]
          have hstep1 := step_cowWrite_elision_sound ctx ptr idx val plan s0 hf0 hcow_el ⟨0, hu0⟩
          have hstep_se : stepElided ctx (.cowWrite ptr idx val plan) s0 =
              let s1 := runPoisonAssert ctx 0 c0 s0
              { s1 with
                heap := heapSet s1.heap 0 (some { c0 with buf := c0.buf.set idx val })
                tel  := { s1.tel with cowElisions := s1.tel.cowElisions + 1 } } := by
            simp only [stepElided, hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                       hcow_el, execCowWriteElided, hptr0, hc0, hl0, Bool.not_true, hst0, hbw0]
            by_cases hp : ctx.poisonAssert = true
            · simp [runPoisonAssert, hp, hl0, hrc0, hst0, hf0]
            · simp [runPoisonAssert, hp, hf0]
          have hpa := runPoisonAssert_unique_ok ctx 0 c0 s0 hl0 hrc0 hst0
          have hf1' : (stepElided ctx (.cowWrite ptr idx val plan) s0).fault = .none := by
            rw [hstep_se]; simp [← hpa.1.faultEq, hf0]
          have hcmp1' : (stepElided ctx (.cowWrite ptr idx val plan) s0).tel.cmpRcCount = 0 := by
            rw [hstep_se]; simp [hpa.2.2.1, hcmp0]
          have hbr1' : (stepElided ctx (.cowWrite ptr idx val plan) s0).tel.branchCount = 0 := by
            rw [hstep_se]; simp [hpa.2.2.2, hbr0]
          have hu1' : UniquelyOwnedNonEscaping (stepElided ctx (.cowWrite ptr idx val plan) s0) ptr 0 := by
            rw [hstep_se]
            refine ⟨by simp [← hpa.1.regsEq, hptr0], ?_, ?_⟩
            · exact ⟨{ c0 with buf := c0.buf.set idx val }, by simp [heapSet], hl0, hrc0, hst0, hesc0⟩
            · intro r' hr'
              simp only [← hpa.1.regsEq]
              exact hu0.noAlias r' hr'
          have hlen1' : ∀ c, (stepElided ctx (.cowWrite ptr idx val plan) s0).heap 0 = some c →
              c.buf.length = init.length := by
            intro c hc
            rw [hstep_se] at hc
            simp [heapSet] at hc
            subst hc; simpa using hlen0 c0 hc0
          exact ih _ hf1' hu1' hlen1' (fun q hq => hb0 q (List.Mem.tail _ hq)) hcmp1' hbr1'
    have hse_eq : execElided ctx prog initState =
        stepElided ctx (.dropOp ptr 0 1 0)
          (execElided ctx (mkCowChain ptr plan writes) (stepElided ctx (.allocBuf ptr init none) initState)) := by
      simp [prog, execElided_append, execElided]
    have halloc_eq : stepElided ctx (.allocBuf ptr init none) initState =
        stepDynamic ctx (.allocBuf ptr init none) initState := rfl
    rw [hse_eq, halloc_eq]
    have hc0 := hchain_zero writes (stepDynamic ctx (.allocBuf ptr init none) initState)
      hf1 hu1 hlen1 hbounds rfl rfl
    rcases hc0 with ⟨hcmp_c, hbr_c, hf_c, hu_c⟩
    have hdrop_s := step_dropOp_unique_elision_sound ctx ptr 0 1 0 _ hf_c hdrop_el ⟨0, hu_c⟩
    exact ⟨by omega, by omega⟩
  refine ⟨hsound.1, hsd_final.1, ?_, ?_, hse_zero_tel.1, hse_zero_tel.2⟩
  · rw [← hsound.1.faultEq]; exact hsd_final.1
  · obtain ⟨c, hc, hcl, hcrc⟩ := hsd_final.2
    exact ⟨c, by rw [← hsound.1.heapEq]; exact hc, hcl, hcrc⟩


/-! ============================================================================
    PART 5: STATIC NON-ESCAPE UNIQUE-MUTATION-PATH VERIFIER & DROP-LIST LOWERING
    ============================================================================ -/

/-- Abstract ownership lattice tracked by the static non-escape verifier. -/
inductive AbsOwn where
  | unknown           : AbsOwn
  | uniqueNonEscaping : AbsOwn
  | knownShared       : AbsOwn
  | scalar            : AbsOwn
  deriving DecidableEq, Repr, BEq

/-- Abstract register ownership environment. -/
abbrev AbsEnv := VReg → AbsOwn

/-- Empty abstract environment (all registers `unknown`). -/
def emptyAbsEnv : AbsEnv := fun _ => .unknown

/-- Functional update on `AbsEnv`. -/
def absEnvSet (env : AbsEnv) (r : VReg) (o : AbsOwn) : AbsEnv :=
  fun r' => if r' = r then o else env r'

/-- Demote a register to `unknown`. -/
def absEnvKill (env : AbsEnv) (r : VReg) : AbsEnv :=
  absEnvSet env r .unknown

/-- Demote all `uniqueNonEscaping` registers except `keep` (conservative aliasing barrier). -/
def absEnvDemoteAllUnique (env : AbsEnv) : AbsEnv :=
  fun r => match env r with
    | .uniqueNonEscaping => .unknown
    | o => o

/-- Semantic soundness of `env` at runtime state `s`:
    - `env r = .uniqueNonEscaping` implies `∃ a, UniquelyOwnedNonEscaping s r a`.
    - `env r = .knownShared` implies `∃ a, KnownSharedHeapCell s r a`. -/
structure EnvSound (s : MachineState) (env : AbsEnv) : Prop where
  uniqueSound : ∀ r, env r = .uniqueNonEscaping → ∃ a, UniquelyOwnedNonEscaping s r a
  sharedSound : ∀ r, env r = .knownShared → ∃ a, KnownSharedHeapCell s r a

theorem emptyAbsEnv_sound (s : MachineState) : EnvSound s emptyAbsEnv where
  uniqueSound := by intro r h; cases h
  sharedSound := by intro r h; cases h

/-- Static single-operation verifier matching `ump_elide.zed` / `ssa_ump_elide.zed`:
    returns `some env'` iff every enabled elision flag on `op` is justified by `env`,
    and conservatively updates `env` for the post-state. -/
def verifyOp (ctx : UmpElideCtx) (env : AbsEnv) (op : UmpOp) : Option AbsEnv :=
  match op with
  | .allocBuf dst _ _ =>
      some (absEnvSet env dst .uniqueNonEscaping)
  | .readBuf dst _ _ =>
      some (absEnvSet env dst .scalar)
  | .pureAdd dst _ _ =>
      some (absEnvSet env dst .scalar)
  | .cowWrite ptr _ _ plan =>
      if canElideCow ctx plan ptr then
        if env ptr = .uniqueNonEscaping then some env else none
      else
        some (absEnvKill env ptr)
  | .tryReuse dst src _ _ plan =>
      if canElideReuse ctx plan src then
        if env src = .uniqueNonEscaping then
          some (absEnvSet (absEnvKill env src) dst .uniqueNonEscaping)
        else none
      else
        some (absEnvSet (absEnvKill env src) dst .unknown)
  | .dismantleTake dst agg plan =>
      if canElideDismantle ctx plan agg then
        if env agg = .uniqueNonEscaping then
          some (absEnvSet env dst .unknown)
        else none
      else
        some (absEnvSet env dst .unknown)
  | .dropOp ptr slotIdx uMask sMask =>
      match effectiveDropKind ctx uMask sMask slotIdx ptr with
      | .unique =>
          if env ptr = .uniqueNonEscaping then
            some (absEnvKill env ptr)
          else none
      | .shared =>
          if env ptr = .knownShared then
            some (absEnvKill (absEnvDemoteAllUnique env) ptr)
          else none
      | .dynamic =>
          some (absEnvKill (absEnvDemoteAllUnique env) ptr)
  | .dupOp dst src =>
      some (absEnvSet (absEnvKill env src) dst .unknown)
  | .escapeOp src =>
      some (absEnvKill env src)

/-- Static whole-program verifier over a sequence of UMP ops. -/
def verifyProg (ctx : UmpElideCtx) (env : AbsEnv) : List UmpOp → Option AbsEnv
  | [] => some env
  | op :: rest =>
      match verifyOp ctx env op with
      | none => none
      | some env' => verifyProg ctx env' rest

/-- Soundness of single-step static verification: whenever `verifyOp ctx env op = some env'`
    and `EnvSound s env`, the runtime state `s` satisfies `PlanCertifiedAt ctx op s`! -/
theorem verifyOp_certifies (ctx : UmpElideCtx) (env env' : AbsEnv) (op : UmpOp) (s : MachineState)
    (hsound : EnvSound s env)
    (hver : verifyOp ctx env op = some env') :
    PlanCertifiedAt ctx op s := by
  cases op with
  | allocBuf _ _ _ => trivial
  | readBuf _ _ _ => trivial
  | pureAdd _ _ _ => trivial
  | dupOp _ _ => trivial
  | escapeOp _ => trivial
  | cowWrite ptr idx val plan =>
      intro hel
      simp only [verifyOp, hel, ↓reduceIte] at hver
      cases hq : env ptr with
      | uniqueNonEscaping => exact hsound.uniqueSound ptr hq
      | unknown => simp [hq] at hver
      | knownShared => simp [hq] at hver
      | scalar => simp [hq] at hver
  | tryReuse dst src newInit newChild plan =>
      intro hel
      simp only [verifyOp, hel, ↓reduceIte] at hver
      cases hq : env src with
      | uniqueNonEscaping => exact hsound.uniqueSound src hq
      | unknown => simp [hq] at hver
      | knownShared => simp [hq] at hver
      | scalar => simp [hq] at hver
  | dismantleTake dst agg plan =>
      intro hel
      simp only [verifyOp, hel, ↓reduceIte] at hver
      cases hq : env agg with
      | uniqueNonEscaping => exact hsound.uniqueSound agg hq
      | unknown => simp [hq] at hver
      | knownShared => simp [hq] at hver
      | scalar => simp [hq] at hver
  | dropOp ptr slotIdx uMask sMask =>
      refine ⟨?_, ?_⟩
      · intro hu
        simp only [verifyOp, hu] at hver
        cases hq : env ptr with
        | uniqueNonEscaping => exact hsound.uniqueSound ptr hq
        | unknown => simp [hq] at hver
        | knownShared => simp [hq] at hver
        | scalar => simp [hq] at hver
      · intro hs
        simp only [verifyOp, hs] at hver
        cases hq : env ptr with
        | knownShared => exact hsound.sharedSound ptr hq
        | unknown => simp [hq] at hver
        | uniqueNonEscaping => simp [hq] at hver
        | scalar => simp [hq] at hver

/-- Region/node drop-list lowering matching `emit_ump_drops_for_mask` in `ump_elide.zed`:
    maps each `(slotIdx, ptr)` pair into a `dropOp` carrying the region's `uMask` and `sMask`. -/
def lowerDropList (uMask sMask : Nat) (slots : List (SlotIdx × VReg)) : List UmpOp :=
  slots.map fun p => .dropOp p.2 p.1 uMask sMask

/-- Under `@cryptosafe` (`ctx.inCrypto = true`), `lowerDropList` executes identically to
    full dynamic Perceus (including exact telemetry: 0 elisions, exact `cmpRcCount`/`branchCount`). -/
theorem lowerDropList_inCrypto_eq_dynamic (ctx : UmpElideCtx) (uMask sMask : Nat)
    (slots : List (SlotIdx × VReg)) (s : MachineState)
    (hcrypto : ctx.inCrypto = true) :
    execElided ctx (lowerDropList uMask sMask slots) s =
      execDynamic ctx (lowerDropList uMask sMask slots) s :=
  execElided_inCrypto_eq_dynamic ctx (lowerDropList uMask sMask slots) s hcrypto

/-- Under an invalid/absent UMP-6 certificate (`ctx.certValid = false`), `lowerDropList`
    fails closed and executes identically to full dynamic Perceus. -/
theorem lowerDropList_certInvalid_eq_dynamic (ctx : UmpElideCtx) (uMask sMask : Nat)
    (slots : List (SlotIdx × VReg)) (s : MachineState)
    (hinv : ctx.certValid = false) :
    execElided ctx (lowerDropList uMask sMask slots) s =
      execDynamic ctx (lowerDropList uMask sMask slots) s :=
  execElided_invalidCert_eq_dynamic ctx (lowerDropList uMask sMask slots) s hinv

/-- Every slot at index `≥ 62` (`maxDropMaskSlots`) in `lowerDropList` is guaranteed to
    classify as `.dynamic` regardless of `uMask` or `sMask`. -/
theorem lowerDropList_high_slot_dynamic (ctx : UmpElideCtx) (uMask sMask : Nat)
    (slotIdx : SlotIdx) (ptr : VReg) (hge : maxDropMaskSlots ≤ slotIdx) :
    effectiveDropKind ctx uMask sMask slotIdx ptr = .dynamic := by
  unfold effectiveDropKind
  by_cases hb : isElisionBlocked ctx ptr = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact classifyDropKind_oob uMask sMask slotIdx ctx.inCrypto hge


/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES (10 STRICT GUARDS)
    ============================================================================ -/

/-- Standard certified context with all elisions enabled and poison-assert disabled. -/
def stdCertCtx : UmpElideCtx :=
  { certValid := true, inCrypto := false, poisonAssert := false }

/-- Standard certified context with `ZED_RT_ASSERT_UNIQUE` poison-assert enabled. -/
def poisonCertCtx : UmpElideCtx :=
  { certValid := true, inCrypto := false, poisonAssert := true }

/-- Standard context with `@cryptosafe` active. -/
def cryptoCertCtx : UmpElideCtx :=
  { certValid := true, inCrypto := true, poisonAssert := false }

/-- Helper state with a single live shared heap buffer (`rc = 2`) aliased by `r0` and `r1`. -/
def sharedBufState : MachineState :=
  let c : BufCell :=
    { live := true, rc := 2, storage := .heapOwned,
      buf := [10, 20], escaped := false, child := none }
  { heap := heapSet (fun _ => none) 0 (some c)
    regs := regSet (regSet (fun _ => .vNull) 0 (.vPtr 0)) 1 (.vPtr 0)
    nextAddr := 1
    fault := .none
    tel := {} }

/-- Helper state with a single live unique heap buffer (`rc = 1`) held solely by `r0`. -/
def uniqueBufState : MachineState :=
  let c : BufCell :=
    { live := true, rc := 1, storage := .heapOwned,
      buf := [10, 20], escaped := false, child := none }
  { heap := heapSet (fun _ => none) 0 (some c)
    regs := regSet (fun _ => .vNull) 0 (.vPtr 0)
    nextAddr := 1
    fault := .none
    tel := {} }

/-- Helper state with a live stack-resident (`STACK_UNIQ_RC`) buffer held by `r0`. -/
def stackBufState : MachineState :=
  let c : BufCell :=
    { live := true, rc := 1, storage := .stackResident,
      buf := [10, 20], escaped := false, child := none }
  { heap := heapSet (fun _ => none) 0 (some c)
    regs := regSet (fun _ => .vNull) 0 (.vPtr 0)
    nextAddr := 1
    fault := .none
    tel := {} }

/-- Helper state with a shared aggregate (`rc = 2`, addr 0) pointing to a live child (addr 1, `rc = 1`). -/
def sharedAggState : MachineState :=
  let childCell : BufCell :=
    { live := true, rc := 1, storage := .heapOwned,
      buf := [99], escaped := false, child := none }
  let aggCell : BufCell :=
    { live := true, rc := 2, storage := .heapOwned,
      buf := [1], escaped := false, child := some 1 }
  { heap := heapSet (heapSet (fun _ => none) 0 (some aggCell)) 1 (some childCell)
    regs := regSet (regSet (fun _ => .vNull) 0 (.vPtr 0)) 1 (.vPtr 0)
    nextAddr := 2
    fault := .none
    tel := {} }

/-- Negative Control 1 (Uniqueness guard on CoW elision):
    Eliding the CoW check on a shared (`rc = 2`) buffer mutates addr 0 in place,
    corrupting alias `r1` and breaking `StateObsEq` against `stepDynamic` (which clones to addr 1). -/
theorem neg_ctrl_shared_cow_elision_corrupts_alias :
    let op := UmpOp.cowWrite 0 0 777 { elideCowCheck := true }
    ¬ StateObsEq (stepDynamic stdCertCtx op sharedBufState)
                 (stepElided  stdCertCtx op sharedBufState) := by
  intro op hobs
  have hnext := hobs.nextAddrEq
  simp [op, stepDynamic, stepElided, stdCertCtx, sharedBufState, canElideCow,
        isElisionBlocked, execCowWriteDynamic, execCowWriteElided, runPoisonAssert,
        regSet, heapSet, bufWrite] at hnext

/-- Negative Control 2 (Non-escape guard on CoW elision):
    After `escapeOp 0` (simulating closure capture / FFI / global escape, bumping `rc` to 2
    and marking `escaped = true`), eliding CoW on `r0` corrupts the escaped handle and
    diverges from `execDynamic`. -/
theorem neg_ctrl_escaped_buffer_cow_elision_unsound :
    let prog : List UmpOp :=
      [ .allocBuf 0 [10, 20] none
      , .escapeOp 0
      , .cowWrite 0 0 999 { elideCowCheck := true } ]
    ¬ StateObsEq (execDynamic stdCertCtx prog initState)
                 (execElided  stdCertCtx prog initState) := by
  intro prog hobs
  have hnext := hobs.nextAddrEq
  simp [prog, execDynamic, execElided, stepDynamic, stepElided, stepCommon, stdCertCtx,
        initState, canElideCow, isElisionBlocked, execCowWriteDynamic, execCowWriteElided,
        runPoisonAssert, regSet, heapSet, bufWrite] at hnext

/-- Negative Control 3 (Uniqueness guard on `TryReuse` elision):
    Eliding `TryReuse` on a shared (`rc = 2`) buffer overwrites the live shared buffer
    instead of allocating a fresh cell, breaking `StateObsEq`. -/
theorem neg_ctrl_shared_reuse_elision_corrupts_alias :
    let op := UmpOp.tryReuse 2 0 [42, 43] none { unconditionalReuse := true }
    ¬ StateObsEq (stepDynamic stdCertCtx op sharedBufState)
                 (stepElided  stdCertCtx op sharedBufState) := by
  intro op hobs
  have hnext := hobs.nextAddrEq
  simp [op, stepDynamic, stepElided, stdCertCtx, sharedBufState, canElideReuse,
        isElisionBlocked, execTryReuseDynamic, execTryReuseElided, runPoisonAssert,
        regSet, heapSet] at hnext

/-- Negative Control 4 (Uniqueness guard on `DismantleTake` elision):
    Eliding `DismantleTake` on a shared aggregate (`rc = 2`) skips `inc_rc` on child addr 1,
    leaving child `rc = 1` instead of `2` and breaking `StateObsEq`. -/
theorem neg_ctrl_shared_dismantle_elision_undercounts_rc :
    let op := UmpOp.dismantleTake 2 0 { unconditionalDismantle := true }
    ¬ StateObsEq (stepDynamic stdCertCtx op sharedAggState)
                 (stepElided  stdCertCtx op sharedAggState) := by
  intro op hobs
  have hh := hobs.heapEq 1
  simp [op, stepDynamic, stepElided, stdCertCtx, sharedAggState, canElideDismantle,
        isElisionBlocked, execDismantleDynamic, execDismantleElided, runPoisonAssert,
        incRcAddr, regSet, heapSet] at hh

/-- Negative Control 5 (Uniqueness guard on `Unique` drop):
    Emitting a `Unique` drop (`uMask = 1`) on a shared (`rc = 2`) buffer frees addr 0 while
    alias `r1` is still live, causing a subsequent `readBuf 2 1 0` to fault with
    `Fault.useAfterFree 0` while `execDynamic` succeeds with `Fault.none`. -/
theorem neg_ctrl_unique_drop_on_shared_causes_uaf :
    let prog : List UmpOp :=
      [ .dropOp 0 0 1 0
      , .readBuf 2 1 0 ]
    (execDynamic stdCertCtx prog sharedBufState).fault = .none ∧
    (execElided  stdCertCtx prog sharedBufState).fault = .useAfterFree 0 ∧
    ¬ StateObsEq (execDynamic stdCertCtx prog sharedBufState)
                 (execElided  stdCertCtx prog sharedBufState) := by
  intro prog
  refine ⟨?_, ?_, ?_⟩
  · simp [prog, execDynamic, stepDynamic, stepCommon, sharedBufState,
          execDropDynamic, regSet, heapSet, bufRead]
  · simp [prog, execElided, stepElided, stepCommon, stdCertCtx, sharedBufState,
          effectiveDropKind, isElisionBlocked, classifyDropKind, maskHasBit, maxDropMaskSlots,
          execDropUnique, runPoisonAssert, regSet, heapSet]
  · intro hobs
    have hf := hobs.faultEq
    simp [prog, execDynamic, execElided, stepDynamic, stepElided, stepCommon, stdCertCtx,
          sharedBufState, effectiveDropKind, isElisionBlocked, classifyDropKind, maskHasBit,
          maxDropMaskSlots, execDropDynamic, execDropUnique, runPoisonAssert,
          regSet, heapSet, bufRead] at hf

/-- Negative Control 6 (Sharedness `rc ≥ 2` guard on `KnownShared` drop):
    Emitting a `KnownShared` branchless `sub rc, 1` drop (`sMask = 1`) on a unique (`rc = 1`)
    buffer leaves `live = true` with `rc = 0`, leaking the buffer and violating `HeapWellFormed`. -/
theorem neg_ctrl_shared_drop_on_unique_leaks_and_breaks_wf :
    let op := UmpOp.dropOp 0 0 0 1
    ¬ HeapWellFormed (stepElided stdCertCtx op uniqueBufState) ∧
    ¬ StateObsEq (stepDynamic stdCertCtx op uniqueBufState)
                 (stepElided  stdCertCtx op uniqueBufState) := by
  intro op
  refine ⟨?_, ?_⟩
  · intro hwf
    have hpos := hwf.livePosRc 0
      { live := true, rc := 0, storage := .heapOwned, buf := [10, 20], escaped := false, child := none }
      (by simp [op, stepElided, stdCertCtx, uniqueBufState, effectiveDropKind,
                isElisionBlocked, classifyDropKind, maskHasBit, maxDropMaskSlots,
                execDropShared, regSet, heapSet])
      rfl
    dsimp only at hpos; omega
  · intro hobs
    have hh := hobs.heapEq 0
    simp [op, stepDynamic, stepElided, stdCertCtx, uniqueBufState, effectiveDropKind,
          isElisionBlocked, classifyDropKind, maskHasBit, maxDropMaskSlots,
          execDropDynamic, execDropShared, regSet, heapSet] at hh

/-- Negative Control 7 (`STACK_UNIQ_RC` / `stackExcluded` guard):
    Attempting a `Unique` heap drop on a `StorageClass.stackResident` buffer without setting
    `stackExcluded 0 = true` faults with `Fault.wrongStorage 0`, whereas `stepDynamic`
    succeeds cleanly. -/
theorem neg_ctrl_stack_resident_elision_wrong_storage :
    let op := UmpOp.dropOp 0 0 1 0
    (stepDynamic stdCertCtx op stackBufState).fault = .none ∧
    (stepElided  stdCertCtx op stackBufState).fault = .wrongStorage 0 ∧
    ¬ StateObsEq (stepDynamic stdCertCtx op stackBufState)
                 (stepElided  stdCertCtx op stackBufState) := by
  intro op
  refine ⟨?_, ?_, ?_⟩
  · simp [op, stepDynamic, stackBufState, execDropDynamic, regSet, heapSet]
  · simp [op, stepElided, stdCertCtx, stackBufState, effectiveDropKind, isElisionBlocked,
          classifyDropKind, maskHasBit, maxDropMaskSlots, execDropUnique, runPoisonAssert,
          regSet, heapSet]
  · intro hobs
    have hf := hobs.faultEq
    simp [op, stepDynamic, stepElided, stdCertCtx, stackBufState, effectiveDropKind,
          isElisionBlocked, classifyDropKind, maskHasBit, maxDropMaskSlots,
          execDropDynamic, execDropUnique, runPoisonAssert, regSet, heapSet] at hf

/-- Negative Control 8 (`@cryptosafe` constant-time telemetry guard):
    Bypassing `inCrypto = true` (comparing `stdCertCtx` vs `cryptoCertCtx` on a CoW write)
    strictly changes `cmpRcCount` and `branchCount`, violating constant-time instruction-stream
    invariance required by `@cryptosafe`. -/
theorem neg_ctrl_cryptosafe_bypass_diverges_telemetry :
    let op := UmpOp.cowWrite 0 0 55 { elideCowCheck := true }
    (stepElided cryptoCertCtx op uniqueBufState).tel.cmpRcCount ≠
      (stepElided stdCertCtx op uniqueBufState).tel.cmpRcCount ∧
    (stepElided cryptoCertCtx op uniqueBufState).tel.branchCount ≠
      (stepElided stdCertCtx op uniqueBufState).tel.branchCount := by
  intro op
  constructor <;>
    simp [op, stepElided, cryptoCertCtx, stdCertCtx, uniqueBufState, canElideCow,
          isElisionBlocked, execCowWriteDynamic, execCowWriteElided, runPoisonAssert,
          regSet, heapSet, bufWrite]

/-- Negative Control 9 (`ZED_RT_ASSERT_UNIQUE` runtime poison-assert trap):
    With `poisonAssert = true`, an uncertified CoW elision on a shared (`rc = 2`) buffer
    immediately traps with `Fault.assertUniqueFailed 0` and records `assertUniqueCalls = 1`. -/
theorem neg_ctrl_poison_assert_traps_unsound_elision :
    let op := UmpOp.cowWrite 0 0 777 { elideCowCheck := true }
    (stepElided poisonCertCtx op sharedBufState).fault = .assertUniqueFailed 0 ∧
    (stepElided poisonCertCtx op sharedBufState).tel.assertUniqueCalls = 1 := by
  intro op
  constructor <;>
    simp [op, stepElided, poisonCertCtx, sharedBufState, canElideCow, isElisionBlocked,
          execCowWriteElided, runPoisonAssert, regSet, heapSet]

/-- Negative Control 10 (62-slot bitmask boundary guard):
    Slot index `62` (`= maxDropMaskSlots`) MUST fail closed to `.dynamic` even when
    bit `62` (`2^62`) is set in `uniqueMask`. -/
theorem neg_ctrl_slot_index_ge_62_fails_closed :
    effectiveDropKind stdCertCtx (2 ^ 62) 0 62 0 = .dynamic ∧
    effectiveDropKind stdCertCtx (2 ^ 62) 0 62 0 ≠ .unique := by
  constructor
  · exact lowerDropList_high_slot_dynamic stdCertCtx (2 ^ 62) 0 62 0 (Nat.le_refl _)
  · rw [lowerDropList_high_slot_dynamic stdCertCtx (2 ^ 62) 0 62 0 (Nat.le_refl _)]
    intro h; cases h


/-! ============================================================================
    PART 7: EXECUTABLE POSITIVE WITNESSES & ZERO-TRUST KERNEL AXIOM AUDITS
    ============================================================================ -/

/-- Witness 1: Full 3-write non-escaping unique-mutation-path lifecycle under `poisonCertCtx`
    (`ZED_RT_ASSERT_UNIQUE` enabled):
    - 0 RC comparisons (`cmpRcCount = 0`) vs 4 dynamic comparisons
    - 0 RC branches (`branchCount = 0`) vs 4 dynamic branches
    - 3 CoW elisions + 1 Unique drop elision + 4 passing `assert_unique` checks
    - Zero faults and freed final cell (`live = false`, `rc = 0`). -/
theorem witness_unique_3write_lifecycle_poison_ok :
    let plan : UmpNodeElision := { elideCowCheck := true }
    let prog : List UmpOp :=
      [ .allocBuf 0 [1, 2, 3] none
      , .cowWrite 0 0 10 plan
      , .cowWrite 0 1 20 plan
      , .cowWrite 0 2 30 plan
      , .dropOp 0 0 1 0 ]
    let sd := execDynamic poisonCertCtx prog initState
    let se := execElided  poisonCertCtx prog initState
    sd.fault = .none ∧
    se.fault = .none ∧
    se.tel.cmpRcCount = 0 ∧
    sd.tel.cmpRcCount = 4 ∧
    se.tel.branchCount = 0 ∧
    sd.tel.branchCount = 4 ∧
    se.tel.cowElisions = 3 ∧
    se.tel.uniqueElisions = 1 ∧
    se.tel.assertUniqueCalls = 4 ∧
    se.heap 0 = some { live := false, rc := 0, storage := .heapOwned,
                       buf := [10, 20, 30], escaped := false, child := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [execDynamic, execElided, stepDynamic, stepElided, stepCommon, poisonCertCtx,
          initState, canElideCow, effectiveDropKind, isElisionBlocked, classifyDropKind,
          maskHasBit, maxDropMaskSlots, execCowWriteDynamic, execCowWriteElided,
          execDropDynamic, execDropUnique, runPoisonAssert, regSet, heapSet, bufWrite, Telemetry.zero]

/-- Witness 2: `TryReuse` + `DismantleTake` unique-path elision:
    allocates child (addr 0), allocates aggregate (addr 1) holding child 0, dismantles with
    elided `inc_rc`, reuses aggregate cell in place with 0 fallback allocations. -/
theorem witness_reuse_and_dismantle_elision :
    let prog : List UmpOp :=
      [ .allocBuf 1 [77] none
      , .allocBuf 0 [1, 2] (some 0)
      , .dismantleTake 2 0 { unconditionalDismantle := true }
      , .tryReuse 3 0 [9, 8] none { unconditionalReuse := true } ]
    let sd := execDynamic stdCertCtx prog initState
    let se := execElided  stdCertCtx prog initState
    sd.fault = .none ∧
    se.fault = .none ∧
    se.tel.dismantleElisions = 1 ∧
    se.tel.reuseElisions = 1 ∧
    se.tel.cmpRcCount = 0 ∧
    sd.tel.cmpRcCount = 2 ∧
    se.tel.branchCount = 0 ∧
    sd.tel.branchCount = 3 ∧
    se.tel.incRcCalls = 0 ∧
    se.tel.fallbackAllocs = 0 ∧
    se.nextAddr = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [execDynamic, execElided, stepDynamic, stepElided, stepCommon, stdCertCtx,
          initState, canElideDismantle, canElideReuse, isElisionBlocked,
          execDismantleDynamic, execDismantleElided, execTryReuseDynamic, execTryReuseElided,
          runPoisonAssert, regSet, heapSet, Telemetry.zero]

/-- Witness 3: `dupOp` → `KnownShared` drop (branchless `sub rc, 1`) → `Unique` drop
    (`zed_rt_drop_unique`): achieves 0 RC checks, 0 branches, 1 shared elision, 1 unique elision,
    and cleanly frees addr 0 (`live = false`, `rc = 0`). -/
theorem witness_shared_then_unique_drop :
    let prog : List UmpOp :=
      [ .allocBuf 0 [5, 6] none
      , .dupOp 1 0
      , .dropOp 1 1 0 2
      , .dropOp 0 0 1 0 ]
    let sd := execDynamic stdCertCtx prog initState
    let se := execElided  stdCertCtx prog initState
    sd.fault = .none ∧
    se.fault = .none ∧
    se.tel.sharedElisions = 1 ∧
    se.tel.uniqueElisions = 1 ∧
    se.tel.cmpRcCount = 0 ∧
    sd.tel.cmpRcCount = 2 ∧
    se.heap 0 = some { live := false, rc := 0, storage := .heapOwned,
                       buf := [5, 6], escaped := false, child := none } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [execDynamic, execElided, stepDynamic, stepElided, stepCommon, stdCertCtx,
          initState, effectiveDropKind, isElisionBlocked, classifyDropKind, maskHasBit,
          maxDropMaskSlots, execDropDynamic, execDropUnique, execDropShared,
          runPoisonAssert, incRcAddr, regSet, heapSet, Telemetry.zero]

/-- Witness 4: Static verifier accepts a certified alloc → cowWrite → dropOp sequence
    and rejects an uncertified `dupOp` → elided `cowWrite` sequence. -/
theorem witness_static_verifier_accepts_and_rejects :
    let goodProg : List UmpOp :=
      [ .allocBuf 0 [1, 2] none
      , .cowWrite 0 0 42 { elideCowCheck := true }
      , .dropOp 0 0 1 0 ]
    let badProg : List UmpOp :=
      [ .allocBuf 0 [1, 2] none
      , .dupOp 1 0
      , .cowWrite 0 0 42 { elideCowCheck := true } ]
    (verifyProg stdCertCtx emptyAbsEnv goodProg).isSome = true ∧
    verifyProg stdCertCtx emptyAbsEnv badProg = none := by
  constructor <;>
    simp [verifyProg, verifyOp, stdCertCtx, absEnvSet, absEnvKill,
          canElideCow, effectiveDropKind, isElisionBlocked, classifyDropKind,
          maskHasBit, maxDropMaskSlots]

/-! ### Zero-Trust Kernel Verification (`#print axioms`) -/

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_cowWrite_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_cowWrite_elision_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_tryReuse_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_tryReuse_elision_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_dismantleTake_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_dismantleTake_elision_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_dropOp_unique_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_dropOp_unique_elision_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_dropOp_shared_elision_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_dropOp_shared_elision_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.step_certified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.step_certified_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.exec_certified_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.exec_certified_trace_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.unique_mutation_lifecycle_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.unique_mutation_lifecycle_sound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.verifyOp_certifies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.verifyOp_certifies

/-- info: 'ZedVerify.UmpElideNonEscapeSound.neg_ctrl_shared_cow_elision_corrupts_alias' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.neg_ctrl_shared_cow_elision_corrupts_alias

/-- info: 'ZedVerify.UmpElideNonEscapeSound.neg_ctrl_escaped_buffer_cow_elision_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.neg_ctrl_escaped_buffer_cow_elision_unsound

/-- info: 'ZedVerify.UmpElideNonEscapeSound.neg_ctrl_unique_drop_on_shared_causes_uaf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.neg_ctrl_unique_drop_on_shared_causes_uaf

/-- info: 'ZedVerify.UmpElideNonEscapeSound.neg_ctrl_shared_drop_on_unique_leaks_and_breaks_wf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.neg_ctrl_shared_drop_on_unique_leaks_and_breaks_wf

/-- info: 'ZedVerify.UmpElideNonEscapeSound.neg_ctrl_stack_resident_elision_wrong_storage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UmpElideNonEscapeSound.neg_ctrl_stack_resident_elision_wrong_storage

end ZedVerify.UmpElideNonEscapeSound
