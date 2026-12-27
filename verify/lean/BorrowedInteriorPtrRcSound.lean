/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Borrowed Interior-Pointer Perceus RC Liveness, F64 Memory Owner Liveness,
  Guarded BigInt `s1_int_dup` Owner Preservation, Fail-Closed `ir_verify_no_interior_uaf`,
  and `pmu_is_ro_call` `s1_int_drop` Exclusion

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BorrowedInteriorPtrRcSound.lean

  Complete standalone, zero-import (`Init` only), zero-trust
  (`lean --trust=0 -DwarningAsError=true`), kernel-checked formal proofs covering:

    Part 1 — Core Low-ZIR Representation, Perceus RC Kinds, Security Labels,
             and Exact Reference-Counted Heap Operational Semantics
    Part 2 — Pillar 1: Borrowed Interior-Pointer Owner Derivation
             (`rcMemBaseOwners`, `rcInstMemOwners`) — Soundness, Monotonicity,
             Closure under `IR_ADD`/`IR_LOAD_I64`/`IR_SELECT`, and Frame Preservation
    Part 3 — Pillar 2: `IR_LOAD_F64` / `IR_STORE_F64` Owner Liveness &
             Intra-Block Backward Liveness Soundness (`rc_pass_live.zed`)
    Part 4 — Pillar 3: Guarded BigInt `s1_int_dup` Owner Preservation —
             Small-Int Fast-Path No-Op, Heap BigInt Refcount Conservation,
             and Load-Dup-Drop Ordering Soundness
    Part 5 — Pillar 4: Fail-Closed `irVerifyNoInteriorUaf` Dead-Owner Drop Ordering —
             Verifier Soundness (Zero UAF Traps), Emitter Completeness, and
             Fail-Closed Rejection of Premature Owner Drops
    Part 6 — Pillar 5: `pmuIsRoCall` `s1_int_drop` Exclusion (`ir_opt_pmu_helpers_ext.zed`) —
             Unconditional Exclusion Under All Hints, Memory-Write Barrier Guarantee,
             Read-Only Heap Preservation, and GVN/CSE Forwarding Soundness
    Part 7 — `@cryptosafe` Constant-Time Non-Interference & Guard Suppression —
             Low-Equivalence, Leakage Trace Semantics, and Non-Interference Theorem
    Part 8 — Constructive Negative-Control Counterexample Theorems (7 `¬ ...` Proofs
             Demonstrating Exact Necessity of Every Guard Across All Five Pillars)
    Part 9 — Kernel-Checked Executable Positive & Negative Witnesses (`decide`/`rfl`),
             Master End-to-End Composition Theorem, and Zero-Trust Dependency Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BorrowedInteriorPtrRcSound.lean
-/

namespace ZedVerify.BorrowedInteriorPtrRcSound

/-! ============================================================================
    Part 1: Core Low-ZIR Representation, Perceus RC Kinds, Security Labels,
            and Exact Reference-Counted Heap Operational Semantics
    ============================================================================ -/

/-- SSA virtual register identifier (`0, 1, 2, ...`). -/
abbrev VReg := Nat

/-- Heap object identifier (`1, 2, 3, ...`; `0` reserved for null / non-heap). -/
abbrev ObjId := Nat

/-- Byte offset within a heap object or backing array buffer. -/
abbrev ByteOff := Nat

/-- IEEE-754 64-bit floating-point bit-pattern (`f64` word representation). -/
abbrev F64Bits := UInt64

/-- Perceus RC kind assigned to each SSA vreg (`RC_KIND` in `rc_meta.zed`). -/
inductive RcKind where
  | none : RcKind
  | ptr  : RcKind
  | int  : RcKind
  | tag  : RcKind
  deriving DecidableEq, Repr

/-- Information-flow security label for `@cryptosafe` tracking (`b.secret`). -/
inductive SecLabel where
  | pub : SecLabel
  | sec : SecLabel
  deriving DecidableEq, Repr

/-- Runtime helper call targets relevant to RC, BigInt, and PMU read-only analysis. -/
inductive RtCallee where
  | s1RcDup          : RtCallee
  | s1RcDrop         : RtCallee
  | s1IntDup         : RtCallee
  | s1IntDrop        : RtCallee
  | s1ArrLen         : RtCallee
  | s1ArrAt          : RtCallee
  | s1ArrGet         : RtCallee
  | s1ArrSet         : RtCallee
  | s1ArrDrop        : RtCallee
  | s1BoxGet         : RtCallee
  | s1BoxAlloc       : RtCallee
  | s1StrLen         : RtCallee
  | s1StrByteAt      : RtCallee
  | s1StrEq          : RtCallee
  | s1StrCmp         : RtCallee
  | s1ConstCacheGet  : RtCallee
  | s1BytesLen       : RtCallee
  | s1ArrEq          : RtCallee
  | s1ArrContains    : RtCallee
  | s1F64Pure        : RtCallee
  | s1IntPureArith   : RtCallee
  | s1UserMutating   : RtCallee
  deriving DecidableEq, Repr

/-- Lowering hint constants matching `lower_bigint.zed`. -/
def irHintNone        : Nat := 0
def irHintRcDupInline : Nat := 1
def irHintRcDropInline : Nat := 2
def irHintIntRcGuard  : Nat := 3

/-- Array header data-buffer pointer byte offset (`load_owner_info` in `rc_pass_live.zed:275`). -/
def arrDataPtrOffset : ByteOff := 16

/-- Low-ZIR instruction set covering interior pointers, I64/F64 memory ops,
    Perceus RC calls, guarded BigInt RC calls, and control/selection. -/
inductive IrInst where
  /-- Function parameter or block parameter defining `dst`. -/
  | param     (dst : VReg) (rc : RcKind) (sLbl : SecLabel) : IrInst
  /-- Constant 64-bit integer. -/
  | constI64  (dst : VReg) (val : Int) (sLbl : SecLabel) : IrInst
  /-- Constant 64-bit IEEE-754 float bit-pattern. -/
  | constF64  (dst : VReg) (bits : F64Bits) (sLbl : SecLabel) : IrInst
  /-- Pointer/integer addition `dst = base + off` (interior pointer derivation). -/
  | addPtr    (dst : VReg) (base : VReg) (off : ByteOff) : IrInst
  /-- 64-bit integer load `dst = *(i64*)(base + off)` (including data-ptr load at off=16). -/
  | loadI64   (dst : VReg) (base : VReg) (off : ByteOff) (resRc : RcKind) : IrInst
  /-- 64-bit integer store `*(i64*)(base + off) = val`. -/
  | storeI64  (base : VReg) (val : VReg) (off : ByteOff) : IrInst
  /-- 64-bit IEEE-754 float load `dst = *(f64*)(base + off)`. -/
  | loadF64   (dst : VReg) (base : VReg) (off : ByteOff) : IrInst
  /-- 64-bit IEEE-754 float store `*(f64*)(base + off) = val`. -/
  | storeF64  (base : VReg) (val : VReg) (off : ByteOff) : IrInst
  /-- Conditional select `dst = cond ? vTrue : vFalse`. -/
  | select    (dst : VReg) (cond : VReg) (vTrue : VReg) (vFalse : VReg) (resRc : RcKind) : IrInst
  /-- Runtime / external call with optional lowering hint (`IR_CALL` / `IR_CALL_WORD`). -/
  | call      (dst : VReg) (callee : RtCallee) (args : List VReg) (hint : Nat) : IrInst
  /-- Explicit Perceus `s1_rc_dup(v)`. -/
  | rcDup     (v : VReg) (hint : Nat) : IrInst
  /-- Explicit Perceus `s1_rc_drop(v)`. -/
  | rcDrop    (v : VReg) (hint : Nat) : IrInst
  /-- Guarded or unguarded BigInt `s1_int_dup(v)` (`hint = irHintIntRcGuard` or `0`). -/
  | intDup    (v : VReg) (hint : Nat) : IrInst
  /-- Guarded or unguarded BigInt `s1_int_drop(v)` (`hint = irHintIntRcGuard` or `0`). -/
  | intDrop   (v : VReg) (hint : Nat) : IrInst
  /-- No-op / pure scalar compute. -/
  | nop       : IrInst
  deriving DecidableEq, Repr

/-- Returns the destination vreg defined by an instruction, if any. -/
def IrInst.defVReg : IrInst → Option VReg
  | .param d _ _       => some d
  | .constI64 d _ _    => some d
  | .constF64 d _ _    => some d
  | .addPtr d _ _      => some d
  | .loadI64 d _ _ _   => some d
  | .storeI64 _ _ _    => none
  | .loadF64 d _ _     => some d
  | .storeF64 _ _ _    => none
  | .select d _ _ _ _  => some d
  | .call d _ _ _      => some d
  | .rcDup _ _         => none
  | .rcDrop _ _        => none
  | .intDup _ _        => none
  | .intDrop _ _       => none
  | .nop               => none

/-- Returns the RC kind of the defined vreg, if any. -/
def IrInst.defRcKind : IrInst → RcKind
  | .param _ rc _      => rc
  | .loadI64 _ _ _ rc  => rc
  | .select _ _ _ _ rc => rc
  | .call _ .s1BoxAlloc _ _ => .ptr
  | _                  => .none

/-- Runtime value stored in SSA registers or heap slots. -/
inductive Val where
  /-- Unboxed small immediate integer (`!isBigInt`). -/
  | smallInt (n : Int) : Val
  /-- Heap-allocated BigInt pointer (`isBigInt`, refcounted). -/
  | bigInt   (oid : ObjId) (val : Int) : Val
  /-- Heap-allocated container / box / array pointer (`RC_PTR`). -/
  | heapPtr  (oid : ObjId) : Val
  /-- Borrowed interior pointer pointing inside container `owner` at `byteOff`. -/
  | intPtr   (owner : ObjId) (byteOff : ByteOff) : Val
  /-- IEEE-754 64-bit float bit-pattern. -/
  | f64      (bits : F64Bits) : Val
  /-- Null / uninitialized sentinel. -/
  | null     : Val
  deriving DecidableEq, Repr

/-- Predicate identifying a heap-allocated BigInt value. -/
def Val.isBigInt : Val → Bool
  | .bigInt _ _ => true
  | _           => false

/-- Extracts the heap object ID owned by a `Val`, if any. -/
def Val.ownerObj? : Val → Option ObjId
  | .heapPtr oid   => some oid
  | .intPtr oid _  => some oid
  | .bigInt oid _  => some oid
  | _              => none

/-- Extracts the address `(owner, byteOff)` for a memory dereference on `Val`. -/
def Val.derefAddr? (extraOff : ByteOff) : Val → Option (ObjId × ByteOff)
  | .heapPtr oid       => some (oid, extraOff)
  | .intPtr oid base   => some (oid, base + extraOff)
  | _                  => none

/-- Heap object kind: container with optional child BigInt/Ptr elements, or a BigInt leaf. -/
inductive ObjKind where
  | arrayI64  : ObjKind
  | arrayF64  : ObjKind
  | arrayInt  : ObjKind
  | boxObj    : ObjKind
  | bigIntObj : ObjKind
  deriving DecidableEq, Repr

/-- A single heap allocation in the Perceus heap.
    - `alive`: `true` while `rc >= 1`; becomes `false` upon free (`0xDD` poisoned).
    - `rc`: exact Perceus reference count (`>= 1` while `alive`, `0` when freed).
    - `i64Slots`: 64-bit integer/tagged-int words keyed by byte offset.
    - `f64Slots`: 64-bit IEEE-754 float words keyed by byte offset.
    - `childBigInts`: list of BigInt `ObjId`s owned by this container (recursively dropped
      when this container's `rc` reaches `0`, mirroring `rt_shim.c` array/box drop). -/
structure HeapObj where
  kind         : ObjKind
  alive        : Bool
  rc           : Nat
  i64Slots     : ByteOff → Val
  f64Slots     : ByteOff → F64Bits
  childBigInts : List ObjId

/-- Exact Perceus heap state with global BigInt active flag (`g_s1_bigint_active`),
    allocation/free counters, and slab poison tracking. -/
structure HeapState where
  objs         : ObjId → Option HeapObj
  bigintActive : Bool
  totalAllocs  : Nat
  totalFrees   : Nat

/-- Well-formedness invariant on a Perceus heap:
    Every allocated object is alive iff `rc >= 1`, and when dead its `rc = 0`. -/
def HeapWf (h : HeapState) : Prop :=
  ∀ oid obj, h.objs oid = some obj →
    (obj.alive = true ↔ obj.rc ≥ 1) ∧
    (obj.alive = false → obj.rc = 0)

/-- Predicate that heap object `oid` is currently live with `rc >= 1`. -/
def ObjLive (h : HeapState) (oid : ObjId) : Prop :=
  ∃ obj, h.objs oid = some obj ∧ obj.alive = true ∧ obj.rc ≥ 1

/-- Decidable check that heap object `oid` is live with `rc >= 1`. -/
def isObjLive (h : HeapState) (oid : ObjId) : Bool :=
  match h.objs oid with
  | some obj => obj.alive && (obj.rc ≥ 1)
  | none     => false

theorem isObjLive_iff (h : HeapState) (oid : ObjId) :
    isObjLive h oid = true ↔ ObjLive h oid := by
  unfold isObjLive ObjLive
  cases hObj : h.objs oid with
  | none => simp
  | some obj =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hA, hRc⟩
      exact ⟨obj, rfl, hA, hRc⟩
    · intro ⟨obj', hEq, hA, hRc⟩
      injection hEq with hE
      subst hE
      exact ⟨hA, hRc⟩

/-- Updates a single object entry in `HeapState`. -/
def HeapState.setObj (h : HeapState) (oid : ObjId) (obj : HeapObj) : HeapState :=
  { h with objs := fun k => if k = oid then some obj else h.objs k }

theorem HeapState.setObj_same (h : HeapState) (oid : ObjId) (obj : HeapObj) :
    (h.setObj oid obj).objs oid = some obj := by
  simp [HeapState.setObj]

theorem HeapState.setObj_other (h : HeapState) (oid k : ObjId) (obj : HeapObj)
    (hne : k ≠ oid) :
    (h.setObj oid obj).objs k = h.objs k := by
  simp [HeapState.setObj, hne]

/-- Increments the refcount of a single heap object (`s1_rc_dup` / `s1_int_dup` slow path).
    Returns `none` on UAF (null, missing, or already freed/poisoned object). -/
def heapDupObj (h : HeapState) (oid : ObjId) : Option HeapState :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      some (h.setObj oid { obj with rc := obj.rc + 1 })
    else
      none
  | none => none

/-- Decrements a single leaf BigInt object's refcount (`s1_int_drop` on child element).
    Returns `none` if the child is already dead (double-free / UAF). -/
def heapDropLeaf (h : HeapState) (oid : ObjId) : Option HeapState :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      let newRc := obj.rc - 1
      let newAlive := newRc ≥ 1
      let newFrees := if newAlive then h.totalFrees else h.totalFrees + 1
      some { (h.setObj oid { obj with rc := newRc, alive := newAlive }) with
             totalFrees := newFrees }
    else
      none
  | none => none

/-- Recursively drops a list of owned child BigInt objects when a container reaches `rc = 0`. -/
def heapDropChildren : HeapState → List ObjId → Option HeapState
  | h, [] => some h
  | h, c :: cs =>
    match heapDropLeaf h c with
    | some h' => heapDropChildren h' cs
    | none    => none

/-- Decrements the refcount of a heap object (`s1_rc_drop`).
    If `rc` drops to `0`, marks the object dead (`alive := false`), increments `totalFrees`,
    and recursively drops all owned `childBigInts`. Returns `none` on UAF/double-free. -/
def heapDropObj (h : HeapState) (oid : ObjId) : Option HeapState :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      let newRc := obj.rc - 1
      if newRc ≥ 1 then
        some (h.setObj oid { obj with rc := newRc })
      else
        let hDead := { (h.setObj oid { obj with rc := 0, alive := false }) with
                       totalFrees := h.totalFrees + 1 }
        heapDropChildren hDead obj.childBigInts
    else
      none
  | none => none

/-- Guarded BigInt `s1_int_dup` semantics (`rt_shim.c:1383`, `lower_arr_fast.zed:106`).
    - If `!h.bigintActive` or `v` is not a heap `bigInt`, it is a 2-instruction no-op.
    - If `v = .bigInt oid _` and `h.bigintActive`, increments `oid.rc` (trapping if UAF). -/
def heapGuardedIntDup (h : HeapState) (v : Val) : Option HeapState :=
  if !h.bigintActive then
    some h
  else
    match v with
    | .bigInt oid _ => heapDupObj h oid
    | _             => some h

/-- Guarded BigInt `s1_int_drop` semantics (`rt_shim.c:1388`).
    - If `!h.bigintActive` or `v` is not a heap `bigInt`, no-op.
    - If `v = .bigInt oid _` and `h.bigintActive`, decrements `oid.rc` (freeing at 0). -/
def heapGuardedIntDrop (h : HeapState) (v : Val) : Option HeapState :=
  if !h.bigintActive then
    some h
  else
    match v with
    | .bigInt oid _ => heapDropLeaf h oid
    | _             => some h

/-- Loads an I64/Val slot from `(oid, off)`. Returns `none` (UAF trap) if `oid` is dead. -/
def heapLoadI64 (h : HeapState) (oid : ObjId) (off : ByteOff) : Option Val :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      if off = arrDataPtrOffset ∧
         (obj.kind = .arrayI64 ∨ obj.kind = .arrayF64 ∨ obj.kind = .arrayInt) then
        some (.intPtr oid 0)
      else
        some (obj.i64Slots off)
    else
      none
  | none => none

/-- Stores an I64/Val slot into `(oid, off)`. Returns `none` (UAF trap) if `oid` is dead. -/
def heapStoreI64 (h : HeapState) (oid : ObjId) (off : ByteOff) (v : Val) : Option HeapState :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      let newSlots := fun k => if k = off then v else obj.i64Slots k
      some (h.setObj oid { obj with i64Slots := newSlots })
    else
      none
  | none => none

/-- Loads an IEEE-754 F64 bit-pattern from `(oid, off)`. Returns `none` (UAF trap) if `oid` is dead. -/
def heapLoadF64 (h : HeapState) (oid : ObjId) (off : ByteOff) : Option F64Bits :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      some (obj.f64Slots off)
    else
      none
  | none => none

/-- Stores an IEEE-754 F64 bit-pattern into `(oid, off)`. Returns `none` (UAF trap) if `oid` is dead. -/
def heapStoreF64 (h : HeapState) (oid : ObjId) (off : ByteOff) (bits : F64Bits) : Option HeapState :=
  match h.objs oid with
  | some obj =>
    if obj.alive && obj.rc ≥ 1 then
      let newSlots := fun k => if k = off then bits else obj.f64Slots k
      some (h.setObj oid { obj with f64Slots := newSlots })
    else
      none
  | none => none

-- Core HeapWf preservation lemmas

theorem heapDupObj_preserves_wf (h h' : HeapState) (oid : ObjId)
    (hWf : HeapWf h) (hStep : heapDupObj h oid = some h') :
    HeapWf h' := by
  unfold heapDupObj at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      intro k obj' hK
      by_cases hke : k = oid
      · subst hke
        rw [HeapState.setObj_same] at hK
        injection hK with hObjEq
        subst hObjEq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        constructor
        · simp only [hCond.1, true_iff]; omega
        · intro hF; rw [hCond.1] at hF; cases hF
      · rw [HeapState.setObj_other _ _ _ _ hke] at hK
        exact hWf k obj' hK
    · cases hStep

theorem heapDupObj_preserves_live (h h' : HeapState) (oid k : ObjId)
    (hStep : heapDupObj h oid = some h') (hLive : ObjLive h k) :
    ObjLive h' k := by
  unfold heapDupObj at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      by_cases hke : k = oid
      · subst hke
        refine ⟨{ obj with rc := obj.rc + 1 }, HeapState.setObj_same _ _ _, hCond.1, ?_⟩
        simp only; omega
      · rcases hLive with ⟨objK, hK, hA, hRc⟩
        exact ⟨objK, by rw [HeapState.setObj_other _ _ _ _ hke]; exact hK, hA, hRc⟩
    · cases hStep

theorem heapDupObj_rc_inc (h h' : HeapState) (oid : ObjId) (obj : HeapObj)
    (hO : h.objs oid = some obj) (hStep : heapDupObj h oid = some h') :
    h'.objs oid = some { obj with rc := obj.rc + 1 } := by
  unfold heapDupObj at hStep
  simp only [hO] at hStep
  split at hStep
  · injection hStep with hEq
    subst hEq
    exact HeapState.setObj_same _ _ _
  · cases hStep

theorem heapDropLeaf_preserves_wf (h h' : HeapState) (oid : ObjId)
    (hWf : HeapWf h) (hStep : heapDropLeaf h oid = some h') :
    HeapWf h' := by
  unfold heapDropLeaf at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · injection hStep with hEq
      subst hEq
      intro k obj' hK
      by_cases hke : k = oid
      · subst hke
        simp only [HeapState.setObj, ↓reduceIte] at hK
        injection hK with hObjEq
        subst hObjEq
        constructor
        · simp only [decide_eq_true_eq]
        · intro hF
          simp only [decide_eq_false_iff_not, Nat.not_le] at hF
          simp only; omega
      · simp only [HeapState.setObj, hke, ↓reduceIte] at hK
        exact hWf k obj' hK
    · cases hStep

theorem heapDropChildren_preserves_wf (cs : List ObjId) :
    ∀ h h', HeapWf h → heapDropChildren h cs = some h' → HeapWf h' := by
  induction cs with
  | nil =>
    intro h h' hWf hStep
    simp only [heapDropChildren] at hStep
    injection hStep with hEq
    subst hEq
    exact hWf
  | cons c cs ih =>
    intro h h' hWf hStep
    simp only [heapDropChildren] at hStep
    cases h1 : heapDropLeaf h c with
    | none => simp [h1] at hStep
    | some hMid =>
      simp only [h1] at hStep
      exact ih hMid h' (heapDropLeaf_preserves_wf h hMid c hWf h1) hStep

theorem heapDropObj_preserves_wf (h h' : HeapState) (oid : ObjId)
    (hWf : HeapWf h) (hStep : heapDropObj h oid = some h') :
    HeapWf h' := by
  unfold heapDropObj at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      split at hStep
      · rename_i hGe
        injection hStep with hEq
        subst hEq
        intro k obj' hK
        by_cases hke : k = oid
        · subst hke
          rw [HeapState.setObj_same] at hK
          injection hK with hObjEq
          subst hObjEq
          constructor
          · constructor <;> intro _ <;> first | exact hGe | exact hCond.1
          · intro hF; rw [hCond.1] at hF; cases hF
        · rw [HeapState.setObj_other _ _ _ _ hke] at hK
          exact hWf k obj' hK
      · have hDeadWf : HeapWf
            { (h.setObj oid { obj with rc := 0, alive := false }) with
              totalFrees := h.totalFrees + 1 } := by
          intro k obj' hK
          by_cases hke : k = oid
          · subst hke
            simp only [HeapState.setObj, ↓reduceIte] at hK
            injection hK with hObjEq
            subst hObjEq
            constructor
            · simp
            · intro _; rfl
          · simp only [HeapState.setObj, hke, ↓reduceIte] at hK
            exact hWf k obj' hK
        exact heapDropChildren_preserves_wf obj.childBigInts _ h' hDeadWf hStep
    · cases hStep

theorem heapStoreI64_preserves_wf (h h' : HeapState) (oid : ObjId) (off : ByteOff) (v : Val)
    (hWf : HeapWf h) (hStep : heapStoreI64 h oid off v = some h') :
    HeapWf h' := by
  unfold heapStoreI64 at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      intro k obj' hK
      by_cases hke : k = oid
      · subst hke
        rw [HeapState.setObj_same] at hK
        injection hK with hObjEq
        subst hObjEq
        exact hWf k obj hO
      · rw [HeapState.setObj_other _ _ _ _ hke] at hK
        exact hWf k obj' hK
    · cases hStep

theorem heapStoreF64_preserves_wf (h h' : HeapState) (oid : ObjId) (off : ByteOff) (bits : F64Bits)
    (hWf : HeapWf h) (hStep : heapStoreF64 h oid off bits = some h') :
    HeapWf h' := by
  unfold heapStoreF64 at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      intro k obj' hK
      by_cases hke : k = oid
      · subst hke
        rw [HeapState.setObj_same] at hK
        injection hK with hObjEq
        subst hObjEq
        exact hWf k obj hO
      · rw [HeapState.setObj_other _ _ _ _ hke] at hK
        exact hWf k obj' hK
    · cases hStep

theorem heapStoreF64_preserves_live (h h' : HeapState) (oid k : ObjId)
    (off : ByteOff) (bits : F64Bits)
    (hStep : heapStoreF64 h oid off bits = some h') (hLive : ObjLive h k) :
    ObjLive h' k := by
  unfold heapStoreF64 at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      by_cases hke : k = oid
      · subst hke
        exact ⟨{ obj with f64Slots := fun m => if m = off then bits else obj.f64Slots m },
               HeapState.setObj_same _ _ _, hCond.1, hCond.2⟩
      · rcases hLive with ⟨objK, hK, hA, hRc⟩
        exact ⟨objK, by rw [HeapState.setObj_other _ _ _ _ hke]; exact hK, hA, hRc⟩
    · cases hStep

theorem heapLoadF64_after_storeF64_same (h h' : HeapState) (oid : ObjId)
    (off : ByteOff) (bits : F64Bits)
    (hStep : heapStoreF64 h oid off bits = some h') :
    heapLoadF64 h' oid off = some bits := by
  unfold heapStoreF64 at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      unfold heapLoadF64
      rw [HeapState.setObj_same]
      simp [hCond]
    · cases hStep

theorem heapLoadF64_after_storeF64_other_off (h h' : HeapState) (oid : ObjId)
    (off1 off2 : ByteOff) (bits : F64Bits)
    (hne : off2 ≠ off1)
    (hStep : heapStoreF64 h oid off1 bits = some h') :
    heapLoadF64 h' oid off2 = heapLoadF64 h oid off2 := by
  unfold heapStoreF64 at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      unfold heapLoadF64
      rw [HeapState.setObj_same, hO]
      simp [hCond, hne]
    · cases hStep

theorem heapLoadF64_of_live (h : HeapState) (oid : ObjId) (off : ByteOff)
    (hLive : ObjLive h oid) :
    ∃ bits, heapLoadF64 h oid off = some bits := by
  rcases hLive with ⟨obj, hO, hA, hRc⟩
  refine ⟨obj.f64Slots off, ?_⟩
  unfold heapLoadF64
  simp [hO, hA, hRc]

theorem heapStoreF64_of_live (h : HeapState) (oid : ObjId) (off : ByteOff) (bits : F64Bits)
    (hLive : ObjLive h oid) :
    ∃ h', heapStoreF64 h oid off bits = some h' := by
  rcases hLive with ⟨obj, hO, hA, hRc⟩
  refine ⟨h.setObj oid { obj with f64Slots := fun k => if k = off then bits else obj.f64Slots k }, ?_⟩
  unfold heapStoreF64
  simp [hO, hA, hRc]

theorem heapLoadI64_of_live (h : HeapState) (oid : ObjId) (off : ByteOff)
    (hLive : ObjLive h oid) :
    ∃ v, heapLoadI64 h oid off = some v := by
  rcases hLive with ⟨obj, hO, hA, hRc⟩
  unfold heapLoadI64
  simp only [hO, hA, hRc, decide_true, Bool.and_self, ↓reduceIte]
  split
  · exact ⟨.intPtr oid 0, rfl⟩
  · exact ⟨obj.i64Slots off, rfl⟩

theorem heapStoreI64_of_live (h : HeapState) (oid : ObjId) (off : ByteOff) (v : Val)
    (hLive : ObjLive h oid) :
    ∃ h', heapStoreI64 h oid off v = some h' := by
  rcases hLive with ⟨obj, hO, hA, hRc⟩
  refine ⟨h.setObj oid { obj with i64Slots := fun k => if k = off then v else obj.i64Slots k }, ?_⟩
  unfold heapStoreI64
  simp [hO, hA, hRc]

/-! ============================================================================
    Part 2: Pillar 1 — Borrowed Interior-Pointer Owner Derivation
            (`rcMemBaseOwners`, `rcInstMemOwners`)
    ============================================================================ -/

/-- Deduplicated insertion of a `VReg` into a finite owner list. -/
def vregSetInsert (v : VReg) (s : List VReg) : List VReg :=
  if v ∈ s then s else v :: s

/-- Deduplicated union of two finite `VReg` sets. -/
def vregSetUnion (a b : List VReg) : List VReg :=
  a.foldr vregSetInsert b

/-- Removes a `VReg` from a finite `VReg` set. -/
def vregSetRemove (v : VReg) (s : List VReg) : List VReg :=
  s.filter (fun x => x != v)

/-- Checks whether two finite `VReg` lists share a common element. -/
def vregSetIntersects (a b : List VReg) : Bool :=
  a.any (fun x => b.contains x)

theorem mem_vregSetInsert_iff (v x : VReg) (s : List VReg) :
    x ∈ vregSetInsert v s ↔ x = v ∨ x ∈ s := by
  unfold vregSetInsert
  split
  · rename_i hIn
    constructor
    · intro hx; exact Or.inr hx
    · intro h
      cases h with
      | inl hEq => subst hEq; exact hIn
      | inr hx => exact hx
  · simp

theorem mem_vregSetUnion_iff (a b : List VReg) (x : VReg) :
    x ∈ vregSetUnion a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [vregSetUnion]
  | cons y ys ih =>
    simp only [vregSetUnion, List.foldr_cons]
    rw [mem_vregSetInsert_iff]
    change x = y ∨ x ∈ vregSetUnion ys b ↔ x ∈ y :: ys ∨ x ∈ b
    rw [ih, List.mem_cons]
    exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3, fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)⟩

theorem mem_vregSetRemove_iff (v x : VReg) (s : List VReg) :
    x ∈ vregSetRemove v s ↔ x ∈ s ∧ x ≠ v := by
  unfold vregSetRemove
  simp [List.mem_filter]

theorem vregSetIntersects_iff (a b : List VReg) :
    vregSetIntersects a b = true ↔ ∃ x, x ∈ a ∧ x ∈ b := by
  unfold vregSetIntersects
  simp [List.any_eq_true]

/-- SSA program representation: a flat list of defining instructions plus
    a `vrc` map assigning each vreg its `RcKind`. -/
structure SsaProg where
  insts : List IrInst
  vrc   : VReg → RcKind

/-- Looks up the defining instruction for `v` in `prog.insts`. -/
def findDefInst (insts : List IrInst) (v : VReg) : Option IrInst :=
  insts.find? (fun ins => ins.defVReg == some v)

/-- Mirrors `rc_mem_base_owners` in `zed/selfhost/stage1_driver/rc_interior_borrow.zed`:
    recursively resolves all root `RC_PTR` owner vregs whose heap allocation may
    back address vreg `v` (up to bounded SSA depth `fuel`).
    Handles:
    1. Direct `RC_PTR` vreg (`vrc v == .ptr`) -> `[v]`
    2. Interior pointer arithmetic `addPtr dst base _` -> `rcMemBaseOwners(base)`
    3. Array data-buffer load `loadI64 dst arr 16 _` -> `rcMemBaseOwners(arr)`
    4. Conditional merge `select dst _ vt vf _` -> `rcMemBaseOwners(vt) ∪ rcMemBaseOwners(vf)` -/
def rcMemBaseOwners (prog : SsaProg) : Nat → VReg → List VReg
  | 0, v =>
    if prog.vrc v == .ptr then [v] else []
  | fuel + 1, v =>
    if prog.vrc v == .ptr then
      [v]
    else
      match findDefInst prog.insts v with
      | some (.addPtr _ base _) =>
        rcMemBaseOwners prog fuel base
      | some (.loadI64 _ arr off _) =>
        if off == arrDataPtrOffset then
          rcMemBaseOwners prog fuel arr
        else
          []
      | some (.select _ _ vt vf _) =>
        vregSetUnion (rcMemBaseOwners prog fuel vt) (rcMemBaseOwners prog fuel vf)
      | _ => []

/-- Mirrors `rc_inst_mem_owners` in `zed/selfhost/stage1_driver/rc_pass_live.zed`:
    returns the list of root `RC_PTR` owner vregs that MUST remain live across
    instruction `inst` because `inst` dereferences an address backed by them.
    Explicitly covers `loadI64`, `storeI64`, `loadF64`, and `storeF64`, as well
    as borrowed pointer arguments to runtime helpers. -/
def rcInstMemOwners (prog : SsaProg) (fuel : Nat) : IrInst → List VReg
  | .loadI64 _ base _ _  => rcMemBaseOwners prog fuel base
  | .storeI64 base _ _   => rcMemBaseOwners prog fuel base
  | .loadF64 _ base _    => rcMemBaseOwners prog fuel base
  | .storeF64 base _ _   => rcMemBaseOwners prog fuel base
  | .call _ _ args _     =>
    args.foldr (fun a acc => vregSetUnion (rcMemBaseOwners prog fuel a) acc) []
  | _                    => []

/-- Every vreg returned by `rcMemBaseOwners` has `RcKind.ptr`. -/
theorem rcMemBaseOwners_all_ptr (prog : SsaProg) (fuel : Nat) :
    ∀ v o, o ∈ rcMemBaseOwners prog fuel v → prog.vrc o = .ptr := by
  induction fuel with
  | zero =>
    intro v o hIn
    unfold rcMemBaseOwners at hIn
    split at hIn
    · rename_i hPtr
      simp only [List.mem_singleton] at hIn
      subst hIn
      exact eq_of_beq hPtr
    · cases hIn
  | succ f ih =>
    intro v o hIn
    unfold rcMemBaseOwners at hIn
    split at hIn
    · rename_i hPtr
      simp only [List.mem_singleton] at hIn
      subst hIn
      exact eq_of_beq hPtr
    · cases hDef : findDefInst prog.insts v with
      | none => simp [hDef] at hIn
      | some ins =>
        simp only [hDef] at hIn
        cases ins with
        | addPtr _ base _ =>
          exact ih base o hIn
        | loadI64 _ arr off _ =>
          simp only at hIn
          split at hIn
          · exact ih arr o hIn
          · cases hIn
        | select _ _ vt vf _ =>
          rw [mem_vregSetUnion_iff] at hIn
          cases hIn with
          | inl hL => exact ih vt o hL
          | inr hR => exact ih vf o hR
        | _ => cases hIn

/-- Every vreg returned by `rcInstMemOwners` has `RcKind.ptr`. -/
theorem rcInstMemOwners_all_ptr (prog : SsaProg) (fuel : Nat) (inst : IrInst) (o : VReg)
    (hIn : o ∈ rcInstMemOwners prog fuel inst) :
    prog.vrc o = .ptr := by
  cases inst with
  | loadI64 _ base _ _ => exact rcMemBaseOwners_all_ptr prog fuel base o hIn
  | storeI64 base _ _  => exact rcMemBaseOwners_all_ptr prog fuel base o hIn
  | loadF64 _ base _   => exact rcMemBaseOwners_all_ptr prog fuel base o hIn
  | storeF64 base _ _  => exact rcMemBaseOwners_all_ptr prog fuel base o hIn
  | call _ _ args _ =>
    simp only [rcInstMemOwners] at hIn
    induction args with
    | nil => cases hIn
    | cons a as ih =>
      simp only [List.foldr_cons] at hIn
      rw [mem_vregSetUnion_iff] at hIn
      cases hIn with
      | inl hA => exact rcMemBaseOwners_all_ptr prog fuel a o hA
      | inr hAs => exact ih hAs
  | _ => cases hIn

/-- Direct `RC_PTR` owner resolves to itself at any fuel. -/
theorem rcMemBaseOwners_direct_ptr (prog : SsaProg) (fuel : Nat) (v : VReg)
    (hPtr : prog.vrc v = .ptr) :
    rcMemBaseOwners prog fuel v = [v] := by
  cases fuel with
  | zero => simp [rcMemBaseOwners, hPtr]
  | succ f => simp [rcMemBaseOwners, hPtr]

/-- Fuel monotonicity: increasing fuel never loses any resolved owner. -/
theorem rcMemBaseOwners_fuel_mono (prog : SsaProg) :
    ∀ f1 f2, f1 ≤ f2 → ∀ v o, o ∈ rcMemBaseOwners prog f1 v → o ∈ rcMemBaseOwners prog f2 v := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 _ v o hIn
    unfold rcMemBaseOwners at hIn
    split at hIn
    · rename_i hPtr
      rw [rcMemBaseOwners_direct_ptr prog f2 v (eq_of_beq hPtr)]
      exact hIn
    · cases hIn
  | succ f1 ih =>
    intro f2 hLe v o hIn
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hLe' : f1 ≤ f2 := Nat.le_of_succ_le_succ hLe
      rw [rcMemBaseOwners] at hIn ⊢
      split at hIn
      · rename_i hPtr
        simp only [hPtr, ↓reduceIte]
        exact hIn
      · rename_i hNotPtr
        have hBeqF : (prog.vrc v == .ptr) = false := by
          cases hB : (prog.vrc v == .ptr)
          · rfl
          · exact absurd hB hNotPtr
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        cases hDef : findDefInst prog.insts v with
        | none => simp [hDef] at hIn
        | some ins =>
          simp only [hDef] at hIn ⊢
          cases ins with
          | addPtr _ base _ => exact ih f2 hLe' base o hIn
          | loadI64 _ arr off _ =>
            simp only at hIn ⊢
            split at hIn
            · rename_i hOff
              simp only [hOff, ↓reduceIte]
              exact ih f2 hLe' arr o hIn
            · cases hIn
          | select _ _ vt vf _ =>
            rw [mem_vregSetUnion_iff] at hIn ⊢
            cases hIn with
            | inl hL => exact Or.inl (ih f2 hLe' vt o hL)
            | inr hR => exact Or.inr (ih f2 hLe' vf o hR)
          | _ => cases hIn

/-- `addPtr` interior pointer inherits all base owners. -/
theorem rcMemBaseOwners_addPtr (prog : SsaProg) (fuel : Nat) (dst base : VReg) (off : ByteOff)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.addPtr dst base off)) :
    rcMemBaseOwners prog (fuel + 1) dst = rcMemBaseOwners prog fuel base := by
  have hBeq : (prog.vrc dst == .ptr) = false := beq_false_of_ne hNonPtr
  conv => lhs; rw [rcMemBaseOwners]
  simp [hBeq, hDef]

/-- Array data-buffer load (`off = 16`) inherits all array container owners. -/
theorem rcMemBaseOwners_arrDataPtr (prog : SsaProg) (fuel : Nat) (dst arr : VReg) (rc : RcKind)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.loadI64 dst arr arrDataPtrOffset rc)) :
    rcMemBaseOwners prog (fuel + 1) dst = rcMemBaseOwners prog fuel arr := by
  have hBeq : (prog.vrc dst == .ptr) = false := beq_false_of_ne hNonPtr
  conv => lhs; rw [rcMemBaseOwners]
  simp [hBeq, hDef]

/-- `select` over two interior pointers inherits the union of both arms' owners. -/
theorem rcMemBaseOwners_select (prog : SsaProg) (fuel : Nat)
    (dst cond vt vf : VReg) (rc : RcKind)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.select dst cond vt vf rc)) :
    ∀ o, o ∈ rcMemBaseOwners prog (fuel + 1) dst ↔
         o ∈ rcMemBaseOwners prog fuel vt ∨ o ∈ rcMemBaseOwners prog fuel vf := by
  intro o
  have hBeq : (prog.vrc dst == .ptr) = false := beq_false_of_ne hNonPtr
  conv => lhs; rw [rcMemBaseOwners]
  simp only [hBeq, Bool.false_eq_true, ↓reduceIte, hDef]
  exact mem_vregSetUnion_iff _ _ o

/-- Semantic soundness invariant connecting register environment `env` to `rcMemBaseOwners`:
    for every vreg `v` holding a pointer (`heapPtr oid` or `intPtr oid off`), there exists
    some owner vreg `o ∈ rcMemBaseOwners prog fuel v` such that `env o = .heapPtr oid`. -/
def OwnerSound (prog : SsaProg) (fuel : Nat) (env : VReg → Val) : Prop :=
  ∀ v oid,
    (env v = .heapPtr oid ∨ ∃ off, env v = .intPtr oid off) →
    ∃ o, o ∈ rcMemBaseOwners prog fuel v ∧ env o = .heapPtr oid

/-- Updating an unrelated register `dst` preserves `OwnerSound` for `dst` when `dst`
    is derived via `addPtr` from `base`. -/
theorem ownerSound_addPtr_step (prog : SsaProg) (fuel : Nat) (env : VReg → Val)
    (dst base : VReg) (off : ByteOff) (oid : ObjId) (baseOff : ByteOff)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.addPtr dst base off))
    (hBase : env base = .intPtr oid baseOff)
    (hSnd : OwnerSound prog fuel env)
    (hNoSelf : ∀ o, o ∈ rcMemBaseOwners prog fuel base → o ≠ dst) :
    ∃ o, o ∈ rcMemBaseOwners prog (fuel + 1) dst ∧
         (fun x => if x = dst then Val.intPtr oid (baseOff + off) else env x) o = .heapPtr oid := by
  have ⟨o, hIn, hEnvO⟩ := hSnd base oid (Or.inr ⟨baseOff, hBase⟩)
  refine ⟨o, ?_, ?_⟩
  · rw [rcMemBaseOwners_addPtr prog fuel dst base off hNonPtr hDef]
    exact hIn
  · have hNe : o ≠ dst := hNoSelf o hIn
    simp [hNe, hEnvO]

/-- Updating `dst` via array data-pointer load (`loadI64 dst arr 16`) preserves owner backing. -/
theorem ownerSound_arrDataLoad_step (prog : SsaProg) (fuel : Nat) (env : VReg → Val)
    (dst arr : VReg) (rc : RcKind) (oid : ObjId)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.loadI64 dst arr arrDataPtrOffset rc))
    (hArr : env arr = .heapPtr oid)
    (hSnd : OwnerSound prog fuel env)
    (hNoSelf : ∀ o, o ∈ rcMemBaseOwners prog fuel arr → o ≠ dst) :
    ∃ o, o ∈ rcMemBaseOwners prog (fuel + 1) dst ∧
         (fun x => if x = dst then Val.intPtr oid 0 else env x) o = .heapPtr oid := by
  have ⟨o, hIn, hEnvO⟩ := hSnd arr oid (Or.inl hArr)
  refine ⟨o, ?_, ?_⟩
  · rw [rcMemBaseOwners_arrDataPtr prog fuel dst arr rc hNonPtr hDef]
    exact hIn
  · have hNe : o ≠ dst := hNoSelf o hIn
    simp [hNe, hEnvO]

/-- Updating `dst` via `select dst cond vt vf` preserves owner backing on BOTH branches. -/
theorem ownerSound_select_step (prog : SsaProg) (fuel : Nat) (env : VReg → Val)
    (dst cond vt vf : VReg) (rc : RcKind) (pickTrue : Bool) (oid : ObjId)
    (hNonPtr : prog.vrc dst ≠ .ptr)
    (hDef : findDefInst prog.insts dst = some (.select dst cond vt vf rc))
    (hChosen : let chosen := if pickTrue then env vt else env vf
               chosen = .heapPtr oid ∨ ∃ off, chosen = .intPtr oid off)
    (hSnd : OwnerSound prog fuel env)
    (hNoSelfT : ∀ o, o ∈ rcMemBaseOwners prog fuel vt → o ≠ dst)
    (hNoSelfF : ∀ o, o ∈ rcMemBaseOwners prog fuel vf → o ≠ dst) :
    ∃ o, o ∈ rcMemBaseOwners prog (fuel + 1) dst ∧
         (fun x => if x = dst then (if pickTrue then env vt else env vf) else env x) o =
           .heapPtr oid := by
  cases pickTrue with
  | true =>
    simp only [↓reduceIte] at hChosen ⊢
    have ⟨o, hIn, hEnvO⟩ := hSnd vt oid hChosen
    refine ⟨o, (rcMemBaseOwners_select prog fuel dst cond vt vf rc hNonPtr hDef o).2 (Or.inl hIn), ?_⟩
    simp [hNoSelfT o hIn, hEnvO]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hChosen ⊢
    have ⟨o, hIn, hEnvO⟩ := hSnd vf oid hChosen
    refine ⟨o, (rcMemBaseOwners_select prog fuel dst cond vt vf rc hNonPtr hDef o).2 (Or.inr hIn), ?_⟩
    simp [hNoSelfF o hIn, hEnvO]

/-! ============================================================================
    Part 3: Pillar 2 — `IR_LOAD_F64` / `IR_STORE_F64` Owner Liveness &
            Intra-Block Backward Liveness Soundness (`rc_pass_live.zed`)
    ============================================================================ -/

/-- Classifies `(owned_rc_uses, borrowed_rc_uses)` for one instruction, mirroring
    the fixed `inst_rc_operands` in `zed/selfhost/stage1_driver/rc_pass_live.zed`.
    Crucially, `loadI64`, `storeI64`, `loadF64`, and `storeF64` ALL include
    `rcInstMemOwners prog fuel inst` in `borrowed_rc_uses`! -/
def instRcOperands (prog : SsaProg) (fuel : Nat) (inst : IrInst) :
    List VReg × List VReg :=
  match inst with
  | .loadI64 _ _ _ _ =>
    ([], rcInstMemOwners prog fuel inst)
  | .storeI64 _ val _ =>
    let ow := if prog.vrc val != .none then [val] else []
    (ow, rcInstMemOwners prog fuel inst)
  | .loadF64 _ _ _ =>
    ([], rcInstMemOwners prog fuel inst)
  | .storeF64 _ _ _ =>
    ([], rcInstMemOwners prog fuel inst)
  | .select _ _ vt vf _ =>
    let b1 := if prog.vrc vt != .none then [vt] else []
    let b2 := if prog.vrc vf != .none then vregSetInsert vf b1 else b1
    ([], b2)
  | .call _ callee args _ =>
    match callee with
    | .s1UserMutating =>
      let ow := args.filter (fun u => prog.vrc u != .none)
      (ow, rcInstMemOwners prog fuel inst)
    | _ =>
      let brDirect := args.filter (fun u => prog.vrc u != .none)
      ([], vregSetUnion brDirect (rcInstMemOwners prog fuel inst))
  | .rcDup v _ =>
    ([], if prog.vrc v != .none then [v] else [])
  | .rcDrop v _ =>
    (if prog.vrc v != .none then [v] else [], [])
  | .intDup v _ =>
    ([], if prog.vrc v != .none then [v] else [])
  | .intDrop v _ =>
    (if prog.vrc v != .none then [v] else [], [])
  | _ => ([], [])

/-- All RC vregs used by `inst` (union of owned and borrowed RC uses, including
    all interior-pointer base owners for `loadI64`, `storeI64`, `loadF64`, `storeF64`). -/
def instRcUses (prog : SsaProg) (fuel : Nat) (inst : IrInst) : List VReg :=
  let (ow, br) := instRcOperands prog fuel inst
  vregSetUnion ow br

/-- Backward liveness transfer function for a single instruction:
    `liveBefore = (liveAfter \ def(inst)) ∪ instRcUses(inst)`. -/
def liveBeforeInst (prog : SsaProg) (fuel : Nat) (inst : IrInst)
    (liveAfter : List VReg) : List VReg :=
  let afterDef :=
    match inst.defVReg with
    | some d => if prog.vrc d != .none then vregSetRemove d liveAfter else liveAfter
    | none   => liveAfter
  vregSetUnion (instRcUses prog fuel inst) afterDef

/-- Computes backward `liveBefore` for a sequence of instructions given `liveOut`. -/
def liveBeforeSeq (prog : SsaProg) (fuel : Nat) :
    List IrInst → List VReg → List VReg
  | [], liveOut => liveOut
  | inst :: rest, liveOut =>
    liveBeforeInst prog fuel inst (liveBeforeSeq prog fuel rest liveOut)

/-- Computes `liveAfter` list for each instruction in a block (aligned 1-to-1 with `insts`),
    mirroring `compute_block_live_after` in `rc_pass_live.zed`. -/
def computeBlockLiveAfter (prog : SsaProg) (fuel : Nat) :
    List IrInst → List VReg → List (List VReg)
  | [], _ => []
  | _ :: rest, liveOut =>
    liveBeforeSeq prog fuel rest liveOut :: computeBlockLiveAfter prog fuel rest liveOut

theorem computeBlockLiveAfter_length (prog : SsaProg) (fuel : Nat)
    (insts : List IrInst) (liveOut : List VReg) :
    (computeBlockLiveAfter prog fuel insts liveOut).length = insts.length := by
  induction insts with
  | nil => rfl
  | cons _ rest ih =>
    simp [computeBlockLiveAfter, ih]

/-- Every base owner of an `IR_LOAD_F64` is in its `instRcUses`. -/
theorem loadF64_owners_in_rcUses (prog : SsaProg) (fuel : Nat)
    (dst base : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ instRcUses prog fuel (.loadF64 dst base off) := by
  simp only [instRcUses, instRcOperands, rcInstMemOwners]
  rw [mem_vregSetUnion_iff]
  exact Or.inr hOwn

/-- Every base owner of an `IR_STORE_F64` is in its `instRcUses`. -/
theorem storeF64_owners_in_rcUses (prog : SsaProg) (fuel : Nat)
    (base val : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ instRcUses prog fuel (.storeF64 base val off) := by
  simp only [instRcUses, instRcOperands, rcInstMemOwners]
  rw [mem_vregSetUnion_iff]
  exact Or.inr hOwn

/-- Every base owner of an `IR_LOAD_I64` is in its `instRcUses`. -/
theorem loadI64_owners_in_rcUses (prog : SsaProg) (fuel : Nat)
    (dst base : VReg) (off : ByteOff) (rc : RcKind) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ instRcUses prog fuel (.loadI64 dst base off rc) := by
  simp only [instRcUses, instRcOperands, rcInstMemOwners]
  rw [mem_vregSetUnion_iff]
  exact Or.inr hOwn

/-- Every base owner of an `IR_STORE_I64` is in its `instRcUses`. -/
theorem storeI64_owners_in_rcUses (prog : SsaProg) (fuel : Nat)
    (base val : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ instRcUses prog fuel (.storeI64 base val off) := by
  simp only [instRcUses, instRcOperands, rcInstMemOwners]
  rw [mem_vregSetUnion_iff]
  exact Or.inr hOwn

/-- Every RC use of `inst` is guaranteed to be in `liveBeforeInst`. -/
theorem instRcUses_subset_liveBefore (prog : SsaProg) (fuel : Nat)
    (inst : IrInst) (liveAfter : List VReg) (u : VReg)
    (hUse : u ∈ instRcUses prog fuel inst) :
    u ∈ liveBeforeInst prog fuel inst liveAfter := by
  unfold liveBeforeInst
  rw [mem_vregSetUnion_iff]
  exact Or.inl hUse

/-- Any vreg in `liveAfter` not defined by `inst` stays in `liveBeforeInst`. -/
theorem liveAfter_preserved_in_liveBefore (prog : SsaProg) (fuel : Nat)
    (inst : IrInst) (liveAfter : List VReg) (u : VReg)
    (hLive : u ∈ liveAfter)
    (hNotDef : inst.defVReg ≠ some u) :
    u ∈ liveBeforeInst prog fuel inst liveAfter := by
  unfold liveBeforeInst
  rw [mem_vregSetUnion_iff]
  apply Or.inr
  cases hD : inst.defVReg with
  | none => exact hLive
  | some d =>
    simp only
    split
    · rw [mem_vregSetRemove_iff]
      refine ⟨hLive, ?_⟩
      intro hEq
      subst hEq
      exact hNotDef hD
    · exact hLive

/-- `IR_LOAD_F64` owner liveness theorem:
    Every base owner `o` of `base` is guaranteed to be in `liveBeforeInst` at the
    `IR_LOAD_F64` instruction (so Perceus never drops `o` before the F64 load). -/
theorem loadF64_owner_live_before (prog : SsaProg) (fuel : Nat)
    (dst base : VReg) (off : ByteOff) (liveAfter : List VReg) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ liveBeforeInst prog fuel (.loadF64 dst base off) liveAfter :=
  instRcUses_subset_liveBefore prog fuel (.loadF64 dst base off) liveAfter o
    (loadF64_owners_in_rcUses prog fuel dst base off o hOwn)

/-- `IR_STORE_F64` owner liveness theorem:
    Every base owner `o` of `base` is guaranteed to be in `liveBeforeInst` at the
    `IR_STORE_F64` instruction (so Perceus never drops `o` before the F64 store). -/
theorem storeF64_owner_live_before (prog : SsaProg) (fuel : Nat)
    (base val : VReg) (off : ByteOff) (liveAfter : List VReg) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base) :
    o ∈ liveBeforeInst prog fuel (.storeF64 base val off) liveAfter :=
  instRcUses_subset_liveBefore prog fuel (.storeF64 base val off) liveAfter o
    (storeF64_owners_in_rcUses prog fuel base val off o hOwn)

/-- Back-propagation through a prefix of non-defining instructions:
    if `o` is live before `suffix` and no instruction in `prefixInsts` defines `o`,
    then `o` is live at the entry of `prefixInsts ++ suffix`. -/
theorem liveBeforeSeq_backprop (prog : SsaProg) (fuel : Nat)
    (prefixInsts suffix : List IrInst) (liveOut : List VReg) (o : VReg)
    (hLiveSuffix : o ∈ liveBeforeSeq prog fuel suffix liveOut)
    (hNoDef : ∀ ins ∈ prefixInsts, ins.defVReg ≠ some o) :
    o ∈ liveBeforeSeq prog fuel (prefixInsts ++ suffix) liveOut := by
  induction prefixInsts with
  | nil => exact hLiveSuffix
  | cons ins rest ih =>
    simp only [List.cons_append, liveBeforeSeq]
    apply liveAfter_preserved_in_liveBefore prog fuel ins _ o
    · exact ih (fun x hx => hNoDef x (List.mem_cons_of_mem ins hx))
    · exact hNoDef ins (List.mem_cons_self ..)

/-- End-to-end F64 owner liveness across a block prefix:
    if an `IR_LOAD_F64` or `IR_STORE_F64` appears after `prefixInsts` (which do not
    redefine `o`), then `o` stays live throughout the entire prefix up to the F64 op,
    so no dead-borrowed drop of `o` can be emitted anywhere before the F64 op! -/
theorem f64_access_keeps_owner_live_through_prefix (prog : SsaProg) (fuel : Nat)
    (prefixInsts tailInsts : List IrInst) (liveOut : List VReg)
    (f64Inst : IrInst) (base : VReg) (o : VReg)
    (hIsF64 : (∃ dst off, f64Inst = .loadF64 dst base off) ∨
              (∃ val off, f64Inst = .storeF64 base val off))
    (hOwn : o ∈ rcMemBaseOwners prog fuel base)
    (hNoDef : ∀ ins ∈ prefixInsts, ins.defVReg ≠ some o) :
    o ∈ liveBeforeSeq prog fuel (prefixInsts ++ f64Inst :: tailInsts) liveOut := by
  apply liveBeforeSeq_backprop prog fuel prefixInsts (f64Inst :: tailInsts) liveOut o _ hNoDef
  simp only [liveBeforeSeq]
  cases hIsF64 with
  | inl hL =>
    rcases hL with ⟨dst, off, hEq⟩
    subst hEq
    exact loadF64_owner_live_before prog fuel dst base off _ o hOwn
  | inr hS =>
    rcases hS with ⟨val, off, hEq⟩
    subst hEq
    exact storeF64_owner_live_before prog fuel base val off _ o hOwn

/-- Concrete operational safety of `IR_LOAD_F64` under `OwnerSound` + owner liveness:
    if every live vreg's heap object is live in `h`, then `heapLoadF64` succeeds with
    exact bit-pattern and zero UAF trap. -/
theorem loadF64_exec_no_uaf (prog : SsaProg) (fuel : Nat) (h : HeapState)
    (env : VReg → Val) (base : VReg) (off : ByteOff)
    (oid : ObjId) (baseOff : ByteOff)
    (hBase : env base = .intPtr oid baseOff)
    (hSnd : OwnerSound prog fuel env)
    (hOwnersLive : ∀ o, o ∈ rcMemBaseOwners prog fuel base →
      ∀ oid', env o = .heapPtr oid' → ObjLive h oid') :
    ∃ bits, heapLoadF64 h oid (baseOff + off) = some bits := by
  have ⟨o, hIn, hEnvO⟩ := hSnd base oid (Or.inr ⟨baseOff, hBase⟩)
  have hLive : ObjLive h oid := hOwnersLive o hIn oid hEnvO
  exact heapLoadF64_of_live h oid (baseOff + off) hLive

/-- Concrete operational safety of `IR_STORE_F64` under `OwnerSound` + owner liveness:
    `heapStoreF64` succeeds, preserves `HeapWf`, preserves liveness of all objects,
    and writes the exact IEEE-754 bit-pattern. -/
theorem storeF64_exec_no_uaf (prog : SsaProg) (fuel : Nat) (h : HeapState)
    (env : VReg → Val) (base : VReg) (off : ByteOff) (bits : F64Bits)
    (oid : ObjId) (baseOff : ByteOff)
    (hWf : HeapWf h)
    (hBase : env base = .intPtr oid baseOff)
    (hSnd : OwnerSound prog fuel env)
    (hOwnersLive : ∀ o, o ∈ rcMemBaseOwners prog fuel base →
      ∀ oid', env o = .heapPtr oid' → ObjLive h oid') :
    ∃ h', heapStoreF64 h oid (baseOff + off) bits = some h' ∧
          HeapWf h' ∧
          heapLoadF64 h' oid (baseOff + off) = some bits := by
  have ⟨o, hIn, hEnvO⟩ := hSnd base oid (Or.inr ⟨baseOff, hBase⟩)
  have hLive : ObjLive h oid := hOwnersLive o hIn oid hEnvO
  have ⟨h', hSt⟩ := heapStoreF64_of_live h oid (baseOff + off) bits hLive
  exact ⟨h', hSt,
         heapStoreF64_preserves_wf h h' oid (baseOff + off) bits hWf hSt,
         heapLoadF64_after_storeF64_same h h' oid (baseOff + off) bits hSt⟩

/-! ============================================================================
    Part 4: Pillar 3 — Guarded BigInt `s1_int_dup` Owner Preservation &
            Refcount Conservation (`lower_arr_fast.zed`, `rc_pass_emit.zed`)
    ============================================================================ -/

/-- When `g_s1_bigint_active == false`, guarded `s1_int_dup` is an exact no-op. -/
theorem guardedIntDup_inactive_noop (h : HeapState) (v : Val)
    (hInactive : h.bigintActive = false) :
    heapGuardedIntDup h v = some h := by
  simp [heapGuardedIntDup, hInactive]

/-- For an unboxed small immediate integer, guarded `s1_int_dup` is an exact no-op
    even when `g_s1_bigint_active == true`. -/
theorem guardedIntDup_smallInt_noop (h : HeapState) (n : Int) :
    heapGuardedIntDup h (.smallInt n) = some h := by
  unfold heapGuardedIntDup
  split <;> rfl

/-- When `g_s1_bigint_active == false`, guarded `s1_int_drop` is an exact no-op. -/
theorem guardedIntDrop_inactive_noop (h : HeapState) (v : Val)
    (hInactive : h.bigintActive = false) :
    heapGuardedIntDrop h v = some h := by
  simp [heapGuardedIntDrop, hInactive]

/-- For an unboxed small immediate integer, guarded `s1_int_drop` is an exact no-op. -/
theorem guardedIntDrop_smallInt_noop (h : HeapState) (n : Int) :
    heapGuardedIntDrop h (.smallInt n) = some h := by
  unfold heapGuardedIntDrop
  split <;> rfl

/-- Guarded `s1_int_dup` always preserves `HeapWf`. -/
theorem guardedIntDup_preserves_wf (h h' : HeapState) (v : Val)
    (hWf : HeapWf h) (hStep : heapGuardedIntDup h v = some h') :
    HeapWf h' := by
  unfold heapGuardedIntDup at hStep
  split at hStep
  · injection hStep with hEq; subst hEq; exact hWf
  · cases v with
    | bigInt oid _ => exact heapDupObj_preserves_wf h h' oid hWf hStep
    | _ => injection hStep with hEq; subst hEq; exact hWf

/-- Guarded `s1_int_drop` always preserves `HeapWf`. -/
theorem guardedIntDrop_preserves_wf (h h' : HeapState) (v : Val)
    (hWf : HeapWf h) (hStep : heapGuardedIntDrop h v = some h') :
    HeapWf h' := by
  unfold heapGuardedIntDrop at hStep
  split at hStep
  · injection hStep with hEq; subst hEq; exact hWf
  · cases v with
    | bigInt oid _ => exact heapDropLeaf_preserves_wf h h' oid hWf hStep
    | _ => injection hStep with hEq; subst hEq; exact hWf

/-- Guarded `s1_int_dup` followed immediately by guarded `s1_int_drop` on a live
    BigInt restores its exact refcount and liveness! -/
theorem guardedIntDup_then_drop_exact_rc (h h1 h2 : HeapState) (oid : ObjId) (n : Int)
    (obj : HeapObj)
    (hAct : h.bigintActive = true)
    (hO : h.objs oid = some obj)
    (hAlive : obj.alive = true)
    (hRc : obj.rc ≥ 1)
    (hDup : heapGuardedIntDup h (.bigInt oid n) = some h1)
    (hDrop : heapGuardedIntDrop h1 (.bigInt oid n) = some h2) :
    h2.objs oid = some obj ∧ h2.totalFrees = h.totalFrees := by
  unfold heapGuardedIntDup at hDup
  simp only [hAct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDup
  unfold heapDupObj at hDup
  simp only [hO, hAlive, hRc, decide_true, Bool.and_self, ↓reduceIte] at hDup
  injection hDup with hEq1
  subst hEq1
  unfold heapGuardedIntDrop at hDrop
  simp only [HeapState.setObj, hAct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDrop
  unfold heapDropLeaf at hDrop
  simp only [HeapState.setObj, ↓reduceIte] at hDrop
  have hRc1 : obj.rc + 1 ≥ 1 := by omega
  simp only [hRc1, decide_true, Bool.and_self, ↓reduceIte] at hDrop
  have hSub : obj.rc + 1 - 1 = obj.rc := by omega
  simp only [hSub, hRc, decide_true, ↓reduceIte] at hDrop
  injection hDrop with hEq2
  subst hEq2
  constructor
  · simp only [↓reduceIte]
    cases obj with
    | mk kind alive rc i64s f64s ch =>
      simp only at hAlive
      subst hAlive
      rfl
  · rfl

/-- Core BigInt Owner-Preservation Theorem (`load` -> guarded `s1_int_dup` -> `s1_rc_drop(owner)`):
    Suppose an array container `arrOid` has `rc = 1` and owns a single BigInt element `biOid`
    (with `biOid ≠ arrOid`, `biObj.rc = r ≥ 1`, `childBigInts = [biOid]`).
    If Perceus keeps `arrOid` live until AFTER `s1_int_dup(biOid)` executes, and only then
    emits `s1_rc_drop(arrOid)`, then:
    1. `heapGuardedIntDup` succeeds, raising `biOid.rc` to `r + 1`.
    2. `heapDropObj` frees `arrOid` and drops its child `biOid` from `r + 1` back to `r ≥ 1`.
    3. `biOid` remains ALIVE with exact refcount `r` and exact integer payload, with zero UAF! -/
theorem guardedIntDup_before_owner_drop_preserves_bigint
    (h : HeapState) (arrOid biOid : ObjId) (arrObj biObj : HeapObj) (n : Int)
    (hWf : HeapWf h)
    (hAct : h.bigintActive = true)
    (hNe : biOid ≠ arrOid)
    (hArr : h.objs arrOid = some arrObj)
    (hArrAlive : arrObj.alive = true)
    (hArrRc : arrObj.rc = 1)
    (hArrChildren : arrObj.childBigInts = [biOid])
    (hBi : h.objs biOid = some biObj)
    (hBiAlive : biObj.alive = true)
    (hBiRc : biObj.rc ≥ 1) :
    ∃ h1 h2,
      heapGuardedIntDup h (.bigInt biOid n) = some h1 ∧
      heapDropObj h1 arrOid = some h2 ∧
      HeapWf h2 ∧
      ObjLive h2 biOid ∧
      h2.objs biOid = some biObj ∧
      h2.totalFrees = h.totalFrees + 1 := by
  -- Step 1: guarded s1_int_dup(biOid)
  have hDup : heapGuardedIntDup h (.bigInt biOid n) =
      some (h.setObj biOid { biObj with rc := biObj.rc + 1 }) := by
    unfold heapGuardedIntDup heapDupObj
    simp [hAct, hBi, hBiAlive, hBiRc]
  let h1 := h.setObj biOid { biObj with rc := biObj.rc + 1 }
  have hWf1 : HeapWf h1 := guardedIntDup_preserves_wf h h1 (.bigInt biOid n) hWf hDup
  -- Step 2: s1_rc_drop(arrOid)
  have h1Arr : h1.objs arrOid = some arrObj := by
    simp [h1, HeapState.setObj, Ne.symm hNe, hArr]
  have h1Bi : h1.objs biOid = some { biObj with rc := biObj.rc + 1 } := by
    simp [h1, HeapState.setObj]
  let hDead := { (h1.setObj arrOid { arrObj with rc := 0, alive := false }) with
                 totalFrees := h1.totalFrees + 1 }
  have hDeadBi : hDead.objs biOid = some { biObj with rc := biObj.rc + 1 } := by
    simp [hDead, HeapState.setObj, hNe, h1Bi]
  have hDropLeaf : heapDropLeaf hDead biOid =
      some { (hDead.setObj biOid { biObj with rc := biObj.rc, alive := true }) with
             totalFrees := hDead.totalFrees } := by
    unfold heapDropLeaf
    rw [hDeadBi]
    have hGe1 : biObj.rc + 1 ≥ 1 := by omega
    have hSub : biObj.rc + 1 - 1 = biObj.rc := by omega
    simp [hBiAlive, hGe1, hSub, hBiRc]
  let h2 := { (hDead.setObj biOid { biObj with rc := biObj.rc, alive := true }) with
              totalFrees := hDead.totalFrees }
  have hDrop : heapDropObj h1 arrOid = some h2 := by
    unfold heapDropObj
    rw [h1Arr]
    simp only [hArrAlive, hArrRc, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte,
               Nat.sub_self, Nat.not_le.mpr Nat.zero_lt_one]
    have hCh : heapDropChildren hDead arrObj.childBigInts = some h2 := by
      rw [hArrChildren]
      simp only [heapDropChildren, hDropLeaf]; rfl
    exact hCh
  have hWf2 : HeapWf h2 := heapDropObj_preserves_wf h1 h2 arrOid hWf1 hDrop
  have h2Bi : h2.objs biOid = some biObj := by
    simp only [h2, HeapState.setObj, ↓reduceIte]
    cases biObj with
    | mk kind alive rc i64s f64s ch =>
      simp only at hBiAlive
      subst hBiAlive
      rfl
  refine ⟨h1, h2, hDup, hDrop, hWf2, ⟨biObj, h2Bi, hBiAlive, hBiRc⟩, h2Bi, ?_⟩
  simp [h2, hDead, h1, HeapState.setObj]

/-- Generalization when the container `arrOid` has `rc >= 2` (still shared after drop):
    `s1_int_dup(biOid)` followed by `s1_rc_drop(arrOid)` leaves BOTH `arrOid` (with `rc - 1 >= 1`)
    and `biOid` (with `rc + 1 >= 2`) live and well-formed, with zero frees. -/
theorem guardedIntDup_before_shared_owner_drop_preserves_both
    (h : HeapState) (arrOid biOid : ObjId) (arrObj biObj : HeapObj) (n : Int)
    (hWf : HeapWf h)
    (hAct : h.bigintActive = true)
    (hNe : biOid ≠ arrOid)
    (hArr : h.objs arrOid = some arrObj)
    (hArrAlive : arrObj.alive = true)
    (hArrRc : arrObj.rc ≥ 2)
    (hBi : h.objs biOid = some biObj)
    (hBiAlive : biObj.alive = true)
    (hBiRc : biObj.rc ≥ 1) :
    ∃ h1 h2,
      heapGuardedIntDup h (.bigInt biOid n) = some h1 ∧
      heapDropObj h1 arrOid = some h2 ∧
      HeapWf h2 ∧
      ObjLive h2 arrOid ∧
      ObjLive h2 biOid ∧
      h2.totalFrees = h.totalFrees := by
  have hDup : heapGuardedIntDup h (.bigInt biOid n) =
      some (h.setObj biOid { biObj with rc := biObj.rc + 1 }) := by
    unfold heapGuardedIntDup heapDupObj
    simp [hAct, hBi, hBiAlive, hBiRc]
  let h1 := h.setObj biOid { biObj with rc := biObj.rc + 1 }
  have hWf1 : HeapWf h1 := guardedIntDup_preserves_wf h h1 (.bigInt biOid n) hWf hDup
  have h1Arr : h1.objs arrOid = some arrObj := by
    simp [h1, HeapState.setObj, Ne.symm hNe, hArr]
  have hArrGe1 : arrObj.rc ≥ 1 := by omega
  have hArrSubGe1 : arrObj.rc - 1 ≥ 1 := by omega
  let h2 := h1.setObj arrOid { arrObj with rc := arrObj.rc - 1 }
  have hDrop : heapDropObj h1 arrOid = some h2 := by
    unfold heapDropObj
    rw [h1Arr]
    simp [hArrAlive, hArrGe1, hArrSubGe1, h2]
  have hWf2 : HeapWf h2 := heapDropObj_preserves_wf h1 h2 arrOid hWf1 hDrop
  have hLiveArr : ObjLive h2 arrOid :=
    ⟨{ arrObj with rc := arrObj.rc - 1 }, HeapState.setObj_same _ _ _, hArrAlive, hArrSubGe1⟩
  have hLiveBi : ObjLive h2 biOid := by
    refine ⟨{ biObj with rc := biObj.rc + 1 }, ?_, hBiAlive, by simp only; omega⟩
    rw [HeapState.setObj_other _ _ _ _ hNe]
    exact HeapState.setObj_same _ _ _
  refine ⟨h1, h2, hDup, hDrop, hWf2, hLiveArr, hLiveBi, ?_⟩
  simp [h2, h1, HeapState.setObj]

/-! ============================================================================
    Part 5: Pillar 4 — Fail-Closed `irVerifyNoInteriorUaf` Dead-Owner Drop
            Ordering, Verifier Soundness, and Emitter Completeness
    ============================================================================ -/

/-- Concrete machine state pairing Perceus heap with SSA register environment. -/
structure ExecState where
  heap : HeapState
  env  : VReg → Val

/-- Concrete execution outcome distinguishing clean completion, UAF trap, and type trap. -/
inductive ExecOutcome where
  | ok       (st : ExecState) : ExecOutcome
  | uafTrap  : ExecOutcome
  | typeTrap : ExecOutcome

/-- Updates a single SSA vreg in `ExecState`. -/
def ExecState.setReg (st : ExecState) (v : VReg) (val : Val) : ExecState :=
  { st with env := fun x => if x = v then val else st.env x }

/-- Single-step concrete operational semantics for `IrInst`.
    - `loadI64`, `storeI64`, `loadF64`, `storeF64` dereference `st.env base` and return
      `.uafTrap` if the backing heap object is freed/poisoned (`rc = 0`, `alive = false`).
    - `rcDup` / `rcDrop` / `intDup` / `intDrop` update Perceus refcounts and trap on UAF.
    - Pure read-only runtime helpers leave all live heap payloads untouched. -/
def stepInst (st : ExecState) (inst : IrInst) : ExecOutcome :=
  match inst with
  | .param _ _ _ => .ok st
  | .constI64 dst n _ => .ok (st.setReg dst (.smallInt n))
  | .constF64 dst bits _ => .ok (st.setReg dst (.f64 bits))
  | .addPtr dst base off =>
    match st.env base with
    | .intPtr oid cur => .ok (st.setReg dst (.intPtr oid (cur + off)))
    | .heapPtr oid    => .ok (st.setReg dst (.intPtr oid off))
    | _               => .typeTrap
  | .loadI64 dst base off _ =>
    match (st.env base).derefAddr? off with
    | some (oid, effOff) =>
      match heapLoadI64 st.heap oid effOff with
      | some v => .ok (st.setReg dst v)
      | none   => .uafTrap
    | none => .typeTrap
  | .storeI64 base val off =>
    match (st.env base).derefAddr? off with
    | some (oid, effOff) =>
      match heapStoreI64 st.heap oid effOff (st.env val) with
      | some h' => .ok { st with heap := h' }
      | none    => .uafTrap
    | none => .typeTrap
  | .loadF64 dst base off =>
    match (st.env base).derefAddr? off with
    | some (oid, effOff) =>
      match heapLoadF64 st.heap oid effOff with
      | some bits => .ok (st.setReg dst (.f64 bits))
      | none      => .uafTrap
    | none => .typeTrap
  | .storeF64 base val off =>
    match (st.env base).derefAddr? off, st.env val with
    | some (oid, effOff), .f64 bits =>
      match heapStoreF64 st.heap oid effOff bits with
      | some h' => .ok { st with heap := h' }
      | none    => .uafTrap
    | _, _ => .typeTrap
  | .select dst cond vt vf _ =>
    match st.env cond with
    | .smallInt n =>
      let chosen := if n ≠ 0 then st.env vt else st.env vf
      .ok (st.setReg dst chosen)
    | _ => .typeTrap
  | .call dst callee args _ =>
    match callee with
    | .s1RcDup =>
      match args with
      | [v] =>
        match st.env v with
        | .heapPtr oid =>
          match heapDupObj st.heap oid with
          | some h' => .ok ({ st with heap := h' }.setReg dst (.smallInt 0))
          | none    => .uafTrap
        | _ => .ok (st.setReg dst (.smallInt 0))
      | _ => .typeTrap
    | .s1RcDrop =>
      match args with
      | [v] =>
        match st.env v with
        | .heapPtr oid =>
          match heapDropObj st.heap oid with
          | some h' => .ok ({ st with heap := h' }.setReg dst (.smallInt 0))
          | none    => .uafTrap
        | _ => .ok (st.setReg dst (.smallInt 0))
      | _ => .typeTrap
    | .s1IntDup =>
      match args with
      | [v] =>
        match heapGuardedIntDup st.heap (st.env v) with
        | some h' => .ok ({ st with heap := h' }.setReg dst (.smallInt 0))
        | none    => .uafTrap
      | _ => .typeTrap
    | .s1IntDrop =>
      match args with
      | [v] =>
        match heapGuardedIntDrop st.heap (st.env v) with
        | some h' => .ok ({ st with heap := h' }.setReg dst (.smallInt 0))
        | none    => .uafTrap
      | _ => .typeTrap
    | .s1ArrSet | .s1ArrDrop | .s1BoxAlloc | .s1UserMutating =>
      .ok (st.setReg dst (.smallInt 0))
    | _ =>
      -- Pure read-only runtime helpers preserve heap verbatim
      .ok (st.setReg dst (.smallInt 0))
  | .rcDup v _ =>
    match st.env v with
    | .heapPtr oid =>
      match heapDupObj st.heap oid with
      | some h' => .ok { st with heap := h' }
      | none    => .uafTrap
    | _ => .typeTrap
  | .rcDrop v _ =>
    match st.env v with
    | .heapPtr oid =>
      match heapDropObj st.heap oid with
      | some h' => .ok { st with heap := h' }
      | none    => .uafTrap
    | _ => .typeTrap
  | .intDup v _ =>
    match heapGuardedIntDup st.heap (st.env v) with
    | some h' => .ok { st with heap := h' }
    | none    => .uafTrap
  | .intDrop v _ =>
    match heapGuardedIntDrop st.heap (st.env v) with
    | some h' => .ok { st with heap := h' }
    | none    => .uafTrap
  | .nop => .ok st

/-- Multi-step execution of an instruction block. -/
def execInsts : ExecState → List IrInst → ExecOutcome
  | st, [] => .ok st
  | st, inst :: rest =>
    match stepInst st inst with
    | .ok st'   => execInsts st' rest
    | .uafTrap  => .uafTrap
    | .typeTrap => .typeTrap

/-- Specific fail-closed rejection reasons returned by `irVerifyNoInteriorUaf`. -/
inductive VerifyError where
  | unresolvedInteriorBase (base : VReg) : VerifyError
  | deadOwnerLoadI64       (base : VReg) : VerifyError
  | deadOwnerStoreI64      (base : VReg) : VerifyError
  | deadOwnerLoadF64       (base : VReg) : VerifyError
  | deadOwnerStoreF64      (base : VReg) : VerifyError
  | deadOwnerIntDup        (val : VReg)  : VerifyError
  | deadOwnerCallArg       (arg : VReg)  : VerifyError
  | doubleDropOwner        (owner : VReg) : VerifyError
  deriving DecidableEq, Repr

/-- Abstract state maintained by the fail-closed verifier `irVerifyNoInteriorUaf`.
    - `droppedOwners`: RC owner vregs already dropped earlier in the block.
    - `loadedIntOwners`: map from loaded `RC_INT` vreg to the backing container owner(s)
      that must remain live until guarded `s1_int_dup` runs. -/
structure VerifyState where
  droppedOwners   : List VReg
  loadedIntOwners : List (VReg × List VReg)
  deriving DecidableEq, Repr

/-- Looks up the backing owners for a loaded `int` vreg in `loadedIntOwners`. -/
def lookupLoadedOwners (tbl : List (VReg × List VReg)) (v : VReg) : List VReg :=
  match tbl.find? (fun p => p.1 == v) with
  | some (_, owners) => owners
  | none             => []

/-- Single-instruction fail-closed verification step for `ir_verify_no_interior_uaf`.
    Fail-closed design:
    - Any memory op (`loadI64`, `storeI64`, `loadF64`, `storeF64`) whose `rcMemBaseOwners`
      is empty (unresolved base) OR intersects `droppedOwners` is REJECTED.
    - Any `intDup` (or `call .s1IntDup`) on a loaded `RC_INT` whose backing owner is in
      `droppedOwners` is REJECTED.
    - Any `rcDrop` (or `call .s1RcDrop`) on an already-dropped owner is REJECTED.
    - Any `call` passing an interior pointer whose owner is in `droppedOwners` is REJECTED. -/
def verifyInstStep (prog : SsaProg) (fuel : Nat) (vst : VerifyState) (inst : IrInst) :
    Except VerifyError VerifyState :=
  match inst with
  | .loadI64 dst base _ resRc =>
    let owners := rcMemBaseOwners prog fuel base
    if owners.isEmpty then
      .error (.unresolvedInteriorBase base)
    else if vregSetIntersects owners vst.droppedOwners then
      .error (.deadOwnerLoadI64 base)
    else
      let tbl' := if resRc == .int then (dst, owners) :: vst.loadedIntOwners else vst.loadedIntOwners
      .ok { vst with loadedIntOwners := tbl' }
  | .storeI64 base _ _ =>
    let owners := rcMemBaseOwners prog fuel base
    if owners.isEmpty then
      .error (.unresolvedInteriorBase base)
    else if vregSetIntersects owners vst.droppedOwners then
      .error (.deadOwnerStoreI64 base)
    else
      .ok vst
  | .loadF64 _ base _ =>
    let owners := rcMemBaseOwners prog fuel base
    if owners.isEmpty then
      .error (.unresolvedInteriorBase base)
    else if vregSetIntersects owners vst.droppedOwners then
      .error (.deadOwnerLoadF64 base)
    else
      .ok vst
  | .storeF64 base _ _ =>
    let owners := rcMemBaseOwners prog fuel base
    if owners.isEmpty then
      .error (.unresolvedInteriorBase base)
    else if vregSetIntersects owners vst.droppedOwners then
      .error (.deadOwnerStoreF64 base)
    else
      .ok vst
  | .intDup v _ =>
    let owners := lookupLoadedOwners vst.loadedIntOwners v
    if vregSetIntersects owners vst.droppedOwners then
      .error (.deadOwnerIntDup v)
    else
      .ok vst
  | .rcDrop v _ =>
    if v ∈ vst.droppedOwners then
      .error (.doubleDropOwner v)
    else
      .ok { vst with droppedOwners := vregSetInsert v vst.droppedOwners }
  | .call _ callee args _ =>
    match callee with
    | .s1RcDrop =>
      match args with
      | [v] =>
        if v ∈ vst.droppedOwners then
          .error (.doubleDropOwner v)
        else
          .ok { vst with droppedOwners := vregSetInsert v vst.droppedOwners }
      | _ => .ok vst
    | .s1IntDup =>
      match args with
      | [v] =>
        let owners := lookupLoadedOwners vst.loadedIntOwners v
        if vregSetIntersects owners vst.droppedOwners then
          .error (.deadOwnerIntDup v)
        else
          .ok vst
      | _ => .ok vst
    | _ =>
      let owners := rcInstMemOwners prog fuel inst
      if vregSetIntersects owners vst.droppedOwners then
        .error (.deadOwnerCallArg (args.headD 0))
      else
        .ok vst
  | _ => .ok vst

/-- Runs the fail-closed `ir_verify_no_interior_uaf` verifier across an instruction sequence. -/
def verifyBlockAux (prog : SsaProg) (fuel : Nat) :
    VerifyState → List IrInst → Except VerifyError VerifyState
  | vst, [] => .ok vst
  | vst, inst :: rest =>
    match verifyInstStep prog fuel vst inst with
    | .ok vst'  => verifyBlockAux prog fuel vst' rest
    | .error e  => .error e

/-- Top-level Boolean predicate `irVerifyNoInteriorUaf`. Returns `true` iff every
    interior-pointer access and guarded `s1_int_dup` strictly precedes any drop of its
    owning container(s), with zero unresolved interior bases and zero double drops. -/
def irVerifyNoInteriorUaf (prog : SsaProg) (fuel : Nat) (insts : List IrInst) : Bool :=
  match verifyBlockAux prog fuel { droppedOwners := [], loadedIntOwners := [] } insts with
  | .ok _    => true
  | .error _ => false

/-- Monotonicity: once an owner is recorded in `droppedOwners`, it stays dropped. -/
theorem verifyInstStep_dropped_mono (prog : SsaProg) (fuel : Nat)
    (vst vst' : VerifyState) (inst : IrInst) (o : VReg)
    (hOk : verifyInstStep prog fuel vst inst = .ok vst')
    (hIn : o ∈ vst.droppedOwners) :
    o ∈ vst'.droppedOwners := by
  cases inst with
  | loadI64 dst base off resRc =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · injection hOk with hEq; subst hEq; exact hIn
  | storeI64 base val off =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · injection hOk with hEq; subst hEq; exact hIn
  | loadF64 dst base off =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · injection hOk with hEq; subst hEq; exact hIn
  | storeF64 base val off =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · injection hOk with hEq; subst hEq; exact hIn
  | intDup v hint =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · injection hOk with hEq; subst hEq; exact hIn
  | rcDrop v hint =>
    unfold verifyInstStep at hOk
    simp only at hOk
    split at hOk
    · cases hOk
    · injection hOk with hEq; subst hEq
      exact (mem_vregSetInsert_iff v o vst.droppedOwners).2 (Or.inr hIn)
  | call dst callee args hint =>
    unfold verifyInstStep at hOk
    simp only at hOk
    cases callee with
    | s1RcDrop =>
      cases args with
      | nil => injection hOk with hEq; subst hEq; exact hIn
      | cons v vs =>
        cases vs with
        | nil =>
          simp only at hOk
          split at hOk
          · cases hOk
          · injection hOk with hEq; subst hEq
            exact (mem_vregSetInsert_iff v o vst.droppedOwners).2 (Or.inr hIn)
        | cons _ _ => injection hOk with hEq; subst hEq; exact hIn
    | s1IntDup =>
      cases args with
      | nil => injection hOk with hEq; subst hEq; exact hIn
      | cons v vs =>
        cases vs with
        | nil =>
          simp only at hOk
          split at hOk
          · cases hOk
          · injection hOk with hEq; subst hEq; exact hIn
        | cons _ _ => injection hOk with hEq; subst hEq; exact hIn
    | _ =>
      simp only at hOk
      split at hOk
      · cases hOk
      · injection hOk with hEq; subst hEq; exact hIn
  | _ =>
    unfold verifyInstStep at hOk
    injection hOk with hEq; subst hEq; exact hIn

/-- Fail-closed theorem: `verifyInstStep` rejects `loadF64` whenever any base owner
    has already been dropped. -/
theorem verifyInstStep_rejects_dead_loadF64 (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (dst base : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.loadF64 dst base off) = .error (.deadOwnerLoadF64 base) := by
  unfold verifyInstStep
  simp only
  have hNonEmpty : (rcMemBaseOwners prog fuel base).isEmpty = false := by
    cases hL : rcMemBaseOwners prog fuel base with
    | nil => rw [hL] at hOwn; cases hOwn
    | cons _ _ => rfl
  have hInter : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
    (vregSetIntersects_iff _ _).2 ⟨o, hOwn, hDropped⟩
  simp [hNonEmpty, hInter]

/-- Fail-closed theorem: `verifyInstStep` rejects `storeF64` whenever any base owner
    has already been dropped. -/
theorem verifyInstStep_rejects_dead_storeF64 (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (base val : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.storeF64 base val off) = .error (.deadOwnerStoreF64 base) := by
  unfold verifyInstStep
  simp only
  have hNonEmpty : (rcMemBaseOwners prog fuel base).isEmpty = false := by
    cases hL : rcMemBaseOwners prog fuel base with
    | nil => rw [hL] at hOwn; cases hOwn
    | cons _ _ => rfl
  have hInter : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
    (vregSetIntersects_iff _ _).2 ⟨o, hOwn, hDropped⟩
  simp [hNonEmpty, hInter]

/-- Fail-closed theorem: `verifyInstStep` rejects `loadI64` whenever any base owner
    has already been dropped. -/
theorem verifyInstStep_rejects_dead_loadI64 (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (dst base : VReg) (off : ByteOff) (rc : RcKind) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.loadI64 dst base off rc) = .error (.deadOwnerLoadI64 base) := by
  unfold verifyInstStep
  simp only
  have hNonEmpty : (rcMemBaseOwners prog fuel base).isEmpty = false := by
    cases hL : rcMemBaseOwners prog fuel base with
    | nil => rw [hL] at hOwn; cases hOwn
    | cons _ _ => rfl
  have hInter : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
    (vregSetIntersects_iff _ _).2 ⟨o, hOwn, hDropped⟩
  simp [hNonEmpty, hInter]

/-- Fail-closed theorem: `verifyInstStep` rejects `storeI64` whenever any base owner
    has already been dropped. -/
theorem verifyInstStep_rejects_dead_storeI64 (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (base val : VReg) (off : ByteOff) (o : VReg)
    (hOwn : o ∈ rcMemBaseOwners prog fuel base)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.storeI64 base val off) = .error (.deadOwnerStoreI64 base) := by
  unfold verifyInstStep
  simp only
  have hNonEmpty : (rcMemBaseOwners prog fuel base).isEmpty = false := by
    cases hL : rcMemBaseOwners prog fuel base with
    | nil => rw [hL] at hOwn; cases hOwn
    | cons _ _ => rfl
  have hInter : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
    (vregSetIntersects_iff _ _).2 ⟨o, hOwn, hDropped⟩
  simp [hNonEmpty, hInter]

/-- Fail-closed theorem: `verifyInstStep` rejects `intDup` whenever the loaded BigInt's
    backing container owner has already been dropped. -/
theorem verifyInstStep_rejects_dead_intDup (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (v : VReg) (hint : Nat) (o : VReg)
    (hOwn : o ∈ lookupLoadedOwners vst.loadedIntOwners v)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.intDup v hint) = .error (.deadOwnerIntDup v) := by
  unfold verifyInstStep
  simp only
  have hInter : vregSetIntersects (lookupLoadedOwners vst.loadedIntOwners v) vst.droppedOwners = true :=
    (vregSetIntersects_iff _ _).2 ⟨o, hOwn, hDropped⟩
  simp [hInter]

/-- Fail-closed theorem: `verifyInstStep` rejects any `loadF64` whose interior base has
    empty/unresolved `rcMemBaseOwners` (never silently assumes safety). -/
theorem verifyInstStep_rejects_unresolved_loadF64 (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (dst base : VReg) (off : ByteOff)
    (hEmpty : rcMemBaseOwners prog fuel base = []) :
    verifyInstStep prog fuel vst (.loadF64 dst base off) = .error (.unresolvedInteriorBase base) := by
  unfold verifyInstStep
  simp [hEmpty]

/-- Fail-closed theorem: `verifyInstStep` rejects a double `rcDrop` of the same owner. -/
theorem verifyInstStep_rejects_double_drop (prog : SsaProg) (fuel : Nat)
    (vst : VerifyState) (o : VReg) (hint : Nat)
    (hDropped : o ∈ vst.droppedOwners) :
    verifyInstStep prog fuel vst (.rcDrop o hint) = .error (.doubleDropOwner o) := by
  unfold verifyInstStep
  simp [hDropped]

/-- Verifier Soundness Lemma for `loadF64`:
    If `verifyInstStep` accepts `loadF64 dst base off`, then `rcMemBaseOwners prog fuel base`
    is non-empty AND disjoint from `vst.droppedOwners`. -/
theorem verifyInstStep_ok_loadF64_owners_undropped (prog : SsaProg) (fuel : Nat)
    (vst vst' : VerifyState) (dst base : VReg) (off : ByteOff)
    (hOk : verifyInstStep prog fuel vst (.loadF64 dst base off) = .ok vst') :
    (rcMemBaseOwners prog fuel base).isEmpty = false ∧
    ∀ o, o ∈ rcMemBaseOwners prog fuel base → o ∉ vst.droppedOwners := by
  unfold verifyInstStep at hOk
  simp only at hOk
  split at hOk
  · cases hOk
  · rename_i hNotEmpty
    split at hOk
    · cases hOk
    · rename_i hNotInter
      have hNE : (rcMemBaseOwners prog fuel base).isEmpty = false := by
        cases hE : (rcMemBaseOwners prog fuel base).isEmpty
        · rfl
        · exact absurd hE hNotEmpty
      refine ⟨hNE, ?_⟩
      intro o hIn hDrop
      have hT : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
        (vregSetIntersects_iff _ _).2 ⟨o, hIn, hDrop⟩
      exact hNotInter hT

/-- Verifier Soundness Lemma for `storeF64`:
    If `verifyInstStep` accepts `storeF64 base val off`, then `rcMemBaseOwners prog fuel base`
    is non-empty AND disjoint from `vst.droppedOwners`. -/
theorem verifyInstStep_ok_storeF64_owners_undropped (prog : SsaProg) (fuel : Nat)
    (vst vst' : VerifyState) (base val : VReg) (off : ByteOff)
    (hOk : verifyInstStep prog fuel vst (.storeF64 base val off) = .ok vst') :
    (rcMemBaseOwners prog fuel base).isEmpty = false ∧
    ∀ o, o ∈ rcMemBaseOwners prog fuel base → o ∉ vst.droppedOwners := by
  unfold verifyInstStep at hOk
  simp only at hOk
  split at hOk
  · cases hOk
  · rename_i hNotEmpty
    split at hOk
    · cases hOk
    · rename_i hNotInter
      have hNE : (rcMemBaseOwners prog fuel base).isEmpty = false := by
        cases hE : (rcMemBaseOwners prog fuel base).isEmpty
        · rfl
        · exact absurd hE hNotEmpty
      refine ⟨hNE, ?_⟩
      intro o hIn hDrop
      have hT : vregSetIntersects (rcMemBaseOwners prog fuel base) vst.droppedOwners = true :=
        (vregSetIntersects_iff _ _).2 ⟨o, hIn, hDrop⟩
      exact hNotInter hT

/-- Semantic invariant linking `VerifyState` and `ExecState`:
    Every `RC_PTR` owner vreg NOT in `vst.droppedOwners` points to a LIVE heap object (`rc >= 1`). -/
def UndroppedOwnersLive (prog : SsaProg) (vst : VerifyState) (st : ExecState) : Prop :=
  ∀ o oid, prog.vrc o = .ptr → o ∉ vst.droppedOwners →
    st.env o = .heapPtr oid → ObjLive st.heap oid

/-- Verifier-to-Runtime Safety Theorem for `IR_LOAD_F64`:
    If `verifyInstStep` accepts `loadF64 dst base off`, `OwnerSound` holds, and
    `UndroppedOwnersLive` holds, then `stepInst` on `loadF64` NEVER returns `.uafTrap`! -/
theorem verified_loadF64_never_uaf (prog : SsaProg) (fuel : Nat)
    (vst vst' : VerifyState) (st : ExecState) (dst base : VReg) (off : ByteOff)
    (oid : ObjId) (baseOff : ByteOff)
    (hOk : verifyInstStep prog fuel vst (.loadF64 dst base off) = .ok vst')
    (hBase : st.env base = .intPtr oid baseOff)
    (hSnd : OwnerSound prog fuel st.env)
    (hLive : UndroppedOwnersLive prog vst st) :
    ∃ bits, stepInst st (.loadF64 dst base off) = .ok (st.setReg dst (.f64 bits)) := by
  have ⟨_, hUndropped⟩ := verifyInstStep_ok_loadF64_owners_undropped prog fuel vst vst' dst base off hOk
  have ⟨o, hIn, hEnvO⟩ := hSnd base oid (Or.inr ⟨baseOff, hBase⟩)
  have hPtr : prog.vrc o = .ptr := rcMemBaseOwners_all_ptr prog fuel base o hIn
  have hObjLive : ObjLive st.heap oid := hLive o oid hPtr (hUndropped o hIn) hEnvO
  have ⟨bits, hLoad⟩ := heapLoadF64_of_live st.heap oid (baseOff + off) hObjLive
  refine ⟨bits, ?_⟩
  simp [stepInst, Val.derefAddr?, hBase, hLoad]

/-- Verifier-to-Runtime Safety Theorem for `IR_STORE_F64`:
    If `verifyInstStep` accepts `storeF64 base val off`, `OwnerSound` holds, and
    `UndroppedOwnersLive` holds, then `stepInst` on `storeF64` NEVER returns `.uafTrap`! -/
theorem verified_storeF64_never_uaf (prog : SsaProg) (fuel : Nat)
    (vst vst' : VerifyState) (st : ExecState) (base val : VReg) (off : ByteOff)
    (oid : ObjId) (baseOff : ByteOff) (bits : F64Bits)
    (hOk : verifyInstStep prog fuel vst (.storeF64 base val off) = .ok vst')
    (hBase : st.env base = .intPtr oid baseOff)
    (hVal : st.env val = .f64 bits)
    (hSnd : OwnerSound prog fuel st.env)
    (hLive : UndroppedOwnersLive prog vst st) :
    ∃ h', stepInst st (.storeF64 base val off) = .ok { st with heap := h' } := by
  have ⟨_, hUndropped⟩ := verifyInstStep_ok_storeF64_owners_undropped prog fuel vst vst' base val off hOk
  have ⟨o, hIn, hEnvO⟩ := hSnd base oid (Or.inr ⟨baseOff, hBase⟩)
  have hPtr : prog.vrc o = .ptr := rcMemBaseOwners_all_ptr prog fuel base o hIn
  have hObjLive : ObjLive st.heap oid := hLive o oid hPtr (hUndropped o hIn) hEnvO
  have ⟨h', hSt⟩ := heapStoreF64_of_live st.heap oid (baseOff + off) bits hObjLive
  refine ⟨h', ?_⟩
  simp [stepInst, Val.derefAddr?, hBase, hVal, hSt]

/-- Emitter Ordering Completeness Theorem:
    Emitting `[loadF64 dst base off, rcDrop owner hint]` (access strictly BEFORE drop)
    always passes `irVerifyNoInteriorUaf`, whereas reversing the order to
    `[rcDrop owner hint, loadF64 dst base off]` ALWAYS fails `irVerifyNoInteriorUaf`! -/
theorem verifier_separates_post_vs_pre_drop_loadF64 (prog : SsaProg) (fuel : Nat)
    (dst base owner : VReg) (off : ByteOff) (hint : Nat)
    (hOwn : owner ∈ rcMemBaseOwners prog fuel base) :
    irVerifyNoInteriorUaf prog fuel [.loadF64 dst base off, .rcDrop owner hint] = true ∧
    irVerifyNoInteriorUaf prog fuel [.rcDrop owner hint, .loadF64 dst base off] = false := by
  have hNonEmpty : (rcMemBaseOwners prog fuel base).isEmpty = false := by
    cases hL : rcMemBaseOwners prog fuel base with
    | nil => rw [hL] at hOwn; cases hOwn
    | cons _ _ => rfl
  constructor
  · unfold irVerifyNoInteriorUaf
    simp only [verifyBlockAux, verifyInstStep, hNonEmpty, vregSetIntersects,
               List.any_eq_true, List.contains_eq_mem, List.not_mem_nil, and_false,
               exists_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · unfold irVerifyNoInteriorUaf
    have hStep1 : verifyInstStep prog fuel { droppedOwners := [], loadedIntOwners := [] }
        (.rcDrop owner hint) = .ok { droppedOwners := [owner], loadedIntOwners := [] } := by
      simp [verifyInstStep, vregSetInsert]
    have hStep2 : verifyInstStep prog fuel { droppedOwners := [owner], loadedIntOwners := [] }
        (.loadF64 dst base off) = .error (.deadOwnerLoadF64 base) :=
      verifyInstStep_rejects_dead_loadF64 prog fuel
        { droppedOwners := [owner], loadedIntOwners := [] } dst base off owner hOwn
        (List.mem_singleton_self owner)
    simp only [verifyBlockAux, hStep1, hStep2]

/-! ============================================================================
    Part 6: Pillar 5 — `pmuIsRoCall` `s1_int_drop` Exclusion, Memory Barrier,
            and GVN/CSE Forwarding Soundness (`ir_opt_pmu_helpers_ext.zed`)
    ============================================================================ -/

/-- Fixed `pmu_is_ro_call` predicate mirroring `zed/selfhost/stage1_driver/ir_opt_pmu_helpers_ext.zed`.
    Crucial fix:
    - `s1_int_drop` is UNCONDITIONALLY excluded (`false`) even when `hint == irHintIntRcGuard`
      and even though its name starts with `"s1_int_"`!
    - Only `s1_int_dup` (not `s1_int_drop`) and `s1_rc_dup` (not `s1_rc_drop`) are read-only
      among RC helpers. -/
def pmuIsRoCall (callee : RtCallee) (_hint : Nat) : Bool :=
  match callee with
  | .s1RcDup         => true
  | .s1IntDup        => true
  | .s1ArrLen        => true
  | .s1ArrAt         => true
  | .s1ArrGet        => true
  | .s1BoxGet        => true
  | .s1StrLen        => true
  | .s1StrByteAt     => true
  | .s1StrEq         => true
  | .s1StrCmp        => true
  | .s1ConstCacheGet => true
  | .s1BytesLen      => true
  | .s1ArrEq         => true
  | .s1ArrContains   => true
  | .s1F64Pure       => true
  | .s1IntPureArith  => true
  | .s1RcDrop        => false
  | .s1IntDrop       => false
  | .s1ArrSet        => false
  | .s1ArrDrop       => false
  | .s1BoxAlloc      => false
  | .s1UserMutating  => false

/-- Mirrors `pmu_is_mem_write` in `ir_opt_pmu_helpers_ext.zed`:
    returns `true` iff `inst` may mutate heap memory or free/poison an object. -/
def pmuIsMemWrite : IrInst → Bool
  | .storeI64 _ _ _          => true
  | .storeF64 _ _ _          => true
  | .rcDrop _ _              => true
  | .intDrop _ _             => true
  | .call _ callee _ hint    => !(pmuIsRoCall callee hint)
  | _                        => false

/-- Mirrors `pmu_path_mem_clean` along a linear instruction slice:
    every instruction on the path has `pmuIsMemWrite = false`. -/
def pmuPathMemClean (insts : List IrInst) : Bool :=
  insts.all (fun i => !pmuIsMemWrite i)

/-- Unconditional `s1_int_drop` exclusion theorem (all hints, including `IR_INT_RC_GUARD`). -/
theorem pmuIsRoCall_excludes_s1IntDrop (hint : Nat) :
    pmuIsRoCall .s1IntDrop hint = false := rfl

theorem pmuIsRoCall_excludes_s1IntDrop_guarded :
    pmuIsRoCall .s1IntDrop irHintIntRcGuard = false := rfl

theorem pmuIsRoCall_excludes_s1RcDrop (hint : Nat) :
    pmuIsRoCall .s1RcDrop hint = false := rfl

theorem pmuIsRoCall_excludes_s1ArrDrop (hint : Nat) :
    pmuIsRoCall .s1ArrDrop hint = false := rfl

theorem pmuIsRoCall_allows_s1IntDup (hint : Nat) :
    pmuIsRoCall .s1IntDup hint = true := rfl

theorem pmuIsRoCall_allows_s1RcDup (hint : Nat) :
    pmuIsRoCall .s1RcDup hint = true := rfl

theorem pmuIsMemWrite_intDrop_true (v : VReg) (hint : Nat) :
    pmuIsMemWrite (.intDrop v hint) = true := rfl

theorem pmuIsMemWrite_call_intDrop_true (dst : VReg) (args : List VReg) (hint : Nat) :
    pmuIsMemWrite (.call dst .s1IntDrop args hint) = true := rfl

theorem pmuPathMemClean_rejects_intDrop (pre post : List IrInst) (v : VReg) (hint : Nat) :
    pmuPathMemClean (pre ++ .intDrop v hint :: post) = false := by
  unfold pmuPathMemClean
  simp [pmuIsMemWrite]

theorem pmuPathMemClean_rejects_call_intDrop (pre post : List IrInst)
    (dst : VReg) (args : List VReg) (hint : Nat) :
    pmuPathMemClean (pre ++ .call dst .s1IntDrop args hint :: post) = false := by
  unfold pmuPathMemClean
  simp [pmuIsMemWrite, pmuIsRoCall]

/-- Observable heap payload equivalence: every live object in `h1` stays live in `h2`
    with identical `kind`, `i64Slots`, and `f64Slots` (refcounts may increase via `dup`). -/
def PayloadPreserved (h1 h2 : HeapState) : Prop :=
  ∀ oid obj1, h1.objs oid = some obj1 → obj1.alive = true → obj1.rc ≥ 1 →
    ∃ obj2, h2.objs oid = some obj2 ∧
            obj2.alive = true ∧
            obj2.rc ≥ 1 ∧
            obj2.kind = obj1.kind ∧
            obj2.i64Slots = obj1.i64Slots ∧
            obj2.f64Slots = obj1.f64Slots

theorem payloadPreserved_refl (h : HeapState) : PayloadPreserved h h := by
  intro oid obj1 hO hA hRc
  exact ⟨obj1, hO, hA, hRc, rfl, rfl, rfl⟩

theorem payloadPreserved_trans (h1 h2 h3 : HeapState)
    (h12 : PayloadPreserved h1 h2) (h23 : PayloadPreserved h2 h3) :
    PayloadPreserved h1 h3 := by
  intro oid obj1 hO1 hA1 hRc1
  have ⟨obj2, hO2, hA2, hRc2, hK12, hI12, hF12⟩ := h12 oid obj1 hO1 hA1 hRc1
  have ⟨obj3, hO3, hA3, hRc3, hK23, hI23, hF23⟩ := h23 oid obj2 hO2 hA2 hRc2
  exact ⟨obj3, hO3, hA3, hRc3, hK23.trans hK12, hI23.trans hI12, hF23.trans hF12⟩

theorem heapDupObj_preserves_payload (h h' : HeapState) (oid : ObjId)
    (hStep : heapDupObj h oid = some h') :
    PayloadPreserved h h' := by
  unfold heapDupObj at hStep
  cases hO : h.objs oid with
  | none => simp [hO] at hStep
  | some obj =>
    simp only [hO] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      intro k obj1 hK hA1 hRc1
      by_cases hke : k = oid
      · subst hke
        rw [hO] at hK
        injection hK with hObjEq
        subst hObjEq
        refine ⟨{ obj with rc := obj.rc + 1 }, HeapState.setObj_same _ _ _, hA1, ?_, rfl, rfl, rfl⟩
        simp only; omega
      · exact ⟨obj1, by rw [HeapState.setObj_other _ _ _ _ hke]; exact hK, hA1, hRc1, rfl, rfl, rfl⟩
    · cases hStep

theorem guardedIntDup_preserves_payload (h h' : HeapState) (v : Val)
    (hStep : heapGuardedIntDup h v = some h') :
    PayloadPreserved h h' := by
  unfold heapGuardedIntDup at hStep
  split at hStep
  · injection hStep with hEq; subst hEq; exact payloadPreserved_refl h
  · cases v with
    | bigInt oid _ => exact heapDupObj_preserves_payload h h' oid hStep
    | _ => injection hStep with hEq; subst hEq; exact payloadPreserved_refl h

/-- Core Read-Only Preservation Theorem:
    Any single instruction classified as non-writing (`pmuIsMemWrite inst = false`)
    that steps cleanly from `st` to `st'` preserves `PayloadPreserved st.heap st'.heap`! -/
theorem pmu_nonwrite_step_preserves_payload (st st' : ExecState) (inst : IrInst)
    (hNoWrite : pmuIsMemWrite inst = false)
    (hStep : stepInst st inst = .ok st') :
    PayloadPreserved st.heap st'.heap := by
  cases inst with
  | param _ _ _ =>
    simp only [stepInst] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | constI64 _ _ _ =>
    simp only [stepInst] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | constF64 _ _ _ =>
    simp only [stepInst] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | addPtr dst base off =>
    simp only [stepInst] at hStep
    cases hE : st.env base <;> simp only [hE] at hStep <;> cases hStep
    · exact payloadPreserved_refl st.heap
    · exact payloadPreserved_refl st.heap
  | loadI64 dst base off rc =>
    simp only [stepInst] at hStep
    cases hA : (st.env base).derefAddr? off with
    | none => simp [hA] at hStep
    | some p =>
      simp only [hA] at hStep
      cases hL : heapLoadI64 st.heap p.1 p.2 with
      | none => simp [hL] at hStep
      | some v => simp only [hL] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | storeI64 _ _ _ => simp [pmuIsMemWrite] at hNoWrite
  | loadF64 dst base off =>
    simp only [stepInst] at hStep
    cases hA : (st.env base).derefAddr? off with
    | none => simp [hA] at hStep
    | some p =>
      simp only [hA] at hStep
      cases hL : heapLoadF64 st.heap p.1 p.2 with
      | none => simp [hL] at hStep
      | some b => simp only [hL] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | storeF64 _ _ _ => simp [pmuIsMemWrite] at hNoWrite
  | select dst cond vt vf rc =>
    simp only [stepInst] at hStep
    cases hC : st.env cond <;> simp only [hC] at hStep <;> cases hStep
    exact payloadPreserved_refl st.heap
  | call dst callee args hint =>
    simp only [pmuIsMemWrite, Bool.not_eq_false'] at hNoWrite
    cases callee with
    | s1RcDrop | s1IntDrop | s1ArrSet | s1ArrDrop | s1BoxAlloc | s1UserMutating =>
      simp [pmuIsRoCall] at hNoWrite
    | s1RcDup =>
      simp only [stepInst] at hStep
      cases args with
      | nil => cases hStep
      | cons v vs =>
        cases vs with
        | cons _ _ => cases hStep
        | nil =>
          cases hE : st.env v with
          | heapPtr oid =>
            simp only [hE] at hStep
            cases hD : heapDupObj st.heap oid with
            | none => simp [hD] at hStep
            | some h1 =>
              simp only [hD] at hStep
              injection hStep with hEq; subst hEq
              exact heapDupObj_preserves_payload st.heap h1 oid hD
          | _ =>
            simp only [hE] at hStep
            injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
    | s1IntDup =>
      simp only [stepInst] at hStep
      cases args with
      | nil => cases hStep
      | cons v vs =>
        cases vs with
        | cons _ _ => cases hStep
        | nil =>
          cases hD : heapGuardedIntDup st.heap (st.env v) with
          | none => simp [hD] at hStep
          | some h1 =>
            simp only [hD] at hStep
            injection hStep with hEq; subst hEq
            exact guardedIntDup_preserves_payload st.heap h1 (st.env v) hD
    | _ =>
      simp only [stepInst] at hStep
      injection hStep with hEq; subst hEq; exact payloadPreserved_refl _
  | rcDup v hint =>
    simp only [stepInst] at hStep
    cases hE : st.env v with
    | heapPtr oid =>
      simp only [hE] at hStep
      cases hD : heapDupObj st.heap oid with
      | none => simp [hD] at hStep
      | some h1 =>
        simp only [hD] at hStep
        injection hStep with hEq; subst hEq
        exact heapDupObj_preserves_payload st.heap h1 oid hD
    | _ => simp [hE] at hStep
  | rcDrop _ _ => simp [pmuIsMemWrite] at hNoWrite
  | intDup v hint =>
    simp only [stepInst] at hStep
    cases hD : heapGuardedIntDup st.heap (st.env v) with
    | none => simp [hD] at hStep
    | some h1 =>
      simp only [hD] at hStep
      injection hStep with hEq; subst hEq
      exact guardedIntDup_preserves_payload st.heap h1 (st.env v) hD
  | intDrop _ _ => simp [pmuIsMemWrite] at hNoWrite
  | nop =>
    simp only [stepInst] at hStep; injection hStep with hEq; subst hEq; exact payloadPreserved_refl _

/-- Multi-step clean-path payload preservation theorem:
    Executing any `pmuPathMemClean` sequence preserves all live heap payloads bit-for-bit! -/
theorem pmuPathMemClean_preserves_payload (insts : List IrInst) :
    ∀ st st', pmuPathMemClean insts = true →
      execInsts st insts = .ok st' →
      PayloadPreserved st.heap st'.heap := by
  induction insts with
  | nil =>
    intro st st' _ hExec
    simp only [execInsts] at hExec
    injection hExec with hEq; subst hEq
    exact payloadPreserved_refl _
  | cons ins rest ih =>
    intro st st' hClean hExec
    simp only [pmuPathMemClean, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
    simp only [execInsts] at hExec
    cases hS : stepInst st ins with
    | uafTrap => simp [hS] at hExec
    | typeTrap => simp [hS] at hExec
    | ok stMid =>
      simp only [hS] at hExec
      have h1 := pmu_nonwrite_step_preserves_payload st stMid ins hClean.1 hS
      have h2 := ih stMid st' hClean.2 hExec
      exact payloadPreserved_trans st.heap stMid.heap st'.heap h1 h2

/-- GVN/CSE `IR_LOAD_F64` Forwarding Soundness Theorem:
    If `heapLoadF64 st.heap oid off = some bits` before a `pmuPathMemClean` path,
    then after the path finishes in `st'`, `heapLoadF64 st'.heap oid off = some bits`
    (exact IEEE-754 bit-identity and zero UAF)! -/
theorem pmu_gvn_loadF64_forwarding_sound (insts : List IrInst) (st st' : ExecState)
    (oid : ObjId) (off : ByteOff) (bits : F64Bits)
    (hClean : pmuPathMemClean insts = true)
    (hExec : execInsts st insts = .ok st')
    (hLoad : heapLoadF64 st.heap oid off = some bits) :
    heapLoadF64 st'.heap oid off = some bits := by
  unfold heapLoadF64 at hLoad
  cases hO : st.heap.objs oid with
  | none => simp [hO] at hLoad
  | some obj1 =>
    simp only [hO] at hLoad
    split at hLoad
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      injection hLoad with hBits
      have hPres := pmuPathMemClean_preserves_payload insts st st' hClean hExec
      have ⟨obj2, hO2, hA2, hRc2, _, _, hF2⟩ := hPres oid obj1 hO hCond.1 hCond.2
      unfold heapLoadF64
      simp [hO2, hA2, hRc2, hF2, hBits]
    · cases hLoad

/-- GVN/CSE `IR_LOAD_I64` Forwarding Soundness Theorem:
    If `heapLoadI64 st.heap oid off = some v` before a `pmuPathMemClean` path,
    then after the path finishes in `st'`, `heapLoadI64 st'.heap oid off = some v`! -/
theorem pmu_gvn_loadI64_forwarding_sound (insts : List IrInst) (st st' : ExecState)
    (oid : ObjId) (off : ByteOff) (v : Val)
    (hClean : pmuPathMemClean insts = true)
    (hExec : execInsts st insts = .ok st')
    (hLoad : heapLoadI64 st.heap oid off = some v) :
    heapLoadI64 st'.heap oid off = some v := by
  unfold heapLoadI64 at hLoad
  cases hO : st.heap.objs oid with
  | none => simp [hO] at hLoad
  | some obj1 =>
    simp only [hO] at hLoad
    split at hLoad
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hPres := pmuPathMemClean_preserves_payload insts st st' hClean hExec
      have ⟨obj2, hO2, hA2, hRc2, hK2, hI2, _⟩ := hPres oid obj1 hO hCond.1 hCond.2
      unfold heapLoadI64
      simp only [hO2, hA2, hRc2, decide_true, Bool.and_self, ↓reduceIte, hK2, hI2]
      exact hLoad
    · cases hLoad

/-! ============================================================================
    Part 7: `@cryptosafe` Constant-Time Non-Interference & Guard Suppression
            (`rc_pass_live.zed:344-346`, `rc_pass_emit.zed:88-96`)
    ============================================================================ -/

/-- Mirrors the borrowed-load elision gate in `rc_pass_live.zed:344-346`:
    - `RC_INT` elision is disabled in `@cryptosafe` functions.
    - Any `#secret`-tainted vreg is NEVER elided. -/
def canElideBorrowedLoad (isCryptosafe : Bool) (vk : RcKind) (sLbl : SecLabel) : Bool :=
  let kindOk := (vk == .ptr) || (vk == .int && !isCryptosafe)
  kindOk && (sLbl == .pub)

/-- Mirrors `rc_pass_emit.zed:94-96`:
    in `@cryptosafe` functions, BigInt RC calls emit `hint = 0` (`irHintNone`) instead of
    `IR_INT_RC_GUARD`, suppressing data-dependent fast-path branching. -/
def emitIntRcHint (isCryptosafe : Bool) : Nat :=
  if isCryptosafe then irHintNone else irHintIntRcGuard

theorem cryptosafe_disables_int_elision (sLbl : SecLabel) :
    canElideBorrowedLoad true .int sLbl = false := by
  cases sLbl <;> rfl

theorem cryptosafe_disables_secret_elision (isCs : Bool) (vk : RcKind) :
    canElideBorrowedLoad isCs vk .sec = false := by
  cases isCs <;> cases vk <;> rfl

theorem cryptosafe_suppresses_int_rc_guard :
    emitIntRcHint true = irHintNone := rfl

theorem noncryptosafe_uses_int_rc_guard :
    emitIntRcHint false = irHintIntRcGuard := rfl

/-- Observable microarchitectural leakage event (addresses, branches, guard paths). -/
inductive LeakEvent where
  | silent      : LeakEvent
  | memAccess   (addr : Option (ObjId × ByteOff)) : LeakEvent
  | guardBranch (tookSlowPath : Bool) : LeakEvent
  | ctCall      (callee : RtCallee) : LeakEvent
  deriving DecidableEq, Repr

/-- Leakage trace for a sequence of instructions. -/
abbrev LeakTrace := List LeakEvent

/-- Observable leakage emitted by one instruction.
    Notice:
    - When `intDup`/`intDrop` carries `hint = irHintIntRcGuard`, hardware branches on
      `(st.heap.bigintActive && v.isBigInt)`, leaking whether a secret integer is a BigInt!
    - When `hint = irHintNone` (as enforced in `@cryptosafe`), it calls the uniform
      constant-time helper `.ctCall`, emitting ZERO secret-dependent branch events! -/
def leakOfInst (st : ExecState) (inst : IrInst) : LeakEvent :=
  match inst with
  | .loadI64 _ base off _ => .memAccess ((st.env base).derefAddr? off)
  | .storeI64 base _ off  => .memAccess ((st.env base).derefAddr? off)
  | .loadF64 _ base off   => .memAccess ((st.env base).derefAddr? off)
  | .storeF64 base _ off  => .memAccess ((st.env base).derefAddr? off)
  | .intDup v hint =>
    if hint == irHintIntRcGuard then
      .guardBranch (st.heap.bigintActive && (st.env v).isBigInt)
    else
      .ctCall .s1IntDup
  | .intDrop v hint =>
    if hint == irHintIntRcGuard then
      .guardBranch (st.heap.bigintActive && (st.env v).isBigInt)
    else
      .ctCall .s1IntDrop
  | .call _ callee _ _ => .ctCall callee
  | _ => .silent

/-- Static `@cryptosafe` policy compliance for an instruction given security map `secMap`:
    - Memory base addresses must be `.pub` (no secret-indexed addressing).
    - `intDup` and `intDrop` must have `hint = irHintNone` (guard suppressed). -/
def CryptosafeInstOk (secMap : VReg → SecLabel) : IrInst → Prop
  | .loadI64 _ base _ _ => secMap base = .pub
  | .storeI64 base _ _  => secMap base = .pub
  | .loadF64 _ base _   => secMap base = .pub
  | .storeF64 base _ _  => secMap base = .pub
  | .intDup _ hint      => hint = irHintNone
  | .intDrop _ hint     => hint = irHintNone
  | _                   => True

/-- Low-equivalence of two concrete states with respect to `secMap`:
    all `.pub` vregs hold identical values (while `.sec` vregs may differ arbitrarily). -/
def LowEquiv (secMap : VReg → SecLabel) (st1 st2 : ExecState) : Prop :=
  ∀ v, secMap v = .pub → st1.env v = st2.env v

/-- Single-step `@cryptosafe` constant-time non-interference theorem:
    Any `CryptosafeInstOk` instruction produces the EXACT same `LeakEvent` on any
    two `LowEquiv` states, regardless of how secret values or secret BigInt tags differ! -/
theorem cryptosafe_step_leak_noninterference (secMap : VReg → SecLabel)
    (st1 st2 : ExecState) (inst : IrInst)
    (hLow : LowEquiv secMap st1 st2)
    (hCs : CryptosafeInstOk secMap inst) :
    leakOfInst st1 inst = leakOfInst st2 inst := by
  cases inst with
  | loadI64 _ base off _ =>
    simp only [leakOfInst, hLow base hCs]
  | storeI64 base _ off =>
    simp only [leakOfInst, hLow base hCs]
  | loadF64 _ base off =>
    simp only [leakOfInst, hLow base hCs]
  | storeF64 base _ off =>
    simp only [leakOfInst, hLow base hCs]
  | intDup v hint =>
    simp only [CryptosafeInstOk] at hCs
    subst hCs
    rfl
  | intDrop v hint =>
    simp only [CryptosafeInstOk] at hCs
    subst hCs
    rfl
  | _ => rfl

/-- Multi-step leakage trace along a sequence of instructions paired with intermediate states. -/
def traceOfStates : List (ExecState × IrInst) → LeakTrace
  | [] => []
  | (st, ins) :: rest => leakOfInst st ins :: traceOfStates rest

/-- Multi-step `@cryptosafe` constant-time non-interference theorem:
    Two synchronized runs of a `@cryptosafe`-compliant block whose states remain `LowEquiv`
    emit bit-for-bit identical `LeakTrace`s! -/
theorem cryptosafe_trace_noninterference (secMap : VReg → SecLabel) :
    ∀ (run1 run2 : List (ExecState × IrInst)),
      run1.length = run2.length →
      (∀ i (h1 : i < run1.length) (h2 : i < run2.length),
        (run1[i]'h1).2 = (run2[i]'h2).2 ∧
        LowEquiv secMap (run1[i]'h1).1 (run2[i]'h2).1 ∧
        CryptosafeInstOk secMap (run1[i]'h1).2) →
      traceOfStates run1 = traceOfStates run2 := by
  intro run1
  induction run1 with
  | nil =>
    intro run2 hLen _
    cases run2 with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons p1 rest1 ih =>
    intro run2 hLen hAll
    cases run2 with
    | nil => simp at hLen
    | cons p2 rest2 =>
      simp only [traceOfStates]
      have h0 := hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hInstEq, hLow0, hCs0⟩
      have hHead : leakOfInst p1.1 p1.2 = leakOfInst p2.1 p2.2 := by
        rw [← hInstEq]
        exact cryptosafe_step_leak_noninterference secMap p1.1 p2.1 p1.2 hLow0 hCs0
      have hTail : traceOfStates rest1 = traceOfStates rest2 := by
        apply ih rest2 (Nat.succ.inj hLen)
        intro i hi1 hi2
        exact hAll (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
      rw [hHead, hTail]

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Guard Across All Five Pillars)
    ============================================================================ -/

/-- Helper: concrete 1-object array heap (`oid = 1`, `rc = 1`, `alive = true`)
    with `f64Slots 0 = 0x400921FB54442D18` (pi) and `i64Slots 0 = .smallInt 42`. -/
def mkSingleArrHeap (kind : ObjKind) (children : List ObjId) : HeapState :=
  { objs := fun oid =>
      if oid = 1 then
        some { kind := kind
             , alive := true
             , rc := 1
             , i64Slots := fun _ => .smallInt 42
             , f64Slots := fun _ => 0x400921FB54442D18
             , childBigInts := children }
      else none
  , bigintActive := true
  , totalAllocs := 1
  , totalFrees := 0 }

/-- Helper: concrete 2-object heap (`oid = 1`: array with `rc = 1` owning child BigInt `oid = 2`;
    `oid = 2`: BigInt with `rc = 1`, value `1000000000000000000000`). -/
def mkArrWithBigIntHeap : HeapState :=
  { objs := fun oid =>
      if oid = 1 then
        some { kind := .arrayInt
             , alive := true
             , rc := 1
             , i64Slots := fun _ => .bigInt 2 1000000000000000000000
             , f64Slots := fun _ => 0
             , childBigInts := [2] }
      else if oid = 2 then
        some { kind := .bigIntObj
             , alive := true
             , rc := 1
             , i64Slots := fun _ => .smallInt 0
             , f64Slots := fun _ => 0
             , childBigInts := [] }
      else none
  , bigintActive := true
  , totalAllocs := 2
  , totalFrees := 0 }

/-- Negative Control 1 (Missing `rc_mem_base_owners` on interior `IR_LOAD_I64`):
    Dropping owner `v0` (`oid = 1`) before `IR_LOAD_I64` through interior pointer `v1 = intPtr 1 0`
    causes `execInsts` to hit `.uafTrap`! Therefore, `rc_mem_base_owners` is strictly necessary. -/
theorem neg_ctrl_1_missing_interior_owner_liveness_causes_uaf :
    let st : ExecState :=
      { heap := mkSingleArrHeap .arrayI64 []
      , env  := fun v => if v = 0 then .heapPtr 1 else if v = 1 then .intPtr 1 0 else .null }
    execInsts st [.rcDrop 0 irHintRcDropInline, .loadI64 2 1 0 .none] = .uafTrap ∧
    ¬ (∃ st', execInsts st [.rcDrop 0 irHintRcDropInline, .loadI64 2 1 0 .none] = .ok st') := by
  constructor
  · rfl
  · rintro ⟨st', h⟩; cases h

/-- Negative Control 2 (Missing `IR_LOAD_F64` owner liveness):
    If `IR_LOAD_F64` is omitted from `instRcOperands` / `computeBlockLiveAfter`, Perceus
    emits `rcDrop 0` before `loadF64 2 1 0`, causing an immediate `.uafTrap`! -/
theorem neg_ctrl_2_missing_load_f64_owner_liveness_causes_uaf :
    let st : ExecState :=
      { heap := mkSingleArrHeap .arrayF64 []
      , env  := fun v => if v = 0 then .heapPtr 1 else if v = 1 then .intPtr 1 0 else .null }
    execInsts st [.rcDrop 0 irHintRcDropInline, .loadF64 2 1 0] = .uafTrap ∧
    ¬ (∃ st', execInsts st [.rcDrop 0 irHintRcDropInline, .loadF64 2 1 0] = .ok st') := by
  constructor
  · rfl
  · rintro ⟨st', h⟩; cases h

/-- Negative Control 3 (Missing `IR_STORE_F64` owner liveness):
    If `IR_STORE_F64` is omitted from `instRcOperands` / `computeBlockLiveAfter`, Perceus
    emits `rcDrop 0` before `storeF64 1 2 0`, causing an immediate `.uafTrap`! -/
theorem neg_ctrl_3_missing_store_f64_owner_liveness_causes_uaf :
    let st : ExecState :=
      { heap := mkSingleArrHeap .arrayF64 []
      , env  := fun v =>
          if v = 0 then .heapPtr 1
          else if v = 1 then .intPtr 1 0
          else if v = 2 then .f64 0x3FF0000000000000
          else .null }
    execInsts st [.rcDrop 0 irHintRcDropInline, .storeF64 1 2 0] = .uafTrap ∧
    ¬ (∃ st', execInsts st [.rcDrop 0 irHintRcDropInline, .storeF64 1 2 0] = .ok st') := by
  constructor
  · rfl
  · rintro ⟨st', h⟩; cases h

/-- Negative Control 4 (Owner drop BEFORE guarded `s1_int_dup` frees refcount-1 BigInt):
    Dropping container `v0` (`oid = 1`, `rc = 1`) BEFORE executing `intDup 2` (`oid = 2`, `rc = 1`)
    recursively frees `oid = 2`, so `intDup 2` hits `.uafTrap`! -/
theorem neg_ctrl_4_owner_drop_before_int_dup_causes_uaf :
    let st : ExecState :=
      { heap := mkArrWithBigIntHeap
      , env  := fun v =>
          if v = 0 then .heapPtr 1
          else if v = 1 then .intPtr 1 0
          else .null }
    execInsts st
      [ .loadI64 2 1 0 .int
      , .rcDrop 0 irHintRcDropInline
      , .intDup 2 irHintIntRcGuard ] = .uafTrap ∧
    ¬ (∃ st', execInsts st
      [ .loadI64 2 1 0 .int
      , .rcDrop 0 irHintRcDropInline
      , .intDup 2 irHintIntRcGuard ] = .ok st') := by
  constructor
  · rfl
  · rintro ⟨st', h⟩; cases h

/-- Buggy `pmu_is_ro_call` model (before the `s1_int_drop` exclusion fix):
    treats ANY call with `hint == irHintIntRcGuard` as read-only, erroneously returning `true`
    for `s1_int_drop`! -/
def buggyPmuIsRoCall (callee : RtCallee) (hint : Nat) : Bool :=
  if hint == irHintIntRcGuard then true else pmuIsRoCall callee hint

/-- Negative Control 5 (Buggy `pmu_is_ro_call` classifying `s1_int_drop` as read-only):
    Under `buggyPmuIsRoCall`, `.call 9 .s1IntDrop [2] irHintIntRcGuard` is misclassified as
    read-only, yet executing it FREES BigInt `oid = 2` (`rc = 1 -> 0`), violating
    `PayloadPreserved`! -/
theorem neg_ctrl_5_buggy_pmu_ro_call_int_drop_breaks_payload_preservation :
    buggyPmuIsRoCall .s1IntDrop irHintIntRcGuard = true ∧
    pmuIsRoCall .s1IntDrop irHintIntRcGuard = false ∧
    ∃ (st st' : ExecState),
      stepInst st (.call 9 .s1IntDrop [2] irHintIntRcGuard) = .ok st' ∧
      ¬ PayloadPreserved st.heap st'.heap := by
  refine ⟨rfl, rfl, ?_⟩
  let st : ExecState :=
    { heap := mkArrWithBigIntHeap
    , env  := fun v => if v = 2 then .bigInt 2 1000000000000000000000 else .null }
  let hAfter : HeapState :=
    { (mkArrWithBigIntHeap.setObj 2
        { kind := .bigIntObj, alive := false, rc := 0
        , i64Slots := fun _ => .smallInt 0, f64Slots := fun _ => 0, childBigInts := [] }) with
      totalFrees := 1 }
  let st' : ExecState := ({ heap := hAfter, env := st.env } : ExecState).setReg 9 (.smallInt 0)
  refine ⟨st, st', rfl, ?_⟩
  intro hPres
  have hO : st.heap.objs 2 =
      some { kind := .bigIntObj, alive := true, rc := 1
           , i64Slots := fun _ => .smallInt 0, f64Slots := fun _ => 0, childBigInts := [] } := rfl
  have ⟨obj2, hO2, hAlive2, _⟩ := hPres 2 _ hO rfl (Nat.le_refl 1)
  have hDead : st'.heap.objs 2 =
      some { kind := .bigIntObj, alive := false, rc := 0
           , i64Slots := fun _ => .smallInt 0, f64Slots := fun _ => 0, childBigInts := [] } := rfl
  rw [hDead] at hO2
  injection hO2 with hEq
  subst hEq
  cases hAlive2

/-- Negative Control 6 (Bypassing fail-closed `ir_verify_no_interior_uaf`):
    Constructs a concrete program where `v0` is an `RC_PTR` array, `v1 = loadI64 v0 16`
    is its interior data pointer, and `rcDrop 0` is placed before `loadF64 2 1 0`.
    Proves that `irVerifyNoInteriorUaf` REJECTS it (`= false`), while executing it
    without verification traps with `.uafTrap`! -/
theorem neg_ctrl_6_bypassing_verifier_permits_dead_owner_uaf :
    let prog : SsaProg :=
      { insts := [.param 0 .ptr .pub, .loadI64 1 0 arrDataPtrOffset .none]
      , vrc   := fun v => if v = 0 then .ptr else .none }
    let badBlock : List IrInst :=
      [.loadI64 1 0 arrDataPtrOffset .none, .rcDrop 0 irHintRcDropInline, .loadF64 2 1 0]
    let st : ExecState :=
      { heap := mkSingleArrHeap .arrayF64 []
      , env  := fun v => if v = 0 then .heapPtr 1 else .null }
    irVerifyNoInteriorUaf prog 4 badBlock = false ∧
    execInsts st badBlock = .uafTrap := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 7 (Enabling `IR_INT_RC_GUARD` on a secret BigInt in `@cryptosafe`):
    Two `LowEquiv` states agreeing on all public vregs (`secMap 5 = .sec`) where state 1 holds
    a small int and state 2 holds a heap BigInt emit DIFFERENT `LeakEvent`s under
    `intDup 5 irHintIntRcGuard`, breaking constant-time non-interference! -/
theorem neg_ctrl_7_cryptosafe_int_rc_guard_leaks_secret :
    let secMap : VReg → SecLabel := fun v => if v = 5 then .sec else .pub
    let st1 : ExecState :=
      { heap := mkArrWithBigIntHeap
      , env  := fun v => if v = 5 then .smallInt 7 else .null }
    let st2 : ExecState :=
      { heap := mkArrWithBigIntHeap
      , env  := fun v => if v = 5 then .bigInt 2 1000000000000000000000 else .null }
    LowEquiv secMap st1 st2 ∧
    leakOfInst st1 (.intDup 5 irHintIntRcGuard) ≠ leakOfInst st2 (.intDup 5 irHintIntRcGuard) ∧
    leakOfInst st1 (.intDup 5 irHintNone) = leakOfInst st2 (.intDup 5 irHintNone) := by
  refine ⟨?_, ?_, rfl⟩
  · intro v hPub
    have hNe : v ≠ 5 := by
      intro hEq; subst hEq; cases hPub
    simp [hNe]
  · intro hEq
    cases hEq

/-! ============================================================================
    Part 9: Kernel-Checked Executable Positive & Negative Witnesses (`decide`/`rfl`),
            Master End-to-End Composition Theorem, and Zero-Trust Dependency Audit
    ============================================================================ -/

/-- Witness 1 (Positive): Interior `addPtr` + `loadI64(off=16)` + `loadF64` + `storeF64`
    followed by `rcDrop` passes `irVerifyNoInteriorUaf` AND executes cleanly without UAF,
    writing and reading back exact IEEE-754 bit-patterns! -/
theorem witness_1_f64_interior_load_store_then_drop_passes :
    let prog : SsaProg :=
      { insts := [ .param 0 .ptr .pub
                 , .loadI64 1 0 arrDataPtrOffset .none
                 , .addPtr 2 1 8 ]
      , vrc   := fun v => if v = 0 then .ptr else .none }
    let goodBlock : List IrInst :=
      [ .loadI64 1 0 arrDataPtrOffset .none
      , .addPtr 2 1 8
      , .constF64 3 0x4024000000000000 .pub
      , .storeF64 2 3 0
      , .loadF64 4 2 0
      , .rcDrop 0 irHintRcDropInline ]
    rcMemBaseOwners prog 4 2 = [0] ∧
    irVerifyNoInteriorUaf prog 4 goodBlock = true := by
  decide

/-- Witness 2 (Positive): `IR_SELECT` merging interior pointers from two distinct owners
    `v0` and `v1` keeps BOTH `[0, 1]` in `rcMemBaseOwners`; dropping either owner early fails
    `irVerifyNoInteriorUaf`, while dropping both after `loadF64` passes! -/
theorem witness_2_select_dual_owner_liveness :
    let prog : SsaProg :=
      { insts := [ .param 0 .ptr .pub
                 , .param 1 .ptr .pub
                 , .loadI64 2 0 arrDataPtrOffset .none
                 , .loadI64 3 1 arrDataPtrOffset .none
                 , .select 4 9 2 3 .none ]
      , vrc   := fun v => if v = 0 ∨ v = 1 then .ptr else .none }
    0 ∈ rcMemBaseOwners prog 4 4 ∧
    1 ∈ rcMemBaseOwners prog 4 4 ∧
    irVerifyNoInteriorUaf prog 4
      [.loadF64 5 4 0, .rcDrop 0 irHintRcDropInline, .rcDrop 1 irHintRcDropInline] = true ∧
    irVerifyNoInteriorUaf prog 4
      [.rcDrop 1 irHintRcDropInline, .loadF64 5 4 0, .rcDrop 0 irHintRcDropInline] = false ∧
    irVerifyNoInteriorUaf prog 4
      [.rcDrop 0 irHintRcDropInline, .loadF64 5 4 0, .rcDrop 1 irHintRcDropInline] = false := by
  decide

/-- Witness 3 (Positive + Negative): Guarded BigInt `s1_int_dup` ordering!
    - Order A (`loadI64` -> `intDup` -> `rcDrop owner`): passes verifier AND leaves BigInt
      `oid = 2` alive with exact `rc = 1` after `oid = 1` is freed!
    - Order B (`loadI64` -> `rcDrop owner` -> `intDup`): rejected by verifier (`= false`)
      with exact `.deadOwnerIntDup` error! -/
theorem witness_3_guarded_bigint_dup_ordering :
    let prog : SsaProg :=
      { insts := [ .param 0 .ptr .pub
                 , .loadI64 1 0 arrDataPtrOffset .none
                 , .loadI64 2 1 0 .int ]
      , vrc   := fun v => if v = 0 then .ptr else if v = 2 then .int else .none }
    let goodSeq : List IrInst :=
      [ .loadI64 1 0 arrDataPtrOffset .none
      , .loadI64 2 1 0 .int
      , .intDup 2 irHintIntRcGuard
      , .rcDrop 0 irHintRcDropInline ]
    let badSeq : List IrInst :=
      [ .loadI64 1 0 arrDataPtrOffset .none
      , .loadI64 2 1 0 .int
      , .rcDrop 0 irHintRcDropInline
      , .intDup 2 irHintIntRcGuard ]
    irVerifyNoInteriorUaf prog 4 goodSeq = true ∧
    irVerifyNoInteriorUaf prog 4 badSeq = false := by
  decide

/-- Witness 4 (Positive): Concrete execution of Witness 3's `goodSeq` on `mkArrWithBigIntHeap`
    completes cleanly with `.ok st'`, `oid = 2` still alive (`rc = 1`), and `oid = 1` freed. -/
theorem witness_4_guarded_bigint_dup_exec_ok :
    let st : ExecState :=
      { heap := mkArrWithBigIntHeap
      , env  := fun v => if v = 0 then .heapPtr 1 else .null }
    let goodSeq : List IrInst :=
      [ .loadI64 1 0 arrDataPtrOffset .none
      , .loadI64 2 1 0 .int
      , .intDup 2 irHintIntRcGuard
      , .rcDrop 0 irHintRcDropInline ]
    ∃ st', execInsts st goodSeq = .ok st' ∧
           isObjLive st'.heap 2 = true ∧
           isObjLive st'.heap 1 = false := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- Witness 5 (Positive + Negative): Complete `pmuIsRoCall` and `pmuIsMemWrite` truth-table
    check verifying `s1_int_drop` is unconditionally excluded across all hints while
    `s1_int_dup` and pure read-only helpers remain allowed. -/
theorem witness_5_pmu_is_ro_call_truth_table :
    pmuIsRoCall .s1IntDrop irHintNone = false ∧
    pmuIsRoCall .s1IntDrop irHintIntRcGuard = false ∧
    pmuIsRoCall .s1IntDrop irHintRcDropInline = false ∧
    pmuIsRoCall .s1RcDrop irHintNone = false ∧
    pmuIsRoCall .s1RcDrop irHintRcDropInline = false ∧
    pmuIsRoCall .s1ArrDrop irHintNone = false ∧
    pmuIsRoCall .s1IntDup irHintNone = true ∧
    pmuIsRoCall .s1IntDup irHintIntRcGuard = true ∧
    pmuIsRoCall .s1RcDup irHintRcDupInline = true ∧
    pmuIsRoCall .s1F64Pure irHintNone = true ∧
    pmuIsRoCall .s1IntPureArith irHintNone = true ∧
    pmuIsMemWrite (.call 5 .s1IntDrop [2] irHintIntRcGuard) = true ∧
    pmuIsMemWrite (.call 5 .s1IntDup [2] irHintIntRcGuard) = false := by
  decide

/-- Witness 6 (Positive): `@cryptosafe` policy gate check across all `(RcKind, SecLabel)` pairs. -/
theorem witness_6_cryptosafe_policy_gate :
    canElideBorrowedLoad true .int .pub = false ∧
    canElideBorrowedLoad true .int .sec = false ∧
    canElideBorrowedLoad true .ptr .sec = false ∧
    canElideBorrowedLoad true .ptr .pub = true ∧
    canElideBorrowedLoad false .int .pub = true ∧
    canElideBorrowedLoad false .int .sec = false ∧
    emitIntRcHint true = irHintNone ∧
    emitIntRcHint false = irHintIntRcGuard := by
  decide

/-- Master End-to-End Soundness Theorem combining all five formalization pillars and
    `@cryptosafe` constant-time non-interference into a single unified certification theorem:
    1. Pillar 1 (`rc_mem_base_owners` / `rc_inst_mem_owners`): all resolved owners are `RC_PTR`.
    2. Pillar 2 (`IR_LOAD_F64` / `IR_STORE_F64`): base owners remain live before F64 ops and
       never UAF-trap under `OwnerSound` + live owners.
    3. Pillar 3 (Guarded BigInt `s1_int_dup`): `s1_int_dup` before owner drop preserves the
       loaded BigInt live with exact refcount `r >= 1` and `HeapWf`.
    4. Pillar 4 (`ir_verify_no_interior_uaf`): fail-closed verifier accepts post-access drops,
       rejects pre-access drops, and guarantees verified F64 ops never UAF-trap.
    5. Pillar 5 (`pmu_is_ro_call`): unconditionally excludes `s1_int_drop` under all hints,
       making it a hard memory-write barrier while preserving bit-exact GVN/CSE load forwarding
       across clean paths.
    6. `@cryptosafe`: suppresses `IR_INT_RC_GUARD` and guarantees identical `LeakEvent`s on
       `LowEquiv` states. -/
theorem borrowed_interior_ptr_rc_master_sound :
    -- Pillar 1: owner resolution yields only RC_PTR
    (∀ prog fuel v o, o ∈ rcMemBaseOwners prog fuel v → prog.vrc o = .ptr) ∧
    -- Pillar 2: F64 load & store keep base owners live before instruction
    (∀ prog fuel dst base off la o,
      o ∈ rcMemBaseOwners prog fuel base →
      o ∈ liveBeforeInst prog fuel (.loadF64 dst base off) la) ∧
    (∀ prog fuel base val off la o,
      o ∈ rcMemBaseOwners prog fuel base →
      o ∈ liveBeforeInst prog fuel (.storeF64 base val off) la) ∧
    -- Pillar 3: guarded BigInt dup on small int is exact no-op & preserves HeapWf
    (∀ h n, heapGuardedIntDup h (.smallInt n) = some h) ∧
    (∀ h h' v, HeapWf h → heapGuardedIntDup h v = some h' → HeapWf h') ∧
    -- Pillar 4: fail-closed verifier separates post-access drop vs premature drop
    (∀ prog fuel dst base owner off hint,
      owner ∈ rcMemBaseOwners prog fuel base →
      irVerifyNoInteriorUaf prog fuel [.loadF64 dst base off, .rcDrop owner hint] = true ∧
      irVerifyNoInteriorUaf prog fuel [.rcDrop owner hint, .loadF64 dst base off] = false) ∧
    -- Pillar 5: pmu_is_ro_call unconditionally excludes s1_int_drop & clean paths preserve F64 loads
    (∀ hint, pmuIsRoCall .s1IntDrop hint = false) ∧
    (∀ insts st st' oid off bits,
      pmuPathMemClean insts = true →
      execInsts st insts = .ok st' →
      heapLoadF64 st.heap oid off = some bits →
      heapLoadF64 st'.heap oid off = some bits) ∧
    -- Constant-Time: @cryptosafe suppresses IR_INT_RC_GUARD and enforces step non-interference
    (emitIntRcHint true = irHintNone ∧
      ∀ secMap st1 st2 inst,
        LowEquiv secMap st1 st2 →
        CryptosafeInstOk secMap inst →
        leakOfInst st1 inst = leakOfInst st2 inst) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rcMemBaseOwners_all_ptr
  · exact loadF64_owner_live_before
  · exact storeF64_owner_live_before
  · exact guardedIntDup_smallInt_noop
  · exact guardedIntDup_preserves_wf
  · exact verifier_separates_post_vs_pre_drop_loadF64
  · exact pmuIsRoCall_excludes_s1IntDrop
  · exact pmu_gvn_loadF64_forwarding_sound
  · exact ⟨cryptosafe_suppresses_int_rc_guard, cryptosafe_step_leak_noninterference⟩

end ZedVerify.BorrowedInteriorPtrRcSound

/-! ============================================================================
    Zero-Trust Dependency Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.rcMemBaseOwners_fuel_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.rcMemBaseOwners_fuel_mono

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.f64_access_keeps_owner_live_through_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.f64_access_keeps_owner_live_through_prefix

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.guardedIntDup_before_owner_drop_preserves_bigint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.guardedIntDup_before_owner_drop_preserves_bigint

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.verified_loadF64_never_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.verified_loadF64_never_uaf

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.verified_storeF64_never_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.verified_storeF64_never_uaf

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.pmu_gvn_loadF64_forwarding_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.pmu_gvn_loadF64_forwarding_sound

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.cryptosafe_trace_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.cryptosafe_trace_noninterference

/-- info: 'ZedVerify.BorrowedInteriorPtrRcSound.borrowed_interior_ptr_rc_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BorrowedInteriorPtrRcSound.borrowed_interior_ptr_rc_master_sound
