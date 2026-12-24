/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Static Call-Argument Compatibility Gate for RC-Boxed Struct Parameters
  (Preventing Primitive Scalars `int`/`f64`/`bool` from Entering `s1_box_alloc` `ptr_mask`
   Slots or `s1_drop_push_child`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CallArgStructScalarSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c (`S1_KIND_BOX`, `s1_box_alloc`, `s1_drop_push_child`,
      `s1_rc_drop`, `s1_strict_audit_ptr`)
    - zed/selfhost/stage1_driver/rc_lower.zed (`emit_alloc_words_rc`, `s1_box_mask48`)
    - zed/selfhost/stage1_driver/rc_pass_live.zed (`upgrade_box_alloc_mask`, `box_alloc_upgrade_target`)
    - zed/selfhost/check/ (static call-argument compatibility gate)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Static Types, RC Classification & Call-Argument Compatibility Gate
      - `ZedTy` (`tyInt`, `tyF64`, `tyBool`, `tyUnit`, `tyStr`, `tyStruct`)
      - `RcKind` (`nonRc`, `rcPtr`), `isPrimScalar`, `isRcBoxed`, `tyRcKind`
      - `CallGatePolicy` (strict policy vs. parameterized weakened policies for negative controls)
      - `callArgCompat`, `callArgsCompat`, `callArgCompatWith`, `callArgsCompatWith`
      - Disjointness, reflexivity, transitivity, RC-kind preservation, and explicit
        rejection of `int`, `f64`, and `bool` for any RC-boxed struct parameter

    Part 2 — Concrete Runtime Values, Heap Model & Non-Circular Type Typing
      - `RtVal` (`vInt`, `vF64`, `vBool`, `vUnit`, `vNull`, `vHeapPtr`)
      - `isNonHeapScalar`, `isValidRcSlotVal`, `isValidRcSlotValBool`
      - `HeapObj`, `Heap`, `HeapPreservesKinds`
      - `valMatchesTy` (non-circular, supports arbitrary nested/recursive structs)
      - `defaultValForTy`, `valMatchesTy_defaultValForTy`
      - `valMatchesTy_rcBoxed_isValidRcSlotVal`, `valMatchesTy_rcBoxed_not_scalar`
      - `valMatchesTy_mono` (monotonicity across heap allocations, stores, and RC updates)

    Part 3 — `s1_box_alloc` 48-Word `ptr_mask` Algebra & `upgrade_box_alloc_mask` Soundness
      - `S1_BOX_MAX_WORDS = 48`
      - `computePtrMask` (mirrors `s1_box_mask48`) and exact `Nat.testBit` characterization
      - `structPtrMask`, `structPtrMask_testBit`, `structPtrMask_scalar_bit_false`
      - `upgradeMask` (mirrors `upgrade_box_alloc_mask`) and exact `Nat.testBit` characterization
      - `BoxMaskInvariant`, `HeapInvariant`, `HeapTyped`
      - `heapTyped_implies_heapInvariant`, `heapInvariant_no_scalar_in_ptr_mask`
      - `s1BoxAlloc` (zero-initialized `S1_KIND_BOX`), `boxStoreSlot`, `s1BoxAllocInit`
      - `s1BoxAlloc_preserves_heapInvariant`, `boxStoreSlot_preserves_heapInvariant`
      - `s1BoxAllocInit_preserves_heapTyped`, `upgradeMask_preserves_boxMaskInvariant`

    Part 4 — Operational Semantics of `s1_drop_push_child` & Iterative `s1_rc_drop` Worklist
      - `DropOutcome` (`.ok H pushed` vs `.scalarFault v` vs `.danglingFault a`)
      - `s1DropPushChild` (exact mirror of `rt_shim.c`: null fast-return, non-heap scalar
        triggers `.scalarFault`, live heap pointer decrements `rc` and pushes on `rc == 0`)
      - `boxMaskedChildren`, `s1DropPushList`, `s1DropBoxSlots`, `s1RcDropWorklist`
      - `s1DropPushChild_no_scalarFault_of_valid`
      - `s1DropBoxSlots_no_scalarFault`, `s1RcDropWorklist_sound`
      - `s1RcDropWorklist_preserves_heapTyped`

    Part 5 — Stage-1 IR Operational Semantics, Static Checker & End-to-End Soundness
      - `Instr` (`constInt`, `constF64`, `constBool`, `constNull`, `copy`, `boxAlloc`,
        `boxLoad`, `boxStore`, `call`, `rcDrop`)
      - `FnDef`, `Program`, `checkInstrWith`, `checkBlockWith`, `checkFnWith`, `checkProgram`
      - `ExecState` tracking `heap`, `regs`, `maskedStores`, `dropChildren`, `scalarFaulted`
      - `evalInstr`, `evalBlock`, `evalCall`, `runProgram`
      - `eval_sound_by_fuel`, `evalCall_sound`
      - Master Theorem `call_arg_gate_prevents_scalar_in_ptr_mask_and_drop`:
        for any program passing the static call-argument compatibility gate, no primitive
        scalar (`int`, `f64`, `bool`) ever enters a `s1_box_alloc` `ptr_mask` slot or
        `s1_drop_push_child`, `scalarFaulted = false`, and `HeapTyped` / `HeapInvariant` hold.

    Part 6 — Executable Decidable Negative-Control Counterexamples (`¬ ...`, `by decide`)
      - 8 concrete counterexample theorems proving that dropping ANY single precondition
        (`int -> struct`, `f64 -> struct`, `bool -> struct`, nested call gate, `boxStore` gate,
        `boxAlloc` field gate, exact `ptr_mask` discipline, or entry-point arg typing)
        allows a primitive scalar to enter a `s1_box_alloc` `ptr_mask` slot and fault
        `s1_drop_push_child`.

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`)
      - End-to-end multi-function struct allocation, nested call, field store, mask upgrade,
        and `s1_rc_drop` execution witnesses.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CallArgStructScalarSound.lean
-/

namespace ZedVerify.CallArgStructScalarSound

/-! ============================================================================
    Part 1: Static Types, RC Classification & Call-Argument Compatibility Gate
    ============================================================================ -/

/-- Maximum inline word count for `S1_KIND_BOX` (`s1_box_alloc` 48-bit `ptr_mask`).
    Matches `RC_LAYOUT[#boxInlineMaxWords] = 48` and `rt_shim.c` (`hi48 = ptr_mask`). -/
def S1_BOX_MAX_WORDS : Nat := 48

/-- Static Stage-1 value types. -/
inductive ZedTy where
  | tyInt    : ZedTy
  | tyF64    : ZedTy
  | tyBool   : ZedTy
  | tyUnit   : ZedTy
  | tyStr    : ZedTy
  | tyStruct : Nat → ZedTy
  deriving Repr, DecidableEq

/-- Perceus RC register classification (`RC_KIND[#none]` vs `RC_KIND[#ptr]`). -/
inductive RcKind where
  | nonRc : RcKind
  | rcPtr : RcKind
  deriving Repr, DecidableEq

/-- Primitive unboxed scalar types (`int`, `f64`, `bool`). -/
def isPrimScalar : ZedTy → Bool
  | .tyInt  => true
  | .tyF64  => true
  | .tyBool => true
  | _       => false

/-- Types represented as Perceus RC-managed heap pointers (`S1RcHdr`-prefixed). -/
def isRcBoxed : ZedTy → Bool
  | .tyStruct _ => true
  | .tyStr      => true
  | _           => false

/-- Static RC kind of a type (`rcPtr` iff `isRcBoxed`). -/
def tyRcKind (t : ZedTy) : RcKind :=
  if isRcBoxed t then .rcPtr else .nonRc

/-- Parameterized policy for the static call-argument and field compatibility gate.
    The production compiler uses `strictGatePolicy` (all checks enabled);
    weakened policies are used in Part 6 to prove each precondition is necessary. -/
structure CallGatePolicy where
  rejectIntForStruct  : Bool
  rejectF64ForStruct  : Bool
  rejectBoolForStruct : Bool
  checkNestedCalls    : Bool
  checkBoxAllocFields : Bool
  checkBoxStoreField  : Bool
  deriving Repr, DecidableEq

/-- Production zero-trust strict gate policy: every check enabled. -/
def strictGatePolicy : CallGatePolicy := {
  rejectIntForStruct  := true
  rejectF64ForStruct  := true
  rejectBoolForStruct := true
  checkNestedCalls    := true
  checkBoxAllocFields := true
  checkBoxStoreField  := true
}

/-- Single-argument compatibility check under a `CallGatePolicy`.
    Under `strictGatePolicy`, this reduces to exact type equality, strictly rejecting
    `int`, `f64`, and `bool` arguments for any RC-boxed struct parameter. -/
def callArgCompatWith (pol : CallGatePolicy) (argTy paramTy : ZedTy) : Bool :=
  match argTy, paramTy with
  | .tyInt,  .tyStruct _ => !pol.rejectIntForStruct
  | .tyF64,  .tyStruct _ => !pol.rejectF64ForStruct
  | .tyBool, .tyStruct _ => !pol.rejectBoolForStruct
  | a,       p           => decide (a = p)

/-- Production static call-argument compatibility gate (`strictGatePolicy`). -/
def callArgCompat (argTy paramTy : ZedTy) : Bool :=
  callArgCompatWith strictGatePolicy argTy paramTy

/-- Pairwise multi-argument compatibility gate checking exact arity and every slot. -/
def callArgsCompatWith (pol : CallGatePolicy) : List ZedTy → List ZedTy → Bool
  | [], [] => true
  | a :: as, p :: ps => callArgCompatWith pol a p && callArgsCompatWith pol as ps
  | _, _ => false

/-- Production multi-argument compatibility gate (`strictGatePolicy`). -/
def callArgsCompat (argTys paramTys : List ZedTy) : Bool :=
  callArgsCompatWith strictGatePolicy argTys paramTys

/-- Primitive scalars and RC-boxed types are strictly disjoint. -/
theorem primScalar_disjoint_rcBoxed (t : ZedTy) :
    !(isPrimScalar t && isRcBoxed t) = true := by
  cases t <;> rfl

/-- `isPrimScalar t = true` implies `isRcBoxed t = false`. -/
theorem isPrimScalar_implies_not_rcBoxed {t : ZedTy} (h : isPrimScalar t = true) :
    isRcBoxed t = false := by
  cases t <;> simp [isPrimScalar, isRcBoxed] at h ⊢

/-- `isRcBoxed t = true` implies `isPrimScalar t = false`. -/
theorem isRcBoxed_implies_not_primScalar {t : ZedTy} (h : isRcBoxed t = true) :
    isPrimScalar t = false := by
  cases t <;> simp [isPrimScalar, isRcBoxed] at h ⊢

/-- `tyRcKind t = .rcPtr` iff `isRcBoxed t = true`. -/
theorem tyRcKind_eq_rcPtr_iff (t : ZedTy) :
    tyRcKind t = .rcPtr ↔ isRcBoxed t = true := by
  unfold tyRcKind
  cases h : isRcBoxed t <;> simp

/-- Under `strictGatePolicy`, `callArgCompat a p = true` iff `a = p`. -/
theorem callArgCompat_iff_eq (a p : ZedTy) :
    callArgCompat a p = true ↔ a = p := by
  cases a <;> cases p <;> simp [callArgCompat, callArgCompatWith, strictGatePolicy]

/-- The strict gate rejects `int` for any RC-boxed struct parameter. -/
theorem callArgCompat_rejects_int_for_struct (sid : Nat) :
    callArgCompat .tyInt (.tyStruct sid) = false := by
  rfl

/-- The strict gate rejects `f64` for any RC-boxed struct parameter. -/
theorem callArgCompat_rejects_f64_for_struct (sid : Nat) :
    callArgCompat .tyF64 (.tyStruct sid) = false := by
  rfl

/-- The strict gate rejects `bool` for any RC-boxed struct parameter. -/
theorem callArgCompat_rejects_bool_for_struct (sid : Nat) :
    callArgCompat .tyBool (.tyStruct sid) = false := by
  rfl

/-- The strict gate rejects every primitive scalar (`int`, `f64`, `bool`) for any struct parameter. -/
theorem callArgCompat_rejects_any_scalar_for_struct {a : ZedTy} (hScalar : isPrimScalar a = true)
    (sid : Nat) :
    callArgCompat a (.tyStruct sid) = false := by
  cases a <;> simp [isPrimScalar, callArgCompat, callArgCompatWith, strictGatePolicy] at hScalar ⊢

/-- The strict gate rejects every primitive scalar for any RC-boxed parameter (`tyStruct` or `tyStr`). -/
theorem callArgCompat_rejects_any_scalar_for_rcBoxed {a p : ZedTy}
    (hScalar : isPrimScalar a = true) (hRc : isRcBoxed p = true) :
    callArgCompat a p = false := by
  cases a <;> cases p <;>
    simp [isPrimScalar, isRcBoxed, callArgCompat, callArgCompatWith, strictGatePolicy] at hScalar hRc ⊢

/-- Reflexivity of the strict call-argument compatibility gate. -/
theorem callArgCompat_refl (t : ZedTy) : callArgCompat t t = true := by
  exact (callArgCompat_iff_eq t t).mpr rfl

/-- Transitivity of the strict call-argument compatibility gate. -/
theorem callArgCompat_trans {a b c : ZedTy}
    (h1 : callArgCompat a b = true) (h2 : callArgCompat b c = true) :
    callArgCompat a c = true := by
  rw [callArgCompat_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

/-- Passing the strict gate preserves static RC kind (`nonRc` vs `rcPtr`). -/
theorem callArgCompat_preserves_rcKind {a p : ZedTy} (h : callArgCompat a p = true) :
    tyRcKind a = tyRcKind p := by
  rw [(callArgCompat_iff_eq a p).mp h]

/-- Passing the strict gate for a struct parameter forces the argument to be the exact same struct. -/
theorem callArgCompat_struct_implies_struct {a : ZedTy} {sid : Nat}
    (h : callArgCompat a (.tyStruct sid) = true) :
    a = .tyStruct sid :=
  (callArgCompat_iff_eq a (.tyStruct sid)).mp h

/-- Multi-argument compatibility enforces exact arity equality. -/
theorem callArgsCompatWith_length_eq {pol : CallGatePolicy} :
    ∀ {as ps : List ZedTy}, callArgsCompatWith pol as ps = true → as.length = ps.length
  | [], [], _ => rfl
  | _ :: as, _ :: ps, h => by
    simp only [callArgsCompatWith, Bool.and_eq_true] at h
    have ih := callArgsCompatWith_length_eq h.2
    simp [ih]
  | [], _ :: _, h => by simp [callArgsCompatWith] at h
  | _ :: _, [], h => by simp [callArgsCompatWith] at h

/-- Strict multi-argument compatibility implies exact list equality of argument and parameter types. -/
theorem callArgsCompat_iff_eq :
    ∀ (as ps : List ZedTy), callArgsCompat as ps = true ↔ as = ps
  | [], [] => by simp [callArgsCompat, callArgsCompatWith]
  | a :: as, p :: ps => by
    simp only [callArgsCompat, callArgsCompatWith, Bool.and_eq_true]
    constructor
    · intro ⟨h1, h2⟩
      have ha : a = p := (callArgCompat_iff_eq a p).mp h1
      have has : as = ps := (callArgsCompat_iff_eq as ps).mp h2
      rw [ha, has]
    · intro h
      injection h with ha has
      exact ⟨(callArgCompat_iff_eq a p).mpr ha, (callArgsCompat_iff_eq as ps).mpr has⟩
  | [], _ :: _ => by simp [callArgsCompat, callArgsCompatWith]
  | _ :: _, [] => by simp [callArgsCompat, callArgsCompatWith]

/-- Elementwise projection of multi-argument compatibility at index `k`. -/
theorem callArgsCompat_getElem? {as ps : List ZedTy}
    (h : callArgsCompat as ps = true) (k : Nat) :
    as[k]? = ps[k]? := by
  rw [(callArgsCompat_iff_eq as ps).mp h]

/-! ============================================================================
    Part 2: Concrete Runtime Values, Heap Model & Non-Circular Type Typing
    ============================================================================ -/

/-- Heap address (index into the flat heap table). -/
abbrev Addr := Nat

/-- Concrete Stage-1 runtime 64-bit word values.
    Primitive scalars (`vInt`, `vF64`, `vBool`, `vUnit`) are raw unboxed words — NOT heap pointers.
    `vNull` represents word `0` (explicitly guarded by `if (child_i64 == 0) return;` in
    `s1_drop_push_child`). `vHeapPtr a` represents a non-null `S1RcHdr`-prefixed allocation. -/
inductive RtVal where
  | vInt     : Int → RtVal
  | vF64     : Nat → RtVal      -- IEEE-754 64-bit bit pattern
  | vBool    : Bool → RtVal
  | vUnit    : RtVal
  | vNull    : RtVal
  | vHeapPtr : Addr → RtVal
  deriving Repr, DecidableEq

/-- Predicate identifying non-heap primitive scalar values that MUST NEVER enter
    a `s1_box_alloc` `ptr_mask`-set slot or `s1_drop_push_child`. -/
def isNonHeapScalar : RtVal → Bool
  | .vInt _     => true
  | .vF64 _     => true
  | .vBool _    => true
  | .vUnit      => true
  | .vNull      => false
  | .vHeapPtr _ => false

/-- Canonical zero-initialized runtime value for each static type. -/
def defaultValForTy : ZedTy → RtVal
  | .tyInt      => .vInt 0
  | .tyF64      => .vF64 0
  | .tyBool     => .vBool false
  | .tyUnit     => .vUnit
  | .tyStr      => .vNull
  | .tyStruct _ => .vNull

/-- Kind tag of a Perceus heap object (`S1_KIND_BOX` for structs vs `S1_KIND_STR` for strings). -/
inductive HeapObjKind where
  | kBox : Nat → HeapObjKind
  | kStr : HeapObjKind
  deriving Repr, DecidableEq

/-- A single Perceus-managed heap object (`S1RcHdr` + payload word slots). -/
structure HeapObj where
  rc      : Nat
  nwords  : Nat
  ptrMask : Nat
  slots   : List RtVal
  kind    : HeapObjKind
  deriving Repr, DecidableEq

/-- Concrete runtime heap: a grow-only table of `HeapObj` indexed by `Addr`.
    Freed objects retain their slot with `rc = 0` so dangling accesses are explicitly detectable. -/
abbrev Heap := List HeapObj

/-- Struct schema: nominal struct ID and ordered field types. -/
structure StructSchema where
  sid    : Nat
  fields : List ZedTy
  deriving Repr, DecidableEq

/-- Schema environment mapping struct IDs to their definitions. -/
abbrev SchemaEnv := List StructSchema

/-- Look up a struct schema by `sid`. -/
def lookupSchema : SchemaEnv → Nat → Option StructSchema
  | [], _ => none
  | sc :: rest, sid => if sc.sid == sid then some sc else lookupSchema rest sid

/-- Valid value for a `ptr_mask`-set slot in `H`: either `vNull` (0) or a `vHeapPtr`
    pointing to an existing allocation in `H`. Never a primitive scalar. -/
def isValidRcSlotVal (H : Heap) (v : RtVal) : Prop :=
  v = .vNull ∨ ∃ (a : Addr) (obj : HeapObj), v = .vHeapPtr a ∧ H[a]? = some obj

/-- Decidable Boolean counterpart of `isValidRcSlotVal` for executable witnesses. -/
def isValidRcSlotValBool (H : Heap) : RtVal → Bool
  | .vNull      => true
  | .vHeapPtr a => a < H.length
  | _           => false

/-- Soundness of `isValidRcSlotValBool` relative to `isValidRcSlotVal`. -/
theorem isValidRcSlotValBool_iff (H : Heap) (v : RtVal) :
    isValidRcSlotValBool H v = true ↔ isValidRcSlotVal H v := by
  cases v with
  | vNull =>
    simp [isValidRcSlotValBool, isValidRcSlotVal]
  | vHeapPtr a =>
    simp only [isValidRcSlotValBool, isValidRcSlotVal, decide_eq_true_eq]
    constructor
    · intro hlt
      right
      exact ⟨a, H[a], rfl, List.getElem?_eq_getElem hlt⟩
    · intro h
      rcases h with hnull | ⟨a', obj, heq, hget⟩
      · cases hnull
      · injection heq with ha
        subst ha
        exact (List.getElem?_eq_some_iff.mp hget).1
  | vInt _ | vF64 _ | vBool _ | vUnit =>
    simp [isValidRcSlotValBool, isValidRcSlotVal]

/-- No valid RC slot value is a non-heap primitive scalar. -/
theorem isValidRcSlotVal_not_scalar {H : Heap} {v : RtVal} (h : isValidRcSlotVal H v) :
    isNonHeapScalar v = false := by
  rcases h with rfl | ⟨_, _, rfl, _⟩ <;> rfl

/-- Non-circular runtime value typing judgment relative to heap `H`.
    Because heap pointers are checked by object kind tag (`kBox sid` / `kStr`) rather than
    recursively unfolding fields, this supports arbitrary nested and cyclic structs. -/
def valMatchesTy (H : Heap) (v : RtVal) (ty : ZedTy) : Prop :=
  match ty with
  | .tyInt => ∃ n, v = .vInt n
  | .tyF64 => ∃ b, v = .vF64 b
  | .tyBool => ∃ b, v = .vBool b
  | .tyUnit => v = .vUnit
  | .tyStr =>
      v = .vNull ∨ ∃ (a : Addr) (obj : HeapObj), v = .vHeapPtr a ∧ H[a]? = some obj ∧ obj.kind = .kStr
  | .tyStruct sid =>
      v = .vNull ∨ ∃ (a : Addr) (obj : HeapObj), v = .vHeapPtr a ∧ H[a]? = some obj ∧ obj.kind = .kBox sid

/-- `defaultValForTy ty` always satisfies `valMatchesTy H _ ty` in every heap `H`. -/
theorem valMatchesTy_defaultValForTy (H : Heap) (ty : ZedTy) :
    valMatchesTy H (defaultValForTy ty) ty := by
  cases ty with
  | tyInt => exact ⟨0, rfl⟩
  | tyF64 => exact ⟨0, rfl⟩
  | tyBool => exact ⟨false, rfl⟩
  | tyUnit => rfl
  | tyStr => left; rfl
  | tyStruct _ => left; rfl

/-- Every value matching an RC-boxed type (`tyStruct` or `tyStr`) is a valid RC slot value. -/
theorem valMatchesTy_rcBoxed_isValidRcSlotVal {H : Heap} {v : RtVal} {ty : ZedTy}
    (hRc : isRcBoxed ty = true) (hTy : valMatchesTy H v ty) :
    isValidRcSlotVal H v := by
  cases ty with
  | tyStruct sid =>
    rcases hTy with rfl | ⟨a, obj, rfl, hget, _⟩
    · left; rfl
    · right; exact ⟨a, obj, rfl, hget⟩
  | tyStr =>
    rcases hTy with rfl | ⟨a, obj, rfl, hget, _⟩
    · left; rfl
    · right; exact ⟨a, obj, rfl, hget⟩
  | tyInt | tyF64 | tyBool | tyUnit =>
    simp [isRcBoxed] at hRc

/-- Every value matching an RC-boxed type is NEVER a non-heap primitive scalar. -/
theorem valMatchesTy_rcBoxed_not_scalar {H : Heap} {v : RtVal} {ty : ZedTy}
    (hRc : isRcBoxed ty = true) (hTy : valMatchesTy H v ty) :
    isNonHeapScalar v = false :=
  isValidRcSlotVal_not_scalar (valMatchesTy_rcBoxed_isValidRcSlotVal hRc hTy)

/-- Every value matching a primitive scalar type (`int`, `f64`, `bool`) is a non-heap scalar. -/
theorem valMatchesTy_primScalar_isNonHeap {H : Heap} {v : RtVal} {ty : ZedTy}
    (hSc : isPrimScalar ty = true) (hTy : valMatchesTy H v ty) :
    isNonHeapScalar v = true := by
  cases ty with
  | tyInt => rcases hTy with ⟨_, rfl⟩; rfl
  | tyF64 => rcases hTy with ⟨_, rfl⟩; rfl
  | tyBool => rcases hTy with ⟨_, rfl⟩; rfl
  | tyUnit | tyStr | tyStruct _ => simp [isPrimScalar] at hSc

/-- Passing the strict call-argument compatibility gate preserves `valMatchesTy`. -/
theorem callArgCompat_preserves_valMatchesTy {H : Heap} {v : RtVal} {a p : ZedTy}
    (hCompat : callArgCompat a p = true) (hVal : valMatchesTy H v a) :
    valMatchesTy H v p := by
  rw [(callArgCompat_iff_eq a p).mp hCompat] at hVal
  exact hVal

/-- Heap evolution relation: `H'` preserves the existence and `kind` of every object in `H`.
    Holds across `s1_box_alloc`, `boxStoreSlot`, and `s1_drop_push_child` / `s1_rc_drop`. -/
def HeapPreservesKinds (H H' : Heap) : Prop :=
  ∀ (a : Addr) (obj : HeapObj), H[a]? = some obj →
    ∃ (obj' : HeapObj), H'[a]? = some obj' ∧ obj'.kind = obj.kind

/-- Reflexivity of `HeapPreservesKinds`. -/
theorem heapPreservesKinds_refl (H : Heap) : HeapPreservesKinds H H :=
  fun _ obj h => ⟨obj, h, rfl⟩

/-- Transitivity of `HeapPreservesKinds`. -/
theorem heapPreservesKinds_trans {H1 H2 H3 : Heap}
    (h12 : HeapPreservesKinds H1 H2) (h23 : HeapPreservesKinds H2 H3) :
    HeapPreservesKinds H1 H3 := by
  intro a obj h1
  obtain ⟨obj2, h2, hk2⟩ := h12 a obj h1
  obtain ⟨obj3, h3, hk3⟩ := h23 a obj2 h2
  exact ⟨obj3, h3, hk3.trans hk2⟩

/-- `isValidRcSlotVal` is monotonic under `HeapPreservesKinds`. -/
theorem isValidRcSlotVal_mono {H H' : Heap} {v : RtVal}
    (hMono : HeapPreservesKinds H H') (hv : isValidRcSlotVal H v) :
    isValidRcSlotVal H' v := by
  rcases hv with rfl | ⟨a, obj, rfl, hget⟩
  · left; rfl
  · obtain ⟨obj', hget', _⟩ := hMono a obj hget
    right; exact ⟨a, obj', rfl, hget'⟩

/-- `valMatchesTy` is monotonic under `HeapPreservesKinds`. -/
theorem valMatchesTy_mono {H H' : Heap} {v : RtVal} {ty : ZedTy}
    (hMono : HeapPreservesKinds H H') (hv : valMatchesTy H v ty) :
    valMatchesTy H' v ty := by
  cases ty with
  | tyInt | tyF64 | tyBool | tyUnit => exact hv
  | tyStr =>
    rcases hv with rfl | ⟨a, obj, rfl, hget, hk⟩
    · left; rfl
    · obtain ⟨obj', hget', hk'⟩ := hMono a obj hget
      right; exact ⟨a, obj', rfl, hget', hk'.trans hk⟩
  | tyStruct sid =>
    rcases hv with rfl | ⟨a, obj, rfl, hget, hk⟩
    · left; rfl
    · obtain ⟨obj', hget', hk'⟩ := hMono a obj hget
      right; exact ⟨a, obj', rfl, hget', hk'.trans hk⟩

/-! ============================================================================
    Part 3: `s1_box_alloc` 48-Word `ptr_mask` Algebra & `upgrade_box_alloc_mask`
    ============================================================================ -/

/-- Helper computing the 48-bit `ptr_mask` starting from bit offset `idx`.
    Mirrors `s1_box_mask48` in `zed/selfhost/stage1_driver/rc_lower.zed`. -/
def computePtrMaskAux (idx : Nat) : List Bool → Nat
  | [] => 0
  | b :: rest =>
      let tail := computePtrMaskAux (idx + 1) rest
      if b && idx < S1_BOX_MAX_WORDS then tail ||| (1 <<< idx) else tail

/-- Compute the 48-bit `ptr_mask` for a list of per-word RC flags. -/
def computePtrMask (flags : List Bool) : Nat :=
  computePtrMaskAux 0 flags

/-- Compute the 48-bit `ptr_mask` directly from a struct's field types. -/
def structPtrMask (fields : List ZedTy) : Nat :=
  computePtrMask (fields.map isRcBoxed)

/-- Exact bit characterization of `computePtrMaskAux`. -/
theorem computePtrMaskAux_testBit (idx : Nat) (flags : List Bool) (k : Nat) :
    Nat.testBit (computePtrMaskAux idx flags) k =
      decide (idx ≤ k ∧ k < S1_BOX_MAX_WORDS ∧ flags[k - idx]? = some true) := by
  induction flags generalizing idx with
  | nil =>
    simp [computePtrMaskAux]
  | cons b rest ih =>
    simp only [computePtrMaskAux]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [Nat.testBit_or, ih (idx + 1), Nat.testBit_shiftLeft]
      by_cases hkeq : k = idx
      · subst hkeq
        have hlt : k < S1_BOX_MAX_WORDS := hcond.2
        have hb : b = true := hcond.1
        simp [hlt, hb]
      · by_cases hkge : idx ≤ k
        · have hkgt : idx + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkge (Ne.symm hkeq))
          have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          have hbit : Nat.testBit 1 (k - idx) = false := by
            rw [hsub]
            simp [Nat.testBit_succ]
          rw [hbit]
          simp [hkge, hkgt, hsub]
        · have hnot1 : ¬ (idx + 1 ≤ k) := by omega
          simp [hkge, hnot1]
    · rename_i hcond
      rw [ih (idx + 1)]
      by_cases hkeq : k = idx
      · subst hkeq
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
        have hnot : ¬ (k + 1 ≤ k) := by omega
        by_cases hlt : k < S1_BOX_MAX_WORDS
        · have hb : b = false := by
            cases hb' : b
            · rfl
            · exact absurd hlt (hcond hb')
          simp [hlt, hb, hnot]
        · simp [hlt]
      · by_cases hkge : idx ≤ k
        · have hkgt : idx + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkge (Ne.symm hkeq))
          have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          simp [hkge, hkgt, hsub]
        · have hnot1 : ¬ (idx + 1 ≤ k) := by omega
          simp [hkge, hnot1]

/-- Exact bit characterization of `computePtrMask`: bit `k` is set iff `k < 48` and `flags[k]? = some true`. -/
theorem computePtrMask_testBit (flags : List Bool) (k : Nat) :
    Nat.testBit (computePtrMask flags) k =
      decide (k < S1_BOX_MAX_WORDS ∧ flags[k]? = some true) := by
  unfold computePtrMask
  rw [computePtrMaskAux_testBit 0 flags k]
  simp

/-- Exact bit characterization of `structPtrMask`: bit `k` is set iff `k < 48` and field `k` is RC-boxed. -/
theorem structPtrMask_testBit (fields : List ZedTy) (k : Nat) :
    Nat.testBit (structPtrMask fields) k = true ↔
      k < S1_BOX_MAX_WORDS ∧ ∃ ty, fields[k]? = some ty ∧ isRcBoxed ty = true := by
  unfold structPtrMask
  rw [computePtrMask_testBit]
  simp only [decide_eq_true_eq, List.getElem?_map]
  constructor
  · rintro ⟨hlt, hmap⟩
    cases hget : fields[k]? with
    | none => simp [hget] at hmap
    | some ty =>
      simp [hget] at hmap
      exact ⟨hlt, ty, rfl, hmap⟩
  · rintro ⟨hlt, ty, hget, hrc⟩
    exact ⟨hlt, by simp [hget, hrc]⟩

/-- Scalar fields (`int`, `f64`, `bool`) NEVER have their bit set in `structPtrMask`. -/
theorem structPtrMask_scalar_bit_false {fields : List ZedTy} {k : Nat} {ty : ZedTy}
    (hget : fields[k]? = some ty) (hSc : isPrimScalar ty = true) :
    Nat.testBit (structPtrMask fields) k = false := by
  cases hbit : Nat.testBit (structPtrMask fields) k
  · rfl
  · obtain ⟨_, ty', hget', hrc⟩ := (structPtrMask_testBit fields k).mp hbit
    rw [hget] at hget'
    injection hget' with heq
    subst heq
    have hnot := isPrimScalar_implies_not_rcBoxed hSc
    rw [hrc] at hnot
    cases hnot

/-- Models `upgrade_box_alloc_mask` in `zed/selfhost/stage1_driver/rc_pass_live.zed`:
    upgrades an inline 48-word `s1_box_alloc` `baseMask` using the static `RcKind` of
    all `IR_STORE_I64` writes `(slot, kind)` to the box pointer. -/
def upgradeMask (baseMask : Nat) : List (Nat × RcKind) → Nat
  | [] => baseMask
  | (slot, kind) :: rest =>
      let m' :=
        if kind == .rcPtr && slot < S1_BOX_MAX_WORDS then
          baseMask ||| (1 <<< slot)
        else
          baseMask
      upgradeMask m' rest

/-- Exact bit characterization of `upgradeMask`. -/
theorem upgradeMask_testBit (baseMask : Nat) (writes : List (Nat × RcKind)) (k : Nat) :
    Nat.testBit (upgradeMask baseMask writes) k = true ↔
      Nat.testBit baseMask k = true ∨ (k < S1_BOX_MAX_WORDS ∧ (k, .rcPtr) ∈ writes) := by
  induction writes generalizing baseMask with
  | nil =>
    simp [upgradeMask]
  | cons w rest ih =>
    rcases w with ⟨slot, kind⟩
    simp only [upgradeMask]
    rw [ih]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, hlt⟩
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
      constructor
      · intro h
        rcases h with (hbase | hshift) | ⟨hklt, hmem⟩
        · left; exact hbase
        · right
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hshift
          have hkeq : k = slot := by
            rcases hshift with ⟨hge, hbit⟩
            cases hm : k - slot with
            | zero => omega
            | succ m =>
              rw [hm] at hbit
              simp [Nat.testBit_succ] at hbit
          subst hkeq
          exact ⟨hlt, List.mem_cons_self⟩
        · right; exact ⟨hklt, List.mem_cons_of_mem _ hmem⟩
      · intro h
        rcases h with hbase | ⟨hklt, hmem⟩
        · left; left; exact hbase
        · rcases List.mem_cons.mp hmem with heq | htail
          · injection heq with hks _
            subst hks
            left; right
            simp
          · right; exact ⟨hklt, htail⟩
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at hcond
      constructor
      · intro h
        rcases h with hbase | ⟨hklt, hmem⟩
        · left; exact hbase
        · right; exact ⟨hklt, List.mem_cons_of_mem _ hmem⟩
      · intro h
        rcases h with hbase | ⟨hklt, hmem⟩
        · left; exact hbase
        · rcases List.mem_cons.mp hmem with heq | htail
          · injection heq with hks hkr
            subst hks; subst hkr
            exact absurd hklt (hcond rfl)
          · right; exact ⟨hklt, htail⟩

/-- Core Perceus box invariant: every slot `k < b.nwords` with bit `k` set in `b.ptrMask`
    contains a valid RC slot value (`vNull` or live `vHeapPtr`) in `H`, never a scalar. -/
def BoxMaskInvariant (H : Heap) (b : HeapObj) : Prop :=
  b.slots.length = b.nwords ∧
  b.nwords ≤ S1_BOX_MAX_WORDS ∧
  ∀ k, k < b.nwords → Nat.testBit b.ptrMask k = true →
    isValidRcSlotVal H (b.slots.getD k .vNull)

/-- Heap-wide `ptr_mask` invariant: every `S1_KIND_BOX` object in `H` satisfies `BoxMaskInvariant`. -/
def HeapInvariant (H : Heap) : Prop :=
  ∀ (a : Addr) (obj : HeapObj), H[a]? = some obj →
    (∀ sid, obj.kind = .kBox sid → BoxMaskInvariant H obj)

/-- Full schema-typed heap invariant: every `S1_KIND_BOX` object in `H` matches its `StructSchema`,
    its `ptrMask` only marks RC-boxed field slots, and every field slot holds a value matching
    its declared field type. -/
def HeapTyped (env : SchemaEnv) (H : Heap) : Prop :=
  ∀ (a : Addr) (obj : HeapObj) (sid : Nat), H[a]? = some obj → obj.kind = .kBox sid →
    ∃ sc, lookupSchema env sid = some sc ∧
      obj.nwords = sc.fields.length ∧
      obj.slots.length = obj.nwords ∧
      obj.nwords ≤ S1_BOX_MAX_WORDS ∧
      (∀ k, Nat.testBit obj.ptrMask k = true →
        ∃ ty, sc.fields[k]? = some ty ∧ isRcBoxed ty = true) ∧
      (∀ k ty, sc.fields[k]? = some ty →
        valMatchesTy H (obj.slots.getD k .vNull) ty)

/-- `HeapTyped` implies `HeapInvariant`: every `ptr_mask`-set slot holds a valid RC slot value. -/
theorem heapTyped_implies_heapInvariant {env : SchemaEnv} {H : Heap} (hT : HeapTyped env H) :
    HeapInvariant H := by
  intro a obj hget sid hk
  obtain ⟨sc, _, _, hslen, hmax, hmask, hslots⟩ := hT a obj sid hget hk
  refine ⟨hslen, hmax, ?_⟩
  intro k _ hbit
  obtain ⟨ty, hfty, hrc⟩ := hmask k hbit
  exact valMatchesTy_rcBoxed_isValidRcSlotVal hrc (hslots k ty hfty)

/-- Under `HeapInvariant`, NO `ptr_mask`-set slot of any box in `H` can hold a primitive scalar. -/
theorem heapInvariant_no_scalar_in_ptr_mask {H : Heap} (hInv : HeapInvariant H)
    {a : Addr} {obj : HeapObj} {sid : Nat} (hget : H[a]? = some obj) (hk : obj.kind = .kBox sid)
    {k : Nat} (hklt : k < obj.nwords) (hbit : Nat.testBit obj.ptrMask k = true) :
    isNonHeapScalar (obj.slots.getD k .vNull) = false := by
  have hbm := hInv a obj hget sid hk
  exact isValidRcSlotVal_not_scalar (hbm.2.2 k hklt hbit)

/-- Low-level `s1_box_alloc(nwords, ptrMask)` allocating a zero-initialized (`vNull`)
    `S1_KIND_BOX` object with `rc = 1`. Mirrors `rt_shim.c`. -/
def s1BoxAlloc (H : Heap) (nwords : Nat) (ptrMask : Nat) (sid : Nat) : Heap × Addr :=
  let obj : HeapObj := {
    rc      := 1
    nwords  := nwords
    ptrMask := ptrMask
    slots   := List.replicate nwords .vNull
    kind    := .kBox sid
  }
  (H ++ [obj], H.length)

/-- Low-level `IR_STORE_I64` writing `v` into slot `k` of box `addr`. -/
def boxStoreSlot (H : Heap) (addr : Addr) (k : Nat) (v : RtVal) : Heap :=
  match H[addr]? with
  | none => H
  | some obj =>
      let obj' := { obj with slots := obj.slots.set k v }
      H.set addr obj'

/-- High-level `emit_alloc_words_rc`: allocates a `S1_KIND_BOX` with `structPtrMask` and
    initializes all word slots from `fieldVals`. -/
def s1BoxAllocInit (H : Heap) (sid : Nat) (ptrMask : Nat) (fieldVals : List RtVal) : Heap × Addr :=
  let obj : HeapObj := {
    rc      := 1
    nwords  := fieldVals.length
    ptrMask := ptrMask
    slots   := fieldVals
    kind    := .kBox sid
  }
  (H ++ [obj], H.length)

/-- `s1BoxAlloc` preserves all existing heap object kinds. -/
theorem s1BoxAlloc_preserves_kinds (H : Heap) (nwords ptrMask sid : Nat) :
    HeapPreservesKinds H (s1BoxAlloc H nwords ptrMask sid).1 := by
  intro a obj hget
  have hlt : a < H.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨obj, ?_, rfl⟩
  simp only [s1BoxAlloc]
  rw [List.getElem?_append_left hlt]
  exact hget

/-- `s1BoxAllocInit` preserves all existing heap object kinds. -/
theorem s1BoxAllocInit_preserves_kinds (H : Heap) (sid ptrMask : Nat) (vals : List RtVal) :
    HeapPreservesKinds H (s1BoxAllocInit H sid ptrMask vals).1 := by
  intro a obj hget
  have hlt : a < H.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨obj, ?_, rfl⟩
  simp only [s1BoxAllocInit]
  rw [List.getElem?_append_left hlt]
  exact hget

/-- `boxStoreSlot` preserves all existing heap object kinds. -/
theorem boxStoreSlot_preserves_kinds (H : Heap) (addr k : Nat) (v : RtVal) :
    HeapPreservesKinds H (boxStoreSlot H addr k v) := by
  intro a obj hget
  unfold boxStoreSlot
  cases haddr : H[addr]? with
  | none => exact ⟨obj, hget, rfl⟩
  | some target =>
    by_cases heq : a = addr
    · subst heq
      rw [haddr] at hget
      injection hget with hobj
      subst hobj
      have hlt : a < H.length := (List.getElem?_eq_some_iff.mp haddr).1
      refine ⟨{ target with slots := target.slots.set k v }, ?_, rfl⟩
      simp [hlt]
    · refine ⟨obj, ?_, rfl⟩
      rw [List.getElem?_set_ne (Ne.symm heq)]
      exact hget

/-- `s1BoxAlloc` preserves `HeapInvariant` for any `nwords ≤ 48` and any `ptrMask`,
    because every freshly allocated slot is zero-initialized to `vNull`. -/
theorem s1BoxAlloc_preserves_heapInvariant {H : Heap} (hInv : HeapInvariant H)
    {nwords : Nat} (hmax : nwords ≤ S1_BOX_MAX_WORDS) (ptrMask sid : Nat) :
    HeapInvariant (s1BoxAlloc H nwords ptrMask sid).1 := by
  intro a obj hget sid' hk
  have hMono := s1BoxAlloc_preserves_kinds H nwords ptrMask sid
  simp only [s1BoxAlloc] at hget
  by_cases hlt : a < H.length
  · rw [List.getElem?_append_left hlt] at hget
    have hbm := hInv a obj hget sid' hk
    refine ⟨hbm.1, hbm.2.1, ?_⟩
    intro k hklt hbit
    exact isValidRcSlotVal_mono hMono (hbm.2.2 k hklt hbit)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    have hidx : a - H.length = 0 := by
      cases hd : a - H.length with
      | zero => rfl
      | succ m =>
        rw [hd] at hget
        simp at hget
    rw [hidx] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    refine ⟨by simp, hmax, ?_⟩
    intro k hklt _
    left
    simp [List.getD, hklt]

/-- `boxStoreSlot` preserves `HeapInvariant` whenever a write to a `ptr_mask`-set slot
    stores a valid RC slot value (never a primitive scalar). -/
theorem boxStoreSlot_preserves_heapInvariant {H : Heap} (hInv : HeapInvariant H)
    {addr k : Nat} {v : RtVal}
    (hSafe : ∀ obj sid, H[addr]? = some obj → obj.kind = .kBox sid →
      Nat.testBit obj.ptrMask k = true → isValidRcSlotVal H v) :
    HeapInvariant (boxStoreSlot H addr k v) := by
  have hMono := boxStoreSlot_preserves_kinds H addr k v
  intro a obj hget sid hk
  unfold boxStoreSlot at hget
  cases haddr : H[addr]? with
  | none =>
    rw [haddr] at hget
    simp only [boxStoreSlot, haddr]
    exact hInv a obj hget sid hk
  | some target =>
    rw [haddr] at hget
    by_cases heq : a = addr
    · subst heq
      have hlt : a < H.length := (List.getElem?_eq_some_iff.mp haddr).1
      rw [List.getElem?_set_self hlt] at hget
      injection hget with hobj
      subst hobj
      have hbm := hInv a target haddr sid hk
      refine ⟨by simp [hbm.1], hbm.2.1, ?_⟩
      intro j hjlt hbit
      by_cases hj : j = k
      · subst hj
        have hjlen : j < target.slots.length := by rw [hbm.1]; exact hjlt
        have hv : (target.slots.set j v).getD j .vNull = v := by
          simp [List.getD, List.getElem?_set_self hjlen]
        rw [hv]
        exact isValidRcSlotVal_mono hMono (hSafe target sid haddr hk hbit)
      · have hv : (target.slots.set k v).getD j .vNull = target.slots.getD j .vNull := by
          simp [List.getD, List.getElem?_set_ne (Ne.symm hj)]
        rw [hv]
        exact isValidRcSlotVal_mono hMono (hbm.2.2 j hjlt hbit)
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hget
      have hbm := hInv a obj hget sid hk
      refine ⟨hbm.1, hbm.2.1, ?_⟩
      intro j hjlt hbit
      exact isValidRcSlotVal_mono hMono (hbm.2.2 j hjlt hbit)

/-- `s1BoxAllocInit` preserves `HeapTyped` when the allocated struct schema is valid,
    `ptrMask = structPtrMask sc.fields`, and every field value matches its declared type. -/
theorem s1BoxAllocInit_preserves_heapTyped {env : SchemaEnv} {H : Heap}
    (hHT : HeapTyped env H) {sid : Nat} {sc : StructSchema}
    (hSc : lookupSchema env sid = some sc)
    (hMax : sc.fields.length ≤ S1_BOX_MAX_WORDS)
    {vals : List RtVal} (hLen : vals.length = sc.fields.length)
    (hFields : ∀ k ty, sc.fields[k]? = some ty → valMatchesTy H (vals.getD k .vNull) ty) :
    HeapTyped env (s1BoxAllocInit H sid (structPtrMask sc.fields) vals).1 := by
  have hMono := s1BoxAllocInit_preserves_kinds H sid (structPtrMask sc.fields) vals
  intro a obj sid' hget hk
  simp only [s1BoxAllocInit] at hget
  by_cases hlt : a < H.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨sc', hsc', hnw, hslen, hmax', hmask', hslots'⟩ := hHT a obj sid' hget hk
    refine ⟨sc', hsc', hnw, hslen, hmax', hmask', ?_⟩
    intro k ty hfty
    exact valMatchesTy_mono hMono (hslots' k ty hfty)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    have hidx : a - H.length = 0 := by
      cases hd : a - H.length with
      | zero => rfl
      | succ m =>
        rw [hd] at hget
        simp at hget
    rw [hidx] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    injection hk with hsid
    subst hsid
    refine ⟨sc, hSc, hLen, rfl, by rw [hLen]; exact hMax, ?_, ?_⟩
    · intro k hbit
      obtain ⟨_, ty, hfty, hrc⟩ := (structPtrMask_testBit sc.fields k).mp hbit
      exact ⟨ty, hfty, hrc⟩
    · intro k ty hfty
      exact valMatchesTy_mono hMono (hFields k ty hfty)

/-- `upgradeMask` (`upgrade_box_alloc_mask`) preserves `BoxMaskInvariant` whenever every
    `RC_PTR` write `(k, .rcPtr)` writes a valid RC slot value into slot `k`. -/
theorem upgradeMask_preserves_boxMaskInvariant {H : Heap} {b : HeapObj}
    (hBase : BoxMaskInvariant H b) (writes : List (Nat × RcKind))
    (hWrites : ∀ k, (k, .rcPtr) ∈ writes → k < b.nwords →
      isValidRcSlotVal H (b.slots.getD k .vNull)) :
    BoxMaskInvariant H { b with ptrMask := upgradeMask b.ptrMask writes } := by
  refine ⟨hBase.1, hBase.2.1, ?_⟩
  intro k hklt hbit
  rw [upgradeMask_testBit] at hbit
  rcases hbit with hbase | ⟨_, hmem⟩
  · exact hBase.2.2 k hklt hbase
  · exact hWrites k hmem hklt

/-! ============================================================================
    Part 4: Operational Semantics of `s1_drop_push_child` & `s1_rc_drop`
    ============================================================================ -/

/-- Outcome of `s1_drop_push_child` or `s1_rc_drop`:
    - `.ok H' pushed`: safe execution, updated heap `H'` and newly zero-RC children to drop.
    - `.scalarFault v`: FATAL strict-audit / wild-pointer dereference caused by a non-heap
      primitive scalar (`int`/`f64`/`bool`/`unit`) entering `s1_drop_push_child`.
    - `.danglingFault a`: dangling/already-freed heap pointer (`rc == 0` or out-of-bounds). -/
inductive DropOutcome where
  | ok            : Heap → List Addr → DropOutcome
  | scalarFault   : RtVal → DropOutcome
  | danglingFault : Addr → DropOutcome
  deriving Repr, DecidableEq

/-- Predicate: a `DropOutcome` did NOT suffer a non-heap scalar fault. -/
def noScalarFault : DropOutcome → Bool
  | .scalarFault _ => false
  | _              => true

/-- Exact operational model of `s1_drop_push_child` in `zed/selfhost/stage1_driver/rt_shim.c`:
    - `vNull` (`child_i64 == 0`) returns immediately.
    - Non-heap scalars (`vInt`, `vF64`, `vBool`, `vUnit`) immediately trigger `.scalarFault`
      (mirroring `s1_strict_audit_ptr(child_i64, "s1_drop_push_child")` / wild dereference).
    - `vHeapPtr a` looks up `H[a]?`, checks `rc > 0`, decrements `rc`, and pushes `a` onto
      the drop worklist iff `rc - 1 == 0`. -/
def s1DropPushChild (H : Heap) (child : RtVal) : DropOutcome :=
  match child with
  | .vNull => .ok H []
  | .vHeapPtr a =>
      match H[a]? with
      | none => .danglingFault a
      | some obj =>
          if obj.rc == 0 then
            .danglingFault a
          else
            let rc' := obj.rc - 1
            let H' := H.set a { obj with rc := rc' }
            if rc' == 0 then .ok H' [a] else .ok H' []
  | other => .scalarFault other

/-- `s1DropPushChild` NEVER produces `.scalarFault` when given a valid RC slot value! -/
theorem s1DropPushChild_no_scalarFault_of_valid {H : Heap} {v : RtVal}
    (hValid : isValidRcSlotVal H v) :
    noScalarFault (s1DropPushChild H v) = true := by
  rcases hValid with rfl | ⟨a, obj, rfl, hget⟩
  · rfl
  · simp only [s1DropPushChild, hget]
    split <;> try rfl
    split <;> rfl

/-- `s1DropPushChild` preserves heap object kinds whenever it returns `.ok H' pushed`. -/
theorem s1DropPushChild_preserves_kinds {H H' : Heap} {v : RtVal} {pushed : List Addr}
    (hOk : s1DropPushChild H v = .ok H' pushed) :
    HeapPreservesKinds H H' := by
  cases v with
  | vNull =>
    simp only [s1DropPushChild, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact heapPreservesKinds_refl H
  | vHeapPtr a =>
    simp only [s1DropPushChild] at hOk
    cases hget : H[a]? with
    | none => simp [hget] at hOk
    | some obj =>
      simp only [hget] at hOk
      split at hOk
      · simp at hOk
      · split at hOk <;> (
          simp only [DropOutcome.ok.injEq] at hOk
          rw [← hOk.1]
          intro idx o hidx
          by_cases heq : idx = a
          · subst heq
            rw [hget] at hidx
            injection hidx with ho
            subst ho
            have hlt : idx < H.length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨{ obj with rc := obj.rc - 1 }, by simp [hlt], rfl⟩
          · exact ⟨o, by rw [List.getElem?_set_ne (Ne.symm heq)]; exact hidx, rfl⟩)
  | vInt _ | vF64 _ | vBool _ | vUnit =>
    simp [s1DropPushChild] at hOk

/-- `s1DropPushChild` preserves `HeapTyped` whenever it succeeds (decrementing `rc` never
    changes `kind`, `nwords`, `ptrMask`, or `slots`). -/
theorem s1DropPushChild_preserves_heapTyped {env : SchemaEnv} {H H' : Heap} {v : RtVal}
    {pushed : List Addr} (hHT : HeapTyped env H) (hOk : s1DropPushChild H v = .ok H' pushed) :
    HeapTyped env H' := by
  have hMono := s1DropPushChild_preserves_kinds hOk
  cases v with
  | vNull =>
    simp only [s1DropPushChild, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact hHT
  | vHeapPtr a =>
    simp only [s1DropPushChild] at hOk
    cases hget : H[a]? with
    | none => simp [hget] at hOk
    | some obj =>
      simp only [hget] at hOk
      split at hOk
      · simp at hOk
      · have hH' : H' = H.set a { obj with rc := obj.rc - 1 } := by
          split at hOk <;> (simp only [DropOutcome.ok.injEq] at hOk; exact hOk.1.symm)
        subst hH'
        intro idx o sid hidx hk
        by_cases heq : idx = a
        · subst heq
          have hlt : idx < H.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.getElem?_set_self hlt] at hidx
          injection hidx with ho
          subst ho
          obtain ⟨sc, hsc, hnw, hslen, hmax, hmask, hslots⟩ := hHT idx obj sid hget hk
          refine ⟨sc, hsc, hnw, hslen, hmax, hmask, ?_⟩
          intro k ty hfty
          exact valMatchesTy_mono hMono (hslots k ty hfty)
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hidx
          obtain ⟨sc, hsc, hnw, hslen, hmax, hmask, hslots⟩ := hHT idx o sid hidx hk
          refine ⟨sc, hsc, hnw, hslen, hmax, hmask, ?_⟩
          intro k ty hfty
          exact valMatchesTy_mono hMono (hslots k ty hfty)
  | vInt _ | vF64 _ | vBool _ | vUnit =>
    simp [s1DropPushChild] at hOk

/-- `s1DropPushChild` preserves `HeapInvariant` whenever it succeeds. -/
theorem s1DropPushChild_preserves_heapInvariant {H H' : Heap} {v : RtVal} {pushed : List Addr}
    (hInv : HeapInvariant H) (hOk : s1DropPushChild H v = .ok H' pushed) :
    HeapInvariant H' := by
  have hMono := s1DropPushChild_preserves_kinds hOk
  cases v with
  | vNull =>
    simp only [s1DropPushChild, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact hInv
  | vHeapPtr a =>
    simp only [s1DropPushChild] at hOk
    cases hget : H[a]? with
    | none => simp [hget] at hOk
    | some obj =>
      simp only [hget] at hOk
      split at hOk
      · simp at hOk
      · have hH' : H' = H.set a { obj with rc := obj.rc - 1 } := by
          split at hOk <;> (simp only [DropOutcome.ok.injEq] at hOk; exact hOk.1.symm)
        subst hH'
        intro idx o hidx sid hk
        by_cases heq : idx = a
        · subst heq
          have hlt : idx < H.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.getElem?_set_self hlt] at hidx
          injection hidx with ho
          subst ho
          have hbm := hInv idx obj hget sid hk
          refine ⟨hbm.1, hbm.2.1, ?_⟩
          intro k hklt hbit
          exact isValidRcSlotVal_mono hMono (hbm.2.2 k hklt hbit)
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hidx
          have hbm := hInv idx o hidx sid hk
          refine ⟨hbm.1, hbm.2.1, ?_⟩
          intro k hklt hbit
          exact isValidRcSlotVal_mono hMono (hbm.2.2 k hklt hbit)
  | vInt _ | vF64 _ | vBool _ | vUnit =>
    simp [s1DropPushChild] at hOk

/-- Collect all child values that `s1_rc_drop` will pass to `s1_drop_push_child` for a box `b`
    (all slots `k < b.nwords` where `Nat.testBit b.ptrMask k = true`). -/
def boxMaskedChildrenAux (b : HeapObj) : Nat → List RtVal
  | 0 => []
  | n + 1 =>
      let prev := boxMaskedChildrenAux b n
      if Nat.testBit b.ptrMask n then prev ++ [b.slots.getD n .vNull] else prev

/-- Ordered list of all `ptr_mask`-selected children of box `b`. -/
def boxMaskedChildren (b : HeapObj) : List RtVal :=
  boxMaskedChildrenAux b b.nwords

/-- Every child in `boxMaskedChildrenAux b n` comes from a `ptr_mask`-set slot `< n`. -/
theorem mem_boxMaskedChildrenAux {b : HeapObj} {n : Nat} {v : RtVal}
    (hmem : v ∈ boxMaskedChildrenAux b n) :
    ∃ k, k < n ∧ Nat.testBit b.ptrMask k = true ∧ v = b.slots.getD k .vNull := by
  induction n with
  | zero => simp [boxMaskedChildrenAux] at hmem
  | succ m ih =>
    simp only [boxMaskedChildrenAux] at hmem
    split at hmem
    · rename_i hbit
      rcases List.mem_append.mp hmem with hprev | hlast
      · obtain ⟨k, hkm, hkb, hv⟩ := ih hprev
        exact ⟨k, Nat.lt_succ_of_lt hkm, hkb, hv⟩
      · simp only [List.mem_singleton] at hlast
        exact ⟨m, Nat.lt_succ_self m, hbit, hlast⟩
    · obtain ⟨k, hkm, hkb, hv⟩ := ih hmem
      exact ⟨k, Nat.lt_succ_of_lt hkm, hkb, hv⟩

/-- Under `BoxMaskInvariant H b`, every child selected by `b.ptrMask` is a valid RC slot value
    (and NEVER a non-heap primitive scalar). -/
theorem boxMaskedChildren_all_valid {H : Heap} {b : HeapObj}
    (hbm : BoxMaskInvariant H b) {v : RtVal} (hmem : v ∈ boxMaskedChildren b) :
    isValidRcSlotVal H v ∧ isNonHeapScalar v = false := by
  obtain ⟨k, hklt, hbit, rfl⟩ := mem_boxMaskedChildrenAux hmem
  have hval := hbm.2.2 k hklt hbit
  exact ⟨hval, isValidRcSlotVal_not_scalar hval⟩

/-- Push a list of children sequentially through `s1DropPushChild`, collecting newly-zeroed
    child addresses (stopping immediately on any fault). -/
def s1DropPushList (H : Heap) (acc : List Addr) : List RtVal → DropOutcome
  | [] => .ok H acc
  | c :: cs =>
      match s1DropPushChild H c with
      | .ok H' pushed => s1DropPushList H' (acc ++ pushed) cs
      | .scalarFault v => .scalarFault v
      | .danglingFault a => .danglingFault a

/-- `s1DropPushList` NEVER triggers `.scalarFault` when every child in the list is a valid
    RC slot value in `H`, and preserves `HeapPreservesKinds` on `.ok`. -/
theorem s1DropPushList_no_scalarFault {H : Heap} {acc : List Addr} {cs : List RtVal}
    (hAll : ∀ c ∈ cs, isValidRcSlotVal H c) :
    noScalarFault (s1DropPushList H acc cs) = true ∧
    (∀ H' pushed, s1DropPushList H acc cs = .ok H' pushed → HeapPreservesKinds H H') := by
  induction cs generalizing H acc with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro H' _ hOk
    simp only [s1DropPushList, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact heapPreservesKinds_refl H
  | cons c rest ih =>
    have hcValid : isValidRcSlotVal H c := hAll c List.mem_cons_self
    have hcNoSf := s1DropPushChild_no_scalarFault_of_valid hcValid
    simp only [s1DropPushList]
    cases hstep : s1DropPushChild H c with
    | ok H1 pushed1 =>
      have hMono1 := s1DropPushChild_preserves_kinds hstep
      have hRest : ∀ x ∈ rest, isValidRcSlotVal H1 x := fun x hx =>
        isValidRcSlotVal_mono hMono1 (hAll x (List.mem_cons_of_mem c hx))
      obtain ⟨hNoSfRest, hMonoRest⟩ := ih hRest
      refine ⟨hNoSfRest, ?_⟩
      intro H' pushed' hOk
      exact heapPreservesKinds_trans hMono1 (hMonoRest H' pushed' hOk)
    | scalarFault v =>
      rw [hstep] at hcNoSf
      simp [noScalarFault] at hcNoSf
    | danglingFault a =>
      exact ⟨rfl, by intro _ _ h; cases h⟩

/-- `s1DropPushList` preserves `HeapTyped` whenever it succeeds. -/
theorem s1DropPushList_preserves_heapTyped {env : SchemaEnv} {H H' : Heap}
    {acc pushed : List Addr} {cs : List RtVal}
    (hHT : HeapTyped env H) (hOk : s1DropPushList H acc cs = .ok H' pushed) :
    HeapTyped env H' := by
  induction cs generalizing H acc with
  | nil =>
    simp only [s1DropPushList, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact hHT
  | cons c rest ih =>
    simp only [s1DropPushList] at hOk
    cases hstep : s1DropPushChild H c with
    | ok H1 pushed1 =>
      rw [hstep] at hOk
      exact ih (s1DropPushChild_preserves_heapTyped hHT hstep) hOk
    | scalarFault v => rw [hstep] at hOk; cases hOk
    | danglingFault a => rw [hstep] at hOk; cases hOk

/-- `s1DropPushList` preserves `HeapInvariant` whenever it succeeds. -/
theorem s1DropPushList_preserves_heapInvariant {H H' : Heap}
    {acc pushed : List Addr} {cs : List RtVal}
    (hInv : HeapInvariant H) (hOk : s1DropPushList H acc cs = .ok H' pushed) :
    HeapInvariant H' := by
  induction cs generalizing H acc with
  | nil =>
    simp only [s1DropPushList, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact hInv
  | cons c rest ih =>
    simp only [s1DropPushList] at hOk
    cases hstep : s1DropPushChild H c with
    | ok H1 pushed1 =>
      rw [hstep] at hOk
      exact ih (s1DropPushChild_preserves_heapInvariant hInv hstep) hOk
    | scalarFault v => rw [hstep] at hOk; cases hOk
    | danglingFault a => rw [hstep] at hOk; cases hOk

/-- Drop all `ptr_mask`-selected children of a single box `b`. -/
def s1DropBoxSlots (H : Heap) (b : HeapObj) : DropOutcome :=
  s1DropPushList H [] (boxMaskedChildren b)

/-- Under `BoxMaskInvariant H b`, `s1DropBoxSlots` NEVER triggers `.scalarFault`. -/
theorem s1DropBoxSlots_no_scalarFault {H : Heap} {b : HeapObj} (hbm : BoxMaskInvariant H b) :
    noScalarFault (s1DropBoxSlots H b) = true := by
  unfold s1DropBoxSlots
  exact (s1DropPushList_no_scalarFault (fun c hc => (boxMaskedChildren_all_valid hbm hc).1)).1

/-- Iterative Perceus `s1_rc_drop` worklist loop (bounded by `fuel`), returning both the
    `DropOutcome` and the trace of every child value ever passed to `s1_drop_push_child`. -/
def s1RcDropWorklist : Nat → Heap → List Addr → List RtVal → DropOutcome × List RtVal
  | 0, H, wl, trace => (.ok H wl, trace)
  | _, H, [], trace => (.ok H [], trace)
  | fuel + 1, H, a :: rest, trace =>
      match H[a]? with
      | none => (.danglingFault a, trace)
      | some obj =>
          match obj.kind with
          | .kStr => s1RcDropWorklist fuel H rest trace
          | .kBox _ =>
              let kids := boxMaskedChildren obj
              let trace' := trace ++ kids
              match s1DropBoxSlots H obj with
              | .ok H' pushed => s1RcDropWorklist fuel H' (pushed ++ rest) trace'
              | .scalarFault v => (.scalarFault v, trace')
              | .danglingFault da => (.danglingFault da, trace')

/-- Under `HeapInvariant H`, the iterative `s1_rc_drop` worklist loop:
    1. NEVER produces `.scalarFault`,
    2. NEVER passes a non-heap scalar to `s1_drop_push_child` (in `trace`),
    3. Preserves `HeapInvariant` and `HeapPreservesKinds` on `.ok`. -/
theorem s1RcDropWorklist_sound (fuel : Nat) (H : Heap) (wl : List Addr) (trace : List RtVal)
    (hInv : HeapInvariant H)
    (hTrace : ∀ v ∈ trace, isNonHeapScalar v = false) :
    let res := s1RcDropWorklist fuel H wl trace
    noScalarFault res.1 = true ∧
    (∀ v ∈ res.2, isNonHeapScalar v = false) ∧
    (∀ H' rem, res.1 = .ok H' rem → HeapInvariant H' ∧ HeapPreservesKinds H H') := by
  induction fuel generalizing H wl trace with
  | zero =>
    refine ⟨rfl, hTrace, ?_⟩
    intro H' _ hOk
    simp only [s1RcDropWorklist, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact ⟨hInv, heapPreservesKinds_refl H⟩
  | succ f ih =>
    cases wl with
    | nil =>
      refine ⟨rfl, hTrace, ?_⟩
      intro H' _ hOk
      simp only [s1RcDropWorklist, DropOutcome.ok.injEq] at hOk
      rw [← hOk.1]
      exact ⟨hInv, heapPreservesKinds_refl H⟩
    | cons a rest =>
      simp only [s1RcDropWorklist]
      cases hget : H[a]? with
      | none =>
        exact ⟨rfl, hTrace, by intro _ _ h; cases h⟩
      | some obj =>
        cases hk : obj.kind with
        | kStr =>
          simp only [hk]
          exact ih H rest trace hInv hTrace
        | kBox sid =>
          simp only [hk]
          have hbm : BoxMaskInvariant H obj := hInv a obj hget sid hk
          have hKidsNonScalar : ∀ v ∈ boxMaskedChildren obj, isNonHeapScalar v = false :=
            fun v hv => (boxMaskedChildren_all_valid hbm hv).2
          have hTrace' : ∀ v ∈ trace ++ boxMaskedChildren obj, isNonHeapScalar v = false := by
            intro v hv
            rcases List.mem_append.mp hv with h1 | h2
            · exact hTrace v h1
            · exact hKidsNonScalar v h2
          have hDropProps := s1DropPushList_no_scalarFault (H := H) (acc := [])
            (cs := boxMaskedChildren obj) (fun c hc => (boxMaskedChildren_all_valid hbm hc).1)
          cases hdrop : s1DropBoxSlots H obj with
          | ok H1 pushed =>
            have hInv1 : HeapInvariant H1 :=
              s1DropPushList_preserves_heapInvariant hInv hdrop
            have hMono1 : HeapPreservesKinds H H1 :=
              hDropProps.2 H1 pushed hdrop
            obtain ⟨hNoSf, hTr, hFinal⟩ := ih H1 (pushed ++ rest) (trace ++ boxMaskedChildren obj) hInv1 hTrace'
            refine ⟨hNoSf, hTr, ?_⟩
            intro H' rem hOk
            obtain ⟨hInv', hMono'⟩ := hFinal H' rem hOk
            exact ⟨hInv', heapPreservesKinds_trans hMono1 hMono'⟩
          | scalarFault v =>
            have hcontra := hDropProps.1
            unfold s1DropBoxSlots at hdrop
            rw [hdrop] at hcontra
            simp [noScalarFault] at hcontra
          | danglingFault da =>
            exact ⟨rfl, hTrace', by intro _ _ h; cases h⟩

/-- `s1RcDropWorklist` also preserves `HeapTyped` whenever it returns `.ok`. -/
theorem s1RcDropWorklist_preserves_heapTyped (fuel : Nat) (env : SchemaEnv)
    (H H' : Heap) (wl rem : List Addr) (trace : List RtVal)
    (hHT : HeapTyped env H)
    (hOk : (s1RcDropWorklist fuel H wl trace).1 = .ok H' rem) :
    HeapTyped env H' := by
  induction fuel generalizing H wl trace with
  | zero =>
    simp only [s1RcDropWorklist, DropOutcome.ok.injEq] at hOk
    rw [← hOk.1]
    exact hHT
  | succ f ih =>
    cases wl with
    | nil =>
      simp only [s1RcDropWorklist, DropOutcome.ok.injEq] at hOk
      rw [← hOk.1]
      exact hHT
    | cons a rest =>
      simp only [s1RcDropWorklist] at hOk
      cases hget : H[a]? with
      | none => simp [hget] at hOk
      | some obj =>
        simp only [hget] at hOk
        cases hk : obj.kind with
        | kStr =>
          simp only [hk] at hOk
          exact ih H rest trace hHT hOk
        | kBox sid =>
          simp only [hk] at hOk
          cases hdrop : s1DropBoxSlots H obj with
          | ok H1 pushed =>
            rw [hdrop] at hOk
            have hHT1 := s1DropPushList_preserves_heapTyped hHT hdrop
            exact ih H1 (pushed ++ rest) (trace ++ boxMaskedChildren obj) hHT1 hOk
          | scalarFault v => rw [hdrop] at hOk; cases hOk
          | danglingFault da => rw [hdrop] at hOk; cases hOk

/-! ============================================================================
    Part 5: Stage-1 IR Operational Semantics, Static Checker & End-to-End Soundness
    ============================================================================ -/

/-- Register identifier (SSA vreg index). -/
abbrev Reg := Nat

/-- Function identifier in the Stage-1 program table. -/
abbrev FnId := Nat

/-- Stage-1 IR instruction set covering scalar constants, RC-boxed struct allocation
    (`s1_box_alloc` + `IR_STORE_I64`), field load/store, direct function calls, and
    Perceus `s1_rc_drop`. -/
inductive Instr where
  | constInt  : Reg → Int → Instr
  | constF64  : Reg → Nat → Instr
  | constBool : Reg → Bool → Instr
  | constNull : Reg → ZedTy → Instr
  | copy      : Reg → Reg → Instr
  | boxAlloc  : Reg → Nat → List Reg → Instr
  | boxLoad   : Reg → Nat → Reg → Nat → Instr
  | boxStore  : Reg → Nat → Reg → Instr
  | call      : Reg → FnId → List Reg → Instr
  | rcDrop    : Reg → Instr
  deriving Repr, DecidableEq

/-- A Stage-1 function definition with typed parameters, return type, body, and return register. -/
structure FnDef where
  fnId   : FnId
  params : List ZedTy
  retTy  : ZedTy
  body   : List Instr
  retReg : Reg
  deriving Repr, DecidableEq

/-- Complete Stage-1 program: struct schemas + function table. -/
structure Program where
  schemas : SchemaEnv
  fns     : List FnDef
  deriving Repr, DecidableEq

/-- Association-list lookup for register environments. -/
def envLookup {α : Type} : List (Reg × α) → Reg → Option α
  | [], _ => none
  | (r', v) :: rest, r => if r == r' then some v else envLookup rest r

/-- Association-list update for register environments. -/
def envSet {α : Type} (env : List (Reg × α)) (r : Reg) (v : α) : List (Reg × α) :=
  (r, v) :: env

/-- Lookup in `envSet` at the same register returns the newly written value. -/
theorem envLookup_set_self {α : Type} (env : List (Reg × α)) (r : Reg) (v : α) :
    envLookup (envSet env r v) r = some v := by
  unfold envSet envLookup
  simp

/-- Lookup in `envSet` at a different register delegates to the prior environment. -/
theorem envLookup_set_ne {α : Type} (env : List (Reg × α)) {r r' : Reg} (hne : r' ≠ r) (v : α) :
    envLookup (envSet env r v) r' = envLookup env r' := by
  have hbeq : (r' == r) = false := beq_false_of_ne hne
  simp [envSet, envLookup, hbeq]

/-- Look up a function definition by `FnId`. -/
def lookupFn : List FnDef → FnId → Option FnDef
  | [], _ => none
  | f :: rest, fid => if f.fnId == fid then some f else lookupFn rest fid

/-- Bind formal parameter registers `idx, idx + 1, ...` to their types or values. -/
def bindParamsAux {α : Type} (idx : Nat) : List α → List (Reg × α)
  | [] => []
  | x :: rest => (idx, x) :: bindParamsAux (idx + 1) rest

/-- Bind formal parameter registers starting at `0`. -/
def bindParams {α : Type} (xs : List α) : List (Reg × α) :=
  bindParamsAux 0 xs

/-- Register type environment. -/
abbrev RegTyEnv := List (Reg × ZedTy)

/-- Register value environment. -/
abbrev RegValEnv := List (Reg × RtVal)

/-- Resolve a list of registers against an environment, succeeding iff all exist. -/
def lookupRegs {α : Type} (env : List (Reg × α)) : List Reg → Option (List α)
  | [] => some []
  | r :: rs =>
      match envLookup env r, lookupRegs env rs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-- Static typechecker for a single Stage-1 IR instruction under `CallGatePolicy`.
    Returns `some tyEnv'` on acceptance or `none` on rejection. -/
def checkInstrWith (pol : CallGatePolicy) (prog : Program) (isNested : Bool)
    (tyEnv : RegTyEnv) (ins : Instr) : Option RegTyEnv :=
  match ins with
  | .constInt dst _ => some (envSet tyEnv dst .tyInt)
  | .constF64 dst _ => some (envSet tyEnv dst .tyF64)
  | .constBool dst _ => some (envSet tyEnv dst .tyBool)
  | .constNull dst ty =>
      if isRcBoxed ty then some (envSet tyEnv dst ty) else none
  | .copy dst src =>
      match envLookup tyEnv src with
      | some ty => some (envSet tyEnv dst ty)
      | none => none
  | .boxAlloc dst sid fieldRegs =>
      match lookupSchema prog.schemas sid, lookupRegs tyEnv fieldRegs with
      | some sc, some argTys =>
          if sc.fields.length ≤ S1_BOX_MAX_WORDS &&
             argTys.length == sc.fields.length &&
             (!pol.checkBoxAllocFields || callArgsCompatWith pol argTys sc.fields) then
            some (envSet tyEnv dst (.tyStruct sid))
          else none
      | _, _ => none
  | .boxLoad dst sid boxReg slotIdx =>
      match envLookup tyEnv boxReg with
      | some (.tyStruct sid') =>
          if sid == sid' then
            match lookupSchema prog.schemas sid with
            | some sc =>
                match sc.fields[slotIdx]? with
                | some fty => some (envSet tyEnv dst fty)
                | none => none
            | none => none
          else none
      | _ => none
  | .boxStore boxReg slotIdx valReg =>
      match envLookup tyEnv boxReg, envLookup tyEnv valReg with
      | some (.tyStruct sid), some vty =>
          match lookupSchema prog.schemas sid with
          | some sc =>
              match sc.fields[slotIdx]? with
              | some fty =>
                  if !pol.checkBoxStoreField || callArgCompatWith pol vty fty then
                    some tyEnv
                  else none
              | none => none
          | none => none
      | _, _ => none
  | .call dst calleeId argRegs =>
      match lookupFn prog.fns calleeId, lookupRegs tyEnv argRegs with
      | some fn, some argTys =>
          if argTys.length == fn.params.length &&
             ((isNested && !pol.checkNestedCalls) || callArgsCompatWith pol argTys fn.params) then
            some (envSet tyEnv dst fn.retTy)
          else none
      | _, _ => none
  | .rcDrop reg =>
      match envLookup tyEnv reg with
      | some ty => if isRcBoxed ty then some tyEnv else none
      | none => none

/-- Static typechecker for a block of Stage-1 IR instructions. -/
def checkBlockWith (pol : CallGatePolicy) (prog : Program) (isNested : Bool)
    (tyEnv : RegTyEnv) : List Instr → Option RegTyEnv
  | [] => some tyEnv
  | ins :: rest =>
      match checkInstrWith pol prog isNested tyEnv ins with
      | some tyEnv' => checkBlockWith pol prog isNested tyEnv' rest
      | none => none

/-- Static typechecker for a single function definition (`entryId` identifies the top-level
    entry function; all other functions are considered nested callees for `checkNestedCalls`). -/
def checkFnWith (pol : CallGatePolicy) (prog : Program) (entryId : FnId) (fn : FnDef) : Bool :=
  let isNested := fn.fnId != entryId
  let initTyEnv := bindParams fn.params
  match checkBlockWith pol prog isNested initTyEnv fn.body with
  | none => false
  | some endTyEnv =>
      match envLookup endTyEnv fn.retReg with
      | some rty => callArgCompatWith pol rty fn.retTy
      | none => false

/-- Static typechecker for an entire Stage-1 program under `pol`. -/
def checkProgramWith (pol : CallGatePolicy) (prog : Program) (entryId : FnId) : Bool :=
  prog.fns.all (checkFnWith pol prog entryId)

/-- Production strict program checker (`strictGatePolicy`). -/
def checkProgram (prog : Program) (entryId : FnId) : Bool :=
  checkProgramWith strictGatePolicy prog entryId

/-- Any function returned by `lookupFn` is a member of the function list. -/
theorem lookupFn_mem {fns : List FnDef} {fid : FnId} {fn : FnDef}
    (hLook : lookupFn fns fid = some fn) : fn ∈ fns := by
  induction fns with
  | nil => simp [lookupFn] at hLook
  | cons f rest ih =>
    simp only [lookupFn] at hLook
    split at hLook
    · injection hLook with hf
      subst hf
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem f (ih hLook)

/-- If `checkProgram prog entryId = true`, then every function looked up in `prog.fns` passes
    `checkFnWith strictGatePolicy prog entryId`. -/
theorem checkProgram_lookupFn {prog : Program} {entryId fid : FnId} {fn : FnDef}
    (hProg : checkProgram prog entryId = true) (hLook : lookupFn prog.fns fid = some fn) :
    checkFnWith strictGatePolicy prog entryId fn = true :=
  (List.all_eq_true.mp hProg) fn (lookupFn_mem hLook)

/-- Instrumented execution state tracking:
    - `heap`: live Perceus heap
    - `regs`: current frame's register file
    - `maskedStores`: every runtime value ever stored into any `ptr_mask`-set slot of `s1_box_alloc`
    - `dropChildren`: every runtime value ever passed to `s1_drop_push_child`
    - `scalarFaulted`: `true` iff `s1_drop_push_child` ever received a non-heap scalar! -/
structure ExecState where
  heap          : Heap
  regs          : RegValEnv
  maskedStores  : List RtVal
  dropChildren  : List RtVal
  scalarFaulted : Bool
  deriving Repr, DecidableEq

/-- Collect values from `vals` at indices where `Nat.testBit mask k = true`. -/
def selectMaskedValsAux (mask : Nat) (idx : Nat) : List RtVal → List RtVal
  | [] => []
  | v :: rest =>
      let tail := selectMaskedValsAux mask (idx + 1) rest
      if Nat.testBit mask idx then v :: tail else tail

/-- Values stored into `ptr_mask`-set slots during `s1BoxAllocInit`. -/
def selectMaskedVals (mask : Nat) (vals : List RtVal) : List RtVal :=
  selectMaskedValsAux mask 0 vals

/-- Every value in `selectMaskedValsAux mask idx vals` comes from some index `k` with bit `k` set. -/
theorem mem_selectMaskedValsAux {mask idx : Nat} {vals : List RtVal} {v : RtVal}
    (hmem : v ∈ selectMaskedValsAux mask idx vals) :
    ∃ j, j < vals.length ∧ Nat.testBit mask (idx + j) = true ∧ vals[j]? = some v := by
  induction vals generalizing idx with
  | nil => simp [selectMaskedValsAux] at hmem
  | cons x rest ih =>
    simp only [selectMaskedValsAux] at hmem
    split at hmem
    · rename_i hbit
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using hbit, rfl⟩
      · obtain ⟨j, hjlt, hjbit, hjget⟩ := ih htail
        refine ⟨j + 1, Nat.succ_lt_succ hjlt, ?_, hjget⟩
        have hadd : idx + (j + 1) = (idx + 1) + j := by omega
        rw [hadd]
        exact hjbit
    · obtain ⟨j, hjlt, hjbit, hjget⟩ := ih hmem
      refine ⟨j + 1, Nat.succ_lt_succ hjlt, ?_, hjget⟩
      have hadd : idx + (j + 1) = (idx + 1) + j := by omega
      rw [hadd]
      exact hjbit

/-- Fuel-bounded operational semantics of Stage-1 IR instructions (structurally recursive on `fuel`).
    Uses `s1BoxAllocInit`, `boxStoreSlot`, `s1DropPushChild`, and `s1RcDropWorklist`,
    recording every `ptr_mask`-slot write and every `s1_drop_push_child` argument. -/
def evalInstr (fuel : Nat) (prog : Program) (st : ExecState) (ins : Instr) : ExecState :=
  match ins with
  | .constInt dst n => { st with regs := envSet st.regs dst (.vInt n) }
  | .constF64 dst bits => { st with regs := envSet st.regs dst (.vF64 bits) }
  | .constBool dst b => { st with regs := envSet st.regs dst (.vBool b) }
  | .constNull dst _ => { st with regs := envSet st.regs dst .vNull }
  | .copy dst src =>
      match envLookup st.regs src with
      | some v => { st with regs := envSet st.regs dst v }
      | none => st
  | .boxAlloc dst sid fieldRegs =>
      match lookupSchema prog.schemas sid, lookupRegs st.regs fieldRegs with
      | some sc, some fieldVals =>
          let mask := structPtrMask sc.fields
          let (H', addr) := s1BoxAllocInit st.heap sid mask fieldVals
          let mStores := selectMaskedVals mask fieldVals
          { st with
            heap         := H'
            regs         := envSet st.regs dst (.vHeapPtr addr)
            maskedStores := st.maskedStores ++ mStores }
      | _, _ => st
  | .boxLoad dst sid boxReg slotIdx =>
      match envLookup st.regs boxReg with
      | some (.vHeapPtr addr) =>
          match st.heap[addr]? with
          | some obj =>
              let v := obj.slots.getD slotIdx .vNull
              { st with regs := envSet st.regs dst v }
          | none => st
      | some .vNull =>
          match lookupSchema prog.schemas sid with
          | some sc =>
              match sc.fields[slotIdx]? with
              | some fty => { st with regs := envSet st.regs dst (defaultValForTy fty) }
              | none => st
          | none => st
      | _ => st
  | .boxStore boxReg slotIdx valReg =>
      match envLookup st.regs boxReg, envLookup st.regs valReg with
      | some (.vHeapPtr addr), some v =>
          match st.heap[addr]? with
          | some obj =>
              let H' := boxStoreSlot st.heap addr slotIdx v
              let mStores := if Nat.testBit obj.ptrMask slotIdx then [v] else []
              { st with
                heap         := H'
                maskedStores := st.maskedStores ++ mStores }
          | none => st
      | _, _ => st
  | .call dst calleeId argRegs =>
      match lookupFn prog.fns calleeId, lookupRegs st.regs argRegs with
      | some fn, some argVals =>
          match fuel with
          | 0 => { st with regs := envSet st.regs dst (defaultValForTy fn.retTy) }
          | f + 1 =>
              let initSt : ExecState := {
                heap          := st.heap
                regs          := bindParams argVals
                maskedStores  := st.maskedStores
                dropChildren  := st.dropChildren
                scalarFaulted := st.scalarFaulted
              }
              let endSt := fn.body.foldl (evalInstr f prog) initSt
              let retVal := (envLookup endSt.regs fn.retReg).getD (defaultValForTy fn.retTy)
              { endSt with regs := envSet st.regs dst retVal }
      | _, _ => st
  | .rcDrop reg =>
      match envLookup st.regs reg with
      | none => st
      | some v =>
          let dropTr := st.dropChildren ++ [v]
          match s1DropPushChild st.heap v with
          | .ok H1 pushed =>
              let (dropRes, wlTrace) := s1RcDropWorklist (fuel + 1) H1 pushed dropTr
              match dropRes with
              | .ok H2 _ =>
                  { st with heap := H2, dropChildren := wlTrace }
              | .scalarFault _ =>
                  { st with dropChildren := wlTrace, scalarFaulted := true }
              | .danglingFault _ =>
                  { st with heap := H1, dropChildren := wlTrace }
          | .scalarFault _ =>
              { st with dropChildren := dropTr, scalarFaulted := true }
          | .danglingFault _ =>
              { st with dropChildren := dropTr }

/-- Execute a block of Stage-1 IR instructions sequentially. -/
def evalBlock (fuel : Nat) (prog : Program) (st : ExecState) (body : List Instr) : ExecState :=
  body.foldl (evalInstr fuel prog) st

/-- Execute a single function call starting from `callerSt` with concrete `argVals`. -/
def evalCall (fuel : Nat) (prog : Program) (callerSt : ExecState) (fn : FnDef)
    (argVals : List RtVal) : ExecState × RtVal :=
  let initSt : ExecState := {
    heap          := callerSt.heap
    regs          := bindParams argVals
    maskedStores  := callerSt.maskedStores
    dropChildren  := callerSt.dropChildren
    scalarFaulted := callerSt.scalarFaulted
  }
  let endSt := evalBlock fuel prog initSt fn.body
  let retVal := (envLookup endSt.regs fn.retReg).getD (defaultValForTy fn.retTy)
  (endSt, retVal)

/-- Top-level program entry execution from an initial heap and argument list. -/
def runProgram (fuel : Nat) (prog : Program) (entryId : FnId) (initHeap : Heap)
    (entryArgs : List RtVal) : Option (ExecState × RtVal) :=
  match lookupFn prog.fns entryId with
  | none => none
  | some fn =>
      let initSt : ExecState := {
        heap          := initHeap
        regs          := []
        maskedStores  := []
        dropChildren  := []
        scalarFaulted := false
      }
      some (evalCall fuel prog initSt fn entryArgs)

/-- Register-environment typing invariant: every register statically typed in `tyEnv`
    exists in `regs` and holds a runtime value matching its static type in `H`. -/
def RegEnvTyped (H : Heap) (regs : RegValEnv) (tyEnv : RegTyEnv) : Prop :=
  ∀ r ty, envLookup tyEnv r = some ty →
    ∃ v, envLookup regs r = some v ∧ valMatchesTy H v ty

/-- `RegEnvTyped` is monotonic under `HeapPreservesKinds`. -/
theorem regEnvTyped_mono {H H' : Heap} {regs : RegValEnv} {tyEnv : RegTyEnv}
    (hMono : HeapPreservesKinds H H') (hRT : RegEnvTyped H regs tyEnv) :
    RegEnvTyped H' regs tyEnv := by
  intro r ty hlook
  obtain ⟨v, hrv, hmt⟩ := hRT r ty hlook
  exact ⟨v, hrv, valMatchesTy_mono hMono hmt⟩

/-- `RegEnvTyped` is preserved by `envSet` with a well-typed value. -/
theorem regEnvTyped_set {H : Heap} {regs : RegValEnv} {tyEnv : RegTyEnv}
    (hRT : RegEnvTyped H regs tyEnv) (r : Reg) {v : RtVal} {ty : ZedTy}
    (hmt : valMatchesTy H v ty) :
    RegEnvTyped H (envSet regs r v) (envSet tyEnv r ty) := by
  intro r' ty' hlook
  by_cases heq : r' = r
  · subst heq
    rw [envLookup_set_self] at hlook
    injection hlook with hty
    subst hty
    exact ⟨v, envLookup_set_self regs r' v, hmt⟩
  · rw [envLookup_set_ne tyEnv heq] at hlook
    obtain ⟨v', hrv', hmt'⟩ := hRT r' ty' hlook
    exact ⟨v', by rw [envLookup_set_ne regs heq]; exact hrv', hmt'⟩

/-- Looking up a list of statically typed registers in a `RegEnvTyped` environment always
    succeeds and returns pairwise well-typed runtime values. -/
theorem lookupRegs_typed {H : Heap} {regs : RegValEnv} {tyEnv : RegTyEnv}
    (hRT : RegEnvTyped H regs tyEnv) :
    ∀ {rs : List Reg} {tys : List ZedTy},
      lookupRegs tyEnv rs = some tys →
      ∃ vs, lookupRegs regs rs = some vs ∧
        vs.length = tys.length ∧
        ∀ k ty, tys[k]? = some ty → valMatchesTy H (vs.getD k .vNull) ty
  | [], tys, h => by
    simp only [lookupRegs, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, by intro k ty hk; simp at hk⟩
  | r :: rs, tys, h => by
    simp only [lookupRegs] at h
    cases hty : envLookup tyEnv r with
    | none => simp [hty] at h
    | some ty =>
      cases htys : lookupRegs tyEnv rs with
      | none => simp [hty, htys] at h
      | some restTys =>
        simp only [hty, htys, Option.some.injEq] at h
        subst h
        obtain ⟨v, hrv, hvmt⟩ := hRT r ty hty
        obtain ⟨vs, hrvs, hlen, hrest⟩ := lookupRegs_typed hRT htys
        refine ⟨v :: vs, by simp [lookupRegs, hrv, hrvs], by simp [hlen], ?_⟩
        intro k tyk hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          simpa [List.getD] using hvmt
        | succ m =>
          simp only [List.getElem?_cons_succ] at hk
          simpa [List.getD] using hrest m tyk hk

/-- Binding pairwise well-typed arguments to formal parameters produces a `RegEnvTyped` frame. -/
theorem bindParamsAux_typed {H : Heap} (idx : Nat) :
    ∀ {vals : List RtVal} {tys : List ZedTy},
      vals.length = tys.length →
      (∀ k ty, tys[k]? = some ty → valMatchesTy H (vals.getD k .vNull) ty) →
      RegEnvTyped H (bindParamsAux idx vals) (bindParamsAux idx tys)
  | [], [], _, _ => by
    intro r ty hlook
    simp [bindParamsAux, envLookup] at hlook
  | v :: vs, ty :: tys, hlen, hall => by
    intro r tyr hlook
    simp only [bindParamsAux, envLookup] at hlook ⊢
    split at hlook
    · rename_i heq
      injection hlook with hty
      subst hty
      simp only [heq, ↓reduceIte]
      exact ⟨v, rfl, by simpa [List.getD] using hall 0 ty rfl⟩
    · rename_i hne
      simp only [hne]
      have hlen' : vs.length = tys.length := by simpa using hlen
      have hall' : ∀ k ty', tys[k]? = some ty' → valMatchesTy H (vs.getD k .vNull) ty' := by
        intro k ty' hk
        simpa [List.getD] using hall (k + 1) ty' hk
      exact bindParamsAux_typed (idx + 1) hlen' hall' r tyr hlook
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Top-level `bindParams` typing lemma. -/
theorem bindParams_typed {H : Heap} {vals : List RtVal} {tys : List ZedTy}
    (hlen : vals.length = tys.length)
    (hall : ∀ k ty, tys[k]? = some ty → valMatchesTy H (vals.getD k .vNull) ty) :
    RegEnvTyped H (bindParams vals) (bindParams tys) :=
  bindParamsAux_typed 0 hlen hall

/-- Global execution safety invariant maintained across every instruction, block, and call:
    1. `HeapTyped prog.schemas st.heap` (which implies `HeapInvariant st.heap`)
    2. `RegEnvTyped st.heap st.regs tyEnv`
    3. Every value ever stored into a `s1_box_alloc` `ptr_mask`-set slot is non-scalar
    4. Every value ever passed to `s1_drop_push_child` is non-scalar
    5. `st.scalarFaulted = false`. -/
def StateSafe (prog : Program) (st : ExecState) (tyEnv : RegTyEnv) : Prop :=
  HeapTyped prog.schemas st.heap ∧
  RegEnvTyped st.heap st.regs tyEnv ∧
  (∀ v ∈ st.maskedStores, isNonHeapScalar v = false) ∧
  (∀ v ∈ st.dropChildren, isNonHeapScalar v = false) ∧
  st.scalarFaulted = false

/-- Single-step soundness lemma for `evalInstr` at any `fuel`, parameterized by the
    inductive hypothesis for nested calls at `fuel - 1`. -/
theorem evalInstr_sound_step (fuel : Nat) (prog : Program) (entryId : FnId)
    (hProg : checkProgram prog entryId = true)
    (hCallIH : ∀ (f : Nat), fuel = f + 1 →
      ∀ (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (body : List Instr),
        StateSafe prog st tyEnv →
        checkBlockWith strictGatePolicy prog isNested tyEnv body = some tyEnv' →
        let st' := evalBlock f prog st body
        StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap)
    (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (ins : Instr)
    (hSafe : StateSafe prog st tyEnv)
    (hChk : checkInstrWith strictGatePolicy prog isNested tyEnv ins = some tyEnv') :
    let st' := evalInstr fuel prog st ins
    StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap := by
  obtain ⟨hHT, hRT, hMS, hDC, hSF⟩ := hSafe
  cases ins with
  | constInt dst n =>
    simp only [checkInstrWith, Option.some.injEq] at hChk
    subst hChk
    simp only [evalInstr]
    refine ⟨⟨hHT, regEnvTyped_set hRT dst ⟨n, rfl⟩, hMS, hDC, hSF⟩,
            heapPreservesKinds_refl _⟩
  | constF64 dst bits =>
    simp only [checkInstrWith, Option.some.injEq] at hChk
    subst hChk
    simp only [evalInstr]
    refine ⟨⟨hHT, regEnvTyped_set hRT dst ⟨bits, rfl⟩, hMS, hDC, hSF⟩,
            heapPreservesKinds_refl _⟩
  | constBool dst b =>
    simp only [checkInstrWith, Option.some.injEq] at hChk
    subst hChk
    simp only [evalInstr]
    refine ⟨⟨hHT, regEnvTyped_set hRT dst ⟨b, rfl⟩, hMS, hDC, hSF⟩,
            heapPreservesKinds_refl _⟩
  | constNull dst ty =>
    simp only [checkInstrWith] at hChk
    split at hChk
    · rename_i hrc
      injection hChk with htye
      subst htye
      have hNullTy : valMatchesTy st.heap .vNull ty := by
        cases ty <;> simp [isRcBoxed, valMatchesTy] at hrc ⊢
      simp only [evalInstr]
      refine ⟨⟨hHT, regEnvTyped_set hRT dst hNullTy, hMS, hDC, hSF⟩,
              heapPreservesKinds_refl _⟩
    · cases hChk
  | copy dst src =>
    simp only [checkInstrWith] at hChk
    cases hlook : envLookup tyEnv src with
    | none => simp [hlook] at hChk
    | some ty =>
      simp only [hlook, Option.some.injEq] at hChk
      subst hChk
      obtain ⟨v, hrv, hvmt⟩ := hRT src ty hlook
      simp only [evalInstr, hrv]
      refine ⟨⟨hHT, regEnvTyped_set hRT dst hvmt, hMS, hDC, hSF⟩,
              heapPreservesKinds_refl _⟩
  | boxAlloc dst sid fieldRegs =>
    simp only [checkInstrWith] at hChk
    cases hsc : lookupSchema prog.schemas sid with
    | none => simp [hsc] at hChk
    | some sc =>
      cases hregs : lookupRegs tyEnv fieldRegs with
      | none => simp [hsc, hregs] at hChk
      | some argTys =>
        simp only [hsc, hregs] at hChk
        split at hChk
        · rename_i hcond
          injection hChk with htye
          subst htye
          simp only [strictGatePolicy, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨hmax, _⟩, hcompat⟩ := hcond
          have hEqTys : argTys = sc.fields := (callArgsCompat_iff_eq argTys sc.fields).mp hcompat
          subst hEqTys
          obtain ⟨vals, hvalRegs, hvalLen, hvalFields⟩ := lookupRegs_typed hRT hregs
          simp only [evalInstr, hsc, hvalRegs]
          have hHT' := s1BoxAllocInit_preserves_heapTyped hHT hsc hmax hvalLen hvalFields
          have hMono := s1BoxAllocInit_preserves_kinds st.heap sid (structPtrMask sc.fields) vals
          have hAddrGet : (s1BoxAllocInit st.heap sid (structPtrMask sc.fields) vals).1[st.heap.length]? =
              some { rc := 1, nwords := vals.length, ptrMask := structPtrMask sc.fields,
                     slots := vals, kind := .kBox sid } := by
            simp [s1BoxAllocInit]
          have hNewVal : valMatchesTy (s1BoxAllocInit st.heap sid (structPtrMask sc.fields) vals).1
              (.vHeapPtr st.heap.length) (.tyStruct sid) := by
            right
            exact ⟨st.heap.length, _, rfl, hAddrGet, rfl⟩
          have hRT' := regEnvTyped_set (regEnvTyped_mono hMono hRT) dst hNewVal
          have hMS' : ∀ v ∈ st.maskedStores ++ selectMaskedVals (structPtrMask sc.fields) vals,
              isNonHeapScalar v = false := by
            intro v hv
            rcases List.mem_append.mp hv with h1 | h2
            · exact hMS v h1
            · obtain ⟨j, _, hbit, hjget⟩ := mem_selectMaskedValsAux h2
              simp only [Nat.zero_add] at hbit
              obtain ⟨_, ty, hfty, hrc⟩ := (structPtrMask_testBit sc.fields j).mp hbit
              have hgetD : vals.getD j .vNull = v := by simp [List.getD, hjget]
              have hmt := hvalFields j ty hfty
              rw [hgetD] at hmt
              exact valMatchesTy_rcBoxed_not_scalar hrc hmt
          exact ⟨⟨hHT', hRT', hMS', hDC, hSF⟩, hMono⟩
        · cases hChk
  | boxLoad dst sid boxReg slotIdx =>
    simp only [checkInstrWith] at hChk
    cases hbox : envLookup tyEnv boxReg with
    | none => simp [hbox] at hChk
    | some bty =>
      cases bty with
      | tyStruct sid' =>
        simp only [hbox] at hChk
        split at hChk
        · rename_i hsidEq
          simp only [beq_iff_eq] at hsidEq
          subst hsidEq
          cases hsc : lookupSchema prog.schemas sid with
          | none => simp [hsc] at hChk
          | some sc =>
            simp only [hsc] at hChk
            cases hfty : sc.fields[slotIdx]? with
            | none => simp [hfty] at hChk
            | some fty =>
              simp only [hfty, Option.some.injEq] at hChk
              subst hChk
              obtain ⟨bv, hbv, hbm⟩ := hRT boxReg (.tyStruct sid) hbox
              simp only [evalInstr, hbv]
              rcases hbm with rfl | ⟨a, obj, rfl, hget, hk⟩
              · simp only [hsc, hfty]
                exact ⟨⟨hHT, regEnvTyped_set hRT dst (valMatchesTy_defaultValForTy st.heap fty),
                        hMS, hDC, hSF⟩, heapPreservesKinds_refl _⟩
              · simp only [hget]
                obtain ⟨sc', hsc', _, _, _, _, hslots⟩ := hHT a obj sid hget hk
                rw [hsc] at hsc'
                injection hsc' with hscEq
                subst hscEq
                have hvmt := hslots slotIdx fty hfty
                exact ⟨⟨hHT, regEnvTyped_set hRT dst hvmt, hMS, hDC, hSF⟩,
                        heapPreservesKinds_refl _⟩
        · cases hChk
      | _ => simp [hbox] at hChk
  | boxStore boxReg slotIdx valReg =>
    simp only [checkInstrWith] at hChk
    cases hbox : envLookup tyEnv boxReg with
    | none => simp [hbox] at hChk
    | some bty =>
      cases bty with
      | tyStruct sid =>
        cases hvty : envLookup tyEnv valReg with
        | none => simp [hbox, hvty] at hChk
        | some vty =>
          simp only [hbox, hvty] at hChk
          cases hsc : lookupSchema prog.schemas sid with
          | none => simp [hsc] at hChk
          | some sc =>
            simp only [hsc] at hChk
            cases hfty : sc.fields[slotIdx]? with
            | none => simp [hfty] at hChk
            | some fty =>
              simp only [hfty] at hChk
              split at hChk
              · rename_i hcond
                injection hChk with htye
                subst htye
                simp only [strictGatePolicy, Bool.not_true, Bool.false_or] at hcond
                have hvEq : vty = fty := (callArgCompat_iff_eq vty fty).mp hcond
                subst hvEq
                obtain ⟨bv, hbv, hbm⟩ := hRT boxReg (.tyStruct sid) hbox
                obtain ⟨vv, hvv, hvm⟩ := hRT valReg vty hvty
                simp only [evalInstr, hbv, hvv]
                rcases hbm with rfl | ⟨a, obj, rfl, hget, hk⟩
                · exact ⟨⟨hHT, hRT, hMS, hDC, hSF⟩, heapPreservesKinds_refl _⟩
                · simp only [hget]
                  have hMono := boxStoreSlot_preserves_kinds st.heap a slotIdx vv
                  obtain ⟨sc', hsc', hnw, hslen, hmax, hmask, hslots⟩ := hHT a obj sid hget hk
                  rw [hsc] at hsc'
                  injection hsc' with hscEq
                  subst hscEq
                  have hHT' : HeapTyped prog.schemas (boxStoreSlot st.heap a slotIdx vv) := by
                    intro idx o sid' hidx hko
                    unfold boxStoreSlot at hidx
                    rw [hget] at hidx
                    by_cases heq : idx = a
                    · subst heq
                      have hlt : idx < st.heap.length := (List.getElem?_eq_some_iff.mp hget).1
                      rw [List.getElem?_set_self hlt] at hidx
                      injection hidx with ho
                      subst ho
                      rw [hk] at hko
                      injection hko with hsid'
                      subst hsid'
                      refine ⟨sc, hsc, hnw, by simp [hslen], hmax, hmask, ?_⟩
                      intro k tyk htk
                      by_cases hks : k = slotIdx
                      · subst hks
                        rw [hfty] at htk
                        injection htk with htyEq
                        subst htyEq
                        have hklt : k < obj.slots.length := by
                          rw [hslen, hnw]
                          exact (List.getElem?_eq_some_iff.mp hfty).1
                        have hgetD : (obj.slots.set k vv).getD k .vNull = vv := by
                          simp [List.getD, List.getElem?_set_self hklt]
                        rw [hgetD]
                        exact valMatchesTy_mono hMono hvm
                      · have hgetD : (obj.slots.set slotIdx vv).getD k .vNull = obj.slots.getD k .vNull := by
                          simp [List.getD, List.getElem?_set_ne (Ne.symm hks)]
                        rw [hgetD]
                        exact valMatchesTy_mono hMono (hslots k tyk htk)
                    · rw [List.getElem?_set_ne (Ne.symm heq)] at hidx
                      obtain ⟨sc2, hsc2, hnw2, hslen2, hmax2, hmask2, hslots2⟩ := hHT idx o sid' hidx hko
                      refine ⟨sc2, hsc2, hnw2, hslen2, hmax2, hmask2, ?_⟩
                      intro k tyk htk
                      exact valMatchesTy_mono hMono (hslots2 k tyk htk)
                  have hMS' : ∀ v ∈ st.maskedStores ++ (if Nat.testBit obj.ptrMask slotIdx then [vv] else []),
                      isNonHeapScalar v = false := by
                    intro v hv
                    rcases List.mem_append.mp hv with h1 | h2
                    · exact hMS v h1
                    · split at h2
                      · rename_i hbit
                        simp only [List.mem_singleton] at h2
                        subst h2
                        obtain ⟨ty', hfty', hrc'⟩ := hmask slotIdx hbit
                        rw [hfty] at hfty'
                        injection hfty' with htyEq
                        subst htyEq
                        exact valMatchesTy_rcBoxed_not_scalar hrc' hvm
                      · simp at h2
                  exact ⟨⟨hHT', regEnvTyped_mono hMono hRT, hMS', hDC, hSF⟩, hMono⟩
              · cases hChk
      | _ => simp [hbox] at hChk
  | call dst calleeId argRegs =>
    simp only [checkInstrWith] at hChk
    cases hfn : lookupFn prog.fns calleeId with
    | none => simp [hfn] at hChk
    | some fn =>
      cases hregs : lookupRegs tyEnv argRegs with
      | none => simp [hfn, hregs] at hChk
      | some argTys =>
        simp only [hfn, hregs] at hChk
        split at hChk
        · rename_i hcond
          injection hChk with htye
          subst htye
          simp only [strictGatePolicy, Bool.not_true, Bool.and_false, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨_, hcompat⟩ := hcond
          have hEqTys : argTys = fn.params := (callArgsCompat_iff_eq argTys fn.params).mp hcompat
          subst hEqTys
          obtain ⟨argVals, hvalRegs, hvalLen, hvalFields⟩ := lookupRegs_typed hRT hregs
          cases fuel with
          | zero =>
            simp only [evalInstr, hfn, hvalRegs]
            exact ⟨⟨hHT, regEnvTyped_set hRT dst (valMatchesTy_defaultValForTy st.heap fn.retTy),
                    hMS, hDC, hSF⟩, heapPreservesKinds_refl _⟩
          | succ f =>
            simp only [evalInstr, hfn, hvalRegs]
            have hFnChk := checkProgram_lookupFn hProg hfn
            unfold checkFnWith at hFnChk
            cases hBlk : checkBlockWith strictGatePolicy prog (fn.fnId != entryId)
                (bindParams fn.params) fn.body with
            | none => simp [hBlk] at hFnChk
            | some endTyEnv =>
              simp only [hBlk] at hFnChk
              cases hRet : envLookup endTyEnv fn.retReg with
              | none => simp [hRet] at hFnChk
              | some rty =>
                simp only [hRet] at hFnChk
                have hRetEq : rty = fn.retTy := (callArgCompat_iff_eq rty fn.retTy).mp hFnChk
                subst hRetEq
                let initSt : ExecState := {
                  heap          := st.heap
                  regs          := bindParams argVals
                  maskedStores  := st.maskedStores
                  dropChildren  := st.dropChildren
                  scalarFaulted := st.scalarFaulted
                }
                have hInitSafe : StateSafe prog initSt (bindParams fn.params) :=
                  ⟨hHT, bindParams_typed hvalLen hvalFields, hMS, hDC, hSF⟩
                obtain ⟨hEndSafe, hEndMono⟩ :=
                  hCallIH f rfl (fn.fnId != entryId) initSt (bindParams fn.params) endTyEnv fn.body
                    hInitSafe hBlk
                obtain ⟨hHT', hRT', hMS', hDC', hSF'⟩ := hEndSafe
                obtain ⟨rv, hrv, hrmt⟩ := hRT' fn.retReg fn.retTy hRet
                have hFoldEq : fn.body.foldl (evalInstr f prog) initSt = evalBlock f prog initSt fn.body := rfl
                rw [hFoldEq, hrv]
                simp only [Option.getD_some]
                exact ⟨⟨hHT', regEnvTyped_set (regEnvTyped_mono hEndMono hRT) dst hrmt,
                        hMS', hDC', hSF'⟩, hEndMono⟩
        · cases hChk
  | rcDrop reg =>
    simp only [checkInstrWith] at hChk
    cases hlook : envLookup tyEnv reg with
    | none => simp [hlook] at hChk
    | some ty =>
      simp only [hlook] at hChk
      split at hChk
      · rename_i hrc
        injection hChk with htye
        subst htye
        obtain ⟨v, hrv, hvmt⟩ := hRT reg ty hlook
        have hValid := valMatchesTy_rcBoxed_isValidRcSlotVal hrc hvmt
        have hNonSc := isValidRcSlotVal_not_scalar hValid
        have hNoSf1 := s1DropPushChild_no_scalarFault_of_valid hValid
        have hDC1 : ∀ x ∈ st.dropChildren ++ [v], isNonHeapScalar x = false := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hDC x h1
          · simp only [List.mem_singleton] at h2
            subst h2
            exact hNonSc
        simp only [evalInstr, hrv]
        cases hstep : s1DropPushChild st.heap v with
        | ok H1 pushed =>
          have hHT1 := s1DropPushChild_preserves_heapTyped hHT hstep
          have hMono1 := s1DropPushChild_preserves_kinds hstep
          have hInv1 := heapTyped_implies_heapInvariant hHT1
          have hWl := s1RcDropWorklist_sound (fuel + 1) H1 pushed (st.dropChildren ++ [v]) hInv1 hDC1
          cases hres : s1RcDropWorklist (fuel + 1) H1 pushed (st.dropChildren ++ [v]) with
          | mk dr wlTr =>
            rw [hres] at hWl
            obtain ⟨hNoSf2, hTr2, hFinal2⟩ := hWl
            dsimp only
            rw [hres]
            cases dr with
            | ok H2 rem =>
              have hHT2 := s1RcDropWorklist_preserves_heapTyped (fuel + 1) prog.schemas H1 H2 pushed rem
                (st.dropChildren ++ [v]) hHT1 (by simp [hres])
              obtain ⟨_, hMono2⟩ := hFinal2 H2 rem rfl
              have hMono := heapPreservesKinds_trans hMono1 hMono2
              exact ⟨⟨hHT2, regEnvTyped_mono hMono hRT, hMS, hTr2, hSF⟩, hMono⟩
            | scalarFault bad =>
              simp [noScalarFault] at hNoSf2
            | danglingFault da =>
              exact ⟨⟨hHT1, regEnvTyped_mono hMono1 hRT, hMS, hTr2, hSF⟩, hMono1⟩
        | scalarFault bad =>
          rw [hstep] at hNoSf1
          simp [noScalarFault] at hNoSf1
        | danglingFault da =>
          exact ⟨⟨hHT, hRT, hMS, hDC1, hSF⟩, heapPreservesKinds_refl _⟩
      · cases hChk

/-- Block-level soundness derived from instruction-level soundness at the same `fuel`. -/
theorem evalBlock_sound_of_instr (fuel : Nat) (prog : Program)
    (hInstr : ∀ (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (ins : Instr),
      StateSafe prog st tyEnv →
      checkInstrWith strictGatePolicy prog isNested tyEnv ins = some tyEnv' →
      let st' := evalInstr fuel prog st ins
      StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap)
    (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (body : List Instr)
    (hSafe : StateSafe prog st tyEnv)
    (hBlk : checkBlockWith strictGatePolicy prog isNested tyEnv body = some tyEnv') :
    let st' := evalBlock fuel prog st body
    StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap := by
  induction body generalizing st tyEnv with
  | nil =>
    simp only [checkBlockWith, Option.some.injEq] at hBlk
    subst hBlk
    exact ⟨hSafe, heapPreservesKinds_refl _⟩
  | cons ins rest ih =>
    simp only [checkBlockWith] at hBlk
    cases h1 : checkInstrWith strictGatePolicy prog isNested tyEnv ins with
    | none => simp [h1] at hBlk
    | some tyEnv1 =>
      simp only [h1] at hBlk
      obtain ⟨hSafe1, hMono1⟩ := hInstr isNested st tyEnv tyEnv1 ins hSafe h1
      obtain ⟨hSafe2, hMono2⟩ := ih (evalInstr fuel prog st ins) tyEnv1 hSafe1 hBlk
      exact ⟨hSafe2, heapPreservesKinds_trans hMono1 hMono2⟩

/-- End-to-end preservation theorem for arbitrary call depth `fuel`. -/
theorem eval_sound_by_fuel (fuel : Nat) (prog : Program) (entryId : FnId)
    (hProg : checkProgram prog entryId = true) :
    (∀ (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (ins : Instr),
      StateSafe prog st tyEnv →
      checkInstrWith strictGatePolicy prog isNested tyEnv ins = some tyEnv' →
      let st' := evalInstr fuel prog st ins
      StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap) ∧
    (∀ (isNested : Bool) (st : ExecState) (tyEnv tyEnv' : RegTyEnv) (body : List Instr),
      StateSafe prog st tyEnv →
      checkBlockWith strictGatePolicy prog isNested tyEnv body = some tyEnv' →
      let st' := evalBlock fuel prog st body
      StateSafe prog st' tyEnv' ∧ HeapPreservesKinds st.heap st'.heap) := by
  induction fuel with
  | zero =>
    have hI := evalInstr_sound_step 0 prog entryId hProg (by intro _ h; cases h)
    exact ⟨hI, evalBlock_sound_of_instr 0 prog hI⟩
  | succ f ih =>
    have hI := evalInstr_sound_step (f + 1) prog entryId hProg (by
      intro f' heq
      injection heq with hf
      subst hf
      exact ih.2)
    exact ⟨hI, evalBlock_sound_of_instr (f + 1) prog hI⟩

/-- MASTER SOUNDNESS THEOREM:
    If a Stage-1 program `prog` passes the static call-argument compatibility gate
    (`checkProgram prog entryId = true`), starts from a well-typed heap (`HeapTyped`),
    and receives well-typed entry arguments matching the entry function's parameter types,
    then for ALL fuel bounds `fuel`:
    1. Every value ever stored into ANY `s1_box_alloc` `ptr_mask`-set slot (`endSt.maskedStores`)
       is NOT a primitive scalar (`int`/`f64`/`bool`/`unit`).
    2. Every value ever passed to `s1_drop_push_child` (`endSt.dropChildren`)
       is NOT a primitive scalar (`int`/`f64`/`bool`/`unit`).
    3. `s1_drop_push_child` NEVER suffers a non-heap scalar fault (`endSt.scalarFaulted = false`).
    4. The final heap satisfies `HeapTyped prog.schemas endSt.heap` and `HeapInvariant endSt.heap`
       (every `ptr_mask`-set slot of every box in the final heap holds a valid RC slot value).
    5. The returned value satisfies `valMatchesTy endSt.heap retVal fn.retTy`. -/
theorem call_arg_gate_prevents_scalar_in_ptr_mask_and_drop
    (fuel : Nat) (prog : Program) (entryId : FnId) (fn : FnDef)
    (initHeap : Heap) (entryArgs : List RtVal)
    (hProg : checkProgram prog entryId = true)
    (hEntry : lookupFn prog.fns entryId = some fn)
    (hHeap : HeapTyped prog.schemas initHeap)
    (hArgLen : entryArgs.length = fn.params.length)
    (hArgTys : ∀ k ty, fn.params[k]? = some ty → valMatchesTy initHeap (entryArgs.getD k .vNull) ty) :
    ∃ endSt retVal,
      runProgram fuel prog entryId initHeap entryArgs = some (endSt, retVal) ∧
      (∀ v ∈ endSt.maskedStores, isNonHeapScalar v = false) ∧
      (∀ v ∈ endSt.dropChildren, isNonHeapScalar v = false) ∧
      endSt.scalarFaulted = false ∧
      HeapTyped prog.schemas endSt.heap ∧
      HeapInvariant endSt.heap ∧
      valMatchesTy endSt.heap retVal fn.retTy := by
  have hFnChk := checkProgram_lookupFn hProg hEntry
  unfold checkFnWith at hFnChk
  cases hBlk : checkBlockWith strictGatePolicy prog (fn.fnId != entryId)
      (bindParams fn.params) fn.body with
  | none => simp [hBlk] at hFnChk
  | some endTyEnv =>
    simp only [hBlk] at hFnChk
    cases hRet : envLookup endTyEnv fn.retReg with
    | none => simp [hRet] at hFnChk
    | some rty =>
      simp only [hRet] at hFnChk
      have hRetEq : rty = fn.retTy := (callArgCompat_iff_eq rty fn.retTy).mp hFnChk
      subst hRetEq
      let initSt : ExecState := {
        heap          := initHeap
        regs          := bindParams entryArgs
        maskedStores  := []
        dropChildren  := []
        scalarFaulted := false
      }
      have hInitSafe : StateSafe prog initSt (bindParams fn.params) :=
        ⟨hHeap, bindParams_typed hArgLen hArgTys,
         (by intro _ h; cases h), (by intro _ h; cases h), rfl⟩
      obtain ⟨hEndSafe, _⟩ :=
        (eval_sound_by_fuel fuel prog entryId hProg).2 (fn.fnId != entryId)
          initSt (bindParams fn.params) endTyEnv fn.body hInitSafe hBlk
      obtain ⟨hHT', hRT', hMS', hDC', hSF'⟩ := hEndSafe
      obtain ⟨rv, hrv, hrmt⟩ := hRT' fn.retReg fn.retTy hRet
      refine ⟨evalBlock fuel prog initSt fn.body, rv, ?_, hMS', hDC', hSF', hHT',
              heapTyped_implies_heapInvariant hHT', hrmt⟩
      simp only [runProgram, hEntry, evalCall]
      change some (evalBlock fuel prog initSt fn.body,
        (envLookup (evalBlock fuel prog initSt fn.body).regs fn.retReg).getD (defaultValForTy fn.retTy)) =
        some (evalBlock fuel prog initSt fn.body, rv)
      rw [hrv]
      rfl

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexamples (`¬ ...`)
    ============================================================================
    Each theorem below drops ONE specific precondition of the soundness theorem
    and proves via `by decide` that a concrete program:
      (a) is REJECTED by the strict gate (`checkProgram = false`),
      (b) is ACCEPTED when that single precondition is dropped, and
      (c) when executed, leaks a primitive scalar (`int`, `f64`, or `bool`) into a
          `s1_box_alloc` `ptr_mask`-set slot AND triggers `scalarFaulted = true`
          in `s1_drop_push_child`! -/

/-- Decidable check that `runProgram` succeeded, leaked scalar `v` into both
    `maskedStores` (`s1_box_alloc` `ptr_mask`) and `dropChildren` (`s1_drop_push_child`),
    and triggered `scalarFaulted = true`. -/
def witnessedScalarLeak (res : Option (ExecState × RtVal)) (v : RtVal) : Bool :=
  match res with
  | some (st, _) =>
      st.maskedStores.contains v && st.dropChildren.contains v && st.scalarFaulted
  | none => false

/-- Decidable check that `runProgram` succeeded cleanly with expected return value,
    zero scalar faults, zero scalars in `maskedStores` or `dropChildren`, and exact traces. -/
def witnessedCleanRun (res : Option (ExecState × RtVal)) (expRet : RtVal)
    (expMasked expDrop : List RtVal) : Bool :=
  match res with
  | some (st, retVal) =>
      (retVal == expRet) &&
      (!st.scalarFaulted) &&
      st.maskedStores.all (fun v => !isNonHeapScalar v) &&
      st.dropChildren.all (fun v => !isNonHeapScalar v) &&
      (st.maskedStores == expMasked) &&
      (st.dropChildren == expDrop)
  | none => false

/-- Shared schemas for negative-control counterexamples:
    - Struct 0 (`Inner`): `[tyInt]` (1 scalar word, `ptr_mask = 0`)
    - Struct 1 (`Wrapper`): `[tyStruct 0]` (1 RC-boxed struct word, `ptr_mask = 1`) -/
def ncSchemas : SchemaEnv := [
  { sid := 0, fields := [.tyInt] },
  { sid := 1, fields := [.tyStruct 0] }
]

/-- Shared callee `fn 1 (p : Struct 0) -> int`:
    allocates `Wrapper(p)` via `s1_box_alloc(1, ptr_mask = 1)` (storing `p` into
    `ptr_mask` bit 0) and then drops the wrapper via `s1_rc_drop`, which invokes
    `s1_drop_push_child(p)`! -/
def ncCalleeBoxAndDrop : FnDef := {
  fnId   := 1
  params := [.tyStruct 0]
  retTy  := .tyInt
  body   := [
    .boxAlloc 1 1 [0],   -- r1 = s1_box_alloc(1, ptr_mask = 1); slots[0] = r0 (param p)
    .rcDrop 1,           -- s1_rc_drop(r1) -> s1_drop_push_child(slots[0])
    .constInt 2 0
  ]
  retReg := 2
}

/-- Negative Control 1 (Dropping `rejectIntForStruct`):
    Passing `42 : int` to `fn 1 (p : Struct 0)` is rejected by `strictGatePolicy`,
    accepted when `rejectIntForStruct := false`, stores `.vInt 42` into a `ptr_mask = 1`
    slot of `s1_box_alloc`, and triggers `scalarFaulted = true` in `s1_drop_push_child`! -/
theorem neg_ctrl_drop_int_gate_breaks_soundness :
    let weakPol : CallGatePolicy := { strictGatePolicy with rejectIntForStruct := false }
    let caller : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constInt 0 42,
        .call 1 1 [0]
      ]
      retReg := 1
    }
    let prog : Program := { schemas := ncSchemas, fns := [caller, ncCalleeBoxAndDrop] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vInt 42) = true := by
  decide

/-- Negative Control 2 (Dropping `rejectF64ForStruct`):
    Passing IEEE-754 `1.0` (`0x3ff0000000000000 : f64`) to `fn 1 (p : Struct 0)` is
    rejected by `strictGatePolicy`, accepted when `rejectF64ForStruct := false`,
    stores `.vF64 0x3ff0000000000000` into a `ptr_mask = 1` slot of `s1_box_alloc`,
    and triggers `scalarFaulted = true` in `s1_drop_push_child`! -/
theorem neg_ctrl_drop_f64_gate_breaks_soundness :
    let f64OneBits : Nat := 0x3ff0000000000000
    let weakPol : CallGatePolicy := { strictGatePolicy with rejectF64ForStruct := false }
    let caller : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constF64 0 f64OneBits,
        .call 1 1 [0]
      ]
      retReg := 1
    }
    let prog : Program := { schemas := ncSchemas, fns := [caller, ncCalleeBoxAndDrop] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vF64 f64OneBits) = true := by
  decide

/-- Negative Control 3 (Dropping `rejectBoolForStruct`):
    Passing `true : bool` to `fn 1 (p : Struct 0)` is rejected by `strictGatePolicy`,
    accepted when `rejectBoolForStruct := false`, stores `.vBool true` into a `ptr_mask = 1`
    slot of `s1_box_alloc`, and triggers `scalarFaulted = true` in `s1_drop_push_child`! -/
theorem neg_ctrl_drop_bool_gate_breaks_soundness :
    let weakPol : CallGatePolicy := { strictGatePolicy with rejectBoolForStruct := false }
    let caller : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constBool 0 true,
        .call 1 1 [0]
      ]
      retReg := 1
    }
    let prog : Program := { schemas := ncSchemas, fns := [caller, ncCalleeBoxAndDrop] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vBool true) = true := by
  decide

/-- Negative Control 4 (Dropping `checkNestedCalls`):
    Even when top-level entry calls are strictly checked, skipping the call-argument
    compatibility gate on nested callee-to-callee calls (`fn 0 -> fn 2 -> fn 1`) leaks
    `.vInt 7` into `fn 1`'s `s1_box_alloc` `ptr_mask` slot and faults `s1_drop_push_child`! -/
theorem neg_ctrl_drop_nested_call_gate_breaks_soundness :
    let weakPol : CallGatePolicy := { strictGatePolicy with checkNestedCalls := false }
    let entry : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constInt 0 7,
        .call 1 2 [0]    -- valid call: `int` -> `int`
      ]
      retReg := 1
    }
    let middle : FnDef := {
      fnId   := 2
      params := [.tyInt]
      retTy  := .tyInt
      body   := [
        .call 1 1 [0]    -- INVALID nested call: `int` -> `Struct 0`!
      ]
      retReg := 1
    }
    let prog : Program := { schemas := ncSchemas, fns := [entry, middle, ncCalleeBoxAndDrop] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vInt 7) = true := by
  decide

/-- Negative Control 5 (Dropping `checkBoxStoreField`):
    Skipping the compatibility gate on `boxStore` (`IR_STORE_I64` into a `ptr_mask`-set
    field) allows overwriting a valid `Wrapper` RC slot with `.vInt 99`, which then faults
    `s1_drop_push_child` on `rcDrop`! -/
theorem neg_ctrl_drop_boxStore_gate_breaks_soundness :
    let weakPol : CallGatePolicy := { strictGatePolicy with checkBoxStoreField := false }
    let entry : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constNull 0 (.tyStruct 0),
        .boxAlloc 1 1 [0],     -- valid Wrapper(null) with ptr_mask = 1
        .constInt 2 99,
        .boxStore 1 0 2,       -- INVALID store: `int` into `Struct 0` slot!
        .rcDrop 1,
        .constInt 3 0
      ]
      retReg := 3
    }
    let prog : Program := { schemas := ncSchemas, fns := [entry] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vInt 99) = true := by
  decide

/-- Negative Control 6 (Dropping `checkBoxAllocFields`):
    Skipping field compatibility at `s1_box_alloc` construction allows storing `.vBool false`
    directly into `Wrapper`'s `ptr_mask = 1` slot and faults `s1_drop_push_child` on `rcDrop`! -/
theorem neg_ctrl_drop_boxAlloc_field_gate_breaks_soundness :
    let weakPol : CallGatePolicy := { strictGatePolicy with checkBoxAllocFields := false }
    let entry : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constBool 0 false,
        .boxAlloc 1 1 [0],     -- INVALID field: `bool` in `Struct 0` slot!
        .rcDrop 1,
        .constInt 2 0
      ]
      retReg := 2
    }
    let prog : Program := { schemas := ncSchemas, fns := [entry] }
    checkProgram prog 0 = false ∧
    checkProgramWith weakPol prog 0 = true ∧
    witnessedScalarLeak (runProgram 4 prog 0 [] []) (.vBool false) = true := by
  decide

/-- Negative Control 7 (Violating `structPtrMask` precision — overwide `ptr_mask`):
    Setting bit 0 in `ptr_mask` for a box whose slot 0 holds `.vInt 13` immediately causes
    `s1DropBoxSlots` / `s1_drop_push_child` to return `.scalarFault (.vInt 13)`! -/
theorem neg_ctrl_overwide_ptr_mask_breaks_soundness :
    let badBox : HeapObj := {
      rc      := 1
      nwords  := 1
      ptrMask := 1            -- BUG: bit 0 set for a scalar `int` slot!
      slots   := [.vInt 13]
      kind    := .kBox 0
    }
    let H : Heap := [badBox]
    s1DropBoxSlots H badBox = .scalarFault (.vInt 13) ∧
    noScalarFault (s1DropBoxSlots H badBox) = false := by
  decide

/-- Negative Control 8 (Violating entry-point argument typing precondition):
    Even when a program passes `checkProgram`, supplying an untyped primitive scalar
    `.vInt 5` at the FFI/entry boundary for a `.tyStruct 0` parameter leaks `.vInt 5`
    into `s1_box_alloc`'s `ptr_mask` slot and triggers `scalarFaulted = true`! -/
theorem neg_ctrl_untyped_entry_arg_breaks_soundness :
    let prog : Program := { schemas := ncSchemas, fns := [ncCalleeBoxAndDrop] }
    checkProgram prog 1 = true ∧
    witnessedScalarLeak (runProgram 4 prog 1 [] [.vInt 5]) (.vInt 5) = true := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Positive Witness 1: Mixed scalar + RC-boxed struct (`[tyInt, tyF64, tyBool, tyStruct 0]`)
    computes exact `structPtrMask = 0b1000 = 8` (bit 3 only; scalar bits 0, 1, 2 are 0),
    and `upgradeMask` only sets bits for `.rcPtr` writes. -/
theorem witness_mixed_struct_ptr_mask_and_upgrade :
    let mixedFields : List ZedTy := [.tyInt, .tyF64, .tyBool, .tyStruct 0]
    structPtrMask mixedFields = 8 ∧
    Nat.testBit (structPtrMask mixedFields) 0 = false ∧
    Nat.testBit (structPtrMask mixedFields) 1 = false ∧
    Nat.testBit (structPtrMask mixedFields) 2 = false ∧
    Nat.testBit (structPtrMask mixedFields) 3 = true ∧
    upgradeMask 0 [(0, .nonRc), (1, .nonRc), (2, .nonRc), (3, .rcPtr)] = 8 := by
  decide

/-- Positive Witness 2: End-to-end well-typed multi-function program allocating a mixed
    struct with `s1_box_alloc`, passing an RC-boxed struct through a nested call,
    mutating its RC field via `boxStore`, and running `s1_rc_drop` executes cleanly with
    ZERO scalar faults and ZERO scalars in `maskedStores` or `dropChildren`. -/
theorem witness_well_typed_program_safe_end_to_end :
    let schemas : SchemaEnv := [
      { sid := 0, fields := [.tyInt, .tyBool] },
      { sid := 1, fields := [.tyInt, .tyF64, .tyStruct 0] }
    ]
    let helper : FnDef := {
      fnId   := 1
      params := [.tyStruct 0]
      retTy  := .tyStruct 1
      body   := [
        .constInt 1 100,
        .constF64 2 0x4000000000000000,
        .boxAlloc 3 1 [1, 2, 0]        -- ptr_mask = 4 (bit 2 = param r0 : Struct 0)
      ]
      retReg := 3
    }
    let entry : FnDef := {
      fnId   := 0
      params := []
      retTy  := .tyInt
      body   := [
        .constInt 0 42,
        .constBool 1 true,
        .boxAlloc 2 0 [0, 1],          -- r2 : Struct 0 (ptr_mask = 0)
        .call 3 1 [2],                 -- r3 : Struct 1 (valid Struct 0 -> Struct 0 call!)
        .boxLoad 4 1 3 0,              -- r4 : int (loads 100)
        .rcDrop 3                      -- drops r3 -> drops r2 cleanly!
      ]
      retReg := 4
    }
    let prog : Program := { schemas := schemas, fns := [entry, helper] }
    checkProgram prog 0 = true ∧
    witnessedCleanRun (runProgram 6 prog 0 [] []) (.vInt 100)
      [.vHeapPtr 0] [.vHeapPtr 1, .vHeapPtr 0] = true := by
  decide

end ZedVerify.CallArgStructScalarSound
