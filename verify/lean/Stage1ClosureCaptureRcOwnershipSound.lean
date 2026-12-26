/-
  Wave 57c — Stage1 Closure Environment Capture, Escape & Perceus RC Balance Soundness
  (`w57c_lean_closure_rc`).
  Mirrors `zed/selfhost/stage1_driver/lower_closure.zed` (`lift_clo`, `s1_box_pair`),
  `rc_lower.zed` (`emit_alloc_words_rc`), `rc_meta.zed` (`s1_types_rc_flags`), and
  `rc_pass.zed` / `rc_pass_emit.zed` (Perceus borrow-on-call vs final closure-env drop).
  Standalone zero-trust Lean 4.36 proof (pure core + `Init`, zero external imports,
  checked with `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1ClosureCaptureRcOwnershipSound

/-! === PART 1: CAPTURE VALUES, PACKED ENVIRONMENT SLOTS & RC FLAGS === -/

abbrev ObjId := Nat
abbrev CodePtr := Nat

/-- Captured value in a Stage1 closure environment: unboxed scalar word or RC-managed object. -/
inductive CapVal where
  | scalar (v : Int)
  | rcObj (oid : ObjId)
  deriving Repr, BEq, DecidableEq

/-- Mirrors `s1_types_rc_flags`: distinguishes RC-managed slots from scalar words. -/
def CapVal.isRc : CapVal → Bool
  | .scalar _ => false
  | .rcObj _ => true

/-- Packed closure environment slot carrying the boxed value and its RC metadata flag. -/
structure CapSlot where
  val : CapVal
  rcFlag : Bool
  deriving Repr, BEq, DecidableEq

/-- Metadata soundness: the RC bitmap bit matches the runtime value kind. -/
def SlotFlagSound (s : CapSlot) : Prop :=
  s.rcFlag = s.val.isRc

def packSlot (v : CapVal) : CapSlot :=
  { val := v, rcFlag := v.isRc }

def packEnv (vals : List CapVal) : List CapSlot :=
  vals.map packSlot

/-- Extracts all RC-managed object IDs owned by a packed closure environment
    (preserving multiplicity for aliased captures of the same object). -/
def envRcObjs : List CapSlot → List ObjId
  | [] => []
  | s :: rest =>
      match s.rcFlag, s.val with
      | true, .rcObj oid => oid :: envRcObjs rest
      | _, _ => envRcObjs rest

/-- Multiplicity of `oid` in a list of object IDs. -/
def countObj (oid : ObjId) : List ObjId → Nat
  | [] => 0
  | x :: xs => (if x = oid then 1 else 0) + countObj oid xs

/-- Closure environment representation (`nullEnv = true` mirrors the 0-capture null-env fast path). -/
structure ClosureEnv where
  codePtr : CodePtr
  slots : List CapSlot
  nullEnv : Bool
  deriving Repr, BEq, DecidableEq

def mkClosureEnv (cp : CodePtr) (vals : List CapVal) : ClosureEnv :=
  { codePtr := cp, slots := packEnv vals, nullEnv := vals.isEmpty }

/-! === PART 2: HEAP & PERCEUS REFERENCE-COUNTING STATE === -/

/-- Runtime RC state of a heap object (`rc = 0` = freed; `droppedCount` = destructor count). -/
structure HeapObj where
  rc : Nat
  droppedCount : Nat
  deriving Repr, BEq, DecidableEq

/-- Runtime RC state of a boxed closure object `(codePtr, envPtr)`. -/
structure ClosureObj where
  env : ClosureEnv
  rc : Nat
  droppedCount : Nat
  envDropsFired : Nat
  deriving Repr, BEq, DecidableEq

/-- Combined Perceus heap model for closure capture ownership verification. -/
structure RcHeap where
  objs : ObjId → HeapObj
  clo : ClosureObj
  callCount : Nat

def isLiveObj (h : RcHeap) (oid : ObjId) : Prop :=
  0 < (h.objs oid).rc

def isLiveClosure (h : RcHeap) : Prop :=
  0 < h.clo.rc

/-- Every RC object captured in the closure environment is strictly live. -/
def AllCapturesLive (h : RcHeap) : Prop :=
  ∀ oid : ObjId, 0 < countObj oid (envRcObjs h.clo.env.slots) → isLiveObj h oid

/-- Perceus `dup` on a single heap object. -/
def incObj (h : RcHeap) (oid : ObjId) : RcHeap :=
  { h with
    objs := fun x =>
      if x = oid then
        let o := h.objs x
        { o with rc := o.rc + 1 }
      else h.objs x }

/-- Perceus `drop` on a single heap object (`0` no-op, `1 → 0` fires drop once, `≥ 2` decrements). -/
def decObj (h : RcHeap) (oid : ObjId) : RcHeap :=
  { h with
    objs := fun x =>
      if x = oid then
        let o := h.objs x
        match o.rc with
        | 0 => o
        | 1 => { rc := 0, droppedCount := o.droppedCount + 1 }
        | k + 2 => { o with rc := k + 1 }
      else h.objs x }

def incObjList (h : RcHeap) : List ObjId → RcHeap
  | [] => h
  | oid :: rest => incObjList (incObj h oid) rest

def decObjList (h : RcHeap) : List ObjId → RcHeap
  | [] => h
  | oid :: rest => decObjList (decObj h oid) rest

/-! === PART 3: CLOSURE LIFECYCLE OPERATIONS === -/

/-- Allocates a closure with `rc = 1`, packs `vals`, and retains every captured RC object. -/
def allocClosure (baseObjs : ObjId → HeapObj) (cp : CodePtr) (vals : List CapVal) : RcHeap :=
  let env := mkClosureEnv cp vals
  let h0 : RcHeap :=
    { objs := baseObjs
    , clo := { env := env, rc := 1, droppedCount := 0, envDropsFired := 0 }
    , callCount := 0 }
  incObjList h0 (envRcObjs env.slots)

/-- Duplicates a closure handle (escape/return/aliasing) without touching captured objects' RCs. -/
def dupClosure (h : RcHeap) : RcHeap :=
  { h with clo := { h.clo with rc := h.clo.rc + 1 } }

def dupClosureN : Nat → RcHeap → RcHeap
  | 0, h => h
  | n + 1, h => dupClosureN n (dupClosure h)

/-- Invokes a live closure under Perceus borrowed-environment semantics. -/
def callClosureBorrow (h : RcHeap) : RcHeap :=
  if 0 < h.clo.rc then { h with callCount := h.callCount + 1 } else h

/-- Invokes a live closure whose body performs a balanced local `dup`/`drop` on a captured `oid`. -/
def callClosureBorrowWithLocalDup (h : RcHeap) (oid : ObjId) : RcHeap :=
  if 0 < h.clo.rc then
    let h2 := decObj (incObj h oid) oid
    { h2 with callCount := h2.callCount + 1 }
  else h

def callClosureBorrowN : Nat → RcHeap → RcHeap
  | 0, h => h
  | n + 1, h => callClosureBorrowN n (callClosureBorrow h)

/-- Drops one handle to the closure; fires environment drop pass iff `clo.rc` transitions `1 → 0`. -/
def dropClosure (h : RcHeap) : RcHeap :=
  match h.clo.rc with
  | 0 => h
  | 1 =>
      let h1 : RcHeap :=
        { h with
          clo :=
            { h.clo with
              rc := 0
              droppedCount := h.clo.droppedCount + 1
              envDropsFired := h.clo.envDropsFired + 1 } }
      decObjList h1 (envRcObjs h.clo.env.slots)
  | k + 2 =>
      { h with clo := { h.clo with rc := k + 1 } }

def dropClosureN : Nat → RcHeap → RcHeap
  | 0, h => h
  | n + 1, h => dropClosureN n (dropClosure h)

/-- Global Perceus RC conservation invariant: every object's RC equals its external
    owner count plus its multiplicity in the closure environment iff the closure is live. -/
def RcBalanced (extRc : ObjId → Nat) (h : RcHeap) : Prop :=
  ∀ oid : ObjId,
    (h.objs oid).rc =
      extRc oid + (if 0 < h.clo.rc then countObj oid (envRcObjs h.clo.env.slots) else 0)

/-! === PART 4: ENVIRONMENT PACKING & SLOT METADATA THEOREMS === -/

/-- Theorem 1: Packing any capture value produces a slot with a sound RC metadata flag. -/
theorem packSlot_flag_sound (v : CapVal) : SlotFlagSound (packSlot v) := rfl

/-- Theorem 2: Every slot in a packed environment satisfies `SlotFlagSound`. -/
theorem packEnv_all_flags_sound (vals : List CapVal) :
    ∀ s, s ∈ packEnv vals → SlotFlagSound s := by
  intro s hs
  unfold packEnv at hs
  induction vals with
  | nil => cases hs
  | cons v vs ih =>
      simp only [List.map, List.mem_cons] at hs
      rcases hs with rfl | hmem
      · exact packSlot_flag_sound v
      · exact ih hmem

/-- Theorem 3: Packing preserves capture arity. -/
theorem packEnv_length (vals : List CapVal) : (packEnv vals).length = vals.length := by
  simp [packEnv]

/-- Theorem 4: Zero-capture environments set `nullEnv = true` and capture no RC objects. -/
theorem mkClosureEnv_empty_is_null (cp : CodePtr) :
    (mkClosureEnv cp []).nullEnv = true ∧ envRcObjs (mkClosureEnv cp []).slots = [] := by
  simp [mkClosureEnv, packEnv, envRcObjs]

/-- Theorem 5: Prepending a scalar capture leaves `envRcObjs` unchanged. -/
theorem envRcObjs_cons_scalar (v : Int) (vals : List CapVal) :
    envRcObjs (packEnv (.scalar v :: vals)) = envRcObjs (packEnv vals) := rfl

/-- Theorem 6: Prepending an RC capture records its object ID in `envRcObjs`. -/
theorem envRcObjs_cons_rc (oid : ObjId) (vals : List CapVal) :
    envRcObjs (packEnv (.rcObj oid :: vals)) = oid :: envRcObjs (packEnv vals) := rfl

/-- Theorem 7: Packing a list of purely scalar values yields an empty RC-capture list. -/
theorem envRcObjs_all_scalars (vs : List Int) :
    envRcObjs (packEnv (vs.map CapVal.scalar)) = [] := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simpa [List.map, envRcObjs_cons_scalar] using ih

/-- Theorem 8: `countObj` distributes additively over list append. -/
theorem countObj_append (oid : ObjId) (xs ys : List ObjId) :
    countObj oid (xs ++ ys) = countObj oid xs + countObj oid ys := by
  induction xs with
  | nil => simp [countObj]
  | cons x rest ih => simp only [List.cons_append, countObj, ih]; omega

/-! === PART 5: SINGLE-OBJECT & BATCH PERCEUS RC LEMMAS === -/

/-- Theorem 9: `incObj` increments the target object's RC by 1 and frames all other objects. -/
theorem incObj_rc_eq (h : RcHeap) (oid x : ObjId) :
    ((incObj h oid).objs x).rc = (h.objs x).rc + (if oid = x then 1 else 0) := by
  unfold incObj
  by_cases hx : x = oid
  · subst hx; simp
  · have hne : oid ≠ x := fun heq => hx heq.symm
    simp [hx, hne]

/-- Theorem 10: `incObj` never modifies `droppedCount` for any object. -/
theorem incObj_droppedCount_eq (h : RcHeap) (oid x : ObjId) :
    ((incObj h oid).objs x).droppedCount = (h.objs x).droppedCount := by
  unfold incObj
  by_cases hx : x = oid <;> simp [hx]

/-- Theorem 11: `incObjList` preserves `clo` and `callCount` exactly. -/
theorem incObjList_preserves_meta (h : RcHeap) (oids : List ObjId) :
    (incObjList h oids).clo = h.clo ∧ (incObjList h oids).callCount = h.callCount := by
  induction oids generalizing h with
  | nil => exact ⟨rfl, rfl⟩
  | cons oid rest ih => exact ih (incObj h oid)

/-- Theorem 12: `incObjList` increases each object's RC by its exact multiplicity in `oids`. -/
theorem incObjList_rc (h : RcHeap) (oids : List ObjId) (x : ObjId) :
    ((incObjList h oids).objs x).rc = (h.objs x).rc + countObj x oids := by
  induction oids generalizing h with
  | nil => simp [incObjList, countObj]
  | cons oid rest ih =>
      simp only [incObjList, countObj]
      rw [ih (incObj h oid), incObj_rc_eq]
      omega

/-- Theorem 13: `incObjList` preserves `droppedCount` for every object. -/
theorem incObjList_droppedCount (h : RcHeap) (oids : List ObjId) (x : ObjId) :
    ((incObjList h oids).objs x).droppedCount = (h.objs x).droppedCount := by
  induction oids generalizing h with
  | nil => rfl
  | cons oid rest ih =>
      simp only [incObjList]
      rw [ih (incObj h oid), incObj_droppedCount_eq]

/-- Theorem 14: `decObj` frames every object `x ≠ oid`. -/
theorem decObj_frame (h : RcHeap) (oid x : ObjId) (hne : x ≠ oid) :
    (decObj h oid).objs x = h.objs x := by
  simp [decObj, hne]

/-- Theorem 15: `decObj` on a dead object (`rc = 0`) is a no-op (prevents double-drop). -/
theorem decObj_zero_noop (h : RcHeap) (oid : ObjId) (h0 : (h.objs oid).rc = 0) :
    (decObj h oid).objs oid = h.objs oid := by
  simp [decObj, h0]

/-- Theorem 16: `decObj` on an object with `rc = 1` sets `rc = 0` and fires drop once. -/
theorem decObj_one_drops_once (h : RcHeap) (oid : ObjId) (h1 : (h.objs oid).rc = 1) :
    ((decObj h oid).objs oid).rc = 0 ∧
      ((decObj h oid).objs oid).droppedCount = (h.objs oid).droppedCount + 1 := by
  simp [decObj, h1]

/-- Theorem 17: `decObj` on an object with `rc ≥ 2` decrements `rc` by 1 and does not drop. -/
theorem decObj_gt_one_preserves_live (h : RcHeap) (oid : ObjId) (hgt : 1 < (h.objs oid).rc) :
    ((decObj h oid).objs oid).rc = (h.objs oid).rc - 1 ∧
      ((decObj h oid).objs oid).droppedCount = (h.objs oid).droppedCount := by
  unfold decObj
  simp only [ite_true]
  cases hrc : (h.objs oid).rc with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ k => simp

/-- Theorem 18: Exact RC transition equation for `decObj` on any object `x`. -/
theorem decObj_rc_eq (h : RcHeap) (oid x : ObjId) :
    ((decObj h oid).objs x).rc = (h.objs x).rc - (if oid = x then 1 else 0) := by
  by_cases hx : x = oid
  · subst hx
    unfold decObj
    simp only [ite_true]
    cases hrc : (h.objs x).rc with
    | zero => exact hrc
    | succ m =>
        cases m with
        | zero => simp
        | succ k => simp
  · have hne : oid ≠ x := fun heq => hx heq.symm
    rw [decObj_frame h oid x hx]
    simp [hne]

/-- Theorem 19: `decObjList` preserves `clo` and `callCount` exactly. -/
theorem decObjList_preserves_meta (h : RcHeap) (oids : List ObjId) :
    (decObjList h oids).clo = h.clo ∧ (decObjList h oids).callCount = h.callCount := by
  induction oids generalizing h with
  | nil => exact ⟨rfl, rfl⟩
  | cons oid rest ih => exact ih (decObj h oid)

/-- Theorem 20: `decObjList` subtracts each object's multiplicity from its RC (clamped at 0). -/
theorem decObjList_rc (h : RcHeap) (oids : List ObjId) (x : ObjId) :
    ((decObjList h oids).objs x).rc = (h.objs x).rc - countObj x oids := by
  induction oids generalizing h with
  | nil => simp [decObjList, countObj]
  | cons oid rest ih =>
      simp only [decObjList, countObj]
      rw [ih (decObj h oid), decObj_rc_eq]
      omega

/-- Theorem 21: If an object's RC strictly exceeds its multiplicity in `oids`,
    `decObjList` leaves it live and never increments `droppedCount`. -/
theorem decObjList_droppedCount_when_above (h : RcHeap) (oids : List ObjId) (x : ObjId)
    (hgt : countObj x oids < (h.objs x).rc) :
    ((decObjList h oids).objs x).droppedCount = (h.objs x).droppedCount := by
  induction oids generalizing h with
  | nil => rfl
  | cons oid rest ih =>
      simp only [decObjList]
      simp only [countObj] at hgt
      by_cases hx : oid = x
      · subst hx
        simp only [ite_true] at hgt
        have hdec := decObj_gt_one_preserves_live h oid (by omega)
        have hgt' : countObj oid rest < ((decObj h oid).objs oid).rc := by omega
        rw [ih (decObj h oid) hgt', hdec.2]
      · simp only [hx, ite_false, Nat.zero_add] at hgt
        have hfr := decObj_frame h oid x (fun heq => hx heq.symm)
        have hgt' : countObj x rest < ((decObj h oid).objs x).rc := by rw [hfr]; exact hgt
        rw [ih (decObj h oid) hgt', hfr]

/-- Theorem 22: If an object's RC is 0, `decObjList` never increments `droppedCount`. -/
theorem decObjList_droppedCount_when_zero (h : RcHeap) (oids : List ObjId) (x : ObjId)
    (h0 : (h.objs x).rc = 0) :
    ((decObjList h oids).objs x).droppedCount = (h.objs x).droppedCount := by
  induction oids generalizing h with
  | nil => rfl
  | cons oid rest ih =>
      simp only [decObjList]
      by_cases hx : x = oid
      · subst hx
        have hnoop := decObj_zero_noop h x h0
        rw [ih (decObj h x) (by rw [hnoop]; exact h0), hnoop]
      · have hfr := decObj_frame h oid x hx
        rw [ih (decObj h oid) (by rw [hfr]; exact h0), hfr]

/-- Theorem 23 (Exact-Once Drop for Aliased Captures): If `x` appears `k ≥ 1` times in `oids`
    and `(h.objs x).rc = k`, `decObjList` drops `x` to `rc = 0` with `droppedCount + 1`. -/
theorem decObjList_droppedCount_exact_once (h : RcHeap) (oids : List ObjId) (x : ObjId)
    (hpos : 0 < countObj x oids) (heq : (h.objs x).rc = countObj x oids) :
    ((decObjList h oids).objs x).rc = 0 ∧
      ((decObjList h oids).objs x).droppedCount = (h.objs x).droppedCount + 1 := by
  refine ⟨by rw [decObjList_rc, heq, Nat.sub_self], ?_⟩
  induction oids generalizing h with
  | nil => simp [countObj] at hpos
  | cons oid rest ih =>
      simp only [decObjList]
      simp only [countObj] at hpos heq
      by_cases hx : oid = x
      · subst hx
        simp only [ite_true] at heq
        cases hrest : countObj oid rest with
        | zero =>
            have hdrop := decObj_one_drops_once h oid (by omega)
            rw [decObjList_droppedCount_when_zero (decObj h oid) rest oid hdrop.1, hdrop.2]
        | succ m =>
            have hdec := decObj_gt_one_preserves_live h oid (by omega)
            rw [ih (decObj h oid) (by omega) (by omega), hdec.2]
      · simp only [hx, ite_false, Nat.zero_add] at hpos heq
        have hfr := decObj_frame h oid x (fun hEq => hx hEq.symm)
        rw [ih (decObj h oid) hpos (by rw [hfr]; exact heq), hfr]

/-- Theorem 24 (Perceus Batch Balance Cancellation): `incObjList` then `decObjList`
    over the same list restores every object's exact RC. -/
theorem decObjList_incObjList_rc_cancel (h : RcHeap) (oids : List ObjId) (x : ObjId) :
    ((decObjList (incObjList h oids) oids).objs x).rc = (h.objs x).rc := by
  rw [decObjList_rc, incObjList_rc]; omega

/-- Theorem 25: `incObjList` then `decObjList` never drops an object that was already live. -/
theorem decObjList_incObjList_preserves_live_droppedCount (h : RcHeap) (oids : List ObjId)
    (x : ObjId) (hlive : isLiveObj h x) :
    ((decObjList (incObjList h oids) oids).objs x).droppedCount = (h.objs x).droppedCount := by
  have hgt : countObj x oids < ((incObjList h oids).objs x).rc := by
    rw [incObjList_rc]; unfold isLiveObj at hlive; omega
  rw [decObjList_droppedCount_when_above (incObjList h oids) oids x hgt, incObjList_droppedCount]

/-! === PART 6: CLOSURE ALLOCATION, ESCAPE, MULTI-CALL BORROW & FINAL DROP === -/

/-- Theorem 26: `allocClosure` creates a live closure (`rc = 1`, `droppedCount = 0`)
    and guarantees every captured RC object is strictly live. -/
theorem allocClosure_live_and_captures_live (baseObjs : ObjId → HeapObj) (cp : CodePtr)
    (vals : List CapVal) :
    let h := allocClosure baseObjs cp vals
    h.clo.rc = 1 ∧ h.clo.droppedCount = 0 ∧ h.clo.envDropsFired = 0 ∧ AllCapturesLive h := by
  dsimp only [allocClosure]
  let env := mkClosureEnv cp vals
  let h0 : RcHeap :=
    { objs := baseObjs
    , clo := { env := env, rc := 1, droppedCount := 0, envDropsFired := 0 }
    , callCount := 0 }
  have hmeta := incObjList_preserves_meta h0 (envRcObjs env.slots)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (incObjList h0 (envRcObjs env.slots)).clo.rc = 1; rw [hmeta.1]
  · change (incObjList h0 (envRcObjs env.slots)).clo.droppedCount = 0; rw [hmeta.1]
  · change (incObjList h0 (envRcObjs env.slots)).clo.envDropsFired = 0; rw [hmeta.1]
  · intro oid hpos
    unfold isLiveObj
    change 0 < countObj oid (envRcObjs (incObjList h0 (envRcObjs env.slots)).clo.env.slots) at hpos
    rw [hmeta.1] at hpos
    change 0 < countObj oid (envRcObjs env.slots) at hpos
    change 0 < ((incObjList h0 (envRcObjs env.slots)).objs oid).rc
    rw [incObjList_rc]
    change 0 < (baseObjs oid).rc + countObj oid (envRcObjs env.slots)
    omega

/-- Theorem 27: Allocating a scalar-only closure leaves every heap object untouched. -/
theorem allocClosure_scalar_only_preserves_heap (baseObjs : ObjId → HeapObj) (cp : CodePtr)
    (vs : List Int) (x : ObjId) :
    (allocClosure baseObjs cp (vs.map CapVal.scalar)).objs x = baseObjs x := by
  dsimp only [allocClosure, mkClosureEnv]
  rw [envRcObjs_all_scalars]
  rfl

/-- Theorem 28: `dupClosureN` adds `n` to `clo.rc` and preserves `env`, drop counts, and `objs`. -/
theorem dupClosureN_spec (n : Nat) (h : RcHeap) :
    (dupClosureN n h).clo.rc = h.clo.rc + n ∧
      (dupClosureN n h).clo.env = h.clo.env ∧
      (dupClosureN n h).clo.droppedCount = h.clo.droppedCount ∧
      (dupClosureN n h).clo.envDropsFired = h.clo.envDropsFired ∧
      (dupClosureN n h).objs = h.objs := by
  induction n generalizing h with
  | zero => simp [dupClosureN]
  | succ k ih =>
      simp only [dupClosureN]
      rcases ih (dupClosure h) with ⟨hrc, henv, hdrop, hed, hobjs⟩
      refine ⟨?_, henv, hdrop, hed, hobjs⟩
      rw [hrc]
      simp only [dupClosure]
      omega

/-- Theorem 29: A borrowed closure invocation preserves `clo`, `objs`, and `AllCapturesLive`. -/
theorem callClosureBorrow_preserves_liveness (h : RcHeap) (hlive : isLiveClosure h) :
    (callClosureBorrow h).clo = h.clo ∧
      (callClosureBorrow h).objs = h.objs ∧
      (callClosureBorrow h).callCount = h.callCount + 1 ∧
      (AllCapturesLive h → AllCapturesLive (callClosureBorrow h)) := by
  unfold isLiveClosure at hlive
  refine ⟨by simp [callClosureBorrow, hlive], by simp [callClosureBorrow, hlive],
          by simp [callClosureBorrow, hlive], ?_⟩
  intro hcaps oid hpos
  simp only [callClosureBorrow, hlive, ite_true] at hpos ⊢
  exact hcaps oid hpos

/-- Theorem 30: A borrowed invocation with a balanced local `dup`/`drop` on a captured `oid`
    has zero net RC delta and never drops `oid` if `oid` is live. -/
theorem callClosureBorrowWithLocalDup_balanced (h : RcHeap) (oid : ObjId)
    (hclo : isLiveClosure h) (hobj : isLiveObj h oid) :
    ∀ x : ObjId,
      ((callClosureBorrowWithLocalDup h oid).objs x).rc = (h.objs x).rc ∧
        ((callClosureBorrowWithLocalDup h oid).objs x).droppedCount = (h.objs x).droppedCount := by
  intro x
  unfold isLiveClosure at hclo; unfold isLiveObj at hobj
  simp only [callClosureBorrowWithLocalDup, hclo, ite_true]
  by_cases hx : x = oid
  · subst hx
    have hinc_rc : ((incObj h x).objs x).rc = (h.objs x).rc + 1 := by rw [incObj_rc_eq]; simp
    have hdec := decObj_gt_one_preserves_live (incObj h x) x (by omega)
    exact ⟨by rw [hdec.1, hinc_rc]; omega, by rw [hdec.2, incObj_droppedCount_eq]⟩
  · rw [decObj_frame (incObj h oid) oid x hx]
    have hne : oid ≠ x := fun heq => hx heq.symm
    exact ⟨by rw [incObj_rc_eq]; simp [hne], incObj_droppedCount_eq h oid x⟩

/-- Theorem 31 (Multi-Call Liveness): Across ANY number `n` of borrowed invocations,
    a live closure and every captured RC object remain live with untouched RCs. -/
theorem callClosureBorrowN_preserves_all_captures (n : Nat) (h : RcHeap)
    (hclo : isLiveClosure h) (hcaps : AllCapturesLive h) :
    (callClosureBorrowN n h).clo = h.clo ∧
      (callClosureBorrowN n h).objs = h.objs ∧
      (callClosureBorrowN n h).callCount = h.callCount + n ∧
      isLiveClosure (callClosureBorrowN n h) ∧
      AllCapturesLive (callClosureBorrowN n h) := by
  induction n generalizing h with
  | zero => exact ⟨rfl, rfl, by simp [callClosureBorrowN], hclo, hcaps⟩
  | succ k ih =>
      simp only [callClosureBorrowN]
      have hstep := callClosureBorrow_preserves_liveness h hclo
      have hclo1 : isLiveClosure (callClosureBorrow h) := by
        unfold isLiveClosure; rw [hstep.1]; exact hclo
      rcases ih (callClosureBorrow h) hclo1 (hstep.2.2.2 hcaps) with ⟨hcl, hob, hcc, hclL, hcpL⟩
      exact ⟨by rw [hcl, hstep.1], by rw [hob, hstep.2.1],
             by rw [hcc, hstep.2.2.1]; omega, hclL, hcpL⟩

/-- Theorem 32 (Non-Final Closure Drop): When `clo.rc ≥ 2`, `dropClosure` decrements
    `clo.rc` by 1 and leaves the environment and every captured RC object untouched. -/
theorem dropClosure_nonfinal_preserves_captures (h : RcHeap) (hgt : 1 < h.clo.rc) :
    (dropClosure h).clo.rc = h.clo.rc - 1 ∧
      (dropClosure h).clo.env = h.clo.env ∧
      (dropClosure h).clo.droppedCount = h.clo.droppedCount ∧
      (dropClosure h).clo.envDropsFired = h.clo.envDropsFired ∧
      (dropClosure h).objs = h.objs := by
  unfold dropClosure
  cases hrc : h.clo.rc with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ k => simp

/-- Theorem 33 (Iterated Non-Final Drops): Dropping `k` extra handles when `clo.rc = k + 1`
    leaves `clo.rc = 1` and preserves all captured objects untouched. -/
theorem dropClosureN_nonfinal_preserves_captures (k : Nat) (h : RcHeap)
    (hrc : h.clo.rc = k + 1) :
    (dropClosureN k h).clo.rc = 1 ∧
      (dropClosureN k h).clo.env = h.clo.env ∧
      (dropClosureN k h).clo.droppedCount = h.clo.droppedCount ∧
      (dropClosureN k h).clo.envDropsFired = h.clo.envDropsFired ∧
      (dropClosureN k h).objs = h.objs := by
  induction k generalizing h with
  | zero => exact ⟨hrc, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
      simp only [dropClosureN]
      have h1 := dropClosure_nonfinal_preserves_captures h (by omega)
      rcases ih (dropClosure h) (by omega) with ⟨hrc', henv', hdc', hed', hob'⟩
      exact ⟨hrc', by rw [henv', h1.2.1], by rw [hdc', h1.2.2.1],
             by rw [hed', h1.2.2.2.1], by rw [hob', h1.2.2.2.2]⟩

/-- Theorem 34 (Final Closure Drop): When `clo.rc = 1`, `dropClosure` sets `clo.rc = 0`,
    increments `clo.droppedCount` and `envDropsFired` by 1, and releases every captured RC slot. -/
theorem dropClosure_final_fires_env_drop_once (h : RcHeap) (h1 : h.clo.rc = 1) :
    (dropClosure h).clo.rc = 0 ∧
      (dropClosure h).clo.droppedCount = h.clo.droppedCount + 1 ∧
      (dropClosure h).clo.envDropsFired = h.clo.envDropsFired + 1 ∧
      (∀ x : ObjId,
        ((dropClosure h).objs x).rc =
          (h.objs x).rc - countObj x (envRcObjs h.clo.env.slots)) := by
  unfold dropClosure
  rw [h1]
  dsimp only
  let h1s : RcHeap :=
    { h with
      clo :=
        { h.clo with
          rc := 0
          droppedCount := h.clo.droppedCount + 1
          envDropsFired := h.clo.envDropsFired + 1 } }
  have hmeta := decObjList_preserves_meta h1s (envRcObjs h.clo.env.slots)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (decObjList h1s (envRcObjs h.clo.env.slots)).clo.rc = 0; rw [hmeta.1]
  · change (decObjList h1s (envRcObjs h.clo.env.slots)).clo.droppedCount = h.clo.droppedCount + 1
    rw [hmeta.1]
  · change (decObjList h1s (envRcObjs h.clo.env.slots)).clo.envDropsFired = h.clo.envDropsFired + 1
    rw [hmeta.1]
  · intro x; exact decObjList_rc h1s (envRcObjs h.clo.env.slots) x

/-- Theorem 35 (Sole-Owned Capture Dropped Exactly Once): When `clo.rc = 1` and a captured RC
    object `x` is owned solely by the closure (even via multiple aliased capture slots),
    final `dropClosure` drops `x` to `rc = 0` with `droppedCount + 1`. -/
theorem dropClosure_final_drops_sole_owned_capture_once (h : RcHeap) (x : ObjId)
    (h1 : h.clo.rc = 1)
    (hcap : 0 < countObj x (envRcObjs h.clo.env.slots))
    (hsole : (h.objs x).rc = countObj x (envRcObjs h.clo.env.slots)) :
    ((dropClosure h).objs x).rc = 0 ∧
      ((dropClosure h).objs x).droppedCount = (h.objs x).droppedCount + 1 := by
  unfold dropClosure; rw [h1]; dsimp only
  exact decObjList_droppedCount_exact_once _ (envRcObjs h.clo.env.slots) x hcap hsole

/-- Theorem 36 (Externally Shared Capture Stays Live): When `clo.rc = 1` and a captured RC
    object `x` still has an external owner, final `dropClosure` leaves `x` live with
    `droppedCount` unchanged. -/
theorem dropClosure_final_preserves_externally_shared_capture (h : RcHeap) (x : ObjId)
    (h1 : h.clo.rc = 1)
    (hshared : countObj x (envRcObjs h.clo.env.slots) < (h.objs x).rc) :
    isLiveObj (dropClosure h) x ∧
      ((dropClosure h).objs x).droppedCount = (h.objs x).droppedCount := by
  unfold dropClosure; rw [h1]; dsimp only
  constructor
  · unfold isLiveObj; rw [decObjList_rc]
    change 0 < (h.objs x).rc - countObj x (envRcObjs h.clo.env.slots); omega
  · exact decObjList_droppedCount_when_above _ (envRcObjs h.clo.env.slots) x hshared

/-- Theorem 37 (Double-Drop Immunity): Dropping an already-dead closure is a complete no-op. -/
theorem dropClosure_dead_idempotent (h : RcHeap) (h0 : h.clo.rc = 0) :
    dropClosure h = h := by
  unfold dropClosure; rw [h0]

/-! === PART 7: GLOBAL PERCEUS RC CONSERVATION & END-TO-END ESCAPE SOUNDNESS === -/

/-- Theorem 38: `allocClosure` establishes `RcBalanced` from any base heap. -/
theorem allocClosure_establishes_rcBalanced (baseObjs : ObjId → HeapObj) (cp : CodePtr)
    (vals : List CapVal) :
    RcBalanced (fun x => (baseObjs x).rc) (allocClosure baseObjs cp vals) := by
  intro x
  dsimp only [allocClosure]
  let env := mkClosureEnv cp vals
  let h0 : RcHeap :=
    { objs := baseObjs
    , clo := { env := env, rc := 1, droppedCount := 0, envDropsFired := 0 }
    , callCount := 0 }
  have hmeta := incObjList_preserves_meta h0 (envRcObjs env.slots)
  change ((incObjList h0 (envRcObjs env.slots)).objs x).rc =
    (baseObjs x).rc +
      if 0 < (incObjList h0 (envRcObjs env.slots)).clo.rc then
        countObj x (envRcObjs (incObjList h0 (envRcObjs env.slots)).clo.env.slots)
      else 0
  rw [incObjList_rc, hmeta.1]
  simp [h0]

/-- Theorem 39: `dupClosure` preserves `RcBalanced` whenever the closure is live. -/
theorem dupClosure_preserves_rcBalanced (extRc : ObjId → Nat) (h : RcHeap)
    (hlive : isLiveClosure h) (hbal : RcBalanced extRc h) :
    RcBalanced extRc (dupClosure h) := by
  intro x
  have hbx := hbal x
  unfold isLiveClosure at hlive
  have hpos : 0 < h.clo.rc + 1 := by omega
  simp only [hlive, ite_true] at hbx
  simp only [dupClosure, hpos, ite_true]
  exact hbx

/-- Theorem 40: `callClosureBorrow` preserves `RcBalanced`. -/
theorem callClosureBorrow_preserves_rcBalanced (extRc : ObjId → Nat) (h : RcHeap)
    (hbal : RcBalanced extRc h) :
    RcBalanced extRc (callClosureBorrow h) := by
  intro x
  have hbx := hbal x
  by_cases hlive : 0 < h.clo.rc
  · simp only [callClosureBorrow, hlive, ite_true] at hbx ⊢; exact hbx
  · simp only [callClosureBorrow, hlive, ite_false] at hbx ⊢; exact hbx

/-- Theorem 41: `dropClosure` preserves `RcBalanced` across all three cases
    (`clo.rc = 0`, `clo.rc = 1`, and `clo.rc ≥ 2`). -/
theorem dropClosure_preserves_rcBalanced (extRc : ObjId → Nat) (h : RcHeap)
    (hbal : RcBalanced extRc h) :
    RcBalanced extRc (dropClosure h) := by
  intro x
  have hbx := hbal x
  cases hrc : h.clo.rc with
  | zero => rw [dropClosure_dead_idempotent h hrc]; exact hbx
  | succ m =>
      cases m with
      | zero =>
          have h1 : h.clo.rc = 1 := hrc
          have hfin := dropClosure_final_fires_env_drop_once h h1
          rw [hfin.2.2.2 x, hfin.1]
          simp only [h1, Nat.zero_lt_one, ite_true] at hbx
          simp only [Nat.lt_irrefl, ite_false, Nat.add_zero]
          omega
      | succ k =>
          have hgt : 1 < h.clo.rc := by omega
          have hnf := dropClosure_nonfinal_preserves_captures h hgt
          rw [hnf.2.2.2.2, hnf.1, hnf.2.1]
          have hpos1 : 0 < h.clo.rc := by omega
          have hpos2 : 0 < h.clo.rc - 1 := by omega
          simp only [hpos1, ite_true] at hbx
          simp only [hpos2, ite_true]
          exact hbx

/-- Theorem 42 (End-to-End Escape, Multi-Call Borrow & Exact-Once Final Drop):
    A defining scope holds fresh live RC objects (`rc = 1`, `droppedCount = 0`), packs them
    into an escaping closure (`allocClosure`), exits and drops its local references, aliases
    the closure `k` times (`dupClosureN k`), invokes it `m` times (`callClosureBorrowN m`),
    drops the `k` extra handles (`dropClosureN k`), and performs the final `dropClosure`.
    Every captured RC object stays live across all `m` invocations and is dropped **exactly
    once** when the closure's RC hits 0 (even when aliased across multiple capture slots). -/
theorem closure_escape_multicall_final_drop_sound
    (cp : CodePtr) (vals : List CapVal) (k m : Nat) :
    let baseObjs : ObjId → HeapObj := fun _ => { rc := 1, droppedCount := 0 }
    let env := mkClosureEnv cp vals
    let capIds := envRcObjs env.slots
    let hAlloc := allocClosure baseObjs cp vals
    let hEscaped : RcHeap :=
      { hAlloc with
        objs := fun x =>
          if 0 < countObj x capIds then
            let o := hAlloc.objs x
            { o with rc := o.rc - 1 }
          else hAlloc.objs x }
    let hAliased := dupClosureN k hEscaped
    let hCalled := callClosureBorrowN m hAliased
    let hPreFinal := dropClosureN k hCalled
    let hFinal := dropClosure hPreFinal
    (isLiveClosure hCalled ∧
      AllCapturesLive hCalled ∧
      hCalled.callCount = m ∧
      (∀ x, 0 < countObj x capIds → (hCalled.objs x).droppedCount = 0)) ∧
    (hPreFinal.clo.rc = 1 ∧
      hPreFinal.clo.envDropsFired = 0 ∧
      AllCapturesLive hPreFinal ∧
      (∀ x, 0 < countObj x capIds → (hPreFinal.objs x).droppedCount = 0)) ∧
    (hFinal.clo.rc = 0 ∧
      hFinal.clo.droppedCount = 1 ∧
      hFinal.clo.envDropsFired = 1 ∧
      (∀ x, 0 < countObj x capIds →
        (hFinal.objs x).rc = 0 ∧ (hFinal.objs x).droppedCount = 1)) := by
  intro baseObjs env capIds hAlloc hEscaped hAliased hCalled hPreFinal hFinal
  let h0 : RcHeap :=
    { objs := baseObjs
    , clo := { env := env, rc := 1, droppedCount := 0, envDropsFired := 0 }
    , callCount := 0 }
  have hAllocMeta : hAlloc.clo = h0.clo ∧ hAlloc.callCount = 0 :=
    incObjList_preserves_meta h0 capIds
  have hAllocRc : ∀ x, (hAlloc.objs x).rc = 1 + countObj x capIds :=
    fun x => incObjList_rc h0 capIds x
  have hAllocDrop : ∀ x, (hAlloc.objs x).droppedCount = 0 :=
    fun x => incObjList_droppedCount h0 capIds x
  have hEscClo : hEscaped.clo = h0.clo := hAllocMeta.1
  have hEscCall : hEscaped.callCount = 0 := hAllocMeta.2
  have hEscCapRc : ∀ x, 0 < countObj x capIds → (hEscaped.objs x).rc = countObj x capIds := by
    intro x hpos; simp only [hEscaped, hpos, ite_true]; rw [hAllocRc x]; omega
  have hEscCapDrop : ∀ x, 0 < countObj x capIds → (hEscaped.objs x).droppedCount = 0 := by
    intro x hpos; simp only [hEscaped, hpos, ite_true]; exact hAllocDrop x
  have hAliasSpec := dupClosureN_spec k hEscaped
  have hAliasRc : hAliased.clo.rc = 1 + k := by rw [hAliasSpec.1, hEscClo]
  have hAliasEnv : hAliased.clo.env = env := by rw [hAliasSpec.2.1, hEscClo]
  have hAliasLive : isLiveClosure hAliased := by unfold isLiveClosure; omega
  have hAliasCapsLive : AllCapturesLive hAliased := by
    intro x hpos; rw [hAliasEnv] at hpos; unfold isLiveObj
    rw [hAliasSpec.2.2.2.2, hEscCapRc x hpos]; exact hpos
  have hAliasCallCount : hAliased.callCount = 0 := by
    have hdupCall : ∀ n (h : RcHeap), (dupClosureN n h).callCount = h.callCount := by
      intro n; induction n with
      | zero => intro h; rfl
      | succ j ih => intro h; exact ih (dupClosure h)
    rw [hdupCall k hEscaped, hEscCall]
  have hCallSpec := callClosureBorrowN_preserves_all_captures m hAliased hAliasLive hAliasCapsLive
  have hCalledCallCount : hCalled.callCount = m := by rw [hCallSpec.2.2.1, hAliasCallCount]; omega
  have hCalledDrop0 : ∀ x, 0 < countObj x capIds → (hCalled.objs x).droppedCount = 0 := by
    intro x hpos; rw [hCallSpec.2.1, hAliasSpec.2.2.2.2]; exact hEscCapDrop x hpos
  have hCalledRc : hCalled.clo.rc = k + 1 := by rw [hCallSpec.1, hAliasRc]; omega
  have hPreSpec := dropClosureN_nonfinal_preserves_captures k hCalled hCalledRc
  have hPreEnv : hPreFinal.clo.env = env := by rw [hPreSpec.2.1, hCallSpec.1, hAliasEnv]
  have hPreDropCount : hPreFinal.clo.droppedCount = 0 := by
    rw [hPreSpec.2.2.1, hCallSpec.1, hAliasSpec.2.2.1, hEscClo]
  have hPreEnvDrops : hPreFinal.clo.envDropsFired = 0 := by
    rw [hPreSpec.2.2.2.1, hCallSpec.1, hAliasSpec.2.2.2.1, hEscClo]
  have hPreCapsLive : AllCapturesLive hPreFinal := by
    intro x hpos; rw [hPreEnv] at hpos; unfold isLiveObj
    rw [hPreSpec.2.2.2.2, hCallSpec.2.1, hAliasSpec.2.2.2.2, hEscCapRc x hpos]; exact hpos
  have hPreDrop0 : ∀ x, 0 < countObj x capIds → (hPreFinal.objs x).droppedCount = 0 := by
    intro x hpos; rw [hPreSpec.2.2.2.2]; exact hCalledDrop0 x hpos
  have hFinSpec := dropClosure_final_fires_env_drop_once hPreFinal hPreSpec.1
  refine ⟨⟨hCallSpec.2.2.2.1, hCallSpec.2.2.2.2, hCalledCallCount, hCalledDrop0⟩,
          ⟨hPreSpec.1, hPreEnvDrops, hPreCapsLive, hPreDrop0⟩,
          ⟨hFinSpec.1, by rw [hFinSpec.2.1, hPreDropCount],
           by rw [hFinSpec.2.2.1, hPreEnvDrops], ?_⟩⟩
  intro x hpos
  have hcap' : 0 < countObj x (envRcObjs hPreFinal.clo.env.slots) := by rw [hPreEnv]; exact hpos
  have hsole : (hPreFinal.objs x).rc = countObj x (envRcObjs hPreFinal.clo.env.slots) := by
    rw [hPreEnv, hPreSpec.2.2.2.2, hCallSpec.2.1, hAliasSpec.2.2.2.2, hEscCapRc x hpos]
  have hdrop1 := dropClosure_final_drops_sole_owned_capture_once hPreFinal x hPreSpec.1 hcap' hsole
  exact ⟨hdrop1.1, by rw [hdrop1.2, hPreDrop0 x hpos]⟩

end ZedVerify.Stage1ClosureCaptureRcOwnershipSound
