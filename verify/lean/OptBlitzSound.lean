/-
  Optimization Blitz Passes — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptBlitzSound.lean

  Zero-`sorry`, zero-custom-axiom formal proofs covering:
    1. Theta Shift LICM (`shift_licm_sound`)
    2. Dynamic-Array Theta-Guard BCE (`theta_guard_bce_sound`)
    3. Read-Only Borrow Loop-RC Hoisting (`loop_rc_hoist_sound`)
    4. Scalar Struct SROA for 3-field `Vec3` and 6-field `Ray` (`scalar_sroa_sound`)
    5. Uniqueness-Guarded COW In-Place Update (`cow_inplace_sound`)
    6. Fail-closed negative-control theorems & `@cryptosafe` guard soundness
-/

namespace ZedVerify.OptBlitzSound

/-! ## Section 1: Theta Shift LICM (`shift_licm_sound`) -/

inductive ShiftOp where
  | shl
  | ushr
  | sshr
  deriving DecidableEq, Repr

inductive ShiftOutcome (α : Type) where
  | ok (val : α)
  | trapShiftRange
  deriving DecidableEq, Repr

def applyShift64 (op : ShiftOp) (x : BitVec 64) (s : Nat) : BitVec 64 :=
  match op with
  | .shl  => x <<< s
  | .ushr => x >>> s
  | .sshr => BitVec.sshiftRight x s

/-- Checked 64-bit shift semantics: traps if shift amount `s` is outside `[0, 63]`. -/
def evalShift64 (op : ShiftOp) (x : BitVec 64) (s : Int) : ShiftOutcome (BitVec 64) :=
  if 0 ≤ s ∧ s ≤ 63 then
    .ok (applyShift64 op x s.toNat)
  else
    .trapShiftRange

/-- Original `Theta` loop evaluating `evalShift64 op invVal s` on every iteration. -/
def runShiftInLoop
    (op : ShiftOp) (invVal : BitVec 64) (s : Int)
    (step : BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → BitVec 64 → ShiftOutcome (BitVec 64)
  | 0, acc => .ok acc
  | n + 1, acc =>
      match evalShift64 op invVal s with
      | .trapShiftRange => .trapShiftRange
      | .ok shifted => runShiftInLoop op invVal s step n (step acc shifted)

/-- Pure loop body using a pre-hoisted shift result. -/
def runShiftPrecomputed
    (shifted : BitVec 64) (step : BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => runShiftPrecomputed shifted step n (step acc shifted)

/-- Hoisted `Theta` loop evaluating `evalShift64 op invVal s` once before loop entry. -/
def runShiftHoisted
    (op : ShiftOp) (invVal : BitVec 64) (s : Int)
    (step : BitVec 64 → BitVec 64 → BitVec 64)
    (n : Nat) (acc : BitVec 64) : ShiftOutcome (BitVec 64) :=
  match evalShift64 op invVal s with
  | .trapShiftRange => .trapShiftRange
  | .ok shifted => .ok (runShiftPrecomputed shifted step n acc)

private theorem evalShift64_in_range (op : ShiftOp) (x : BitVec 64) (s : Int)
    (hs : 0 ≤ s ∧ s ≤ 63) :
    evalShift64 op x s = .ok (applyShift64 op x s.toNat) := by
  simp [evalShift64, hs]

private theorem runShiftInLoop_eq_precomputed
    (op : ShiftOp) (invVal : BitVec 64) (s : Int)
    (step : BitVec 64 → BitVec 64 → BitVec 64)
    (hs : 0 ≤ s ∧ s ≤ 63) :
    ∀ n acc,
      runShiftInLoop op invVal s step n acc =
      .ok (runShiftPrecomputed (applyShift64 op invVal s.toNat) step n acc)
  | 0, _ => rfl
  | n + 1, acc => by
      simp [runShiftInLoop, evalShift64_in_range op invVal s hs,
            runShiftPrecomputed, runShiftInLoop_eq_precomputed op invVal s step hs n]

/-- Theorem 1 (`shift_licm_sound`):
    When `0 ≤ s ≤ 63`, hoisting `shl`/`ushr`/`sshr` out of a `Theta` loop preserves
    exact `BitVec 64` semantics for all trip counts `n` (including `n = 0`) and never traps. -/
theorem shift_licm_sound
    (op : ShiftOp) (invVal : BitVec 64) (s : Int)
    (step : BitVec 64 → BitVec 64 → BitVec 64)
    (n : Nat) (acc : BitVec 64)
    (hs : 0 ≤ s ∧ s ≤ 63) :
    runShiftHoisted op invVal s step n acc = runShiftInLoop op invVal s step n acc ∧
    runShiftHoisted op invVal s step n acc ≠ .trapShiftRange := by
  rw [runShiftInLoop_eq_precomputed op invVal s step hs n acc]
  simp [runShiftHoisted, evalShift64_in_range op invVal s hs]

/--
info: 'ZedVerify.OptBlitzSound.shift_licm_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.shift_licm_sound

/-! ## Section 2: Dynamic-Array Theta-Guard BCE (`theta_guard_bce_sound`) -/

inductive ArrayOutcome (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Checked dynamic-array read `arr.get? i` lifted to `ArrayOutcome`. -/
def arrGetChecked {α : Type} (arr : Array α) (i : Int) : ArrayOutcome α :=
  if 0 ≤ i then
    match arr[i.toNat]? with
    | some v => .ok v
    | none   => .outOfBounds
  else
    .outOfBounds

/-- Checked `Theta` loop whose header guards `0 ≤ i ∧ i < arr.size`. -/
def runBceLoopChecked {α β : Type}
    (arr : Array α) (nextI : Int → Int) (combine : β → α → β) :
    Nat → Int → β → ArrayOutcome β
  | 0, _, acc => .ok acc
  | fuel + 1, i, acc =>
      if 0 ≤ i ∧ i < (arr.size : Int) then
        match arrGetChecked arr i with
        | .ok v        => runBceLoopChecked arr nextI combine fuel (nextI i) (combine acc v)
        | .outOfBounds => .outOfBounds
      else
        .ok acc

/-- BCE-optimized `Theta` loop replacing checked `arr.get? i` with unchecked `arr[i.toNat]`. -/
def runBceLoopUnchecked {α β : Type}
    (arr : Array α) (nextI : Int → Int) (combine : β → α → β) :
    Nat → Int → β → β
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      if h : 0 ≤ i ∧ i < (arr.size : Int) then
        let v : α := arr[i.toNat]'(by omega)
        runBceLoopUnchecked arr nextI combine fuel (nextI i) (combine acc v)
      else
        acc

private theorem arrGetChecked_in_bounds {α : Type} (arr : Array α) (i : Int)
    (h : 0 ≤ i ∧ i < (arr.size : Int)) :
    arrGetChecked arr i = .ok (arr[i.toNat]'(by omega)) := by
  have hlt : i.toNat < arr.size := by omega
  simp [arrGetChecked, h.1, hlt]

/-- Theorem 2 (`theta_guard_bce_sound`):
    When the `Theta` loop header checks `0 ≤ i ∧ i < arr.size`, replacing guarded
    `arr.get? i` with unchecked `arr.get i` preserves the exact return value for every
    iteration and never produces `ArrayOutcome.outOfBounds`. -/
theorem theta_guard_bce_sound {α β : Type}
    (arr : Array α) (nextI : Int → Int) (combine : β → α → β)
    (fuel : Nat) (i : Int) (acc : β) :
    runBceLoopChecked arr nextI combine fuel i acc =
      .ok (runBceLoopUnchecked arr nextI combine fuel i acc) ∧
    runBceLoopChecked arr nextI combine fuel i acc ≠ .outOfBounds := by
  induction fuel generalizing i acc with
  | zero =>
      simp [runBceLoopChecked, runBceLoopUnchecked]
  | succ fuel ih =>
      by_cases h : 0 ≤ i ∧ i < (arr.size : Int)
      · have hget := arrGetChecked_in_bounds arr i h
        simp only [runBceLoopChecked, runBceLoopUnchecked, h, hget]
        exact ih (nextI i) (combine acc (arr[i.toNat]'(by omega)))
      · simp [runBceLoopChecked, runBceLoopUnchecked, h]

/--
info: 'ZedVerify.OptBlitzSound.theta_guard_bce_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.theta_guard_bce_sound

/-! ## Section 3: Read-Only Borrow Loop-RC Hoisting (`loop_rc_hoist_sound`) -/

def rcDup (rc : Int) : Int := rc + 1
def rcDrop (rc : Int) : Int := rc - 1

/-- Unoptimized loop executing one balanced `dup(v)` / read / `drop(v)` pair per iteration. -/
def runUnoptRcFinal : Nat → Int → Int
  | 0, rc     => rc
  | n + 1, rc => runUnoptRcFinal n (rcDrop (rcDup rc))

/-- Intermediate refcount trace of the unoptimized loop (entry, post-dup, post-drop). -/
def runUnoptRcTrace : Nat → Int → List Int
  | 0, rc     => [rc]
  | n + 1, rc =>
      let rc1 := rcDup rc
      let rc2 := rcDrop rc1
      rc :: rc1 :: runUnoptRcTrace n rc2

/-- Borrow-hoisted loop with balanced `dup(v)`/`drop(v)` pairs eliminated. -/
def runHoistRcFinal (_n : Nat) (rc : Int) : Int := rc

/-- Intermediate refcount trace of the borrow-hoisted loop (read-only borrow each iteration). -/
def runHoistRcTrace : Nat → Int → List Int
  | 0, rc     => [rc]
  | n + 1, rc => rc :: runHoistRcTrace n rc

private theorem rcDrop_rcDup (rc : Int) : rcDrop (rcDup rc) = rc := by
  simp [rcDrop, rcDup]

private theorem runUnoptRcFinal_eq (n : Nat) (rc : Int) :
    runUnoptRcFinal n rc = rc := by
  induction n generalizing rc with
  | zero => rfl
  | succ n ih =>
      simp [runUnoptRcFinal, rcDrop_rcDup, ih]

private theorem runHoistRcTrace_ge_one (n : Nat) (rc : Int) (hrc : rc ≥ 1) :
    ∀ r ∈ runHoistRcTrace n rc, r ≥ 1 := by
  induction n with
  | zero =>
      intro r hr
      simp [runHoistRcTrace] at hr
      omega
  | succ n ih =>
      intro r hr
      simp [runHoistRcTrace] at hr
      rcases hr with rfl | hr'
      · exact hrc
      · exact ih r hr'

private theorem runUnoptRcTrace_ge_one (n : Nat) (rc : Int) (hrc : rc ≥ 1) :
    ∀ r ∈ runUnoptRcTrace n rc, r ≥ 1 := by
  induction n generalizing rc with
  | zero =>
      intro r hr
      simp [runUnoptRcTrace] at hr
      omega
  | succ n ih =>
      intro r hr
      simp [runUnoptRcTrace] at hr
      rcases hr with rfl | rfl | hr'
      · exact hrc
      · simp [rcDup]; omega
      · rw [rcDrop_rcDup] at hr'
        exact ih rc hrc r hr'

/-- Theorem 3 (`loop_rc_hoist_sound`):
    Eliminating balanced `dup(v)`/`drop(v)` pairs on a read-only loop-invariant value `v`
    with initial `rc(v) ≥ 1` preserves the exact final refcount `rc'(v) = rc(v)` and
    maintains `rc(v) ≥ 1` at every intermediate step of both the hoisted and original traces. -/
theorem loop_rc_hoist_sound (n : Nat) (rc0 : Int) (hrc : rc0 ≥ 1) :
    runHoistRcFinal n rc0 = runUnoptRcFinal n rc0 ∧
    runHoistRcFinal n rc0 = rc0 ∧
    (∀ r ∈ runHoistRcTrace n rc0, r ≥ 1) ∧
    (∀ r ∈ runUnoptRcTrace n rc0, r ≥ 1) := by
  refine ⟨?_, rfl, runHoistRcTrace_ge_one n rc0 hrc, runUnoptRcTrace_ge_one n rc0 hrc⟩
  simp [runHoistRcFinal, runUnoptRcFinal_eq]

/--
info: 'ZedVerify.OptBlitzSound.loop_rc_hoist_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.loop_rc_hoist_sound

/-! ## Section 4: Scalar Struct SROA (`scalar_sroa_sound`) -/

/-- 3-field unboxed vector struct (`Vec3`) with 64-bit scalar words. -/
structure Vec3 where
  x : BitVec 64
  y : BitVec 64
  z : BitVec 64
  deriving DecidableEq, Repr

/-- 6-field unboxed ray struct (`Ray`) with 64-bit scalar words. -/
structure Ray where
  ox : BitVec 64
  oy : BitVec 64
  oz : BitVec 64
  dx : BitVec 64
  dy : BitVec 64
  dz : BitVec 64
  deriving DecidableEq, Repr

/-- Execution state pairing a value with cumulative heap allocation count. -/
structure AllocState (α : Type) where
  val        : α
  heapAllocs : Nat
  deriving DecidableEq, Repr

def Vec3Scalars := BitVec 64 × BitVec 64 × BitVec 64
def RayScalars  := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

def projectVec3 (v : Vec3) : Vec3Scalars := (v.x, v.y, v.z)
def projectRay (r : Ray) : RayScalars := (r.ox, r.oy, r.oz, r.dx, r.dy, r.dz)

/-- Unoptimized `Theta` loop re-boxing a `Vec3` on every iteration (`+1` heap alloc/iter). -/
def runVec3Boxed
    (fx fy fz : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → AllocState Vec3 → AllocState Vec3
  | 0, st => st
  | n + 1, st =>
      let v := st.val
      let v' : Vec3 := {
        x := fx v.x v.y v.z
        y := fy v.x v.y v.z
        z := fz v.x v.y v.z
      }
      runVec3Boxed fx fy fz n { val := v', heapAllocs := st.heapAllocs + 1 }

/-- SROA-scalarized `Theta` loop carrying 3 scalar registers (`0` heap allocs/iter). -/
def runVec3Sroa
    (fx fy fz : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → AllocState Vec3Scalars → AllocState Vec3Scalars
  | 0, st => st
  | n + 1, st =>
      let (x, y, z) := st.val
      let s' : Vec3Scalars := (fx x y z, fy x y z, fz x y z)
      runVec3Sroa fx fy fz n { val := s', heapAllocs := st.heapAllocs }

/-- Unoptimized `Theta` loop re-boxing a `Ray` on every iteration (`+1` heap alloc/iter). -/
def runRayBoxed
    (fox foy foz fdx fdy fdz :
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → AllocState Ray → AllocState Ray
  | 0, st => st
  | n + 1, st =>
      let r := st.val
      let r' : Ray := {
        ox := fox r.ox r.oy r.oz r.dx r.dy r.dz
        oy := foy r.ox r.oy r.oz r.dx r.dy r.dz
        oz := foz r.ox r.oy r.oz r.dx r.dy r.dz
        dx := fdx r.ox r.oy r.oz r.dx r.dy r.dz
        dy := fdy r.ox r.oy r.oz r.dx r.dy r.dz
        dz := fdz r.ox r.oy r.oz r.dx r.dy r.dz
      }
      runRayBoxed fox foy foz fdx fdy fdz n { val := r', heapAllocs := st.heapAllocs + 1 }

/-- SROA-scalarized `Theta` loop carrying 6 scalar registers (`0` heap allocs/iter). -/
def runRaySroa
    (fox foy foz fdx fdy fdz :
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Nat → AllocState RayScalars → AllocState RayScalars
  | 0, st => st
  | n + 1, st =>
      let (ox, oy, oz, dx, dy, dz) := st.val
      let s' : RayScalars := (
        fox ox oy oz dx dy dz,
        foy ox oy oz dx dy dz,
        foz ox oy oz dx dy dz,
        fdx ox oy oz dx dy dz,
        fdy ox oy oz dx dy dz,
        fdz ox oy oz dx dy dz
      )
      runRaySroa fox foy foz fdx fdy fdz n { val := s', heapAllocs := st.heapAllocs }

private theorem scalar_sroa_vec3_step
    (fx fy fz : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    ∀ (n : Nat) (v : Vec3) (aBox aSroa : Nat),
      let boxed := runVec3Boxed fx fy fz n { val := v, heapAllocs := aBox }
      let sroa  := runVec3Sroa  fx fy fz n { val := projectVec3 v, heapAllocs := aSroa }
      sroa.val = projectVec3 boxed.val ∧
      sroa.heapAllocs = aSroa ∧
      boxed.heapAllocs = aBox + n
  | 0, _, _, _ => by
      simp [runVec3Boxed, runVec3Sroa]
  | n + 1, v, aBox, aSroa => by
      have ih := scalar_sroa_vec3_step fx fy fz n
        { x := fx v.x v.y v.z, y := fy v.x v.y v.z, z := fz v.x v.y v.z }
        (aBox + 1) aSroa
      simpa [runVec3Boxed, runVec3Sroa, projectVec3, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem scalar_sroa_ray_step
    (fox foy foz fdx fdy fdz :
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    ∀ (n : Nat) (r : Ray) (aBox aSroa : Nat),
      let boxed := runRayBoxed fox foy foz fdx fdy fdz n { val := r, heapAllocs := aBox }
      let sroa  := runRaySroa  fox foy foz fdx fdy fdz n { val := projectRay r, heapAllocs := aSroa }
      sroa.val = projectRay boxed.val ∧
      sroa.heapAllocs = aSroa ∧
      boxed.heapAllocs = aBox + n
  | 0, _, _, _ => by
      simp [runRayBoxed, runRaySroa]
  | n + 1, r, aBox, aSroa => by
      have ih := scalar_sroa_ray_step fox foy foz fdx fdy fdz n
        { ox := fox r.ox r.oy r.oz r.dx r.dy r.dz
          oy := foy r.ox r.oy r.oz r.dx r.dy r.dz
          oz := foz r.ox r.oy r.oz r.dx r.dy r.dz
          dx := fdx r.ox r.oy r.oz r.dx r.dy r.dz
          dy := fdy r.ox r.oy r.oz r.dx r.dy r.dz
          dz := fdz r.ox r.oy r.oz r.dx r.dy r.dz }
        (aBox + 1) aSroa
      simpa [runRayBoxed, runRaySroa, projectRay, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Theorem 4 (`scalar_sroa_sound`):
    Scalarizing a non-escaping 3-field (`Vec3`) or 6-field (`Ray`) unboxed struct across
    `n` `Theta` iterations yields bit-identical scalar projections with `0` heap allocations
    per iteration (versus `n` heap allocations in the boxed loop). -/
theorem scalar_sroa_sound
    (fx fy fz : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (fox foy foz fdx fdy fdz :
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (n : Nat) (v0 : Vec3) (r0 : Ray) :
    let vBox  := runVec3Boxed fx fy fz n { val := v0, heapAllocs := 0 }
    let vSroa := runVec3Sroa  fx fy fz n { val := projectVec3 v0, heapAllocs := 0 }
    let rBox  := runRayBoxed fox foy foz fdx fdy fdz n { val := r0, heapAllocs := 0 }
    let rSroa := runRaySroa  fox foy foz fdx fdy fdz n { val := projectRay r0, heapAllocs := 0 }
    (vSroa.val = projectVec3 vBox.val ∧ vSroa.heapAllocs = 0 ∧ vBox.heapAllocs = n) ∧
    (rSroa.val = projectRay rBox.val ∧ rSroa.heapAllocs = 0 ∧ rBox.heapAllocs = n) := by
  have hv := scalar_sroa_vec3_step fx fy fz n v0 0 0
  have hr := scalar_sroa_ray_step fox foy foz fdx fdy fdz n r0 0 0
  simp only [Nat.zero_add] at hv hr
  exact ⟨hv, hr⟩

/--
info: 'ZedVerify.OptBlitzSound.scalar_sroa_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.scalar_sroa_sound

/-! ## Section 5: Uniqueness-Guarded COW In-Place Update (`cow_inplace_sound`) -/

structure BufCell (α : Type) where
  rc    : Nat
  elems : Array α
  deriving DecidableEq, Repr

structure Heap (α : Type) where
  cells  : Nat → Option (BufCell α)
  nextId : Nat

def WellFormedHeap {α : Type} (h : Heap α) : Prop :=
  ∀ id, id ≥ h.nextId → h.cells id = none

def deref {α : Type} (h : Heap α) (id : Nat) : Option (Array α) :=
  (h.cells id).map BufCell.elems

def refcountOf {α : Type} (h : Heap α) (id : Nat) : Option Nat :=
  (h.cells id).map BufCell.rc

def allocBuf {α : Type} (h : Heap α) (elems : Array α) : Heap α × Nat :=
  let newId := h.nextId
  let h' : Heap α := {
    cells  := fun k => if k = newId then some { rc := 1, elems := elems } else h.cells k
    nextId := newId + 1
  }
  (h', newId)

def dropBuf {α : Type} (h : Heap α) (id : Nat) : Heap α :=
  { h with
    cells := fun k =>
      if k = id then
        match h.cells id with
        | none => none
        | some cell =>
            if cell.rc ≤ 1 then none
            else some { cell with rc := cell.rc - 1 }
      else
        h.cells k
  }

/-- Reference semantics: always allocate a fresh copy, then drop the original handle. -/
def cowAllocCopyDrop {α : Type} (h : Heap α) (target : Nat) (idx : Nat) (v : α) :
    Heap α × Nat :=
  match h.cells target with
  | none => (h, target)
  | some cell =>
      let updated := cell.elems.setIfInBounds idx v
      let (h1, newId) := allocBuf h updated
      let h2 := dropBuf h1 target
      (h2, newId)

/-- Optimized semantics: mutate in place iff `rc == 1`, else fall back to allocate-copy-drop. -/
def cowInPlace {α : Type} (h : Heap α) (target : Nat) (idx : Nat) (v : α) :
    Heap α × Nat :=
  match h.cells target with
  | none => (h, target)
  | some cell =>
      if cell.rc == 1 then
        let updated := cell.elems.setIfInBounds idx v
        let h' : Heap α := {
          h with
          cells := fun k => if k = target then some { rc := 1, elems := updated } else h.cells k
        }
        (h', target)
      else
        cowAllocCopyDrop h target idx v

/-- Observational indistinguishability between two COW outcomes for all surviving external handles. -/
def CowObsEquiv {α : Type} (hOrig : Heap α) (target : Nat)
    (res1 res2 : Heap α × Nat) : Prop :=
  deref res1.1 res1.2 = deref res2.1 res2.2 ∧
  refcountOf res1.1 res1.2 = refcountOf res2.1 res2.2 ∧
  ∀ other, other < hOrig.nextId → other ≠ target →
    deref res1.1 other = deref res2.1 other ∧
    refcountOf res1.1 other = refcountOf res2.1 other

/-- Theorem 5 (`cow_inplace_sound`):
    1. When `rc(target) == 1` (unique owner), `cowInPlace` performs `0` allocations
       (`nextId` unchanged) and yields an observationally indistinguishable heap state
       from `cowAllocCopyDrop` on both the returned handle and every other live handle.
    2. When `rc(target) > 1` (shared), `cowInPlace` equals `cowAllocCopyDrop`, returns a
       fresh unique handle with updated elements, and preserves aliasing safety: the
       original handle `target` retains its unmodified elements with `rc - 1`. -/
theorem cow_inplace_sound {α : Type} (h : Heap α) (hwf : WellFormedHeap h)
    (target : Nat) (cell : BufCell α) (hcell : h.cells target = some cell)
    (idx : Nat) (v : α) :
    (cell.rc = 1 →
      let opt := cowInPlace h target idx v
      let ref := cowAllocCopyDrop h target idx v
      CowObsEquiv h target opt ref ∧
      opt.1.nextId = h.nextId ∧
      deref opt.1 opt.2 = some (cell.elems.setIfInBounds idx v)) ∧
    (cell.rc > 1 →
      let opt := cowInPlace h target idx v
      let ref := cowAllocCopyDrop h target idx v
      opt = ref ∧
      deref opt.1 opt.2 = some (cell.elems.setIfInBounds idx v) ∧
      deref opt.1 target = some cell.elems ∧
      refcountOf opt.1 target = some (cell.rc - 1)) := by
  have htarget_lt : target < h.nextId :=
    match Nat.lt_or_ge target h.nextId with
    | Or.inl hlt => hlt
    | Or.inr hge => by
        have hnone := hwf target hge
        rw [hnone] at hcell
        cases hcell
  constructor
  · intro hrc1
    have hne : h.nextId ≠ target := by omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, deref, hcell, hrc1, hne]
    · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, refcountOf, hcell, hrc1, hne]
    · intro other hlt hneq
      have hne_new : other ≠ h.nextId := by omega
      constructor
      · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, deref, hcell, hrc1, hneq, hne_new]
      · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, refcountOf, hcell, hrc1, hneq, hne_new]
    · simp [cowInPlace, hcell, hrc1]
    · simp [cowInPlace, deref, hcell, hrc1]
  · intro hrcgt
    have hrcne1 : (cell.rc == 1) = false := by
      cases hrc : cell.rc with
      | zero => omega
      | succ k =>
          cases k with
          | zero => omega
          | succ _ => rfl
    have hne : h.nextId ≠ target := by omega
    have hnotle1 : ¬ (cell.rc ≤ 1) := by omega
    have htarget_ne_new : target ≠ h.nextId := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cowInPlace, hcell, hrcne1]
    · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, deref, hcell, hrcne1, hne]
    · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, deref, hcell, hrcne1,
            htarget_ne_new, hnotle1]
    · simp [cowInPlace, cowAllocCopyDrop, allocBuf, dropBuf, refcountOf, hcell, hrcne1,
            htarget_ne_new, hnotle1]

/--
info: 'ZedVerify.OptBlitzSound.cow_inplace_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.cow_inplace_sound

/-! ## Section 6: Fail-Closed Negative Controls & `@cryptosafe` Guard -/

/-- SROA eligibility gate: rejects escaping structs or unsupported layouts. -/
def canScalarizeStruct (fieldCount : Nat) (escapesLoop : Bool) : Bool :=
  !escapesLoop && (fieldCount == 3 || fieldCount == 6)

/-- `@cryptosafe` gate: forbids secret-dependent dynamic COW/shift/bounds speculation. -/
def optPassAllowed (isCryptosafe : Bool) (branchesOnSecret : Bool) : Bool :=
  !(isCryptosafe && branchesOnSecret)

/-- Buggy COW helper that omits the `rc == 1` uniqueness guard. -/
def buggyCowUncheckedInPlace {α : Type} (h : Heap α) (target : Nat) (idx : Nat) (v : α) :
    Heap α × Nat :=
  match h.cells target with
  | none => (h, target)
  | some cell =>
      let updated := cell.elems.setIfInBounds idx v
      let h' : Heap α := {
        h with
        cells := fun k => if k = target then some { cell with elems := updated } else h.cells k
      }
      (h', target)

/-- Negative Control 1 (Shift LICM):
    Hoisting a shift with `s = 64` out of a 0-trip loop introduces a spurious trap. -/
theorem neg_shift_licm_oob_high_traps_zero_trip :
    runShiftHoisted .shl 1#64 64 (fun a b => a + b) 0 42#64 = .trapShiftRange ∧
    runShiftInLoop  .shl 1#64 64 (fun a b => a + b) 0 42#64 = .ok 42#64 := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_shift_licm_oob_high_traps_zero_trip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_shift_licm_oob_high_traps_zero_trip

/-- Negative Control 2 (Shift LICM):
    Hoisting a negative shift `s = -1` out of a 0-trip loop introduces a spurious trap. -/
theorem neg_shift_licm_negative_traps_zero_trip :
    runShiftHoisted .ushr 1#64 (-1) (fun a b => a + b) 0 7#64 = .trapShiftRange ∧
    runShiftInLoop  .ushr 1#64 (-1) (fun a b => a + b) 0 7#64 = .ok 7#64 := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_shift_licm_negative_traps_zero_trip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_shift_licm_negative_traps_zero_trip

/-- Negative Control 3 (Theta-Guard BCE):
    Missing strict upper bound (`i = arr.size`) or lower bound (`i = -1`) traps `#outOfBounds`. -/
theorem neg_bce_missing_guards_oob :
    arrGetChecked #[10, 20, 30] 3 = .outOfBounds ∧
    arrGetChecked #[10, 20, 30] (-1) = .outOfBounds := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_bce_missing_guards_oob' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_bce_missing_guards_oob

/-- Negative Control 4 (Loop-RC Hoisting):
    Initial `rc = 0` violates liveness (`∃ r ∈ trace, r < 1`) — cannot borrow a dead object. -/
theorem neg_rc_hoist_zero_initial_uaf :
    ∃ r ∈ runHoistRcTrace 1 0, r < 1 := by
  exact ⟨0, by simp [runHoistRcTrace], by omega⟩

/--
info: 'ZedVerify.OptBlitzSound.neg_rc_hoist_zero_initial_uaf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_rc_hoist_zero_initial_uaf

/-- Negative Control 5 (Scalar Struct SROA):
    An escaping `Vec3` or `Ray` struct is rejected by the SROA eligibility gate. -/
theorem neg_sroa_escaping_struct_rejected :
    canScalarizeStruct 3 true = false ∧
    canScalarizeStruct 6 true = false := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_sroa_escaping_struct_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_sroa_escaping_struct_rejected

/-- Negative Control 6 (COW In-Place Update):
    Mutating a shared buffer (`rc = 2`) in place without the `rc == 1` guard corrupts
    the aliased handle's observable value (99 instead of 10). -/
theorem neg_cow_unchecked_inplace_corrupts_alias :
    let h0 : Heap Nat := {
      cells := fun k => if k = 0 then some { rc := 2, elems := #[10, 20] } else none
      nextId := 1
    }
    let bad := buggyCowUncheckedInPlace h0 0 0 99
    deref bad.1 0 = some #[99, 20] ∧ deref bad.1 0 ≠ some #[10, 20] := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_cow_unchecked_inplace_corrupts_alias' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_cow_unchecked_inplace_corrupts_alias

/-- Negative Control 7 (`@cryptosafe` Guard):
    Passes that introduce secret-dependent branches (such as COW uniqueness branches on
    secret-derived aliases) are rejected inside `@cryptosafe` functions. -/
theorem neg_cryptosafe_rejects_secret_branch :
    optPassAllowed true true = false ∧
    optPassAllowed true false = true := by
  decide

/--
info: 'ZedVerify.OptBlitzSound.neg_cryptosafe_rejects_secret_branch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptBlitzSound.neg_cryptosafe_rejects_secret_branch

end ZedVerify.OptBlitzSound
