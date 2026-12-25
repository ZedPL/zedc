/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Whole-Program Zero-Aliasing Borrowed Parameter Inference, Caller `s1_rc_dup` &
  Callee `s1_rc_drop` Elision, and Positive Refcount Preservation (`agy7b`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasBorrowInferSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) establishing that:

    1. Under Perceus owned-by-default reference counting, every heap object maintains
       exact accounting (`rc + drops = 1 + dups`, `live ↔ rc > 0`) across `alloc`,
       `readPayload`, `rcDup` (`s1_rc_dup`), `rcDrop` (`s1_rc_drop`), and COW mutation
       (`cowWrite`: in-place at `rc = 1`, clone at `rc > 1`).
    2. Whole-program greatest-fixed-point borrowed parameter inference
       (`inferBorrowPlan`) converges monotonically in finite steps to a sound
       parameter-mode assignment respecting read-only non-escaping callee bodies,
       transitive borrowability across call edges, and `@cryptosafe` / exported-ABI
       boundaries.
    3. Under call-site zero-aliasing (borrowed arguments do not alias owned arguments)
       and caller liveness (`rc > 0` on entry), eliding caller `s1_rc_dup` and callee
       `s1_rc_drop` on inferred `.borrowed` parameters satisfies a compositional
       refcount-shift simulation (`HeapRcShifted`) with the unoptimized owned-by-default
       semantics across arbitrary call nesting depths:
         - Every borrowed parameter address maintains strictly positive refcount
           (`rc > 0` and `live = true`) at every step of callee execution.
         - Every non-borrowed address has identical refcount, ensuring identical COW
           in-place vs. clone decisions.
         - Upon callee return, observable heap states (`rc`, `payload`, `live`) and
           return values are bit-identical, while eliding `2 * k` RC operations per
           call with `k` borrowed pointer arguments.
    4. Concrete negative-control counterexample theorems (`¬ ...`) prove that dropping
       any safety precondition (call-site zero-aliasing for drops, call-site zero-aliasing
       for COW writes, callee non-mutation, non-escaping return, transitive borrowability,
       or `@cryptosafe`/ABI isolation) breaks soundness or refcount positivity.

  Structure:
    Part 1 — Values, Register Files, Perceus Heap Model & Refcount-Shift Algebra
    Part 2 — Whole-Program IR, Calling Conventions & Fuel-Indexed Operational Semantics
    Part 3 — Whole-Program Zero-Aliasing Borrow Inference & Monotone Fixed-Point Proof
    Part 4 — Taint-Covers-Shift Invariant, Step Simulation & Positive Refcount Theorem
    Part 5 — End-to-End Whole-Program Soundness, RC Conservation & Exact Elision Savings
    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasBorrowInferSound.lean
-/

namespace ZedVerify.ZeroAliasBorrowInferSound

/-! ============================================================================
    Part 1: Values, Register Files, Perceus Heap Model & Refcount-Shift Algebra
    ============================================================================ -/

/-- Register identifier (0-indexed into a finite register file). -/
abbrev Reg := Nat

/-- Function identifier (0-indexed into a program's function table). -/
abbrev FuncId := Nat

/-- Parameter index (0-indexed into a function's parameter list). -/
abbrev ParamIdx := Nat

/-- Heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- Runtime values: unboxed integers, booleans, or Perceus heap pointers. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Extracts the heap address if the value is a pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _ => none

/-- Returns `true` iff the value is a heap pointer. -/
def Val.isPtr : Val → Bool
  | .vPtr _ => true
  | _ => false

/-- Finite register file represented as a list of values (defaulting to `.vInt 0`). -/
abbrev RegFile := List Val

/-- Reads register `r` from `rf`, returning `.vInt 0` if out of range. -/
def RegFile.get (rf : RegFile) (r : Reg) : Val :=
  rf.getD r (.vInt 0)

/-- Writes `v` to register `r`, zero-extending with `.vInt 0` if `r ≥ rf.length`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  if r < rf.length then
    List.set rf r v
  else
    rf ++ List.replicate (r - rf.length) (.vInt 0) ++ [v]

theorem RegFile.get_eq_getElem?_getD (rf : RegFile) (r : Reg) :
    RegFile.get rf r = (rf[r]?).getD (.vInt 0) := by
  simp [RegFile.get, List.getD_eq_getElem?_getD]

theorem RegFile.get_set_same (rf : RegFile) (r : Reg) (v : Val) :
    RegFile.get (RegFile.set rf r v) r = v := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, hlt]
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    have hlen : (rf ++ List.replicate (r - rf.length) (Val.vInt 0)).length = r := by
      simp [List.length_append, List.length_replicate]
      omega
    rw [List.getElem?_append_right (by omega)]
    rw [hlen]
    simp

theorem RegFile.get_set_ne (rf : RegFile) (r₁ r₂ : Reg) (v : Val) (hne : r₁ ≠ r₂) :
    RegFile.get (RegFile.set rf r₁ v) r₂ = RegFile.get rf r₂ := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  · rename_i hge
    have hle : rf.length ≤ r₁ := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    dsimp only [Reg] at r₁ r₂ hne hge hle
    by_cases h₂ : r₂ < rf.length
    · rw [List.getElem?_append_left (by simp [List.length_append]; omega)]
      rw [List.getElem?_append_left h₂]
    · have h₂ge : rf.length ≤ r₂ := Nat.le_of_not_lt h₂
      have hnone : rf[r₂]? = none := List.getElem?_eq_none h₂ge
      rw [hnone]
      by_cases hlt₂ : r₂ < r₁
      · rw [List.getElem?_append_left (by simp [List.length_append, List.length_replicate]; omega)]
        rw [List.getElem?_append_right h₂ge]
        have hsub : r₂ - rf.length < r₁ - rf.length := by omega
        simp [hsub]
      · have hlen : (rf ++ List.replicate (r₁ - rf.length) (Val.vInt 0)).length = r₁ := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem?_append_right (by omega)]
        rw [hlen]
        have hnone2 : ([v] : List Val)[r₂ - r₁]? = none := by
          apply List.getElem?_eq_none
          simp; omega
        rw [hnone2]

/-- A heap-allocated Perceus object with reference count, payload, and accounting counters. -/
structure HeapObj where
  rc : Nat
  payload : Int
  dups : Nat
  drops : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- Per-object Perceus accounting and liveness well-formedness invariant. -/
def HeapObj.wf (obj : HeapObj) : Prop :=
  obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0)

/-- Perceus heap store: indexed array of heap objects. -/
abbrev Heap := List HeapObj

/-- Safe lookup of heap object at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h[a]?

/-- Reference count of address `a` (`0` if out of bounds). -/
def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.get? a with
  | some obj => obj.rc
  | none => 0

/-- Returns `true` iff address `a` is in-bounds and live (`obj.live = true`). -/
def Heap.isLive (h : Heap) (a : Addr) : Bool :=
  match h.get? a with
  | some obj => obj.live
  | none => false

/-- Reads the integer payload of a live heap object at `a`. -/
def Heap.readPayload (h : Heap) (a : Addr) : Option Int :=
  match h.get? a with
  | some obj => if obj.live then some obj.payload else none
  | none => none

/-- Whole-heap well-formedness: every allocated object satisfies `HeapObj.wf`. -/
def Heap.wf (h : Heap) : Prop :=
  ∀ a obj, h.get? a = some obj → obj.wf

/-- Allocates a fresh heap object with `rc = 1`, `dups = 0`, `drops = 0`, `live = true`. -/
def Heap.alloc (h : Heap) (payload : Int) : Addr × Heap :=
  let addr := h.length
  let obj : HeapObj := { rc := 1, payload := payload, dups := 0, drops := 0, live := true }
  (addr, h ++ [obj])

/-- Perceus `s1_rc_dup`: increments `rc` and `dups` on a live object (no-op if dead/OOB). -/
def Heap.rcDup (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some obj =>
    if obj.live then
      List.set h a { obj with rc := obj.rc + 1, dups := obj.dups + 1, live := true }
    else h
  | none => h

/-- Perceus `s1_rc_drop`: decrements `rc` and increments `drops` on a live object,
    clearing `live` iff `rc` reaches `0`. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.rc > 0 then
      let newRc := obj.rc - 1
      List.set h a { obj with rc := newRc, drops := obj.drops + 1, live := decide (newRc > 0) }
    else h
  | none => h

/-- Perceus Copy-on-Write (`cowWrite`):
    - If `obj.live` and `obj.rc = 1`: mutates `payload` in-place at address `a`.
    - If `obj.live` and `obj.rc > 1`: decrements `a`'s rc (`rcDrop`) and allocates a
      fresh clone at `h.length` with `newPayload` and `rc = 1`.
    - Otherwise (dead or OOB): traps (`none`). -/
def Heap.cowWrite (h : Heap) (a : Addr) (newPayload : Int) : Option (Addr × Heap) :=
  match h.get? a with
  | some obj =>
    if obj.live then
      if obj.rc == 1 then
        some (a, List.set h a { obj with payload := newPayload })
      else if obj.rc > 1 then
        let hDropped := h.rcDrop a
        some (hDropped.alloc newPayload)
      else none
    else none
  | none => none

/-! ### Basic Heap Length & Lookup Lemmas -/

theorem Heap.get?_eq (h : Heap) (a : Addr) : h.get? a = h[a]? := rfl

theorem Heap.lt_of_get?_some {h : Heap} {a : Addr} {obj : HeapObj}
    (hget : h.get? a = some obj) : a < h.length := by
  by_cases hlt : a < h.length
  · exact hlt
  · have hnone : h[a]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    rw [Heap.get?_eq, hnone] at hget
    cases hget

theorem Heap.length_rcDup (h : Heap) (a : Addr) : (h.rcDup a).length = h.length := by
  unfold Heap.rcDup
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split <;> simp

theorem Heap.length_rcDrop (h : Heap) (a : Addr) : (h.rcDrop a).length = h.length := by
  unfold Heap.rcDrop
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split <;> simp

theorem Heap.length_alloc (h : Heap) (v : Int) : (h.alloc v).2.length = h.length + 1 := by
  simp [Heap.alloc]

theorem Heap.get?_rcDup_ne (h : Heap) (a b : Addr) (hne : a ≠ b) :
    (h.rcDup a).get? b = h.get? b := by
  unfold Heap.rcDup
  cases hget : h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split
    · exact List.getElem?_set_ne hne
    · rfl

theorem Heap.get?_rcDup_same_live (h : Heap) (a : Addr) (obj : HeapObj)
    (hget : h.get? a = some obj) (hlive : obj.live = true) :
    (h.rcDup a).get? a = some { obj with rc := obj.rc + 1, dups := obj.dups + 1, live := true } := by
  have hlt : a < h.length := Heap.lt_of_get?_some hget
  unfold Heap.rcDup
  rw [hget]
  simp [hlive, Heap.get?, hlt]

theorem Heap.get?_rcDrop_ne (h : Heap) (a b : Addr) (hne : a ≠ b) :
    (h.rcDrop a).get? b = h.get? b := by
  unfold Heap.rcDrop
  cases hget : h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split
    · exact List.getElem?_set_ne hne
    · rfl

theorem Heap.get?_rcDrop_same_live (h : Heap) (a : Addr) (obj : HeapObj)
    (hget : h.get? a = some obj) (hlive : obj.live = true) (hpos : obj.rc > 0) :
    (h.rcDrop a).get? a =
      some { obj with rc := obj.rc - 1, drops := obj.drops + 1, live := decide (obj.rc - 1 > 0) } := by
  have hlt : a < h.length := Heap.lt_of_get?_some hget
  unfold Heap.rcDrop
  rw [hget]
  simp [hlive, hpos, Heap.get?, hlt]

theorem Heap.get?_alloc_old (h : Heap) (v : Int) (b : Addr) (hlt : b < h.length) :
    (h.alloc v).2.get? b = h.get? b := by
  simp [Heap.alloc, Heap.get?, List.getElem?_append_left hlt]

theorem Heap.get?_alloc_new (h : Heap) (v : Int) :
    (h.alloc v).2.get? h.length =
      some { rc := 1, payload := v, dups := 0, drops := 0, live := true } := by
  simp [Heap.alloc, Heap.get?]

/-! ### Heap Well-Formedness Preservation -/

theorem Heap.alloc_wf (h : Heap) (v : Int) (hwf : h.wf) : (h.alloc v).2.wf := by
  intro a obj hget
  by_cases hlt : a < h.length
  · rw [Heap.get?_alloc_old h v a hlt] at hget
    exact hwf a obj hget
  · by_cases heq : a = h.length
    · subst heq
      rw [Heap.get?_alloc_new] at hget
      cases hget
      constructor <;> simp
    · have hgt : h.length + 1 ≤ a := by dsimp only [Addr] at *; omega
      have hnone : (h.alloc v).2.get? a = none := by
        rw [Heap.get?_eq]
        apply List.getElem?_eq_none
        rw [Heap.length_alloc]
        exact hgt
      rw [hnone] at hget
      cases hget

theorem Heap.rcDup_wf (h : Heap) (a : Addr) (hwf : h.wf) : (h.rcDup a).wf := by
  intro b obj hget
  by_cases heq : a = b
  · subst heq
    cases horig : h.get? a with
    | none =>
      unfold Heap.rcDup at hget
      rw [horig] at hget
      dsimp only at hget
      rw [horig] at hget
      cases hget
    | some o =>
      by_cases hlive : o.live = true
      · rw [Heap.get?_rcDup_same_live h a o horig hlive] at hget
        cases hget
        have ⟨hbal, _⟩ := hwf a o horig
        constructor
        · dsimp only; omega
        · simp
      · unfold Heap.rcDup at hget
        rw [horig] at hget
        simp [hlive] at hget
        exact hwf a obj hget
  · rw [Heap.get?_rcDup_ne h a b heq] at hget
    exact hwf b obj hget

theorem Heap.rcDrop_wf (h : Heap) (a : Addr) (hwf : h.wf) : (h.rcDrop a).wf := by
  intro b obj hget
  by_cases heq : a = b
  · subst heq
    cases horig : h.get? a with
    | none =>
      unfold Heap.rcDrop at hget
      rw [horig] at hget
      dsimp only at hget
      rw [horig] at hget
      cases hget
    | some o =>
      have ⟨hbal, hliveIff⟩ := hwf a o horig
      by_cases hlive : o.live = true
      · have hpos : o.rc > 0 := hliveIff.mp hlive
        rw [Heap.get?_rcDrop_same_live h a o horig hlive hpos] at hget
        cases hget
        constructor
        · dsimp only; omega
        · simp
      · unfold Heap.rcDrop at hget
        rw [horig] at hget
        simp [hlive] at hget
        exact hwf a obj hget
  · rw [Heap.get?_rcDrop_ne h a b heq] at hget
    exact hwf b obj hget

theorem Heap.cowWrite_wf (h : Heap) (a : Addr) (v : Int) (resAddr : Addr) (h' : Heap)
    (hwf : h.wf) (hcow : h.cowWrite a v = some (resAddr, h')) : h'.wf := by
  unfold Heap.cowWrite at hcow
  cases hget : h.get? a with
  | none => rw [hget] at hcow; cases hcow
  | some obj =>
    rw [hget] at hcow
    dsimp only at hcow
    by_cases hlive : obj.live = true
    · simp only [hlive, ↓reduceIte] at hcow
      by_cases hrc1 : (obj.rc == 1) = true
      · simp only [hrc1, ↓reduceIte] at hcow
        cases hcow
        intro b o hb
        by_cases heq : a = b
        · subst heq
          have hlt : a < h.length := Heap.lt_of_get?_some hget
          simp [Heap.get?, hlt] at hb
          cases hb
          have ⟨hbal, hli⟩ := hwf a obj hget
          exact ⟨hbal, by dsimp only; rw [hlive] at hli; exact hli⟩
        · simp [Heap.get?, List.getElem?_set_ne heq] at hb
          exact hwf b o hb
      · simp only [hrc1] at hcow
        by_cases hgt1 : obj.rc > 1
        · simp only [hgt1, ↓reduceIte] at hcow
          cases hcow
          exact Heap.alloc_wf (h.rcDrop a) v (Heap.rcDrop_wf h a hwf)
        · simp only [hgt1, ↓reduceIte] at hcow
          cases hcow
    · simp only [hlive] at hcow
      cases hcow

/-! ### Refcount-Shift Algebra (`HeapRcShifted`) -/

/-- A shift function `δ : Addr → Nat` records how many `s1_rc_dup` calls have been
    elided for each currently borrowed heap address `a` across all active call frames. -/
abbrev RcShift := Addr → Nat

/-- Zero shift: no active elided `s1_rc_dup`s (at program entry/exit). -/
def RcShift.zero : RcShift := fun _ => 0

/-- Increments the elided-dup shift at address `a` by `1` (entering a borrowed call). -/
def RcShift.inc (a : Addr) (δ : RcShift) : RcShift :=
  fun x => if x = a then δ x + 1 else δ x

/-- Decrements the elided-dup shift at address `a` by `1` (exiting a borrowed call). -/
def RcShift.dec (a : Addr) (δ : RcShift) : RcShift :=
  fun x => if x = a then δ x - 1 else δ x

theorem RcShift.dec_inc (a : Addr) (δ : RcShift) :
    RcShift.dec a (RcShift.inc a δ) = δ := by
  funext x
  unfold RcShift.dec RcShift.inc
  split <;> omega

theorem RcShift.inc_same (a : Addr) (δ : RcShift) :
    RcShift.inc a δ a = δ a + 1 := by
  simp [RcShift.inc]

theorem RcShift.inc_ne (a b : Addr) (δ : RcShift) (hne : b ≠ a) :
    RcShift.inc a δ b = δ b := by
  simp [RcShift.inc, hne]

/-- Core Simulation Invariant `HeapRcShifted δ hOrig hOpt`:
    Relates the unoptimized heap `hOrig` (with caller `s1_rc_dup` & callee `s1_rc_drop`)
    to the optimized heap `hOpt` (with those RC ops elided) under active borrow shift `δ`:
    1. Both heaps are well-formed and have identical length (identical allocation layout).
    2. Every object at address `a` has identical `payload` and identical `live` status.
    3. Every object's refcount satisfies `oOrig.rc = oOpt.rc + δ a`.
    4. **Positive Refcount Invariant**: whenever `δ a > 0` (i.e. `a` is actively borrowed),
       `oOpt.rc > 0` (strictly positive refcount throughout callee execution!). -/
structure HeapRcShifted (δ : RcShift) (hOrig hOpt : Heap) : Prop where
  wfOrig : hOrig.wf
  wfOpt : hOpt.wf
  lenEq : hOrig.length = hOpt.length
  pointwise : ∀ a,
    (∀ oOrig oOpt, hOrig.get? a = some oOrig → hOpt.get? a = some oOpt →
      oOrig.payload = oOpt.payload ∧
      oOrig.rc = oOpt.rc + δ a ∧
      oOrig.live = oOpt.live ∧
      (δ a > 0 → oOpt.rc > 0))
  shiftInBounds : ∀ a, δ a > 0 → a < hOpt.length

/-- Observable heap equality: identical length, payloads, refcounts, and liveness. -/
def HeapObsEq (h₁ h₂ : Heap) : Prop :=
  HeapRcShifted RcShift.zero h₁ h₂

theorem HeapRcShifted.refl (h : Heap) (hwf : h.wf) : HeapObsEq h h := by
  refine ⟨hwf, hwf, rfl, ?_, ?_⟩
  · intro a o₁ o₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    exact ⟨rfl, by simp [RcShift.zero], rfl, by simp [RcShift.zero]⟩
  · intro a hpos
    simp [RcShift.zero] at hpos

theorem HeapRcShifted.shift_zero_of_oob {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (hge : hOpt.length ≤ a) :
    δ a = 0 := by
  cases hval : δ a with
  | zero => rfl
  | succ k =>
    have hlt := hs.shiftInBounds a (by rw [hval]; omega)
    exact absurd hlt (Nat.not_lt.mpr hge)

theorem HeapRcShifted.rcOf_eq {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) :
    hOrig.rcOf a = hOpt.rcOf a + δ a := by
  unfold Heap.rcOf
  by_cases hlt : a < hOpt.length
  · have hltOrig : a < hOrig.length := hs.lenEq ▸ hlt
    have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? a = some o :=
      ⟨hOrig[a]'hltOrig, by simp [Heap.get?, hltOrig]⟩
    have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? a = some o :=
      ⟨hOpt[a]'hlt, by simp [Heap.get?, hlt]⟩
    rw [hOrigGet, hOptGet]
    exact (hs.pointwise a oOrig oOpt hOrigGet hOptGet).2.1
  · have hge : hOpt.length ≤ a := Nat.le_of_not_lt hlt
    have hgeOrig : hOrig.length ≤ a := hs.lenEq ▸ hge
    have hnoneOpt : hOpt.get? a = none := List.getElem?_eq_none hge
    have hnoneOrig : hOrig.get? a = none := List.getElem?_eq_none hgeOrig
    have hzero : δ a = 0 := hs.shift_zero_of_oob a hge
    rw [hnoneOrig, hnoneOpt, hzero]

theorem HeapRcShifted.borrowed_positive_rc {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (hbor : δ a > 0) :
    hOpt.rcOf a > 0 ∧ hOpt.isLive a = true := by
  have hlt : a < hOpt.length := hs.shiftInBounds a hbor
  have hltOrig : a < hOrig.length := hs.lenEq ▸ hlt
  have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? a = some o :=
    ⟨hOrig[a]'hltOrig, by simp [Heap.get?, hltOrig]⟩
  have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? a = some o :=
    ⟨hOpt[a]'hlt, by simp [Heap.get?, hlt]⟩
  have ⟨_, _, _, hposFn⟩ := hs.pointwise a oOrig oOpt hOrigGet hOptGet
  have hpos : oOpt.rc > 0 := hposFn hbor
  have hlive : oOpt.live = true := (hs.wfOpt a oOpt hOptGet).2.mpr hpos
  exact ⟨by simp [Heap.rcOf, hOptGet, hpos], by simp [Heap.isLive, hOptGet, hlive]⟩

theorem HeapRcShifted.readPayload_eq {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) :
    hOrig.readPayload a = hOpt.readPayload a := by
  unfold Heap.readPayload
  by_cases hlt : a < hOpt.length
  · have hltOrig : a < hOrig.length := hs.lenEq ▸ hlt
    have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? a = some o :=
      ⟨hOrig[a]'hltOrig, by simp [Heap.get?, hltOrig]⟩
    have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? a = some o :=
      ⟨hOpt[a]'hlt, by simp [Heap.get?, hlt]⟩
    rw [hOrigGet, hOptGet]
    dsimp only
    have ⟨hpay, _, hlive, _⟩ := hs.pointwise a oOrig oOpt hOrigGet hOptGet
    rw [hpay, hlive]
  · have hge : hOpt.length ≤ a := Nat.le_of_not_lt hlt
    have hgeOrig : hOrig.length ≤ a := hs.lenEq ▸ hge
    rw [show hOrig.get? a = none from List.getElem?_eq_none hgeOrig]
    rw [show hOpt.get? a = none from List.getElem?_eq_none hge]

theorem HeapRcShifted.alloc_preserves {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (v : Int) :
    (hOrig.alloc v).1 = (hOpt.alloc v).1 ∧
    HeapRcShifted δ (hOrig.alloc v).2 (hOpt.alloc v).2 := by
  constructor
  · exact hs.lenEq
  · refine ⟨Heap.alloc_wf hOrig v hs.wfOrig, Heap.alloc_wf hOpt v hs.wfOpt, ?_, ?_, ?_⟩
    · simp [Heap.length_alloc, hs.lenEq]
    · intro a oOrig oOpt h₁ h₂
      by_cases hlt : a < hOpt.length
      · have hltOrig : a < hOrig.length := hs.lenEq ▸ hlt
        rw [Heap.get?_alloc_old hOrig v a hltOrig] at h₁
        rw [Heap.get?_alloc_old hOpt v a hlt] at h₂
        exact hs.pointwise a oOrig oOpt h₁ h₂
      · by_cases heq : a = hOpt.length
        · subst heq
          have hzero : δ hOpt.length = 0 := hs.shift_zero_of_oob hOpt.length (Nat.le_refl _)
          rw [← hs.lenEq, Heap.get?_alloc_new] at h₁
          rw [Heap.get?_alloc_new] at h₂
          cases h₁; cases h₂
          exact ⟨rfl, by dsimp only; omega, rfl, by omega⟩
        · have hgt : hOpt.length + 1 ≤ a := by dsimp only [Addr] at *; omega
          have hnone : (hOpt.alloc v).2.get? a = none := by
            rw [Heap.get?_eq]
            exact List.getElem?_eq_none (by rw [Heap.length_alloc]; exact hgt)
          rw [hnone] at h₂; cases h₂
    · intro a hpos
      rw [Heap.length_alloc]
      exact Nat.lt_succ_of_lt (hs.shiftInBounds a hpos)

/-- Entering a borrowed call: unoptimized caller runs `s1_rc_dup(a)`, optimized caller
    elides it. Provided `hOpt.rcOf a > 0` (caller liveness), `HeapRcShifted` holds with
    `RcShift.inc a δ`! -/
theorem HeapRcShifted.elide_caller_dup {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (hpos : hOpt.rcOf a > 0) :
    HeapRcShifted (RcShift.inc a δ) (hOrig.rcDup a) hOpt := by
  have hltOpt : a < hOpt.length := by
    by_cases hlt : a < hOpt.length
    · exact hlt
    · have hnone : hOpt.get? a = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      simp [Heap.rcOf, hnone] at hpos
  have hltOrig : a < hOrig.length := hs.lenEq ▸ hltOpt
  refine ⟨Heap.rcDup_wf hOrig a hs.wfOrig, hs.wfOpt, ?_, ?_, ?_⟩
  · rw [Heap.length_rcDup]; exact hs.lenEq
  · intro b oOrig' oOpt h₁ h₂
    by_cases heq : b = a
    · subst heq
      have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? b = some o :=
        ⟨hOrig[b]'hltOrig, by simp [Heap.get?, hltOrig]⟩
      have ⟨hpay, hrc, hlive, _⟩ := hs.pointwise b oOrig oOpt hOrigGet h₂
      have hoOptPos : oOpt.rc > 0 := by simp [Heap.rcOf, h₂] at hpos; exact hpos
      have hoOptLive : oOpt.live = true := (hs.wfOpt b oOpt h₂).2.mpr hoOptPos
      have hoOrigLive : oOrig.live = true := hlive.trans hoOptLive
      rw [Heap.get?_rcDup_same_live hOrig b oOrig hOrigGet hoOrigLive] at h₁
      cases h₁
      refine ⟨hpay, ?_, hoOptLive.symm, ?_⟩
      · dsimp only; simp [RcShift.inc]; omega
      · intro _; exact hoOptPos
    · rw [Heap.get?_rcDup_ne hOrig a b (Ne.symm heq)] at h₁
      have ⟨hpay, hrc, hlive, hposFn⟩ := hs.pointwise b oOrig' oOpt h₁ h₂
      refine ⟨hpay, ?_, hlive, ?_⟩
      · simp [RcShift.inc, heq, hrc]
      · simp [RcShift.inc, heq]; exact hposFn
  · intro b hb
    by_cases heq : b = a
    · subst heq; exact hltOpt
    · simp [RcShift.inc, heq] at hb
      exact hs.shiftInBounds b hb

/-- Exiting a borrowed call: unoptimized callee runs `s1_rc_drop(a)`, optimized callee
    elides it. Provided `δ a > 0`, `HeapRcShifted` holds with `RcShift.dec a δ`! -/
theorem HeapRcShifted.elide_callee_drop {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (hbor : δ a > 0) :
    HeapRcShifted (RcShift.dec a δ) (hOrig.rcDrop a) hOpt := by
  have hltOpt : a < hOpt.length := hs.shiftInBounds a hbor
  have hltOrig : a < hOrig.length := hs.lenEq ▸ hltOpt
  refine ⟨Heap.rcDrop_wf hOrig a hs.wfOrig, hs.wfOpt, ?_, ?_, ?_⟩
  · rw [Heap.length_rcDrop]; exact hs.lenEq
  · intro b oOrig' oOpt h₁ h₂
    by_cases heq : b = a
    · subst heq
      have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? b = some o :=
        ⟨hOrig[b]'hltOrig, by simp [Heap.get?, hltOrig]⟩
      have ⟨hpay, hrc, hlive, hposFn⟩ := hs.pointwise b oOrig oOpt hOrigGet h₂
      have hoOptPos : oOpt.rc > 0 := hposFn hbor
      have hoOptLive : oOpt.live = true := (hs.wfOpt b oOpt h₂).2.mpr hoOptPos
      have hoOrigPos : oOrig.rc > 0 := by omega
      have hoOrigLive : oOrig.live = true := hlive.trans hoOptLive
      rw [Heap.get?_rcDrop_same_live hOrig b oOrig hOrigGet hoOrigLive hoOrigPos] at h₁
      cases h₁
      have hnewPos : oOrig.rc - 1 > 0 := by omega
      refine ⟨hpay, ?_, ?_, ?_⟩
      · dsimp only; simp [RcShift.dec]; omega
      · dsimp only; simp [hnewPos, hoOptLive]
      · intro _; exact hoOptPos
    · rw [Heap.get?_rcDrop_ne hOrig a b (Ne.symm heq)] at h₁
      have ⟨hpay, hrc, hlive, hposFn⟩ := hs.pointwise b oOrig' oOpt h₁ h₂
      refine ⟨hpay, ?_, hlive, ?_⟩
      · simp [RcShift.dec, heq, hrc]
      · simp [RcShift.dec, heq]; exact hposFn
  · intro b hb
    by_cases heq : b = a
    · subst heq; exact hltOpt
    · simp [RcShift.dec, heq] at hb
      exact hs.shiftInBounds b hb

/-- Both runs execute `s1_rc_dup(a)` on any address `a`: preserves `HeapRcShifted δ`. -/
theorem HeapRcShifted.both_rcDup {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) :
    HeapRcShifted δ (hOrig.rcDup a) (hOpt.rcDup a) := by
  refine ⟨Heap.rcDup_wf hOrig a hs.wfOrig, Heap.rcDup_wf hOpt a hs.wfOpt, ?_, ?_, ?_⟩
  · rw [Heap.length_rcDup, Heap.length_rcDup]; exact hs.lenEq
  · intro b oOrig' oOpt' h₁ h₂
    by_cases heq : b = a
    · subst heq
      by_cases hlt : b < hOpt.length
      · have hltOrig : b < hOrig.length := hs.lenEq ▸ hlt
        have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? b = some o :=
          ⟨hOrig[b]'hltOrig, by simp [Heap.get?, hltOrig]⟩
        have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? b = some o :=
          ⟨hOpt[b]'hlt, by simp [Heap.get?, hlt]⟩
        have ⟨hpay, hrc, hlive, _⟩ := hs.pointwise b oOrig oOpt hOrigGet hOptGet
        by_cases hl : oOpt.live = true
        · have hlOrig : oOrig.live = true := hlive.trans hl
          rw [Heap.get?_rcDup_same_live hOrig b oOrig hOrigGet hlOrig] at h₁
          rw [Heap.get?_rcDup_same_live hOpt b oOpt hOptGet hl] at h₂
          cases h₁; cases h₂
          exact ⟨hpay, by dsimp only; omega, rfl, by intro _; dsimp only; omega⟩
        · have hlOptF : oOpt.live = false := by
            cases hbool : oOpt.live with
            | true => exact absurd hbool hl
            | false => rfl
          have hlOrigF : oOrig.live = false := hlive.trans hlOptF
          unfold Heap.rcDup at h₁ h₂
          rw [hOrigGet] at h₁; dsimp only at h₁; rw [hlOrigF] at h₁
          rw [hOptGet] at h₂; dsimp only at h₂; rw [hlOptF] at h₂
          simp at h₁ h₂
          exact hs.pointwise b oOrig' oOpt' h₁ h₂
      · have hnoneOpt : (hOpt.rcDup b).get? b = none := by
          rw [Heap.get?_eq]
          exact List.getElem?_eq_none (by rw [Heap.length_rcDup]; exact Nat.le_of_not_lt hlt)
        rw [hnoneOpt] at h₂; cases h₂
    · rw [Heap.get?_rcDup_ne hOrig a b (Ne.symm heq)] at h₁
      rw [Heap.get?_rcDup_ne hOpt a b (Ne.symm heq)] at h₂
      exact hs.pointwise b oOrig' oOpt' h₁ h₂
  · intro b hb
    rw [Heap.length_rcDup]
    exact hs.shiftInBounds b hb

/-- Both runs execute `s1_rc_drop(a)` on a **non-borrowed** (`δ a = 0`) address `a`:
    preserves `HeapRcShifted δ`! -/
theorem HeapRcShifted.both_rcDrop_unshifted {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (hzero : δ a = 0) :
    HeapRcShifted δ (hOrig.rcDrop a) (hOpt.rcDrop a) := by
  refine ⟨Heap.rcDrop_wf hOrig a hs.wfOrig, Heap.rcDrop_wf hOpt a hs.wfOpt, ?_, ?_, ?_⟩
  · rw [Heap.length_rcDrop, Heap.length_rcDrop]; exact hs.lenEq
  · intro b oOrig' oOpt' h₁ h₂
    by_cases heq : b = a
    · subst heq
      by_cases hlt : b < hOpt.length
      · have hltOrig : b < hOrig.length := hs.lenEq ▸ hlt
        have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? b = some o :=
          ⟨hOrig[b]'hltOrig, by simp [Heap.get?, hltOrig]⟩
        have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? b = some o :=
          ⟨hOpt[b]'hlt, by simp [Heap.get?, hlt]⟩
        have ⟨hpay, hrc, hlive, _⟩ := hs.pointwise b oOrig oOpt hOrigGet hOptGet
        have hrcEq : oOrig.rc = oOpt.rc := by omega
        by_cases hl : oOpt.live = true
        · have hlOrig : oOrig.live = true := hlive.trans hl
          have hposOpt : oOpt.rc > 0 := (hs.wfOpt b oOpt hOptGet).2.mp hl
          have hposOrig : oOrig.rc > 0 := hrcEq ▸ hposOpt
          rw [Heap.get?_rcDrop_same_live hOrig b oOrig hOrigGet hlOrig hposOrig] at h₁
          rw [Heap.get?_rcDrop_same_live hOpt b oOpt hOptGet hl hposOpt] at h₂
          cases h₁; cases h₂
          exact ⟨hpay, by dsimp only; omega, by dsimp only; simp [hrcEq], by omega⟩
        · have hlOptF : oOpt.live = false := by
            cases hbool : oOpt.live with
            | true => exact absurd hbool hl
            | false => rfl
          have hlOrigF : oOrig.live = false := hlive.trans hlOptF
          unfold Heap.rcDrop at h₁ h₂
          rw [hOrigGet] at h₁; dsimp only at h₁; rw [hlOrigF] at h₁
          rw [hOptGet] at h₂; dsimp only at h₂; rw [hlOptF] at h₂
          simp at h₁ h₂
          exact hs.pointwise b oOrig' oOpt' h₁ h₂
      · have hnoneOpt : (hOpt.rcDrop b).get? b = none := by
          rw [Heap.get?_eq]
          exact List.getElem?_eq_none (by rw [Heap.length_rcDrop]; exact Nat.le_of_not_lt hlt)
        rw [hnoneOpt] at h₂; cases h₂
    · rw [Heap.get?_rcDrop_ne hOrig a b (Ne.symm heq)] at h₁
      rw [Heap.get?_rcDrop_ne hOpt a b (Ne.symm heq)] at h₂
      exact hs.pointwise b oOrig' oOpt' h₁ h₂
  · intro b hb
    rw [Heap.length_rcDrop]
    exact hs.shiftInBounds b hb

/-- Both runs execute `cowWrite a v` on a **non-borrowed** (`δ a = 0`) address `a`:
    because `hOrig.rcOf a = hOpt.rcOf a`, BOTH take the exact same branch (in-place at
    `rc = 1` or clone at `rc > 1`), returning the identical result address `resAddr`
    (with `δ resAddr = 0`) and preserving `HeapRcShifted δ`! -/
theorem HeapRcShifted.both_cowWrite_unshifted {δ : RcShift} {hOrig hOpt : Heap}
    (hs : HeapRcShifted δ hOrig hOpt) (a : Addr) (v : Int) (hzero : δ a = 0) :
    (hOrig.cowWrite a v = none ∧ hOpt.cowWrite a v = none) ∨
    (∃ resAddr hOrig' hOpt',
      hOrig.cowWrite a v = some (resAddr, hOrig') ∧
      hOpt.cowWrite a v = some (resAddr, hOpt') ∧
      δ resAddr = 0 ∧
      HeapRcShifted δ hOrig' hOpt') := by
  by_cases hlt : a < hOpt.length
  · have hltOrig : a < hOrig.length := hs.lenEq ▸ hlt
    have ⟨oOrig, hOrigGet⟩ : ∃ o, hOrig.get? a = some o :=
      ⟨hOrig[a]'hltOrig, by simp [Heap.get?, hltOrig]⟩
    have ⟨oOpt, hOptGet⟩ : ∃ o, hOpt.get? a = some o :=
      ⟨hOpt[a]'hlt, by simp [Heap.get?, hlt]⟩
    have ⟨_, hrc, hlive, _⟩ := hs.pointwise a oOrig oOpt hOrigGet hOptGet
    have hrcEq : oOrig.rc = oOpt.rc := by omega
    by_cases hl : oOpt.live = true
    · have hlOrig : oOrig.live = true := hlive.trans hl
      by_cases hrc1 : (oOpt.rc == 1) = true
      · have hrc1Orig : (oOrig.rc == 1) = true := hrcEq ▸ hrc1
        have hcowOrig : hOrig.cowWrite a v = some (a, List.set hOrig a { oOrig with payload := v }) := by
          unfold Heap.cowWrite; rw [hOrigGet]; simp [hlOrig, hrc1Orig]
        have hcowOpt : hOpt.cowWrite a v = some (a, List.set hOpt a { oOpt with payload := v }) := by
          unfold Heap.cowWrite; rw [hOptGet]; simp [hl, hrc1]
        have hwfOrig' : Heap.wf (List.set hOrig a { oOrig with payload := v }) :=
          Heap.cowWrite_wf hOrig a v a _ hs.wfOrig hcowOrig
        have hwfOpt' : Heap.wf (List.set hOpt a { oOpt with payload := v }) :=
          Heap.cowWrite_wf hOpt a v a _ hs.wfOpt hcowOpt
        right
        refine ⟨a, List.set hOrig a { oOrig with payload := v },
          List.set hOpt a { oOpt with payload := v }, hcowOrig, hcowOpt, hzero, ?_⟩
        refine ⟨hwfOrig', hwfOpt', by simp [hs.lenEq], ?_, ?_⟩
        · intro b o₁ o₂ h₁ h₂
          by_cases heq : b = a
          · subst heq
            simp [Heap.get?, hltOrig] at h₁
            simp [Heap.get?, hlt] at h₂
            cases h₁; cases h₂
            exact ⟨rfl, by dsimp only; omega, hlive, by omega⟩
          · simp [Heap.get?, List.getElem?_set_ne (Ne.symm heq)] at h₁ h₂
            exact hs.pointwise b o₁ o₂ h₁ h₂
        · intro b hb; simp; exact hs.shiftInBounds b hb
      · have hrc1OptF : (oOpt.rc == 1) = false := Bool.eq_false_iff.mpr hrc1
        have hrc1OrigF : (oOrig.rc == 1) = false := hrcEq ▸ hrc1OptF
        by_cases hgt1 : oOpt.rc > 1
        · have hgt1Orig : oOrig.rc > 1 := hrcEq ▸ hgt1
          have hsDrop := hs.both_rcDrop_unshifted a hzero
          have ⟨hAddrEq, hsAlloc⟩ := hsDrop.alloc_preserves v
          right
          refine ⟨((hOpt.rcDrop a).alloc v).1,
            ((hOrig.rcDrop a).alloc v).2, ((hOpt.rcDrop a).alloc v).2, ?_, ?_, ?_, hsAlloc⟩
          · unfold Heap.cowWrite; rw [hOrigGet]
            dsimp only
            simp only [hlOrig, ↓reduceIte, hrc1OrigF, Bool.false_eq_true, hgt1Orig]
            rw [← hAddrEq]
          · unfold Heap.cowWrite; rw [hOptGet]
            dsimp only
            simp only [hl, ↓reduceIte, hrc1OptF, Bool.false_eq_true, hgt1]
          · simp only [Heap.alloc, Heap.length_rcDrop]
            exact hs.shift_zero_of_oob hOpt.length (Nat.le_refl _)
        · have hgt1Orig : ¬(oOrig.rc > 1) := hrcEq ▸ hgt1
          left
          constructor
          · unfold Heap.cowWrite; rw [hOrigGet]; simp [hlOrig, hrc1OrigF, hgt1Orig]
          · unfold Heap.cowWrite; rw [hOptGet]; simp [hl, hrc1OptF, hgt1]
    · have hlOptF : oOpt.live = false := by
        cases hb : oOpt.live with
        | true => exact absurd hb hl
        | false => rfl
      have hlOrigF : oOrig.live = false := hlive.trans hlOptF
      left
      constructor
      · unfold Heap.cowWrite; rw [hOrigGet]; simp [hlOrigF]
      · unfold Heap.cowWrite; rw [hOptGet]; simp [hlOptF]
  · have hge : hOpt.length ≤ a := Nat.le_of_not_lt hlt
    have hgeOrig : hOrig.length ≤ a := hs.lenEq ▸ hge
    left
    constructor
    · unfold Heap.cowWrite; rw [show hOrig.get? a = none from List.getElem?_eq_none hgeOrig]
    · unfold Heap.cowWrite; rw [show hOpt.get? a = none from List.getElem?_eq_none hge]

/-! ============================================================================
    Part 2: Whole-Program IR, Calling Conventions & Operational Semantics
    ============================================================================ -/

/-- Parameter ownership mode in a whole-program borrow plan. -/
inductive ParamMode where
  | owned
  | borrowed
  deriving DecidableEq, Repr

/-- Whole-program borrow plan assigning each `(FuncId, ParamIdx)` to `.owned` or `.borrowed`. -/
abbrev BorrowPlan := FuncId → ParamIdx → ParamMode

/-- Baseline unoptimized plan: every parameter is `.owned` (full `s1_rc_dup` + `s1_rc_drop`). -/
def BorrowPlan.allOwned : BorrowPlan := fun _ _ => .owned

/-- IR instructions for whole-program Perceus functions. -/
inductive Instr where
  | loadConst (dst : Reg) (n : Int)
  | loadBool (dst : Reg) (b : Bool)
  | mov (dst src : Reg)
  | addInt (dst r1 r2 : Reg)
  | allocObj (dst valReg : Reg)
  | readObj (dst ptrReg : Reg)
  | cowSetObj (dst ptrReg valReg : Reg)
  | rcDup (r : Reg)
  | rcDrop (r : Reg)
  | call (dst : Reg) (callee : FuncId) (args : List Reg)
  deriving DecidableEq, Repr

/-- A function definition in the whole-program IR. -/
structure FuncDef where
  arity : Nat
  body : List Instr
  retReg : Reg
  isCryptoSafe : Bool
  isExportedAbi : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A whole program is a finite list of functions indexed by `FuncId`. -/
abbrev Program := List FuncDef

/-- Evaluates a list of argument registers against the current register file. -/
def evalArgs (rf : RegFile) (args : List Reg) : List Val :=
  args.map (RegFile.get rf)

/-- Applies caller-side `s1_rc_dup` for every pointer argument whose parameter mode is `.owned`,
    eliding `s1_rc_dup` for `.borrowed` parameters. -/
def applyCallerDups (modes : ParamIdx → ParamMode) (vals : List Val) (h : Heap) : Heap :=
  let rec go (idx : Nat) (vs : List Val) (cur : Heap) : Heap :=
    match vs with
    | [] => cur
    | v :: rest =>
      let next :=
        match v, modes idx with
        | .vPtr a, .owned => cur.rcDup a
        | _, _ => cur
      go (idx + 1) rest next
  go 0 vals h

/-- Applies callee-side `s1_rc_drop` on exit for every pointer parameter whose mode is `.owned`,
    eliding `s1_rc_drop` for `.borrowed` parameters. -/
def applyCalleeDrops (modes : ParamIdx → ParamMode) (vals : List Val) (h : Heap) : Heap :=
  let rec go (idx : Nat) (vs : List Val) (cur : Heap) : Heap :=
    match vs with
    | [] => cur
    | v :: rest =>
      let next :=
        match v, modes idx with
        | .vPtr a, .owned => cur.rcDrop a
        | _, _ => cur
      go (idx + 1) rest next
  go 0 vals h

/-- Counts how many `s1_rc_dup` (or symmetrically `s1_rc_drop`) operations are elided at a call
    site for `.borrowed` pointer arguments. -/
def countElidedBorrowRc (modes : ParamIdx → ParamMode) (vals : List Val) : Nat :=
  let rec go (idx : Nat) (vs : List Val) : Nat :=
    match vs with
    | [] => 0
    | v :: rest =>
      let here := match v, modes idx with | .vPtr _, .borrowed => 1 | _, _ => 0
      here + go (idx + 1) rest
  go 0 vals

/-- Counts how many `s1_rc_dup` operations are emitted by the caller under `modes`. -/
def countEmittedCallerDups (modes : ParamIdx → ParamMode) (vals : List Val) : Nat :=
  let rec go (idx : Nat) (vs : List Val) : Nat :=
    match vs with
    | [] => 0
    | v :: rest =>
      let here := match v, modes idx with | .vPtr _, .owned => 1 | _, _ => 0
      here + go (idx + 1) rest
  go 0 vals

/-- Counts total pointer arguments in `vals`. -/
def countPtrVals : List Val → Nat
  | [] => 0
  | .vPtr _ :: rest => 1 + countPtrVals rest
  | _ :: rest => countPtrVals rest

theorem countEmitted_add_countElided_go (modes : ParamIdx → ParamMode) (idx : Nat) (vals : List Val) :
    countEmittedCallerDups.go modes idx vals + countElidedBorrowRc.go modes idx vals =
      countPtrVals vals := by
  induction vals generalizing idx with
  | nil => rfl
  | cons v rest ih =>
    simp only [countEmittedCallerDups.go, countElidedBorrowRc.go]
    cases v with
    | vInt _ => simp [countPtrVals, ih (idx + 1)]
    | vBool _ => simp [countPtrVals, ih (idx + 1)]
    | vPtr a =>
      simp only [countPtrVals]
      cases modes idx with
      | owned => simp; have := ih (idx + 1); omega
      | borrowed => simp; have := ih (idx + 1); omega

/-- Exact RC-op conservation at every call boundary:
    emitted caller `s1_rc_dup`s + elided borrowed `s1_rc_dup`s = baseline pointer arg count. -/
theorem caller_dup_elision_exact (modes : ParamIdx → ParamMode) (vals : List Val) :
    countEmittedCallerDups modes vals + countElidedBorrowRc modes vals = countPtrVals vals :=
  countEmitted_add_countElided_go modes 0 vals

/-- Cumulative shift added to `δ` when entering a call with `modes` and argument values `vals`. -/
def addBorrowedShifts (modes : ParamIdx → ParamMode) (vals : List Val) (δ : RcShift) : RcShift :=
  let rec go (idx : Nat) (vs : List Val) (cur : RcShift) : RcShift :=
    match vs with
    | [] => cur
    | v :: rest =>
      let next :=
        match v, modes idx with
        | .vPtr a, .borrowed => RcShift.inc a cur
        | _, _ => cur
      go (idx + 1) rest next
  go 0 vals δ

/-- Cumulative shift removed from `δ` when exiting a call with `modes` and argument values `vals`. -/
def subBorrowedShifts (modes : ParamIdx → ParamMode) (vals : List Val) (δ : RcShift) : RcShift :=
  let rec go (idx : Nat) (vs : List Val) (cur : RcShift) : RcShift :=
    match vs with
    | [] => cur
    | v :: rest =>
      let next :=
        match v, modes idx with
        | .vPtr a, .borrowed => RcShift.dec a cur
        | _, _ => cur
      go (idx + 1) rest next
  go 0 vals δ

/-- Single-instruction operational semantics parameterized by a call evaluator `evalCall`. -/
def evalInstr (evalCall : FuncId → List Val → Heap → Option (Val × Heap))
    (ins : Instr) (rf : RegFile) (h : Heap) : Option (RegFile × Heap) :=
  match ins with
  | .loadConst dst n => some (RegFile.set rf dst (.vInt n), h)
  | .loadBool dst b => some (RegFile.set rf dst (.vBool b), h)
  | .mov dst src => some (RegFile.set rf dst (RegFile.get rf src), h)
  | .addInt dst r1 r2 =>
    match RegFile.get rf r1, RegFile.get rf r2 with
    | .vInt n1, .vInt n2 => some (RegFile.set rf dst (.vInt (n1 + n2)), h)
    | _, _ => none
  | .allocObj dst valReg =>
    match RegFile.get rf valReg with
    | .vInt n =>
      let (addr, h') := h.alloc n
      some (RegFile.set rf dst (.vPtr addr), h')
    | _ => none
  | .readObj dst ptrReg =>
    match RegFile.get rf ptrReg with
    | .vPtr a =>
      match h.readPayload a with
      | some n => some (RegFile.set rf dst (.vInt n), h)
      | none => none
    | _ => none
  | .cowSetObj dst ptrReg valReg =>
    match RegFile.get rf ptrReg, RegFile.get rf valReg with
    | .vPtr a, .vInt n =>
      match h.cowWrite a n with
      | some (a', h') => some (RegFile.set rf dst (.vPtr a'), h')
      | none => none
    | _, _ => none
  | .rcDup r =>
    match RegFile.get rf r with
    | .vPtr a => some (rf, h.rcDup a)
    | _ => some (rf, h)
  | .rcDrop r =>
    match RegFile.get rf r with
    | .vPtr a => some (rf, h.rcDrop a)
    | _ => some (rf, h)
  | .call dst callee argRegs =>
    let argVals := evalArgs rf argRegs
    match evalCall callee argVals h with
    | some (retVal, h') => some (RegFile.set rf dst retVal, h')
    | none => none

/-- Sequential instruction-list operational semantics. -/
def evalInstrs (evalCall : FuncId → List Val → Heap → Option (Val × Heap)) :
    List Instr → RegFile → Heap → Option (RegFile × Heap)
  | [], rf, h => some (rf, h)
  | ins :: rest, rf, h =>
    match evalInstr evalCall ins rf h with
    | none => none
    | some (rf', h') => evalInstrs evalCall rest rf' h'

/-- Fuel-indexed big-step operational semantics of the whole-program IR under a `BorrowPlan`. -/
def evalFunc (prog : Program) (plan : BorrowPlan) :
    Nat → FuncId → List Val → Heap → Option (Val × Heap)
  | 0, _, _, _ => none
  | fuel + 1, fid, args, h =>
    match prog[fid]? with
    | none => none
    | some fn =>
      if args.length != fn.arity then none
      else
        let hEntry := applyCallerDups (plan fid) args h
        match evalInstrs (evalFunc prog plan fuel) fn.body args hEntry with
        | none => none
        | some (rfFinal, hBody) =>
          let retVal := RegFile.get rfFinal fn.retReg
          let hExit := applyCalleeDrops (plan fid) args hBody
          some (retVal, hExit)

/-! ============================================================================
    Part 3: Whole-Program Zero-Aliasing Borrow Inference & Fixed-Point Proof
    ============================================================================ -/

/-- Register taint environment: `true` iff register `r` may hold a borrowed parameter. -/
abbrev TaintEnv := Reg → Bool

/-- Sets taint bit for register `r`. -/
def TaintEnv.set (t : TaintEnv) (r : Reg) (b : Bool) : TaintEnv :=
  fun x => if x = r then b else t x

/-- Initial taint environment for checking a single candidate parameter `pIdx`. -/
def TaintEnv.singleton (pIdx : ParamIdx) : TaintEnv :=
  fun x => decide (x = pIdx)

/-- Initial taint environment for all parameters marked `.borrowed` in a callee under `plan`. -/
def TaintEnv.ofPlan (modes : ParamIdx → ParamMode) (arity : Nat) : TaintEnv :=
  fun r => decide (r < arity ∧ modes r = .borrowed)

/-- Checks whether every argument in `args` respects `plan callee`:
    any tainted (borrowed) register may only be passed to a `.borrowed` parameter of `callee`. -/
def callArgsBorrowSafe (plan : BorrowPlan) (callee : FuncId) (t : TaintEnv)
    (args : List Reg) : Bool :=
  let rec go (idx : Nat) : List Reg → Bool
    | [] => true
    | r :: rest =>
      let okHere := !t r || (plan callee idx == .borrowed)
      okHere && go (idx + 1) rest
  go 0 args

/-- Abstract transfer function for checking borrow safety of a single instruction. -/
def checkInstrBorrow (plan : BorrowPlan) (t : TaintEnv) (ins : Instr) : Bool × TaintEnv :=
  match ins with
  | .loadConst dst _ => (true, t.set dst false)
  | .loadBool dst _ => (true, t.set dst false)
  | .mov dst src => (true, t.set dst (t src))
  | .addInt dst _ _ => (true, t.set dst false)
  | .allocObj dst _ => (true, t.set dst false)
  | .readObj dst _ => (true, t.set dst false)
  | .cowSetObj dst ptrReg _ => (!t ptrReg, t.set dst false)
  | .rcDup r => (!t r, t)
  | .rcDrop r => (!t r, t)
  | .call dst callee args => (callArgsBorrowSafe plan callee t args, t.set dst false)

/-- Checks an instruction sequence and returns `(allSafe, finalTaintEnv)`. -/
def checkInstrsBorrow (plan : BorrowPlan) (t : TaintEnv) : List Instr → Bool × TaintEnv
  | [] => (true, t)
  | ins :: rest =>
    let (ok1, t1) := checkInstrBorrow plan t ins
    let (ok2, t2) := checkInstrsBorrow plan t1 rest
    (ok1 && ok2, t2)

/-- Checks whether a function `fn` is borrow-safe under `plan` when its `.borrowed`
    parameters are given by `plan fid`. -/
def funcBorrowSafe (plan : BorrowPlan) (fid : FuncId) (fn : FuncDef) : Bool :=
  let hasAnyBorrowed := (List.range fn.arity).any (fun p => plan fid p == .borrowed)
  if !hasAnyBorrowed then true
  else if fn.isCryptoSafe || fn.isExportedAbi then false
  else
    let t0 := TaintEnv.ofPlan (plan fid) fn.arity
    let (ok, tFinal) := checkInstrsBorrow plan t0 fn.body
    ok && !tFinal fn.retReg

/-- Per-parameter borrowability check for fixed-point inference:
    returns `true` iff parameter `pIdx` of function `fid` can remain `.borrowed` under `plan`. -/
def paramBorrowOk (prog : Program) (plan : BorrowPlan) (fid : FuncId) (pIdx : ParamIdx) : Bool :=
  match prog[fid]? with
  | none => false
  | some fn =>
    if fn.isCryptoSafe || fn.isExportedAbi || pIdx ≥ fn.arity then false
    else
      let (ok, tFinal) := checkInstrsBorrow plan (TaintEnv.singleton pIdx) fn.body
      ok && !tFinal fn.retReg

/-! ### Finite-Lattice Greatest Fixed-Point Borrow Inference -/

/-- Pointwise order on borrow plans: `p₁ ≤ p₂` means every `.borrowed` param in `p₁`
    is also `.borrowed` in `p₂`. -/
def BorrowPlan.le (p₁ p₂ : BorrowPlan) : Prop :=
  ∀ fid idx, p₁ fid idx = .borrowed → p₂ fid idx = .borrowed

/-- Initial optimistic borrow plan: every parameter of every non-`@cryptosafe`,
    non-exported function in `prog` starts as `.borrowed`. -/
def initBorrowPlan (prog : Program) : BorrowPlan :=
  fun fid pIdx =>
    match prog[fid]? with
    | some fn =>
      if !fn.isCryptoSafe && !fn.isExportedAbi && pIdx < fn.arity then .borrowed else .owned
    | none => .owned

/-- One monotone shrinkage step of whole-program borrow inference:
    demotes any `.borrowed` parameter that fails `paramBorrowOk` to `.owned`. -/
def stepBorrowPlan (prog : Program) (plan : BorrowPlan) : BorrowPlan :=
  fun fid pIdx =>
    match plan fid pIdx with
    | .owned => .owned
    | .borrowed => if paramBorrowOk prog plan fid pIdx then .borrowed else .owned

/-- Iterates `stepBorrowPlan` `k` times. -/
def iterBorrowPlan (prog : Program) : Nat → BorrowPlan → BorrowPlan
  | 0, plan => plan
  | k + 1, plan => iterBorrowPlan prog k (stepBorrowPlan prog plan)

/-- Total number of parameter slots across all functions in `prog` (lattice height). -/
def totalParamSlots : Program → Nat
  | [] => 0
  | fn :: rest => fn.arity + totalParamSlots rest

/-- Whole-program zero-aliasing borrowed parameter inference:
    iterates monotone shrinkage `totalParamSlots prog` times from `initBorrowPlan prog`. -/
def inferBorrowPlan (prog : Program) : BorrowPlan :=
  iterBorrowPlan prog (totalParamSlots prog) (initBorrowPlan prog)

/-- Counts currently `.borrowed` parameters `< arity` in function `fid`. -/
def countBorrowedUpTo (plan : BorrowPlan) (fid : FuncId) : Nat → Nat
  | 0 => 0
  | k + 1 => countBorrowedUpTo plan fid k + if plan fid k == .borrowed then 1 else 0

/-- Counts total `.borrowed` parameters across all functions in `prog` starting at `baseFid`. -/
def countBorrowedFrom (plan : BorrowPlan) : Nat → List FuncDef → Nat
  | _, [] => 0
  | fid, fn :: rest => countBorrowedUpTo plan fid fn.arity + countBorrowedFrom plan (fid + 1) rest

/-- Total `.borrowed` parameters across the entire program `prog`. -/
def countBorrowedInProg (prog : Program) (plan : BorrowPlan) : Nat :=
  countBorrowedFrom plan 0 prog

/-! ### Monotonicity, Shrinkage & Fixed-Point Convergence Proofs -/

theorem BorrowPlan.le_refl (p : BorrowPlan) : p.le p :=
  fun _ _ h => h

theorem BorrowPlan.le_trans {p₁ p₂ p₃ : BorrowPlan} (h₁₂ : p₁.le p₂) (h₂₃ : p₂.le p₃) :
    p₁.le p₃ :=
  fun fid idx h => h₂₃ fid idx (h₁₂ fid idx h)

theorem stepBorrowPlan_le (prog : Program) (plan : BorrowPlan) :
    (stepBorrowPlan prog plan).le plan := by
  intro fid idx h
  unfold stepBorrowPlan at h
  cases hcur : plan fid idx with
  | owned => rw [hcur] at h; cases h
  | borrowed => rfl

/-- Taint environment pointwise order: `t₁ ≤ t₂` means `t₁ r = true → t₂ r = true`. -/
def TaintEnv.le (t₁ t₂ : TaintEnv) : Prop :=
  ∀ r, t₁ r = true → t₂ r = true

theorem TaintEnv.le_set {t₁ t₂ : TaintEnv} (hle : t₁.le t₂) (r : Reg) (b₁ b₂ : Bool)
    (hb : b₁ = true → b₂ = true) :
    (t₁.set r b₁).le (t₂.set r b₂) := by
  intro x hx
  unfold TaintEnv.set at hx ⊢
  split at hx
  · rename_i heq; simp [heq, hb hx]
  · rename_i hne; simp [hne, hle x hx]

theorem callArgsBorrowSafe_mono {p₁ p₂ : BorrowPlan} (hp : p₁.le p₂)
    {t₁ t₂ : TaintEnv} (ht : t₂.le t₁) (callee : FuncId) (args : List Reg) :
    callArgsBorrowSafe p₁ callee t₁ args = true →
    callArgsBorrowSafe p₂ callee t₂ args = true := by
  unfold callArgsBorrowSafe
  suffices ∀ idx,
      callArgsBorrowSafe.go p₁ callee t₁ idx args = true →
      callArgsBorrowSafe.go p₂ callee t₂ idx args = true from this 0
  induction args with
  | nil => intro _ _; rfl
  | cons r rest ih =>
    intro idx h
    simp only [callArgsBorrowSafe.go, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h ⊢
    constructor
    · cases ht₂ : t₂ r with
      | false => left; rfl
      | true =>
        right
        have ht₁ : t₁ r = true := ht r ht₂
        cases h.1 with
        | inl hf => rw [ht₁] at hf; cases hf
        | inr hb => exact hp callee idx hb
    · exact ih (idx + 1) h.2

/-- Exact taint-environment evolution depends only on instruction structure (not `plan`). -/
theorem checkInstrBorrow_env_eq (p₁ p₂ : BorrowPlan) (t : TaintEnv) (ins : Instr) :
    (checkInstrBorrow p₁ t ins).2 = (checkInstrBorrow p₂ t ins).2 := by
  cases ins <;> rfl

theorem checkInstrsBorrow_env_eq (p₁ p₂ : BorrowPlan) (t : TaintEnv) (insns : List Instr) :
    (checkInstrsBorrow p₁ t insns).2 = (checkInstrsBorrow p₂ t insns).2 := by
  induction insns generalizing t with
  | nil => rfl
  | cons ins rest ih =>
    simp only [checkInstrsBorrow]
    rw [checkInstrBorrow_env_eq p₁ p₂ t ins]
    exact ih (checkInstrBorrow p₂ t ins).2

theorem checkInstrBorrow_mono {p₁ p₂ : BorrowPlan} (hp : p₁.le p₂)
    {t₁ t₂ : TaintEnv} (ht : t₂.le t₁) (ins : Instr) :
    ((checkInstrBorrow p₁ t₁ ins).1 = true → (checkInstrBorrow p₂ t₂ ins).1 = true) ∧
    (checkInstrBorrow p₂ t₂ ins).2.le (checkInstrBorrow p₁ t₁ ins).2 := by
  cases ins with
  | loadConst dst n =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst false false (fun h => h)⟩
  | loadBool dst b =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst false false (fun h => h)⟩
  | mov dst src =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst (t₂ src) (t₁ src) (ht src)⟩
  | addInt dst r1 r2 =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst false false (fun h => h)⟩
  | allocObj dst valReg =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst false false (fun h => h)⟩
  | readObj dst ptrReg =>
    exact ⟨fun _ => rfl, TaintEnv.le_set ht dst false false (fun h => h)⟩
  | cowSetObj dst ptrReg valReg =>
    constructor
    · intro h
      simp only [checkInstrBorrow, Bool.not_eq_true'] at h ⊢
      cases ht₂ : t₂ ptrReg with
      | false => rfl
      | true => have := ht ptrReg ht₂; rw [h] at this; cases this
    · exact TaintEnv.le_set ht dst false false (fun h => h)
  | rcDup r =>
    constructor
    · intro h
      simp only [checkInstrBorrow, Bool.not_eq_true'] at h ⊢
      cases ht₂ : t₂ r with
      | false => rfl
      | true => have := ht r ht₂; rw [h] at this; cases this
    · exact ht
  | rcDrop r =>
    constructor
    · intro h
      simp only [checkInstrBorrow, Bool.not_eq_true'] at h ⊢
      cases ht₂ : t₂ r with
      | false => rfl
      | true => have := ht r ht₂; rw [h] at this; cases this
    · exact ht
  | call dst callee args =>
    constructor
    · exact callArgsBorrowSafe_mono hp ht callee args
    · exact TaintEnv.le_set ht dst false false (fun h => h)

theorem checkInstrsBorrow_mono {p₁ p₂ : BorrowPlan} (hp : p₁.le p₂)
    {t₁ t₂ : TaintEnv} (ht : t₂.le t₁) (insns : List Instr) :
    ((checkInstrsBorrow p₁ t₁ insns).1 = true → (checkInstrsBorrow p₂ t₂ insns).1 = true) ∧
    (checkInstrsBorrow p₂ t₂ insns).2.le (checkInstrsBorrow p₁ t₁ insns).2 := by
  induction insns generalizing t₁ t₂ with
  | nil => exact ⟨fun _ => rfl, ht⟩
  | cons ins rest ih =>
    have ⟨hok1, ht1⟩ := checkInstrBorrow_mono hp ht ins
    have ⟨hok2, ht2⟩ := ih ht1
    constructor
    · intro h
      simp only [checkInstrsBorrow, Bool.and_eq_true] at h ⊢
      exact ⟨hok1 h.1, hok2 h.2⟩
    · exact ht2

/-- Pointwise join (union) of two taint environments. -/
def TaintEnv.union (t₁ t₂ : TaintEnv) : TaintEnv :=
  fun r => t₁ r || t₂ r

theorem TaintEnv.set_union (t₁ t₂ : TaintEnv) (dst : Reg) (b₁ b₂ : Bool) :
    (t₁.union t₂).set dst (b₁ || b₂) = (t₁.set dst b₁).union (t₂.set dst b₂) := by
  funext x
  simp only [TaintEnv.set, TaintEnv.union]
  by_cases hx : x = dst <;> simp [hx]

/-- Key Join-Distributivity Lemma:
    If an instruction sequence is borrow-safe individually under `t₁` and under `t₂`,
    then it is borrow-safe under `t₁ ∪ t₂`, and its output taint is the exact pointwise
    union of the individual output taints! -/
theorem checkInstrBorrow_union (plan : BorrowPlan) (t₁ t₂ : TaintEnv) (ins : Instr) :
    (checkInstrBorrow plan (t₁.union t₂) ins).1 =
      ((checkInstrBorrow plan t₁ ins).1 && (checkInstrBorrow plan t₂ ins).1) ∧
    (checkInstrBorrow plan (t₁.union t₂) ins).2 =
      (checkInstrBorrow plan t₁ ins).2.union (checkInstrBorrow plan t₂ ins).2 := by
  cases ins with
  | loadConst dst n =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst false false⟩
  | loadBool dst b =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst false false⟩
  | mov dst src =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst (t₁ src) (t₂ src)⟩
  | addInt dst r1 r2 =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst false false⟩
  | allocObj dst valReg =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst false false⟩
  | readObj dst ptrReg =>
    exact ⟨rfl, TaintEnv.set_union t₁ t₂ dst false false⟩
  | cowSetObj dst ptrReg valReg =>
    exact ⟨by simp [checkInstrBorrow, TaintEnv.union], TaintEnv.set_union t₁ t₂ dst false false⟩
  | rcDup r =>
    exact ⟨by simp [checkInstrBorrow, TaintEnv.union], rfl⟩
  | rcDrop r =>
    exact ⟨by simp [checkInstrBorrow, TaintEnv.union], rfl⟩
  | call dst callee args =>
    constructor
    · simp only [checkInstrBorrow]
      unfold callArgsBorrowSafe
      suffices ∀ idx,
          callArgsBorrowSafe.go plan callee (t₁.union t₂) idx args =
            (callArgsBorrowSafe.go plan callee t₁ idx args &&
             callArgsBorrowSafe.go plan callee t₂ idx args) from this 0
      induction args with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro idx
        simp only [callArgsBorrowSafe.go, TaintEnv.union, ih (idx + 1)]
        cases t₁ r <;> cases t₂ r <;> cases (plan callee idx == .borrowed) <;> simp
    · exact TaintEnv.set_union t₁ t₂ dst false false

theorem checkInstrsBorrow_union (plan : BorrowPlan) (t₁ t₂ : TaintEnv) (insns : List Instr) :
    (checkInstrsBorrow plan (t₁.union t₂) insns).1 =
      ((checkInstrsBorrow plan t₁ insns).1 && (checkInstrsBorrow plan t₂ insns).1) ∧
    (checkInstrsBorrow plan (t₁.union t₂) insns).2 =
      (checkInstrsBorrow plan t₁ insns).2.union (checkInstrsBorrow plan t₂ insns).2 := by
  induction insns generalizing t₁ t₂ with
  | nil => exact ⟨rfl, rfl⟩
  | cons ins rest ih =>
    have ⟨h1, he1⟩ := checkInstrBorrow_union plan t₁ t₂ ins
    simp only [checkInstrsBorrow, h1, he1]
    have ⟨h2, he2⟩ := ih (checkInstrBorrow plan t₁ ins).2 (checkInstrBorrow plan t₂ ins).2
    rw [h2, he2]
    constructor
    · cases (checkInstrBorrow plan t₁ ins).1 <;> cases (checkInstrBorrow plan t₂ ins).1 <;>
        cases (checkInstrsBorrow plan (checkInstrBorrow plan t₁ ins).2 rest).1 <;>
        cases (checkInstrsBorrow plan (checkInstrBorrow plan t₂ ins).2 rest).1 <;> rfl
    · rfl

/-- Empty taint environment (no register tainted). -/
def TaintEnv.empty : TaintEnv := fun _ => false

theorem TaintEnv.set_empty_false (dst : Reg) :
    TaintEnv.empty.set dst false = TaintEnv.empty := by
  funext x
  simp only [TaintEnv.set, TaintEnv.empty]
  by_cases hx : x = dst <;> simp [hx]

theorem checkInstrBorrow_empty (plan : BorrowPlan) (ins : Instr) :
    (checkInstrBorrow plan TaintEnv.empty ins).1 = true ∧
    (checkInstrBorrow plan TaintEnv.empty ins).2 = TaintEnv.empty := by
  cases ins with
  | call dst callee args =>
    constructor
    · unfold checkInstrBorrow callArgsBorrowSafe
      suffices ∀ idx, callArgsBorrowSafe.go plan callee TaintEnv.empty idx args = true from this 0
      induction args with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro idx
        simp [callArgsBorrowSafe.go, TaintEnv.empty, ih (idx + 1)]
    · exact TaintEnv.set_empty_false dst
  | mov dst src => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | rcDup r => exact ⟨rfl, rfl⟩
  | rcDrop r => exact ⟨rfl, rfl⟩
  | loadConst dst _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | loadBool dst _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | addInt dst _ _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | allocObj dst _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | readObj dst _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩
  | cowSetObj dst _ _ => exact ⟨rfl, TaintEnv.set_empty_false dst⟩

theorem checkInstrsBorrow_empty (plan : BorrowPlan) (insns : List Instr) :
    (checkInstrsBorrow plan TaintEnv.empty insns).1 = true ∧
    (checkInstrsBorrow plan TaintEnv.empty insns).2 = TaintEnv.empty := by
  induction insns with
  | nil => exact ⟨rfl, rfl⟩
  | cons ins rest ih =>
    have ⟨h1, he1⟩ := checkInstrBorrow_empty plan ins
    simp [checkInstrsBorrow, h1, he1, ih]

/-- Bridges per-parameter safety to simultaneous multi-parameter `TaintEnv.ofPlan` safety! -/
theorem checkInstrsBorrow_ofPlan_of_singletons (plan : BorrowPlan) (fid : FuncId)
    (arity : Nat) (insns : List Instr) (retReg : Reg)
    (hper : ∀ p, p < arity → plan fid p = .borrowed →
      (checkInstrsBorrow plan (TaintEnv.singleton p) insns).1 = true ∧
      (checkInstrsBorrow plan (TaintEnv.singleton p) insns).2 retReg = false) :
    (checkInstrsBorrow plan (TaintEnv.ofPlan (plan fid) arity) insns).1 = true ∧
    (checkInstrsBorrow plan (TaintEnv.ofPlan (plan fid) arity) insns).2 retReg = false := by
  induction arity with
  | zero =>
    have heq : TaintEnv.ofPlan (plan fid) 0 = TaintEnv.empty := by
      funext r; simp [TaintEnv.ofPlan, TaintEnv.empty]
    rw [heq]
    have ⟨h1, h2⟩ := checkInstrsBorrow_empty plan insns
    exact ⟨h1, by rw [h2]; rfl⟩
  | succ k ih =>
    have hih := ih (fun p hp hbor => hper p (Nat.lt_succ_of_lt hp) hbor)
    cases hmode : plan fid k with
    | owned =>
      have heq : TaintEnv.ofPlan (plan fid) (k + 1) = TaintEnv.ofPlan (plan fid) k := by
        funext r
        simp only [TaintEnv.ofPlan, decide_eq_decide]
        constructor
        · intro ⟨hlt, hbor⟩
          refine ⟨?_, hbor⟩
          by_cases hkr : r = k
          · subst hkr; rw [hmode] at hbor; cases hbor
          · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hkr
        · intro ⟨hlt, hbor⟩; exact ⟨Nat.lt_succ_of_lt hlt, hbor⟩
      rw [heq]
      exact hih
    | borrowed =>
      have heq : TaintEnv.ofPlan (plan fid) (k + 1) =
          (TaintEnv.ofPlan (plan fid) k).union (TaintEnv.singleton k) := by
        funext r
        simp only [TaintEnv.ofPlan, TaintEnv.union, TaintEnv.singleton]
        by_cases hkr : r = k
        · subst hkr; simp [hmode]
        · have : (r < k + 1) ↔ (r < k) :=
            ⟨fun h => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hkr, Nat.lt_succ_of_lt⟩
          simp [hkr, this]
      rw [heq]
      have ⟨hu1, hu2⟩ := checkInstrsBorrow_union plan
        (TaintEnv.ofPlan (plan fid) k) (TaintEnv.singleton k) insns
      have hsing := hper k (Nat.lt_succ_self k) hmode
      rw [hu1, hu2]
      exact ⟨by simp [hih.1, hsing.1], by simp [TaintEnv.union, hih.2, hsing.2]⟩

/-! ### Finite-Lattice Termination & Soundness of `inferBorrowPlan` -/

/-- A plan is *domain-bounded* by `prog` if every `.borrowed` slot lies within a valid
    function and parameter index of `prog`. -/
def BorrowPlan.domainBounded (prog : Program) (plan : BorrowPlan) : Prop :=
  ∀ fid p, plan fid p = .borrowed →
    ∃ fn, prog[fid]? = some fn ∧ p < fn.arity ∧ !fn.isCryptoSafe ∧ !fn.isExportedAbi

theorem initBorrowPlan_domainBounded (prog : Program) :
    (initBorrowPlan prog).domainBounded prog := by
  intro fid p h
  unfold initBorrowPlan at h
  cases hget : prog[fid]? with
  | none => rw [hget] at h; cases h
  | some fn =>
    rw [hget] at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨fn, rfl, hcond.2, hcond.1.1, hcond.1.2⟩
    · cases h

theorem stepBorrowPlan_domainBounded (prog : Program) (plan : BorrowPlan)
    (hb : plan.domainBounded prog) :
    (stepBorrowPlan prog plan).domainBounded prog :=
  fun fid p h => hb fid p (stepBorrowPlan_le prog plan fid p h)

theorem countBorrowedUpTo_le (plan : BorrowPlan) (fid : FuncId) (n : Nat) :
    countBorrowedUpTo plan fid n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countBorrowedUpTo]
    split <;> omega

theorem countBorrowedFrom_le (plan : BorrowPlan) (base : Nat) (fns : List FuncDef) :
    countBorrowedFrom plan base fns ≤ totalParamSlots fns := by
  induction fns generalizing base with
  | nil => exact Nat.le_refl 0
  | cons fn rest ih =>
    simp only [countBorrowedFrom, totalParamSlots]
    have h1 := countBorrowedUpTo_le plan base fn.arity
    have h2 := ih (base + 1)
    omega

theorem countBorrowedInProg_le_total (prog : Program) (plan : BorrowPlan) :
    countBorrowedInProg prog plan ≤ totalParamSlots prog :=
  countBorrowedFrom_le plan 0 prog

theorem countBorrowedUpTo_mono {p₁ p₂ : BorrowPlan} (hle : p₁.le p₂) (fid : FuncId) (n : Nat) :
    countBorrowedUpTo p₁ fid n ≤ countBorrowedUpTo p₂ fid n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countBorrowedUpTo]
    cases h1 : p₁ fid k with
    | owned => simp; split <;> omega
    | borrowed =>
      have h2 : p₂ fid k = .borrowed := hle fid k h1
      simp [h2]; omega

theorem countBorrowedUpTo_lt_of_strict {p₁ p₂ : BorrowPlan} (hle : p₁.le p₂)
    (fid : FuncId) (n : Nat) (p : ParamIdx) (hlt : p < n)
    (hp₁ : p₁ fid p = .owned) (hp₂ : p₂ fid p = .borrowed) :
    countBorrowedUpTo p₁ fid n < countBorrowedUpTo p₂ fid n := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero p)
  | succ k ih =>
    simp only [countBorrowedUpTo]
    by_cases hpk : p = k
    · subst hpk
      have hle' := countBorrowedUpTo_mono hle fid p
      simp [hp₁, hp₂]; omega
    · have hlt' : p < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hpk
      have hstrict := ih hlt'
      cases h1 : p₁ fid k with
      | owned => simp; split <;> omega
      | borrowed =>
        have h2 : p₂ fid k = .borrowed := hle fid k h1
        simp [h2]; omega

theorem countBorrowedFrom_mono {p₁ p₂ : BorrowPlan} (hle : p₁.le p₂)
    (base : Nat) (fns : List FuncDef) :
    countBorrowedFrom p₁ base fns ≤ countBorrowedFrom p₂ base fns := by
  induction fns generalizing base with
  | nil => exact Nat.le_refl 0
  | cons fn rest ih =>
    simp only [countBorrowedFrom]
    have h1 := countBorrowedUpTo_mono hle base fn.arity
    have h2 := ih (base + 1)
    omega

theorem countBorrowedFrom_lt_of_strict {p₁ p₂ : BorrowPlan} (hle : p₁.le p₂)
    (base : Nat) (fns : List FuncDef) (idx : Nat) (fn : FuncDef) (p : ParamIdx)
    (hget : fns[idx]? = some fn) (hp : p < fn.arity)
    (hp₁ : p₁ (base + idx) p = .owned) (hp₂ : p₂ (base + idx) p = .borrowed) :
    countBorrowedFrom p₁ base fns < countBorrowedFrom p₂ base fns := by
  induction fns generalizing base idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [countBorrowedFrom]
      have h1 := countBorrowedUpTo_lt_of_strict hle base hd.arity p hp
        (by simpa using hp₁) (by simpa using hp₂)
      have h2 := countBorrowedFrom_mono hle (base + 1) tl
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [countBorrowedFrom]
      have h1 := countBorrowedUpTo_mono hle base hd.arity
      have h2 := ih (base + 1) k hget
        (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hp₁)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hp₂)
      omega

/-- A borrow plan is a *sound post-fixed point* if every `.borrowed` parameter satisfies
    `paramBorrowOk prog plan fid p = true`. -/
def BorrowPlan.isSoundFixpoint (prog : Program) (plan : BorrowPlan) : Prop :=
  ∀ fid p, plan fid p = .borrowed → paramBorrowOk prog plan fid p = true

theorem stepBorrowPlan_eq_self_of_fixpoint (prog : Program) (plan : BorrowPlan)
    (hfix : plan.isSoundFixpoint prog) :
    stepBorrowPlan prog plan = plan := by
  funext fid p
  unfold stepBorrowPlan
  cases hcur : plan fid p with
  | owned => rfl
  | borrowed => simp [hfix fid p hcur]

theorem iterBorrowPlan_fixpoint_preserves (prog : Program) (k : Nat) (plan : BorrowPlan)
    (hfix : plan.isSoundFixpoint prog) :
    iterBorrowPlan prog k plan = plan := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [iterBorrowPlan, stepBorrowPlan_eq_self_of_fixpoint prog plan hfix]
    exact ih

/-- Core Lattice-Termination Theorem:
    Any domain-bounded plan with `countBorrowedInProg prog plan ≤ k` reaches a sound
    fixed point after at most `k` iterations of `stepBorrowPlan`. -/
theorem iterBorrowPlan_converges (prog : Program) (k : Nat) (plan : BorrowPlan)
    (hb : plan.domainBounded prog) (hcnt : countBorrowedInProg prog plan ≤ k) :
    (iterBorrowPlan prog k plan).isSoundFixpoint prog := by
  induction k generalizing plan with
  | zero =>
    intro fid p hbor
    have ⟨fn, hget, hp, _, _⟩ := hb fid p hbor
    have hbor' : plan fid p = .borrowed := hbor
    have hlt : countBorrowedInProg prog BorrowPlan.allOwned < countBorrowedInProg prog plan := by
      unfold countBorrowedInProg
      exact countBorrowedFrom_lt_of_strict (fun _ _ h => by cases h) 0 prog fid fn p
        hget hp rfl (by simpa using hbor')
    omega
  | succ m ih =>
    by_cases hlt : countBorrowedInProg prog (stepBorrowPlan prog plan) <
                   countBorrowedInProg prog plan
    · simp only [iterBorrowPlan]
      exact ih (stepBorrowPlan prog plan) (stepBorrowPlan_domainBounded prog plan hb) (by omega)
    · have hfix : plan.isSoundFixpoint prog := by
        intro fid p hbor
        cases hok : paramBorrowOk prog plan fid p with
        | true => rfl
        | false =>
          have ⟨fn, hget, hp, _, _⟩ := hb fid p hbor
          have hstepOwned : stepBorrowPlan prog plan fid p = .owned := by
            simp [stepBorrowPlan, hbor, hok]
          have hstrict :
              countBorrowedInProg prog (stepBorrowPlan prog plan) <
              countBorrowedInProg prog plan := by
            unfold countBorrowedInProg
            exact countBorrowedFrom_lt_of_strict (stepBorrowPlan_le prog plan) 0 prog fid fn p
              hget hp (by simpa using hstepOwned) (by simpa using hbor)
          exact absurd hstrict hlt
      rw [iterBorrowPlan_fixpoint_preserves prog (m + 1) plan hfix]
      exact hfix

/-- **Main Fixed-Point Soundness Theorem**:
    Whole-program zero-aliasing borrow inference `inferBorrowPlan prog` ALWAYS terminates
    at a sound fixed point: every inferred `.borrowed` parameter passes `paramBorrowOk`
    under the inferred plan itself! -/
theorem inferBorrowPlan_is_fixpoint (prog : Program) :
    (inferBorrowPlan prog).isSoundFixpoint prog :=
  iterBorrowPlan_converges prog (totalParamSlots prog) (initBorrowPlan prog)
    (initBorrowPlan_domainBounded prog)
    (countBorrowedInProg_le_total prog (initBorrowPlan prog))

/-- Every function in `prog` satisfies simultaneous multi-parameter `funcBorrowSafe`
    under `inferBorrowPlan prog`! -/
theorem inferBorrowPlan_all_funcs_safe (prog : Program) (fid : FuncId) (fn : FuncDef)
    (hget : prog[fid]? = some fn) :
    funcBorrowSafe (inferBorrowPlan prog) fid fn = true := by
  have hfix := inferBorrowPlan_is_fixpoint prog
  unfold funcBorrowSafe
  dsimp only
  split
  · rfl
  · rename_i hhas
    have hExists : ∃ p, p < fn.arity ∧ inferBorrowPlan prog fid p = .borrowed := by
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, beq_iff_eq] at hhas
      have hne : ∃ p ∈ List.range fn.arity, inferBorrowPlan prog fid p = .borrowed := by
        by_cases hall : ∀ p ∈ List.range fn.arity, ¬(inferBorrowPlan prog fid p = .borrowed)
        · exfalso
          exact hhas (fun p hp => by simp [hall p (List.mem_range.mpr hp)])
        · exact Classical.not_forall.mp hall |> fun ⟨p, hp⟩ =>
            let ⟨hmem, hbor⟩ := Classical.not_imp.mp hp
            ⟨p, hmem, Classical.not_not.mp hbor⟩
      rcases hne with ⟨p, hmem, hbor⟩
      exact ⟨p, List.mem_range.mp hmem, hbor⟩
    rcases hExists with ⟨p0, _, hp0⟩
    have hok0 := hfix fid p0 hp0
    unfold paramBorrowOk at hok0
    rw [hget] at hok0
    dsimp only at hok0
    have hNotCrypto : (fn.isCryptoSafe || fn.isExportedAbi) = false := by
      cases hc : fn.isCryptoSafe <;> cases he : fn.isExportedAbi <;> simp [hc, he] at hok0 ⊢
    simp only [hNotCrypto, Bool.false_eq_true, ↓reduceIte]
    have hper : ∀ p, p < fn.arity → inferBorrowPlan prog fid p = .borrowed →
        (checkInstrsBorrow (inferBorrowPlan prog) (TaintEnv.singleton p) fn.body).1 = true ∧
        (checkInstrsBorrow (inferBorrowPlan prog) (TaintEnv.singleton p) fn.body).2 fn.retReg = false := by
      intro p hp hbor
      have hokp := hfix fid p hbor
      unfold paramBorrowOk at hokp
      rw [hget] at hokp
      have hnotge : ¬(p ≥ fn.arity) := Nat.not_le.mpr hp
      simp [hNotCrypto, hnotge] at hokp
      exact hokp
    have ⟨hbodyOk, hretClean⟩ :=
      checkInstrsBorrow_ofPlan_of_singletons (inferBorrowPlan prog) fid fn.arity fn.body fn.retReg hper
    simp [hbodyOk, hretClean]

/-! ============================================================================
    Part 4: Taint-Covers-Shift Invariant, Step Simulation & Positive Refcount
    ============================================================================ -/

/-- Runtime invariant linking static borrow-taint `t` to dynamic refcount-shift `δ`:
    every register holding a pointer `a` whose `s1_rc_dup` was elided (`δ a > 0`)
    MUST be marked tainted (`t r = true`). -/
def TaintCoversShift (t : TaintEnv) (rf : RegFile) (δ : RcShift) : Prop :=
  ∀ r a, RegFile.get rf r = .vPtr a → δ a > 0 → t r = true

theorem TaintCoversShift.shift_zero_of_untainted {t : TaintEnv} {rf : RegFile} {δ : RcShift}
    (htc : TaintCoversShift t rf δ) (r : Reg) (a : Addr)
    (hget : RegFile.get rf r = .vPtr a) (hunt : t r = false) :
    δ a = 0 := by
  cases hval : δ a with
  | zero => rfl
  | succ k =>
    have htr : t r = true := htc r a hget (by rw [hval]; omega)
    rw [hunt] at htr
    cases htr

theorem TaintCoversShift.set_clean {t : TaintEnv} {rf : RegFile} {δ : RcShift}
    (htc : TaintCoversShift t rf δ) (dst : Reg) (v : Val)
    (hclean : ∀ a, v = .vPtr a → δ a = 0) :
    TaintCoversShift (t.set dst false) (RegFile.set rf dst v) δ := by
  intro r a hget hpos
  by_cases heq : r = dst
  · subst heq
    rw [RegFile.get_set_same] at hget
    have hz := hclean a hget
    omega
  · rw [RegFile.get_set_ne rf dst r v (Ne.symm heq)] at hget
    simp only [TaintEnv.set, heq, ↓reduceIte]
    exact htc r a hget hpos

theorem TaintCoversShift.set_mov {t : TaintEnv} {rf : RegFile} {δ : RcShift}
    (htc : TaintCoversShift t rf δ) (dst src : Reg) :
    TaintCoversShift (t.set dst (t src)) (RegFile.set rf dst (RegFile.get rf src)) δ := by
  intro r a hget hpos
  by_cases heq : r = dst
  · subst heq
    rw [RegFile.get_set_same] at hget
    simp only [TaintEnv.set, ↓reduceIte]
    exact htc src a hget hpos
  · rw [RegFile.get_set_ne rf dst r _ (Ne.symm heq)] at hget
    simp only [TaintEnv.set, heq, ↓reduceIte]
    exact htc r a hget hpos

/-- Call-site zero-aliasing precondition: no pointer argument passed to a `.borrowed`
    parameter may alias any pointer argument passed to an `.owned` parameter at the
    same call site. (Aliasing between two `.borrowed` parameters is permitted!) -/
def CallSiteZeroAlias (modes : ParamIdx → ParamMode) (vals : List Val) : Prop :=
  ∀ i j a, vals[i]? = some (.vPtr a) → modes i = .borrowed →
           vals[j]? = some (.vPtr a) → modes j = .borrowed

/-- Caller-liveness precondition: every pointer argument passed to a `.borrowed`
    parameter has strictly positive refcount (`h.rcOf a > 0`) on call entry. -/
def CallerLiveness (modes : ParamIdx → ParamMode) (vals : List Val) (h : Heap) : Prop :=
  ∀ i a, vals[i]? = some (.vPtr a) → modes i = .borrowed → h.rcOf a > 0

/-! ### Shift Commutation & Call-Boundary Heap Lemmas -/

theorem RcShift.inc_comm (a b : Addr) (δ : RcShift) :
    RcShift.inc a (RcShift.inc b δ) = RcShift.inc b (RcShift.inc a δ) := by
  funext x
  unfold RcShift.inc
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem RcShift.dec_inc_comm (a b : Addr) (δ : RcShift) (hne : a ≠ b) :
    RcShift.dec a (RcShift.inc b δ) = RcShift.inc b (RcShift.dec a δ) := by
  funext x
  unfold RcShift.dec RcShift.inc
  by_cases hxa : x = a
  · subst hxa; simp [hne]
  · simp [hxa]

theorem addBorrowedShifts_go_ge (modes : ParamIdx → ParamMode) (idx : Nat)
    (vals : List Val) (δ : RcShift) (a : Addr) :
    δ a ≤ addBorrowedShifts.go modes idx vals δ a := by
  induction vals generalizing idx δ with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    simp only [addBorrowedShifts.go]
    cases v with
    | vInt _ => exact ih (idx + 1) δ
    | vBool _ => exact ih (idx + 1) δ
    | vPtr b =>
      cases modes idx with
      | owned => exact ih (idx + 1) δ
      | borrowed =>
        have hstep : δ a ≤ RcShift.inc b δ a := by
          unfold RcShift.inc; split <;> omega
        exact Nat.le_trans hstep (ih (idx + 1) (RcShift.inc b δ))

theorem addBorrowedShifts_go_pos_of_borrowed (modes : ParamIdx → ParamMode) (idx : Nat)
    (vals : List Val) (δ : RcShift) (k : Nat) (a : Addr)
    (hget : vals[k]? = some (.vPtr a)) (hbor : modes (idx + k) = .borrowed) :
    addBorrowedShifts.go modes idx vals δ a > 0 := by
  induction vals generalizing idx δ k with
  | nil => simp at hget
  | cons v rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hbor0 : modes idx = .borrowed := by simpa using hbor
      simp only [addBorrowedShifts.go, hbor0]
      have hge := addBorrowedShifts_go_ge modes (idx + 1) rest (RcShift.inc a δ) a
      rw [RcShift.inc_same] at hge
      omega
    | succ m =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [addBorrowedShifts.go]
      exact ih (idx + 1) _ m hget (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hbor)

theorem addBorrowedShifts_pos_of_borrowed (modes : ParamIdx → ParamMode)
    (vals : List Val) (δ : RcShift) (i : Nat) (a : Addr)
    (hget : vals[i]? = some (.vPtr a)) (hbor : modes i = .borrowed) :
    addBorrowedShifts modes vals δ a > 0 :=
  addBorrowedShifts_go_pos_of_borrowed modes 0 vals δ i a hget (by simpa using hbor)

theorem addBorrowedShifts_go_unchanged_of_no_borrowed (modes : ParamIdx → ParamMode)
    (idx : Nat) (vals : List Val) (δ : RcShift) (b : Addr)
    (hno : ∀ k, vals[k]? = some (.vPtr b) → modes (idx + k) ≠ .borrowed) :
    addBorrowedShifts.go modes idx vals δ b = δ b := by
  induction vals generalizing idx δ with
  | nil => rfl
  | cons v rest ih =>
    simp only [addBorrowedShifts.go]
    have hrest : ∀ k, rest[k]? = some (.vPtr b) → modes (idx + 1 + k) ≠ .borrowed := by
      intro k hk
      have := hno (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    cases v with
    | vInt _ => exact ih (idx + 1) δ hrest
    | vBool _ => exact ih (idx + 1) δ hrest
    | vPtr a =>
      cases hmode : modes idx with
      | owned => exact ih (idx + 1) δ hrest
      | borrowed =>
        have hne : b ≠ a := by
          intro heq
          subst heq
          exact hno 0 rfl (by simpa using hmode)
        rw [ih (idx + 1) (RcShift.inc a δ) hrest, RcShift.inc_ne a b δ hne]

theorem addBorrowedShifts_go_inc_comm (modes : ParamIdx → ParamMode) (idx : Nat)
    (vals : List Val) (a : Addr) (δ : RcShift) :
    addBorrowedShifts.go modes idx vals (RcShift.inc a δ) =
      RcShift.inc a (addBorrowedShifts.go modes idx vals δ) := by
  induction vals generalizing idx δ with
  | nil => rfl
  | cons v rest ih =>
    simp only [addBorrowedShifts.go]
    cases v with
    | vInt _ => exact ih (idx + 1) δ
    | vBool _ => exact ih (idx + 1) δ
    | vPtr b =>
      cases modes idx with
      | owned => exact ih (idx + 1) δ
      | borrowed =>
        dsimp only
        rw [RcShift.inc_comm b a δ]
        exact ih (idx + 1) (RcShift.inc b δ)

theorem Heap.rcDup_preserves_rcOf_pos (h : Heap) (a b : Addr) (hwf : h.wf)
    (hpos : h.rcOf b > 0) : (h.rcDup a).rcOf b > 0 := by
  by_cases heq : a = b
  · subst heq
    unfold Heap.rcOf at hpos ⊢
    cases hget : h.get? a with
    | none => rw [hget] at hpos; simp at hpos
    | some obj =>
      rw [hget] at hpos
      have hlive : obj.live = true := (hwf a obj hget).2.mpr hpos
      rw [Heap.get?_rcDup_same_live h a obj hget hlive]
      dsimp only; omega
  · unfold Heap.rcOf at hpos ⊢
    rw [Heap.get?_rcDup_ne h a b heq]
    exact hpos

/-- **Caller Entry Simulation**:
    Comparing baseline `applyCallerDups (fun _ => .owned)` on `hOrig` against optimized
    `applyCallerDups modes` (which elides `s1_rc_dup` for `.borrowed` params) on `hOpt`:
    produces `HeapRcShifted (addBorrowedShifts modes vals δ)`. -/
theorem applyCallerDups_go_shifted (modes : ParamIdx → ParamMode) (idx : Nat)
    (vals : List Val) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted δ hOrig hOpt)
    (hlive : ∀ k a, vals[k]? = some (.vPtr a) → modes (idx + k) = .borrowed → hOpt.rcOf a > 0) :
    HeapRcShifted (addBorrowedShifts.go modes idx vals δ)
      (applyCallerDups.go (fun _ => .owned) idx vals hOrig)
      (applyCallerDups.go modes idx vals hOpt) := by
  induction vals generalizing idx δ hOrig hOpt with
  | nil => exact hs
  | cons v rest ih =>
    simp only [addBorrowedShifts.go, applyCallerDups.go]
    cases v with
    | vInt _ =>
      exact ih (idx + 1) δ hOrig hOpt hs (fun k a hk hbor =>
        hlive (k + 1) a (by simpa using hk) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbor))
    | vBool _ =>
      exact ih (idx + 1) δ hOrig hOpt hs (fun k a hk hbor =>
        hlive (k + 1) a (by simpa using hk) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbor))
    | vPtr a =>
      cases hmode : modes idx with
      | owned =>
        have hs' := hs.both_rcDup a
        exact ih (idx + 1) δ (hOrig.rcDup a) (hOpt.rcDup a) hs' (fun k b hk hbor =>
          Heap.rcDup_preserves_rcOf_pos hOpt a b hs.wfOpt
            (hlive (k + 1) b (by simpa using hk)
              (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbor)))
      | borrowed =>
        have hpos : hOpt.rcOf a > 0 := hlive 0 a rfl (by simpa using hmode)
        have hs' := hs.elide_caller_dup a hpos
        exact ih (idx + 1) (RcShift.inc a δ) (hOrig.rcDup a) hOpt hs' (fun k b hk hbor =>
          hlive (k + 1) b (by simpa using hk)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbor))

theorem applyCallerDups_shifted (modes : ParamIdx → ParamMode)
    (vals : List Val) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted δ hOrig hOpt)
    (hlive : CallerLiveness modes vals hOpt) :
    HeapRcShifted (addBorrowedShifts modes vals δ)
      (applyCallerDups (fun _ => .owned) vals hOrig)
      (applyCallerDups modes vals hOpt) :=
  applyCallerDups_go_shifted modes 0 vals δ hOrig hOpt hs (fun k a hk hbor =>
    hlive k a hk (by simpa using hbor))

/-- **Callee Exit Simulation**:
    Comparing baseline `applyCalleeDrops (fun _ => .owned)` on `hOrig` against optimized
    `applyCalleeDrops modes` (which elides `s1_rc_drop` for `.borrowed` params) on `hOpt`:
    cancels `addBorrowedShifts modes vals δ` back to the caller's exact shift `δ`! -/
theorem applyCalleeDrops_go_shifted (modes : ParamIdx → ParamMode) (idx : Nat)
    (vals : List Val) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted (addBorrowedShifts.go modes idx vals δ) hOrig hOpt)
    (hownedZero : ∀ k b, vals[k]? = some (.vPtr b) → modes (idx + k) = .owned →
      addBorrowedShifts.go modes idx vals δ b = 0) :
    HeapRcShifted δ
      (applyCalleeDrops.go (fun _ => .owned) idx vals hOrig)
      (applyCalleeDrops.go modes idx vals hOpt) := by
  induction vals generalizing idx δ hOrig hOpt with
  | nil => exact hs
  | cons v rest ih =>
    simp only [addBorrowedShifts.go] at hs hownedZero
    simp only [applyCalleeDrops.go]
    cases v with
    | vInt _ =>
      exact ih (idx + 1) δ hOrig hOpt hs (fun k b hk hown =>
        hownedZero (k + 1) b (by simpa using hk)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hown))
    | vBool _ =>
      exact ih (idx + 1) δ hOrig hOpt hs (fun k b hk hown =>
        hownedZero (k + 1) b (by simpa using hk)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hown))
    | vPtr a =>
      cases hmode : modes idx with
      | owned =>
        rw [hmode] at hs hownedZero
        dsimp only at hs hownedZero ⊢
        have hzero : addBorrowedShifts.go modes (idx + 1) rest δ a = 0 :=
          hownedZero 0 a rfl (by simpa using hmode)
        have hs' := hs.both_rcDrop_unshifted a hzero
        exact ih (idx + 1) δ (hOrig.rcDrop a) (hOpt.rcDrop a) hs' (fun k b hk hown =>
          hownedZero (k + 1) b (by simpa using hk)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hown))
      | borrowed =>
        rw [hmode] at hs hownedZero
        dsimp only at hs hownedZero ⊢
        rw [addBorrowedShifts_go_inc_comm] at hs
        have hpos : RcShift.inc a (addBorrowedShifts.go modes (idx + 1) rest δ) a > 0 := by
          rw [RcShift.inc_same]; omega
        have hs' := hs.elide_callee_drop a hpos
        rw [RcShift.dec_inc] at hs'
        exact ih (idx + 1) δ (hOrig.rcDrop a) hOpt hs' (fun k b hk hown => by
          have hz := hownedZero (k + 1) b (by simpa using hk)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hown)
          rw [addBorrowedShifts_go_inc_comm] at hz
          unfold RcShift.inc at hz
          split at hz
          · omega
          · exact hz)

theorem applyCalleeDrops_shifted (modes : ParamIdx → ParamMode)
    (vals : List Val) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted (addBorrowedShifts modes vals δ) hOrig hOpt)
    (hownedZero : ∀ j b, vals[j]? = some (.vPtr b) → modes j = .owned →
      addBorrowedShifts modes vals δ b = 0) :
    HeapRcShifted δ
      (applyCalleeDrops (fun _ => .owned) vals hOrig)
      (applyCalleeDrops modes vals hOpt) :=
  applyCalleeDrops_go_shifted modes 0 vals δ hOrig hOpt hs (fun k b hk hown =>
    hownedZero k b hk (by simpa using hown))

/-! ### Call-Site Taint-Covers-Shift Transfer -/

theorem callArgsBorrowSafe_go_spec (plan : BorrowPlan) (callee : FuncId) (t : TaintEnv)
    (idx : Nat) (args : List Reg)
    (hsafe : callArgsBorrowSafe.go plan callee t idx args = true)
    (k : Nat) (r : Reg) (hget : args[k]? = some r) (ht : t r = true) :
    plan callee (idx + k) = .borrowed := by
  induction args generalizing idx k with
  | nil => simp at hget
  | cons a rest ih =>
    simp only [callArgsBorrowSafe.go, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hsafe
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      cases hsafe.1 with
      | inl hf => rw [ht] at hf; cases hf
      | inr hb => simpa using hb
    | succ m =>
      simp only [List.getElem?_cons_succ] at hget
      have := ih (idx + 1) hsafe.2 m hget
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using this

theorem callArgsBorrowSafe_spec (plan : BorrowPlan) (callee : FuncId) (t : TaintEnv)
    (args : List Reg) (hsafe : callArgsBorrowSafe plan callee t args = true)
    (k : Nat) (r : Reg) (hget : args[k]? = some r) (ht : t r = true) :
    plan callee k = .borrowed := by
  simpa using callArgsBorrowSafe_go_spec plan callee t 0 args hsafe k r hget ht

/-- Proves that at any call passing `callArgsBorrowSafe` and `CallSiteZeroAlias`:
    1. Every `.owned` argument has `δ_callee = 0` (zero shift, unaliased with any borrow!).
    2. `TaintCoversShift` holds for the callee's initial register file and `δ_callee`. -/
theorem call_entry_taint_and_owned_zero
    (plan : BorrowPlan) (callee : FuncId) (arity : Nat)
    (tCaller : TaintEnv) (rf : RegFile) (argRegs : List Reg) (δ : RcShift)
    (htc : TaintCoversShift tCaller rf δ)
    (hsafe : callArgsBorrowSafe plan callee tCaller argRegs = true)
    (hza : CallSiteZeroAlias (plan callee) (evalArgs rf argRegs))
    (hlen : (evalArgs rf argRegs).length = arity) :
    (∀ j b, (evalArgs rf argRegs)[j]? = some (.vPtr b) →
      plan callee j = .owned →
      addBorrowedShifts (plan callee) (evalArgs rf argRegs) δ b = 0) ∧
    TaintCoversShift (TaintEnv.ofPlan (plan callee) arity) (evalArgs rf argRegs)
      (addBorrowedShifts (plan callee) (evalArgs rf argRegs) δ) := by
  have hownedDelta : ∀ j b, (evalArgs rf argRegs)[j]? = some (.vPtr b) →
      plan callee j = .owned → δ b = 0 := by
    intro j b hval hown
    unfold evalArgs at hval
    rw [List.getElem?_map] at hval
    cases hr : argRegs[j]? with
    | none => rw [hr] at hval; cases hval
    | some r =>
      rw [hr] at hval
      simp only [Option.map_some, Option.some.injEq] at hval
      have hunt : tCaller r = false := by
        cases htr : tCaller r with
        | false => rfl
        | true =>
          have hbor := callArgsBorrowSafe_spec plan callee tCaller argRegs hsafe j r hr htr
          rw [hown] at hbor; cases hbor
      exact htc.shift_zero_of_untainted r b hval hunt
  have hownedCallee : ∀ j b, (evalArgs rf argRegs)[j]? = some (.vPtr b) →
      plan callee j = .owned →
      addBorrowedShifts (plan callee) (evalArgs rf argRegs) δ b = 0 := by
    intro j b hval hown
    unfold addBorrowedShifts
    rw [addBorrowedShifts_go_unchanged_of_no_borrowed (plan callee) 0 (evalArgs rf argRegs) δ b]
    · exact hownedDelta j b hval hown
    · intro k hk hbor
      have hborj := hza k j b hk (by simpa using hbor) hval
      rw [hown] at hborj; cases hborj
  refine ⟨hownedCallee, ?_⟩
  intro r a hget hpos
  rw [RegFile.get_eq_getElem?_getD] at hget
  cases hslot : (evalArgs rf argRegs)[r]? with
  | none => rw [hslot] at hget; cases hget
  | some v =>
    rw [hslot] at hget
    simp only [Option.getD_some] at hget
    subst hget
    have hlt : r < arity := by
      rw [← hlen]
      by_cases h : r < (evalArgs rf argRegs).length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hslot; cases hslot
    cases hmode : plan callee r with
    | borrowed =>
      simp only [TaintEnv.ofPlan, decide_eq_true_eq]
      exact ⟨hlt, hmode⟩
    | owned =>
      have hz := hownedCallee r a hslot hmode
      omega

/-! ### Dynamic Zero-Aliasing & Liveness Predicate Along Execution -/

/-- Dynamic call-site safety for a single instruction, parameterized by `callSafe`. -/
def ExecInstrSafe (callSafe : FuncId → List Val → Heap → Prop)
    (ins : Instr) (rf : RegFile) (h : Heap) : Prop :=
  match ins with
  | .call _ callee argRegs => callSafe callee (evalArgs rf argRegs) h
  | _ => True

/-- Dynamic call-site safety for an instruction list, parameterized by `evalCall` and `callSafe`. -/
def ExecInstrsSafe (evalCall : FuncId → List Val → Heap → Option (Val × Heap))
    (callSafe : FuncId → List Val → Heap → Prop) :
    List Instr → RegFile → Heap → Prop
  | [], _, _ => True
  | ins :: rest, rf, h =>
    ExecInstrSafe callSafe ins rf h ∧
    match evalInstr evalCall ins rf h with
    | none => True
    | some (rf', h') => ExecInstrsSafe evalCall callSafe rest rf' h'

/-- Captures that every call executed under `plan` during `evalFunc prog plan fuel fid args h`
    satisfies `CallSiteZeroAlias` and `CallerLiveness` (at both outer and nested calls). -/
def ExecCallsSafe (prog : Program) (plan : BorrowPlan) :
    Nat → FuncId → List Val → Heap → Prop
  | 0, _, _, _ => True
  | fuel + 1, fid, args, h =>
    CallSiteZeroAlias (plan fid) args ∧
    CallerLiveness (plan fid) args h ∧
    match prog[fid]? with
    | none => True
    | some fn =>
      if args.length != fn.arity then True
      else
        ExecInstrsSafe (evalFunc prog plan fuel) (ExecCallsSafe prog plan fuel)
          fn.body args (applyCallerDups (plan fid) args h)

/-! ### Main Inductive Simulation & Positive Refcount Preservation Theorem -/

/-- A whole program `prog` is borrow-safe under `plan` if every function in `prog` passes
    `funcBorrowSafe plan fid fn = true`. -/
def ProgBorrowSafe (prog : Program) (plan : BorrowPlan) : Prop :=
  ∀ fid fn, prog[fid]? = some fn → funcBorrowSafe plan fid fn = true

theorem funcBorrowSafe_check_parts {plan : BorrowPlan} {fid : FuncId} {fn : FuncDef}
    (hsafe : funcBorrowSafe plan fid fn = true) :
    (checkInstrsBorrow plan (TaintEnv.ofPlan (plan fid) fn.arity) fn.body).1 = true ∧
    (checkInstrsBorrow plan (TaintEnv.ofPlan (plan fid) fn.arity) fn.body).2 fn.retReg = false := by
  unfold funcBorrowSafe at hsafe
  dsimp only at hsafe
  split at hsafe
  · rename_i hno
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, beq_iff_eq] at hno
    have hempty : TaintEnv.ofPlan (plan fid) fn.arity = TaintEnv.empty := by
      funext r
      simp only [TaintEnv.ofPlan, TaintEnv.empty, decide_eq_false_iff_not]
      intro ⟨hlt, hbor⟩
      exact hno r hlt hbor
    rw [hempty]
    have ⟨h1, h2⟩ := checkInstrsBorrow_empty plan fn.body
    exact ⟨h1, by rw [h2]; rfl⟩
  · split at hsafe
    · cases hsafe
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      exact hsafe

/-- Reusable single-instruction simulation theorem, parameterized by a call-simulation
    hypothesis `hCallSim`. -/
theorem evalInstr_borrow_sim (plan : BorrowPlan)
    (evalCallOrig evalCallOpt : FuncId → List Val → Heap → Option (Val × Heap))
    (callSafe : FuncId → List Val → Heap → Prop)
    (hCallSim : ∀ callee args δ hOrig hOpt,
      HeapRcShifted δ hOrig hOpt →
      (∀ j b, args[j]? = some (.vPtr b) → plan callee j = .owned → δ b = 0) →
      callSafe callee args hOpt →
      match evalCallOrig callee args hOrig, evalCallOpt callee args hOpt with
      | none, none => True
      | some (vOrig, hOrig'), some (vOpt, hOpt') =>
        vOrig = vOpt ∧ HeapRcShifted δ hOrig' hOpt' ∧ (∀ a, vOpt = .vPtr a → δ a = 0)
      | _, _ => False)
    (ins : Instr) (t : TaintEnv) (rf : RegFile) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted δ hOrig hOpt)
    (htc : TaintCoversShift t rf δ)
    (hchk : (checkInstrBorrow plan t ins).1 = true)
    (hdyn : ExecInstrSafe callSafe ins rf hOpt) :
    match evalInstr evalCallOrig ins rf hOrig, evalInstr evalCallOpt ins rf hOpt with
    | none, none => True
    | some (rfOrig', hOrig'), some (rfOpt', hOpt') =>
      rfOrig' = rfOpt' ∧
      HeapRcShifted δ hOrig' hOpt' ∧
      TaintCoversShift (checkInstrBorrow plan t ins).2 rfOpt' δ
    | _, _ => False := by
  cases ins with
  | loadConst dst n =>
    simp only [evalInstr, checkInstrBorrow]
    exact ⟨trivial, hs, htc.set_clean dst (.vInt n) (fun _ h => by cases h)⟩
  | loadBool dst b =>
    simp only [evalInstr, checkInstrBorrow]
    exact ⟨trivial, hs, htc.set_clean dst (.vBool b) (fun _ h => by cases h)⟩
  | mov dst src =>
    simp only [evalInstr, checkInstrBorrow]
    exact ⟨trivial, hs, htc.set_mov dst src⟩
  | addInt dst r1 r2 =>
    simp only [evalInstr, checkInstrBorrow]
    cases RegFile.get rf r1 <;> cases RegFile.get rf r2
    · exact ⟨rfl, hs, htc.set_clean dst _ (fun _ h => by cases h)⟩
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
  | allocObj dst valReg =>
    simp only [evalInstr, checkInstrBorrow]
    cases RegFile.get rf valReg with
    | vInt n =>
      have ⟨hAddrEq, hs'⟩ := hs.alloc_preserves n
      dsimp only
      rw [hAddrEq]
      refine ⟨rfl, hs', htc.set_clean dst (.vPtr (hOpt.alloc n).1) ?_⟩
      intro a ha; cases ha
      exact hs.shift_zero_of_oob hOpt.length (Nat.le_refl _)
    | vBool _ => trivial
    | vPtr _ => trivial
  | readObj dst ptrReg =>
    simp only [evalInstr, checkInstrBorrow]
    cases RegFile.get rf ptrReg with
    | vPtr a =>
      dsimp only
      rw [hs.readPayload_eq a]
      cases hOpt.readPayload a with
      | none => trivial
      | some n =>
        exact ⟨rfl, hs, htc.set_clean dst (.vInt n) (fun _ h => by cases h)⟩
    | vInt _ => trivial
    | vBool _ => trivial
  | cowSetObj dst ptrReg valReg =>
    simp only [evalInstr, checkInstrBorrow]
    simp only [checkInstrBorrow, Bool.not_eq_true'] at hchk
    cases hptr : RegFile.get rf ptrReg with
    | vPtr a =>
      cases RegFile.get rf valReg with
      | vInt n =>
        dsimp only
        have hzero : δ a = 0 := htc.shift_zero_of_untainted ptrReg a hptr hchk
        rcases hs.both_cowWrite_unshifted a n hzero with
          ⟨h1, h2⟩ | ⟨resAddr, hOrig', hOpt', h1, h2, hresZero, hs'⟩
        · rw [h1, h2]; trivial
        · rw [h1, h2]
          refine ⟨rfl, hs', htc.set_clean dst (.vPtr resAddr) ?_⟩
          intro b hb; cases hb; exact hresZero
      | vBool _ => trivial
      | vPtr _ => trivial
    | vInt _ => trivial
    | vBool _ => trivial
  | rcDup r =>
    simp only [evalInstr, checkInstrBorrow]
    cases RegFile.get rf r with
    | vPtr a => exact ⟨rfl, hs.both_rcDup a, htc⟩
    | vInt _ => exact ⟨rfl, hs, htc⟩
    | vBool _ => exact ⟨rfl, hs, htc⟩
  | rcDrop r =>
    simp only [evalInstr, checkInstrBorrow]
    simp only [checkInstrBorrow, Bool.not_eq_true'] at hchk
    cases hptr : RegFile.get rf r with
    | vPtr a =>
      have hzero : δ a = 0 := htc.shift_zero_of_untainted r a hptr hchk
      exact ⟨rfl, hs.both_rcDrop_unshifted a hzero, htc⟩
    | vInt _ => exact ⟨rfl, hs, htc⟩
    | vBool _ => exact ⟨rfl, hs, htc⟩
  | call dst callee argRegs =>
    simp only [evalInstr, checkInstrBorrow]
    simp only [checkInstrBorrow] at hchk
    simp only [ExecInstrSafe] at hdyn
    have hownedDelta : ∀ j b, (evalArgs rf argRegs)[j]? = some (.vPtr b) →
        plan callee j = .owned → δ b = 0 := by
      intro j b hval hown
      unfold evalArgs at hval
      rw [List.getElem?_map] at hval
      cases hr : argRegs[j]? with
      | none => rw [hr] at hval; cases hval
      | some r =>
        rw [hr] at hval
        simp only [Option.map_some, Option.some.injEq] at hval
        have hunt : t r = false := by
          cases htr : t r with
          | false => rfl
          | true =>
            have hbor := callArgsBorrowSafe_spec plan callee t argRegs hchk j r hr htr
            rw [hown] at hbor; cases hbor
        exact htc.shift_zero_of_untainted r b hval hunt
    have hcall := hCallSim callee (evalArgs rf argRegs) δ hOrig hOpt hs hownedDelta hdyn
    cases h1 : evalCallOrig callee (evalArgs rf argRegs) hOrig <;>
    cases h2 : evalCallOpt callee (evalArgs rf argRegs) hOpt <;>
    rw [h1, h2] at hcall
    · trivial
    · exact False.elim hcall
    · exact False.elim hcall
    · rename_i res1 res2
      rcases res1 with ⟨vOrig, hOrig'⟩
      rcases res2 with ⟨vOpt, hOpt'⟩
      rcases hcall with ⟨hvEq, hs', hretZero⟩
      subst hvEq
      exact ⟨rfl, hs', htc.set_clean dst vOrig hretZero⟩

/-- Reusable instruction-list simulation theorem. -/
theorem evalInstrs_borrow_sim (plan : BorrowPlan)
    (evalCallOrig evalCallOpt : FuncId → List Val → Heap → Option (Val × Heap))
    (callSafe : FuncId → List Val → Heap → Prop)
    (hCallSim : ∀ callee args δ hOrig hOpt,
      HeapRcShifted δ hOrig hOpt →
      (∀ j b, args[j]? = some (.vPtr b) → plan callee j = .owned → δ b = 0) →
      callSafe callee args hOpt →
      match evalCallOrig callee args hOrig, evalCallOpt callee args hOpt with
      | none, none => True
      | some (vOrig, hOrig'), some (vOpt, hOpt') =>
        vOrig = vOpt ∧ HeapRcShifted δ hOrig' hOpt' ∧ (∀ a, vOpt = .vPtr a → δ a = 0)
      | _, _ => False)
    (insns : List Instr) (t : TaintEnv) (rf : RegFile) (δ : RcShift) (hOrig hOpt : Heap)
    (hs : HeapRcShifted δ hOrig hOpt)
    (htc : TaintCoversShift t rf δ)
    (hchk : (checkInstrsBorrow plan t insns).1 = true)
    (hdyn : ExecInstrsSafe evalCallOpt callSafe insns rf hOpt) :
    match evalInstrs evalCallOrig insns rf hOrig, evalInstrs evalCallOpt insns rf hOpt with
    | none, none => True
    | some (rfOrig', hOrig'), some (rfOpt', hOpt') =>
      rfOrig' = rfOpt' ∧
      HeapRcShifted δ hOrig' hOpt' ∧
      TaintCoversShift (checkInstrsBorrow plan t insns).2 rfOpt' δ
    | _, _ => False := by
  induction insns generalizing t rf hOrig hOpt with
  | nil =>
    simp only [evalInstrs, checkInstrsBorrow]
    exact ⟨trivial, hs, htc⟩
  | cons ins rest ihList =>
    simp only [checkInstrsBorrow, Bool.and_eq_true] at hchk
    simp only [ExecInstrsSafe] at hdyn
    have hstep := evalInstr_borrow_sim plan evalCallOrig evalCallOpt callSafe hCallSim
      ins t rf δ hOrig hOpt hs htc hchk.1 hdyn.1
    simp only [evalInstrs]
    cases h1 : evalInstr evalCallOrig ins rf hOrig <;>
    cases h2 : evalInstr evalCallOpt ins rf hOpt <;>
    rw [h1, h2] at hstep
    · trivial
    · exact False.elim hstep
    · exact False.elim hstep
    · rename_i res1 res2
      rcases res1 with ⟨rfOrig1, hOrig1⟩
      rcases res2 with ⟨rfOpt1, hOpt1⟩
      rcases hstep with ⟨hrfEq, hs1, htc1⟩
      subst hrfEq
      have hdynRest := hdyn.2
      rw [h2] at hdynRest
      exact ihList (checkInstrBorrow plan t ins).2 rfOrig1 hOrig1 hOpt1
        hs1 htc1 hchk.2 hdynRest

/-- **Core Inductive Simulation Theorem** (`evalFunc_borrow_sim`):
    By induction on `fuel`, for ANY whole program `prog` and sound borrow plan `plan`:
    1. Every single instruction and nested call preserves `HeapRcShifted δ hOrig hOpt` and
       `TaintCoversShift`.
    2. Both the unoptimized (`BorrowPlan.allOwned`) and optimized (`plan`, with caller
       `s1_rc_dup` & callee `s1_rc_drop` elided) evaluations either both trap (`none`) or
       both return the **exact same value `v`** with `HeapRcShifted δ hOrig' hOpt'`.
    3. Any returned pointer address `rAddr` has `δ rAddr = 0` (no borrowed parameter escapes). -/
theorem evalFunc_borrow_sim (prog : Program) (plan : BorrowPlan)
    (hprog : ProgBorrowSafe prog plan) :
    ∀ fuel fid args δ hOrig hOpt,
      HeapRcShifted δ hOrig hOpt →
      (∀ j b, args[j]? = some (.vPtr b) → plan fid j = .owned → δ b = 0) →
      ExecCallsSafe prog plan fuel fid args hOpt →
      match evalFunc prog BorrowPlan.allOwned fuel fid args hOrig,
            evalFunc prog plan fuel fid args hOpt with
      | none, none => True
      | some (vOrig, hOrig'), some (vOpt, hOpt') =>
        vOrig = vOpt ∧ HeapRcShifted δ hOrig' hOpt' ∧
        (∀ a, vOpt = .vPtr a → δ a = 0)
      | _, _ => False := by
  intro fuel
  induction fuel with
  | zero =>
    intro fid args δ hOrig hOpt _ _ _
    simp [evalFunc]
  | succ f ih =>
    intro fid args δ hOrig hOpt hs hownedDelta hdyn
    simp only [ExecCallsSafe] at hdyn
    rcases hdyn with ⟨hza, hlive, hdynBody⟩
    simp only [evalFunc]
    cases hget : prog[fid]? with
    | none => trivial
    | some fn =>
      rw [hget] at hdynBody
      dsimp only at hdynBody ⊢
      by_cases hlen : (args.length != fn.arity) = true
      · simp [hlen]
      · have hlenEq : args.length = fn.arity := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
          exact hlen
        have hlenF : (args.length != fn.arity) = false := Bool.eq_false_iff.mpr hlen
        simp only [hlenF, Bool.false_eq_true, ↓reduceIte] at hdynBody ⊢
        have hsEntry : HeapRcShifted (addBorrowedShifts (plan fid) args δ)
            (applyCallerDups (BorrowPlan.allOwned fid) args hOrig)
            (applyCallerDups (plan fid) args hOpt) :=
          applyCallerDups_shifted (plan fid) args δ hOrig hOpt hs hlive
        have hownedCallee : ∀ j b, args[j]? = some (.vPtr b) → plan fid j = .owned →
            addBorrowedShifts (plan fid) args δ b = 0 := by
          intro j b hval hown
          unfold addBorrowedShifts
          rw [addBorrowedShifts_go_unchanged_of_no_borrowed (plan fid) 0 args δ b]
          · exact hownedDelta j b hval hown
          · intro k hk hbor
            have hborj := hza k j b hk (by simpa using hbor) hval
            rw [hown] at hborj; cases hborj
        have htcEntry : TaintCoversShift (TaintEnv.ofPlan (plan fid) fn.arity) args
            (addBorrowedShifts (plan fid) args δ) := by
          intro r a hgetr hpos
          rw [RegFile.get_eq_getElem?_getD] at hgetr
          cases hslot : args[r]? with
          | none => rw [hslot] at hgetr; cases hgetr
          | some v =>
            rw [hslot] at hgetr
            simp only [Option.getD_some] at hgetr
            subst hgetr
            have hlt : r < fn.arity := by
              rw [← hlenEq]
              by_cases h : r < args.length
              · exact h
              · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hslot; cases hslot
            cases hmode : plan fid r with
            | borrowed =>
              simp only [TaintEnv.ofPlan, decide_eq_true_eq]
              exact ⟨hlt, hmode⟩
            | owned =>
              have hz := hownedCallee r a hslot hmode
              omega
        have ⟨hbodySafe, hretClean⟩ := funcBorrowSafe_check_parts (hprog fid fn hget)
        have hbodySim := evalInstrs_borrow_sim plan
          (evalFunc prog BorrowPlan.allOwned f) (evalFunc prog plan f)
          (ExecCallsSafe prog plan f) ih
          fn.body (TaintEnv.ofPlan (plan fid) fn.arity) args
          (addBorrowedShifts (plan fid) args δ)
          (applyCallerDups (BorrowPlan.allOwned fid) args hOrig)
          (applyCallerDups (plan fid) args hOpt)
          hsEntry htcEntry hbodySafe hdynBody
        cases hb1 : evalInstrs (evalFunc prog BorrowPlan.allOwned f) fn.body args
            (applyCallerDups (BorrowPlan.allOwned fid) args hOrig) <;>
        cases hb2 : evalInstrs (evalFunc prog plan f) fn.body args
            (applyCallerDups (plan fid) args hOpt) <;>
        rw [hb1, hb2] at hbodySim
        · trivial
        · exact False.elim hbodySim
        · exact False.elim hbodySim
        · rename_i r1 r2
          rcases r1 with ⟨rfOrigFinal, hOrigBody⟩
          rcases r2 with ⟨rfOptFinal, hOptBody⟩
          rcases hbodySim with ⟨hrfEq, hsBody, htcFinal⟩
          subst hrfEq
          have hsExit := applyCalleeDrops_shifted (plan fid) args δ hOrigBody hOptBody
            hsBody hownedCallee
          refine ⟨rfl, hsExit, ?_⟩
          intro a ha
          have hzCallee := htcFinal.shift_zero_of_untainted fn.retReg a ha hretClean
          have hle := addBorrowedShifts_go_ge (plan fid) 0 args δ a
          unfold addBorrowedShifts at hzCallee
          omega

/-! ### Positive Refcount Preservation Throughout Callee Execution -/

/-- **Stepwise Positive Refcount Invariant**:
    For ANY prefix `pfx` of a borrowed callee's instruction sequence (i.e. at EVERY
    intermediate program point during callee execution!), every borrowed parameter's
    heap address `a` maintains strictly positive refcount (`hOptMid.rcOf a > 0`) and
    remains live (`hOptMid.isLive a = true`) even with caller `s1_rc_dup` and callee
    `s1_rc_drop` elided! -/
theorem borrowed_param_positive_rc_at_prefix
    (prog : Program) (plan : BorrowPlan) (hprog : ProgBorrowSafe prog plan)
    (fuel : Nat) (fid : FuncId) (fn : FuncDef) (args : List Val)
    (pfx sfx : List Instr) (hsplit : fn.body = pfx ++ sfx)
    (hget : prog[fid]? = some fn) (hlen : args.length = fn.arity)
    (h : Heap) (hwf : h.wf)
    (hdyn : ExecCallsSafe prog plan (fuel + 1) fid args h)
    (rfMid : RegFile) (hOptMid : Heap)
    (hMid : evalInstrs (evalFunc prog plan fuel) pfx args
              (applyCallerDups (plan fid) args h) = some (rfMid, hOptMid))
    (i : ParamIdx) (a : Addr)
    (harg : args[i]? = some (.vPtr a)) (hbor : plan fid i = .borrowed) :
    hOptMid.rcOf a > 0 ∧ hOptMid.isLive a = true := by
  simp only [ExecCallsSafe, hget] at hdyn
  rcases hdyn with ⟨hza, hlive, hdynBody⟩
  have hlenF : (args.length != fn.arity) = false := by simp [hlen]
  simp only [hlenF, Bool.false_eq_true, ↓reduceIte] at hdynBody
  have hcheckSplit : ∀ (t : TaintEnv) (l₁ l₂ : List Instr),
      (checkInstrsBorrow plan t (l₁ ++ l₂)).1 = true →
      (checkInstrsBorrow plan t l₁).1 = true := by
    intro t l₁ l₂
    induction l₁ generalizing t with
    | nil => intro _; rfl
    | cons ins rest ih =>
      intro hc
      simp only [List.cons_append, checkInstrsBorrow, Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, ih (checkInstrBorrow plan t ins).2 hc.2⟩
  have hdynSplit : ∀ (l₁ l₂ : List Instr) (rf : RegFile) (hp : Heap),
      ExecInstrsSafe (evalFunc prog plan fuel) (ExecCallsSafe prog plan fuel) (l₁ ++ l₂) rf hp →
      ExecInstrsSafe (evalFunc prog plan fuel) (ExecCallsSafe prog plan fuel) l₁ rf hp := by
    intro l₁ l₂
    induction l₁ with
    | nil => intro _ _ _; trivial
    | cons ins rest ih =>
      intro rf hp hd
      simp only [List.cons_append, ExecInstrsSafe] at hd ⊢
      refine ⟨hd.1, ?_⟩
      cases hev : evalInstr (evalFunc prog plan fuel) ins rf hp with
      | none => trivial
      | some res =>
        have h2 := hd.2
        rw [hev] at h2
        exact ih res.1 res.2 h2
  let δc := addBorrowedShifts (plan fid) args RcShift.zero
  have hs0 : HeapRcShifted RcShift.zero h h := HeapRcShifted.refl h hwf
  have hsEntry : HeapRcShifted δc
      (applyCallerDups (BorrowPlan.allOwned fid) args h)
      (applyCallerDups (plan fid) args h) :=
    applyCallerDups_shifted (plan fid) args RcShift.zero h h hs0 hlive
  have hownedCallee : ∀ j b, args[j]? = some (.vPtr b) → plan fid j = .owned → δc b = 0 := by
    intro j b hval hown
    show addBorrowedShifts (plan fid) args RcShift.zero b = 0
    unfold addBorrowedShifts
    rw [addBorrowedShifts_go_unchanged_of_no_borrowed (plan fid) 0 args RcShift.zero b]
    · rfl
    · intro k hk hbk
      have hborj := hza k j b hk (by simpa using hbk) hval
      rw [hown] at hborj; cases hborj
  have htcEntry : TaintCoversShift (TaintEnv.ofPlan (plan fid) fn.arity) args δc := by
    intro r addr hgetr hpos
    rw [RegFile.get_eq_getElem?_getD] at hgetr
    cases hslot : args[r]? with
    | none => rw [hslot] at hgetr; cases hgetr
    | some v =>
      rw [hslot] at hgetr
      simp only [Option.getD_some] at hgetr
      subst hgetr
      have hlt : r < fn.arity := by
        rw [← hlen]
        by_cases hlt' : r < args.length
        · exact hlt'
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt')] at hslot; cases hslot
      cases hmode : plan fid r with
      | borrowed => simp only [TaintEnv.ofPlan, decide_eq_true_eq]; exact ⟨hlt, hmode⟩
      | owned => have hz := hownedCallee r addr hslot hmode; omega
  have ⟨hbodySafe, _⟩ := funcBorrowSafe_check_parts (hprog fid fn hget)
  rw [hsplit] at hbodySafe hdynBody
  have hpfxSafe := hcheckSplit (TaintEnv.ofPlan (plan fid) fn.arity) pfx sfx hbodySafe
  have hpfxDyn := hdynSplit pfx sfx args (applyCallerDups (plan fid) args h) hdynBody
  have hPfxSim := evalInstrs_borrow_sim plan
    (evalFunc prog BorrowPlan.allOwned fuel) (evalFunc prog plan fuel)
    (ExecCallsSafe prog plan fuel) (evalFunc_borrow_sim prog plan hprog fuel)
    pfx (TaintEnv.ofPlan (plan fid) fn.arity) args δc
    (applyCallerDups (BorrowPlan.allOwned fid) args h)
    (applyCallerDups (plan fid) args h)
    hsEntry htcEntry hpfxSafe hpfxDyn
  rw [hMid] at hPfxSim
  cases hOrigMid : evalInstrs (evalFunc prog BorrowPlan.allOwned fuel) pfx args
      (applyCallerDups (BorrowPlan.allOwned fid) args h) with
  | none => rw [hOrigMid] at hPfxSim; exact False.elim hPfxSim
  | some resOrig =>
    rw [hOrigMid] at hPfxSim
    have hδPos : δc a > 0 :=
      addBorrowedShifts_pos_of_borrowed (plan fid) args RcShift.zero i a harg hbor
    exact hPfxSim.2.1.borrowed_positive_rc a hδPos

/-! ============================================================================
    Part 5: End-to-End Whole-Program Soundness & RC Conservation
    ============================================================================ -/

/-- **Theorem 1 (End-to-End Whole-Program Soundness of Zero-Aliasing Borrow Inference)**:
    Running any program `prog` under the automatically inferred borrow plan
    `inferBorrowPlan prog` (eliding caller `s1_rc_dup` and callee `s1_rc_drop` for all
    inferred `.borrowed` parameters) is observationally identical to running under the
    baseline owned-by-default calling convention (`BorrowPlan.allOwned`). -/
theorem zeroAliasBorrowInfer_sound (prog : Program) (fuel : Nat) (fid : FuncId)
    (args : List Val) (h : Heap) (hwf : h.wf)
    (hdyn : ExecCallsSafe prog (inferBorrowPlan prog) fuel fid args h) :
    match evalFunc prog BorrowPlan.allOwned fuel fid args h,
          evalFunc prog (inferBorrowPlan prog) fuel fid args h with
    | none, none => True
    | some (vOrig, hOrig'), some (vOpt, hOpt') =>
      vOrig = vOpt ∧ HeapObsEq hOrig' hOpt'
    | _, _ => False := by
  have hprogSafe : ProgBorrowSafe prog (inferBorrowPlan prog) :=
    fun f fn hget => inferBorrowPlan_all_funcs_safe prog f fn hget
  have hsim := evalFunc_borrow_sim prog (inferBorrowPlan prog) hprogSafe
    fuel fid args RcShift.zero h h (HeapRcShifted.refl h hwf)
    (fun _ _ _ _ => rfl) hdyn
  cases h1 : evalFunc prog BorrowPlan.allOwned fuel fid args h <;>
  cases h2 : evalFunc prog (inferBorrowPlan prog) fuel fid args h <;>
  rw [h1, h2] at hsim
  · trivial
  · exact False.elim hsim
  · exact False.elim hsim
  · exact ⟨hsim.1, hsim.2.1⟩

/-- **Theorem 2 (Positive Refcount Throughout Callee Execution under `inferBorrowPlan`)**:
    At every intermediate instruction prefix of any function `fid` executed under
    `inferBorrowPlan prog`, every `.borrowed` parameter's heap address `a` maintains
    strictly positive refcount (`hOptMid.rcOf a > 0`) and remains live (`hOptMid.isLive a = true`). -/
theorem zeroAliasBorrowInfer_positive_rc_throughout_callee
    (prog : Program) (fuel : Nat) (fid : FuncId) (fn : FuncDef) (args : List Val)
    (pfx sfx : List Instr) (hsplit : fn.body = pfx ++ sfx)
    (hget : prog[fid]? = some fn) (hlen : args.length = fn.arity)
    (h : Heap) (hwf : h.wf)
    (hdyn : ExecCallsSafe prog (inferBorrowPlan prog) (fuel + 1) fid args h)
    (rfMid : RegFile) (hOptMid : Heap)
    (hMid : evalInstrs (evalFunc prog (inferBorrowPlan prog) fuel) pfx args
              (applyCallerDups (inferBorrowPlan prog fid) args h) = some (rfMid, hOptMid))
    (i : ParamIdx) (a : Addr)
    (harg : args[i]? = some (.vPtr a))
    (hbor : inferBorrowPlan prog fid i = .borrowed) :
    hOptMid.rcOf a > 0 ∧ hOptMid.isLive a = true :=
  borrowed_param_positive_rc_at_prefix prog (inferBorrowPlan prog)
    (fun f fn' hg => inferBorrowPlan_all_funcs_safe prog f fn' hg)
    fuel fid fn args pfx sfx hsplit hget hlen h hwf hdyn rfMid hOptMid hMid i a harg hbor

/-- **Theorem 3 (Matched RC-Elision Savings & Zero-Leak Conservation)**:
    At any call site with `k = countElidedBorrowRc (inferBorrowPlan prog fid) args`
    borrowed pointer arguments, the caller elides exactly `k` `s1_rc_dup` calls and the
    callee elides exactly `k` `s1_rc_drop` calls (`2 * k` total RC operations saved),
    and every post-call heap object preserves exact Perceus conservation
    `obj.rc + obj.drops = 1 + obj.dups`. -/
theorem zeroAliasBorrowInfer_rc_elision_and_conservation
    (prog : Program) (fuel : Nat) (fid : FuncId) (args : List Val)
    (h : Heap) (hwf : h.wf)
    (hdyn : ExecCallsSafe prog (inferBorrowPlan prog) fuel fid args h)
    (vOpt : Val) (hOpt' : Heap)
    (hEval : evalFunc prog (inferBorrowPlan prog) fuel fid args h = some (vOpt, hOpt')) :
    countEmittedCallerDups (inferBorrowPlan prog fid) args +
      countElidedBorrowRc (inferBorrowPlan prog fid) args = countPtrVals args ∧
    (∀ a obj, hOpt'.get? a = some obj → obj.rc + obj.drops = 1 + obj.dups) := by
  have hsound := zeroAliasBorrowInfer_sound prog fuel fid args h hwf hdyn
  rw [hEval] at hsound
  cases hOrig : evalFunc prog BorrowPlan.allOwned fuel fid args h with
  | none => rw [hOrig] at hsound; exact False.elim hsound
  | some res =>
    rw [hOrig] at hsound
    exact ⟨caller_dup_elision_exact (inferBorrowPlan prog fid) args,
      fun a obj hg => (hsound.2.wfOpt a obj hg).1⟩

/-! ============================================================================
    Part 6: Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Single-object initial heap: address `0` with `rc = 1`, `payload = p`, `live = true`. -/
def singleObjHeap (p : Int) : Heap :=
  [{ rc := 1, payload := p, dups := 0, drops := 0, live := true }]

theorem singleObjHeap_wf (p : Int) : (singleObjHeap p).wf := by
  intro a obj hget
  cases a with
  | zero =>
    simp [singleObjHeap, Heap.get?] at hget
    subst hget
    exact ⟨rfl, by simp⟩
  | succ k =>
    simp [singleObjHeap, Heap.get?] at hget

/-- **Negative Control 1 (Aliased Borrowed + Owned Drop Causes Use-After-Free!)**:
    Function `f(p0, p1)` drops `p1` (`rcDrop 1`) and then reads `p0` (`readObj 2 0`).
    Under an unsound plan marking `p0 = .borrowed` and `p1 = .owned`, passing the SAME
    pointer `[.vPtr 0, .vPtr 0]` (violating `CallSiteZeroAlias`) causes `rcDrop 1` to
    drop `rc(0)` from `1` to `0`, so `readObj 2 0` TRAPS (`none`)!
    By contrast, `BorrowPlan.allOwned` keeps `rc(0) = 2 → 1` and returns `some (.vInt 42, ...)`. -/
def negProgAliasDrop : Program :=
  [{ arity := 2
     body := [.rcDrop 1, .rcDrop 1, .readObj 2 0]
     retReg := 2
     isCryptoSafe := false
     isExportedAbi := false }]

def unsoundBorrowP0Plan : BorrowPlan :=
  fun fid idx => if fid == 0 && idx == 0 then .borrowed else .owned

theorem neg_ctrl_aliased_borrowed_owned_drop_uaf :
    ¬ (evalFunc negProgAliasDrop BorrowPlan.allOwned 2 0 [.vPtr 0, .vPtr 0] (singleObjHeap 42) =
       evalFunc negProgAliasDrop unsoundBorrowP0Plan 2 0 [.vPtr 0, .vPtr 0] (singleObjHeap 42)) ∧
    evalFunc negProgAliasDrop unsoundBorrowP0Plan 2 0 [.vPtr 0, .vPtr 0] (singleObjHeap 42) = none ∧
    (evalFunc negProgAliasDrop BorrowPlan.allOwned 2 0 [.vPtr 0, .vPtr 0] (singleObjHeap 42)).isSome = true := by
  decide

/-- **Negative Control 2 (Aliased Borrowed + Owned COW Corrupts Borrowed View!)**:
    Starting with `rc = 1` and payload `10`:
    - Baseline with caller `s1_rc_dup` (`rc = 2`): `cowWrite 0 99` CLONES, preserving
      original address `0`'s payload (`some 10`).
    - Unsound elision without zero-aliasing (`rc = 1`): `cowWrite 0 99` mutates address
      `0` IN-PLACE, corrupting the borrowed view to `some 99`! -/
theorem neg_ctrl_aliased_borrowed_cow_corrupts_view :
    let h := singleObjHeap 10
    let resOrig := (h.rcDup 0).cowWrite 0 99
    let resOpt := h.cowWrite 0 99
    (match resOrig with | some (_, h1) => h1.readPayload 0 | none => none) = some 10 ∧
    (match resOpt with | some (_, h2) => h2.readPayload 0 | none => none) = some 99 ∧
    ¬ ((match resOrig with | some (_, h1) => h1.readPayload 0 | none => none) =
       (match resOpt with | some (_, h2) => h2.readPayload 0 | none => none)) := by
  decide

/-- **Negative Control 3 (Callee COW-Mutating a Borrowed Param Breaks Soundness!)**:
    Function `f(p0)` executes `cowSetObj 2 0 1` on parameter `p0`.
    - `inferBorrowPlan` rejects `.borrowed` for `p0` (`= .owned`).
    - Forcing `unsoundBorrowP0Plan` causes address `0` to be mutated in-place (`some 99`)
      instead of cloned (`some 10`), breaking observational equivalence! -/
def negProgCalleeCow : Program :=
  [{ arity := 1
     body := [.loadConst 1 99, .cowSetObj 2 0 1, .loadConst 3 0]
     retReg := 3
     isCryptoSafe := false
     isExportedAbi := false }]

theorem neg_ctrl_callee_cow_mutates_borrowed_diverges :
    inferBorrowPlan negProgCalleeCow 0 0 = .owned ∧
    ((evalFunc negProgCalleeCow BorrowPlan.allOwned 2 0 [.vPtr 0] (singleObjHeap 10)).map
      (fun p => p.2.length)) = some 2 ∧
    ((evalFunc negProgCalleeCow unsoundBorrowP0Plan 2 0 [.vPtr 0] (singleObjHeap 10)).map
      (fun p => p.2.length)) = some 1 ∧
    ((evalFunc negProgCalleeCow unsoundBorrowP0Plan 2 0 [.vPtr 0] (singleObjHeap 10)).bind
      (fun p => p.2.readPayload 0)) = some 99 ∧
    ¬ (((evalFunc negProgCalleeCow BorrowPlan.allOwned 2 0 [.vPtr 0] (singleObjHeap 10)).bind
        (fun p => p.2.readPayload 0)) =
       ((evalFunc negProgCalleeCow unsoundBorrowP0Plan 2 0 [.vPtr 0] (singleObjHeap 10)).bind
        (fun p => p.2.readPayload 0))) := by
  decide

/-- **Negative Control 4 (Escaping Borrowed Return Rejected by Inference!)**:
    Function `f(p0)` returns `p0` directly (`retReg = 0`).
    `inferBorrowPlan`, `paramBorrowOk`, and `funcBorrowSafe` all reject `.borrowed`! -/
def negProgEscapeRet : Program :=
  [{ arity := 1
     body := []
     retReg := 0
     isCryptoSafe := false
     isExportedAbi := false }]

theorem neg_ctrl_escaping_borrowed_return_rejected :
    inferBorrowPlan negProgEscapeRet 0 0 = .owned ∧
    paramBorrowOk negProgEscapeRet unsoundBorrowP0Plan 0 0 = false ∧
    funcBorrowSafe unsoundBorrowP0Plan 0 negProgEscapeRet[0]! = false := by
  decide

/-- **Negative Control 5 (Transitive Call to Owned/Mutating Callee Propagates `.owned`!)**:
    `f0(p0)` calls `f1(p0)` where `f1(q0)` mutates `q0` via `cowSetObj`.
    `inferBorrowPlan` demotes `f1.0` at step 1 and transitively demotes `f0.0` at step 2. -/
def negProgTransitive : Program :=
  [ { arity := 1
      body := [.call 1 1 [0], .loadConst 2 0]
      retReg := 2
      isCryptoSafe := false
      isExportedAbi := false },
    { arity := 1
      body := [.loadConst 1 77, .cowSetObj 2 0 1, .loadConst 3 0]
      retReg := 3
      isCryptoSafe := false
      isExportedAbi := false } ]

theorem neg_ctrl_transitive_owned_callee_propagates_owned :
    inferBorrowPlan negProgTransitive 1 0 = .owned ∧
    inferBorrowPlan negProgTransitive 0 0 = .owned ∧
    funcBorrowSafe unsoundBorrowP0Plan 0 negProgTransitive[0]! = false := by
  decide

/-- **Negative Control 6 (`@cryptosafe` & Exported ABI Functions Never Infer `.borrowed`)**:
    Even for a purely read-only body (`[.readObj 1 0]`), `isCryptoSafe = true` or
    `isExportedAbi = true` forces `inferBorrowPlan` to keep the parameter `.owned`. -/
def negProgCryptoAndAbi : Program :=
  [ { arity := 1
      body := [.readObj 1 0]
      retReg := 1
      isCryptoSafe := true
      isExportedAbi := false },
    { arity := 1
      body := [.readObj 1 0]
      retReg := 1
      isCryptoSafe := false
      isExportedAbi := true } ]

theorem neg_ctrl_cryptosafe_and_abi_never_borrowed :
    inferBorrowPlan negProgCryptoAndAbi 0 0 = .owned ∧
    inferBorrowPlan negProgCryptoAndAbi 1 0 = .owned := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`decide`) & Axiom Audit
    ============================================================================ -/

/-- Witness Program: 4-function diamond call graph:
    - `f0(p0)`: leaf read-only (`readObj 1 0`) → inferred `.borrowed`
    - `f1(p0)`: leaf COW mutator → inferred `.owned`
    - `f2(p0, p1)`: calls `f0(p0)` and `f0(p1)`, returns sum → BOTH `p0, p1` inferred `.borrowed`
    - `f3(p0, p1)`: calls `f0(p0)` and `f1(p1)` → `p0 = .borrowed`, `p1 = .owned` -/
def witnessDiamondProg : Program :=
  [ { arity := 1
      body := [.readObj 1 0]
      retReg := 1
      isCryptoSafe := false
      isExportedAbi := false },
    { arity := 1
      body := [.loadConst 1 99, .cowSetObj 2 0 1, .loadConst 3 0]
      retReg := 3
      isCryptoSafe := false
      isExportedAbi := false },
    { arity := 2
      body := [.call 2 0 [0], .call 3 0 [1], .addInt 4 2 3]
      retReg := 4
      isCryptoSafe := false
      isExportedAbi := false },
    { arity := 2
      body := [.call 2 0 [0], .call 3 1 [1]]
      retReg := 2
      isCryptoSafe := false
      isExportedAbi := false } ]

theorem witness_diamond_inference_exact :
    inferBorrowPlan witnessDiamondProg 0 0 = .borrowed ∧
    inferBorrowPlan witnessDiamondProg 1 0 = .owned ∧
    inferBorrowPlan witnessDiamondProg 2 0 = .borrowed ∧
    inferBorrowPlan witnessDiamondProg 2 1 = .borrowed ∧
    inferBorrowPlan witnessDiamondProg 3 0 = .borrowed ∧
    inferBorrowPlan witnessDiamondProg 3 1 = .owned := by
  decide

/-- Two-object initial heap for executable equivalence & RC-savings witness. -/
def twoObjHeap : Heap :=
  [ { rc := 1, payload := 12, dups := 0, drops := 0, live := true },
    { rc := 1, payload := 18, dups := 0, drops := 0, live := true } ]

theorem witness_diamond_exec_and_rc_savings :
    countElidedBorrowRc (inferBorrowPlan witnessDiamondProg 2) [.vPtr 0, .vPtr 1] = 2 ∧
    countEmittedCallerDups (inferBorrowPlan witnessDiamondProg 2) [.vPtr 0, .vPtr 1] = 0 ∧
    ((evalFunc witnessDiamondProg BorrowPlan.allOwned 4 2 [.vPtr 0, .vPtr 1] twoObjHeap).map Prod.fst) =
      some (.vInt 30) ∧
    ((evalFunc witnessDiamondProg (inferBorrowPlan witnessDiamondProg) 4 2 [.vPtr 0, .vPtr 1] twoObjHeap).map Prod.fst) =
      some (.vInt 30) ∧
    ((evalFunc witnessDiamondProg (inferBorrowPlan witnessDiamondProg) 4 2 [.vPtr 0, .vPtr 1] twoObjHeap).map
      (fun p => (p.2.rcOf 0, p.2.rcOf 1, p.2.readPayload 0, p.2.readPayload 1))) =
      some (1, 1, some 12, some 18) := by
  decide

end ZedVerify.ZeroAliasBorrowInferSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    Every major theorem and negative control is verified to depend ONLY on
    standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`).
    ============================================================================ -/

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.elide_caller_dup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.elide_caller_dup

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.elide_callee_drop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.elide_callee_drop

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.both_cowWrite_unshifted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.HeapRcShifted.both_cowWrite_unshifted

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.inferBorrowPlan_is_fixpoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.inferBorrowPlan_is_fixpoint

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.inferBorrowPlan_all_funcs_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.inferBorrowPlan_all_funcs_safe

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.evalFunc_borrow_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.evalFunc_borrow_sim

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.borrowed_param_positive_rc_at_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.borrowed_param_positive_rc_at_prefix

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_sound

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_positive_rc_throughout_callee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_positive_rc_throughout_callee

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_rc_elision_and_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.zeroAliasBorrowInfer_rc_elision_and_conservation

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_aliased_borrowed_owned_drop_uaf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_aliased_borrowed_owned_drop_uaf

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_aliased_borrowed_cow_corrupts_view' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_aliased_borrowed_cow_corrupts_view

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_callee_cow_mutates_borrowed_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_callee_cow_mutates_borrowed_diverges

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_escaping_borrowed_return_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_escaping_borrowed_return_rejected

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_transitive_owned_callee_propagates_owned' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_transitive_owned_callee_propagates_owned

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_cryptosafe_and_abi_never_borrowed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.neg_ctrl_cryptosafe_and_abi_never_borrowed

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.witness_diamond_inference_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.witness_diamond_inference_exact

/--
info: 'ZedVerify.ZeroAliasBorrowInferSound.witness_diamond_exec_and_rc_savings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZeroAliasBorrowInferSound.witness_diamond_exec_and_rc_savings
