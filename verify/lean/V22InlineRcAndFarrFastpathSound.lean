/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#352):
  `v22` Inline x86-64 Fast Paths for `s1_rc_dup`, `s1_rc_drop`, Flat-Array `get`, &
  `rc == 1 && elem_rc == 0` In-Place Flat-Array `set`

  Mirrors:
    - `zed/backend/x64_full/x64_v11_inline_rc_farr.zed`
    - `zed/backend/x64_full/x64_v11_inline_rc_farr_helpers.zed`
  Scope: Formalizes a mechanized Lean 4 model of the inline x86-64 RC and flat-array fast-path pass's invariants.
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22InlineRcAndFarrFastpathSound.lean
-/

namespace ZedVerify.V22InlineRcAndFarrFastpathSound

/-! ## 1. `S1_ABI` Header/Meta Constants & RC-Tracked Heap Model -/

def RC_IMMORTAL : Int := -1
def RC_UNIQUE : Int := 1
def MAX_I64 : Int := 9223372036854775807
def FLAT_SCALAR_META : Nat := 16385   -- `S1_ARR_META_FLAT (16384) | S1_KIND_ARR (1)`, `elem_rc = 0`
def FLAT_RC_META : Nat := 16393       -- `FLAT_SCALAR_META | elem_rc_bit (8)`
def WTRIE_SCALAR_META : Nat := 4097   -- `S1_ARR_META_WIDE_TRIE (4096) | S1_KIND_ARR (1)`
def SHARED_COW_META : Nat := 24577    -- `FLAT_SCALAR_META | S1_ARR_META_SHARED_COW (8192)`

def isFlatScalarMeta (hdrMeta : Nat) : Bool := hdrMeta == FLAT_SCALAR_META
def hasElemRc (hdrMeta : Nat) : Bool := (hdrMeta / 8) % 2 == 1

/-- Heap object header + array payload mirroring `S1RcHdr` (`rc`, `meta`) and `S1Arr` (`elems`). -/
structure HeapObj where
  rc : Int
  hdrMeta : Nat
  elems : List Nat
  deriving Repr, DecidableEq

/-- 1-indexed heap (`addr = 0` is null; `addr = k + 1` lives at `heap[k]?`). -/
abbrev Heap := List (Option HeapObj)

def heapGet (h : Heap) (p : Nat) : Option HeapObj :=
  if p == 0 then none else (h[p - 1]?).join

def heapSet (h : Heap) (p : Nat) (v : Option HeapObj) : Heap :=
  if p == 0 then h else h.set (p - 1) v

def heapAlloc (h : Heap) (obj : HeapObj) : Heap × Nat :=
  (h ++ [some obj], h.length + 1)

/-- Number of live non-immortal (`rc > 0`) objects in `h` (0 means zero leaks). -/
def liveCount (h : Heap) : Nat :=
  h.countP (fun o => match o with | some obj => decide (obj.rc > 0) | none => false)

theorem heapGet_set_self (h : Heap) (p : Nat) (v : Option HeapObj)
    (hp1 : p ≥ 1) (hpl : p ≤ h.length) : heapGet (heapSet h p v) p = v := by
  have hne : (p == 0) = false := beq_false_of_ne (by omega)
  simp [heapGet, heapSet, hne, List.getElem?_set_self (by omega : p - 1 < h.length)]

theorem heapGet_alloc_self (h : Heap) (obj : HeapObj) :
    heapGet (heapAlloc h obj).1 (heapAlloc h obj).2 = some obj := by
  simp [heapGet, heapAlloc]

theorem heapGet_alloc_old (h : Heap) (obj : HeapObj) (p : Nat) (hpl : p ≤ h.length) :
    heapGet (heapAlloc h obj).1 p = heapGet h p := by
  by_cases hp0 : p = 0
  · subst hp0; rfl
  · simp [heapGet, heapAlloc, beq_false_of_ne hp0, List.getElem?_append_left (by omega : p - 1 < h.length)]

/-! ## 2. Reference `rt_shim.c` Semantics vs Inline Fast Paths -/

def rtRcDup (h : Heap) (p : Nat) : Heap :=
  match heapGet h p with
  | none => h
  | some obj =>
      if obj.rc > 0 ∧ obj.rc < MAX_I64 then heapSet h p (some { obj with rc := obj.rc + 1 }) else h

/-- Inline x86-64 `s1_rc_dup` (`test ptr; je; mov tmp,[p-16]; test tmp; jle; add tmp,1; jo; mov`). -/
def inlineRcDup (h : Heap) (p : Nat) : Heap :=
  if p == 0 then h
  else match heapGet h p with
  | none => h
  | some obj =>
      if obj.rc ≤ 0 then h
      else if obj.rc + 1 > MAX_I64 then h
      else heapSet h p (some { obj with rc := obj.rc + 1 })

def rtRcDrop : Nat → Heap → Nat → Heap
  | 0, h, _ => h
  | fuel + 1, h, p =>
      if p == 0 then h
      else match heapGet h p with
      | none => h
      | some obj =>
          if obj.rc < 0 then h
          else if obj.rc ≤ 1 then
            let h1 := heapSet h p none
            if hasElemRc obj.hdrMeta then obj.elems.foldl (rtRcDrop fuel) h1 else h1
          else heapSet h p (some { obj with rc := obj.rc - 1 })

/-- Inline x86-64 `s1_rc_drop`: decrements inline on `rc > 1`, preserves null/immortal, cold on `rc ≤ 1`. -/
def inlineRcDrop (fuel : Nat) (h : Heap) (p : Nat) : Heap :=
  if p == 0 then h
  else match heapGet h p with
  | none => h
  | some obj =>
      if obj.rc > 1 then heapSet h p (some { obj with rc := obj.rc - 1 })
      else if obj.rc < 0 then h
      else rtRcDrop fuel h p

def rtArrGet (h : Heap) (p : Nat) (idx : Int) : Option Nat :=
  match heapGet h p with
  | none => none
  | some obj => if 0 ≤ idx ∧ idx.toNat < obj.elems.length then obj.elems[idx.toNat]? else none

def inlineFarrGet (h : Heap) (p : Nat) (idx : Int) : Option Nat :=
  if p == 0 then rtArrGet h p idx
  else match heapGet h p with
  | none => rtArrGet h p idx
  | some obj =>
      if isFlatScalarMeta obj.hdrMeta && decide (0 ≤ idx ∧ idx.toNat < obj.elems.length) then
        obj.elems[idx.toNat]?
      else rtArrGet h p idx

def rtArrSet (fuel : Nat) (h : Heap) (p : Nat) (idx : Int) (val : Nat) : Heap × Nat :=
  match heapGet h p with
  | none => (h, p)
  | some obj =>
      if !(0 ≤ idx ∧ idx.toNat < obj.elems.length) then (h, p)
      else
        let i := idx.toNat
        if obj.rc == RC_UNIQUE then
          let h1 := if hasElemRc obj.hdrMeta then
              let hDup := rtRcDup h val
              match obj.elems[i]? with | some oldV => rtRcDrop fuel hDup oldV | none => hDup
            else h
          (heapSet h1 p (some { obj with elems := obj.elems.set i val }), p)
        else if obj.rc > 1 then
          let hDec := heapSet h p (some { obj with rc := obj.rc - 1 })
          let hDupElems := if hasElemRc obj.hdrMeta then obj.elems.foldl rtRcDup hDec else hDec
          let hAdj := if hasElemRc obj.hdrMeta then
              let hDupV := rtRcDup hDupElems val
              match obj.elems[i]? with | some oldV => rtRcDrop fuel hDupV oldV | none => hDupV
            else hDupElems
          heapAlloc hAdj { rc := RC_UNIQUE, hdrMeta := obj.hdrMeta, elems := obj.elems.set i val }
        else (h, p)

def inlineFarrSet (fuel : Nat) (h : Heap) (p : Nat) (idx : Int) (val : Nat) : Heap × Nat :=
  if p == 0 then rtArrSet fuel h p idx val
  else match heapGet h p with
  | none => rtArrSet fuel h p idx val
  | some obj =>
      if isFlatScalarMeta obj.hdrMeta && decide (obj.rc == RC_UNIQUE) &&
         decide (0 ≤ idx ∧ idx.toNat < obj.elems.length) then
        (heapSet h p (some { obj with elems := obj.elems.set idx.toNat val }), p)
      else rtArrSet fuel h p idx val

/-! ## 3. Exact Equivalence, Perceus RC Balance, COW Isolation & Zero-Leak Proofs -/

/-- **Inline `rc_dup` Soundness**: bit-exact heap equivalence with `rtRcDup` for ALL inputs. -/
theorem inlineRcDup_eq_rtRcDup (h : Heap) (p : Nat) : inlineRcDup h p = rtRcDup h p := by
  unfold inlineRcDup rtRcDup
  by_cases hp0 : p = 0
  · subst hp0; simp [heapGet]
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
    cases hget : heapGet h p with
    | none => rfl
    | some obj =>
        dsimp only
        by_cases hpos : obj.rc > 0
        · have hnotle : ¬ obj.rc ≤ 0 := by omega
          by_cases hlt : obj.rc < MAX_I64
          · have hnotgt : ¬ obj.rc + 1 > MAX_I64 := by omega
            simp [hpos, hlt, hnotle, hnotgt]
          · have hgt : obj.rc + 1 > MAX_I64 := by omega
            simp [hpos, hlt, hnotle, hgt]
        · have hle : obj.rc ≤ 0 := by omega
          simp [hpos, hle]

/-- **Inline `rc_drop` Soundness**: bit-exact heap equivalence with `rtRcDrop` for ALL inputs. -/
theorem inlineRcDrop_eq_rtRcDrop (fuel : Nat) (h : Heap) (p : Nat) :
    inlineRcDrop (fuel + 1) h p = rtRcDrop (fuel + 1) h p := by
  unfold inlineRcDrop rtRcDrop
  by_cases hp0 : p = 0
  · subst hp0; simp
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
    cases hget : heapGet h p with
    | none => rfl
    | some obj =>
        dsimp only
        by_cases hgt1 : obj.rc > 1
        · have hnotlt : ¬ obj.rc < 0 := by omega
          have hnotle : ¬ obj.rc ≤ 1 := by omega
          simp [hgt1, hnotlt, hnotle]
        · by_cases hlt0 : obj.rc < 0 <;> simp [hgt1, hlt0]

/-- **Immortal Object Preservation**: both `inlineRcDup` and `inlineRcDrop` leave `rc = -1` untouched. -/
theorem immortal_rc_invariant (fuel : Nat) (h : Heap) (p : Nat) (obj : HeapObj)
    (hget : heapGet h p = some obj) (himm : obj.rc = RC_IMMORTAL) :
    inlineRcDup h p = h ∧ inlineRcDrop (fuel + 1) h p = h := by
  constructor
  · unfold inlineRcDup; by_cases hp0 : p = 0
    · simp [hp0]
    · simp [beq_false_of_ne hp0, hget, himm, RC_IMMORTAL]
  · unfold inlineRcDrop; by_cases hp0 : p = 0
    · simp [hp0]
    · simp [beq_false_of_ne hp0, hget, himm, RC_IMMORTAL]

/-- **Inline Flat-Array `get` Soundness**: exact equivalence with `rtArrGet` for ALL inputs. -/
theorem inlineFarrGet_eq_rtArrGet (h : Heap) (p : Nat) (idx : Int) :
    inlineFarrGet h p idx = rtArrGet h p idx := by
  unfold inlineFarrGet; by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
    cases hget : heapGet h p with
    | none => rfl
    | some obj =>
        dsimp only; by_cases hm : isFlatScalarMeta obj.hdrMeta = true
        · by_cases hb : 0 ≤ idx ∧ idx.toNat < obj.elems.length <;> simp [hm, hb, rtArrGet, hget]
        · simp [hm]

/-- **Inline Flat-Array `set` Soundness**: exact equivalence with `rtArrSet` for ALL inputs. -/
theorem inlineFarrSet_eq_rtArrSet (fuel : Nat) (h : Heap) (p : Nat) (idx : Int) (val : Nat) :
    inlineFarrSet fuel h p idx val = rtArrSet fuel h p idx val := by
  unfold inlineFarrSet; by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
    cases hget : heapGet h p with
    | none => rfl
    | some obj =>
        dsimp only; by_cases hm : isFlatScalarMeta obj.hdrMeta = true
        · have hnoElem : hasElemRc obj.hdrMeta = false := by
            simp only [isFlatScalarMeta, beq_iff_eq] at hm; rw [hm]; decide
          by_cases hrc : obj.rc == RC_UNIQUE
          · by_cases hb : 0 ≤ idx ∧ idx.toNat < obj.elems.length
            · simp [hm, hrc, hb, rtArrSet, hget, hnoElem]
            · simp [hm, hrc, hb]
          · simp [hm, hrc]
        · simp [hm]

/-- **COW Isolation Theorem (`rc > 1`)**: when `rc > 1`, `inlineFarrSet` ALWAYS allocates a fresh
    object `p' ≠ p` with `rc = 1`, preserves original alias `p` verbatim, and decrements `rc(p)`. -/
theorem inlineFarrSet_cow_isolation (fuel : Nat) (h : Heap) (p : Nat) (obj : HeapObj)
    (idx : Int) (val : Nat) (hp1 : p ≥ 1) (hpl : p ≤ h.length)
    (hget : heapGet h p = some obj) (hshared : obj.rc > 1)
    (hscalar : hasElemRc obj.hdrMeta = false) (hb : 0 ≤ idx ∧ idx.toNat < obj.elems.length) :
    let res := inlineFarrSet fuel h p idx val
    res.2 ≠ p ∧
    heapGet res.1 p = some { obj with rc := obj.rc - 1 } ∧
    heapGet res.1 res.2 =
      some { rc := RC_UNIQUE, hdrMeta := obj.hdrMeta, elems := obj.elems.set idx.toNat val } := by
  rw [inlineFarrSet_eq_rtArrSet]
  have hne1 : (obj.rc == RC_UNIQUE) = false := beq_false_of_ne (by simp [RC_UNIQUE]; omega)
  have hnb : (!decide (0 ≤ idx ∧ idx.toNat < obj.elems.length)) = false := by simp [hb]
  simp only [rtArrSet, hget, hnb, Bool.false_eq_true, ↓reduceIte, hne1, hshared, hscalar]
  have hlenSet : (heapSet h p (some { obj with rc := obj.rc - 1 })).length = h.length := by
    simp [heapSet, beq_false_of_ne (by omega : p ≠ 0)]
  refine ⟨by simp [heapAlloc, hlenSet]; omega, ?_, heapGet_alloc_self _ _⟩
  rw [heapGet_alloc_old _ _ p (by omega)]
  exact heapGet_set_self h p _ hp1 hpl

/-- **Perceus RC Balance & Zero-Leak Lifecycle Theorem**:
    Allocating a scalar object (`rc = 1`), applying `k` `inlineRcDup`s (`k < MAX_I64`), and then
    `k + 1` `inlineRcDrop`s restores `liveCount = 0` with zero leaks! -/
def repeatDup : Nat → Heap → Nat → Heap
  | 0, h, _ => h
  | k + 1, h, p => repeatDup k (inlineRcDup h p) p

def repeatDrop (fuel : Nat) : Nat → Heap → Nat → Heap
  | 0, h, _ => h
  | k + 1, h, p => repeatDrop fuel k (inlineRcDrop (fuel + 1) h p) p

theorem repeatDup_rc (k : Nat) (p : Nat) (hp1 : p ≥ 1) :
    ∀ (h : Heap) (obj : HeapObj), p ≤ h.length → heapGet h p = some obj →
      obj.rc > 0 → obj.rc + (k : Int) ≤ MAX_I64 →
      repeatDup k h p = heapSet h p (some { obj with rc := obj.rc + (k : Int) }) := by
  induction k with
  | zero =>
      intro h obj hpl hget _ _
      simp only [repeatDup, Int.ofNat_zero, Int.add_zero]
      have hne : (p == 0) = false := beq_false_of_ne (by omega)
      have hlt : p - 1 < h.length := by omega
      have hel : h[p - 1] = some obj := by
        simp only [heapGet, hne, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hlt,
          Option.join_some] at hget
        exact hget
      simp only [heapSet, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← hel, List.set_getElem_self hlt]
  | succ k ih =>
      intro h obj hpl hget hpos hbound
      simp only [repeatDup, inlineRcDup_eq_rtRcDup, rtRcDup, hget]
      have hltM : obj.rc < MAX_I64 := by omega
      simp only [hpos, hltM, and_self, ↓reduceIte]
      have hne : (p == 0) = false := beq_false_of_ne (by omega)
      have hpl' : p ≤ (heapSet h p (some { obj with rc := obj.rc + 1 })).length := by
        simp [heapSet, hne, hpl]
      have hget' := heapGet_set_self h p (some { obj with rc := obj.rc + 1 }) hp1 hpl
      have hpos' : ({ obj with rc := obj.rc + 1 } : HeapObj).rc > 0 := by dsimp; omega
      have hbnd' : ({ obj with rc := obj.rc + 1 } : HeapObj).rc + (k : Int) ≤ MAX_I64 := by dsimp; omega
      rw [ih _ _ hpl' hget' hpos' hbnd']
      simp only [heapSet, hne, Bool.false_eq_true, ↓reduceIte, List.set_set]
      congr 2; congr 1; omega

theorem repeatDrop_to_one (fuel k : Nat) (p : Nat) (hp1 : p ≥ 1) :
    ∀ (h : Heap) (obj : HeapObj), p ≤ h.length → heapGet h p = some obj →
      obj.rc = (k : Int) + 1 →
      repeatDrop fuel k h p = heapSet h p (some { obj with rc := 1 }) := by
  induction k with
  | zero =>
      intro h obj hpl hget hrc
      simp only [repeatDrop]
      have hne : (p == 0) = false := beq_false_of_ne (by omega)
      have hlt : p - 1 < h.length := by omega
      have hel : h[p - 1] = some obj := by
        simp only [heapGet, hne, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hlt,
          Option.join_some] at hget
        exact hget
      have hobj : { obj with rc := 1 } = obj := by cases obj; simp at hrc; simp [hrc]
      simp only [heapSet, hne, Bool.false_eq_true, ↓reduceIte, hobj]
      rw [← hel, List.set_getElem_self hlt]
  | succ k ih =>
      intro h obj hpl hget hrc
      simp only [repeatDrop]
      have hne : (p == 0) = false := beq_false_of_ne (by omega)
      have hgt1 : obj.rc > 1 := by omega
      have hstep : inlineRcDrop (fuel + 1) h p = heapSet h p (some { obj with rc := obj.rc - 1 }) := by
        simp [inlineRcDrop, hne, hget, hgt1]
      rw [hstep]
      have hpl' : p ≤ (heapSet h p (some { obj with rc := obj.rc - 1 })).length := by
        simp [heapSet, hne, hpl]
      have hget' := heapGet_set_self h p (some { obj with rc := obj.rc - 1 }) hp1 hpl
      have hrc' : ({ obj with rc := obj.rc - 1 } : HeapObj).rc = (k : Int) + 1 := by dsimp; omega
      rw [ih _ _ hpl' hget' hrc']
      simp [heapSet, hne, List.set_set]

theorem perceus_zero_leak_scalar_lifecycle (fuel k : Nat) (elems : List Nat)
    (hk : (k : Int) + 1 ≤ MAX_I64) :
    let (h0, p) := heapAlloc [] { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems }
    liveCount (repeatDrop fuel (k + 1) (repeatDup k h0 p) p) = 0 := by
  simp only [heapAlloc, List.nil_append, List.length_nil, Nat.zero_add]
  have hget0 : heapGet [some { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems }] 1 =
      some { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems } := rfl
  have h1 := repeatDup_rc k 1 (by omega)
    [some { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems }]
    { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems }
    (by simp) hget0 (by simp [RC_UNIQUE]) (by simp [RC_UNIQUE]; omega)
  rw [h1]
  have htail : ∀ m (h : Heap), repeatDrop fuel (m + 1) h 1 =
      inlineRcDrop (fuel + 1) (repeatDrop fuel m h 1) 1 := by
    intro m; induction m with
    | zero => intro h; rfl
    | succ m ih => intro h; exact ih (inlineRcDrop (fuel + 1) h 1)
  rw [htail]
  have hget1 : heapGet
      (heapSet [some { rc := RC_UNIQUE, hdrMeta := FLAT_SCALAR_META, elems := elems }] 1
        (some { rc := RC_UNIQUE + ↑k, hdrMeta := FLAT_SCALAR_META, elems := elems })) 1 =
      some { rc := RC_UNIQUE + ↑k, hdrMeta := FLAT_SCALAR_META, elems := elems } := by
    simp [heapGet, heapSet]
  rw [repeatDrop_to_one fuel k 1 (by omega) _ _ (by simp [heapSet]) hget1 (by simp [RC_UNIQUE]; omega)]
  simp [heapSet, inlineRcDrop, rtRcDrop, heapGet, hasElemRc, FLAT_SCALAR_META, liveCount]

/-! ## 4. Mechanized Counterexamples (`rc > 1` COW Violation & `elem_rc != 0` Leak) & `@cryptosafe` -/

def buggyInlineFarrSet (h : Heap) (p : Nat) (idx : Int) (val : Nat) : Heap × Nat :=
  match heapGet h p with
  | none => (h, p)
  | some obj =>
      if 0 ≤ idx ∧ idx.toNat < obj.elems.length then
        (heapSet h p (some { obj with elems := obj.elems.set idx.toNat val }), p)
      else (h, p)

/-- **Mechanized Counterexample 1 (`rc > 1` MUST take cold COW path)**:
    Mutating a shared array (`rc = 2`) in-place corrupts the alias's view (`99 ≠ 42`),
    whereas `inlineFarrSet` falls back to COW and preserves `p[0] = 42`! -/
theorem counterexample_rc_gt1_must_fallback_cow :
    let h0 : Heap := [some { rc := 2, hdrMeta := FLAT_SCALAR_META, elems := [42] }]
    let (hBug, pBug) := buggyInlineFarrSet h0 1 0 99
    let (hOk, pOk) := inlineFarrSet 4 h0 1 0 99
    pBug = 1 ∧ rtArrGet hBug 1 0 = some 99 ∧ (99 : Nat) ≠ 42 ∧
    pOk = 2 ∧ rtArrGet hOk 1 0 = some 42 ∧ rtArrGet hOk 2 0 = some 99 := by
  decide

/-- **Mechanized Counterexample 2 (`elem_rc != 0` MUST take cold RC path)**:
    Overwriting child `cOld = 2` with `cNew = 3` in-place on `FLAT_RC_META` without dropping `cOld`
    leaks `cOld` (`liveCount = 1 ≠ 0`), whereas `inlineFarrSet` falls back to cold `rtArrSet` (`liveCount = 0`)! -/
theorem counterexample_elem_rc_nonzero_must_fallback_cold :
    let h0 : Heap := [
      some { rc := 1, hdrMeta := FLAT_RC_META, elems := [2] },
      some { rc := 1, hdrMeta := FLAT_SCALAR_META, elems := [10] },
      some { rc := 1, hdrMeta := FLAT_SCALAR_META, elems := [20] }
    ]
    let (hBug, _) := buggyInlineFarrSet h0 1 0 3
    let (hOk, _) := inlineFarrSet 4 h0 1 0 3
    liveCount (inlineRcDrop 4 (inlineRcDrop 4 hBug 1) 3) = 1 ∧ (1 : Nat) ≠ 0 ∧
    liveCount (inlineRcDrop 4 (inlineRcDrop 4 hOk 1) 3) = 0 := by
  decide

/-- Pass-level `@cryptosafe` & `strict_rt` fail-closed skip gate (`x64_v11_inline_rc_farr_unit_cfg`). -/
def allowInlineRcFarrPass (cryptosafe strictRt : Bool) : Bool := !cryptosafe && !strictRt

theorem inline_rc_farr_skips_cryptosafe_and_strict (b : Bool) :
    allowInlineRcFarrPass true b = false ∧ allowInlineRcFarrPass b true = false := by
  cases b <;> decide

end ZedVerify.V22InlineRcAndFarrFastpathSound

#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inlineRcDup_eq_rtRcDup
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inlineRcDrop_eq_rtRcDrop
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.immortal_rc_invariant
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inlineFarrGet_eq_rtArrGet
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inlineFarrSet_eq_rtArrSet
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inlineFarrSet_cow_isolation
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.perceus_zero_leak_scalar_lifecycle
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.counterexample_rc_gt1_must_fallback_cow
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.counterexample_elem_rc_nonzero_must_fallback_cold
#print axioms ZedVerify.V22InlineRcAndFarrFastpathSound.inline_rc_farr_skips_cryptosafe_and_strict
