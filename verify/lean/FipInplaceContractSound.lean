/-
  Perceus Unique-Refcount (`rc == 1`) `@inPlace` FIP (Fully In-Place) Contract Soundness (ZedPL/zedc)
  Module: verify/lean/FipInplaceContractSound.lean
  Task:   w94_lean_02_fip_inplace_contract

  Formalizes Perceus unique-refcount (`rc == 1`) `@inPlace` FIP (Fully In-Place) contract soundness:
  heap-cell reuse preserves observational semantics and guarantees zero net heap allocation.

  Sections:
    1. Core Identifiers, Pure Functional Values, and FIP IR Instructions
    2. Finite Map Utilities & Exact Reference/Cell Counting Lemmas
    3. Pure Functional Reference Semantics (`RefState`, `stepRef`, `execRef`)
    4. Concrete Perceus Heap-Reuse Operational Semantics (`HeapState`, `stepHeap`, `execHeap`)
    5. Heap Well-Formedness (`HeapWF`), Exact Refcounts (`RcExact`), & Uniqueness Equivalence
    6. Single-Step & Multi-Step Observational Equivalence (`ObsEquiv`) & Heap Conservation
    7. Opt-In Static `@inPlace` FIP Contract Verifier & Static-to-Dynamic Refinement
    8. Master Soundness Theorems (Zero Fresh Alloc, Zero COW, Zero Net Heap Allocation)
    9. Executable Positive Witnesses & Negative-Control Counterexample Theorems

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/FipInplaceContractSound.lean
-/

namespace ZedVerify.FipInplaceContractSound

/-! ## Section 1: Core Identifiers, Pure Functional Values, and FIP IR Instructions -/

abbrev Var := Nat
abbrev Loc := Nat
abbrev Tok := Nat
abbrev Tag := Nat
abbrev SizeClass := Nat

/-- Pure functional denotation of a heap object: constructor tag, size class, and scalar fields. -/
structure ObjVal where
  tag       : Tag
  sizeClass : SizeClass
  payload   : List Int
  deriving DecidableEq, Repr

/-- Pure functional list update at index `idx` (no-op if out of bounds). -/
def listSet (xs : List Int) (idx : Nat) (v : Int) : List Int :=
  match xs, idx with
  | [], _ => []
  | _ :: tl, 0 => v :: tl
  | hd :: tl, n + 1 => hd :: listSet tl n v

/-- Pure functional list lookup at index `idx` with default `0`. -/
def listGetD (xs : List Int) (idx : Nat) : Int :=
  match xs, idx with
  | [], _ => 0
  | hd :: _, 0 => hd
  | _ :: tl, n + 1 => listGetD tl n

/-- FIP IR instructions capturing Perceus RC operations, reuse tokens, in-place updates, and reads. -/
inductive FipInstr where
  /-- Allocate a fresh heap cell without a reuse token. -/
  | allocFresh (dst : Var) (tag : Tag) (sc : SizeClass) (payload : List Int)
  /-- Allocate using reuse token `tok` if present with matching `sc`; otherwise allocate fresh. -/
  | allocReuse (dst : Var) (tok : Tok) (tag : Tag) (sc : SizeClass) (payload : List Int)
  /-- Duplicate reference `src` into `dst` (`rc := rc + 1`), creating an alias. -/
  | dup (dst : Var) (src : Var)
  /-- Drop `src`; if `rc == 1`, harvest cell into reuse token `tok`, else decrement `rc`. -/
  | dropReset (src : Var) (tok : Tok)
  /-- Drop `src`; if `rc == 1`, free cell, else decrement `rc`. -/
  | dropFree (src : Var)
  /-- Move ownership of `src` to `dst` without modifying `rc`. -/
  | moveVar (dst : Var) (src : Var)
  /-- Functional update of field `idx`: mutates in place if `rc == 1`, COW-copies if `rc > 1`. -/
  | updateField (dst : Var) (src : Var) (idx : Nat) (val : Int)
  /-- Functional retag of object: mutates in place if `rc == 1`, COW-copies if `rc > 1`. -/
  | retagObj (dst : Var) (src : Var) (newTag : Tag)
  /-- Read-only observation of field `idx` of `src`, appended to the observable output trace. -/
  | observeField (src : Var) (idx : Nat)
  deriving DecidableEq, Repr

abbrev FipProg := List FipInstr

/-- Predicate characterizing drop-free programs (no `dropFree` instructions). -/
def IsDropFree : FipProg → Prop
  | [] => True
  | .dropFree _ :: _ => False
  | _ :: rest => IsDropFree rest

/-! ## Section 2: Finite Map Utilities & Exact Reference/Cell Counting Lemmas -/

/-- Functional update on a total map into `Option β`. -/
def mapSet {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) : α → Option β :=
  fun x => if x = k then v else m x

@[simp] theorem mapSet_eq {α β : Type} [DecidableEq α]
    (m : α → Option β) (k : α) (v : Option β) :
    mapSet m k v k = v := by
  simp [mapSet]

@[simp] theorem mapSet_ne {α β : Type} [DecidableEq α]
    (m : α → Option β) (k x : α) (v : Option β) (h : x ≠ k) :
    mapSet m k v x = m x := by
  simp [mapSet, h]

theorem mapSet_same_overwrite {α β : Type} [DecidableEq α]
    (m : α → Option β) (k : α) (v₁ v₂ : Option β) :
    mapSet (mapSet m k v₁) k v₂ = mapSet m k v₂ := by
  funext x
  by_cases h : x = k <;> simp [mapSet, h]

/-- Count how many indices `i < n` satisfy Boolean predicate `p i`. -/
def countUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo p n + (if p n then 1 else 0)

theorem countUpTo_congr {p q : Nat → Bool} :
    ∀ n, (∀ i, i < n → p i = q i) → countUpTo p n = countUpTo q n
  | 0, _ => rfl
  | n + 1, h => by
    have hlt : ∀ i, i < n → p i = q i := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hcur : p n = q n := h n (Nat.lt_succ_self n)
    simp [countUpTo, countUpTo_congr n hlt, hcur]

theorem countUpTo_zero_of_all_false {p : Nat → Bool} :
    ∀ n, (∀ i, i < n → p i = false) → countUpTo p n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have hlt : ∀ i, i < n → p i = false := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hcur : p n = false := h n (Nat.lt_succ_self n)
    simp [countUpTo, countUpTo_zero_of_all_false n hlt, hcur]

theorem countUpTo_pos_of_true {p : Nat → Bool} :
    ∀ n x, x < n → p x = true → 0 < countUpTo p n
  | 0, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, hx, hpx => by
    simp only [countUpTo]
    by_cases hxn : x = n
    · subst hxn
      simp [hpx]
    · have hlt : x < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) hxn
      have hpos := countUpTo_pos_of_true n x hlt hpx
      omega

theorem countUpTo_ge_two_of_two_true {p : Nat → Bool} :
    ∀ n x y, x < n → y < n → x ≠ y → p x = true → p y = true → 2 ≤ countUpTo p n
  | 0, _, _, hx, _, _, _, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, y, hx, hy, hne, hpx, hpy => by
    simp only [countUpTo]
    by_cases hxn : x = n
    · subst hxn
      have hylt : y < x := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) (Ne.symm hne)
      have hpos := countUpTo_pos_of_true x y hylt hpy
      simp [hpx]
      omega
    · by_cases hyn : y = n
      · subst hyn
        have hxlt : x < y := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) hxn
        have hpos := countUpTo_pos_of_true y x hxlt hpx
        simp [hpy]
        omega
      · have hxlt : x < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) hxn
        have hylt : y < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) hyn
        have h2 := countUpTo_ge_two_of_two_true n x y hxlt hylt hne hpx hpy
        omega

theorem countUpTo_eq_one_unique {p : Nat → Bool} {n x y : Nat}
    (hx : x < n) (hy : y < n) (hpx : p x = true) (hpy : p y = true)
    (h1 : countUpTo p n = 1) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have h2 := countUpTo_ge_two_of_two_true n x y hx hy hxy hpx hpy
    omega

theorem countUpTo_point_update {p q : Nat → Bool} {k : Nat}
    (hdiff : ∀ i, i ≠ k → q i = p i) :
    ∀ n, k < n →
      countUpTo q n + (if p k then 1 else 0) = countUpTo p n + (if q k then 1 else 0)
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk => by
    simp only [countUpTo]
    by_cases hkn : k = n
    · subst hkn
      have hsame : countUpTo q k = countUpTo p k :=
        countUpTo_congr k (fun i hi => hdiff i (Nat.ne_of_lt hi))
      rw [hsame]
      omega
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn
      have hih := countUpTo_point_update hdiff n hklt
      have hcur : q n = p n := hdiff n (Ne.symm hkn)
      rw [hcur]
      omega

/-- Number of variables in `0 .. bound-1` currently referencing heap location `l`. -/
def countRefs (env : Var → Option Loc) (l : Loc) (bound : Nat) : Nat :=
  countUpTo (fun x => env x == some l) bound

theorem countRefs_mapSet (env : Var → Option Loc) (k : Var) (v : Option Loc) (l : Loc)
    {bound : Nat} (hk : k < bound) :
    countRefs (mapSet env k v) l bound + (if env k == some l then 1 else 0) =
    countRefs env l bound + (if v == some l then 1 else 0) := by
  unfold countRefs
  have h := countUpTo_point_update
    (p := fun x => env x == some l)
    (q := fun x => mapSet env k v x == some l)
    (k := k)
    (fun i hi => by simp [mapSet, hi])
    bound hk
  simpa [mapSet] using h

theorem countRefs_bind_none (env : Var → Option Loc) (k : Var) (lTarget l : Loc)
    {bound : Nat} (hk : k < bound) (hnone : env k = none) :
    countRefs (mapSet env k (some lTarget)) l bound =
    countRefs env l bound + (if lTarget = l then 1 else 0) := by
  have h := countRefs_mapSet env k (some lTarget) l hk
  rw [hnone] at h
  by_cases heq : lTarget = l
  · subst heq
    simp at h ⊢
    omega
  · have hne : (some lTarget == some l) = false := by simp [heq]
    simp [hne, heq] at h ⊢
    omega

theorem countRefs_unbind_some (env : Var → Option Loc) (k : Var) (lOld l : Loc)
    {bound : Nat} (hk : k < bound) (hsome : env k = some lOld) :
    countRefs (mapSet env k none) l bound + (if lOld = l then 1 else 0) =
    countRefs env l bound := by
  have h := countRefs_mapSet env k none l hk
  rw [hsome] at h
  by_cases heq : lOld = l
  · subst heq
    simp at h ⊢
    omega
  · have hne : (some lOld == some l) = false := by simp [heq]
    simp [hne, heq] at h ⊢
    omega

theorem countRefs_move_preserved (env : Var → Option Loc) (dst src : Var) (lSrc l : Loc)
    {bound : Nat} (hdst : dst < bound) (hsrc : src < bound)
    (hEnvSrc : env src = some lSrc) (hDstAvail : dst = src ∨ env dst = none) :
    countRefs (mapSet (mapSet env src none) dst (some lSrc)) l bound =
    countRefs env l bound := by
  cases hDstAvail with
  | inl heq =>
    subst heq
    rw [mapSet_same_overwrite]
    have hsame : mapSet env dst (some lSrc) = env := by
      funext x
      by_cases hx : x = dst
      · subst hx; simp [hEnvSrc]
      · simp [mapSet, hx]
    rw [hsame]
  | inr hDstNone =>
    by_cases hds : dst = src
    · subst hds
      rw [hEnvSrc] at hDstNone
      cases hDstNone
    · have h1 := countRefs_unbind_some env src lSrc l hsrc hEnvSrc
      have hMidNone : mapSet env src none dst = none := by
        simp [mapSet, hds, hDstNone]
      have h2 := countRefs_bind_none (mapSet env src none) dst lSrc l hdst hMidNone
      omega

/-! ## Section 3: Pure Functional Reference Semantics -/

/-- Reference state with pure values (no pointers, no aliasing, no reuse tokens, no mutation). -/
structure RefState where
  env      : Var → Option ObjVal
  varBound : Nat
  obsLog   : List Int

/-- Single-step pure functional semantics for `FipInstr`. -/
def stepRef (rs : RefState) : FipInstr → Option RefState
  | .allocFresh dst tag sc payload =>
    if dst < rs.varBound ∧ rs.env dst = none then
      some { rs with env := mapSet rs.env dst (some { tag, sizeClass := sc, payload }) }
    else none
  | .allocReuse dst _tok tag sc payload =>
    if dst < rs.varBound ∧ rs.env dst = none then
      some { rs with env := mapSet rs.env dst (some { tag, sizeClass := sc, payload }) }
    else none
  | .dup dst src =>
    if dst < rs.varBound ∧ rs.env dst = none then
      match rs.env src with
      | some v => some { rs with env := mapSet rs.env dst (some v) }
      | none => none
    else none
  | .dropReset src _tok =>
    match rs.env src with
    | some _ => some { rs with env := mapSet rs.env src none }
    | none => none
  | .dropFree src =>
    match rs.env src with
    | some _ => some { rs with env := mapSet rs.env src none }
    | none => none
  | .moveVar dst src =>
    if dst < rs.varBound ∧ (dst = src ∨ rs.env dst = none) then
      match rs.env src with
      | some v => some { rs with env := mapSet (mapSet rs.env src none) dst (some v) }
      | none => none
    else none
  | .updateField dst src idx val =>
    if dst < rs.varBound ∧ (dst = src ∨ rs.env dst = none) then
      match rs.env src with
      | some v =>
        let v' : ObjVal := { v with payload := listSet v.payload idx val }
        some { rs with env := mapSet (mapSet rs.env src none) dst (some v') }
      | none => none
    else none
  | .retagObj dst src newTag =>
    if dst < rs.varBound ∧ (dst = src ∨ rs.env dst = none) then
      match rs.env src with
      | some v =>
        let v' : ObjVal := { v with tag := newTag }
        some { rs with env := mapSet (mapSet rs.env src none) dst (some v') }
      | none => none
    else none
  | .observeField src idx =>
    match rs.env src with
    | some v => some { rs with obsLog := rs.obsLog ++ [listGetD v.payload idx] }
    | none => none

/-- Multi-step pure functional execution. -/
def execRef (rs : RefState) : FipProg → Option RefState
  | [] => some rs
  | instr :: rest =>
    match stepRef rs instr with
    | some rs' => execRef rs' rest
    | none => none

theorem execRef_append (rs : RefState) (p₁ p₂ : FipProg) :
    execRef rs (p₁ ++ p₂) =
    match execRef rs p₁ with
    | some rs₁ => execRef rs₁ p₂
    | none => none := by
  induction p₁ generalizing rs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execRef]
    cases stepRef rs i with
    | none => rfl
    | some rs' => exact ih rs'

/-! ## Section 4: Concrete Perceus Heap-Reuse Operational Semantics -/

/-- A live heap cell storing tag, size class, payload, and exact Perceus reference count. -/
structure LiveCell where
  tag       : Tag
  sizeClass : SizeClass
  payload   : List Int
  rc        : Nat
  deriving DecidableEq, Repr

/-- State of a heap slot: either live (`rc ≥ 1`) or held by a unique Perceus reuse token. -/
inductive CellEntry where
  | live (cell : LiveCell)
  | reusable (sc : SizeClass)
  deriving DecidableEq, Repr

/-- Perceus reuse token pointing to a harvested heap slot of a known size class. -/
structure ReuseTok where
  loc       : Loc
  sizeClass : SizeClass
  deriving DecidableEq, Repr

/-- Concrete Perceus heap-reusing machine state with exact allocation and COW counters. -/
structure HeapState where
  heap         : Loc → Option CellEntry
  env          : Var → Option Loc
  toks         : Tok → Option ReuseTok
  varBound     : Nat
  nextLoc      : Loc
  liveCells    : Nat
  tokenCells   : Nat
  freedCells   : Nat
  freshAllocs  : Nat
  reusedAllocs : Nat
  cowCopies    : Nat
  obsLog       : List Int

/-- Extract the pure `ObjVal` from a `LiveCell`. -/
def LiveCell.toObjVal (c : LiveCell) : ObjVal :=
  { tag := c.tag, sizeClass := c.sizeClass, payload := c.payload }

/-- Predicate checking if a heap slot holds a live cell. -/
def isLiveSlot (heap : Loc → Option CellEntry) (l : Loc) : Bool :=
  match heap l with
  | some (.live _) => true
  | _ => false

/-- Predicate checking if a heap slot holds a reusable token cell. -/
def isTokenSlot (heap : Loc → Option CellEntry) (l : Loc) : Bool :=
  match heap l with
  | some (.reusable _) => true
  | _ => false

/-- Count live cells in `0 .. bound-1`. -/
def countLiveCells (heap : Loc → Option CellEntry) (bound : Nat) : Nat :=
  countUpTo (isLiveSlot heap) bound

/-- Count reusable token cells in `0 .. bound-1`. -/
def countTokenCells (heap : Loc → Option CellEntry) (bound : Nat) : Nat :=
  countUpTo (isTokenSlot heap) bound

/-- Helper: allocate a brand-new live cell at `hs.nextLoc`. -/
def allocFreshAtNext (hs : HeapState) (dst : Var) (tag : Tag) (sc : SizeClass)
    (payload : List Int) : HeapState :=
  let l := hs.nextLoc
  let cell : LiveCell := { tag, sizeClass := sc, payload, rc := 1 }
  { hs with
    heap        := mapSet hs.heap l (some (.live cell))
    env         := mapSet hs.env dst (some l)
    nextLoc     := l + 1
    liveCells   := hs.liveCells + 1
    freshAllocs := hs.freshAllocs + 1 }

/-- Single-step concrete Perceus heap-reuse operational semantics. -/
def stepHeap (hs : HeapState) : FipInstr → Option HeapState
  | .allocFresh dst tag sc payload =>
    if dst < hs.varBound ∧ hs.env dst = none then
      some (allocFreshAtNext hs dst tag sc payload)
    else none
  | .allocReuse dst tok tag sc payload =>
    if dst < hs.varBound ∧ hs.env dst = none then
      match hs.toks tok with
      | some rt =>
        if rt.sizeClass = sc then
          let cell : LiveCell := { tag, sizeClass := sc, payload, rc := 1 }
          some { hs with
            heap         := mapSet hs.heap rt.loc (some (.live cell))
            env          := mapSet hs.env dst (some rt.loc)
            toks         := mapSet hs.toks tok none
            liveCells    := hs.liveCells + 1
            tokenCells   := hs.tokenCells - 1
            reusedAllocs := hs.reusedAllocs + 1 }
        else
          some (allocFreshAtNext hs dst tag sc payload)
      | none =>
        some (allocFreshAtNext hs dst tag sc payload)
    else none
  | .dup dst src =>
    if dst < hs.varBound ∧ hs.env dst = none then
      match hs.env src with
      | some l =>
        match hs.heap l with
        | some (.live c) =>
          some { hs with
            heap := mapSet hs.heap l (some (.live { c with rc := c.rc + 1 }))
            env  := mapSet hs.env dst (some l) }
        | _ => none
      | none => none
    else none
  | .dropReset src tok =>
    match hs.toks tok with
    | some _ => none
    | none =>
      match hs.env src with
      | some l =>
        match hs.heap l with
        | some (.live c) =>
          if c.rc = 1 then
            some { hs with
              heap       := mapSet hs.heap l (some (.reusable c.sizeClass))
              env        := mapSet hs.env src none
              toks       := mapSet hs.toks tok (some { loc := l, sizeClass := c.sizeClass })
              liveCells  := hs.liveCells - 1
              tokenCells := hs.tokenCells + 1 }
          else
            some { hs with
              heap := mapSet hs.heap l (some (.live { c with rc := c.rc - 1 }))
              env  := mapSet hs.env src none }
        | _ => none
      | none => none
  | .dropFree src =>
    match hs.env src with
    | some l =>
      match hs.heap l with
      | some (.live c) =>
        if c.rc = 1 then
          some { hs with
            heap       := mapSet hs.heap l none
            env        := mapSet hs.env src none
            liveCells  := hs.liveCells - 1
            freedCells := hs.freedCells + 1 }
        else
          some { hs with
            heap := mapSet hs.heap l (some (.live { c with rc := c.rc - 1 }))
            env  := mapSet hs.env src none }
      | _ => none
    | none => none
  | .moveVar dst src =>
    if dst < hs.varBound ∧ (dst = src ∨ hs.env dst = none) then
      match hs.env src with
      | some l =>
        match hs.heap l with
        | some (.live _) =>
          some { hs with env := mapSet (mapSet hs.env src none) dst (some l) }
        | _ => none
      | none => none
    else none
  | .updateField dst src idx val =>
    if dst < hs.varBound ∧ (dst = src ∨ hs.env dst = none) then
      match hs.env src with
      | some l =>
        match hs.heap l with
        | some (.live c) =>
          if c.rc = 1 then
            let c' : LiveCell := { c with payload := listSet c.payload idx val }
            some { hs with
              heap         := mapSet hs.heap l (some (.live c'))
              env          := mapSet (mapSet hs.env src none) dst (some l)
              reusedAllocs := hs.reusedAllocs + 1 }
          else
            let lNew := hs.nextLoc
            let cOld : LiveCell := { c with rc := c.rc - 1 }
            let cNew : LiveCell := { c with payload := listSet c.payload idx val, rc := 1 }
            let h1 := mapSet hs.heap l (some (.live cOld))
            let h2 := mapSet h1 lNew (some (.live cNew))
            some { hs with
              heap        := h2
              env         := mapSet (mapSet hs.env src none) dst (some lNew)
              nextLoc     := lNew + 1
              liveCells   := hs.liveCells + 1
              freshAllocs := hs.freshAllocs + 1
              cowCopies   := hs.cowCopies + 1 }
        | _ => none
      | none => none
    else none
  | .retagObj dst src newTag =>
    if dst < hs.varBound ∧ (dst = src ∨ hs.env dst = none) then
      match hs.env src with
      | some l =>
        match hs.heap l with
        | some (.live c) =>
          if c.rc = 1 then
            let c' : LiveCell := { c with tag := newTag }
            some { hs with
              heap         := mapSet hs.heap l (some (.live c'))
              env          := mapSet (mapSet hs.env src none) dst (some l)
              reusedAllocs := hs.reusedAllocs + 1 }
          else
            let lNew := hs.nextLoc
            let cOld : LiveCell := { c with rc := c.rc - 1 }
            let cNew : LiveCell := { c with tag := newTag, rc := 1 }
            let h1 := mapSet hs.heap l (some (.live cOld))
            let h2 := mapSet h1 lNew (some (.live cNew))
            some { hs with
              heap        := h2
              env         := mapSet (mapSet hs.env src none) dst (some lNew)
              nextLoc     := lNew + 1
              liveCells   := hs.liveCells + 1
              freshAllocs := hs.freshAllocs + 1
              cowCopies   := hs.cowCopies + 1 }
        | _ => none
      | none => none
    else none
  | .observeField src idx =>
    match hs.env src with
    | some l =>
      match hs.heap l with
      | some (.live c) =>
        some { hs with obsLog := hs.obsLog ++ [listGetD c.payload idx] }
      | _ => none
    | none => none

/-- Multi-step concrete Perceus heap execution. -/
def execHeap (hs : HeapState) : FipProg → Option HeapState
  | [] => some hs
  | instr :: rest =>
    match stepHeap hs instr with
    | some hs' => execHeap hs' rest
    | none => none

theorem execHeap_append (hs : HeapState) (p₁ p₂ : FipProg) :
    execHeap hs (p₁ ++ p₂) =
    match execHeap hs p₁ with
    | some hs₁ => execHeap hs₁ p₂
    | none => none := by
  induction p₁ generalizing hs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execHeap]
    cases stepHeap hs i with
    | none => rfl
    | some hs' => exact ih hs'

/-! ## Section 5: Heap Well-Formedness (`HeapWF`), Exact Refcounts, & Uniqueness Equivalence -/

/-- Full Perceus heap well-formedness invariant: bounded domains, live/reusable separation,
    disjoint reuse tokens, exact reference counts, and exact live/token cell accounting. -/
structure HeapWF (hs : HeapState) : Prop where
  envBounded  : ∀ x, hs.varBound ≤ x → hs.env x = none
  heapBounded : ∀ l, hs.nextLoc ≤ l → hs.heap l = none
  envLive     : ∀ x l, hs.env x = some l →
                  l < hs.nextLoc ∧ ∃ c, hs.heap l = some (.live c) ∧ 1 ≤ c.rc
  tokValid    : ∀ t rt, hs.toks t = some rt →
                  rt.loc < hs.nextLoc ∧ hs.heap rt.loc = some (.reusable rt.sizeClass)
  tokDisjoint : ∀ t₁ t₂ rt₁ rt₂,
                  hs.toks t₁ = some rt₁ → hs.toks t₂ = some rt₂ → rt₁.loc = rt₂.loc → t₁ = t₂
  rcExact     : ∀ l c, hs.heap l = some (.live c) →
                  c.rc = countRefs hs.env l hs.varBound
  liveExact   : hs.liveCells = countLiveCells hs.heap hs.nextLoc
  tokExact    : hs.tokenCells = countTokenCells hs.heap hs.nextLoc

/-- Helper: any variable bound in `hs.env` satisfies `x < hs.varBound`. -/
theorem env_some_lt_varBound {hs : HeapState} (hwf : HeapWF hs) {x : Var} {l : Loc}
    (hx : hs.env x = some l) : x < hs.varBound :=
  Nat.lt_of_not_ge fun hge => by
    have hn := hwf.envBounded x hge
    rw [hn] at hx
    cases hx

/-- Fundamental Perceus Uniqueness Equivalence:
    Under a well-formed Perceus heap, a live cell referenced by `x` has runtime `rc == 1`
    if and only if NO other variable `y ≠ x` aliases its heap location `l`. -/
theorem rc_eq_one_iff_unique_owner {hs : HeapState} (hwf : HeapWF hs)
    {x : Var} {l : Loc} {c : LiveCell}
    (hx : hs.env x = some l) (hl : hs.heap l = some (.live c)) :
    c.rc = 1 ↔ ∀ y : Var, y ≠ x → hs.env y ≠ some l := by
  have hxLt : x < hs.varBound := env_some_lt_varBound hwf hx
  have hrc := hwf.rcExact l c hl
  constructor
  · intro h1 y hne hy
    have hyLt : y < hs.varBound := env_some_lt_varBound hwf hy
    have hpx : (hs.env x == some l) = true := by simp [hx]
    have hpy : (hs.env y == some l) = true := by simp [hy]
    have hge2 := countUpTo_ge_two_of_two_true (p := fun z => hs.env z == some l) hs.varBound x y hxLt hyLt (Ne.symm hne) hpx hpy
    unfold countRefs at hrc
    omega
  · intro hall
    have hpos : 0 < countRefs hs.env l hs.varBound := by
      unfold countRefs
      exact countUpTo_pos_of_true hs.varBound x hxLt (by simp [hx])
    have hle1 : countRefs hs.env l hs.varBound ≤ 1 := by
      have hunbind := countRefs_unbind_some hs.env x l l hxLt hx
      have hzero : countRefs (mapSet hs.env x none) l hs.varBound = 0 := by
        unfold countRefs
        apply countUpTo_zero_of_all_false
        intro y _
        by_cases hyx : y = x
        · subst hyx; simp [mapSet]
        · have hne := hall y hyx
          simp [mapSet, hyx, hne]
      simp [hzero] at hunbind
      omega
    omega

/-- Corollary: when `rc == 1`, no other variable `y ≠ x` points to `l`. -/
theorem unique_rc_no_other_alias {hs : HeapState} (hwf : HeapWF hs)
    {x y : Var} {l : Loc} {c : LiveCell}
    (hx : hs.env x = some l) (hl : hs.heap l = some (.live c))
    (h1 : c.rc = 1) (hne : y ≠ x) : hs.env y ≠ some l :=
  (rc_eq_one_iff_unique_owner hwf hx hl).mp h1 y hne

/-- Corollary: no live variable can ever point to a cell currently held by a reuse token. -/
theorem live_var_disjoint_from_reuse_tok {hs : HeapState} (hwf : HeapWF hs)
    {x : Var} {l : Loc} {t : Tok} {rt : ReuseTok}
    (hx : hs.env x = some l) (ht : hs.toks t = some rt) : l ≠ rt.loc := by
  intro heq
  rcases hwf.envLive x l hx with ⟨_, c, hlive, _⟩
  rcases hwf.tokValid t rt ht with ⟨_, hreuse⟩
  rw [← heq, hlive] at hreuse
  cases hreuse

/-! ### Helper Lemmas for Heap Cell Counting under Updates -/

theorem countLiveCells_mapSet_lt (heap : Loc → Option CellEntry) (l : Loc) (v : Option CellEntry)
    {bound : Nat} (hl : l < bound) :
    countLiveCells (mapSet heap l v) bound + (if isLiveSlot heap l then 1 else 0) =
    countLiveCells heap bound + (if isLiveSlot (mapSet heap l v) l then 1 else 0) := by
  unfold countLiveCells
  exact countUpTo_point_update
    (p := isLiveSlot heap)
    (q := isLiveSlot (mapSet heap l v))
    (k := l)
    (fun i hi => by simp [isLiveSlot, mapSet, hi])
    bound hl

theorem countTokenCells_mapSet_lt (heap : Loc → Option CellEntry) (l : Loc) (v : Option CellEntry)
    {bound : Nat} (hl : l < bound) :
    countTokenCells (mapSet heap l v) bound + (if isTokenSlot heap l then 1 else 0) =
    countTokenCells heap bound + (if isTokenSlot (mapSet heap l v) l then 1 else 0) := by
  unfold countTokenCells
  exact countUpTo_point_update
    (p := isTokenSlot heap)
    (q := isTokenSlot (mapSet heap l v))
    (k := l)
    (fun i hi => by simp [isTokenSlot, mapSet, hi])
    bound hl

theorem countLiveCells_alloc_next (heap : Loc → Option CellEntry) (n : Loc) (c : LiveCell) :
    countLiveCells (mapSet heap n (some (.live c))) (n + 1) =
    countLiveCells heap n + 1 := by
  unfold countLiveCells
  simp only [countUpTo]
  have hsame : countUpTo (isLiveSlot (mapSet heap n (some (.live c)))) n =
      countUpTo (isLiveSlot heap) n :=
    countUpTo_congr n (fun i hi => by simp [isLiveSlot, mapSet, Nat.ne_of_lt hi])
  rw [hsame]
  simp [isLiveSlot, mapSet]

theorem countTokenCells_alloc_next (heap : Loc → Option CellEntry) (n : Loc) (c : LiveCell) :
    countTokenCells (mapSet heap n (some (.live c))) (n + 1) =
    countTokenCells heap n := by
  unfold countTokenCells
  simp only [countUpTo]
  have hsame : countUpTo (isTokenSlot (mapSet heap n (some (.live c)))) n =
      countUpTo (isTokenSlot heap) n :=
    countUpTo_congr n (fun i hi => by simp [isTokenSlot, mapSet, Nat.ne_of_lt hi])
  rw [hsame]
  simp [isTokenSlot, mapSet]

/-- Helper: `allocFreshAtNext` preserves `HeapWF`. -/
theorem allocFreshAtNext_preserves_HeapWF {hs : HeapState} (hwf : HeapWF hs)
    {dst : Var} {tag : Tag} {sc : SizeClass} {payload : List Int}
    (hdst : dst < hs.varBound) (hnone : hs.env dst = none) :
    HeapWF (allocFreshAtNext hs dst tag sc payload) := by
  unfold allocFreshAtNext
  dsimp only
  have hNoRefsNext : countRefs hs.env hs.nextLoc hs.varBound = 0 := by
    unfold countRefs
    apply countUpTo_zero_of_all_false
    intro x _
    cases hx : hs.env x with
    | none => rfl
    | some l =>
      have hlt := (hwf.envLive x l hx).1
      have hne : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
      simp [hne]
  refine {
    envBounded := fun x hx => by
      dsimp only at hx ⊢
      have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hdst hx)
      simp [mapSet, hne, hwf.envBounded x hx]
    heapBounded := fun l hl => by
      dsimp only at hl ⊢
      have hne : l ≠ hs.nextLoc := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl)
      simp [mapSet, hne, hwf.heapBounded l (Nat.le_of_succ_le hl)]
    envLive := fun x l hx => by
      dsimp only at hx ⊢
      by_cases hxd : x = dst
      · subst hxd
        simp [mapSet] at hx
        subst hx
        exact ⟨Nat.lt_succ_self _, { tag, sizeClass := sc, payload, rc := 1 },
          by simp [mapSet], Nat.le_refl 1⟩
      · simp [mapSet, hxd] at hx
        rcases hwf.envLive x l hx with ⟨hlt, c, hc, hrc⟩
        have hne : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
        exact ⟨Nat.lt_succ_of_lt hlt, c, by simp [mapSet, hne, hc], hrc⟩
    tokValid := fun t rt ht => by
      dsimp only at ht ⊢
      rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
      have hne : rt.loc ≠ hs.nextLoc := Nat.ne_of_lt hlt
      exact ⟨Nat.lt_succ_of_lt hlt, by simp [mapSet, hne, hre]⟩
    tokDisjoint := hwf.tokDisjoint
    rcExact := fun l c hl => by
      dsimp only at hl ⊢
      have hcr := countRefs_bind_none hs.env dst hs.nextLoc l hdst hnone
      by_cases hln : l = hs.nextLoc
      · subst hln
        simp [mapSet] at hl
        subst hl
        simp [hNoRefsNext] at hcr
        exact hcr.symm
      · simp [mapSet, hln] at hl
        have hne : hs.nextLoc ≠ l := Ne.symm hln
        simp [hne] at hcr
        rw [hcr, hwf.rcExact l c hl]
    liveExact := by
      dsimp only
      simp only [countLiveCells_alloc_next, hwf.liveExact]
    tokExact := by
      dsimp only
      simp only [countTokenCells_alloc_next, hwf.tokExact]
  }

/-- Every single Perceus execution step preserves full `HeapWF` (boundedness, exact refcounts,
    token disjointness, and exact live/token cell accounting). -/
theorem stepHeap_preserves_HeapWF {hs hs' : HeapState} {instr : FipInstr}
    (hwf : HeapWF hs) (hstep : stepHeap hs instr = some hs') :
    HeapWF hs' := by
  cases instr with
  | allocFresh dst tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hstep
      exact allocFreshAtNext_preserves_HeapWF hwf hcond.1 hcond.2
    · cases hstep
  | allocReuse dst tok tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases htok : hs.toks tok with
      | none =>
        simp only [htok] at hstep
        cases hstep
        exact allocFreshAtNext_preserves_HeapWF hwf hcond.1 hcond.2
      | some rt =>
        simp only [htok] at hstep
        split at hstep
        · rename_i hsc
          cases hstep
          rcases hwf.tokValid tok rt htok with ⟨hrtLt, hrtReuse⟩
          have hNoRefsRt : countRefs hs.env rt.loc hs.varBound = 0 := by
            unfold countRefs
            apply countUpTo_zero_of_all_false
            intro x _
            cases hx : hs.env x with
            | none => rfl
            | some l =>
              have hne := live_var_disjoint_from_reuse_tok hwf hx htok
              simp [hne]
          have hTokPos : 0 < hs.tokenCells := by
            rw [hwf.tokExact]
            unfold countTokenCells
            exact countUpTo_pos_of_true hs.nextLoc rt.loc hrtLt (by simp [isTokenSlot, hrtReuse])
          refine {
            envBounded := fun x hx => by
              dsimp only at hx ⊢
              have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
              simp [mapSet, hne, hwf.envBounded x hx]
            heapBounded := fun l hl => by
              dsimp only at hl ⊢
              have hne : l ≠ rt.loc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hrtLt hl)
              simp [mapSet, hne, hwf.heapBounded l hl]
            envLive := fun x l hx => by
              dsimp only at hx ⊢
              by_cases hxd : x = dst
              · subst hxd
                simp [mapSet] at hx
                subst hx
                exact ⟨hrtLt, { tag, sizeClass := sc, payload, rc := 1 },
                  by simp [mapSet], Nat.le_refl 1⟩
              · simp [mapSet, hxd] at hx
                rcases hwf.envLive x l hx with ⟨hlt, c, hc, hrc⟩
                have hne := live_var_disjoint_from_reuse_tok hwf hx htok
                exact ⟨hlt, c, by simp [mapSet, hne, hc], hrc⟩
            tokValid := fun t' rt' ht' => by
              dsimp only at ht' ⊢
              by_cases htt : t' = tok
              · subst htt; simp [mapSet] at ht'
              · simp [mapSet, htt] at ht'
                rcases hwf.tokValid t' rt' ht' with ⟨hlt, hre⟩
                have hne : rt'.loc ≠ rt.loc := fun heq => htt (hwf.tokDisjoint t' tok rt' rt ht' htok heq)
                exact ⟨hlt, by simp [mapSet, hne, hre]⟩
            tokDisjoint := fun t₁ t₂ rt₁ rt₂ ht₁ ht₂ heq => by
              dsimp only at ht₁ ht₂
              by_cases h1 : t₁ = tok
              · subst h1; simp [mapSet] at ht₁
              · by_cases h2 : t₂ = tok
                · subst h2; simp [mapSet] at ht₂
                · simp [mapSet, h1] at ht₁
                  simp [mapSet, h2] at ht₂
                  exact hwf.tokDisjoint t₁ t₂ rt₁ rt₂ ht₁ ht₂ heq
            rcExact := fun l c hl => by
              dsimp only at hl ⊢
              have hcr := countRefs_bind_none hs.env dst rt.loc l hcond.1 hcond.2
              by_cases hlr : l = rt.loc
              · subst hlr
                simp [mapSet] at hl
                subst hl
                simp [hNoRefsRt] at hcr
                exact hcr.symm
              · simp [mapSet, hlr] at hl
                have hne : rt.loc ≠ l := Ne.symm hlr
                simp [hne] at hcr
                rw [hcr, hwf.rcExact l c hl]
            liveExact := by
              dsimp only
              have hcnt := countLiveCells_mapSet_lt hs.heap rt.loc
                (some (.live { tag, sizeClass := sc, payload, rc := 1 })) hrtLt
              simp [isLiveSlot, hrtReuse, mapSet] at hcnt
              rw [hwf.liveExact]
              omega
            tokExact := by
              dsimp only
              have hcnt := countTokenCells_mapSet_lt hs.heap rt.loc
                (some (.live { tag, sizeClass := sc, payload, rc := 1 })) hrtLt
              simp [isTokenSlot, hrtReuse, mapSet] at hcnt
              rw [hwf.tokExact] at hTokPos ⊢
              omega
          }
        · cases hstep
          exact allocFreshAtNext_preserves_HeapWF hwf hcond.1 hcond.2
    · cases hstep
  | dup dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            cases hstep
            rcases hwf.envLive src lSrc hsrc with ⟨hlLt, c0, hc0, hrc0⟩
            rw [hcell] at hc0; cases hc0
            refine {
              envBounded := fun x hx => by
                dsimp only at hx ⊢
                have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                simp [mapSet, hne, hwf.envBounded x hx]
              heapBounded := fun l hl => by
                dsimp only at hl ⊢
                have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                simp [mapSet, hne, hwf.heapBounded l hl]
              envLive := fun x l hx => by
                dsimp only at hx ⊢
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet] at hx
                  subst hx
                  exact ⟨hlLt, { c with rc := c.rc + 1 }, by simp [mapSet], Nat.succ_le_succ (Nat.zero_le _)⟩
                · simp [mapSet, hxd] at hx
                  rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                  by_cases hll : l = lSrc
                  · subst hll
                    exact ⟨hlt, { c with rc := c.rc + 1 }, by simp [mapSet], Nat.succ_le_succ (Nat.zero_le _)⟩
                  · exact ⟨hlt, c', by simp [mapSet, hll, hc'], hrc'⟩
              tokValid := fun t rt ht => by
                dsimp only at ht ⊢
                rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
                have hne : rt.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht)
                exact ⟨hlt, by simp [mapSet, hne, hre]⟩
              tokDisjoint := hwf.tokDisjoint
              rcExact := fun l c' hl => by
                dsimp only at hl ⊢
                have hcr := countRefs_bind_none hs.env dst lSrc l hcond.1 hcond.2
                by_cases hll : l = lSrc
                · subst hll
                  simp [mapSet] at hl
                  subst hl
                  simp at hcr
                  dsimp only
                  rw [hwf.rcExact l c hcell]
                  exact hcr.symm
                · simp [mapSet, hll] at hl
                  have hne : lSrc ≠ l := Ne.symm hll
                  simp [hne] at hcr
                  rw [hcr, hwf.rcExact l c' hl]
              liveExact := by
                dsimp only
                have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                  (some (.live { c with rc := c.rc + 1 })) hlLt
                simp [isLiveSlot, hcell, mapSet] at hcnt
                rw [hwf.liveExact]
                omega
              tokExact := by
                dsimp only
                have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                  (some (.live { c with rc := c.rc + 1 })) hlLt
                simp [isTokenSlot, hcell, mapSet] at hcnt
                rw [hwf.tokExact]
                omega
            }
    · cases hstep
  | dropReset src tok =>
    simp only [stepHeap] at hstep
    cases htok : hs.toks tok with
    | some _ => simp only [htok] at hstep; cases hstep
    | none =>
      simp only [htok] at hstep
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hSrcLt : src < hs.varBound := env_some_lt_varBound hwf hsrc
            rcases hwf.envLive src lSrc hsrc with ⟨hlLt, c0, hc0, hrc0⟩
            rw [hcell] at hc0; cases hc0
            by_cases hrc1 : c.rc = 1
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              have hLivePos : 0 < hs.liveCells := by
                rw [hwf.liveExact]
                unfold countLiveCells
                exact countUpTo_pos_of_true hs.nextLoc lSrc hlLt (by simp [isLiveSlot, hcell])
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet]
                  · simp [mapSet, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                  simp [mapSet, hne, hwf.heapBounded l hl]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet] at hx
                  · simp [mapSet, hxs] at hx
                    rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                    have hne : l ≠ lSrc := fun heq =>
                      unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                    exact ⟨hlt, c', by simp [mapSet, hne, hc'], hrc'⟩
                tokValid := fun t' rt' ht' => by
                  dsimp only at ht' ⊢
                  by_cases htt : t' = tok
                  · subst htt
                    simp [mapSet] at ht'
                    subst ht'
                    exact ⟨hlLt, by simp [mapSet]⟩
                  · simp [mapSet, htt] at ht'
                    rcases hwf.tokValid t' rt' ht' with ⟨hlt, hre⟩
                    have hne : rt'.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht')
                    exact ⟨hlt, by simp [mapSet, hne, hre]⟩
                tokDisjoint := fun t₁ t₂ rt₁ rt₂ ht₁ ht₂ heq => by
                  dsimp only at ht₁ ht₂
                  by_cases h1 : t₁ = tok
                  · subst h1
                    simp [mapSet] at ht₁
                    subst ht₁
                    by_cases h2 : t₂ = t₁
                    · exact h2.symm
                    · simp [h2] at ht₂
                      dsimp only at heq
                      exact absurd heq (live_var_disjoint_from_reuse_tok hwf hsrc ht₂)
                  · by_cases h2 : t₂ = tok
                    · subst h2
                      simp [mapSet, h1] at ht₁
                      simp [mapSet] at ht₂
                      subst ht₂
                      exact absurd heq.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht₁)
                    · simp [mapSet, h1] at ht₁
                      simp [mapSet, h2] at ht₂
                      exact hwf.tokDisjoint t₁ t₂ rt₁ rt₂ ht₁ ht₂ heq
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  by_cases hll : l = lSrc
                  · subst hll; simp [mapSet] at hl
                  · simp [mapSet, hll] at hl
                    have hcr := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                    have hne : lSrc ≠ l := Ne.symm hll
                    simp [hne] at hcr
                    rw [hcr, hwf.rcExact l c' hl]
                liveExact := by
                  dsimp only
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.reusable c.sizeClass)) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact] at hLivePos ⊢
                  omega
                tokExact := by
                  dsimp only
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.reusable c.sizeClass)) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
            · simp only [hrc1, ↓reduceIte] at hstep
              have hrcNe1 : c.rc ≠ 1 := hrc1
              cases hstep
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet]
                  · simp [mapSet, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                  simp [mapSet, hne, hwf.heapBounded l hl]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet] at hx
                  · simp [mapSet, hxs] at hx
                    rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                    by_cases hll : l = lSrc
                    · subst hll
                      exact ⟨hlt, { c with rc := c.rc - 1 }, by simp [mapSet], by dsimp only; omega⟩
                    · exact ⟨hlt, c', by simp [mapSet, hll, hc'], hrc'⟩
                tokValid := fun t' rt' ht' => by
                  dsimp only at ht' ⊢
                  rcases hwf.tokValid t' rt' ht' with ⟨hlt, hre⟩
                  have hne : rt'.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht')
                  exact ⟨hlt, by simp [mapSet, hne, hre]⟩
                tokDisjoint := hwf.tokDisjoint
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  have hcr := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                  by_cases hll : l = lSrc
                  · subst hll
                    simp [mapSet] at hl
                    subst hl
                    have hold := hwf.rcExact l c hcell
                    simp at hcr
                    dsimp only; omega
                  · simp [mapSet, hll] at hl
                    have hne : lSrc ≠ l := Ne.symm hll
                    simp [hne] at hcr
                    rw [hcr, hwf.rcExact l c' hl]
                liveExact := by
                  dsimp only
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact]
                  exact hcnt.symm
                tokExact := by
                  dsimp only
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
  | dropFree src =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some lSrc =>
      simp only [hsrc] at hstep
      cases hcell : hs.heap lSrc with
      | none => simp only [hcell] at hstep; cases hstep
      | some entry =>
        simp only [hcell] at hstep
        cases entry with
        | reusable _ => cases hstep
        | live c =>
          have hSrcLt : src < hs.varBound := env_some_lt_varBound hwf hsrc
          rcases hwf.envLive src lSrc hsrc with ⟨hlLt, c0, hc0, hrc0⟩
          rw [hcell] at hc0; cases hc0
          by_cases hrc1 : c.rc = 1
          · simp only [hrc1, ↓reduceIte] at hstep
            cases hstep
            have hLivePos : 0 < hs.liveCells := by
              rw [hwf.liveExact]
              unfold countLiveCells
              exact countUpTo_pos_of_true hs.nextLoc lSrc hlLt (by simp [isLiveSlot, hcell])
            refine {
              envBounded := fun x hx => by
                dsimp only at hx ⊢
                by_cases hxs : x = src
                · subst hxs; simp [mapSet]
                · simp [mapSet, hxs, hwf.envBounded x hx]
              heapBounded := fun l hl => by
                dsimp only at hl ⊢
                have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                simp [mapSet, hne, hwf.heapBounded l hl]
              envLive := fun x l hx => by
                dsimp only at hx ⊢
                by_cases hxs : x = src
                · subst hxs; simp [mapSet] at hx
                · simp [mapSet, hxs] at hx
                  rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                  have hne : l ≠ lSrc := fun heq =>
                    unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                  exact ⟨hlt, c', by simp [mapSet, hne, hc'], hrc'⟩
              tokValid := fun t' rt' ht' => by
                dsimp only at ht' ⊢
                rcases hwf.tokValid t' rt' ht' with ⟨hlt, hre⟩
                have hne : rt'.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht')
                exact ⟨hlt, by simp [mapSet, hne, hre]⟩
              tokDisjoint := hwf.tokDisjoint
              rcExact := fun l c' hl => by
                dsimp only at hl ⊢
                by_cases hll : l = lSrc
                · subst hll; simp [mapSet] at hl
                · simp [mapSet, hll] at hl
                  have hcr := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                  have hne : lSrc ≠ l := Ne.symm hll
                  simp [hne] at hcr
                  rw [hcr, hwf.rcExact l c' hl]
              liveExact := by
                dsimp only
                have hcnt := countLiveCells_mapSet_lt hs.heap lSrc none hlLt
                simp [isLiveSlot, hcell, mapSet] at hcnt
                rw [hwf.liveExact] at hLivePos ⊢
                omega
              tokExact := by
                dsimp only
                have hcnt := countTokenCells_mapSet_lt hs.heap lSrc none hlLt
                simp [isTokenSlot, hcell, mapSet] at hcnt
                rw [hwf.tokExact]
                omega
            }
          · simp only [hrc1, ↓reduceIte] at hstep
            have hrcNe1 : c.rc ≠ 1 := hrc1
            cases hstep
            refine {
              envBounded := fun x hx => by
                dsimp only at hx ⊢
                by_cases hxs : x = src
                · subst hxs; simp [mapSet]
                · simp [mapSet, hxs, hwf.envBounded x hx]
              heapBounded := fun l hl => by
                dsimp only at hl ⊢
                have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                simp [mapSet, hne, hwf.heapBounded l hl]
              envLive := fun x l hx => by
                dsimp only at hx ⊢
                by_cases hxs : x = src
                · subst hxs; simp [mapSet] at hx
                · simp [mapSet, hxs] at hx
                  rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                  by_cases hll : l = lSrc
                  · subst hll
                    exact ⟨hlt, { c with rc := c.rc - 1 }, by simp [mapSet], by dsimp only; omega⟩
                  · exact ⟨hlt, c', by simp [mapSet, hll, hc'], hrc'⟩
              tokValid := fun t' rt' ht' => by
                dsimp only at ht' ⊢
                rcases hwf.tokValid t' rt' ht' with ⟨hlt, hre⟩
                have hne : rt'.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht')
                exact ⟨hlt, by simp [mapSet, hne, hre]⟩
              tokDisjoint := hwf.tokDisjoint
              rcExact := fun l c' hl => by
                dsimp only at hl ⊢
                have hcr := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                by_cases hll : l = lSrc
                · subst hll
                  simp [mapSet] at hl
                  subst hl
                  have hold := hwf.rcExact l c hcell
                  simp at hcr
                  dsimp only; omega
                · simp [mapSet, hll] at hl
                  have hne : lSrc ≠ l := Ne.symm hll
                  simp [hne] at hcr
                  rw [hcr, hwf.rcExact l c' hl]
              liveExact := by
                dsimp only
                have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                  (some (.live { c with rc := c.rc - 1 })) hlLt
                simp [isLiveSlot, hcell, mapSet] at hcnt
                rw [hwf.liveExact]
                omega
              tokExact := by
                dsimp only
                have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                  (some (.live { c with rc := c.rc - 1 })) hlLt
                simp [isTokenSlot, hcell, mapSet] at hcnt
                rw [hwf.tokExact]
                omega
            }
  | moveVar dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            cases hstep
            have hSrcLt : src < hs.varBound := env_some_lt_varBound hwf hsrc
            refine {
              envBounded := fun x hx => by
                dsimp only at hx ⊢
                have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                by_cases hxs : x = src
                · subst hxs; exact absurd hSrcLt (Nat.not_lt.mpr hx)
                · simp [mapSet, hne, hxs, hwf.envBounded x hx]
              heapBounded := hwf.heapBounded
              envLive := fun x l hx => by
                dsimp only at hx ⊢
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet] at hx
                  subst hx
                  exact hwf.envLive src lSrc hsrc
                · simp [mapSet, hxd] at hx
                  by_cases hxs : x = src
                  · subst hxs; simp at hx
                  · simp [hxs] at hx
                    exact hwf.envLive x l hx
              tokValid := hwf.tokValid
              tokDisjoint := hwf.tokDisjoint
              rcExact := fun l c' hl => by
                dsimp only at hl ⊢
                rw [countRefs_move_preserved hs.env dst src lSrc l hcond.1 hSrcLt hsrc hcond.2]
                exact hwf.rcExact l c' hl
              liveExact := hwf.liveExact
              tokExact := hwf.tokExact
            }
    · cases hstep
  | updateField dst src idx val =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hSrcLt : src < hs.varBound := env_some_lt_varBound hwf hsrc
            rcases hwf.envLive src lSrc hsrc with ⟨hlLt, c0, hc0, hrc0⟩
            rw [hcell] at hc0; cases hc0
            by_cases hrc1 : c.rc = 1
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                  by_cases hxs : x = src
                  · subst hxs; exact absurd hSrcLt (Nat.not_lt.mpr hx)
                  · simp [mapSet, hne, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                  simp [mapSet, hne, hwf.heapBounded l hl]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxd : x = dst
                  · subst hxd
                    simp [mapSet] at hx
                    subst hx
                    exact ⟨hlLt, { c with payload := listSet c.payload idx val, rc := 1 },
                      by simp, Nat.le_refl 1⟩
                  · simp [mapSet, hxd] at hx
                    by_cases hxs : x = src
                    · subst hxs; simp at hx
                    · simp [hxs] at hx
                      rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                      exact ⟨hlt, c', by simp [mapSet, hne, hc'], hrc'⟩
                tokValid := fun t rt ht => by
                  dsimp only at ht ⊢
                  rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
                  have hne : rt.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht)
                  exact ⟨hlt, by simp [mapSet, hne, hre]⟩
                tokDisjoint := hwf.tokDisjoint
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  rw [countRefs_move_preserved hs.env dst src lSrc l hcond.1 hSrcLt hsrc hcond.2]
                  by_cases hll : l = lSrc
                  · subst hll
                    simp [mapSet] at hl
                    subst hl
                    dsimp only
                    rw [← hrc1]
                    exact hwf.rcExact l c hcell
                  · simp [mapSet, hll] at hl
                    exact hwf.rcExact l c' hl
                liveExact := by
                  dsimp only
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with payload := listSet c.payload idx val, rc := 1 })) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact]
                  exact hcnt.symm
                tokExact := by
                  dsimp only
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with payload := listSet c.payload idx val, rc := 1 })) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
            · simp only [hrc1, ↓reduceIte] at hstep
              have hrcNe1 : c.rc ≠ 1 := hrc1
              cases hstep
              have hNoRefsNext : countRefs hs.env hs.nextLoc hs.varBound = 0 := by
                unfold countRefs
                apply countUpTo_zero_of_all_false
                intro x _
                cases hx : hs.env x with
                | none => rfl
                | some l =>
                  have hlt := (hwf.envLive x l hx).1
                  have hne : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                  simp [hne]
              have hDstMidNone : mapSet hs.env src none dst = none := by
                cases hcond.2 with
                | inl heq => subst heq; simp [mapSet]
                | inr hn =>
                  by_cases hds : dst = src
                  · subst hds; simp [mapSet]
                  · simp [mapSet, hds, hn]
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                  by_cases hxs : x = src
                  · subst hxs; exact absurd hSrcLt (Nat.not_lt.mpr hx)
                  · simp [mapSet, hne, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne1 : l ≠ hs.nextLoc := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl)
                  have hne2 : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hlLt) hl)
                  simp [mapSet, hne1, hne2, hwf.heapBounded l (Nat.le_of_succ_le hl)]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxd : x = dst
                  · subst hxd
                    simp [mapSet] at hx
                    subst hx
                    exact ⟨Nat.lt_succ_self _,
                      { c with payload := listSet c.payload idx val, rc := 1 },
                      by simp [mapSet], Nat.le_refl 1⟩
                  · simp [mapSet, hxd] at hx
                    by_cases hxs : x = src
                    · subst hxs; simp at hx
                    · simp [hxs] at hx
                      rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                      have hneN : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                      by_cases hll : l = lSrc
                      · subst hll
                        exact ⟨Nat.lt_succ_of_lt hlt, { c with rc := c.rc - 1 },
                          by simp [mapSet, hneN], by dsimp only; omega⟩
                      · exact ⟨Nat.lt_succ_of_lt hlt, c', by simp [mapSet, hneN, hll, hc'], hrc'⟩
                tokValid := fun t rt ht => by
                  dsimp only at ht ⊢
                  rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
                  have hneN : rt.loc ≠ hs.nextLoc := Nat.ne_of_lt hlt
                  have hneS : rt.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht)
                  exact ⟨Nat.lt_succ_of_lt hlt, by simp [mapSet, hneN, hneS, hre]⟩
                tokDisjoint := hwf.tokDisjoint
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  have hcr1 := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                  have hcr2 := countRefs_bind_none (mapSet hs.env src none) dst hs.nextLoc l hcond.1 hDstMidNone
                  by_cases hln : l = hs.nextLoc
                  · subst hln
                    simp [mapSet] at hl
                    subst hl
                    have hneS : lSrc ≠ hs.nextLoc := Nat.ne_of_lt hlLt
                    simp [hneS, hNoRefsNext] at hcr1
                    simp [hcr1] at hcr2
                    exact hcr2.symm
                  · simp [mapSet, hln] at hl
                    have hneN : hs.nextLoc ≠ l := Ne.symm hln
                    simp [hneN] at hcr2
                    by_cases hll : l = lSrc
                    · subst hll
                      simp at hl
                      subst hl
                      have hold := hwf.rcExact l c hcell
                      simp at hcr1
                      dsimp only; omega
                    · simp [hll] at hl
                      have hneS : lSrc ≠ l := Ne.symm hll
                      simp [hneS] at hcr1
                      rw [hcr2, hcr1, hwf.rcExact l c' hl]
                liveExact := by
                  dsimp only
                  rw [countLiveCells_alloc_next]
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact, hcnt]
                tokExact := by
                  dsimp only
                  rw [countTokenCells_alloc_next]
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
    · cases hstep
  | retagObj dst src newTag =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hSrcLt : src < hs.varBound := env_some_lt_varBound hwf hsrc
            rcases hwf.envLive src lSrc hsrc with ⟨hlLt, c0, hc0, hrc0⟩
            rw [hcell] at hc0; cases hc0
            by_cases hrc1 : c.rc = 1
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                  by_cases hxs : x = src
                  · subst hxs; exact absurd hSrcLt (Nat.not_lt.mpr hx)
                  · simp [mapSet, hne, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlLt hl)
                  simp [mapSet, hne, hwf.heapBounded l hl]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxd : x = dst
                  · subst hxd
                    simp [mapSet] at hx
                    subst hx
                    exact ⟨hlLt, { c with tag := newTag, rc := 1 }, by simp, Nat.le_refl 1⟩
                  · simp [mapSet, hxd] at hx
                    by_cases hxs : x = src
                    · subst hxs; simp at hx
                    · simp [hxs] at hx
                      rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                      exact ⟨hlt, c', by simp [mapSet, hne, hc'], hrc'⟩
                tokValid := fun t rt ht => by
                  dsimp only at ht ⊢
                  rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
                  have hne : rt.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht)
                  exact ⟨hlt, by simp [mapSet, hne, hre]⟩
                tokDisjoint := hwf.tokDisjoint
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  rw [countRefs_move_preserved hs.env dst src lSrc l hcond.1 hSrcLt hsrc hcond.2]
                  by_cases hll : l = lSrc
                  · subst hll
                    simp [mapSet] at hl
                    subst hl
                    dsimp only
                    rw [← hrc1]
                    exact hwf.rcExact l c hcell
                  · simp [mapSet, hll] at hl
                    exact hwf.rcExact l c' hl
                liveExact := by
                  dsimp only
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with tag := newTag, rc := 1 })) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact]
                  exact hcnt.symm
                tokExact := by
                  dsimp only
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with tag := newTag, rc := 1 })) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
            · simp only [hrc1, ↓reduceIte] at hstep
              have hrcNe1 : c.rc ≠ 1 := hrc1
              cases hstep
              have hNoRefsNext : countRefs hs.env hs.nextLoc hs.varBound = 0 := by
                unfold countRefs
                apply countUpTo_zero_of_all_false
                intro x _
                cases hx : hs.env x with
                | none => rfl
                | some l =>
                  have hlt := (hwf.envLive x l hx).1
                  have hne : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                  simp [hne]
              have hDstMidNone : mapSet hs.env src none dst = none := by
                cases hcond.2 with
                | inl heq => subst heq; simp [mapSet]
                | inr hn =>
                  by_cases hds : dst = src
                  · subst hds; simp [mapSet]
                  · simp [mapSet, hds, hn]
              refine {
                envBounded := fun x hx => by
                  dsimp only at hx ⊢
                  have hne : x ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.1 hx)
                  by_cases hxs : x = src
                  · subst hxs; exact absurd hSrcLt (Nat.not_lt.mpr hx)
                  · simp [mapSet, hne, hxs, hwf.envBounded x hx]
                heapBounded := fun l hl => by
                  dsimp only at hl ⊢
                  have hne1 : l ≠ hs.nextLoc := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl)
                  have hne2 : l ≠ lSrc := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hlLt) hl)
                  simp [mapSet, hne1, hne2, hwf.heapBounded l (Nat.le_of_succ_le hl)]
                envLive := fun x l hx => by
                  dsimp only at hx ⊢
                  by_cases hxd : x = dst
                  · subst hxd
                    simp [mapSet] at hx
                    subst hx
                    exact ⟨Nat.lt_succ_self _, { c with tag := newTag, rc := 1 },
                      by simp [mapSet], Nat.le_refl 1⟩
                  · simp [mapSet, hxd] at hx
                    by_cases hxs : x = src
                    · subst hxs; simp at hx
                    · simp [hxs] at hx
                      rcases hwf.envLive x l hx with ⟨hlt, c', hc', hrc'⟩
                      have hneN : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                      by_cases hll : l = lSrc
                      · subst hll
                        exact ⟨Nat.lt_succ_of_lt hlt, { c with rc := c.rc - 1 },
                          by simp [mapSet, hneN], by dsimp only; omega⟩
                      · exact ⟨Nat.lt_succ_of_lt hlt, c', by simp [mapSet, hneN, hll, hc'], hrc'⟩
                tokValid := fun t rt ht => by
                  dsimp only at ht ⊢
                  rcases hwf.tokValid t rt ht with ⟨hlt, hre⟩
                  have hneN : rt.loc ≠ hs.nextLoc := Nat.ne_of_lt hlt
                  have hneS : rt.loc ≠ lSrc := Ne.symm (live_var_disjoint_from_reuse_tok hwf hsrc ht)
                  exact ⟨Nat.lt_succ_of_lt hlt, by simp [mapSet, hneN, hneS, hre]⟩
                tokDisjoint := hwf.tokDisjoint
                rcExact := fun l c' hl => by
                  dsimp only at hl ⊢
                  have hcr1 := countRefs_unbind_some hs.env src lSrc l hSrcLt hsrc
                  have hcr2 := countRefs_bind_none (mapSet hs.env src none) dst hs.nextLoc l hcond.1 hDstMidNone
                  by_cases hln : l = hs.nextLoc
                  · subst hln
                    simp [mapSet] at hl
                    subst hl
                    have hneS : lSrc ≠ hs.nextLoc := Nat.ne_of_lt hlLt
                    simp [hneS, hNoRefsNext] at hcr1
                    simp [hcr1] at hcr2
                    exact hcr2.symm
                  · simp [mapSet, hln] at hl
                    have hneN : hs.nextLoc ≠ l := Ne.symm hln
                    simp [hneN] at hcr2
                    by_cases hll : l = lSrc
                    · subst hll
                      simp at hl
                      subst hl
                      have hold := hwf.rcExact l c hcell
                      simp at hcr1
                      dsimp only; omega
                    · simp [hll] at hl
                      have hneS : lSrc ≠ l := Ne.symm hll
                      simp [hneS] at hcr1
                      rw [hcr2, hcr1, hwf.rcExact l c' hl]
                liveExact := by
                  dsimp only
                  rw [countLiveCells_alloc_next]
                  have hcnt := countLiveCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isLiveSlot, hcell, mapSet] at hcnt
                  rw [hwf.liveExact, hcnt]
                tokExact := by
                  dsimp only
                  rw [countTokenCells_alloc_next]
                  have hcnt := countTokenCells_mapSet_lt hs.heap lSrc
                    (some (.live { c with rc := c.rc - 1 })) hlLt
                  simp [isTokenSlot, hcell, mapSet] at hcnt
                  rw [hwf.tokExact]
                  exact hcnt.symm
              }
    · cases hstep
  | observeField src idx =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some lSrc =>
      simp only [hsrc] at hstep
      cases hcell : hs.heap lSrc with
      | none => simp only [hcell] at hstep; cases hstep
      | some entry =>
        simp only [hcell] at hstep
        cases entry with
        | reusable _ => cases hstep
        | live c =>
          cases hstep
          exact {
            envBounded  := hwf.envBounded
            heapBounded := hwf.heapBounded
            envLive     := hwf.envLive
            tokValid    := hwf.tokValid
            tokDisjoint := hwf.tokDisjoint
            rcExact     := hwf.rcExact
            liveExact   := hwf.liveExact
            tokExact    := hwf.tokExact
          }

theorem execHeap_preserves_HeapWF {hs hs' : HeapState} {prog : FipProg}
    (hwf : HeapWF hs) (hexec : execHeap hs prog = some hs') :
    HeapWF hs' := by
  induction prog generalizing hs with
  | nil =>
    simp only [execHeap] at hexec
    cases hexec
    exact hwf
  | cons instr rest ih =>
    simp only [execHeap] at hexec
    cases hstep : stepHeap hs instr with
    | none => simp only [hstep] at hexec; cases hexec
    | some hs1 =>
      simp only [hstep] at hexec
      exact ih (stepHeap_preserves_HeapWF hwf hstep) hexec

/-! ## Section 6: Observational Equivalence (`ObsEquiv`) & Memory Conservation -/

/-- Denotational readback of a variable `x` from a concrete Perceus heap state. -/
def obsVal (hs : HeapState) (x : Var) : Option ObjVal :=
  match hs.env x with
  | none => none
  | some l =>
    match hs.heap l with
    | some (.live c) => some c.toObjVal
    | _ => none

/-- Observational equivalence between concrete Perceus heap state `hs` and pure reference state `rs`:
    same variable bound, identical pure values for every variable, and identical observation trace. -/
structure ObsEquiv (hs : HeapState) (rs : RefState) : Prop where
  varBoundEq : hs.varBound = rs.varBound
  envEq      : ∀ x : Var, obsVal hs x = rs.env x
  logEq      : hs.obsLog = rs.obsLog

theorem obsVal_none_iff_env_none {hs : HeapState} (hwf : HeapWF hs) (x : Var) :
    obsVal hs x = none ↔ hs.env x = none := by
  unfold obsVal
  cases hx : hs.env x with
  | none => simp
  | some l =>
    rcases hwf.envLive x l hx with ⟨_, c, hc, _⟩
    simp [hc]

theorem allocFreshAtNext_ObsEquiv {hs : HeapState} {rs : RefState}
    (hwf : HeapWF hs) (hobs : ObsEquiv hs rs)
    {dst : Var} {tag : Tag} {sc : SizeClass} {payload : List Int} :
    ObsEquiv (allocFreshAtNext hs dst tag sc payload)
      { rs with env := mapSet rs.env dst (some { tag, sizeClass := sc, payload }) } := by
  refine {
    varBoundEq := hobs.varBoundEq
    envEq := fun x => by
      unfold allocFreshAtNext obsVal
      by_cases hxd : x = dst
      · subst hxd
        simp [mapSet, LiveCell.toObjVal]
      · simp only [mapSet, hxd, ↓reduceIte]
        have hprev := hobs.envEq x
        unfold obsVal at hprev
        cases hx : hs.env x with
        | none =>
          rw [hx] at hprev
          exact hprev
        | some l =>
          rw [hx] at hprev
          have hlt := (hwf.envLive x l hx).1
          have hne : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
          simp [hne]
          exact hprev
    logEq := hobs.logEq
  }

/-- Single-step Observational Equivalence Theorem:
    Every Perceus heap-reuse step simulates the pure functional reference semantics
    and preserves `ObsEquiv`. -/
theorem stepHeap_preserves_ObsEquiv {hs hs' : HeapState} {rs : RefState} {instr : FipInstr}
    (hwf : HeapWF hs) (hobs : ObsEquiv hs rs) (hstep : stepHeap hs instr = some hs') :
    ∃ rs', stepRef rs instr = some rs' ∧ ObsEquiv hs' rs' := by
  cases instr with
  | allocFresh dst tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hstep
      have hRNone : rs.env dst = none := by
        rw [← hobs.envEq dst]
        exact (obsVal_none_iff_env_none hwf dst).mpr hcond.2
      refine ⟨{ rs with env := mapSet rs.env dst (some { tag, sizeClass := sc, payload }) }, ?_, ?_⟩
      · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRNone]
      · exact allocFreshAtNext_ObsEquiv hwf hobs
    · cases hstep
  | allocReuse dst tok tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      have hRNone : rs.env dst = none := by
        rw [← hobs.envEq dst]
        exact (obsVal_none_iff_env_none hwf dst).mpr hcond.2
      refine ⟨{ rs with env := mapSet rs.env dst (some { tag, sizeClass := sc, payload }) }, ?_, ?_⟩
      · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRNone]
      · cases htok : hs.toks tok with
        | none =>
          simp only [htok] at hstep
          cases hstep
          exact allocFreshAtNext_ObsEquiv hwf hobs
        | some rt =>
          simp only [htok] at hstep
          split at hstep
          · cases hstep
            refine {
              varBoundEq := hobs.varBoundEq
              envEq := fun x => by
                unfold obsVal
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet, LiveCell.toObjVal]
                · simp only [mapSet, hxd, ↓reduceIte]
                  have hprev := hobs.envEq x
                  unfold obsVal at hprev
                  cases hx : hs.env x with
                  | none => rw [hx] at hprev; exact hprev
                  | some l =>
                    rw [hx] at hprev
                    have hne := live_var_disjoint_from_reuse_tok hwf hx htok
                    simp [hne]
                    exact hprev
              logEq := hobs.logEq
            }
          · cases hstep
            exact allocFreshAtNext_ObsEquiv hwf hobs
    · cases hstep
  | dup dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            cases hstep
            have hRNone : rs.env dst = none := by
              rw [← hobs.envEq dst]
              exact (obsVal_none_iff_env_none hwf dst).mpr hcond.2
            have hRSrc : rs.env src = some c.toObjVal := by
              rw [← hobs.envEq src]
              simp [obsVal, hsrc, hcell]
            refine ⟨{ rs with env := mapSet rs.env dst (some c.toObjVal) }, ?_, ?_⟩
            · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRNone, hRSrc]
            · refine {
                varBoundEq := hobs.varBoundEq
                envEq := fun x => by
                  unfold obsVal
                  by_cases hxd : x = dst
                  · subst hxd
                    simp [mapSet, LiveCell.toObjVal]
                  · simp only [mapSet, hxd, ↓reduceIte]
                    have hprev := hobs.envEq x
                    unfold obsVal at hprev
                    cases hx : hs.env x with
                    | none => rw [hx] at hprev; exact hprev
                    | some l =>
                      rw [hx] at hprev
                      by_cases hll : l = lSrc
                      · subst hll
                        simp only [hcell] at hprev
                        simpa [LiveCell.toObjVal] using hprev
                      · simp [hll]
                        exact hprev
                logEq := hobs.logEq
              }
    · cases hstep
  | dropReset src tok =>
    simp only [stepHeap] at hstep
    cases htok : hs.toks tok with
    | some _ => simp only [htok] at hstep; cases hstep
    | none =>
      simp only [htok] at hstep
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hRSrc : rs.env src = some c.toObjVal := by
              rw [← hobs.envEq src]
              simp [obsVal, hsrc, hcell]
            refine ⟨{ rs with env := mapSet rs.env src none }, ?_, ?_⟩
            · simp [stepRef, hRSrc]
            · by_cases hrc1 : c.rc = 1
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxs : x = src
                    · subst hxs; simp [mapSet]
                    · simp only [mapSet, hxs, ↓reduceIte]
                      have hprev := hobs.envEq x
                      unfold obsVal at hprev
                      cases hx : hs.env x with
                      | none => rw [hx] at hprev; exact hprev
                      | some l =>
                        rw [hx] at hprev
                        have hne : l ≠ lSrc := fun heq =>
                          unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                        simp [hne]
                        exact hprev
                  logEq := hobs.logEq
                }
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxs : x = src
                    · subst hxs; simp [mapSet]
                    · simp only [mapSet, hxs, ↓reduceIte]
                      have hprev := hobs.envEq x
                      unfold obsVal at hprev
                      cases hx : hs.env x with
                      | none => rw [hx] at hprev; exact hprev
                      | some l =>
                        rw [hx] at hprev
                        by_cases hll : l = lSrc
                        · subst hll
                          simp only [hcell] at hprev
                          simpa [LiveCell.toObjVal] using hprev
                        · simp [hll]
                          exact hprev
                  logEq := hobs.logEq
                }
  | dropFree src =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some lSrc =>
      simp only [hsrc] at hstep
      cases hcell : hs.heap lSrc with
      | none => simp only [hcell] at hstep; cases hstep
      | some entry =>
        simp only [hcell] at hstep
        cases entry with
        | reusable _ => cases hstep
        | live c =>
          have hRSrc : rs.env src = some c.toObjVal := by
            rw [← hobs.envEq src]
            simp [obsVal, hsrc, hcell]
          refine ⟨{ rs with env := mapSet rs.env src none }, ?_, ?_⟩
          · simp [stepRef, hRSrc]
          · by_cases hrc1 : c.rc = 1
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              refine {
                varBoundEq := hobs.varBoundEq
                envEq := fun x => by
                  unfold obsVal
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet]
                  · simp only [mapSet, hxs, ↓reduceIte]
                    have hprev := hobs.envEq x
                    unfold obsVal at hprev
                    cases hx : hs.env x with
                    | none => rw [hx] at hprev; exact hprev
                    | some l =>
                      rw [hx] at hprev
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                      simp [hne]
                      exact hprev
                logEq := hobs.logEq
              }
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              refine {
                varBoundEq := hobs.varBoundEq
                envEq := fun x => by
                  unfold obsVal
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet]
                  · simp only [mapSet, hxs, ↓reduceIte]
                    have hprev := hobs.envEq x
                    unfold obsVal at hprev
                    cases hx : hs.env x with
                    | none => rw [hx] at hprev; exact hprev
                    | some l =>
                      rw [hx] at hprev
                      by_cases hll : l = lSrc
                      · subst hll
                        simp only [hcell] at hprev
                        simpa [LiveCell.toObjVal] using hprev
                      · simp [hll]
                        exact hprev
                logEq := hobs.logEq
              }
  | moveVar dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            cases hstep
            have hRSrc : rs.env src = some c.toObjVal := by
              rw [← hobs.envEq src]
              simp [obsVal, hsrc, hcell]
            have hRCond : dst = src ∨ rs.env dst = none := by
              cases hcond.2 with
              | inl heq => exact Or.inl heq
              | inr hn =>
                exact Or.inr (by rw [← hobs.envEq dst]; exact (obsVal_none_iff_env_none hwf dst).mpr hn)
            refine ⟨{ rs with env := mapSet (mapSet rs.env src none) dst (some c.toObjVal) }, ?_, ?_⟩
            · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRCond, hRSrc]
            · refine {
                varBoundEq := hobs.varBoundEq
                envEq := fun x => by
                  unfold obsVal
                  by_cases hxd : x = dst
                  · subst hxd; simp [mapSet, hcell]
                  · by_cases hxs : x = src
                    · subst hxs; simp [mapSet, hxd]
                    · simp only [mapSet, hxd, hxs, ↓reduceIte]
                      exact hobs.envEq x
                logEq := hobs.logEq
              }
    · cases hstep
  | updateField dst src idx val =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hRSrc : rs.env src = some c.toObjVal := by
              rw [← hobs.envEq src]
              simp [obsVal, hsrc, hcell]
            have hRCond : dst = src ∨ rs.env dst = none := by
              cases hcond.2 with
              | inl heq => exact Or.inl heq
              | inr hn =>
                exact Or.inr (by rw [← hobs.envEq dst]; exact (obsVal_none_iff_env_none hwf dst).mpr hn)
            let v' : ObjVal := { c.toObjVal with payload := listSet c.payload idx val }
            refine ⟨{ rs with env := mapSet (mapSet rs.env src none) dst (some v') }, ?_, ?_⟩
            · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRCond, hRSrc, v', LiveCell.toObjVal]
            · by_cases hrc1 : c.rc = 1
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxd : x = dst
                    · subst hxd
                      simp [mapSet, v', LiveCell.toObjVal]
                    · by_cases hxs : x = src
                      · subst hxs; simp [mapSet, hxd]
                      · simp only [mapSet, hxd, hxs, ↓reduceIte]
                        have hprev := hobs.envEq x
                        unfold obsVal at hprev
                        cases hx : hs.env x with
                        | none => rw [hx] at hprev; exact hprev
                        | some l =>
                          rw [hx] at hprev
                          have hne : l ≠ lSrc := fun heq =>
                            unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                          simp [hne]
                          exact hprev
                  logEq := hobs.logEq
                }
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxd : x = dst
                    · subst hxd
                      simp [mapSet, v', LiveCell.toObjVal]
                    · by_cases hxs : x = src
                      · subst hxs; simp [mapSet, hxd]
                      · simp only [mapSet, hxd, hxs, ↓reduceIte]
                        have hprev := hobs.envEq x
                        unfold obsVal at hprev
                        cases hx : hs.env x with
                        | none => rw [hx] at hprev; exact hprev
                        | some l =>
                          rw [hx] at hprev
                          have hlt := (hwf.envLive x l hx).1
                          have hneN : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                          by_cases hll : l = lSrc
                          · subst hll
                            simp only [hcell] at hprev
                            simpa [hneN, LiveCell.toObjVal] using hprev
                          · simp [hneN, hll]
                            exact hprev
                  logEq := hobs.logEq
                }
    · cases hstep
  | retagObj dst src newTag =>
    simp only [stepHeap] at hstep
    split at hstep
    · rename_i hcond
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some lSrc =>
        simp only [hsrc] at hstep
        cases hcell : hs.heap lSrc with
        | none => simp only [hcell] at hstep; cases hstep
        | some entry =>
          simp only [hcell] at hstep
          cases entry with
          | reusable _ => cases hstep
          | live c =>
            have hRSrc : rs.env src = some c.toObjVal := by
              rw [← hobs.envEq src]
              simp [obsVal, hsrc, hcell]
            have hRCond : dst = src ∨ rs.env dst = none := by
              cases hcond.2 with
              | inl heq => exact Or.inl heq
              | inr hn =>
                exact Or.inr (by rw [← hobs.envEq dst]; exact (obsVal_none_iff_env_none hwf dst).mpr hn)
            let v' : ObjVal := { c.toObjVal with tag := newTag }
            refine ⟨{ rs with env := mapSet (mapSet rs.env src none) dst (some v') }, ?_, ?_⟩
            · simp [stepRef, ← hobs.varBoundEq, hcond.1, hRCond, hRSrc, v', LiveCell.toObjVal]
            · by_cases hrc1 : c.rc = 1
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxd : x = dst
                    · subst hxd
                      simp [mapSet, v', LiveCell.toObjVal]
                    · by_cases hxs : x = src
                      · subst hxs; simp [mapSet, hxd]
                      · simp only [mapSet, hxd, hxs, ↓reduceIte]
                        have hprev := hobs.envEq x
                        unfold obsVal at hprev
                        cases hx : hs.env x with
                        | none => rw [hx] at hprev; exact hprev
                        | some l =>
                          rw [hx] at hprev
                          have hne : l ≠ lSrc := fun heq =>
                            unique_rc_no_other_alias hwf hsrc hcell hrc1 hxs (heq ▸ hx)
                          simp [hne]
                          exact hprev
                  logEq := hobs.logEq
                }
              · simp only [hrc1, ↓reduceIte] at hstep
                cases hstep
                refine {
                  varBoundEq := hobs.varBoundEq
                  envEq := fun x => by
                    unfold obsVal
                    by_cases hxd : x = dst
                    · subst hxd
                      simp [mapSet, v', LiveCell.toObjVal]
                    · by_cases hxs : x = src
                      · subst hxs; simp [mapSet, hxd]
                      · simp only [mapSet, hxd, hxs, ↓reduceIte]
                        have hprev := hobs.envEq x
                        unfold obsVal at hprev
                        cases hx : hs.env x with
                        | none => rw [hx] at hprev; exact hprev
                        | some l =>
                          rw [hx] at hprev
                          have hlt := (hwf.envLive x l hx).1
                          have hneN : l ≠ hs.nextLoc := Nat.ne_of_lt hlt
                          by_cases hll : l = lSrc
                          · subst hll
                            simp only [hcell] at hprev
                            simpa [hneN, LiveCell.toObjVal] using hprev
                          · simp [hneN, hll]
                            exact hprev
                  logEq := hobs.logEq
                }
    · cases hstep
  | observeField src idx =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some lSrc =>
      simp only [hsrc] at hstep
      cases hcell : hs.heap lSrc with
      | none => simp only [hcell] at hstep; cases hstep
      | some entry =>
        simp only [hcell] at hstep
        cases entry with
        | reusable _ => cases hstep
        | live c =>
          cases hstep
          have hRSrc : rs.env src = some c.toObjVal := by
            rw [← hobs.envEq src]
            simp [obsVal, hsrc, hcell]
          refine ⟨{ rs with obsLog := rs.obsLog ++ [listGetD c.payload idx] }, ?_, ?_⟩
          · simp [stepRef, hRSrc, LiveCell.toObjVal]
          · exact {
              varBoundEq := hobs.varBoundEq
              envEq := hobs.envEq
              logEq := by simp [hobs.logEq]
            }

/-- Multi-step Observational Equivalence Theorem:
    Executing any FIP program on the Perceus heap-reusing machine produces a state
    observationally equivalent to pure functional execution. -/
theorem execHeap_preserves_ObsEquiv {hs hs' : HeapState} {rs : RefState} {prog : FipProg}
    (hwf : HeapWF hs) (hobs : ObsEquiv hs rs) (hexec : execHeap hs prog = some hs') :
    ∃ rs', execRef rs prog = some rs' ∧ ObsEquiv hs' rs' := by
  induction prog generalizing hs rs with
  | nil =>
    simp only [execHeap] at hexec
    cases hexec
    exact ⟨rs, rfl, hobs⟩
  | cons instr rest ih =>
    simp only [execHeap] at hexec
    cases hstep : stepHeap hs instr with
    | none => simp only [hstep] at hexec; cases hexec
    | some hs1 =>
      simp only [hstep] at hexec
      rcases stepHeap_preserves_ObsEquiv hwf hobs hstep with ⟨rs1, hr1, hobs1⟩
      have hwf1 := stepHeap_preserves_HeapWF hwf hstep
      rcases ih hwf1 hobs1 hexec with ⟨rs', hr', hobs'⟩
      exact ⟨rs', by simp [execRef, hr1, hr'], hobs'⟩

/-- Exact Single-Step Memory Conservation Law:
    Total accounted cells (`liveCells + tokenCells + freedCells`) change by the exact
    number of fresh allocations (`freshAllocs`). -/
theorem stepHeap_memory_conservation {hs hs' : HeapState} {instr : FipInstr}
    (hwf : HeapWF hs) (hstep : stepHeap hs instr = some hs') :
    (hs'.liveCells + hs'.tokenCells + hs'.freedCells) + hs.freshAllocs =
    (hs.liveCells + hs.tokenCells + hs.freedCells) + hs'.freshAllocs := by
  cases instr with
  | allocFresh dst tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases hstep; unfold allocFreshAtNext; dsimp only; omega
    · cases hstep
  | allocReuse dst tok tag sc payload =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases htok : hs.toks tok with
      | none => simp only [htok] at hstep; cases hstep; unfold allocFreshAtNext; dsimp only; omega
      | some rt =>
        simp only [htok] at hstep
        split at hstep
        · cases hstep
          rcases hwf.tokValid tok rt htok with ⟨hrtLt, hrtReuse⟩
          have hTokPos : 0 < hs.tokenCells := by
            rw [hwf.tokExact]
            unfold countTokenCells
            exact countUpTo_pos_of_true hs.nextLoc rt.loc hrtLt (by simp [isTokenSlot, hrtReuse])
          dsimp only; omega
        · cases hstep; unfold allocFreshAtNext; dsimp only; omega
    · cases hstep
  | dup dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some l =>
        simp only [hsrc] at hstep
        cases hc : hs.heap l with
        | none => simp only [hc] at hstep; cases hstep
        | some e => simp only [hc] at hstep; cases e with
          | reusable _ => cases hstep
          | live _ => cases hstep; rfl
    · cases hstep
  | dropReset src tok =>
    simp only [stepHeap] at hstep
    cases htok : hs.toks tok with
    | some _ => simp only [htok] at hstep; cases hstep
    | none =>
      simp only [htok] at hstep
      cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some l =>
        simp only [hsrc] at hstep
        cases hc : hs.heap l with
        | none => simp only [hc] at hstep; cases hstep
        | some e =>
          simp only [hc] at hstep
          cases e with
          | reusable _ => cases hstep
          | live c =>
            by_cases hrc1 : c.rc = 1
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep
              rcases hwf.envLive src l hsrc with ⟨hlLt, _, _, _⟩
              have hLivePos : 0 < hs.liveCells := by
                rw [hwf.liveExact]
                unfold countLiveCells
                exact countUpTo_pos_of_true hs.nextLoc l hlLt (by simp [isLiveSlot, hc])
              dsimp only; omega
            · simp only [hrc1, ↓reduceIte] at hstep
              cases hstep; rfl
  | dropFree src =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some l =>
      simp only [hsrc] at hstep
      cases hc : hs.heap l with
      | none => simp only [hc] at hstep; cases hstep
      | some e =>
        simp only [hc] at hstep
        cases e with
        | reusable _ => cases hstep
        | live c =>
          by_cases hrc1 : c.rc = 1
          · simp only [hrc1, ↓reduceIte] at hstep
            cases hstep
            rcases hwf.envLive src l hsrc with ⟨hlLt, _, _, _⟩
            have hLivePos : 0 < hs.liveCells := by
              rw [hwf.liveExact]
              unfold countLiveCells
              exact countUpTo_pos_of_true hs.nextLoc l hlLt (by simp [isLiveSlot, hc])
            dsimp only; omega
          · simp only [hrc1, ↓reduceIte] at hstep
            cases hstep; rfl
  | moveVar dst src =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some l =>
        simp only [hsrc] at hstep
        cases hc : hs.heap l with
        | none => simp only [hc] at hstep; cases hstep
        | some e => simp only [hc] at hstep; cases e with
          | reusable _ => cases hstep
          | live _ => cases hstep; rfl
    · cases hstep
  | updateField dst src idx val =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some l =>
        simp only [hsrc] at hstep
        cases hc : hs.heap l with
        | none => simp only [hc] at hstep; cases hstep
        | some e =>
          simp only [hc] at hstep
          cases e with
          | reusable _ => cases hstep
          | live c =>
            by_cases hrc1 : c.rc = 1 <;> (simp only [hrc1, ↓reduceIte] at hstep; cases hstep; dsimp only; try omega)
    · cases hstep
  | retagObj dst src newTag =>
    simp only [stepHeap] at hstep
    split at hstep
    · cases hsrc : hs.env src with
      | none => simp only [hsrc] at hstep; cases hstep
      | some l =>
        simp only [hsrc] at hstep
        cases hc : hs.heap l with
        | none => simp only [hc] at hstep; cases hstep
        | some e =>
          simp only [hc] at hstep
          cases e with
          | reusable _ => cases hstep
          | live c =>
            by_cases hrc1 : c.rc = 1 <;> (simp only [hrc1, ↓reduceIte] at hstep; cases hstep; dsimp only; try omega)
    · cases hstep
  | observeField src idx =>
    simp only [stepHeap] at hstep
    cases hsrc : hs.env src with
    | none => simp only [hsrc] at hstep; cases hstep
    | some l =>
      simp only [hsrc] at hstep
      cases hc : hs.heap l with
      | none => simp only [hc] at hstep; cases hstep
      | some e => simp only [hc] at hstep; cases e with
        | reusable _ => cases hstep
        | live _ => cases hstep; rfl

/-! ## Section 7: Opt-In Static `@inPlace` FIP Contract Verifier & Refinement -/

/-- Static ownership cardinality tracked by the `@inPlace` FIP contract verifier. -/
inductive Card where
  | uniq
  | shared
  deriving DecidableEq, Repr

/-- Per-variable static ownership & layout descriptor. -/
structure VarInfo where
  card      : Card
  sizeClass : SizeClass
  deriving DecidableEq, Repr

/-- Static state of the opt-in `@inPlace` FIP verifier. -/
structure StaticState where
  cards    : Var → Option VarInfo
  toks     : Tok → Option SizeClass
  varBound : Nat
  tokBound : Nat

/-- Exact fail-closed diagnostic witness when an `@inPlace` FIP contract is violated. -/
inductive FipViolation where
  | unmatchedAlloc (dst : Var)
  | sizeClassMismatch (tok : Tok) (tokSc : SizeClass) (reqSc : SizeClass)
  | nonUniqueUpdate (src : Var)
  | nonUniqueReset (src : Var)
  | tokenOverwrite (tok : Tok)
  | unconsumedToken (tok : Tok)
  | missingVar (v : Var)
  | invalidDst (dst : Var)
  | invalidTok (tok : Tok)
  deriving DecidableEq, Repr

/-- Single-instruction `@inPlace` FIP static contract check. -/
def checkInstr (ss : StaticState) : FipInstr → Except FipViolation StaticState
  | .allocFresh dst _ _ _ =>
    .error (.unmatchedAlloc dst)
  | .allocReuse dst tok _tag sc _payload =>
    if dst < ss.varBound ∧ (ss.cards dst).isNone then
      match ss.toks tok with
      | none => .error (.unmatchedAlloc dst)
      | some tokSc =>
        if tokSc = sc then
          .ok { ss with
            cards := mapSet ss.cards dst (some { card := .uniq, sizeClass := sc })
            toks  := mapSet ss.toks tok none }
        else
          .error (.sizeClassMismatch tok tokSc sc)
    else .error (.invalidDst dst)
  | .dup dst src =>
    if dst < ss.varBound ∧ (ss.cards dst).isNone then
      match ss.cards src with
      | none => .error (.missingVar src)
      | some info =>
        let sharedInfo : VarInfo := { info with card := .shared }
        .ok { ss with
          cards := mapSet (mapSet ss.cards src (some sharedInfo)) dst (some sharedInfo) }
    else .error (.invalidDst dst)
  | .dropReset src tok =>
    if tok < ss.tokBound then
      match ss.toks tok with
      | some _ => .error (.tokenOverwrite tok)
      | none =>
        match ss.cards src with
        | none => .error (.missingVar src)
        | some info =>
          match info.card with
          | .uniq =>
            .ok { ss with
              cards := mapSet ss.cards src none
              toks  := mapSet ss.toks tok (some info.sizeClass) }
          | .shared => .error (.nonUniqueReset src)
    else .error (.invalidTok tok)
  | .dropFree src =>
    match ss.cards src with
    | none => .error (.missingVar src)
    | some _ => .ok { ss with cards := mapSet ss.cards src none }
  | .moveVar dst src =>
    if dst < ss.varBound ∧ (dst = src ∨ (ss.cards dst).isNone) then
      match ss.cards src with
      | none => .error (.missingVar src)
      | some info =>
        .ok { ss with cards := mapSet (mapSet ss.cards src none) dst (some info) }
    else .error (.invalidDst dst)
  | .updateField dst src _idx _val =>
    if dst < ss.varBound ∧ (dst = src ∨ (ss.cards dst).isNone) then
      match ss.cards src with
      | none => .error (.missingVar src)
      | some info =>
        match info.card with
        | .uniq =>
          .ok { ss with cards := mapSet (mapSet ss.cards src none) dst (some info) }
        | .shared => .error (.nonUniqueUpdate src)
    else .error (.invalidDst dst)
  | .retagObj dst src _newTag =>
    if dst < ss.varBound ∧ (dst = src ∨ (ss.cards dst).isNone) then
      match ss.cards src with
      | none => .error (.missingVar src)
      | some info =>
        match info.card with
        | .uniq =>
          .ok { ss with cards := mapSet (mapSet ss.cards src none) dst (some info) }
        | .shared => .error (.nonUniqueUpdate src)
    else .error (.invalidDst dst)
  | .observeField src _idx =>
    match ss.cards src with
    | none => .error (.missingVar src)
    | some _ => .ok ss

/-- Multi-instruction `@inPlace` FIP static check. -/
def checkProg (ss : StaticState) : FipProg → Except FipViolation StaticState
  | [] => .ok ss
  | instr :: rest =>
    match checkInstr ss instr with
    | .ok ss' => checkProg ss' rest
    | .error e => .error e

/-- Find any unconsumed reuse token in `0 .. bound-1`. -/
def findLeakedToken (toks : Tok → Option SizeClass) : Nat → Option Tok
  | 0 => none
  | n + 1 =>
    match findLeakedToken toks n with
    | some t => some t
    | none => if (toks n).isSome then some n else none

theorem findLeakedToken_some_implies_exists (toks : Tok → Option SizeClass) :
    ∀ n t, findLeakedToken toks n = some t → ∃ k, k < n ∧ toks k ≠ none
  | 0, _, h => by simp [findLeakedToken] at h
  | n + 1, t, h => by
    simp only [findLeakedToken] at h
    cases hrec : findLeakedToken toks n with
    | some t' =>
      rcases findLeakedToken_some_implies_exists toks n t' hrec with ⟨k, hk, hne⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hne⟩
    | none =>
      simp only [hrec] at h
      split at h
      · rename_i hsome
        refine ⟨n, Nat.lt_succ_self n, ?_⟩
        cases hm : toks n
        · simp [hm] at hsome
        · simp
      · cases h

theorem findLeakedToken_none_iff (toks : Tok → Option SizeClass) :
    ∀ n, findLeakedToken toks n = none ↔ ∀ t, t < n → toks t = none
  | 0 => by simp [findLeakedToken]
  | n + 1 => by
    simp only [findLeakedToken]
    cases hrec : findLeakedToken toks n with
    | some t =>
      constructor
      · intro h; cases h
      · intro hall
        rcases findLeakedToken_some_implies_exists toks n t hrec with ⟨k, hk, hne⟩
        exact absurd (hall k (Nat.lt_succ_of_lt hk)) hne
    | none =>
      have hih := (findLeakedToken_none_iff toks n).mp hrec
      constructor
      · intro h t ht
        by_cases hsome : (toks n).isSome = true
        · simp [hsome] at h
        · simp [hsome] at h
          by_cases htn : t = n
          · subst htn
            cases htnv : toks t
            · rfl
            · simp [htnv] at hsome
          · exact hih t (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) htn)
      · intro hall
        have hn := hall n (Nat.lt_succ_self n)
        simp [hn]

/-- Opt-in `@inPlace` FIP contract verifier.
    When `isAnnotated = false`, immediately succeeds without failing compilation (opt-in non-interference).
    When `isAnnotated = true`, runs `checkProg` and requires all reuse tokens to be consumed. -/
def verifyInPlaceContract (isAnnotated : Bool) (ss : StaticState) (prog : FipProg) :
    Except FipViolation StaticState :=
  if !isAnnotated then
    .ok ss
  else
    match checkProg ss prog with
    | .error e => .error e
    | .ok ss' =>
      match findLeakedToken ss'.toks ss'.tokBound with
      | some t => .error (.unconsumedToken t)
      | none => .ok ss'

/-- Static-to-dynamic refinement invariant connecting `StaticState` to concrete `HeapState`. -/
structure StaticRefines (ss : StaticState) (hs : HeapState) : Prop where
  varBoundEq : ss.varBound = hs.varBound
  tokBounded : ∀ t, ss.tokBound ≤ t → ss.toks t = none
  cardsSound : ∀ x : Var,
    match ss.cards x with
    | none => hs.env x = none
    | some info =>
      ∃ l c, hs.env x = some l ∧ hs.heap l = some (.live c) ∧
        c.sizeClass = info.sizeClass ∧ (info.card = .uniq → c.rc = 1)
  toksSound  : ∀ t : Tok,
    match ss.toks t with
    | none => hs.toks t = none
    | some sc => ∃ rt, hs.toks t = some rt ∧ rt.sizeClass = sc

/-- Helper: when `ss.toks` is empty everywhere, `hs.tokenCells = 0`. -/
theorem empty_static_toks_implies_zero_tokenCells {ss : StaticState} {hs : HeapState}
    (hwf : HeapWF hs) (href : StaticRefines ss hs)
    (hEmpty : ∀ t, ss.toks t = none)
    (hAllTokCovered : ∀ l sc, hs.heap l = some (.reusable sc) → ∃ t rt, hs.toks t = some rt ∧ rt.loc = l) :
    hs.tokenCells = 0 := by
  rw [hwf.tokExact]
  unfold countTokenCells
  apply countUpTo_zero_of_all_false
  intro l _
  unfold isTokenSlot
  cases hl : hs.heap l with
  | none => rfl
  | some e =>
    cases e with
    | live _ => rfl
    | reusable sc =>
      rcases hAllTokCovered l sc hl with ⟨t, rt, htok, _⟩
      have hst := href.toksSound t
      rw [hEmpty t] at hst
      rw [hst] at htok
      cases htok

/-! ## Section 8: Master Soundness Theorems -/

/-- Single-Step FIP Soundness Theorem:
    Any instruction accepted by `checkInstr` on a well-formed, statically-refined Perceus heap:
      1. Takes a concrete step without getting stuck (`stepHeap hs instr = some hs'`),
      2. Preserves `StaticRefines ss' hs'`,
      3. Performs ZERO fresh heap allocations (`hs'.freshAllocs = hs.freshAllocs`),
      4. Performs ZERO COW copies (`hs'.cowCopies = hs.cowCopies`),
      5. Never increases heap high-water mark (`hs'.nextLoc = hs.nextLoc`),
      6. Guarantees non-increasing total active heap (`hs'.liveCells + hs'.tokenCells ≤ hs.liveCells + hs.tokenCells`),
         and exact equality `hs'.liveCells + hs'.tokenCells = hs.liveCells + hs.tokenCells` whenever `instr` is not `dropFree`. -/
theorem fip_step_sound {ss ss' : StaticState} {hs : HeapState} {instr : FipInstr}
    (hwf : HeapWF hs) (href : StaticRefines ss hs)
    (hchk : checkInstr ss instr = .ok ss') :
    ∃ hs', stepHeap hs instr = some hs' ∧
      StaticRefines ss' hs' ∧
      hs'.freshAllocs = hs.freshAllocs ∧
      hs'.cowCopies = hs.cowCopies ∧
      hs'.nextLoc = hs.nextLoc ∧
      hs'.liveCells + hs'.tokenCells ≤ hs.liveCells + hs.tokenCells ∧
      (IsDropFree [instr] → hs'.liveCells + hs'.tokenCells = hs.liveCells + hs.tokenCells) := by
  cases instr with
  | allocFresh dst tag sc payload =>
    simp [checkInstr] at hchk
  | allocReuse dst tok tag sc payload =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond
      cases hst : ss.toks tok with
      | none => simp only [hst] at hchk; cases hchk
      | some tokSc =>
        simp only [hst] at hchk
        split at hchk
        · rename_i hscEq
          cases hchk
          have hDstNoneS : ss.cards dst = none := Option.isNone_iff_eq_none.mp hcond.2
          have hDstNoneH : hs.env dst = none := by
            have hc := href.cardsSound dst; rw [hDstNoneS] at hc; exact hc
          have hTokH : ∃ rt, hs.toks tok = some rt ∧ rt.sizeClass = tokSc := by
            have ht := href.toksSound tok; rw [hst] at ht; exact ht
          rcases hTokH with ⟨rt, hrt, hrtSc⟩
          have hScMatch : rt.sizeClass = sc := hrtSc.trans hscEq
          rcases hwf.tokValid tok rt hrt with ⟨hrtLt, hrtReuse⟩
          have hTokPos : 0 < hs.tokenCells := by
            rw [hwf.tokExact]
            unfold countTokenCells
            exact countUpTo_pos_of_true hs.nextLoc rt.loc hrtLt (by simp [isTokenSlot, hrtReuse])
          let cell : LiveCell := { tag, sizeClass := sc, payload, rc := 1 }
          let hs' : HeapState :=
            { hs with
              heap         := mapSet hs.heap rt.loc (some (.live cell))
              env          := mapSet hs.env dst (some rt.loc)
              toks         := mapSet hs.toks tok none
              liveCells    := hs.liveCells + 1
              tokenCells   := hs.tokenCells - 1
              reusedAllocs := hs.reusedAllocs + 1 }
          refine ⟨hs', ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
          · simp [stepHeap, hs', cell, ← href.varBoundEq, hcond.1, hDstNoneH, hrt, hScMatch]
          · refine {
              varBoundEq := href.varBoundEq
              tokBounded := fun t ht => by
                by_cases htt : t = tok
                · subst htt; simp [mapSet]
                · simp [mapSet, htt, href.tokBounded t ht]
              cardsSound := fun x => by
                dsimp only [hs']
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet, cell]
                · simp only [mapSet, hxd, ↓reduceIte]
                  have hc := href.cardsSound x
                  cases hsx : ss.cards x with
                  | none => rw [hsx] at hc; exact hc
                  | some info =>
                    rw [hsx] at hc
                    rcases hc with ⟨l, c, hxl, hcl, hcs, hcu⟩
                    have hne := live_var_disjoint_from_reuse_tok hwf hxl hrt
                    exact ⟨l, c, hxl, by simp [hne, hcl], hcs, hcu⟩
              toksSound := fun t => by
                dsimp only [hs']
                by_cases htt : t = tok
                · subst htt; simp [mapSet]
                · simp only [mapSet, htt, ↓reduceIte]
                  exact href.toksSound t
            }
          · dsimp only [hs']; omega
          · intro _; dsimp only [hs']; omega
        · cases hchk
    · cases hchk
  | dup dst src =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond
      cases hss : ss.cards src with
      | none => simp only [hss] at hchk; cases hchk
      | some info =>
        simp only [hss] at hchk; cases hchk
        have hDstNoneS : ss.cards dst = none := Option.isNone_iff_eq_none.mp hcond.2
        have hDstNoneH : hs.env dst = none := by
          have hc := href.cardsSound dst; rw [hDstNoneS] at hc; exact hc
        have hSrcH := href.cardsSound src
        rw [hss] at hSrcH
        rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, hcsSrc, _⟩
        let hs' : HeapState :=
          { hs with
            heap := mapSet hs.heap lSrc (some (.live { c with rc := c.rc + 1 }))
            env  := mapSet hs.env dst (some lSrc) }
        refine ⟨hs', ?_, ?_, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
        · simp [stepHeap, hs', ← href.varBoundEq, hcond.1, hDstNoneH, hxlSrc, hclSrc]
        · refine {
            varBoundEq := href.varBoundEq
            tokBounded := href.tokBounded
            cardsSound := fun x => by
              dsimp only [hs']
              by_cases hxd : x = dst
              · subst hxd
                simp [mapSet, hcsSrc]
              · by_cases hxs : x = src
                · subst hxs
                  simp [mapSet, hxd, hxlSrc, hcsSrc]
                · simp only [mapSet, hxd, hxs, ↓reduceIte]
                  have hc := href.cardsSound x
                  cases hsx : ss.cards x with
                  | none => rw [hsx] at hc; exact hc
                  | some infoX =>
                    rw [hsx] at hc
                    rcases hc with ⟨l, c', hxl, hcl, hcs, hcu⟩
                    by_cases hll : l = lSrc
                    · subst hll
                      rw [hclSrc] at hcl; cases hcl
                      refine ⟨l, { c with rc := c.rc + 1 }, hxl, by simp, hcs, ?_⟩
                      intro hUniq
                      have h1 := hcu hUniq
                      exact absurd hxlSrc (unique_rc_no_other_alias hwf hxl hclSrc h1 (Ne.symm hxs))
                    · exact ⟨l, c', hxl, by simp [hll, hcl], hcs, hcu⟩
            toksSound := href.toksSound
          }
    · cases hchk
  | dropReset src tok =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i htokLt
      cases hst : ss.toks tok with
      | some _ => simp only [hst] at hchk; cases hchk
      | none =>
        simp only [hst] at hchk
        cases hss : ss.cards src with
        | none => simp only [hss] at hchk; cases hchk
        | some info =>
          simp only [hss] at hchk
          cases hcard : info.card with
          | shared => simp only [hcard] at hchk; cases hchk
          | uniq =>
            simp only [hcard] at hchk; cases hchk
            have hTokNoneH : hs.toks tok = none := by
              have ht := href.toksSound tok; rw [hst] at ht; exact ht
            have hSrcH := href.cardsSound src
            rw [hss] at hSrcH
            rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, hcsSrc, hcuSrc⟩
            have hrc1 : c.rc = 1 := hcuSrc hcard
            rcases hwf.envLive src lSrc hxlSrc with ⟨hlLt, _, _, _⟩
            have hLivePos : 0 < hs.liveCells := by
              rw [hwf.liveExact]
              unfold countLiveCells
              exact countUpTo_pos_of_true hs.nextLoc lSrc hlLt (by simp [isLiveSlot, hclSrc])
            let hs' : HeapState :=
              { hs with
                heap       := mapSet hs.heap lSrc (some (.reusable c.sizeClass))
                env        := mapSet hs.env src none
                toks       := mapSet hs.toks tok (some { loc := lSrc, sizeClass := c.sizeClass })
                liveCells  := hs.liveCells - 1
                tokenCells := hs.tokenCells + 1 }
            refine ⟨hs', ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
            · simp [stepHeap, hs', hTokNoneH, hxlSrc, hclSrc, hrc1]
            · refine {
                varBoundEq := href.varBoundEq
                tokBounded := fun t ht => by
                  have hne : t ≠ tok := Nat.ne_of_gt (Nat.lt_of_lt_of_le htokLt ht)
                  simp [mapSet, hne, href.tokBounded t ht]
                cardsSound := fun x => by
                  dsimp only [hs']
                  by_cases hxs : x = src
                  · subst hxs; simp [mapSet]
                  · simp only [mapSet, hxs, ↓reduceIte]
                    have hc := href.cardsSound x
                    cases hsx : ss.cards x with
                    | none => rw [hsx] at hc; exact hc
                    | some infoX =>
                      rw [hsx] at hc
                      rcases hc with ⟨l, c', hxl, hcl, hcs, hcu⟩
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hxlSrc hclSrc hrc1 hxs (heq ▸ hxl)
                      exact ⟨l, c', hxl, by simp [hne, hcl], hcs, hcu⟩
                toksSound := fun t => by
                  dsimp only [hs']
                  by_cases htt : t = tok
                  · subst htt; simp [mapSet, hcsSrc]
                  · simp only [mapSet, htt, ↓reduceIte]
                    exact href.toksSound t
              }
            · dsimp only [hs']; omega
            · intro _; dsimp only [hs']; omega
    · cases hchk
  | dropFree src =>
    simp only [checkInstr] at hchk
    cases hss : ss.cards src with
    | none => simp only [hss] at hchk; cases hchk
    | some info =>
      simp only [hss] at hchk; cases hchk
      have hSrcH := href.cardsSound src
      rw [hss] at hSrcH
      rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, _, _⟩
      by_cases hrc1 : c.rc = 1
      · let hs' : HeapState :=
          { hs with
            heap       := mapSet hs.heap lSrc none
            env        := mapSet hs.env src none
            liveCells  := hs.liveCells - 1
            freedCells := hs.freedCells + 1 }
        refine ⟨hs', ?_, ?_, rfl, rfl, rfl, ?_, fun h => False.elim h⟩
        · simp [stepHeap, hs', hxlSrc, hclSrc, hrc1]
        · refine {
            varBoundEq := href.varBoundEq
            tokBounded := href.tokBounded
            cardsSound := fun x => by
              dsimp only [hs']
              by_cases hxs : x = src
              · subst hxs; simp [mapSet]
              · simp only [mapSet, hxs, ↓reduceIte]
                have hc := href.cardsSound x
                cases hsx : ss.cards x with
                | none => rw [hsx] at hc; exact hc
                | some infoX =>
                  rw [hsx] at hc
                  rcases hc with ⟨l, c', hxl, hcl, hcs, hcu⟩
                  have hne : l ≠ lSrc := fun heq =>
                    unique_rc_no_other_alias hwf hxlSrc hclSrc hrc1 hxs (heq ▸ hxl)
                  exact ⟨l, c', hxl, by simp [hne, hcl], hcs, hcu⟩
            toksSound := href.toksSound
          }
        · dsimp only [hs']; omega
      · let hs' : HeapState :=
          { hs with
            heap := mapSet hs.heap lSrc (some (.live { c with rc := c.rc - 1 }))
            env  := mapSet hs.env src none }
        refine ⟨hs', ?_, ?_, rfl, rfl, rfl, Nat.le_refl _, fun h => False.elim h⟩
        · simp [stepHeap, hs', hxlSrc, hclSrc, hrc1]
        · refine {
            varBoundEq := href.varBoundEq
            tokBounded := href.tokBounded
            cardsSound := fun x => by
              dsimp only [hs']
              by_cases hxs : x = src
              · subst hxs; simp [mapSet]
              · simp only [mapSet, hxs, ↓reduceIte]
                have hc := href.cardsSound x
                cases hsx : ss.cards x with
                | none => rw [hsx] at hc; exact hc
                | some infoX =>
                  rw [hsx] at hc
                  rcases hc with ⟨l, c', hxl, hcl, hcs, hcu⟩
                  by_cases hll : l = lSrc
                  · subst hll
                    rw [hclSrc] at hcl; cases hcl
                    refine ⟨l, { c with rc := c.rc - 1 }, hxl, by simp, hcs, ?_⟩
                    intro hUniq
                    have h1 := hcu hUniq
                    exact absurd h1 hrc1
                  · exact ⟨l, c', hxl, by simp [hll, hcl], hcs, hcu⟩
            toksSound := href.toksSound
          }
  | moveVar dst src =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond
      cases hss : ss.cards src with
      | none => simp only [hss] at hchk; cases hchk
      | some info =>
        simp only [hss] at hchk; cases hchk
        have hSrcH := href.cardsSound src
        rw [hss] at hSrcH
        rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, hcsSrc, hcuSrc⟩
        have hDstH : dst = src ∨ hs.env dst = none := by
          cases hcond.2 with
          | inl heq => exact Or.inl heq
          | inr hn =>
            have hdn : ss.cards dst = none := Option.isNone_iff_eq_none.mp hn
            have hc := href.cardsSound dst; rw [hdn] at hc; exact Or.inr hc
        let hs' : HeapState :=
          { hs with env := mapSet (mapSet hs.env src none) dst (some lSrc) }
        refine ⟨hs', ?_, ?_, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
        · simp [stepHeap, hs', ← href.varBoundEq, hcond.1, hDstH, hxlSrc, hclSrc]
        · refine {
            varBoundEq := href.varBoundEq
            tokBounded := href.tokBounded
            cardsSound := fun x => by
              dsimp only [hs']
              by_cases hxd : x = dst
              · subst hxd
                simp only [mapSet_eq]
                exact ⟨lSrc, c, by simp, hclSrc, hcsSrc, hcuSrc⟩
              · by_cases hxs : x = src
                · subst hxs; simp [mapSet, hxd]
                · simp only [mapSet, hxd, hxs, ↓reduceIte]
                  exact href.cardsSound x
            toksSound := href.toksSound
          }
    · cases hchk
  | updateField dst src idx val =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond
      cases hss : ss.cards src with
      | none => simp only [hss] at hchk; cases hchk
      | some info =>
        simp only [hss] at hchk
        cases hcard : info.card with
        | shared => simp only [hcard] at hchk; cases hchk
        | uniq =>
          simp only [hcard] at hchk; cases hchk
          have hSrcH := href.cardsSound src
          rw [hss] at hSrcH
          rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, hcsSrc, hcuSrc⟩
          have hrc1 : c.rc = 1 := hcuSrc hcard
          have hDstH : dst = src ∨ hs.env dst = none := by
            cases hcond.2 with
            | inl heq => exact Or.inl heq
            | inr hn =>
              have hdn : ss.cards dst = none := Option.isNone_iff_eq_none.mp hn
              have hc := href.cardsSound dst; rw [hdn] at hc; exact Or.inr hc
          let c' : LiveCell := { c with payload := listSet c.payload idx val }
          let hs' : HeapState :=
            { hs with
              heap         := mapSet hs.heap lSrc (some (.live c'))
              env          := mapSet (mapSet hs.env src none) dst (some lSrc)
              reusedAllocs := hs.reusedAllocs + 1 }
          refine ⟨hs', ?_, ?_, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
          · simp [stepHeap, hs', c', ← href.varBoundEq, hcond.1, hDstH, hxlSrc, hclSrc, hrc1]
          · refine {
              varBoundEq := href.varBoundEq
              tokBounded := href.tokBounded
              cardsSound := fun x => by
                dsimp only [hs']
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet, c', hcsSrc, hrc1]
                · by_cases hxs : x = src
                  · subst hxs; simp [mapSet, hxd]
                  · simp only [mapSet, hxd, hxs, ↓reduceIte]
                    have hc := href.cardsSound x
                    cases hsx : ss.cards x with
                    | none => rw [hsx] at hc; exact hc
                    | some infoX =>
                      rw [hsx] at hc
                      rcases hc with ⟨l, c0, hxl, hcl, hcs, hcu⟩
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hxlSrc hclSrc hrc1 hxs (heq ▸ hxl)
                      exact ⟨l, c0, hxl, by simp [hne, hcl], hcs, hcu⟩
              toksSound := href.toksSound
            }
    · cases hchk
  | retagObj dst src newTag =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond
      cases hss : ss.cards src with
      | none => simp only [hss] at hchk; cases hchk
      | some info =>
        simp only [hss] at hchk
        cases hcard : info.card with
        | shared => simp only [hcard] at hchk; cases hchk
        | uniq =>
          simp only [hcard] at hchk; cases hchk
          have hSrcH := href.cardsSound src
          rw [hss] at hSrcH
          rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, hcsSrc, hcuSrc⟩
          have hrc1 : c.rc = 1 := hcuSrc hcard
          have hDstH : dst = src ∨ hs.env dst = none := by
            cases hcond.2 with
            | inl heq => exact Or.inl heq
            | inr hn =>
              have hdn : ss.cards dst = none := Option.isNone_iff_eq_none.mp hn
              have hc := href.cardsSound dst; rw [hdn] at hc; exact Or.inr hc
          let c' : LiveCell := { c with tag := newTag }
          let hs' : HeapState :=
            { hs with
              heap         := mapSet hs.heap lSrc (some (.live c'))
              env          := mapSet (mapSet hs.env src none) dst (some lSrc)
              reusedAllocs := hs.reusedAllocs + 1 }
          refine ⟨hs', ?_, ?_, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
          · simp [stepHeap, hs', c', ← href.varBoundEq, hcond.1, hDstH, hxlSrc, hclSrc, hrc1]
          · refine {
              varBoundEq := href.varBoundEq
              tokBounded := href.tokBounded
              cardsSound := fun x => by
                dsimp only [hs']
                by_cases hxd : x = dst
                · subst hxd
                  simp [mapSet, c', hcsSrc, hrc1]
                · by_cases hxs : x = src
                  · subst hxs; simp [mapSet, hxd]
                  · simp only [mapSet, hxd, hxs, ↓reduceIte]
                    have hc := href.cardsSound x
                    cases hsx : ss.cards x with
                    | none => rw [hsx] at hc; exact hc
                    | some infoX =>
                      rw [hsx] at hc
                      rcases hc with ⟨l, c0, hxl, hcl, hcs, hcu⟩
                      have hne : l ≠ lSrc := fun heq =>
                        unique_rc_no_other_alias hwf hxlSrc hclSrc hrc1 hxs (heq ▸ hxl)
                      exact ⟨l, c0, hxl, by simp [hne, hcl], hcs, hcu⟩
              toksSound := href.toksSound
            }
    · cases hchk
  | observeField src idx =>
    simp only [checkInstr] at hchk
    cases hss : ss.cards src with
    | none => simp only [hss] at hchk; cases hchk
    | some info =>
      simp only [hss] at hchk; cases hchk
      have hSrcH := href.cardsSound src
      rw [hss] at hSrcH
      rcases hSrcH with ⟨lSrc, c, hxlSrc, hclSrc, _, _⟩
      let hs' : HeapState := { hs with obsLog := hs.obsLog ++ [listGetD c.payload idx] }
      refine ⟨hs', ?_, {
        varBoundEq := href.varBoundEq
        tokBounded := href.tokBounded
        cardsSound := href.cardsSound
        toksSound  := href.toksSound
      }, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
      simp [stepHeap, hs', hxlSrc, hclSrc]

/-- Multi-step FIP program soundness (inductive lifting of `fip_step_sound`). -/
theorem fip_prog_sound {ss ss' : StaticState} {hs : HeapState} {prog : FipProg}
    (hwf : HeapWF hs) (href : StaticRefines ss hs)
    (hchk : checkProg ss prog = .ok ss') :
    ∃ hs', execHeap hs prog = some hs' ∧
      HeapWF hs' ∧
      StaticRefines ss' hs' ∧
      hs'.freshAllocs = hs.freshAllocs ∧
      hs'.cowCopies = hs.cowCopies ∧
      hs'.nextLoc = hs.nextLoc ∧
      hs'.liveCells + hs'.tokenCells ≤ hs.liveCells + hs.tokenCells ∧
      (IsDropFree prog → hs'.liveCells + hs'.tokenCells = hs.liveCells + hs.tokenCells) := by
  induction prog generalizing ss hs with
  | nil =>
    simp only [checkProg] at hchk
    cases hchk
    exact ⟨hs, rfl, hwf, href, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
  | cons instr rest ih =>
    simp only [checkProg] at hchk
    cases hc1 : checkInstr ss instr with
    | error e => simp only [hc1] at hchk; cases hchk
    | ok ss1 =>
      simp only [hc1] at hchk
      rcases fip_step_sound hwf href hc1 with
        ⟨hs1, hstep1, href1, hfa1, hcow1, hnl1, hle1, hdf1⟩
      have hwf1 := stepHeap_preserves_HeapWF hwf hstep1
      rcases ih hwf1 href1 hchk with
        ⟨hs', hexec', hwf', href', hfa', hcow', hnl', hle', hdf'⟩
      refine ⟨hs', by simp [execHeap, hstep1, hexec'], hwf', href',
        hfa'.trans hfa1, hcow'.trans hcow1, hnl'.trans hnl1,
        Nat.le_trans hle' hle1, ?_⟩
      intro hdf
      cases instr with
      | dropFree _ => exact False.elim hdf
      | _ =>
        have h1 := hdf1 trivial
        have h2 := hdf' hdf
        omega

/-- **MASTER THEOREM (`fip_inplace_contract_sound`)**:
    If a program `prog` passes Zed's `@inPlace` FIP contract verifier (`verifyInPlaceContract true`)
    from a well-formed Perceus heap `hs` refined by `ss` and observationally equivalent to pure
    reference state `rs`, then:
      1. Both concrete Perceus execution and pure functional reference execution succeed,
      2. **Observational Semantics Preservation**: `ObsEquiv hs' rs'` (identical live values and
         identical observable output log),
      3. **Zero Fresh Heap Allocations**: `hs'.freshAllocs = hs.freshAllocs`,
      4. **Zero Copy-on-Write Fallbacks**: `hs'.cowCopies = hs.cowCopies`,
      5. **Zero Heap High-Water-Mark Growth**: `hs'.nextLoc = hs.nextLoc`,
      6. **Zero Net Heap Allocation**: `hs'.liveCells + hs'.tokenCells ≤ hs.liveCells + hs.tokenCells`
         (and zero leaked reuse tokens in `hs'.toks`),
      7. **Exact Heap Invariant Preservation**: `HeapWF hs'` (exact refcounts & accounting). -/
theorem fip_inplace_contract_sound {ss ss' : StaticState} {hs : HeapState} {rs : RefState}
    {prog : FipProg}
    (hwf : HeapWF hs) (href : StaticRefines ss hs) (hobs : ObsEquiv hs rs)
    (hver : verifyInPlaceContract true ss prog = .ok ss') :
    ∃ hs' rs',
      execHeap hs prog = some hs' ∧
      execRef rs prog = some rs' ∧
      HeapWF hs' ∧
      StaticRefines ss' hs' ∧
      ObsEquiv hs' rs' ∧
      hs'.freshAllocs = hs.freshAllocs ∧
      hs'.cowCopies = hs.cowCopies ∧
      hs'.nextLoc = hs.nextLoc ∧
      hs'.liveCells + hs'.tokenCells ≤ hs.liveCells + hs.tokenCells ∧
      (∀ t, hs'.toks t = none) := by
  simp only [verifyInPlaceContract, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
  cases hchk : checkProg ss prog with
  | error e => simp only [hchk] at hver; cases hver
  | ok ss1 =>
    simp only [hchk] at hver
    cases hleak : findLeakedToken ss1.toks ss1.tokBound with
    | some t => simp only [hleak] at hver; cases hver
    | none =>
      simp only [hleak] at hver
      cases hver
      rcases fip_prog_sound hwf href hchk with
        ⟨hs', hexecH, hwf', href', hfa', hcow', hnl', hle', _⟩
      rcases execHeap_preserves_ObsEquiv hwf hobs hexecH with ⟨rs', hexecR, hobs'⟩
      have hAllTokNone : ∀ t, hs'.toks t = none := by
        intro t
        have hst := href'.toksSound t
        by_cases ht : t < ss'.tokBound
        · have hnone := (findLeakedToken_none_iff ss'.toks ss'.tokBound).mp hleak t ht
          rw [hnone] at hst
          exact hst
        · have hnone := href'.tokBounded t (Nat.le_of_not_lt ht)
          rw [hnone] at hst
          exact hst
      exact ⟨hs', rs', hexecH, hexecR, hwf', href', hobs', hfa', hcow', hnl', hle', hAllTokNone⟩

/-- **Exact Zero Net Heap Allocation Theorem for Drop-Free `@inPlace` FIP Programs**:
    When a drop-free `@inPlace` program starts with zero pending tokens (`hs.tokenCells = 0`)
    and passes verification, the active heap size `liveCells + tokenCells` is **strictly invariant**
    (`hs'.liveCells + hs'.tokenCells = hs.liveCells`), with zero fresh allocations and zero high-water
    mark growth. -/
theorem fip_drop_free_exact_zero_net_heap {ss ss' : StaticState} {hs : HeapState} {rs : RefState}
    {prog : FipProg}
    (hwf : HeapWF hs) (href : StaticRefines ss hs) (hobs : ObsEquiv hs rs)
    (hdf : IsDropFree prog) (hNoTokStart : hs.tokenCells = 0)
    (hver : verifyInPlaceContract true ss prog = .ok ss') :
    ∃ hs' rs',
      execHeap hs prog = some hs' ∧
      execRef rs prog = some rs' ∧
      ObsEquiv hs' rs' ∧
      hs'.freshAllocs = hs.freshAllocs ∧
      hs'.nextLoc = hs.nextLoc ∧
      hs'.liveCells + hs'.tokenCells = hs.liveCells := by
  simp only [verifyInPlaceContract, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
  cases hchk : checkProg ss prog with
  | error e => simp only [hchk] at hver; cases hver
  | ok ss1 =>
    simp only [hchk] at hver
    cases hleak : findLeakedToken ss1.toks ss1.tokBound with
    | some t => simp only [hleak] at hver; cases hver
    | none =>
      simp only [hleak] at hver
      cases hver
      rcases fip_prog_sound hwf href hchk with
        ⟨hs', hexecH, _, _, hfa', _, hnl', _, hExact⟩
      rcases execHeap_preserves_ObsEquiv hwf hobs hexecH with ⟨rs', hexecR, hobs'⟩
      have heq := hExact hdf
      rw [hNoTokStart, Nat.add_zero] at heq
      exact ⟨hs', rs', hexecH, hexecR, hobs', hfa', hnl', heq⟩

/-- **Opt-In Non-Interference Theorem**:
    Unannotated functions (`isAnnotated = false`) NEVER fail the `@inPlace` verifier, regardless
    of aliasing, COW fallbacks, or fresh heap allocations. -/
theorem unannotated_never_fails (ss : StaticState) (prog : FipProg) :
    verifyInPlaceContract false ss prog = .ok ss := by
  rfl

/-- **Sequential Composition Theorem**:
    Composing two verified `@inPlace` FIP programs `p₁` and `p₂` preserves observational semantics,
    zero fresh heap allocations, zero COW copies, and zero net heap growth across `p₁ ++ p₂`. -/
theorem fip_composition_sound {ss₀ ss₁ ss₂ : StaticState} {hs₀ : HeapState} {rs₀ : RefState}
    {p₁ p₂ : FipProg}
    (hwf₀ : HeapWF hs₀) (href₀ : StaticRefines ss₀ hs₀) (hobs₀ : ObsEquiv hs₀ rs₀)
    (hv₁ : verifyInPlaceContract true ss₀ p₁ = .ok ss₁)
    (hv₂ : verifyInPlaceContract true ss₁ p₂ = .ok ss₂) :
    ∃ hs₂ rs₂,
      execHeap hs₀ (p₁ ++ p₂) = some hs₂ ∧
      execRef rs₀ (p₁ ++ p₂) = some rs₂ ∧
      ObsEquiv hs₂ rs₂ ∧
      hs₂.freshAllocs = hs₀.freshAllocs ∧
      hs₂.cowCopies = hs₀.cowCopies ∧
      hs₂.nextLoc = hs₀.nextLoc ∧
      hs₂.liveCells + hs₂.tokenCells ≤ hs₀.liveCells + hs₀.tokenCells := by
  rcases fip_inplace_contract_sound hwf₀ href₀ hobs₀ hv₁ with
    ⟨hs₁, rs₁, heH1, heR1, hwf₁, href₁, hobs₁, hfa₁, hcow₁, hnl₁, hle₁, _⟩
  rcases fip_inplace_contract_sound hwf₁ href₁ hobs₁ hv₂ with
    ⟨hs₂, rs₂, heH2, heR2, _, _, hobs₂, hfa₂, hcow₂, hnl₂, hle₂, _⟩
  refine ⟨hs₂, rs₂, ?_, ?_, hobs₂, hfa₂.trans hfa₁, hcow₂.trans hcow₁, hnl₂.trans hnl₁,
    Nat.le_trans hle₂ hle₁⟩
  · rw [execHeap_append, heH1]; exact heH2
  · rw [execRef_append, heR1]; exact heR2

/-! ## Section 9: Executable Positive Witnesses & Negative-Control Counterexamples -/

/-- Helper: initial 1-cell unique state with `var 0 -> loc 0` (`tag = 1, sc = 2, payload = [10, 20], rc = 1`). -/
def initOneCellHeap : HeapState :=
  { heap := mapSet (fun _ => none) 0 (some (.live { tag := 1, sizeClass := 2, payload := [10, 20], rc := 1 }))
    env := mapSet (fun _ => none) 0 (some 0)
    toks := fun _ => none
    varBound := 4
    nextLoc := 1
    liveCells := 1
    tokenCells := 0
    freedCells := 0
    freshAllocs := 0
    reusedAllocs := 0
    cowCopies := 0
    obsLog := [] }

def initOneCellRef : RefState :=
  { env := mapSet (fun _ => none) 0 (some { tag := 1, sizeClass := 2, payload := [10, 20] })
    varBound := 4
    obsLog := [] }

def initOneCellStatic : StaticState :=
  { cards := mapSet (fun _ => none) 0 (some { card := .uniq, sizeClass := 2 })
    toks := fun _ => none
    varBound := 4
    tokBound := 2 }

/-- Positive Witness 1: `dropReset` (`rc == 1`) + `allocReuse` (same `sizeClass = 2`) + `observeField`.
    Passes `@inPlace` contract, performs 0 fresh allocations, 1 reuse, 0 net heap delta, and
    matches pure functional reference execution bit-for-bit. -/
def progFipMapReuse : FipProg :=
  [ .dropReset 0 0
  , .allocReuse 1 0 9 2 [100, 200]
  , .observeField 1 0
  , .observeField 1 1 ]

theorem witness_fip_map_reuse_verified :
    (verifyInPlaceContract true initOneCellStatic progFipMapReuse).isOk = true := by
  rfl

theorem witness_fip_map_reuse_zero_alloc_and_obs_match :
    match execHeap initOneCellHeap progFipMapReuse, execRef initOneCellRef progFipMapReuse with
    | some hs', some rs' =>
      hs'.freshAllocs = 0 ∧
      hs'.reusedAllocs = 1 ∧
      hs'.cowCopies = 0 ∧
      hs'.liveCells = 1 ∧
      hs'.tokenCells = 0 ∧
      hs'.nextLoc = 1 ∧
      obsVal hs' 1 = rs'.env 1 ∧
      hs'.obsLog = rs'.obsLog ∧
      hs'.obsLog = [100, 200]
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive Witness 2: Chain of in-place `updateField` + `retagObj` on unique (`rc == 1`) cell.
    Zero fresh allocations, zero COW copies, 2 in-place reuses, exact functional parity. -/
def progFipUpdateChain : FipProg :=
  [ .updateField 0 0 0 42
  , .retagObj 1 0 7
  , .observeField 1 0
  , .observeField 1 1 ]

theorem witness_fip_update_chain_verified :
    (verifyInPlaceContract true initOneCellStatic progFipUpdateChain).isOk = true :=
  rfl

theorem witness_fip_update_chain_zero_alloc :
    match execHeap initOneCellHeap progFipUpdateChain, execRef initOneCellRef progFipUpdateChain with
    | some hs', some rs' =>
      hs'.freshAllocs = 0 ∧
      hs'.reusedAllocs = 2 ∧
      hs'.cowCopies = 0 ∧
      hs'.liveCells = 1 ∧
      hs'.nextLoc = 1 ∧
      obsVal hs' 1 = rs'.env 1 ∧
      hs'.obsLog = [42, 20]
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Negative-Control Counterexample Theorems (Necessity of `rc == 1` & FIP Contract) -/

/-- Buggy runtime that mutates a heap cell in place WITHOUT checking `rc == 1`. -/
def buggyUncheckedUpdateField (hs : HeapState) (dst src : Var) (idx : Nat) (val : Int) :
    Option HeapState :=
  match hs.env src with
  | some l =>
    match hs.heap l with
    | some (.live c) =>
      let c' : LiveCell := { c with payload := listSet c.payload idx val }
      some { hs with
        heap := mapSet hs.heap l (some (.live c'))
        env  := mapSet (mapSet hs.env src none) dst (some l) }
    | _ => none
  | none => none

/-- **Negative Control 1 (`neg_ctrl_unsafe_reuse_shared_corrupts_alias`)**:
    If a buggy runtime performs in-place mutation when `rc == 2` (omitting the `rc == 1` guard),
    the surviving alias `var 1` silently observes the mutated value `999` instead of `10`,
    **violating observational equivalence** (`obsVal hsBad 1 ≠ rs'.env 1`)!
    This proves the `rc == 1` uniqueness precondition is mathematically necessary for soundness. -/
theorem neg_ctrl_unsafe_reuse_shared_corrupts_alias :
    match stepHeap initOneCellHeap (.dup 1 0), stepRef initOneCellRef (.dup 1 0) with
    | some hsDup, some rsDup =>
      match buggyUncheckedUpdateField hsDup 2 0 0 999,
            stepRef rsDup (.updateField 2 0 0 999) with
      | some hsBad, some rsGood =>
        obsVal hsBad 1 = some { tag := 1, sizeClass := 2, payload := [999, 20] } ∧
        rsGood.env 1 = some { tag := 1, sizeClass := 2, payload := [10, 20] } ∧
        obsVal hsBad 1 ≠ rsGood.env 1
      | _, _ => False
    | _, _ => False :=
  ⟨rfl, rfl, by intro h; cases h⟩

/-- **Negative Control 2 (`neg_ctrl_shared_update_rejected_by_inplace`)**:
    Updating a duplicated (`rc == 2`) variable is rejected fail-closed by `@inPlace` with
    `FipViolation.nonUniqueUpdate 0`, and under safe Perceus runtime triggers a COW copy
    with `freshAllocs = 1` and `cowCopies = 1`. -/
def progSharedUpdate : FipProg :=
  [ .dup 1 0
  , .updateField 2 0 0 99 ]

theorem neg_ctrl_shared_update_rejected_by_inplace :
    verifyInPlaceContract true initOneCellStatic progSharedUpdate =
      .error (.nonUniqueUpdate 0) ∧
    match execHeap initOneCellHeap progSharedUpdate with
    | some hs' => hs'.freshAllocs = 1 ∧ hs'.cowCopies = 1 ∧ hs'.liveCells = 2
    | none => False :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Negative Control 3 (`neg_ctrl_unmatched_alloc_rejected_by_inplace`)**:
    Allocating a fresh heap cell without a reuse token is rejected by `@inPlace` with
    `FipViolation.unmatchedAlloc 1` and increases `freshAllocs` and `liveCells` by 1. -/
def progUnmatchedAlloc : FipProg :=
  [ .allocFresh 1 3 2 [7, 8] ]

theorem neg_ctrl_unmatched_alloc_rejected_by_inplace :
    verifyInPlaceContract true initOneCellStatic progUnmatchedAlloc =
      .error (.unmatchedAlloc 1) ∧
    match execHeap initOneCellHeap progUnmatchedAlloc with
    | some hs' => hs'.freshAllocs = 1 ∧ hs'.liveCells = 2
    | none => False :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Control 4 (`neg_ctrl_size_class_mismatch_rejected`)**:
    Attempting `allocReuse` with a token of `sizeClass = 2` for an allocation requiring
    `sizeClass = 4` is rejected with `FipViolation.sizeClassMismatch 0 2 4`, and at runtime
    falls back to a fresh allocation (`freshAllocs = 1`). -/
def progSizeMismatch : FipProg :=
  [ .dropReset 0 0
  , .allocReuse 1 0 5 4 [1, 2, 3, 4] ]

theorem neg_ctrl_size_class_mismatch_rejected :
    verifyInPlaceContract true initOneCellStatic progSizeMismatch =
      .error (.sizeClassMismatch 0 2 4) ∧
    match execHeap initOneCellHeap progSizeMismatch with
    | some hs' => hs'.freshAllocs = 1 ∧ hs'.reusedAllocs = 0
    | none => False :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Control 5 (`neg_ctrl_leaked_token_rejected`)**:
    Harvesting a unique cell into reuse token `0` without consuming it before exit is
    rejected fail-closed with `FipViolation.unconsumedToken 0`. -/
def progLeakedToken : FipProg :=
  [ .dropReset 0 0 ]

theorem neg_ctrl_leaked_token_rejected :
    verifyInPlaceContract true initOneCellStatic progLeakedToken =
      .error (.unconsumedToken 0) :=
  rfl

end ZedVerify.FipInplaceContractSound
