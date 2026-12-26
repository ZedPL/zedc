/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Borrowed-Parameter Calling Convention & Dup/Drop Elision
  on Read-Only Non-Escaping Arguments
  Repository: ZedPL/zedc
  Module: verify/lean/PerceusBorrowedParamRcElisionSound.lean

  Pure Lean 4 core (`Init` only — zero Mathlib, zero external imports).
  Zero-trust verified under:
    `lean --trust=0 -DwarningAsError=true verify/lean/PerceusBorrowedParamRcElisionSound.lean`
  Zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`,
  zero `implemented_by`, zero warnings.

  Mechanized Architecture:
    Part 1 — Perceus Heap Model, RC Operations, Well-Formedness & Exact Accounting
    Part 2 — Multiset RC-Shift Bisimulation (`HeapShifted`) & Primitive Preservation
    Part 3 — Structured Perceus IR, Operational Semantics & Calling Conventions
    Part 4 — Static Read-Only Non-Escaping Borrow Analysis & Interprocedural Soundness
    Part 5 — Computable Greatest-Fixed-Point (GFP) Borrow Inference & Termination
    Part 6 — Master Soundness Theorem & Exact RC-Op Elision Savings
    Part 7 — Negative-Control Counterexample / Refutation Theorems (5 Refutations)
    Part 8 — Zero-Trust `#print axioms` Verification
-/

namespace ZedVerify.PerceusBorrowedParamRcElisionSound

/-! ## Part 1: Perceus Heap Model, RC Operations, Well-Formedness & Exact Accounting -/

abbrev ObjId    := Nat
abbrev VarId    := Nat
abbrev FnId     := Nat
abbrev FieldIdx := Nat
abbrev Word     := Int

/-- Perceus parameter passing convention. -/
inductive ParamMode where
  | owned
  | borrowed
  deriving DecidableEq, Repr

/-- Observable payload of a heap cell (everything except its reference count). -/
structure CellData where
  tag    : Nat
  fields : List (Option ObjId)
  scalar : Word
  alive  : Bool
  deriving DecidableEq, Repr

/-- A heap-allocated Perceus cell with explicit reference count.
    `rc = 0` (`alive = false`) represents a deallocated cell;
    `rc ≥ 1` (`alive = true`) represents a live cell. -/
structure HeapCell where
  rc     : Nat
  tag    : Nat
  fields : List (Option ObjId)
  scalar : Word
  alive  : Bool
  deriving DecidableEq, Repr

def HeapCell.data (c : HeapCell) : CellData :=
  { tag := c.tag, fields := c.fields, scalar := c.scalar, alive := c.alive }

/-- Well-formedness of a single heap cell: `alive` reflects `rc > 0`. -/
def HeapCell.wf (c : HeapCell) : Prop :=
  c.alive = decide (c.rc > 0)

theorem HeapCell.eq_of_data_rc {c1 c2 : HeapCell}
    (hData : c1.data = c2.data) (hRc : c1.rc = c2.rc) : c1 = c2 := by
  cases c1
  cases c2
  simp [HeapCell.data] at hData
  rcases hData with ⟨h1, h2, h3, h4⟩
  subst hRc; subst h1; subst h2; subst h3; subst h4
  rfl

/-- Functional heap mapping object identifiers to optional heap cells. -/
abbrev Heap := ObjId → Option HeapCell

def Heap.empty : Heap := fun _ => none

def Heap.update (h : Heap) (id : ObjId) (v : Option HeapCell) : Heap :=
  fun x => if x = id then v else h x

def Heap.wf (h : Heap) : Prop :=
  ∀ id c, h id = some c → c.wf

def Heap.live (h : Heap) (id : ObjId) : Prop :=
  ∃ c, h id = some c ∧ c.rc > 0

/-- Exact runtime RC operation counter for quantifying elided dup/drop pairs. -/
structure RcStats where
  dupCount  : Nat
  dropCount : Nat
  deriving DecidableEq, Repr

def RcStats.zero : RcStats := { dupCount := 0, dropCount := 0 }

def RcStats.totalOps (s : RcStats) : Nat := s.dupCount + s.dropCount

def RcStats.incDup (s : RcStats) : RcStats :=
  { s with dupCount := s.dupCount + 1 }

def RcStats.incDrop (s : RcStats) : RcStats :=
  { s with dropCount := s.dropCount + 1 }

/-- Perceus `dup`: increments reference count of a live cell by 1. -/
def dupHeap (h : Heap) (id : ObjId) : Heap :=
  match h id with
  | none => h
  | some c =>
    if c.rc > 0 then
      h.update id (some { c with rc := c.rc + 1, alive := true })
    else
      h

/-- Perceus `drop`: decrements reference count of a live cell by 1,
    deallocating (`alive := false`) when `rc` reaches `0`. -/
def dropHeap (h : Heap) (id : ObjId) : Heap :=
  match h id with
  | none => h
  | some c =>
    match c.rc with
    | 0 => h
    | n + 1 =>
      h.update id (some { c with rc := n, alive := decide (n > 0) })

/-- Read scalar payload of a live heap cell. -/
def readScalar (h : Heap) (id : ObjId) : Option Word :=
  match h id with
  | some c => if c.rc > 0 then some c.scalar else none
  | none => none

/-- Read constructor tag of a live heap cell. -/
def readTag (h : Heap) (id : ObjId) : Option Nat :=
  match h id with
  | some c => if c.rc > 0 then some c.tag else none
  | none => none

/-- Read an interior child pointer field of a live heap cell. -/
def readField (h : Heap) (id : ObjId) (idx : FieldIdx) : Option (Option ObjId) :=
  match h id with
  | some c => if c.rc > 0 then c.fields[idx]? else none
  | none => none

/-- Perceus uniqueness predicate (`rc == 1`), used for in-place reuse / FIP. -/
def isUnique (h : Heap) (id : ObjId) : Option Bool :=
  match h id with
  | some c => if c.rc > 0 then some (decide (c.rc = 1)) else none
  | none => none

/-- In-place scalar mutation on a live heap cell. -/
def writeScalar (h : Heap) (id : ObjId) (w : Word) : Heap :=
  match h id with
  | some c =>
    if c.rc > 0 then h.update id (some { c with scalar := w }) else h
  | none => h

/-- Allocate a fresh heap cell with initial reference count `1`. -/
def allocCell (h : Heap) (freshId : ObjId) (tag : Nat)
    (fields : List (Option ObjId)) (scalar : Word) : Heap :=
  h.update freshId (some { rc := 1, tag := tag, fields := fields, scalar := scalar, alive := true })

theorem Heap.update_eq (h : Heap) (id : ObjId) (v : Option HeapCell) :
    h.update id v id = v := by
  simp [Heap.update]

theorem Heap.update_ne (h : Heap) {id x : ObjId} (v : Option HeapCell) (hne : x ≠ id) :
    h.update id v x = h x := by
  simp [Heap.update, hne]

theorem dupHeap_wf {h : Heap} (hwf : h.wf) (id : ObjId) : (dupHeap h id).wf := by
  intro x c hx
  unfold dupHeap at hx
  cases hId : h id with
  | none =>
    rw [hId] at hx
    exact hwf x c hx
  | some c0 =>
    rw [hId] at hx
    dsimp only at hx
    by_cases hPos : c0.rc > 0
    · simp only [hPos, ↓reduceIte] at hx
      by_cases hEq : x = id
      · subst hEq
        rw [Heap.update_eq] at hx
        cases hx
        simp [HeapCell.wf]
      · rw [Heap.update_ne _ _ hEq] at hx
        exact hwf x c hx
    · simp only [hPos, ↓reduceIte] at hx
      exact hwf x c hx

theorem dropHeap_wf {h : Heap} (hwf : h.wf) (id : ObjId) : (dropHeap h id).wf := by
  intro x c hx
  unfold dropHeap at hx
  cases hId : h id with
  | none =>
    rw [hId] at hx
    exact hwf x c hx
  | some c0 =>
    rw [hId] at hx
    dsimp only at hx
    cases hRc : c0.rc with
    | zero =>
      rw [hRc] at hx
      exact hwf x c hx
    | succ n =>
      rw [hRc] at hx
      dsimp only at hx
      by_cases hEq : x = id
      · subst hEq
        rw [Heap.update_eq] at hx
        cases hx
        simp [HeapCell.wf]
      · rw [Heap.update_ne _ _ hEq] at hx
        exact hwf x c hx

theorem writeScalar_wf {h : Heap} (hwf : h.wf) (id : ObjId) (w : Word) :
    (writeScalar h id w).wf := by
  intro x c hx
  unfold writeScalar at hx
  cases hId : h id with
  | none =>
    rw [hId] at hx
    exact hwf x c hx
  | some c0 =>
    rw [hId] at hx
    dsimp only at hx
    by_cases hPos : c0.rc > 0
    · simp only [hPos, ↓reduceIte] at hx
      by_cases hEq : x = id
      · subst hEq
        rw [Heap.update_eq] at hx
        cases hx
        have hc0 := hwf x c0 hId
        simpa [HeapCell.wf] using hc0
      · rw [Heap.update_ne _ _ hEq] at hx
        exact hwf x c hx
    · simp only [hPos, ↓reduceIte] at hx
      exact hwf x c hx

theorem allocCell_wf {h : Heap} (hwf : h.wf) (freshId : ObjId)
    (tag : Nat) (fields : List (Option ObjId)) (scalar : Word) :
    (allocCell h freshId tag fields scalar).wf := by
  intro x c hx
  unfold allocCell at hx
  by_cases hEq : x = freshId
  · subst hEq
    rw [Heap.update_eq] at hx
    cases hx
    simp [HeapCell.wf]
  · rw [Heap.update_ne _ _ hEq] at hx
    exact hwf x c hx

/-- Canceling a `dup` immediately followed by a `drop` on a live well-formed cell
    is the exact pointwise identity on the heap. -/
theorem dropHeap_dupHeap_live {h : Heap} (hwf : h.wf) {id : ObjId} (hLive : h.live id) :
    ∀ x, dropHeap (dupHeap h id) id x = h x := by
  rcases hLive with ⟨c0, hId, hPos⟩
  intro x
  have hc0wf : c0.alive = true := by
    have := hwf id c0 hId
    simp [HeapCell.wf, hPos] at this
    exact this
  unfold dropHeap dupHeap
  rw [hId]
  simp only [hPos, ↓reduceIte, Heap.update_eq]
  by_cases hEq : x = id
  · subst hEq
    simp only [Heap.update_eq, hId, decide_true]
    congr 1
    cases c0
    simp at hc0wf
    subst hc0wf
    rfl
  · simp [Heap.update, hEq]

/-! ## Part 2: Multiset RC-Shift Bisimulation (`HeapShifted`) & Primitive Preservation -/

/-- Multiset of active borrowed-argument shifts: `δ id` is the number of active
    borrowed-parameter frames currently holding an elided `dup`/`drop` pair on `id`. -/
abbrev ShiftMap := ObjId → Nat

def ShiftMap.zero : ShiftMap := fun _ => 0

def ShiftMap.inc (δ : ShiftMap) (id : ObjId) : ShiftMap :=
  fun x => if x = id then δ x + 1 else δ x

def ShiftMap.dec (δ : ShiftMap) (id : ObjId) : ShiftMap :=
  fun x => if x = id then δ x - 1 else δ x

theorem ShiftMap.dec_inc (δ : ShiftMap) (id : ObjId) :
    ∀ x, (δ.inc id).dec id x = δ x := by
  intro x
  unfold ShiftMap.inc ShiftMap.dec
  by_cases hEq : x = id
  · subst hEq; simp
  · simp [hEq]

/-- Core Perceus borrow bisimulation relation:
    `hOwn` has identical cell allocation, tags, fields, scalars, and liveness as `hBor`,
    both heaps are well-formed, and at every cell `id`, `hOwn`'s refcount exceeds
    `hBor`'s refcount by `δ id`. Whenever `δ id > 0`, the caller keeps `id` live (`cB.rc > 0`). -/
def HeapShifted (δ : ShiftMap) (hBor hOwn : Heap) : Prop :=
  ∀ id,
    match hBor id, hOwn id with
    | none, none => δ id = 0
    | some cB, some cO =>
      cB.wf ∧
      cO.wf ∧
      cB.data = cO.data ∧
      cO.rc = cB.rc + δ id ∧
      (δ id > 0 → cB.rc > 0)
    | _, _ => False

theorem HeapShifted.refl {h : Heap} (hwf : h.wf) : HeapShifted ShiftMap.zero h h := by
  intro id
  cases hId : h id with
  | none => rfl
  | some c =>
    have hc := hwf id c hId
    refine ⟨hc, hc, rfl, ?_, ?_⟩
    · simp [ShiftMap.zero]
    · intro hGt
      simp [ShiftMap.zero] at hGt

theorem HeapShifted.wf_bor {δ : ShiftMap} {hBor hOwn : Heap}
    (hS : HeapShifted δ hBor hOwn) : hBor.wf := by
  intro id c hB
  have h := hS id
  rw [hB] at h
  cases hO : hOwn id with
  | none => simp [hO] at h
  | some cO =>
    rw [hO] at h
    exact h.1

theorem HeapShifted.wf_own {δ : ShiftMap} {hBor hOwn : Heap}
    (hS : HeapShifted δ hBor hOwn) : hOwn.wf := by
  intro id c hO
  have h := hS id
  rw [hO] at h
  cases hB : hBor id with
  | none => simp [hB] at h
  | some cB =>
    rw [hB] at h
    exact h.2.1

/-- When the borrow shift returns to zero, the borrowed and owned heaps are
    pointwise identical (including exact reference counts!). -/
theorem HeapShifted.eq_of_zero {hBor hOwn : Heap}
    (hS : HeapShifted ShiftMap.zero hBor hOwn) :
    ∀ id, hBor id = hOwn id := by
  intro id
  have h := hS id
  cases hB : hBor id <;> cases hO : hOwn id <;> simp [hB, hO] at h
  · rfl
  · rcases h with ⟨_, _, hData, hRc, _⟩
    simp [ShiftMap.zero] at hRc
    exact congrArg some (HeapCell.eq_of_data_rc hData hRc.symm)

theorem HeapShifted.congr_shift {δ1 δ2 : ShiftMap} {hBor hOwn : Heap}
    (hEq : ∀ id, δ1 id = δ2 id) (hS : HeapShifted δ1 hBor hOwn) :
    HeapShifted δ2 hBor hOwn := by
  intro id
  have h := hS id
  rw [← hEq id]
  exact h

/-- Helper: `dupHeap h id x = h x` when `x ≠ id`. -/
theorem dupHeap_ne (h : Heap) {id x : ObjId} (hne : x ≠ id) :
    dupHeap h id x = h x := by
  unfold dupHeap
  cases h id with
  | none => rfl
  | some c =>
    dsimp only
    by_cases hp : c.rc > 0
    · simp only [hp, ↓reduceIte]
      exact Heap.update_ne h _ hne
    · simp only [hp, ↓reduceIte]

/-- Helper: `dropHeap h id x = h x` when `x ≠ id`. -/
theorem dropHeap_ne (h : Heap) {id x : ObjId} (hne : x ≠ id) :
    dropHeap h id x = h x := by
  unfold dropHeap
  cases h id with
  | none => rfl
  | some c =>
    dsimp only
    cases c.rc with
    | zero => rfl
    | succ n => exact Heap.update_ne h _ hne

/-- Helper: `writeScalar h id w x = h x` when `x ≠ id`. -/
theorem writeScalar_ne (h : Heap) {id x : ObjId} (w : Word) (hne : x ≠ id) :
    writeScalar h id w x = h x := by
  unfold writeScalar
  cases h id with
  | none => rfl
  | some c =>
    dsimp only
    by_cases hp : c.rc > 0
    · simp only [hp, ↓reduceIte]
      exact Heap.update_ne h _ hne
    · simp only [hp, ↓reduceIte]

/-- Entering a borrowed parameter on a live argument: the owned convention executes
    `dupHeap hOwn id` while the borrowed convention elides it, incrementing `δ id`. -/
theorem HeapShifted.dup_own_arg {δ : ShiftMap} {hBor hOwn : Heap} {id : ObjId}
    (hS : HeapShifted δ hBor hOwn) (hLive : hBor.live id) :
    HeapShifted (δ.inc id) hBor (dupHeap hOwn id) := by
  rcases hLive with ⟨cB0, hB0, hPosB⟩
  intro x
  by_cases hEq : x = id
  · subst hEq
    have h0 := hS x
    rw [hB0] at h0
    cases hO0 : hOwn x with
    | none => simp [hO0] at h0
    | some cO0 =>
      rw [hO0] at h0
      rcases h0 with ⟨hWfB, _, hData, hRc, _⟩
      have hPosO : cO0.rc > 0 := by omega
      have hAliveB : cB0.alive = true := by
        simp [HeapCell.wf, hPosB] at hWfB
        exact hWfB
      have hDup : dupHeap hOwn x x = some { cO0 with rc := cO0.rc + 1, alive := true } := by
        unfold dupHeap
        rw [hO0]
        simp [hPosO, Heap.update_eq]
      rw [hB0, hDup]
      refine ⟨hWfB, ?_, ?_, ?_, ?_⟩
      · simp [HeapCell.wf]
      · cases cB0; cases cO0
        simp [HeapCell.data] at hData ⊢
        rcases hData with ⟨ht, hf, hs, _⟩
        exact ⟨ht, hf, hs, hAliveB⟩
      · simp [ShiftMap.inc]
        omega
      · intro _
        exact hPosB
  · rw [dupHeap_ne hOwn hEq]
    have hIncNe : δ.inc id x = δ x := by simp [ShiftMap.inc, hEq]
    have h0 := hS x
    rw [hIncNe]
    exact h0

/-- Exiting a borrowed parameter frame: the owned convention executes `dropHeap hOwn id`
    while the borrowed convention elides it, decrementing `δ id`. Because `cB.rc > 0`,
    `cO.rc = cB.rc + δ id ≥ 2`, so `dropHeap` never deallocates the cell! -/
theorem HeapShifted.drop_own_arg {δ : ShiftMap} {hBor hOwn : Heap} {id : ObjId}
    (hS : HeapShifted δ hBor hOwn) (hPosδ : δ id > 0) :
    HeapShifted (δ.dec id) hBor (dropHeap hOwn id) := by
  intro x
  by_cases hEq : x = id
  · subst hEq
    have h0 := hS x
    cases hB0 : hBor x with
    | none =>
      cases hO0 : hOwn x <;> simp [hB0, hO0] at h0
      omega
    | some cB0 =>
      rw [hB0] at h0
      cases hO0 : hOwn x with
      | none => simp [hO0] at h0
      | some cO0 =>
        rw [hO0] at h0
        rcases h0 with ⟨hWfB, _, hData, hRc, hLiveB⟩
        have hPosB : cB0.rc > 0 := hLiveB hPosδ
        have hAliveB : cB0.alive = true := by
          simp [HeapCell.wf, hPosB] at hWfB
          exact hWfB
        have hOge2 : cO0.rc ≥ 2 := by omega
        cases hOrc : cO0.rc with
        | zero => omega
        | succ n =>
          have hnPos : n > 0 := by omega
          have hDrop : dropHeap hOwn x x =
              some { cO0 with rc := n, alive := decide (n > 0) } := by
            unfold dropHeap
            rw [hO0]
            dsimp only
            rw [hOrc]
            simp [Heap.update_eq]
          rw [hDrop]
          refine ⟨hWfB, ?_, ?_, ?_, ?_⟩
          · simp [HeapCell.wf]
          · cases cB0; cases cO0
            simp [HeapCell.data] at hData ⊢
            rcases hData with ⟨ht, hf, hs, _⟩
            exact ⟨ht, hf, hs, by simpa [hnPos] using hAliveB⟩
          · simp [ShiftMap.dec]
            omega
          · intro _
            exact hPosB
  · rw [dropHeap_ne hOwn hEq]
    have hDecNe : δ.dec id x = δ x := by simp [ShiftMap.dec, hEq]
    have h0 := hS x
    rw [hDecNe]
    exact h0

/-- Executing `dupHeap` on BOTH heaps preserves `HeapShifted δ` for ANY `id`
    (whether borrowed or owned). -/
theorem HeapShifted.dup_both {δ : ShiftMap} {hBor hOwn : Heap} (id : ObjId)
    (hS : HeapShifted δ hBor hOwn) :
    HeapShifted δ (dupHeap hBor id) (dupHeap hOwn id) := by
  intro x
  by_cases hEq : x = id
  · subst hEq
    have h0 := hS x
    cases hB0 : hBor x with
    | none =>
      cases hO0 : hOwn x with
      | none =>
        rw [hB0, hO0] at h0
        unfold dupHeap
        simp [hB0, hO0, h0]
      | some _ => simp [hB0, hO0] at h0
    | some cB0 =>
      cases hO0 : hOwn x with
      | none => simp [hB0, hO0] at h0
      | some cO0 =>
        rw [hB0, hO0] at h0
        rcases h0 with ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
        by_cases hPosB : cB0.rc > 0
        · have hPosO : cO0.rc > 0 := by omega
          have hDupB : dupHeap hBor x x = some { cB0 with rc := cB0.rc + 1, alive := true } := by
            unfold dupHeap; rw [hB0]; simp [hPosB, Heap.update_eq]
          have hDupO : dupHeap hOwn x x = some { cO0 with rc := cO0.rc + 1, alive := true } := by
            unfold dupHeap; rw [hO0]; simp [hPosO, Heap.update_eq]
          rw [hDupB, hDupO]
          refine ⟨by simp [HeapCell.wf], by simp [HeapCell.wf], ?_, ?_, ?_⟩
          · cases cB0; cases cO0
            simp [HeapCell.data] at hData ⊢
            exact ⟨hData.1, hData.2.1, hData.2.2.1⟩
          · dsimp only; omega
          · intro _; dsimp only; omega
        · have hδ0 : δ x = 0 := by
            by_cases hGt : δ x > 0
            · exact absurd (hLiveB hGt) hPosB
            · omega
          have hNotPosO : ¬ (cO0.rc > 0) := by omega
          have hDupB : dupHeap hBor x x = some cB0 := by
            unfold dupHeap; rw [hB0]; simp [hPosB, hB0]
          have hDupO : dupHeap hOwn x x = some cO0 := by
            unfold dupHeap; rw [hO0]; simp [hNotPosO, hO0]
          rw [hDupB, hDupO]
          exact ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
  · rw [dupHeap_ne hBor hEq, dupHeap_ne hOwn hEq]
    exact hS x

/-- Executing `dropHeap` on BOTH heaps preserves `HeapShifted δ` for any unshifted
    object (`δ id = 0`). -/
theorem HeapShifted.drop_both_unshifted {δ : ShiftMap} {hBor hOwn : Heap} {id : ObjId}
    (hS : HeapShifted δ hBor hOwn) (hδ0 : δ id = 0) :
    HeapShifted δ (dropHeap hBor id) (dropHeap hOwn id) := by
  intro x
  by_cases hEq : x = id
  · subst hEq
    have h0 := hS x
    cases hB0 : hBor x with
    | none =>
      cases hO0 : hOwn x with
      | none =>
        unfold dropHeap
        simp [hB0, hO0, hδ0]
      | some _ => simp [hB0, hO0] at h0
    | some cB0 =>
      cases hO0 : hOwn x with
      | none => simp [hB0, hO0] at h0
      | some cO0 =>
        rw [hB0, hO0] at h0
        rcases h0 with ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
        have hRcEq : cO0.rc = cB0.rc := by omega
        cases hBrc : cB0.rc with
        | zero =>
          have hOrc : cO0.rc = 0 := by omega
          have hDropB : dropHeap hBor x x = some cB0 := by
            unfold dropHeap; rw [hB0]; dsimp only; rw [hBrc]; exact hB0
          have hDropO : dropHeap hOwn x x = some cO0 := by
            unfold dropHeap; rw [hO0]; dsimp only; rw [hOrc]; exact hO0
          rw [hDropB, hDropO]
          exact ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
        | succ n =>
          have hOrc : cO0.rc = n + 1 := by omega
          have hDropB : dropHeap hBor x x =
              some { cB0 with rc := n, alive := decide (n > 0) } := by
            unfold dropHeap; rw [hB0]; dsimp only; rw [hBrc]; simp [Heap.update_eq]
          have hDropO : dropHeap hOwn x x =
              some { cO0 with rc := n, alive := decide (n > 0) } := by
            unfold dropHeap; rw [hO0]; dsimp only; rw [hOrc]; simp [Heap.update_eq]
          rw [hDropB, hDropO]
          refine ⟨by simp [HeapCell.wf], by simp [HeapCell.wf], ?_, ?_, ?_⟩
          · cases cB0; cases cO0
            simp [HeapCell.data] at hData ⊢
            exact ⟨hData.1, hData.2.1, hData.2.2.1⟩
          · dsimp only; omega
          · intro hGt; omega
  · rw [dropHeap_ne hBor hEq, dropHeap_ne hOwn hEq]
    exact hS x

/-- Scalar reads are completely invariant under `HeapShifted δ` (for both borrowed and owned cells). -/
theorem HeapShifted.readScalar_eq {δ : ShiftMap} {hBor hOwn : Heap} (id : ObjId)
    (hS : HeapShifted δ hBor hOwn) :
    readScalar hBor id = readScalar hOwn id := by
  have h := hS id
  unfold readScalar
  cases hB : hBor id with
  | none =>
    cases hO : hOwn id with
    | none => rfl
    | some _ => simp [hB, hO] at h
  | some cB =>
    cases hO : hOwn id with
    | none => simp [hB, hO] at h
    | some cO =>
      rw [hB, hO] at h
      rcases h with ⟨_, _, hData, hRc, hLiveB⟩
      have hScalar : cB.scalar = cO.scalar := by
        cases cB; cases cO; simp [HeapCell.data] at hData; exact hData.2.2.1
      by_cases hPosB : cB.rc > 0
      · have hPosO : cO.rc > 0 := by omega
        simp [hPosB, hPosO, hScalar]
      · have hδ0 : δ id = 0 := by
          by_cases hGt : δ id > 0
          · exact absurd (hLiveB hGt) hPosB
          · omega
        have hNotPosO : ¬ (cO.rc > 0) := by omega
        simp [hPosB, hNotPosO]

/-- Tag reads are completely invariant under `HeapShifted δ`. -/
theorem HeapShifted.readTag_eq {δ : ShiftMap} {hBor hOwn : Heap} (id : ObjId)
    (hS : HeapShifted δ hBor hOwn) :
    readTag hBor id = readTag hOwn id := by
  have h := hS id
  unfold readTag
  cases hB : hBor id with
  | none =>
    cases hO : hOwn id with
    | none => rfl
    | some _ => simp [hB, hO] at h
  | some cB =>
    cases hO : hOwn id with
    | none => simp [hB, hO] at h
    | some cO =>
      rw [hB, hO] at h
      rcases h with ⟨_, _, hData, hRc, hLiveB⟩
      have hTag : cB.tag = cO.tag := by
        cases cB; cases cO; simp [HeapCell.data] at hData; exact hData.1
      by_cases hPosB : cB.rc > 0
      · have hPosO : cO.rc > 0 := by omega
        simp [hPosB, hPosO, hTag]
      · have hδ0 : δ id = 0 := by
          by_cases hGt : δ id > 0
          · exact absurd (hLiveB hGt) hPosB
          · omega
        have hNotPosO : ¬ (cO.rc > 0) := by omega
        simp [hPosB, hNotPosO]

/-- Field pointer reads are completely invariant under `HeapShifted δ`. -/
theorem HeapShifted.readField_eq {δ : ShiftMap} {hBor hOwn : Heap} (id : ObjId) (idx : FieldIdx)
    (hS : HeapShifted δ hBor hOwn) :
    readField hBor id idx = readField hOwn id idx := by
  have h := hS id
  unfold readField
  cases hB : hBor id with
  | none =>
    cases hO : hOwn id with
    | none => rfl
    | some _ => simp [hB, hO] at h
  | some cB =>
    cases hO : hOwn id with
    | none => simp [hB, hO] at h
    | some cO =>
      rw [hB, hO] at h
      rcases h with ⟨_, _, hData, hRc, hLiveB⟩
      have hFields : cB.fields = cO.fields := by
        cases cB; cases cO; simp [HeapCell.data] at hData; exact hData.2.1
      by_cases hPosB : cB.rc > 0
      · have hPosO : cO.rc > 0 := by omega
        simp [hPosB, hPosO, hFields]
      · have hδ0 : δ id = 0 := by
          by_cases hGt : δ id > 0
          · exact absurd (hLiveB hGt) hPosB
          · omega
        have hNotPosO : ¬ (cO.rc > 0) := by omega
        simp [hPosB, hNotPosO]

/-- Uniqueness test `isUnique` (`rc == 1`) is invariant under `HeapShifted δ`
    ONLY when `δ id = 0` (i.e. `id` is NOT currently borrowed). -/
theorem HeapShifted.isUnique_unshifted {δ : ShiftMap} {hBor hOwn : Heap} {id : ObjId}
    (hS : HeapShifted δ hBor hOwn) (hδ0 : δ id = 0) :
    isUnique hBor id = isUnique hOwn id := by
  have h := hS id
  unfold isUnique
  cases hB : hBor id with
  | none =>
    cases hO : hOwn id with
    | none => rfl
    | some _ => simp [hB, hO] at h
  | some cB =>
    cases hO : hOwn id with
    | none => simp [hB, hO] at h
    | some cO =>
      rw [hB, hO] at h
      rcases h with ⟨_, _, _, hRc, _⟩
      have hRcEq : cO.rc = cB.rc := by omega
      simp [hRcEq]

/-- In-place scalar mutation on an unshifted cell preserves `HeapShifted δ`. -/
theorem HeapShifted.writeScalar_unshifted {δ : ShiftMap} {hBor hOwn : Heap} {id : ObjId}
    (w : Word) (hS : HeapShifted δ hBor hOwn) (hδ0 : δ id = 0) :
    HeapShifted δ (writeScalar hBor id w) (writeScalar hOwn id w) := by
  intro x
  by_cases hEq : x = id
  · subst hEq
    have h0 := hS x
    cases hB0 : hBor x with
    | none =>
      cases hO0 : hOwn x with
      | none =>
        unfold writeScalar; simp [hB0, hO0, hδ0]
      | some _ => simp [hB0, hO0] at h0
    | some cB0 =>
      cases hO0 : hOwn x with
      | none => simp [hB0, hO0] at h0
      | some cO0 =>
        rw [hB0, hO0] at h0
        rcases h0 with ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
        have hRcEq : cO0.rc = cB0.rc := by omega
        by_cases hPos : cB0.rc > 0
        · have hPosO : cO0.rc > 0 := by omega
          have hWB : writeScalar hBor x w x = some { cB0 with scalar := w } := by
            unfold writeScalar; rw [hB0]; simp [hPos, Heap.update_eq]
          have hWO : writeScalar hOwn x w x = some { cO0 with scalar := w } := by
            unfold writeScalar; rw [hO0]; simp [hPosO, Heap.update_eq]
          rw [hWB, hWO]
          refine ⟨by simpa [HeapCell.wf] using hWfB, by simpa [HeapCell.wf] using hWfO, ?_, ?_, ?_⟩
          · cases cB0; cases cO0
            simp [HeapCell.data] at hData ⊢
            exact ⟨hData.1, hData.2.1, hData.2.2.2⟩
          · dsimp only; omega
          · intro hGt; omega
        · have hNotPosO : ¬ (cO0.rc > 0) := by omega
          have hWB : writeScalar hBor x w x = some cB0 := by
            unfold writeScalar; rw [hB0]; simp [hPos, hB0]
          have hWO : writeScalar hOwn x w x = some cO0 := by
            unfold writeScalar; rw [hO0]; simp [hNotPosO, hO0]
          rw [hWB, hWO]
          exact ⟨hWfB, hWfO, hData, hRc, hLiveB⟩
  · rw [writeScalar_ne hBor w hEq, writeScalar_ne hOwn w hEq]
    exact hS x

/-- Fresh heap allocation at an unoccupied slot (`hBor freshId = none`) preserves `HeapShifted δ`. -/
theorem HeapShifted.alloc_fresh {δ : ShiftMap} {hBor hOwn : Heap} {freshId : ObjId}
    (tag : Nat) (fields : List (Option ObjId)) (scalar : Word)
    (hS : HeapShifted δ hBor hOwn) (hFresh : hBor freshId = none) :
    HeapShifted δ (allocCell hBor freshId tag fields scalar)
                  (allocCell hOwn freshId tag fields scalar) := by
  have hδFresh : δ freshId = 0 := by
    have h := hS freshId
    rw [hFresh] at h
    cases hO : hOwn freshId <;> simp [hO] at h
    exact h
  intro x
  by_cases hEq : x = freshId
  · subst hEq
    unfold allocCell
    simp only [Heap.update_eq]
    refine ⟨by simp [HeapCell.wf], by simp [HeapCell.wf], trivial, ?_, ?_⟩
    · simp [hδFresh]
    · intro _; omega
  · unfold allocCell
    simp only [Heap.update_ne _ _ hEq]
    exact hS x

/-! ## Part 3: Structured Perceus IR, Operational Semantics & Calling Conventions -/

inductive Val where
  | scalar (w : Word)
  | ptr (id : ObjId)
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  | eq
  deriving DecidableEq, Repr

def evalBinOp (op : BinOp) (a b : Word) : Word :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .eq  => if a = b then 1 else 0

/-- Structured Perceus IR statements covering scalar ops, heap reads, allocations,
    explicit RC ops, uniqueness checks (FIP), in-place mutation, branches, and calls. -/
inductive Stmt where
  | letConst      (dst : VarId) (w : Word)
  | letCopy       (dst : VarId) (src : VarId)
  | letReadScalar (dst : VarId) (obj : VarId)
  | letReadTag    (dst : VarId) (obj : VarId)
  | letReadField  (dst : VarId) (obj : VarId) (idx : FieldIdx)
  | letBinOp      (dst : VarId) (op : BinOp) (lhs rhs : VarId)
  | letAlloc      (dst : VarId) (tag : Nat) (fieldVars : List VarId) (scalarVar : VarId)
  | rcDup         (v : VarId)
  | rcDrop        (v : VarId)
  | letIsUnique   (dst : VarId) (obj : VarId)
  | mutateScalar  (obj : VarId) (valVar : VarId)
  | ite           (cond : VarId) (tBranch fBranch : List Stmt)
  | call          (dst : VarId) (callee : FnId) (args : List VarId)
  deriving Repr

structure FnDef where
  params : List VarId
  body   : List Stmt
  retVar : VarId
  deriving Repr

abbrev Program := FnId → Option FnDef
abbrev ModeMap := FnId → List ParamMode

/-- All-owned baseline calling convention: every parameter is passed `.owned`. -/
def allOwnedModes (prog : Program) : ModeMap :=
  fun f =>
    match prog f with
    | none => []
    | some fn => List.replicate fn.params.length ParamMode.owned

abbrev Env := VarId → Option Val

def Env.empty : Env := fun _ => none

def Env.set (env : Env) (v : VarId) (val : Val) : Env :=
  fun x => if x = v then some val else env x

def bindParams : List VarId → List Val → Env
  | [], _ => Env.empty
  | _, [] => Env.empty
  | p :: ps, v :: vs => (bindParams ps vs).set p v

structure ExecState where
  heap      : Heap
  env       : Env
  nextFresh : ObjId
  stats     : RcStats

inductive EvalResult (α : Type) where
  | ok (val : α)
  | err
  | outOfFuel
  deriving DecidableEq, Repr

/-- Lookup a list of variable arguments in the environment. -/
def evalArgs (env : Env) : List VarId → Option (List Val)
  | [] => some []
  | v :: vs =>
    match env v, evalArgs env vs with
    | some val, some rest => some (val :: rest)
    | _, _ => none

/-- Extract optional pointer fields for `letAlloc`. -/
def evalFieldVars (env : Env) : List VarId → Option (List (Option ObjId))
  | [] => some []
  | v :: vs =>
    match env v, evalFieldVars env vs with
    | some (.ptr id), some rest => some (some id :: rest)
    | some (.scalar _), some rest => some (none :: rest)
    | _, _ => none

/-- Caller-side entry RC: `dup` every `.owned` pointer argument; elide `.borrowed`. -/
def applyEntryDups : List Val → List ParamMode → Heap → RcStats → Heap × RcStats
  | [], _, h, s => (h, s)
  | .ptr id :: vs, .owned :: ms, h, s =>
    applyEntryDups vs ms (dupHeap h id) s.incDup
  | .ptr _ :: vs, .borrowed :: ms, h, s =>
    applyEntryDups vs ms h s
  | .scalar _ :: vs, _ :: ms, h, s =>
    applyEntryDups vs ms h s
  | .ptr id :: vs, [], h, s =>
    applyEntryDups vs [] (dupHeap h id) s.incDup
  | .scalar _ :: vs, [], h, s =>
    applyEntryDups vs [] h s

/-- Callee-side exit RC: `drop` every `.owned` pointer argument; elide `.borrowed`. -/
def applyExitDrops : List Val → List ParamMode → Heap → RcStats → Heap × RcStats
  | [], _, h, s => (h, s)
  | .ptr id :: vs, .owned :: ms, h, s =>
    applyExitDrops vs ms (dropHeap h id) s.incDrop
  | .ptr _ :: vs, .borrowed :: ms, h, s =>
    applyExitDrops vs ms h s
  | .scalar _ :: vs, _ :: ms, h, s =>
    applyExitDrops vs ms h s
  | .ptr id :: vs, [], h, s =>
    applyExitDrops vs [] (dropHeap h id) s.incDrop
  | .scalar _ :: vs, [], h, s =>
    applyExitDrops vs [] h s

/-- Count how many pointer arguments have mode `.borrowed` (i.e. elided dup/drop pairs). -/
def countBorrowedPtrs : List Val → List ParamMode → Nat
  | [], _ => 0
  | .ptr _ :: vs, .borrowed :: ms => 1 + countBorrowedPtrs vs ms
  | _ :: vs, _ :: ms => countBorrowedPtrs vs ms
  | _ :: vs, [] => countBorrowedPtrs vs []

/-- Compute the shift map increment induced by a call's borrowed pointer arguments. -/
def addBorrowedShifts (δ : ShiftMap) : List Val → List ParamMode → ShiftMap
  | [], _ => δ
  | .ptr id :: vs, .borrowed :: ms => addBorrowedShifts (δ.inc id) vs ms
  | _ :: vs, _ :: ms => addBorrowedShifts δ vs ms
  | _ :: _, [] => δ

/-- Remove the shift map increment induced by a call's borrowed pointer arguments. -/
def subBorrowedShifts (δ : ShiftMap) : List Val → List ParamMode → ShiftMap
  | [], _ => δ
  | .ptr id :: vs, .borrowed :: ms => subBorrowedShifts (δ.dec id) vs ms
  | _ :: vs, _ :: ms => subBorrowedShifts δ vs ms
  | _ :: _, [] => δ

/- Fuel-indexed big-step operational semantics for Perceus IR under calling convention `modes`. -/
mutual
  def evalStmt (prog : Program) (modes : ModeMap) :
      Nat → ExecState → Stmt → EvalResult ExecState
    | 0, _, _ => .outOfFuel
    | fuel + 1, st, stmt =>
      match stmt with
      | .letConst dst w =>
        .ok { st with env := st.env.set dst (.scalar w) }
      | .letCopy dst src =>
        match st.env src with
        | some v => .ok { st with env := st.env.set dst v }
        | none => .err
      | .letReadScalar dst obj =>
        match st.env obj with
        | some (.ptr id) =>
          match readScalar st.heap id with
          | some w => .ok { st with env := st.env.set dst (.scalar w) }
          | none => .err
        | _ => .err
      | .letReadTag dst obj =>
        match st.env obj with
        | some (.ptr id) =>
          match readTag st.heap id with
          | some t => .ok { st with env := st.env.set dst (.scalar (Int.ofNat t)) }
          | none => .err
        | _ => .err
      | .letReadField dst obj idx =>
        match st.env obj with
        | some (.ptr id) =>
          match readField st.heap id idx with
          | some (some childId) => .ok { st with env := st.env.set dst (.ptr childId) }
          | some none => .ok { st with env := st.env.set dst (.scalar 0) }
          | none => .err
        | _ => .err
      | .letBinOp dst op lhs rhs =>
        match st.env lhs, st.env rhs with
        | some (.scalar a), some (.scalar b) =>
          .ok { st with env := st.env.set dst (.scalar (evalBinOp op a b)) }
        | _, _ => .err
      | .letAlloc dst tag fieldVars scalarVar =>
        match evalFieldVars st.env fieldVars, st.env scalarVar with
        | some flds, some (.scalar w) =>
          let freshId := st.nextFresh
          let h' := allocCell st.heap freshId tag flds w
          .ok { st with
                heap := h'
                env := st.env.set dst (.ptr freshId)
                nextFresh := freshId + 1 }
        | _, _ => .err
      | .rcDup v =>
        match st.env v with
        | some (.ptr id) =>
          .ok { st with
                heap := dupHeap st.heap id
                stats := st.stats.incDup }
        | some (.scalar _) => .ok st
        | none => .err
      | .rcDrop v =>
        match st.env v with
        | some (.ptr id) =>
          .ok { st with
                heap := dropHeap st.heap id
                stats := st.stats.incDrop }
        | some (.scalar _) => .ok st
        | none => .err
      | .letIsUnique dst obj =>
        match st.env obj with
        | some (.ptr id) =>
          match isUnique st.heap id with
          | some b => .ok { st with env := st.env.set dst (.scalar (if b then 1 else 0)) }
          | none => .err
        | _ => .err
      | .mutateScalar obj valVar =>
        match st.env obj, st.env valVar with
        | some (.ptr id), some (.scalar w) =>
          .ok { st with heap := writeScalar st.heap id w }
        | _, _ => .err
      | .ite cond tBranch fBranch =>
        match st.env cond with
        | some (.scalar w) =>
          if w ≠ 0 then
            evalStmts prog modes fuel st tBranch
          else
            evalStmts prog modes fuel st fBranch
        | _ => .err
      | .call dst callee argVars =>
        match evalArgs st.env argVars with
        | none => .err
        | some argVals =>
          match evalCall prog modes fuel st.heap st.nextFresh st.stats callee argVals with
          | .ok (retVal, h', nf', stats') =>
            .ok { heap := h'
                  env := st.env.set dst retVal
                  nextFresh := nf'
                  stats := stats' }
          | .err => .err
          | .outOfFuel => .outOfFuel

  def evalStmts (prog : Program) (modes : ModeMap) :
      Nat → ExecState → List Stmt → EvalResult ExecState
    | _, st, [] => .ok st
    | 0, _, _ :: _ => .outOfFuel
    | fuel + 1, st, s :: ss =>
      match evalStmt prog modes fuel st s with
      | .ok st' => evalStmts prog modes fuel st' ss
      | .err => .err
      | .outOfFuel => .outOfFuel

  def evalCall (prog : Program) (modes : ModeMap) :
      Nat → Heap → ObjId → RcStats → FnId → List Val →
      EvalResult (Val × Heap × ObjId × RcStats)
    | 0, _, _, _, _, _ => .outOfFuel
    | fuel + 1, h, nextFresh, stats, fnId, argVals =>
      match prog fnId with
      | none => .err
      | some fn =>
        if argVals.length = fn.params.length then
          let mList := modes fnId
          let (hEntry, statsEntry) := applyEntryDups argVals mList h stats
          let calleeEnv := bindParams fn.params argVals
          let initSt : ExecState := {
            heap := hEntry
            env := calleeEnv
            nextFresh := nextFresh
            stats := statsEntry
          }
          match evalStmts prog modes fuel initSt fn.body with
          | .ok stExit =>
            match stExit.env fn.retVar with
            | none => .err
            | some retVal =>
              let (hExit, statsExit) := applyExitDrops argVals mList stExit.heap stExit.stats
              .ok (retVal, hExit, stExit.nextFresh, statsExit)
          | .err => .err
          | .outOfFuel => .outOfFuel
        else
          .err
end

/-! ## Part 4: Static Read-Only Non-Escaping Borrow Analysis & Interprocedural Soundness -/

/-- Abstract borrow environment: `B v = true` means variable `v` may hold a borrowed
    (or derived-borrowed) reference whose `dup`/`drop` was elided. -/
abbrev BorrowEnv := VarId → Bool

def BorrowEnv.empty : BorrowEnv := fun _ => false

def BorrowEnv.set (B : BorrowEnv) (v : VarId) (b : Bool) : BorrowEnv :=
  fun x => if x = v then b else B x

def BorrowEnv.join (B1 B2 : BorrowEnv) : BorrowEnv :=
  fun x => B1 x || B2 x

def initBorrowEnv : List VarId → List ParamMode → BorrowEnv
  | [], _ => BorrowEnv.empty
  | _, [] => BorrowEnv.empty
  | p :: ps, m :: ms =>
    (initBorrowEnv ps ms).set p (decide (m = .borrowed))

/-- Check that no borrowed variable appears in a list of variables (used for `letAlloc` fields). -/
def noBorrowedIn (B : BorrowEnv) : List VarId → Bool
  | [] => true
  | v :: vs => !(B v) && noBorrowedIn B vs

/-- Check that every borrowed argument passed to a callee matches a `.borrowed` parameter mode. -/
def argsRespectCalleeModes (B : BorrowEnv) : List VarId → List ParamMode → Bool
  | [], [] => true
  | a :: as, m :: ms =>
    (if B a then decide (m = .borrowed) else true) && argsRespectCalleeModes B as ms
  | _, _ => false

/- Abstract transfer & safety check for a single statement under `modes`.
   Returns `some B'` if borrow-safe, or `none` if a borrowed variable violates
   read-only, non-escaping, non-dropping, or uniqueness-sensitivity constraints. -/
mutual
  def checkStmt (modes : ModeMap) (B : BorrowEnv) : Stmt → Option BorrowEnv
    | .letConst dst _ => some (B.set dst false)
    | .letCopy dst src => some (B.set dst (B src))
    | .letReadScalar dst _ => some (B.set dst false)
    | .letReadTag dst _ => some (B.set dst false)
    | .letReadField dst _ _ =>
      some (B.set dst true)
    | .letBinOp dst _ _ _ => some (B.set dst false)
    | .letAlloc dst _ fieldVars _ =>
      if noBorrowedIn B fieldVars then
        some (B.set dst false)
      else
        none
    | .rcDup _ => some B
    | .rcDrop v =>
      if B v then none else some B
    | .letIsUnique dst obj =>
      if B obj then none else some (B.set dst false)
    | .mutateScalar obj _ =>
      if B obj then none else some B
    | .ite _ tBranch fBranch =>
      match checkStmts modes B tBranch, checkStmts modes B fBranch with
      | some Bt, some Bf => some (BorrowEnv.join Bt Bf)
      | _, _ => none
    | .call dst callee argVars =>
      if argsRespectCalleeModes B argVars (modes callee) then
        some (B.set dst false)
      else
        none

  def checkStmts (modes : ModeMap) (B : BorrowEnv) : List Stmt → Option BorrowEnv
    | [] => some B
    | s :: ss =>
      match checkStmt modes B s with
      | some B' => checkStmts modes B' ss
      | none => none
end

/-- A function definition `fn` is borrow-safe under `modes` iff:
    1. Its parameter mode list matches `fn.params.length`
    2. Its body passes `checkStmts` starting from `initBorrowEnv fn.params (modes fnId)`
    3. Its return variable `fn.retVar` is NOT borrowed (`B_exit fn.retVar = false`, non-escaping). -/
def fnBorrowSafe (modes : ModeMap) (fnId : FnId) (fn : FnDef) : Bool :=
  let mList := modes fnId
  if mList.length = fn.params.length then
    match checkStmts modes (initBorrowEnv fn.params mList) fn.body with
    | some Bexit => !(Bexit fn.retVar)
    | none => false
  else
    false

/-- Whole-program interprocedural borrow-safety predicate. -/
def ProgramBorrowSafe (prog : Program) (modes : ModeMap) : Prop :=
  ∀ fnId fn, prog fnId = some fn → fnBorrowSafe modes fnId fn = true

/-! ### Key Invariants for the Interprocedural Shift Bisimulation -/

/-- Every pointer variable in `env` whose target has positive borrow shift `δ id > 0`
    must be marked borrowed in `B`. -/
def EnvShiftCompat (δ : ShiftMap) (env : Env) (B : BorrowEnv) : Prop :=
  ∀ v id, env v = some (.ptr id) → δ id > 0 → B v = true

/-- Allocator freshness invariant: all IDs `≥ nextFresh` are unallocated and unshifted. -/
def FreshDisjoint (δ : ShiftMap) (h : Heap) (nextFresh : ObjId) : Prop :=
  ∀ id, id ≥ nextFresh → h id = none ∧ δ id = 0

/-- All borrowed pointer arguments in a call are live in the borrowed heap. -/
def BorrowedArgsLive (h : Heap) : List Val → List ParamMode → Prop
  | [], _ => True
  | .ptr id :: vs, .borrowed :: ms => h.live id ∧ BorrowedArgsLive h vs ms
  | _ :: vs, _ :: ms => BorrowedArgsLive h vs ms
  | _ :: vs, [] => BorrowedArgsLive h vs []

/-- Non-aliasing precondition between borrowed and owned pointer arguments of a call:
    no `.owned` pointer argument may alias a `.borrowed` pointer argument of the same call.
    (Two `.borrowed` arguments MAY alias each other — e.g. `f(x, x)` is fully supported!) -/
def BorrowOwnedDisjoint (args : List Val) (modes : List ParamMode) : Prop :=
  ∀ (i j : Nat) (id : ObjId),
    args[i]? = some (.ptr id) →
    modes[i]? = some .borrowed →
    args[j]? = some (.ptr id) →
    modes[j]? ≠ some .owned

/-- Runtime call-site precondition on every call executed during evaluation:
    every `.borrowed` pointer argument is live, and does not alias an `.owned` argument. -/
def CallPrecond (h : Heap) (args : List Val) (modes : List ParamMode) : Prop :=
  BorrowedArgsLive h args modes ∧ BorrowOwnedDisjoint args modes

/-- Helper: every pointer in `h` that is live stays live under `dupHeap`. -/
theorem live_dupHeap {h : Heap} {id x : ObjId} (hLive : h.live x) :
    (dupHeap h id).live x := by
  rcases hLive with ⟨c, hx, hPos⟩
  unfold dupHeap
  cases hId : h id with
  | none => exact ⟨c, hx, hPos⟩
  | some c0 =>
    dsimp only
    by_cases hp : c0.rc > 0
    · simp only [hp, ↓reduceIte]
      by_cases hEq : x = id
      · subst hEq
        refine ⟨{ c0 with rc := c0.rc + 1, alive := true }, Heap.update_eq _ _ _, by (try dsimp only); omega⟩
      · exact ⟨c, by rw [Heap.update_ne _ _ hEq]; exact hx, hPos⟩
    · simp only [hp, ↓reduceIte]
      exact ⟨c, hx, hPos⟩

/-- Helper: `BorrowedArgsLive` is preserved by `dupHeap`. -/
theorem borrowedArgsLive_dupHeap {h : Heap} {id : ObjId} {vs : List Val} {ms : List ParamMode}
    (hL : BorrowedArgsLive h vs ms) :
    BorrowedArgsLive (dupHeap h id) vs ms := by
  induction vs generalizing ms with
  | nil => trivial
  | cons v vs ih =>
    cases ms with
    | nil =>
      cases v <;> exact ih hL
    | cons m ms =>
      cases v with
      | scalar _ => exact ih hL
      | ptr p =>
        cases m with
        | owned => exact ih hL
        | borrowed => exact ⟨live_dupHeap hL.1, ih hL.2⟩

/-- Helper: `applyEntryDups` under `modes` vs `allOwned` establishes `HeapShifted`
    with `addBorrowedShifts δ argVals mList` and exact `dupCount` delta `countBorrowedPtrs`. -/
theorem applyEntryDups_shift {δ : ShiftMap} {hBor hOwn : Heap}
    {sBor sOwn : RcStats} {argVals : List Val} {mList : List ParamMode}
    (hLen : mList.length = argVals.length)
    (hS : HeapShifted δ hBor hOwn)
    (hLive : BorrowedArgsLive hBor argVals mList) :
    let (hB', sB') := applyEntryDups argVals mList hBor sBor
    let (hO', sO') := applyEntryDups argVals (List.replicate argVals.length ParamMode.owned) hOwn sOwn
    HeapShifted (addBorrowedShifts δ argVals mList) hB' hO' ∧
    sO'.dupCount = sOwn.dupCount + (sB'.dupCount - sBor.dupCount) + countBorrowedPtrs argVals mList ∧
    sB'.dupCount ≥ sBor.dupCount ∧
    sB'.dropCount = sBor.dropCount ∧
    sO'.dropCount = sOwn.dropCount := by
  induction argVals generalizing mList δ hBor hOwn sBor sOwn with
  | nil =>
    cases mList with
    | nil =>
      simp only [applyEntryDups, addBorrowedShifts, countBorrowedPtrs]
      exact ⟨hS, by omega, by omega, trivial, trivial⟩
    | cons _ _ => simp at hLen
  | cons v vs ih =>
    cases mList with
    | nil => simp at hLen
    | cons m ms =>
      have hLen' : ms.length = vs.length := by simpa using hLen
      cases v with
      | scalar w =>
        simp only [List.length_cons, List.replicate_succ, applyEntryDups,
                   addBorrowedShifts, countBorrowedPtrs]
        exact ih hLen' hS hLive
      | ptr id =>
        cases m with
        | owned =>
          simp only [List.length_cons, List.replicate_succ, applyEntryDups,
                     addBorrowedShifts, countBorrowedPtrs]
          have hS' : HeapShifted δ (dupHeap hBor id) (dupHeap hOwn id) :=
            HeapShifted.dup_both id hS
          have hLive' : BorrowedArgsLive (dupHeap hBor id) vs ms :=
            borrowedArgsLive_dupHeap hLive
          have hRec := ih hLen' hS' hLive' (sBor := sBor.incDup) (sOwn := sOwn.incDup)
          rcases hRec with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, ?_, ?_, ?_, ?_⟩
          · simp [RcStats.incDup] at h2 h3 ⊢; omega
          · simp [RcStats.incDup] at h3 ⊢; omega
          · simpa [RcStats.incDup] using h4
          · simpa [RcStats.incDup] using h5
        | borrowed =>
          simp only [List.length_cons, List.replicate_succ, applyEntryDups,
                     addBorrowedShifts, countBorrowedPtrs]
          have hS' : HeapShifted (δ.inc id) hBor (dupHeap hOwn id) :=
            HeapShifted.dup_own_arg hS hLive.1
          have hRec := ih hLen' hS' hLive.2 (sBor := sBor) (sOwn := sOwn.incDup)
          rcases hRec with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, ?_, ?_, ?_, ?_⟩
          · simp [RcStats.incDup] at h2 h3 ⊢; omega
          · exact h3
          · exact h4
          · simpa [RcStats.incDup] using h5

/-- Helper: `addBorrowedShifts` is always `≥ δ` pointwise. -/
theorem addBorrowedShifts_ge (δ : ShiftMap) (vs : List Val) (ms : List ParamMode) (id : ObjId) :
    addBorrowedShifts δ vs ms id ≥ δ id := by
  induction vs generalizing δ ms with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    cases ms with
    | nil => simp [addBorrowedShifts]
    | cons m ms =>
      cases v with
      | scalar _ => simp only [addBorrowedShifts]; exact ih δ ms
      | ptr p =>
        cases m with
        | owned => simp only [addBorrowedShifts]; exact ih δ ms
        | borrowed =>
          simp only [addBorrowedShifts]
          have h1 := ih (δ.inc p) ms
          have h2 : δ.inc p id ≥ δ id := by
            unfold ShiftMap.inc
            by_cases hEq : id = p <;> simp [hEq]
          omega

/-- Helper: `applyExitDrops` under `modes` vs `allOwned` cancels `addBorrowedShifts` back to `δ`
    and accounts for exact `dropCount` delta `countBorrowedPtrs`. -/
theorem applyExitDrops_shift {δBase : ShiftMap} {hBor hOwn : Heap}
    {sBor sOwn : RcStats} {argVals : List Val} {mList : List ParamMode}
    (hLen : mList.length = argVals.length)
    (hDisj : ∀ (i : Nat) (id : ObjId), argVals[i]? = some (.ptr id) → mList[i]? = some .owned →
                     addBorrowedShifts δBase argVals mList id = 0)
    (hS : HeapShifted (addBorrowedShifts δBase argVals mList) hBor hOwn) :
    let (hB', sB') := applyExitDrops argVals mList hBor sBor
    let (hO', sO') := applyExitDrops argVals (List.replicate argVals.length ParamMode.owned) hOwn sOwn
    HeapShifted δBase hB' hO' ∧
    sO'.dropCount = sOwn.dropCount + (sB'.dropCount - sBor.dropCount) + countBorrowedPtrs argVals mList ∧
    sB'.dropCount ≥ sBor.dropCount ∧
    sB'.dupCount = sBor.dupCount ∧
    sO'.dupCount = sOwn.dupCount := by
  induction argVals generalizing mList δBase hBor hOwn sBor sOwn with
  | nil =>
    cases mList with
    | nil =>
      simp only [applyExitDrops, addBorrowedShifts, countBorrowedPtrs] at hS ⊢
      exact ⟨hS, by omega, by omega, trivial, trivial⟩
    | cons _ _ => simp at hLen
  | cons v vs ih =>
    cases mList with
    | nil => simp at hLen
    | cons m ms =>
      have hLen' : ms.length = vs.length := by simpa using hLen
      have hDisjTail : ∀ (i : Nat) (id : ObjId), vs[i]? = some (.ptr id) → ms[i]? = some .owned →
          addBorrowedShifts δBase (v :: vs) (m :: ms) id = 0 := by
        intro i id hv hm
        exact hDisj (i + 1) id hv hm
      cases v with
      | scalar w =>
        simp only [List.length_cons, List.replicate_succ, applyExitDrops,
                   addBorrowedShifts, countBorrowedPtrs] at hS hDisjTail ⊢
        exact ih hLen' hDisjTail hS
      | ptr id =>
        cases m with
        | owned =>
          simp only [List.length_cons, List.replicate_succ, applyExitDrops,
                     addBorrowedShifts, countBorrowedPtrs] at hS hDisjTail ⊢
          have hZeroId : addBorrowedShifts δBase vs ms id = 0 :=
            hDisj 0 id rfl rfl
          have hS' : HeapShifted (addBorrowedShifts δBase vs ms)
              (dropHeap hBor id) (dropHeap hOwn id) :=
            HeapShifted.drop_both_unshifted hS hZeroId
          have hRec := ih hLen' hDisjTail hS' (sBor := sBor.incDrop) (sOwn := sOwn.incDrop)
          rcases hRec with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, ?_, ?_, ?_, ?_⟩
          · simp [RcStats.incDrop] at h2 h3 ⊢; omega
          · simp [RcStats.incDrop] at h3 ⊢; omega
          · simpa [RcStats.incDrop] using h4
          · simpa [RcStats.incDrop] using h5
        | borrowed =>
          simp only [List.length_cons, List.replicate_succ, applyExitDrops,
                     addBorrowedShifts, countBorrowedPtrs] at hS hDisjTail ⊢
          have hPosId : addBorrowedShifts (δBase.inc id) vs ms id > 0 := by
            have hGe := addBorrowedShifts_ge (δBase.inc id) vs ms id
            have hInc : δBase.inc id id = δBase id + 1 := by simp [ShiftMap.inc]
            omega
          have hDropS : HeapShifted ((addBorrowedShifts (δBase.inc id) vs ms).dec id)
              hBor (dropHeap hOwn id) :=
            HeapShifted.drop_own_arg hS hPosId
          have hShiftEq : ∀ x,
              (addBorrowedShifts (δBase.inc id) vs ms).dec id x =
              addBorrowedShifts δBase vs ms x := by
            intro x
            have hComm : ∀ (δ' : ShiftMap),
                (addBorrowedShifts (δ'.inc id) vs ms).dec id x =
                addBorrowedShifts δ' vs ms x := by
              clear hS hDropS hPosId hDisj hDisjTail hLen' hLen ih
              induction vs generalizing ms with
              | nil =>
                intro δ'
                cases ms <;> exact ShiftMap.dec_inc δ' id x
              | cons v' vs' ih' =>
                intro δ'
                cases ms with
                | nil => simp only [addBorrowedShifts]; exact ShiftMap.dec_inc δ' id x
                | cons m' ms' =>
                  cases v' with
                  | scalar _ => simp only [addBorrowedShifts]; exact ih' ms' δ'
                  | ptr p' =>
                    cases m' with
                    | owned => simp only [addBorrowedShifts]; exact ih' ms' δ'
                    | borrowed =>
                      simp only [addBorrowedShifts]
                      have hIncComm : ∀ y, (δ'.inc id).inc p' y = (δ'.inc p').inc id y := by
                        intro y
                        unfold ShiftMap.inc
                        by_cases h1 : y = id <;> by_cases h2 : y = p' <;> simp [h1, h2] <;> split <;> omega
                      have hFun : (δ'.inc id).inc p' = (δ'.inc p').inc id := funext hIncComm
                      rw [hFun]
                      exact ih' ms' (δ'.inc p')
            exact hComm δBase
          have hS' : HeapShifted (addBorrowedShifts δBase vs ms) hBor (dropHeap hOwn id) :=
            HeapShifted.congr_shift hShiftEq hDropS
          have hDisjTail' : ∀ (i : Nat) (x : ObjId), vs[i]? = some (.ptr x) → ms[i]? = some .owned →
              addBorrowedShifts δBase vs ms x = 0 := by
            intro i x hv hm
            have h0 := hDisjTail i x hv hm
            have hEqX := hShiftEq x
            unfold ShiftMap.dec at hEqX
            by_cases hx : x = id
            · subst hx
              simp only [↓reduceIte] at hEqX
              rw [h0] at hEqX
              exact hEqX.symm
            · simp only [hx, ↓reduceIte] at hEqX
              rw [h0] at hEqX
              exact hEqX.symm
          have hRec := ih hLen' hDisjTail' hS' (sBor := sBor) (sOwn := sOwn.incDrop)
          rcases hRec with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, ?_, ?_, ?_, ?_⟩
          · simp [RcStats.incDrop] at h2 h3 ⊢; omega
          · exact h3
          · exact h4
          · simpa [RcStats.incDrop] using h5

/-- Helper: `addBorrowedShifts` is positive at `id` iff `δ id > 0` or `id` appears as
    a `.borrowed` pointer argument. -/
theorem addBorrowedShifts_pos_iff (δ : ShiftMap) (vs : List Val) (ms : List ParamMode) (id : ObjId) :
    addBorrowedShifts δ vs ms id > 0 ↔
    (δ id > 0 ∨ ∃ (i : Nat), vs[i]? = some (.ptr id) ∧ ms[i]? = some .borrowed) := by
  induction vs generalizing δ ms with
  | nil =>
    simp [addBorrowedShifts]
  | cons v vs ih =>
    cases ms with
    | nil =>
      simp [addBorrowedShifts]
    | cons m ms =>
      cases v with
      | scalar w =>
        simp only [addBorrowedShifts]
        rw [ih δ ms]
        constructor
        · rintro (h | ⟨i, hv, hm⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i + 1, hv, hm⟩
        · rintro (h | ⟨i, hv, hm⟩)
          · exact Or.inl h
          · cases i with
            | zero => simp at hv
            | succ i => exact Or.inr ⟨i, hv, hm⟩
      | ptr p =>
        cases m with
        | owned =>
          simp only [addBorrowedShifts]
          rw [ih δ ms]
          constructor
          · rintro (h | ⟨i, hv, hm⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i + 1, hv, hm⟩
          · rintro (h | ⟨i, hv, hm⟩)
            · exact Or.inl h
            · cases i with
              | zero => simp at hm
              | succ i => exact Or.inr ⟨i, hv, hm⟩
        | borrowed =>
          simp only [addBorrowedShifts]
          rw [ih (δ.inc p) ms]
          constructor
          · rintro (h | ⟨i, hv, hm⟩)
            · by_cases hEq : id = p
              · subst hEq
                exact Or.inr ⟨0, rfl, rfl⟩
              · simp [ShiftMap.inc, hEq] at h
                exact Or.inl h
            · exact Or.inr ⟨i + 1, hv, hm⟩
          · rintro (h | ⟨i, hv, hm⟩)
            · left
              unfold ShiftMap.inc
              by_cases hEq : id = p <;> simp [hEq] <;> omega
            · cases i with
              | zero =>
                simp at hv
                subst hv
                left
                simp [ShiftMap.inc]
              | succ i =>
                exact Or.inr ⟨i, hv, hm⟩

/-- Helper: `FreshDisjoint` is preserved by `applyEntryDups` and `addBorrowedShifts`. -/
theorem freshDisjoint_entry {δ : ShiftMap} {hBor : Heap} {nf : ObjId}
    {vs : List Val} {ms : List ParamMode} {s : RcStats}
    (hFresh : FreshDisjoint δ hBor nf)
    (hLive : BorrowedArgsLive hBor vs ms) :
    FreshDisjoint (addBorrowedShifts δ vs ms) (applyEntryDups vs ms hBor s).1 nf := by
  induction vs generalizing δ ms hBor s with
  | nil => exact hFresh
  | cons v vs ih =>
    cases ms with
    | nil =>
      cases v with
      | scalar _ =>
        have hRes := ih hFresh hLive (s := s)
        cases vs <;> simpa [addBorrowedShifts, applyEntryDups] using hRes
      | ptr id =>
        have hFresh' : FreshDisjoint δ (dupHeap hBor id) nf := by
          intro x hx
          have ⟨hNone, hδ0⟩ := hFresh x hx
          refine ⟨?_, hδ0⟩
          by_cases hEq : x = id
          · subst hEq
            unfold dupHeap; rw [hNone]; exact hNone
          · rw [dupHeap_ne hBor hEq]; exact hNone
        have hRes := ih hFresh' (borrowedArgsLive_dupHeap hLive) (s := s.incDup)
        cases vs <;> simpa [addBorrowedShifts, applyEntryDups] using hRes
    | cons m ms =>
      cases v with
      | scalar _ => exact ih hFresh hLive
      | ptr id =>
        cases m with
        | owned =>
          have hFresh' : FreshDisjoint δ (dupHeap hBor id) nf := by
            intro x hx
            have ⟨hNone, hδ0⟩ := hFresh x hx
            refine ⟨?_, hδ0⟩
            by_cases hEq : x = id
            · subst hEq
              unfold dupHeap; rw [hNone]; exact hNone
            · rw [dupHeap_ne hBor hEq]; exact hNone
          exact ih hFresh' (borrowedArgsLive_dupHeap hLive)
        | borrowed =>
          have hFresh' : FreshDisjoint (δ.inc id) hBor nf := by
            intro x hx
            have ⟨hNone, hδ0⟩ := hFresh x hx
            rcases hLive.1 with ⟨c, hc, _⟩
            have hNe : x ≠ id := by
              intro hEq; subst hEq; rw [hNone] at hc; cases hc
            exact ⟨hNone, by simp [ShiftMap.inc, hNe, hδ0]⟩
          exact ih hFresh' hLive.2

/-- Helper: `FreshDisjoint` is preserved by `dropHeap`. -/
theorem freshDisjoint_dropHeap {δ : ShiftMap} {h : Heap} {nf : ObjId} (id : ObjId)
    (hFresh : FreshDisjoint δ h nf) :
    FreshDisjoint δ (dropHeap h id) nf := by
  intro x hx
  have ⟨hNone, hδ0⟩ := hFresh x hx
  refine ⟨?_, hδ0⟩
  by_cases hEq : x = id
  · subst hEq
    unfold dropHeap; rw [hNone]; exact hNone
  · rw [dropHeap_ne h hEq]; exact hNone

theorem freshDisjoint_exit {δBase : ShiftMap} {h : Heap} {nf : ObjId}
    {vs : List Val} {ms : List ParamMode} {s : RcStats}
    (hFresh : FreshDisjoint (addBorrowedShifts δBase vs ms) h nf) :
    FreshDisjoint δBase (applyExitDrops vs ms h s).1 nf := by
  intro x hx
  have ⟨hNone, hδ0⟩ := hFresh x hx
  have hBase0 : δBase x = 0 := by
    have hGe := addBorrowedShifts_ge δBase vs ms x
    omega
  refine ⟨?_, hBase0⟩
  clear hδ0 hBase0 hFresh
  induction vs generalizing ms h s with
  | nil => exact hNone
  | cons v vs ih =>
    cases ms with
    | nil =>
      cases v with
      | scalar _ => exact ih hNone
      | ptr id =>
        apply ih
        by_cases hEq : x = id
        · subst hEq; unfold dropHeap; rw [hNone]; exact hNone
        · rw [dropHeap_ne h hEq]; exact hNone
    | cons m ms =>
      cases v with
      | scalar _ => exact ih hNone
      | ptr id =>
        cases m with
        | borrowed => exact ih hNone
        | owned =>
          apply ih
          by_cases hEq : x = id
          · subst hEq; unfold dropHeap; rw [hNone]; exact hNone
          · rw [dropHeap_ne h hEq]; exact hNone

/-- Helper: `bindParams` and `initBorrowEnv` establish `EnvShiftCompat` at callee entry
    when arguments respect `argsRespectCalleeModes` and `BorrowOwnedDisjoint`. -/
theorem bindParams_envShiftCompat
    {δ : ShiftMap} {params : List VarId} {argVals : List Val} {mList : List ParamMode}
    (hLenP : params.length = argVals.length)
    (hLenM : mList.length = argVals.length)
    (hPrev : ∀ (i : Nat) (id : ObjId), argVals[i]? = some (.ptr id) → δ id > 0 → mList[i]? = some .borrowed)
    (hDisj : BorrowOwnedDisjoint argVals mList) :
    EnvShiftCompat (addBorrowedShifts δ argVals mList)
      (bindParams params argVals) (initBorrowEnv params mList) := by
  intro v id hBind hShiftPos
  have hLookup : ∃ (i : Nat), params[i]? = some v ∧ argVals[i]? = some (.ptr id) ∧
      initBorrowEnv params mList v = decide (mList[i]? = some .borrowed) := by
    clear hPrev hDisj hShiftPos
    induction params generalizing argVals mList with
    | nil =>
      simp [bindParams, Env.empty] at hBind
    | cons p ps ih =>
      cases argVals with
      | nil => simp at hLenP
      | cons a as =>
        cases mList with
        | nil => simp at hLenM
        | cons m ms =>
          simp only [bindParams, Env.set, initBorrowEnv, BorrowEnv.set] at hBind ⊢
          by_cases hEq : v = p
          · subst hEq
            simp only [↓reduceIte, Option.some.injEq] at hBind
            subst hBind
            exact ⟨0, rfl, rfl, by simp [↓reduceIte]⟩
          · simp only [hEq, ↓reduceIte] at hBind ⊢
            have ⟨i, hp, ha, hm⟩ := ih (argVals := as) (mList := ms) (by simpa using hLenP) (by simpa using hLenM) hBind
            exact ⟨i + 1, hp, ha, hm⟩
  rcases hLookup with ⟨i, _, hArgI, hInitEq⟩
  rw [hInitEq]
  have hOr := (addBorrowedShifts_pos_iff δ argVals mList id).mp hShiftPos
  rcases hOr with hδPos | ⟨j, hArgJ, hModeJ⟩
  · have hModeI := hPrev i id hArgI hδPos
    simp [hModeI]
  · have hNotOwned : mList[i]? ≠ some .owned := hDisj j i id hArgJ hModeJ hArgI
    have hLt : i < mList.length := by
      have : i < argVals.length := by
        cases hLt' : decide (i < argVals.length) with
        | true => exact of_decide_eq_true hLt'
        | false =>
          have hGe : argVals.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hLt')
          rw [List.getElem?_eq_none hGe] at hArgI
          cases hArgI
      omega
    cases hMi : mList[i]? with
    | none =>
      rw [List.getElem?_eq_getElem hLt] at hMi
      cases hMi
    | some m =>
      cases m with
      | owned => exact absurd hMi hNotOwned
      | borrowed => rfl

/-- Helper: `evalArgs` + `argsRespectCalleeModes` guarantees that any argument with `δ id > 0`
    matches a `.borrowed` parameter mode. -/
theorem evalArgs_prev_borrowed {δ : ShiftMap} {env : Env} {B : BorrowEnv}
    {argVars : List VarId} {argVals : List Val} {mList : List ParamMode}
    (hCompat : EnvShiftCompat δ env B)
    (hEval : evalArgs env argVars = some argVals)
    (hResp : argsRespectCalleeModes B argVars mList = true) :
    ∀ (i : Nat) (id : ObjId), argVals[i]? = some (.ptr id) → δ id > 0 → mList[i]? = some .borrowed := by
  induction argVars generalizing argVals mList with
  | nil =>
    simp [evalArgs] at hEval
    subst hEval
    intro i id hArg _
    cases i <;> simp at hArg
  | cons a as ih =>
    cases mList with
    | nil => simp [argsRespectCalleeModes] at hResp
    | cons m ms =>
      simp only [evalArgs] at hEval
      cases hEa : env a with
      | none => simp [hEa] at hEval
      | some val =>
        cases hEas : evalArgs env as with
        | none => simp [hEa, hEas] at hEval
        | some rest =>
          simp only [hEa, hEas, Option.some.injEq] at hEval
          subst hEval
          simp only [argsRespectCalleeModes, Bool.and_eq_true] at hResp
          rcases hResp with ⟨hHead, hTail⟩
          intro i id hArg hPos
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hArg
            subst hArg
            have hBa : B a = true := hCompat a id hEa hPos
            simp [hBa] at hHead
            simp [hHead]
          | succ i =>
            exact ih hEas hTail i id hArg hPos

/-- Main Interprocedural Shift-Bisimulation Theorem (proved by strong induction on `fuel`):
    Executing any borrow-safe statement, statement list, or function call under calling
    convention `modes` vs `allOwnedModes prog` preserves `HeapShifted`, returns identical
    values and environments, preserves `nextFresh`, and elides `dup`/`drop` pairs in exact
    1-to-1 balance (`elidedDups = elidedDrops`). -/
theorem interproc_shift_bisim
    (prog : Program) (modes : ModeMap)
    (hProgSafe : ProgramBorrowSafe prog modes)
    (hAllLive : ∀ h env fnId argVars argVals,
      prog fnId ≠ none → h.wf → evalArgs env argVars = some argVals →
      CallPrecond h argVals (modes fnId)) :
    ∀ fuel : Nat,
      (∀ (δ : ShiftMap) (stB stO : ExecState) (B B' : BorrowEnv) (s : Stmt),
        HeapShifted δ stB.heap stO.heap →
        stB.env = stO.env →
        stB.nextFresh = stO.nextFresh →
        EnvShiftCompat δ stB.env B →
        FreshDisjoint δ stB.heap stB.nextFresh →
        checkStmt modes B s = some B' →
        match evalStmt prog modes fuel stB s,
              evalStmt prog (allOwnedModes prog) fuel stO s with
        | .ok stB', .ok stO' =>
          HeapShifted δ stB'.heap stO'.heap ∧
          stB'.env = stO'.env ∧
          stB'.nextFresh = stO'.nextFresh ∧
          EnvShiftCompat δ stB'.env B' ∧
          FreshDisjoint δ stB'.heap stB'.nextFresh ∧
          ∃ k : Nat,
            stO'.stats.dupCount - stO.stats.dupCount = (stB'.stats.dupCount - stB.stats.dupCount) + k ∧
            stO'.stats.dropCount - stO.stats.dropCount = (stB'.stats.dropCount - stB.stats.dropCount) + k ∧
            stB'.stats.dupCount ≥ stB.stats.dupCount ∧
            stB'.stats.dropCount ≥ stB.stats.dropCount ∧
            stO'.stats.dupCount ≥ stO.stats.dupCount ∧
            stO'.stats.dropCount ≥ stO.stats.dropCount
        | .err, .err => True
        | .outOfFuel, .outOfFuel => True
        | _, _ => False) ∧
      (∀ (δ : ShiftMap) (stB stO : ExecState) (B B' : BorrowEnv) (ss : List Stmt),
        HeapShifted δ stB.heap stO.heap →
        stB.env = stO.env →
        stB.nextFresh = stO.nextFresh →
        EnvShiftCompat δ stB.env B →
        FreshDisjoint δ stB.heap stB.nextFresh →
        checkStmts modes B ss = some B' →
        match evalStmts prog modes fuel stB ss,
              evalStmts prog (allOwnedModes prog) fuel stO ss with
        | .ok stB', .ok stO' =>
          HeapShifted δ stB'.heap stO'.heap ∧
          stB'.env = stO'.env ∧
          stB'.nextFresh = stO'.nextFresh ∧
          EnvShiftCompat δ stB'.env B' ∧
          FreshDisjoint δ stB'.heap stB'.nextFresh ∧
          ∃ k : Nat,
            stO'.stats.dupCount - stO.stats.dupCount = (stB'.stats.dupCount - stB.stats.dupCount) + k ∧
            stO'.stats.dropCount - stO.stats.dropCount = (stB'.stats.dropCount - stB.stats.dropCount) + k ∧
            stB'.stats.dupCount ≥ stB.stats.dupCount ∧
            stB'.stats.dropCount ≥ stB.stats.dropCount ∧
            stO'.stats.dupCount ≥ stO.stats.dupCount ∧
            stO'.stats.dropCount ≥ stO.stats.dropCount
        | .err, .err => True
        | .outOfFuel, .outOfFuel => True
        | _, _ => False) ∧
      (∀ (δ : ShiftMap) (hB hO : Heap) (nfB nfO : ObjId) (sB sO : RcStats)
         (fnId : FnId) (argVals : List Val),
        HeapShifted δ hB hO →
        nfB = nfO →
        FreshDisjoint δ hB nfB →
        (∀ (i : Nat) (id : ObjId), argVals[i]? = some (.ptr id) → δ id > 0 → (modes fnId)[i]? = some .borrowed) →
        CallPrecond hB argVals (modes fnId) →
        match evalCall prog modes fuel hB nfB sB fnId argVals,
              evalCall prog (allOwnedModes prog) fuel hO nfO sO fnId argVals with
        | .ok (vB, hB', nfB', sB'), .ok (vO, hO', nfO', sO') =>
          vB = vO ∧
          HeapShifted δ hB' hO' ∧
          nfB' = nfO' ∧
          FreshDisjoint δ hB' nfB' ∧
          (∀ id, vB = .ptr id → δ id = 0) ∧
          ∃ k : Nat,
            k ≥ countBorrowedPtrs argVals (modes fnId) ∧
            sO'.dupCount - sO.dupCount = (sB'.dupCount - sB.dupCount) + k ∧
            sO'.dropCount - sO.dropCount = (sB'.dropCount - sB.dropCount) + k ∧
            sB'.dupCount ≥ sB.dupCount ∧
            sB'.dropCount ≥ sB.dropCount ∧
            sO'.dupCount ≥ sO.dupCount ∧
            sO'.dropCount ≥ sO.dropCount
        | .err, .err => True
        | .outOfFuel, .outOfFuel => True
        | _, _ => False) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _; trivial
    · intro δ stB stO B B' ss hS hEnv hNf hCompat hFresh hChk
      cases ss with
      | nil =>
        simp only [checkStmts, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmts]
        exact ⟨hS, hEnv, hNf, hCompat, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
      | cons _ _ => trivial
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | succ fuel ih =>
    rcases ih with ⟨ihStmt, ihStmts, ihCall⟩
    refine ⟨?_, ?_, ?_⟩
    -- 1. Single statement case
    · intro δ stB stO B B' s hS hEnv hNf hCompat hFresh hChk
      cases s with
      | letConst dst w =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt]
        refine ⟨hS, ?_, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
        · rw [hEnv]
        · intro v id hv hPos
          simp only [Env.set, BorrowEnv.set] at hv ⊢
          by_cases hEq : v = dst
          · simp [hEq] at hv
          · simp [hEq] at hv ⊢
            exact hCompat v id hv hPos
      | letCopy dst src =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases hSrc : stB.env src with
        | none => trivial
        | some val =>
          refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
          intro v id hv hPos
          simp only [Env.set, BorrowEnv.set] at hv ⊢
          by_cases hEq : v = dst
          · subst hEq
            simp only [↓reduceIte, Option.some.injEq] at hv ⊢
            subst hv
            exact hCompat src id hSrc hPos
          · simp only [hEq, ↓reduceIte] at hv ⊢
            exact hCompat v id hv hPos
      | letReadScalar dst obj =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases hObj : stB.env obj with
        | none => trivial
        | some val =>
          cases val with
          | scalar _ => trivial
          | ptr id =>
            dsimp only; rw [← HeapShifted.readScalar_eq id hS]
            cases readScalar stB.heap id with
            | none => trivial
            | some w =>
              refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
              intro v pid hv hPos
              simp only [Env.set, BorrowEnv.set] at hv ⊢
              by_cases hEq : v = dst
              · simp [hEq] at hv
              · simp [hEq] at hv ⊢
                exact hCompat v pid hv hPos
      | letReadTag dst obj =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases hObj : stB.env obj with
        | none => trivial
        | some val =>
          cases val with
          | scalar _ => trivial
          | ptr id =>
            dsimp only; rw [← HeapShifted.readTag_eq id hS]
            cases readTag stB.heap id with
            | none => trivial
            | some t =>
              refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
              intro v pid hv hPos
              simp only [Env.set, BorrowEnv.set] at hv ⊢
              by_cases hEq : v = dst
              · simp [hEq] at hv
              · simp [hEq] at hv ⊢
                exact hCompat v pid hv hPos
      | letReadField dst obj idx =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases hObj : stB.env obj with
        | none => trivial
        | some val =>
          cases val with
          | scalar _ => trivial
          | ptr id =>
            dsimp only; rw [← HeapShifted.readField_eq id idx hS]
            cases readField stB.heap id idx with
            | none => trivial
            | some optChild =>
              cases optChild with
              | none =>
                refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                intro v pid hv hPos
                simp only [Env.set, BorrowEnv.set] at hv ⊢
                by_cases hEq : v = dst
                · simp [hEq]
                · simp [hEq] at hv ⊢
                  exact hCompat v pid hv hPos
              | some childId =>
                refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                intro v pid hv hPos
                simp only [Env.set, BorrowEnv.set] at hv ⊢
                by_cases hEq : v = dst
                · simp [hEq]
                · simp [hEq] at hv ⊢
                  exact hCompat v pid hv hPos
      | letBinOp dst op lhs rhs =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases stB.env lhs with
        | none => trivial
        | some vl =>
          cases vl with
          | ptr _ => trivial
          | scalar a =>
            cases stB.env rhs with
            | none => trivial
            | some vr =>
              cases vr with
              | ptr _ => trivial
              | scalar b =>
                refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                intro v pid hv hPos
                simp only [Env.set, BorrowEnv.set] at hv ⊢
                by_cases hEq : v = dst
                · simp [hEq] at hv
                · simp [hEq] at hv ⊢
                  exact hCompat v pid hv hPos
      | letAlloc dst tag fieldVars scalarVar =>
        simp only [checkStmt] at hChk
        cases hNoBor : noBorrowedIn B fieldVars with
        | false => simp [hNoBor] at hChk
        | true =>
          simp only [hNoBor, ↓reduceIte, Option.some.injEq] at hChk
          subst hChk
          simp only [evalStmt, ← hEnv, ← hNf]
          cases evalFieldVars stB.env fieldVars with
          | none => trivial
          | some flds =>
            cases stB.env scalarVar with
            | none => trivial
            | some sv =>
              cases sv with
              | ptr _ => trivial
              | scalar w =>
                have ⟨hNoneFresh, hδFresh⟩ := hFresh stB.nextFresh (Nat.le_refl _)
                refine ⟨HeapShifted.alloc_fresh tag flds w hS hNoneFresh, rfl, rfl, ?_, ?_,
                        0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                · intro v pid hv hPos
                  simp only [Env.set, BorrowEnv.set] at hv ⊢
                  by_cases hEq : v = dst
                  · subst hEq
                    simp only [↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hv
                    subst hv
                    omega
                  · simp only [hEq, ↓reduceIte] at hv ⊢
                    exact hCompat v pid hv hPos
                · intro id hGe
                  have hGe' : stB.nextFresh + 1 ≤ id := hGe
                  have hNe : id ≠ stB.nextFresh := Nat.ne_of_gt hGe'
                  have ⟨hN, hD⟩ := hFresh id (Nat.le_trans (Nat.le_succ _) hGe')
                  refine ⟨?_, hD⟩
                  change allocCell stB.heap stB.nextFresh tag flds w id = none
                  unfold allocCell; rw [Heap.update_ne _ _ hNe]; exact hN
      | rcDup v =>
        simp only [checkStmt, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmt, ← hEnv]
        cases hEv : stB.env v with
        | none => trivial
        | some val =>
          cases val with
          | scalar _ =>
            exact ⟨hS, hEnv, hNf, hCompat, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
          | ptr id =>
            refine ⟨HeapShifted.dup_both id hS, rfl, hNf, hCompat, ?_, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              have ⟨hNone, hδ0⟩ := hFresh x hx
              refine ⟨?_, hδ0⟩
              change dupHeap stB.heap id x = none
              by_cases hEq : x = id
              · subst hEq; unfold dupHeap; rw [hNone]; exact hNone
              · rw [dupHeap_ne stB.heap hEq]; exact hNone
            · simp [RcStats.incDup]
            · simp [RcStats.incDup]
            · simp [RcStats.incDup]
            · simp [RcStats.incDup]
            · simp [RcStats.incDup]
            · simp [RcStats.incDup]
      | rcDrop v =>
        simp only [checkStmt] at hChk
        cases hBv : B v with
        | true => simp [hBv] at hChk
        | false =>
          simp only [hBv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hChk
          subst hChk
          simp only [evalStmt, ← hEnv]
          cases hEv : stB.env v with
          | none => trivial
          | some val =>
            cases val with
            | scalar _ =>
              exact ⟨hS, hEnv, hNf, hCompat, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
            | ptr id =>
              have hδ0 : δ id = 0 := by
                by_cases hPos : δ id > 0
                · have := hCompat v id hEv hPos
                  rw [hBv] at this; cases this
                · omega
              refine ⟨HeapShifted.drop_both_unshifted hS hδ0, rfl, hNf, hCompat,
                      freshDisjoint_dropHeap id hFresh, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp [RcStats.incDrop]
              · simp [RcStats.incDrop]
              · simp [RcStats.incDrop]
              · simp [RcStats.incDrop]
              · simp [RcStats.incDrop]
              · simp [RcStats.incDrop]
      | letIsUnique dst obj =>
        simp only [checkStmt] at hChk
        cases hBo : B obj with
        | true => simp [hBo] at hChk
        | false =>
          simp only [hBo, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hChk
          subst hChk
          simp only [evalStmt, ← hEnv]
          cases hEv : stB.env obj with
          | none => trivial
          | some val =>
            cases val with
            | scalar _ => trivial
            | ptr id =>
              have hδ0 : δ id = 0 := by
                by_cases hPos : δ id > 0
                · have := hCompat obj id hEv hPos
                  rw [hBo] at this; cases this
                · omega
              dsimp only; rw [← HeapShifted.isUnique_unshifted hS hδ0]
              cases isUnique stB.heap id with
              | none => trivial
              | some b =>
                refine ⟨hS, rfl, hNf, ?_, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                intro v pid hv hPos
                simp only [Env.set, BorrowEnv.set] at hv ⊢
                by_cases hEq : v = dst
                · simp [hEq] at hv
                · simp [hEq] at hv ⊢
                  exact hCompat v pid hv hPos
      | mutateScalar obj valVar =>
        simp only [checkStmt] at hChk
        cases hBo : B obj with
        | true => simp [hBo] at hChk
        | false =>
          simp only [hBo, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hChk
          subst hChk
          simp only [evalStmt, ← hEnv]
          cases hEv : stB.env obj with
          | none => trivial
          | some val =>
            cases val with
            | scalar _ => trivial
            | ptr id =>
              cases stB.env valVar with
              | none => trivial
              | some sv =>
                cases sv with
                | ptr _ => trivial
                | scalar w =>
                  have hδ0 : δ id = 0 := by
                    by_cases hPos : δ id > 0
                    · have := hCompat obj id hEv hPos
                      rw [hBo] at this; cases this
                    · omega
                  refine ⟨HeapShifted.writeScalar_unshifted w hS hδ0, rfl, hNf, hCompat, ?_,
                          0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
                  intro x hx
                  have ⟨hNone, hDx⟩ := hFresh x hx
                  refine ⟨?_, hDx⟩
                  change writeScalar stB.heap id w x = none
                  by_cases hEq : x = id
                  · subst hEq; unfold writeScalar; rw [hNone]; exact hNone
                  · rw [writeScalar_ne stB.heap w hEq]; exact hNone
      | ite cond tBranch fBranch =>
        simp only [checkStmt] at hChk
        cases hCt : checkStmts modes B tBranch with
        | none => simp [hCt] at hChk
        | some Bt =>
          cases hCf : checkStmts modes B fBranch with
          | none => simp [hCt, hCf] at hChk
          | some Bf =>
            simp only [hCt, hCf, Option.some.injEq] at hChk
            subst hChk
            simp only [evalStmt, ← hEnv]
            cases stB.env cond with
            | none => trivial
            | some vc =>
              cases vc with
              | ptr _ => trivial
              | scalar w =>
                dsimp only
                by_cases hNz : w ≠ 0
                · simp [hNz]
                  have hRec := ihStmts δ stB stO B Bt tBranch hS hEnv hNf hCompat hFresh hCt
                  cases hEB : evalStmts prog modes fuel stB tBranch <;>
                  cases hEO : evalStmts prog (allOwnedModes prog) fuel stO tBranch <;>
                  simp only [hEB, hEO] at hRec ⊢
                  · rcases hRec with ⟨h1, h2, h3, h4, h5, h6⟩
                    refine ⟨h1, h2, h3, ?_, h5, h6⟩
                    intro v pid hv hPos
                    simp [BorrowEnv.join, h4 v pid hv hPos]
                  all_goals exact hRec
                · simp [hNz]
                  have hRec := ihStmts δ stB stO B Bf fBranch hS hEnv hNf hCompat hFresh hCf
                  cases hEB : evalStmts prog modes fuel stB fBranch <;>
                  cases hEO : evalStmts prog (allOwnedModes prog) fuel stO fBranch <;>
                  simp only [hEB, hEO] at hRec ⊢
                  · rcases hRec with ⟨h1, h2, h3, h4, h5, h6⟩
                    refine ⟨h1, h2, h3, ?_, h5, h6⟩
                    intro v pid hv hPos
                    simp [BorrowEnv.join, h4 v pid hv hPos]
                  all_goals exact hRec
      | call dst callee argVars =>
        simp only [checkStmt] at hChk
        cases hResp : argsRespectCalleeModes B argVars (modes callee) with
        | false => simp [hResp] at hChk
        | true =>
          simp only [hResp, ↓reduceIte, Option.some.injEq] at hChk
          subst hChk
          simp only [evalStmt, ← hEnv]
          cases hArgs : evalArgs stB.env argVars with
          | none => trivial
          | some argVals =>
            cases hFn : prog callee with
            | none =>
              cases fuel with
              | zero => simp [evalCall]
              | succ f' => simp [evalCall, hFn]
            | some fn =>
              have hPrev := evalArgs_prev_borrowed hCompat hArgs hResp
              have hPre := hAllLive stB.heap stB.env callee argVars argVals
                (by rw [hFn]; intro hc; cases hc) (HeapShifted.wf_bor hS) hArgs
              have hRec := ihCall δ stB.heap stO.heap stB.nextFresh stO.nextFresh
                stB.stats stO.stats callee argVals hS hNf hFresh hPrev hPre
              cases hCB : evalCall prog modes fuel stB.heap stB.nextFresh stB.stats callee argVals <;>
              cases hCO : evalCall prog (allOwnedModes prog) fuel stO.heap stO.nextFresh stO.stats callee argVals <;>
              simp only [hCB, hCO] at hRec ⊢
              · rcases hRec with ⟨hV, hH', hNf', hFresh', hRetZero, k, _, hDup, hDrop, hB1, hB2, hO1, hO2⟩
                refine ⟨hH', ?_, hNf', ?_, hFresh', k, hDup, hDrop, hB1, hB2, hO1, hO2⟩
                · rw [hEnv, hV]
                · intro v pid hv hPos
                  simp only [Env.set, BorrowEnv.set] at hv ⊢
                  by_cases hEq : v = dst
                  · subst hEq
                    simp only [↓reduceIte, Option.some.injEq] at hv
                    have := hRetZero pid hv
                    omega
                  · simp only [hEq, ↓reduceIte] at hv ⊢
                    exact hCompat v pid hv hPos
              all_goals exact hRec
    -- 2. Statement list case
    · intro δ stB stO B B' ss hS hEnv hNf hCompat hFresh hChk
      cases ss with
      | nil =>
        simp only [checkStmts, Option.some.injEq] at hChk
        subst hChk
        simp only [evalStmts]
        exact ⟨hS, hEnv, hNf, hCompat, hFresh, 0, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
      | cons s ss =>
        simp only [checkStmts] at hChk
        cases hC1 : checkStmt modes B s with
        | none => simp [hC1] at hChk
        | some B1 =>
          simp only [hC1] at hChk
          simp only [evalStmts]
          have h1 := ihStmt δ stB stO B B1 s hS hEnv hNf hCompat hFresh hC1
          cases hEB1 : evalStmt prog modes fuel stB s <;>
          cases hEO1 : evalStmt prog (allOwnedModes prog) fuel stO s <;>
          simp only [hEB1, hEO1] at h1 ⊢
          · rcases h1 with ⟨hS1, hEnv1, hNf1, hComp1, hFr1, k1, hD1, hR1, hB1a, hB1b, hO1a, hO1b⟩
            have h2 := ihStmts δ _ _ B1 B' ss hS1 hEnv1 hNf1 hComp1 hFr1 hChk
            cases hEB2 : evalStmts prog modes fuel _ ss <;>
            cases hEO2 : evalStmts prog (allOwnedModes prog) fuel _ ss <;>
            simp only [hEB2, hEO2] at h2 ⊢
            · rcases h2 with ⟨hS2, hEnv2, hNf2, hComp2, hFr2, k2, hD2, hR2, hB2a, hB2b, hO2a, hO2b⟩
              refine ⟨hS2, hEnv2, hNf2, hComp2, hFr2, k1 + k2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
            all_goals exact h2
          all_goals exact h1
    -- 3. Function call case
    · intro δ hB hO nfB nfO sB sO fnId argVals hS hNf hFresh hPrev hPre
      simp only [evalCall]
      cases hFn : prog fnId with
      | none => trivial
      | some fn =>
        simp only [allOwnedModes, hFn]
        by_cases hLen : argVals.length = fn.params.length
        · simp only [hLen, ↓reduceIte]
          have hSafe := hProgSafe fnId fn hFn
          unfold fnBorrowSafe at hSafe
          have hModeLen : (modes fnId).length = fn.params.length := by
            by_cases hm : (modes fnId).length = fn.params.length
            · exact hm
            · simp [hm] at hSafe
          simp only [hModeLen, ↓reduceIte] at hSafe
          cases hChkBody : checkStmts modes (initBorrowEnv fn.params (modes fnId)) fn.body with
          | none => simp [hChkBody] at hSafe
          | some Bexit =>
            simp only [hChkBody, Bool.not_eq_true'] at hSafe
            have hLenMA : (modes fnId).length = argVals.length := by omega
            have hEntry := applyEntryDups_shift hLenMA hS hPre.1 (sBor := sB) (sOwn := sO)
            rcases hEntry with ⟨hSEntry, hDupEntry, hBdupGe, hBdropEq, hOdropEq⟩
            have hCompatEntry := bindParams_envShiftCompat hLen.symm hLenMA hPrev hPre.2
            have hFreshEntry := freshDisjoint_entry hFresh hPre.1 (s := sB)
            have hRepEq : List.replicate fn.params.length ParamMode.owned =
                          List.replicate argVals.length ParamMode.owned := by
              rw [hLen]
            let stB0 : ExecState := {
              heap := (applyEntryDups argVals (modes fnId) hB sB).1
              env := bindParams fn.params argVals
              nextFresh := nfB
              stats := (applyEntryDups argVals (modes fnId) hB sB).2
            }
            let stO0 : ExecState := {
              heap := (applyEntryDups argVals (List.replicate argVals.length ParamMode.owned) hO sO).1
              env := bindParams fn.params argVals
              nextFresh := nfO
              stats := (applyEntryDups argVals (List.replicate argVals.length ParamMode.owned) hO sO).2
            }
            have hBody := ihStmts (addBorrowedShifts δ argVals (modes fnId)) stB0 stO0
              (initBorrowEnv fn.params (modes fnId)) Bexit fn.body
              hSEntry rfl hNf hCompatEntry hFreshEntry hChkBody
            rw [hRepEq]
            cases hEB : evalStmts prog modes fuel stB0 fn.body with
            | err =>
              cases hEO : evalStmts prog (allOwnedModes prog) fuel stO0 fn.body <;>
              simp only [hEB, hEO] at hBody ⊢ <;> exact hBody
            | outOfFuel =>
              cases hEO : evalStmts prog (allOwnedModes prog) fuel stO0 fn.body <;>
              simp only [hEB, hEO] at hBody ⊢ <;> exact hBody
            | ok stBExit =>
              cases hEO : evalStmts prog (allOwnedModes prog) fuel stO0 fn.body with
              | err => simp only [hEB, hEO] at hBody
              | outOfFuel => simp only [hEB, hEO] at hBody
              | ok stOExit =>
                simp only [hEB, hEO] at hBody ⊢
                rcases hBody with ⟨hSBody, hEnvBody, hNfBody, hCompBody, hFrBody, kBody,
                                   hDupBody, hDropBody, hBDupB, hBDropB, hODupB, hODropB⟩
                rw [← hEnvBody]
                cases hRet : stBExit.env fn.retVar with
                | none => trivial
                | some retVal =>
                  have hDisjExit : ∀ (i : Nat) (id : ObjId), argVals[i]? = some (.ptr id) →
                      (modes fnId)[i]? = some .owned →
                      addBorrowedShifts δ argVals (modes fnId) id = 0 := by
                    intro i id hArgI hModeI
                    by_cases hPos : addBorrowedShifts δ argVals (modes fnId) id > 0
                    · rcases (addBorrowedShifts_pos_iff δ argVals (modes fnId) id).mp hPos with
                        hδPos | ⟨j, hArgJ, hModeJ⟩
                      · have := hPrev i id hArgI hδPos
                        rw [hModeI] at this; cases this
                      · exact absurd hModeI (hPre.2 j i id hArgJ hModeJ hArgI)
                    · omega
                  have hExit := applyExitDrops_shift hLenMA hDisjExit hSBody
                    (sBor := stBExit.stats) (sOwn := stOExit.stats)
                  rcases hExit with ⟨hSExit, hDropExit, hBdropExitGe, hBdupExitEq, hOdupExitEq⟩
                  have hFreshExit := freshDisjoint_exit hFrBody (s := stBExit.stats)
                  refine ⟨rfl, hSExit, hNfBody, hFreshExit, ?_,
                          kBody + countBorrowedPtrs argVals (modes fnId), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro id hRetPtr
                    subst hRetPtr
                    by_cases hPos : δ id > 0
                    · have hShiftPos : addBorrowedShifts δ argVals (modes fnId) id > 0 := by
                        have := addBorrowedShifts_ge δ argVals (modes fnId) id
                        omega
                      have := hCompBody fn.retVar id hRet hShiftPos
                      rw [hSafe] at this; cases this
                    · omega
                  · omega
                  · simp only [stB0, stO0] at hDupBody hBDupB hODupB
                    rw [hBdupExitEq, hOdupExitEq]; omega
                  · simp only [stB0, stO0] at hDropBody hBDropB hODropB
                    omega
                  · simp only [stB0] at hBDupB
                    rw [hBdupExitEq]; omega
                  · simp only [stB0] at hBDropB
                    omega
                  · simp only [stO0] at hODupB
                    rw [hOdupExitEq]; omega
                  · simp only [stO0] at hODropB
                    omega
        · simp only [hLen, ↓reduceIte]

/-! ## Part 5: Computable Greatest-Fixed-Point (GFP) Borrow Inference & Termination -/

/-- Indexed program representation (function `i` is `fns[i]?`) for computable GFP inference. -/
abbrev FnList := List FnDef

def FnList.toProgram (fns : FnList) : Program :=
  fun i => fns[i]?

abbrev ModeList := List (List ParamMode)

def ModeList.toModeMap (ms : ModeList) : ModeMap :=
  fun i => (ms[i]?).getD []

/-- Initial optimistic borrow assignment: all parameters `.borrowed` (`⊤`). -/
def initAllBorrowed (fns : FnList) : ModeList :=
  fns.map (fun fn => List.replicate fn.params.length ParamMode.borrowed)

def countBorrowedModes : List ParamMode → Nat
  | [] => 0
  | .borrowed :: ms => 1 + countBorrowedModes ms
  | .owned :: ms => countBorrowedModes ms

def totalBorrowed : ModeList → Nat
  | [] => 0
  | ms :: rest => countBorrowedModes ms + totalBorrowed rest

/-- Single monotone refinement step over the indexed function table:
    any function that is not `fnBorrowSafe` under the current `modes` is demoted
    to all-`.owned` parameters. -/
def refineModeListAux (modes : ModeMap) (idx : Nat) :
    FnList → ModeList → ModeList
  | [], _ => []
  | _, [] => []
  | fn :: fns, ms :: mss =>
    let ms' :=
      if fnBorrowSafe modes idx fn then ms
      else List.replicate fn.params.length ParamMode.owned
    ms' :: refineModeListAux modes (idx + 1) fns mss

def refineModeList (fns : FnList) (ml : ModeList) : ModeList :=
  refineModeListAux ml.toModeMap 0 fns ml

/-- Fuel-bounded GFP loop: terminates as soon as `refineModeList fns ml = ml`. -/
def gfpIter (fns : FnList) : Nat → ModeList → ModeList
  | 0, ml => ml
  | fuel + 1, ml =>
    let ml' := refineModeList fns ml
    if ml' = ml then ml else gfpIter fns fuel ml'

/-- Computable whole-program Perceus borrow-parameter inference pass. -/
def inferBorrowModes (fns : FnList) : ModeList :=
  let init := initAllBorrowed fns
  gfpIter fns (totalBorrowed init + 1) init

theorem countBorrowedModes_replicate_owned (n : Nat) :
    countBorrowedModes (List.replicate n ParamMode.owned) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, countBorrowedModes] using ih

theorem countBorrowedModes_eq_zero_iff {ms : List ParamMode} :
    countBorrowedModes ms = 0 ↔ ms = List.replicate ms.length ParamMode.owned := by
  induction ms with
  | nil => simp [countBorrowedModes]
  | cons m ms ih =>
    cases m with
    | borrowed =>
      simp [countBorrowedModes, List.replicate_succ]
    | owned =>
      simp only [countBorrowedModes, List.length_cons, List.replicate_succ, List.cons.injEq,
                 true_and]
      exact ih

/-- Length alignment between `fns` and `ml`. -/
def ModeListAligned : FnList → ModeList → Prop
  | [], [] => True
  | fn :: fns, ms :: mss => ms.length = fn.params.length ∧ ModeListAligned fns mss
  | _, _ => False

theorem initAllBorrowed_aligned (fns : FnList) :
    ModeListAligned fns (initAllBorrowed fns) := by
  induction fns with
  | nil => trivial
  | cons fn fns ih =>
    exact ⟨by simp, ih⟩

theorem refineModeListAux_aligned (modes : ModeMap) (idx : Nat) :
    ∀ {fns : FnList} {ml : ModeList},
      ModeListAligned fns ml →
      ModeListAligned fns (refineModeListAux modes idx fns ml) := by
  intro fns
  induction fns generalizing idx with
  | nil =>
    intro ml hAl
    cases ml with
    | nil => trivial
    | cons _ _ => cases hAl
  | cons fn fns ih =>
    intro ml hAl
    cases ml with
    | nil => exact hAl
    | cons ms mss =>
      rcases hAl with ⟨hLen, hRest⟩
      simp only [refineModeListAux]
      cases hSafe : fnBorrowSafe modes idx fn with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hLen, ih (idx + 1) hRest⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp, ih (idx + 1) hRest⟩

/-- Strict-descent & monotonicity lemma: `refineModeListAux` never increases `totalBorrowed`,
    and strictly decreases `totalBorrowed` whenever the mode list changes! -/
theorem refineModeListAux_le_and_lt (modes : ModeMap) (idx : Nat) :
    ∀ {fns : FnList} {ml : ModeList},
      ModeListAligned fns ml →
      totalBorrowed (refineModeListAux modes idx fns ml) ≤ totalBorrowed ml ∧
      (refineModeListAux modes idx fns ml ≠ ml →
       totalBorrowed (refineModeListAux modes idx fns ml) < totalBorrowed ml) := by
  intro fns
  induction fns generalizing idx with
  | nil =>
    intro ml hAl
    cases ml with
    | nil => exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
    | cons _ _ => cases hAl
  | cons fn fns ih =>
    intro ml hAl
    cases ml with
    | nil => cases hAl
    | cons ms mss =>
      rcases hAl with ⟨hLen, hRest⟩
      have ⟨hTailLe, hTailLt⟩ := ih (idx + 1) hRest
      unfold refineModeListAux
      dsimp only
      cases hSafe : fnBorrowSafe modes idx fn with
      | true =>
        simp only [↓reduceIte, totalBorrowed]
        refine ⟨Nat.add_le_add_left hTailLe _, ?_⟩
        intro hNe
        have hTailNe : refineModeListAux modes (idx + 1) fns mss ≠ mss := by
          intro hEq; exact hNe (congrArg (ms :: ·) hEq)
        have := hTailLt hTailNe
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, totalBorrowed, countBorrowedModes_replicate_owned, Nat.zero_add]
        refine ⟨by omega, ?_⟩
        intro hNe
        by_cases hHeadEq : List.replicate fn.params.length ParamMode.owned = ms
        · have hTailNe : refineModeListAux modes (idx + 1) fns mss ≠ mss := by
            intro hEq
            exact hNe (by rw [hHeadEq, hEq])
          have := hTailLt hTailNe
          omega
        · have hHeadPos : countBorrowedModes ms > 0 := by
            by_cases hZ : countBorrowedModes ms = 0
            · have hRep := countBorrowedModes_eq_zero_iff.mp hZ
              rw [hLen] at hRep
              exact absurd hRep.symm hHeadEq
            · omega
          omega

/-- Guaranteed GFP termination: in `totalBorrowed ml + 1` iterations, `gfpIter` ALWAYS
    reaches an exact fixed point (`refineModeList fns result = result`). -/
theorem gfpIter_fixedpoint (fns : FnList) :
    ∀ (fuel : Nat) (ml : ModeList),
      ModeListAligned fns ml →
      totalBorrowed ml < fuel →
      refineModeList fns (gfpIter fns fuel ml) = gfpIter fns fuel ml ∧
      ModeListAligned fns (gfpIter fns fuel ml) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ml _ hLt; omega
  | succ fuel ih =>
    intro ml hAl hLt
    simp only [gfpIter]
    by_cases hFix : refineModeList fns ml = ml
    · simp only [hFix, ↓reduceIte]
      exact ⟨trivial, hAl⟩
    · simp only [hFix, ↓reduceIte]
      have hAl' : ModeListAligned fns (refineModeList fns ml) :=
        refineModeListAux_aligned ml.toModeMap 0 hAl
      have hDec : totalBorrowed (refineModeList fns ml) < totalBorrowed ml :=
        (refineModeListAux_le_and_lt ml.toModeMap 0 hAl).2 hFix
      exact ih (refineModeList fns ml) hAl' (by omega)

/-- Fixed-point characterization: at any fixed point `ml` of `refineModeList fns`,
    every function `i` is either `fnBorrowSafe` OR has already been demoted to all-`.owned`. -/
theorem fixedpoint_safe_or_allOwned (fns : FnList) (ml : ModeList) :
    ∀ (idx : Nat) (modes : ModeMap),
      refineModeListAux modes idx fns ml = ml →
      ModeListAligned fns ml →
      ∀ k fn ms, fns[k]? = some fn → ml[k]? = some ms →
        fnBorrowSafe modes (idx + k) fn = true ∨
        ms = List.replicate fn.params.length ParamMode.owned := by
  induction fns generalizing ml with
  | nil =>
    intro _ _ _ _ k _ _ hF _
    cases k <;> simp at hF
  | cons fn fns ih =>
    intro idx modes hFix hAl k fn' ms hF hM
    cases ml with
    | nil => cases hAl
    | cons mHead mTail =>
      rcases hAl with ⟨hLen, hRest⟩
      simp only [refineModeListAux, List.cons.injEq] at hFix
      rcases hFix with ⟨hHeadFix, hTailFix⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hF hM
        subst hF; subst hM
        cases hSafe : fnBorrowSafe modes idx fn with
        | true => exact Or.inl rfl
        | false =>
          simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at hHeadFix
          exact Or.inr hHeadFix.symm
      | succ k =>
        simp only [List.getElem?_cons_succ] at hF hM
        have hRec := ih mTail (idx + 1) modes hTailFix hRest k fn' ms hF hM
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRec

/-- Helper: `ModeListAligned` implies `fns.length = ml.length`. -/
theorem modeListAligned_length :
    ∀ {fns : FnList} {ml : ModeList}, ModeListAligned fns ml → fns.length = ml.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hRest⟩ => congrArg Nat.succ (modeListAligned_length hRest)

/-- Monotonicity of `checkStmt` / `checkStmts` when switching callee modes from all-owned to
    any length-compatible `modes` under `BorrowEnv.empty`: if a function is locally valid
    under `allOwnedModes`, it remains valid under ANY length-compatible `modes` when its own
    parameters are all-`.owned`! -/
theorem argsRespectCalleeModes_of_allOwned {B : BorrowEnv} {argVars : List VarId}
    {m1 m2 : List ParamMode}
    (hLen : m1.length = m2.length)
    (hAllOwned : m1 = List.replicate m1.length ParamMode.owned)
    (hResp : argsRespectCalleeModes B argVars m1 = true) :
    argsRespectCalleeModes B argVars m2 = true := by
  induction argVars generalizing m1 m2 with
  | nil =>
    cases m1 with
    | nil =>
      cases m2 with
      | nil => rfl
      | cons _ _ => simp at hLen
    | cons _ _ => simp [argsRespectCalleeModes] at hResp
  | cons a as ih =>
    cases m1 with
    | nil => simp [argsRespectCalleeModes] at hResp
    | cons x xs =>
      cases m2 with
      | nil => simp at hLen
      | cons y ys =>
        simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at hAllOwned
        rcases hAllOwned with ⟨hx, hxs⟩
        subst hx
        simp only [argsRespectCalleeModes, Bool.and_eq_true] at hResp ⊢
        rcases hResp with ⟨hH, hT⟩
        constructor
        · cases hBa : B a with
          | false => rfl
          | true => simp [hBa] at hH
        · exact ih (by simpa using hLen) hxs hT

theorem checkStmt_of_allOwned (fns : FnList) (ml : ModeList)
    (hAl : ModeListAligned fns ml) :
    (∀ (B : BorrowEnv) (s : Stmt) (B' : BorrowEnv),
      checkStmt (allOwnedModes fns.toProgram) B s = some B' →
      checkStmt ml.toModeMap B s = some B') ∧
    (∀ (B : BorrowEnv) (ss : List Stmt) (B' : BorrowEnv),
      checkStmts (allOwnedModes fns.toProgram) B ss = some B' →
      checkStmts ml.toModeMap B ss = some B') := by
  have hLenMode : ∀ fid, (allOwnedModes fns.toProgram fid).length = (ml.toModeMap fid).length := by
    intro fid
    unfold allOwnedModes FnList.toProgram ModeList.toModeMap
    have hLenF := modeListAligned_length hAl
    by_cases hLt : fid < fns.length
    · have hLtM : fid < ml.length := by rw [← hLenF]; exact hLt
      rw [List.getElem?_eq_getElem hLt, List.getElem?_eq_getElem hLtM]
      simp only [Option.getD_some, List.length_replicate]
      have hElem : ∀ (fs : FnList) (ms : ModeList) (k : Nat) (hk1 : k < fs.length) (hk2 : k < ms.length),
          ModeListAligned fs ms → ms[k].length = fs[k].params.length := by
        intro fs
        induction fs with
        | nil => intro _ _ hk1 _ _; cases hk1
        | cons f fs ih =>
          intro ms k hk1 hk2 hA
          cases ms with
          | nil => cases hA
          | cons m ms =>
            cases k with
            | zero => exact hA.1
            | succ k => exact ih ms k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2) hA.2
      exact (hElem fns ml fid hLt hLtM hAl).symm
    · have hGeF : fns.length ≤ fid := Nat.le_of_not_lt hLt
      have hGeM : ml.length ≤ fid := by rw [← hLenF]; exact hGeF
      rw [List.getElem?_eq_none hGeF, List.getElem?_eq_none hGeM]
      rfl
  have hAllRep : ∀ fid, allOwnedModes fns.toProgram fid =
      List.replicate (allOwnedModes fns.toProgram fid).length ParamMode.owned := by
    intro fid
    unfold allOwnedModes
    cases fns.toProgram fid <;> simp
  have hGo : ∀ (n : Nat),
      (∀ (s : Stmt), sizeOf s ≤ n → ∀ (B B' : BorrowEnv),
        checkStmt (allOwnedModes fns.toProgram) B s = some B' →
        checkStmt ml.toModeMap B s = some B') ∧
      (∀ (ss : List Stmt), sizeOf ss ≤ n → ∀ (B B' : BorrowEnv),
        checkStmts (allOwnedModes fns.toProgram) B ss = some B' →
        checkStmts ml.toModeMap B ss = some B') := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s hs => by cases s <;> simp at hs, fun ss hss => by cases ss <;> simp at hss⟩
    | succ n ih =>
      rcases ih with ⟨ihS, ihL⟩
      refine ⟨?_, ?_⟩
      · intro s hs B B' h
        cases s with
        | letConst _ _ => exact h
        | letCopy _ _ => exact h
        | letReadScalar _ _ => exact h
        | letReadTag _ _ => exact h
        | letReadField _ _ _ => exact h
        | letBinOp _ _ _ _ => exact h
        | letAlloc _ _ _ _ => exact h
        | rcDup _ => exact h
        | rcDrop _ => exact h
        | letIsUnique _ _ => exact h
        | mutateScalar _ _ => exact h
        | ite cond tBranch fBranch =>
          simp only [Stmt.ite.sizeOf_spec] at hs
          simp only [checkStmt] at h ⊢
          cases hT : checkStmts (allOwnedModes fns.toProgram) B tBranch with
          | none => simp [hT] at h
          | some Bt =>
            cases hF : checkStmts (allOwnedModes fns.toProgram) B fBranch with
            | none => simp [hT, hF] at h
            | some Bf =>
              simp only [hT, hF] at h
              rw [ihL tBranch (by omega) B Bt hT, ihL fBranch (by omega) B Bf hF]
              exact h
        | call dst callee argVars =>
          simp only [checkStmt] at h ⊢
          cases hR : argsRespectCalleeModes B argVars (allOwnedModes fns.toProgram callee) with
          | false => simp [hR] at h
          | true =>
            simp only [hR, ↓reduceIte] at h
            have hR' := argsRespectCalleeModes_of_allOwned (hLenMode callee) (hAllRep callee) hR
            simp only [hR', ↓reduceIte]
            exact h
      · intro ss hss B B' h
        cases ss with
        | nil => exact h
        | cons s rest =>
          simp only [List.cons.sizeOf_spec] at hss
          simp only [checkStmts] at h ⊢
          cases h1 : checkStmt (allOwnedModes fns.toProgram) B s with
          | none => simp [h1] at h
          | some B1 =>
            simp only [h1] at h
            rw [ihS s (by omega) B B1 h1]
            exact ihL rest (by omega) B1 B' h
  exact ⟨fun B s B' h => (hGo (sizeOf s)).1 s (Nat.le_refl _) B B' h,
         fun B ss B' h => (hGo (sizeOf ss)).2 ss (Nat.le_refl _) B B' h⟩

/-- Whole-program GFP Inference Soundness Theorem:
    For any program `fns` whose baseline all-owned IR is well-formed (`ProgramBorrowSafe fns.toProgram (allOwnedModes fns.toProgram)`),
    the computable GFP pass `inferBorrowModes fns` ALWAYS terminates and produces a
    calling-convention `ModeList` satisfying `ProgramBorrowSafe`! -/
theorem inferBorrowModes_sound (fns : FnList)
    (hBaseline : ProgramBorrowSafe fns.toProgram (allOwnedModes fns.toProgram)) :
    ProgramBorrowSafe fns.toProgram (inferBorrowModes fns).toModeMap := by
  have hInitAl := initAllBorrowed_aligned fns
  have ⟨hFix, hResAl⟩ :=
    gfpIter_fixedpoint fns (totalBorrowed (initAllBorrowed fns) + 1) (initAllBorrowed fns)
      hInitAl (Nat.lt_succ_self _)
  intro fnId fn hFn
  have hLenEq := modeListAligned_length hResAl
  have hLt : fnId < fns.length := by
    unfold FnList.toProgram at hFn
    cases hDec : decide (fnId < fns.length) with
    | true => exact of_decide_eq_true hDec
    | false =>
      have hGe : fns.length ≤ fnId := Nat.le_of_not_lt (of_decide_eq_false hDec)
      rw [List.getElem?_eq_none hGe] at hFn
      cases hFn
  have hLtM : fnId < (inferBorrowModes fns).length := by unfold inferBorrowModes; rw [← hLenEq]; exact hLt
  have hMs : (inferBorrowModes fns)[fnId]? = some (inferBorrowModes fns)[fnId] :=
    List.getElem?_eq_getElem hLtM
  have hOr := fixedpoint_safe_or_allOwned fns (inferBorrowModes fns) 0
    (inferBorrowModes fns).toModeMap hFix hResAl fnId fn (inferBorrowModes fns)[fnId] hFn hMs
  simp only [Nat.zero_add] at hOr
  rcases hOr with hSafe | hAllOwn
  · exact hSafe
  · -- Function was demoted to all-`.owned`; lift baseline safety via `checkStmt_of_allOwned`!
    have hBaseFn := hBaseline fnId fn hFn
    unfold fnBorrowSafe at hBaseFn ⊢
    have hMapEq : (inferBorrowModes fns).toModeMap fnId =
                  List.replicate fn.params.length ParamMode.owned := by
      unfold ModeList.toModeMap
      rw [hMs]
      exact hAllOwn
    have hAllEq : allOwnedModes fns.toProgram fnId =
                  List.replicate fn.params.length ParamMode.owned := by
      unfold allOwnedModes
      rw [hFn]
    rw [hMapEq]
    rw [hAllEq] at hBaseFn
    simp only [List.length_replicate, ↓reduceIte] at hBaseFn ⊢
    cases hChk : checkStmts (allOwnedModes fns.toProgram)
        (initBorrowEnv fn.params (List.replicate fn.params.length ParamMode.owned)) fn.body with
    | none => simp [hChk] at hBaseFn
    | some Bexit =>
      rw [hChk] at hBaseFn
      have hChk' := (checkStmt_of_allOwned fns (inferBorrowModes fns) hResAl).2 _ _ _ hChk
      rw [hChk']
      exact hBaseFn

/-! ## Part 6: Master Soundness Theorem & Exact RC-Op Elision Savings -/

/-- Master Soundness Theorem for Perceus Borrowed-Parameter Calling Convention & RC Elision:
    Given any baseline-valid program `fns`, let `modes := (inferBorrowModes fns).toModeMap`
    be the automatically inferred borrowed-parameter calling convention. Then for any
    top-level call to `fnId` with well-formed heap `h`, fresh counter `nf`, and live
    non-aliasing arguments `argVals` (satisfying `CallPrecond` at every nested call):
    1. **Value Equivalence**: The borrowed calling convention returns the exact same `Val`
       as the all-owned calling convention.
    2. **Exact Final-Heap & RC Equivalence**: Every heap slot `id` has the exact same
       cell (identical tag, fields, scalar, liveness, AND exact reference count `rc`!).
    3. **Well-Formedness & Allocator Preservation**: Both output heaps are well-formed
       and `nfB' = nfO'`.
    4. **Exact RC-Op Elision Savings**: There exists `k ≥ countBorrowedPtrs argVals (modes fnId)`
       such that the borrowed execution saves EXACTLY `k` `dup`s and `k` `drop`s
       (`totalOps_owned = totalOps_borrowed + 2 * k`, zero leaks, exact 1-to-1 pair elision). -/
theorem perceus_borrowed_param_rc_elision_master_sound
    (fns : FnList)
    (hBaseline : ProgramBorrowSafe fns.toProgram (allOwnedModes fns.toProgram))
    (hAllLive : ∀ h env fid argVars argVals,
      fns.toProgram fid ≠ none → h.wf → evalArgs env argVars = some argVals →
      CallPrecond h argVals ((inferBorrowModes fns).toModeMap fid))
    (fuel : Nat) (h : Heap) (nf : ObjId) (fnId : FnId) (argVals : List Val)
    (hwf : h.wf)
    (hFresh : ∀ id, id ≥ nf → h id = none)
    (hPre : CallPrecond h argVals ((inferBorrowModes fns).toModeMap fnId)) :
    let modes := (inferBorrowModes fns).toModeMap
    match evalCall fns.toProgram modes fuel h nf RcStats.zero fnId argVals,
          evalCall fns.toProgram (allOwnedModes fns.toProgram) fuel h nf RcStats.zero fnId argVals with
    | .ok (vB, hB', nfB', sB'), .ok (vO, hO', nfO', sO') =>
      vB = vO ∧
      (∀ id, hB' id = hO' id) ∧
      hB'.wf ∧
      nfB' = nfO' ∧
      ∃ k : Nat,
        k ≥ countBorrowedPtrs argVals (modes fnId) ∧
        sO'.dupCount = sB'.dupCount + k ∧
        sO'.dropCount = sB'.dropCount + k ∧
        sO'.totalOps = sB'.totalOps + 2 * k
    | .err, .err => True
    | .outOfFuel, .outOfFuel => True
    | _, _ => False := by
  have hProgSafe := inferBorrowModes_sound fns hBaseline
  have hBisim := (interproc_shift_bisim fns.toProgram (inferBorrowModes fns).toModeMap
    hProgSafe hAllLive fuel).2.2
    ShiftMap.zero h h nf nf RcStats.zero RcStats.zero fnId argVals
    (HeapShifted.refl hwf) rfl
    (fun id hGe => ⟨hFresh id hGe, rfl⟩)
    (fun _ _ _ hPos => by simp [ShiftMap.zero] at hPos)
    hPre
  cases hCB : evalCall fns.toProgram (inferBorrowModes fns).toModeMap fuel h nf RcStats.zero fnId argVals <;>
  cases hCO : evalCall fns.toProgram (allOwnedModes fns.toProgram) fuel h nf RcStats.zero fnId argVals <;>
  simp only [hCB, hCO] at hBisim ⊢
  · rcases hBisim with ⟨hV, hS', hNf', _, _, k, hkGe, hDup, hDrop, _, _, _, _⟩
    refine ⟨hV, HeapShifted.eq_of_zero hS', HeapShifted.wf_bor hS', hNf', k, hkGe, ?_, ?_, ?_⟩
    · simp [RcStats.zero] at hDup; exact hDup
    · simp [RcStats.zero] at hDrop; exact hDrop
    · simp [RcStats.zero] at hDup hDrop
      unfold RcStats.totalOps
      omega
  all_goals exact hBisim

/-! ## Part 7: Concrete Negative-Control Counterexample / Refutation Theorems -/

/-- Helper heap with a single live cell at `id = 0` with `rc = 1` and `scalar = 42`. -/
def testHeap1 : Heap :=
  allocCell Heap.empty 0 7 [] 42

theorem testHeap1_wf : testHeap1.wf :=
  allocCell_wf (fun _ _ h => by cases h) 0 7 [] 42

/-- **Negative Control 1 (Uniqueness-Check Sensitivity)**:
    If a callee executes `letIsUnique` (`rc == 1`) on a borrowed parameter, eliding the
    caller's `dup` changes `rc` from `2` (owned) to `1` (borrowed).
    Result: borrowed returns `Val.scalar 1` (`true`), while owned returns `Val.scalar 0` (`false`).
    Therefore, `letIsUnique` MUST force the parameter to be `.owned` (and `fnBorrowSafe` rejects it). -/
def progUniq : Program := fun f =>
  if f = 0 then
    some {
      params := [0]
      body   := [.letIsUnique 1 0]
      retVar := 1
    }
  else none

def modesBorrowed0 : ModeMap := fun f => if f = 0 then [.borrowed] else []

theorem neg_control_1_uniqueness_check_breaks_elision :
    fnBorrowSafe modesBorrowed0 0 { params := [0], body := [.letIsUnique 1 0], retVar := 1 } = false ∧
    ∃ (vB vO : Val) (hB' hO' : Heap) (nfB' nfO' : ObjId) (sB' sO' : RcStats),
      evalCall progUniq modesBorrowed0 10 testHeap1 1 RcStats.zero 0 [.ptr 0] =
        .ok (vB, hB', nfB', sB') ∧
      evalCall progUniq (allOwnedModes progUniq) 10 testHeap1 1 RcStats.zero 0 [.ptr 0] =
        .ok (vO, hO', nfO', sO') ∧
      vB ≠ vO := by
  refine ⟨rfl, .scalar 1, .scalar 0, testHeap1, dropHeap (dupHeap testHeap1 0) 0,
          1, 1, RcStats.zero, { dupCount := 1, dropCount := 1 }, rfl, rfl, by decide⟩

/-- **Negative Control 2 (Callee Drops Borrowed Parameter -> Use-After-Free)**:
    If a callee executes `rcDrop` on a borrowed parameter, eliding the caller's `dup`
    causes `rcDrop` to drop `rc` from `1` to `0` (`alive = false`, deallocated / UAF!),
    whereas the owned calling convention leaves the cell live with `rc = 1` (`alive = true`).
    Therefore, `rcDrop` on a borrowed parameter MUST be rejected. -/
def progDrop : Program := fun f =>
  if f = 0 then
    some {
      params := [0]
      body   := [.rcDrop 0, .letReadScalar 1 0]
      retVar := 1
    }
  else none

theorem neg_control_2_callee_drop_on_borrowed_param_uaf :
    fnBorrowSafe modesBorrowed0 0 { params := [0], body := [.rcDrop 0, .letReadScalar 1 0], retVar := 1 } = false ∧
    evalCall progDrop modesBorrowed0 10 testHeap1 1 RcStats.zero 0 [.ptr 0] = .err ∧
    ∃ (hO' : Heap) (nfO' : ObjId) (sO' : RcStats),
      evalCall progDrop (allOwnedModes progDrop) 10 testHeap1 1 RcStats.zero 0 [.ptr 0] =
        .ok (.scalar 42, hO', nfO', sO') := by
  exact ⟨rfl, rfl, dropHeap (dropHeap (dupHeap testHeap1 0) 0) 0, 1,
         { dupCount := 1, dropCount := 2 }, rfl⟩

/-- **Negative Control 3 (Escaping Return Value -> RC Deficit / UAF)**:
    If a callee returns its borrowed parameter directly (`retVar = 0`) without `dup`,
    and the caller subsequently drops its own reference, under borrowed elision the
    returned object is freed (`rc = 0`, `readScalar = none`), whereas under an owned
    callee that retains/returns ownership without dropping its parameter, `rc` stays `1`.
    `fnBorrowSafe` explicitly rejects returning a borrowed variable! -/
def fnEscapeRet : FnDef := {
  params := [0]
  body   := []
  retVar := 0
}

theorem neg_control_3_escaping_return_rejected_and_uaf :
    fnBorrowSafe modesBorrowed0 0 fnEscapeRet = false ∧
    let hAfterBor := dropHeap testHeap1 0
    let hAfterOwn := dropHeap (dupHeap testHeap1 0) 0
    readScalar hAfterBor 0 = none ∧
    readScalar hAfterOwn 0 = some 42 := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Negative Control 4 (Heap Store Escape -> RC Deficit)**:
    If a callee stores a borrowed parameter into a newly allocated heap cell via `letAlloc`
    without first `dup`ping it, `fnBorrowSafe` rejects the function. If elided anyway,
    the stored child pointer has `rc = 1` instead of `rc = 2` (an RC deficit that causes
    use-after-free as soon as the caller drops its reference). -/
def fnHeapEscape : FnDef := {
  params := [0]
  body   := [.letConst 1 99, .letAlloc 2 1 [0] 1, .letConst 3 0]
  retVar := 3
}

theorem neg_control_4_heap_store_escape_rejected_and_rc_deficit :
    fnBorrowSafe modesBorrowed0 0 fnHeapEscape = false ∧
    let hBorStore := allocCell testHeap1 1 1 [some 0] 99
    let hOwnStore := allocCell (dupHeap testHeap1 0) 1 1 [some 0] 99
    readScalar (dropHeap hBorStore 0) 0 = none ∧
    readScalar (dropHeap hOwnStore 0) 0 = some 42 := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Negative Control 5 (Borrowed/Owned Argument Aliasing Breaks Elision)**:
    Even when a function `f(borrowed x, owned y)` passes `fnBorrowSafe` statically
    (because `f` only tests `isUnique` on its `.owned` parameter `y`, NOT on `x`),
    calling `f(p, p)` where `x` and `y` alias the SAME object `p` violates `BorrowOwnedDisjoint`:
    - Under `[.borrowed, .owned]`, `dup` is run once (`rc = 2`), then `rcDrop y` drops `rc` to `1`,
      so `letIsUnique dst y` returns `1` (`true`)!
    - Under `[.owned, .owned]`, `dup` is run twice (`rc = 3`), then `rcDrop y` drops `rc` to `2`,
      so `letIsUnique dst y` returns `0` (`false`)!
    This proves `BorrowOwnedDisjoint` is strictly necessary for soundness! -/
def fnAliasTest : FnDef := {
  params := [0, 1]
  body   := [.rcDrop 1, .letIsUnique 2 1]
  retVar := 2
}

def progAlias : Program := fun f => if f = 0 then some fnAliasTest else none
def modesBorOwn : ModeMap := fun f => if f = 0 then [.borrowed, .owned] else []

theorem neg_control_5_borrowed_owned_alias_uniqueness_mismatch :
    fnBorrowSafe modesBorOwn 0 fnAliasTest = true ∧
    ¬ BorrowOwnedDisjoint [.ptr 0, .ptr 0] [.borrowed, .owned] ∧
    ∃ (vB vO : Val) (hB' hO' : Heap) (nfB' nfO' : ObjId) (sB' sO' : RcStats),
      evalCall progAlias modesBorOwn 10 testHeap1 1 RcStats.zero 0 [.ptr 0, .ptr 0] =
        .ok (vB, hB', nfB', sB') ∧
      evalCall progAlias (allOwnedModes progAlias) 10 testHeap1 1 RcStats.zero 0 [.ptr 0, .ptr 0] =
        .ok (vO, hO', nfO', sO') ∧
      vB ≠ vO := by
  refine ⟨rfl, ?_, .scalar 1, .scalar 0,
          dropHeap (dropHeap (dupHeap testHeap1 0) 0) 0,
          dropHeap (dropHeap (dropHeap (dupHeap (dupHeap testHeap1 0) 0) 0) 0) 0,
          1, 1,
          { dupCount := 1, dropCount := 2 }, { dupCount := 2, dropCount := 3 },
          rfl, rfl, by decide⟩
  intro hDisj
  exact hDisj 0 1 0 rfl rfl rfl rfl

/-! ## Part 8: Zero-Trust `#print axioms` Verification -/

#print axioms perceus_borrowed_param_rc_elision_master_sound
#print axioms inferBorrowModes_sound
#print axioms interproc_shift_bisim
#print axioms neg_control_1_uniqueness_check_breaks_elision
#print axioms neg_control_2_callee_drop_on_borrowed_param_uaf
#print axioms neg_control_3_escaping_return_rejected_and_uaf
#print axioms neg_control_4_heap_store_escape_rejected_and_rc_deficit
#print axioms neg_control_5_borrowed_owned_alias_uniqueness_mismatch

end ZedVerify.PerceusBorrowedParamRcElisionSound
