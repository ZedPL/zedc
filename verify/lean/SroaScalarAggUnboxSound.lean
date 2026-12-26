/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  SROA / FIP Aggregate Scalar Unboxing and Exact Perceus RC Balance Conservation
  Across Field Projections

  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed` (fail-closed escape analysis,
      RC-aware SROA box elimination, and `@cryptosafe` skip invariant)
    - `zed/selfhost/stage1_driver/ir_opt_sroa_rc.zed` (`SroaRcPlan`, deferred field drops,
      and non-BigInt scalar field classification)
    - `zed/selfhost/stage1_driver/ir_opt_sroa_fip_helpers.zed` (unique-owner FIP inline
      field stealing and zero-branch ownership transfer)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SroaScalarAggUnboxSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Perceus Heap Model & Exact RC Primitives**:
       - Concrete separation between unboxed scalars (`Val.scalar`), unit (`Val.unit`),
         and RC-managed heap pointers (`Val.ptr`).
       - Exact Perceus reference-counting operations (`rcDup`, `rcDropLeaf`, `dupVal`,
         `dropVal`, `dropVals`, `alloc`, `rcDropBox`) with explicit trap (`none`)
         semantics on use-after-free or double-free.
       - Algebraic RC cancellation (`rcDup_rcDropLeaf_cancel`, `dupVal_dropVal_cancel`)
         and commutativity on distinct and sufficiently-counted addresses.

    2. **FIP Field Stealing Algebraic Equivalence**:
       - Proof that `dupVal v_i` followed by `dropVals fs` on a live field list `fs`
         with `fs[i]? = some v_i` is semantically identical to `dropVals (fs.eraseIdx i)`
         (`dupVal_dropVals_eraseIdx`), justifying zero-`rcDup` FIP field stealing on
         uniquely-owned (`rc = 1`) aggregates—even when sibling fields alias `v_i`.

    3. **Exact Perceus Reference-Count Balance Conservation**:
       - Formal global RC accounting invariant `RcBalanced h live env`:
         every live heap object `a` has `obj.rc = rootRefs live env a + heapFieldRefs h a`
         with `obj.rc ≥ 1`, and every freed/unallocated cell has zero incoming root or
         heap-field references (no dangling pointers, no leaks).
       - Step-by-step conservation theorems proving `RcBalanced` is preserved across
         `allocBox`, scalar `projField`, RC `projField`, `dropLeafVar`, and unique-box
         scalar unboxing (`rcBalanced_freeUniqueBox_unbox_step`).

    4. **SROA Aggregate Scalar Unboxing Pass & Full Multi-Step Bisimulation**:
       - Concrete Low-ZIR-style instruction set (`SroaOp`), fail-closed escape/uniqueness/
         `@cryptosafe` eligibility checker (`sroaRegionEligible`), and unboxing pass
         (`sroaUnboxFunc`) replacing a non-escaping aggregate box with scalarized field
         registers `slotVars`.
       - Exact heap-erasure simulation relation (`SroaInv`) and arbitrary-length
         multi-step bisimulation (`sroa_unbox_prog_bisimulation`) proving:
           * Zero heap allocation for the unboxed aggregate (`hU.cells a_box = none`).
           * Bit-identical observable register values at every step.
           * Identical child/non-box heap cells and exact reference counts at every step.
           * Total heap equality (`hB.cells = hU.cells`) and zero-leak equivalence
             (`ZeroLeak hB ↔ ZeroLeak hU`) after box consumption (`dropBox` or `stealField`).
       - Fail-closed `@cryptosafe` and eligibility-gate syntactic identity theorems.

    5. **Constructive Negative Controls & Master Theorem**:
       - Six constructive counterexample/refutation theorems proving that relaxing
         uniqueness (aliased `rc = 2` box), omitting `rcDup` on RC projection, omitting
         deferred drops on unboxing, omitting sibling drops on FIP steal, bypassing
         `@cryptosafe`, or unboxing an escaping box breaks soundness.
       - Master theorem `sroa_scalar_agg_unbox_rc_master_sound` with `#print axioms`
         verification restricted strictly to standard Lean kernel axioms.
-/

namespace ZedVerify.SroaScalarAggUnboxSound

-- ============================================================================
-- Section 1: Identifiers, Values, Perceus Heap Model & Exact RC Primitives
-- ============================================================================

abbrev VarId := Nat
abbrev Addr := Nat
abbrev FieldIdx := Nat

/-- Concrete runtime values distinguishing unboxed scalars from RC-managed heap pointers. -/
inductive Val where
  | scalar (n : Int)
  | ptr (a : Addr)
  | unit
  deriving DecidableEq, Repr

/-- Returns `true` iff `v` is an RC-managed heap pointer. -/
def Val.isHeapPtr : Val → Bool
  | .ptr _ => true
  | _ => false

/-- Extracts the heap address of a pointer value, if any. -/
def Val.addr? : Val → Option Addr
  | .ptr a => some a
  | _ => none

/-- A heap-allocated Perceus cell.
    `rc = 0` denotes an invalid/freed header; live cells satisfy `rc ≥ 1`,
    with `rc = 1` denoting unique (FIP-reusable) ownership.
    Leaf RC objects (e.g., BigInt, Str) have `fields = []`; aggregate boxes have `fields`. -/
structure HeapObj where
  rc : Nat
  fields : List Val
  deriving DecidableEq, Repr

/-- Perceus heap with monotone fresh-address watermark `nextAddr`. -/
structure Heap where
  cells : Addr → Option HeapObj
  nextAddr : Addr

/-- Empty Perceus heap with zero live allocations. -/
def Heap.empty : Heap :=
  { cells := fun _ => none, nextAddr := 0 }

/-- Freshness invariant: no cell is allocated at or above `nextAddr`. -/
def Heap.Fresh (h : Heap) : Prop :=
  ∀ a, h.nextAddr ≤ a → h.cells a = none

/-- Zero-leak predicate: every heap cell is freed (`none`). -/
def Heap.ZeroLeak (h : Heap) : Prop :=
  ∀ a, h.cells a = none

/-- Well-formed heap: fresh watermark and no live cell field points at or above `nextAddr`. -/
def Heap.WellFormed (h : Heap) : Prop :=
  h.Fresh ∧ ∀ c obj, h.cells c = some obj → ∀ x, h.nextAddr ≤ x → .ptr x ∉ obj.fields

/-- Update a single heap cell. -/
def Heap.setCell (h : Heap) (a : Addr) (v : Option HeapObj) : Heap :=
  { h with cells := fun x => if x = a then v else h.cells x }

/-- Free a single heap cell (setting it to `none`). -/
def Heap.freeCell (h : Heap) (a : Addr) : Heap :=
  h.setCell a none

/-- Allocate a fresh uniquely-owned (`rc = 1`) aggregate box with fields `fs`. -/
def Heap.alloc (h : Heap) (fs : List Val) : Heap × Addr :=
  let a := h.nextAddr
  let h' : Heap :=
    { cells := fun x => if x = a then some { rc := 1, fields := fs } else h.cells x
      nextAddr := a + 1 }
  (h', a)

/-- Perceus `rcDup` on a live heap address `a`. Traps (`none`) on use-after-free. -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some obj =>
      if obj.rc = 0 then none
      else some (h.setCell a (some { obj with rc := obj.rc + 1 }))
  | none => none

/-- Perceus `rcDrop` on a leaf/child heap address `a`.
    Decrements `rc`; frees the cell if `rc = 1`; traps (`none`) on double-free / UAF. -/
def Heap.rcDropLeaf (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some obj =>
      if obj.rc = 0 then none
      else if obj.rc = 1 then some (h.freeCell a)
      else some (h.setCell a (some { obj with rc := obj.rc - 1 }))
  | none => none

/-- Value-level Perceus `dup`: no-op on scalars/unit, `rcDup` on heap pointers. -/
def dupVal (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .ptr a => h.rcDup a
  | .scalar _ => some h
  | .unit => some h

/-- Value-level Perceus `drop`: no-op on scalars/unit, `rcDropLeaf` on heap pointers. -/
def dropVal (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .ptr a => h.rcDropLeaf a
  | .scalar _ => some h
  | .unit => some h

/-- Sequentially drop a list of field values. -/
def dropVals (h : Heap) : List Val → Option Heap
  | [] => some h
  | v :: vs =>
      match dropVal h v with
      | some h' => dropVals h' vs
      | none => none

/-- Perceus `rcDrop` on an aggregate box at `a`:
    - If `rc > 1`, decrements `rc` by 1 without touching children.
    - If `rc = 1`, frees the box cell and drops every field value in `obj.fields`.
    - Otherwise traps (`none`). -/
def Heap.rcDropBox (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some obj =>
      if obj.rc = 0 then none
      else if obj.rc = 1 then dropVals (h.freeCell a) obj.fields
      else some (h.setCell a (some { obj with rc := obj.rc - 1 }))
  | none => none

-- ============================================================================
-- Section 2: Basic Heap Cell & RC Cancellation / Commutativity Lemmas
-- ============================================================================

@[simp] theorem setCell_eq (h : Heap) (a : Addr) (v : Option HeapObj) :
    (h.setCell a v).cells a = v := by
  simp [Heap.setCell]

@[simp] theorem setCell_ne (h : Heap) (a b : Addr) (v : Option HeapObj) (hne : b ≠ a) :
    (h.setCell a v).cells b = h.cells b := by
  simp [Heap.setCell, hne]

@[simp] theorem freeCell_eq (h : Heap) (a : Addr) :
    (h.freeCell a).cells a = none := by
  simp [Heap.freeCell, Heap.setCell]

@[simp] theorem freeCell_ne (h : Heap) (a b : Addr) (hne : b ≠ a) :
    (h.freeCell a).cells b = h.cells b := by
  simp [Heap.freeCell, Heap.setCell, hne]

theorem setCell_setCell_same (h : Heap) (a : Addr) (v1 v2 : Option HeapObj) :
    (h.setCell a v1).setCell a v2 = h.setCell a v2 := by
  cases h with
  | mk cells next =>
    simp only [Heap.setCell, Heap.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a <;> simp [hxa]

theorem setCell_same_cancel (h : Heap) (a : Addr) :
    h.setCell a (h.cells a) = h := by
  cases h with
  | mk cells next =>
    simp only [Heap.setCell, Heap.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a <;> simp [hxa]

theorem setCell_comm (h : Heap) (a b : Addr) (va vb : Option HeapObj) (hne : a ≠ b) :
    (h.setCell a va).setCell b vb = (h.setCell b vb).setCell a va := by
  cases h with
  | mk cells next =>
    simp only [Heap.setCell, Heap.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · subst hxa; exact False.elim (hne hxb)
    · simp [hxa, hne]
    · simp [hxb, Ne.symm hne]
    · simp [hxa, hxb]

theorem setCell_nextAddr (h : Heap) (a : Addr) (v : Option HeapObj) :
    (h.setCell a v).nextAddr = h.nextAddr := rfl

theorem alloc_fresh (h : Heap) (fs : List Val) (hf : h.Fresh) :
    (h.alloc fs).1.Fresh := by
  intro a ha
  change h.nextAddr + 1 ≤ a at ha
  have hne : a ≠ h.nextAddr := Nat.ne_of_gt ha
  change (if a = h.nextAddr then some { rc := 1, fields := fs } else h.cells a) = none
  simp only [hne, ↓reduceIte]
  exact hf a (Nat.le_of_succ_le ha)

theorem rcDup_preserves_fresh (h h' : Heap) (a : Addr) (hf : h.Fresh)
    (hdup : h.rcDup a = some h') : h'.Fresh := by
  unfold Heap.rcDup at hdup
  cases hcell : h.cells a with
  | none => simp [hcell] at hdup
  | some obj =>
    simp only [hcell] at hdup
    split at hdup
    · contradiction
    · injection hdup with hEq
      subst hEq
      intro x hx
      have hne : x ≠ a := by
        intro hxa; subst hxa
        have := hf x hx
        rw [this] at hcell
        contradiction
      simp [Heap.setCell, hne, hf x hx]

theorem rcDup_nextAddr (h h' : Heap) (a : Addr) (hdup : h.rcDup a = some h') :
    h'.nextAddr = h.nextAddr := by
  unfold Heap.rcDup at hdup
  cases hcell : h.cells a with
  | none => simp [hcell] at hdup
  | some obj =>
    simp only [hcell] at hdup
    split at hdup
    · contradiction
    · injection hdup with hEq; subst hEq; rfl

theorem rcDropLeaf_preserves_fresh (h h' : Heap) (a : Addr) (hf : h.Fresh)
    (hdrop : h.rcDropLeaf a = some h') : h'.Fresh := by
  unfold Heap.rcDropLeaf at hdrop
  cases hcell : h.cells a with
  | none => simp [hcell] at hdrop
  | some obj =>
    simp only [hcell] at hdrop
    split at hdrop
    · contradiction
    · split at hdrop
      · injection hdrop with hEq
        subst hEq
        intro x hx
        by_cases hxa : x = a
        · subst hxa; simp [Heap.freeCell, Heap.setCell]
        · simp [Heap.freeCell, Heap.setCell, hxa, hf x hx]
      · injection hdrop with hEq
        subst hEq
        intro x hx
        have hne : x ≠ a := by
          intro hxa; subst hxa
          have := hf x hx
          rw [this] at hcell
          contradiction
        simp [Heap.setCell, hne, hf x hx]

theorem rcDropLeaf_nextAddr (h h' : Heap) (a : Addr) (hdrop : h.rcDropLeaf a = some h') :
    h'.nextAddr = h.nextAddr := by
  unfold Heap.rcDropLeaf at hdrop
  cases hcell : h.cells a with
  | none => simp [hcell] at hdrop
  | some obj =>
    simp only [hcell] at hdrop
    split at hdrop
    · contradiction
    · split at hdrop
      · injection hdrop with hEq; subst hEq; rfl
      · injection hdrop with hEq; subst hEq; rfl

theorem dupVal_preserves_wellFormed (h h' : Heap) (v : Val) (hwf : h.WellFormed)
    (hdup : dupVal h v = some h') : h'.WellFormed ∧ h'.nextAddr = h.nextAddr := by
  cases v with
  | scalar _ => simp [dupVal] at hdup; subst hdup; exact ⟨hwf, rfl⟩
  | unit => simp [dupVal] at hdup; subst hdup; exact ⟨hwf, rfl⟩
  | ptr a =>
    have hnext := rcDup_nextAddr h h' a hdup
    have hfr := rcDup_preserves_fresh h h' a hwf.1 hdup
    refine ⟨⟨hfr, ?_⟩, hnext⟩
    unfold dupVal Heap.rcDup at hdup
    cases hca : h.cells a with
    | none => simp [hca] at hdup
    | some obja =>
      simp only [hca] at hdup
      split at hdup
      · contradiction
      · injection hdup with hEq; subst hEq
        intro c obj hcc x hx
        by_cases hca' : c = a
        · subst hca'
          simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
          exact hwf.2 c obja hca x hx
        · rw [setCell_ne h a c _ hca'] at hcc
          exact hwf.2 c obj hcc x hx

theorem dropVal_preserves_wellFormed (h h' : Heap) (v : Val) (hwf : h.WellFormed)
    (hdrop : dropVal h v = some h') : h'.WellFormed ∧ h'.nextAddr = h.nextAddr := by
  cases v with
  | scalar _ => simp [dropVal] at hdrop; subst hdrop; exact ⟨hwf, rfl⟩
  | unit => simp [dropVal] at hdrop; subst hdrop; exact ⟨hwf, rfl⟩
  | ptr a =>
    have hnext := rcDropLeaf_nextAddr h h' a hdrop
    have hfr := rcDropLeaf_preserves_fresh h h' a hwf.1 hdrop
    refine ⟨⟨hfr, ?_⟩, hnext⟩
    unfold dropVal Heap.rcDropLeaf at hdrop
    cases hca : h.cells a with
    | none => simp [hca] at hdrop
    | some obja =>
      simp only [hca] at hdrop
      split at hdrop
      · contradiction
      · split at hdrop
        · injection hdrop with hEq; subst hEq
          intro c obj hcc x hx
          have hca' : c ≠ a := by intro h; subst h; simp [freeCell_eq] at hcc
          rw [freeCell_ne h a c hca'] at hcc
          exact hwf.2 c obj hcc x hx
        · injection hdrop with hEq; subst hEq
          intro c obj hcc x hx
          by_cases hca' : c = a
          · subst hca'
            simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
            exact hwf.2 c obja hca x hx
          · rw [setCell_ne h a c _ hca'] at hcc
            exact hwf.2 c obj hcc x hx

theorem dropVals_preserves_wellFormed (h h' : Heap) (vs : List Val) (hwf : h.WellFormed)
    (hdrops : dropVals h vs = some h') : h'.WellFormed ∧ h'.nextAddr = h.nextAddr := by
  induction vs generalizing h with
  | nil => simp [dropVals] at hdrops; subst hdrops; exact ⟨hwf, rfl⟩
  | cons v vs ih =>
    simp only [dropVals] at hdrops
    cases hd : dropVal h v with
    | none => simp [hd] at hdrops
    | some h1 =>
      simp only [hd] at hdrops
      rcases dropVal_preserves_wellFormed h h1 v hwf hd with ⟨hwf1, hnext1⟩
      rcases ih h1 hwf1 hdrops with ⟨hwf2, hnext2⟩
      exact ⟨hwf2, hnext2.trans hnext1⟩

/-- **Exact RC Cancellation Identity**: `rcDup` followed immediately by `rcDropLeaf`
    on any live object `a` is an exact heap identity. -/
theorem rcDup_rcDropLeaf_cancel (h h1 : Heap) (a : Addr)
    (hdup : h.rcDup a = some h1) :
    h1.rcDropLeaf a = some h := by
  unfold Heap.rcDup at hdup
  cases hcell : h.cells a with
  | none => simp [hcell] at hdup
  | some obj =>
    simp only [hcell] at hdup
    split at hdup
    · contradiction
    · rename_i hrc0
      injection hdup with hEq
      subst hEq
      unfold Heap.rcDropLeaf
      simp only [setCell_eq]
      have h1_ne0 : obj.rc + 1 ≠ 0 := by omega
      have h1_ne1 : obj.rc + 1 ≠ 1 := by omega
      simp only [h1_ne0, ↓reduceIte, h1_ne1, Nat.add_sub_cancel]
      rw [setCell_setCell_same]
      have hobj : some obj = h.cells a := hcell.symm
      rw [hobj, setCell_same_cancel]

/-- Value-level `dupVal` followed by `dropVal` is an exact heap identity. -/
theorem dupVal_dropVal_cancel (h h1 : Heap) (v : Val)
    (hdup : dupVal h v = some h1) :
    dropVal h1 v = some h := by
  cases v with
  | scalar _ =>
    simp [dupVal] at hdup; subst hdup; rfl
  | unit =>
    simp [dupVal] at hdup; subst hdup; rfl
  | ptr a =>
    exact rcDup_rcDropLeaf_cancel h h1 a hdup

/-- `rcDup` and `rcDropLeaf` commute on distinct addresses. -/
theorem rcDup_rcDropLeaf_comm (h h1 h2 : Heap) (a b : Addr) (hne : a ≠ b)
    (hdup : h.rcDup a = some h1) (hdrop : h1.rcDropLeaf b = some h2) :
    ∃ h1', h.rcDropLeaf b = some h1' ∧ h1'.rcDup a = some h2 := by
  unfold Heap.rcDup at hdup
  cases hca : h.cells a with
  | none => simp [hca] at hdup
  | some obja =>
    simp only [hca] at hdup
    split at hdup
    · contradiction
    · rename_i hrca0
      injection hdup with h1Eq
      subst h1Eq
      unfold Heap.rcDropLeaf at hdrop ⊢
      rw [setCell_ne h a b _ (Ne.symm hne)] at hdrop
      cases hcb : h.cells b with
      | none => simp [hcb] at hdrop
      | some objb =>
        simp only [hcb] at hdrop ⊢
        split at hdrop
        · contradiction
        · rename_i hrcb0
          split at hdrop
          · rename_i hrcb1
            injection hdrop with h2Eq
            subst h2Eq
            refine ⟨h.freeCell b, by simp [hrcb1], ?_⟩
            unfold Heap.rcDup
            rw [freeCell_ne h b a hne, hca]
            simp only [hrca0, ↓reduceIte]
            congr 1
            unfold Heap.freeCell
            exact setCell_comm h b a none (some { obja with rc := obja.rc + 1 }) (Ne.symm hne)
          · rename_i hrcb1
            injection hdrop with h2Eq
            subst h2Eq
            refine ⟨h.setCell b (some { objb with rc := objb.rc - 1 }), by simp [hrcb0, hrcb1], ?_⟩
            unfold Heap.rcDup
            rw [setCell_ne h b a _ hne, hca]
            simp only [hrca0, ↓reduceIte]
            congr 1
            exact setCell_comm h b a _ _ (Ne.symm hne)

/-- `rcDup` and `rcDropLeaf` also commute on the SAME address `a` whenever `rc ≥ 2`. -/
theorem rcDup_rcDropLeaf_comm_same (h h1 h2 : Heap) (a : Addr) (obj : HeapObj)
    (hca : h.cells a = some obj) (hrc2 : 2 ≤ obj.rc)
    (hdup : h.rcDup a = some h1) (hdrop : h1.rcDropLeaf a = some h2) :
    ∃ h1', h.rcDropLeaf a = some h1' ∧ h1'.rcDup a = some h2 := by
  have hcancel : h1.rcDropLeaf a = some h := rcDup_rcDropLeaf_cancel h h1 a hdup
  rw [hcancel] at hdrop
  injection hdrop with h2Eq
  subst h2Eq
  have hrc0 : obj.rc ≠ 0 := by omega
  have hrc1 : obj.rc ≠ 1 := by omega
  have hd : h.rcDropLeaf a = some (h.setCell a (some { obj with rc := obj.rc - 1 })) := by
    unfold Heap.rcDropLeaf
    simp [hca, hrc0, hrc1]
  refine ⟨h.setCell a (some { obj with rc := obj.rc - 1 }), hd, ?_⟩
  unfold Heap.rcDup
  simp only [setCell_eq]
  have hm0 : obj.rc - 1 ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hadd : obj.rc - 1 + 1 = obj.rc := by omega
  rw [hadd, setCell_setCell_same]
  have hobj : some obj = h.cells a := hca.symm
  rw [hobj, setCell_same_cancel]

/-- Helper: `dupVal` preserves cell-extensional equivalence. -/
theorem dupVal_cells_congr (h1 h2 : Heap) (v : Val)
    (hcells : h1.cells = h2.cells) :
    match dupVal h1 v, dupVal h2 v with
    | some h1', some h2' => h1'.cells = h2'.cells
    | none, none => True
    | _, _ => False := by
  cases v with
  | scalar _ => simp [dupVal, hcells]
  | unit => simp [dupVal, hcells]
  | ptr a =>
    simp only [dupVal, Heap.rcDup]
    rw [hcells]
    cases h2.cells a with
    | none => simp
    | some obj =>
      by_cases h0 : obj.rc = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        funext x; by_cases hxa : x = a <;> simp [Heap.setCell, hxa, hcells]

/-- Helper: `dropVal` preserves cell-extensional equivalence. -/
theorem dropVal_cells_congr (h1 h2 : Heap) (v : Val)
    (hcells : h1.cells = h2.cells) :
    match dropVal h1 v, dropVal h2 v with
    | some h1', some h2' => h1'.cells = h2'.cells
    | none, none => True
    | _, _ => False := by
  cases v with
  | scalar _ => simp [dropVal, hcells]
  | unit => simp [dropVal, hcells]
  | ptr a =>
    simp only [dropVal, Heap.rcDropLeaf]
    rw [hcells]
    cases h2.cells a with
    | none => simp
    | some obj =>
      by_cases h0 : obj.rc = 0
      · simp [h0]
      · by_cases h1 : obj.rc = 1
        · simp only [h1, ↓reduceIte]
          funext x; by_cases hxa : x = a <;> simp [Heap.freeCell, Heap.setCell, hxa, hcells]
        · simp only [h0, h1, ↓reduceIte]
          funext x; by_cases hxa : x = a <;> simp [Heap.setCell, hxa, hcells]

/-- `dropVals` preserves cell-extensional equivalence across arbitrary field lists. -/
theorem dropVals_cells_congr (h1 h2 : Heap) (vs : List Val)
    (hcells : h1.cells = h2.cells) :
    match dropVals h1 vs, dropVals h2 vs with
    | some h1', some h2' => h1'.cells = h2'.cells
    | none, none => True
    | _, _ => False := by
  induction vs generalizing h1 h2 with
  | nil => simp [dropVals, hcells]
  | cons v vs ih =>
    simp only [dropVals]
    have hstep := dropVal_cells_congr h1 h2 v hcells
    cases hd1 : dropVal h1 v <;> cases hd2 : dropVal h2 v <;> simp [hd1, hd2] at hstep
    · trivial
    · exact ih _ _ hstep

-- ============================================================================
-- Section 3: FIP Field Stealing Algebraic Equivalence (`dupVal` + `dropVals`)
-- ============================================================================

/-- Count occurrences of a heap address `a` in a value list `vs`. -/
def countPtr (a : Addr) : List Val → Nat
  | [] => 0
  | v :: vs => (if v = .ptr a then 1 else 0) + countPtr a vs

/-- If `h` has `obj.rc ≥ n + (if v = .ptr a then 1 else 0)` with `1 ≤ n`,
    then dropping `v` keeps `a` allocated with `rc ≥ n`. -/
theorem dropVal_rc_ge_pos (h h' : Heap) (v : Val) (a : Addr) (n : Nat) (hn : 1 ≤ n)
    (hdrop : dropVal h v = some h')
    (hge : ∃ obj, h.cells a = some obj ∧ n + (if v = .ptr a then 1 else 0) ≤ obj.rc) :
    ∃ obj', h'.cells a = some obj' ∧ n ≤ obj'.rc := by
  rcases hge with ⟨obj, hca, hrc⟩
  cases v with
  | scalar _ =>
    simp [dropVal] at hdrop; subst hdrop
    exact ⟨obj, hca, by simpa using hrc⟩
  | unit =>
    simp [dropVal] at hdrop; subst hdrop
    exact ⟨obj, hca, by simpa using hrc⟩
  | ptr b =>
    unfold dropVal Heap.rcDropLeaf at hdrop
    by_cases hba : b = a
    · subst hba
      simp only [hca, ↓reduceIte] at hdrop hrc
      have hrc0 : obj.rc ≠ 0 := by omega
      have hrc1 : obj.rc ≠ 1 := by omega
      simp only [hrc0, ↓reduceIte, hrc1] at hdrop
      injection hdrop with hEq; subst hEq
      refine ⟨{ obj with rc := obj.rc - 1 }, setCell_eq _ _ _, ?_⟩
      dsimp only
      omega
    · have hne : (.ptr b : Val) ≠ .ptr a := by intro h; injection h with h; exact hba h
      simp only [hne, ↓reduceIte, Nat.add_zero] at hrc
      cases hcb : h.cells b with
      | none => simp [hcb] at hdrop
      | some objb =>
        simp only [hcb] at hdrop
        split at hdrop
        · contradiction
        · split at hdrop
          · injection hdrop with hEq; subst hEq
            exact ⟨obj, by rw [freeCell_ne h b a (Ne.symm hba)]; exact hca, hrc⟩
          · injection hdrop with hEq; subst hEq
            exact ⟨obj, by rw [setCell_ne h b a _ (Ne.symm hba)]; exact hca, hrc⟩

/-- **FIP Field-Stealing Algebraic Equivalence (`dupVal_dropVals_eraseIdx`)**:
    Suppose `fs[idx]? = some v` and `v` is live in `h` with sufficient reference count
    to cover all occurrences of `v` in `fs` (guaranteed by `RcBalanced`).
    Then duplicating `v` (`dupVal h v = some h1`) and dropping the full field list `fs`
    (`dropVals h1 fs = some h2`) yields the **exact same heap** as skipping `dupVal`
    and dropping only the remaining sibling fields `fs.eraseIdx idx`
    (`dropVals h (fs.eraseIdx idx) = some h2`).
    This holds even when sibling fields in `fs` alias the same heap pointer `v`! -/
theorem dupVal_dropVals_eraseIdx (fs : List Val) (idx : Nat) (v : Val)
    (h h1 h2 : Heap)
    (hget : fs[idx]? = some v)
    (hcov : ∀ a, v = .ptr a → ∃ obj, h.cells a = some obj ∧ countPtr a fs ≤ obj.rc)
    (hdup : dupVal h v = some h1)
    (hdrops : dropVals h1 fs = some h2) :
    dropVals h (fs.eraseIdx idx) = some h2 := by
  induction fs generalizing idx h h1 with
  | nil =>
    simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.eraseIdx_zero, List.tail_cons]
      simp only [dropVals] at hdrops
      rw [dupVal_dropVal_cancel h h1 x hdup] at hdrops
      exact hdrops
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.eraseIdx_cons_succ, dropVals] at hdrops ⊢
      cases hd1 : dropVal h1 x with
      | none => simp [hd1] at hdrops
      | some h1' =>
        simp only [hd1] at hdrops
        cases v with
        | scalar n =>
          simp only [dupVal, Option.some.injEq] at hdup; subst hdup
          rw [hd1]
          exact ih k h1' h1' hget (by intro a hc; contradiction) rfl hdrops
        | unit =>
          simp only [dupVal, Option.some.injEq] at hdup; subst hdup
          rw [hd1]
          exact ih k h1' h1' hget (by intro a hc; contradiction) rfl hdrops
        | ptr a =>
          rcases hcov a rfl with ⟨obj, hca, hrcCov⟩
          have hxsPos : 1 ≤ countPtr a xs := by
            clear ih hdup hdrops hd1 hca hrcCov hcov
            induction xs generalizing k with
            | nil => simp at hget
            | cons y ys ihy =>
              cases k with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simp [countPtr]
              | succ m =>
                simp only [List.getElem?_cons_succ] at hget
                have := ihy m hget
                simp only [countPtr]
                omega
          have hcomm : ∃ hx, dropVal h x = some hx ∧ dupVal hx (.ptr a) = some h1' := by
            cases x with
            | scalar _ =>
              simp [dropVal] at hd1; subst hd1
              exact ⟨h, rfl, hdup⟩
            | unit =>
              simp [dropVal] at hd1; subst hd1
              exact ⟨h, rfl, hdup⟩
            | ptr b =>
              by_cases hab : a = b
              · subst hab
                have hrc2 : 2 ≤ obj.rc := by
                  simp only [countPtr, ↓reduceIte] at hrcCov
                  omega
                exact rcDup_rcDropLeaf_comm_same h h1 h1' a obj hca hrc2 hdup hd1
              · exact rcDup_rcDropLeaf_comm h h1 h1' a b hab hdup hd1
          rcases hcomm with ⟨hx, hdx, hdupx⟩
          rw [hdx]
          have hcov' : ∀ a', (.ptr a : Val) = .ptr a' →
              ∃ obj', hx.cells a' = some obj' ∧ countPtr a' xs ≤ obj'.rc := by
            intro a' ha'
            injection ha' with haEq; subst haEq
            have hge : ∃ obj0, h.cells a = some obj0 ∧
                countPtr a xs + (if x = .ptr a then 1 else 0) ≤ obj0.rc := by
              refine ⟨obj, hca, ?_⟩
              simp only [countPtr] at hrcCov
              omega
            exact dropVal_rc_ge_pos h hx x a (countPtr a xs) hxsPos hdx hge
          exact ih k hx h1' hget hcov' hdupx hdrops

-- ============================================================================
-- Section 4: Exact Perceus Reference-Count Balance Invariant (`RcBalanced`)
-- ============================================================================

/-- Register environment mapping SSA variables to runtime values. -/
abbrev Env := VarId → Val

/-- Update a single variable binding in `env`. -/
def Env.set (env : Env) (v : VarId) (val : Val) : Env :=
  fun x => if x = v then val else env x

@[simp] theorem Env.set_eq (env : Env) (v : VarId) (val : Val) :
    (env.set v val) v = val := by
  simp [Env.set]

@[simp] theorem Env.set_ne (env : Env) (v x : VarId) (val : Val) (hne : x ≠ v) :
    (env.set v val) x = env x := by
  simp [Env.set, hne]

/-- Count root references to heap address `a` from a list of owned live variables `live`. -/
def rootRefs (live : List VarId) (env : Env) (a : Addr) : Nat :=
  countPtr a (live.map env)

/-- Count references to `a` held in fields of all live heap cells below `bound`. -/
def heapFieldRefsUpTo (h : Heap) (a : Addr) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      heapFieldRefsUpTo h a n +
      match h.cells n with
      | some obj => countPtr a obj.fields
      | none => 0

/-- Total heap-field references to `a` across all allocated cells in `h`. -/
def heapFieldRefs (h : Heap) (a : Addr) : Nat :=
  heapFieldRefsUpTo h a h.nextAddr

/-- **Exact Perceus Reference-Count Balance Invariant (`RcBalanced`)**:
    1. `h.Fresh`: no cell exists at `a ≥ h.nextAddr`.
    2. For every live cell `h.cells a = some obj`:
       - `1 ≤ obj.rc`
       - `obj.rc = rootRefs live env a + heapFieldRefs h a`
    3. For every freed/unallocated cell `h.cells a = none`:
       - `rootRefs live env a + heapFieldRefs h a = 0` (zero dangling pointers). -/
structure RcBalanced (h : Heap) (live : List VarId) (env : Env) : Prop where
  fresh : h.Fresh
  live_exact : ∀ a obj, h.cells a = some obj →
    1 ≤ obj.rc ∧ obj.rc = rootRefs live env a + heapFieldRefs h a
  dead_zero : ∀ a, h.cells a = none →
    rootRefs live env a + heapFieldRefs h a = 0

/-- Empty heap with no live variables is trivially `RcBalanced`. -/
theorem rcBalanced_empty (env : Env) : RcBalanced Heap.empty [] env where
  fresh := by intro a _; rfl
  live_exact := by intro a obj h; simp [Heap.empty] at h
  dead_zero := by intro a _; simp [rootRefs, countPtr, heapFieldRefs, heapFieldRefsUpTo, Heap.empty]

/-- Helper: `heapFieldRefsUpTo` when updating cell `b`. -/
theorem heapFieldRefsUpTo_setCell (h : Heap) (b a : Addr) (v : Option HeapObj) (bound : Nat) :
    heapFieldRefsUpTo (h.setCell b v) a bound +
      (if b < bound then match h.cells b with | some o => countPtr a o.fields | none => 0 else 0) =
    heapFieldRefsUpTo h a bound +
      (if b < bound then match v with | some o => countPtr a o.fields | none => 0 else 0) := by
  induction bound with
  | zero => simp [heapFieldRefsUpTo]
  | succ n ih =>
    simp only [heapFieldRefsUpTo]
    by_cases hbn : b = n
    · subst hbn
      have hlt : b < b + 1 := Nat.lt_succ_self b
      have hnotlt : ¬ (b < b) := Nat.lt_irrefl b
      simp only [hnotlt, ↓reduceIte] at ih
      simp only [hlt, ↓reduceIte, setCell_eq]
      omega
    · rw [setCell_ne h b n v (Ne.symm hbn)]
      by_cases hlt : b < n
      · have hlt1 : b < n + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, ↓reduceIte] at ih
        simp only [hlt1, ↓reduceIte]
        omega
      · have hlt1 : ¬ (b < n + 1) := fun hlt' =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with
          | Or.inl hl => hlt hl
          | Or.inr he => hbn he
        simp only [hlt, ↓reduceIte, Nat.add_zero] at ih
        simp only [hlt1, ↓reduceIte, Nat.add_zero]
        rw [ih]

/-- Updating only the `rc` field of an existing live cell `b` does not change `heapFieldRefs`. -/
theorem heapFieldRefs_setCell_same_fields (h : Heap) (b a : Addr) (obj : HeapObj) (newRc : Nat)
    (hcb : h.cells b = some obj) :
    heapFieldRefs (h.setCell b (some { obj with rc := newRc })) a = heapFieldRefs h a := by
  unfold heapFieldRefs
  rw [setCell_nextAddr]
  have heq := heapFieldRefsUpTo_setCell h b a (some { obj with rc := newRc }) h.nextAddr
  simp only [hcb] at heq
  omega

/-- Freeing a leaf cell (`fields = []`) does not change `heapFieldRefs`. -/
theorem heapFieldRefs_freeLeaf (h : Heap) (b a : Addr) (obj : HeapObj)
    (hcb : h.cells b = some obj) (hempty : obj.fields = []) :
    heapFieldRefs (h.freeCell b) a = heapFieldRefs h a := by
  unfold heapFieldRefs Heap.freeCell
  rw [setCell_nextAddr]
  have heq := heapFieldRefsUpTo_setCell h b a none h.nextAddr
  simp only [hcb, hempty, countPtr] at heq
  omega

/-- Freeing a box cell at `b < h.nextAddr` with fields `fs` reduces `heapFieldRefs` by `countPtr a fs`. -/
theorem heapFieldRefs_freeBox (h : Heap) (b a : Addr) (obj : HeapObj)
    (hlt : b < h.nextAddr) (hcb : h.cells b = some obj) :
    heapFieldRefs (h.freeCell b) a + countPtr a obj.fields = heapFieldRefs h a := by
  unfold heapFieldRefs Heap.freeCell
  rw [setCell_nextAddr]
  have heq := heapFieldRefsUpTo_setCell h b a none h.nextAddr
  simp only [hlt, ↓reduceIte, hcb] at heq
  omega

/-- Allocating a fresh box at `h.nextAddr` with fields `fs` increases `heapFieldRefs` by `countPtr a fs`. -/
theorem heapFieldRefs_alloc (h : Heap) (fs : List Val) (a : Addr) :
    heapFieldRefs (h.alloc fs).1 a = heapFieldRefs h a + countPtr a fs := by
  unfold heapFieldRefs Heap.alloc
  dsimp only
  simp only [heapFieldRefsUpTo, ↓reduceIte]
  have hcongr : ∀ bound, bound ≤ h.nextAddr →
      heapFieldRefsUpTo
        { cells := fun x => if x = h.nextAddr then some { rc := 1, fields := fs } else h.cells x
          nextAddr := h.nextAddr + 1 } a bound = heapFieldRefsUpTo h a bound := by
    intro bound hle
    induction bound with
    | zero => rfl
    | succ n ih =>
      simp only [heapFieldRefsUpTo]
      have hne : n ≠ h.nextAddr := Nat.ne_of_lt hle
      simp only [hne, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hle)]
  rw [hcongr h.nextAddr (Nat.le_refl _)]

/-- Helper: `countPtr` distributes over list append. -/
theorem countPtr_append (a : Addr) (xs ys : List Val) :
    countPtr a (xs ++ ys) = countPtr a xs + countPtr a ys := by
  induction xs with
  | nil => simp [countPtr]
  | cons x xs ih =>
    simp only [List.cons_append, countPtr, ih]
    omega

/-- Helper: `rootRefs` distributes over live-list append. -/
theorem rootRefs_append (l1 l2 : List VarId) (env : Env) (a : Addr) :
    rootRefs (l1 ++ l2) env a = rootRefs l1 env a + rootRefs l2 env a := by
  simp [rootRefs, List.map_append, countPtr_append]

/-- Helper: updating a variable `dst` not in `live` leaves `rootRefs live` unchanged. -/
theorem rootRefs_set_not_mem (live : List VarId) (env : Env) (dst : VarId) (val : Val) (a : Addr)
    (hnot : dst ∉ live) :
    rootRefs live (env.set dst val) a = rootRefs live env a := by
  induction live with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ dst := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : dst ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    simp only [rootRefs, List.map_cons, countPtr, Env.set_ne env dst x val hne]
    have := ih hnot'
    simp only [rootRefs] at this
    omega

/-- **RC Conservation 1 (`rcBalanced_allocBox`)**:
    Allocating a fresh aggregate box `dst` that consumes owned field variables `fieldVars`
    from `live` (with remaining live variables `rest`) preserves `RcBalanced` exactly. -/
theorem rcBalanced_allocBox (h : Heap) (rest fieldVars : List VarId) (env : Env)
    (dst : VarId) (hdst : dst ∉ rest)
    (hbal : RcBalanced h (fieldVars ++ rest) env) :
    RcBalanced (h.alloc (fieldVars.map env)).1 (dst :: rest)
      (env.set dst (.ptr (h.alloc (fieldVars.map env)).2)) := by
  let res := h.alloc (fieldVars.map env)
  change RcBalanced res.1 (dst :: rest) (env.set dst (.ptr res.2))
  have hres1 : res.1 = (h.alloc (fieldVars.map env)).1 := rfl
  have hres2 : res.2 = h.nextAddr := rfl
  have hfresh' : res.1.Fresh := alloc_fresh h (fieldVars.map env) hbal.fresh
  refine ⟨hfresh', ?_, ?_⟩
  · intro a obj hca
    by_cases hab : a = h.nextAddr
    · subst hab
      have hobjEq : obj = { rc := 1, fields := fieldVars.map env } := by
        simp only [res, Heap.alloc, ↓reduceIte, Option.some.injEq] at hca
        exact hca.symm
      subst hobjEq
      have hnone : h.cells h.nextAddr = none := hbal.fresh h.nextAddr (Nat.le_refl _)
      have hzero := hbal.dead_zero h.nextAddr hnone
      rw [rootRefs_append] at hzero
      have hfield0 : countPtr h.nextAddr (fieldVars.map env) = 0 := by
        unfold rootRefs at hzero; omega
      have hrest0 : rootRefs rest (env.set dst (.ptr h.nextAddr)) h.nextAddr = 0 := by
        rw [rootRefs_set_not_mem rest env dst (.ptr h.nextAddr) h.nextAddr hdst]; omega
      have hheap0 : heapFieldRefs res.1 h.nextAddr = 0 := by
        rw [hres1, heapFieldRefs_alloc, hfield0]; omega
      refine ⟨Nat.le_refl 1, ?_⟩
      rw [hres2, hheap0]
      unfold rootRefs at hrest0 ⊢
      simp only [List.map_cons, Env.set_eq, countPtr, ↓reduceIte]
      omega
    · have hcaOld : h.cells a = some obj := by
        simp only [res, Heap.alloc, hab, ↓reduceIte] at hca
        exact hca
      rcases hbal.live_exact a obj hcaOld with ⟨hrc1, hrcEq⟩
      rw [rootRefs_append] at hrcEq
      refine ⟨hrc1, ?_⟩
      have hroot : rootRefs (dst :: rest) (env.set dst (.ptr res.2)) a = rootRefs rest env a := by
        rw [hres2]
        have hneVal : (.ptr h.nextAddr : Val) ≠ .ptr a := by
          intro h; injection h with h; exact hab h.symm
        unfold rootRefs
        simp only [List.map_cons, Env.set_eq, countPtr, hneVal, ↓reduceIte, Nat.zero_add]
        exact rootRefs_set_not_mem rest env dst (.ptr h.nextAddr) a hdst
      rw [hroot, hres1, heapFieldRefs_alloc]
      unfold rootRefs at hrcEq ⊢
      omega
  · intro a hca
    have hab : a ≠ h.nextAddr := by
      intro h; subst h
      simp only [res, Heap.alloc, ↓reduceIte] at hca
      contradiction
    have hcaOld : h.cells a = none := by
      simp only [res, Heap.alloc, hab, ↓reduceIte] at hca
      exact hca
    have hzero := hbal.dead_zero a hcaOld
    rw [rootRefs_append] at hzero
    have hroot : rootRefs (dst :: rest) (env.set dst (.ptr res.2)) a = rootRefs rest env a := by
      rw [hres2]
      have hneVal : (.ptr h.nextAddr : Val) ≠ .ptr a := by
        intro h; injection h with h; exact hab h.symm
      unfold rootRefs
      simp only [List.map_cons, Env.set_eq, countPtr, hneVal, ↓reduceIte, Nat.zero_add]
      exact rootRefs_set_not_mem rest env dst (.ptr h.nextAddr) a hdst
    rw [hroot, hres1, heapFieldRefs_alloc]
    unfold rootRefs at hzero ⊢
    omega

/-- **RC Conservation 2 (`rcBalanced_projField_scalar`)**:
    Projecting a scalar (or unit) field `v` into a fresh variable `dst` requires ZERO RC
    operations and preserves `RcBalanced` exactly. -/
theorem rcBalanced_projField_scalar (h : Heap) (live : List VarId) (env : Env)
    (dst : VarId) (v : Val) (hscalar : v.isHeapPtr = false) (hdst : dst ∉ live)
    (hbal : RcBalanced h live env) :
    RcBalanced h (dst :: live) (env.set dst v) := by
  refine ⟨hbal.fresh, ?_, ?_⟩
  · intro a obj hca
    rcases hbal.live_exact a obj hca with ⟨hrc1, hrcEq⟩
    refine ⟨hrc1, ?_⟩
    have hne : v ≠ .ptr a := by cases v <;> simp [Val.isHeapPtr] at hscalar ⊢
    have hroot : rootRefs (dst :: live) (env.set dst v) a = rootRefs live env a := by
      unfold rootRefs
      simp only [List.map_cons, countPtr, Env.set_eq, hne, ↓reduceIte, Nat.zero_add]
      exact rootRefs_set_not_mem live env dst v a hdst
    rw [hroot]; exact hrcEq
  · intro a hca
    have hzero := hbal.dead_zero a hca
    have hne : v ≠ .ptr a := by cases v <;> simp [Val.isHeapPtr] at hscalar ⊢
    have hroot : rootRefs (dst :: live) (env.set dst v) a = rootRefs live env a := by
      unfold rootRefs
      simp only [List.map_cons, countPtr, Env.set_eq, hne, ↓reduceIte, Nat.zero_add]
      exact rootRefs_set_not_mem live env dst v a hdst
    rw [hroot]; exact hzero

/-- **RC Conservation 3 (`rcBalanced_projField_rc`)**:
    Projecting an RC-managed heap pointer `.ptr c` into a fresh variable `dst` accompanied
    by `h.rcDup c = some h'` preserves `RcBalanced` exactly. -/
theorem rcBalanced_projField_rc (h h' : Heap) (live : List VarId) (env : Env)
    (dst : VarId) (c : Addr) (hdst : dst ∉ live)
    (hdup : h.rcDup c = some h')
    (hbal : RcBalanced h live env) :
    RcBalanced h' (dst :: live) (env.set dst (.ptr c)) := by
  unfold Heap.rcDup at hdup
  cases hcc : h.cells c with
  | none => simp [hcc] at hdup
  | some objc =>
    simp only [hcc] at hdup
    split at hdup
    · contradiction
    · rename_i hrc0
      injection hdup with hEq; subst hEq
      have hfresh' : (h.setCell c (some { objc with rc := objc.rc + 1 })).Fresh := by
        apply rcDup_preserves_fresh h _ c hbal.fresh
        unfold Heap.rcDup; simp [hcc, hrc0]
      refine ⟨hfresh', ?_, ?_⟩
      · intro a obj hca
        rw [heapFieldRefs_setCell_same_fields h c a objc (objc.rc + 1) hcc]
        by_cases hac : a = c
        · subst hac
          simp only [setCell_eq, Option.some.injEq] at hca; subst hca
          rcases hbal.live_exact a objc hcc with ⟨hrc1, hrcEq⟩
          have hroot : rootRefs (dst :: live) (env.set dst (.ptr a)) a = 1 + rootRefs live env a := by
            have hnm := rootRefs_set_not_mem live env dst (.ptr a) a hdst
            unfold rootRefs at hnm ⊢
            simp only [List.map_cons, countPtr, Env.set_eq, ↓reduceIte]
            omega
          rw [hroot]
          dsimp only
          exact ⟨by omega, by omega⟩
        · rw [setCell_ne h c a _ hac] at hca
          rcases hbal.live_exact a obj hca with ⟨hrc1, hrcEq⟩
          refine ⟨hrc1, ?_⟩
          have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
          have hroot : rootRefs (dst :: live) (env.set dst (.ptr c)) a = rootRefs live env a := by
            unfold rootRefs
            simp only [List.map_cons, countPtr, Env.set_eq, hne, ↓reduceIte, Nat.zero_add]
            exact rootRefs_set_not_mem live env dst (.ptr c) a hdst
          rw [hroot]; exact hrcEq
      · intro a hca
        rw [heapFieldRefs_setCell_same_fields h c a objc (objc.rc + 1) hcc]
        have hac : a ≠ c := by
          intro h; subst h; simp [setCell_eq] at hca
        rw [setCell_ne h c a _ hac] at hca
        have hzero := hbal.dead_zero a hca
        have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
        have hroot : rootRefs (dst :: live) (env.set dst (.ptr c)) a = rootRefs live env a := by
          unfold rootRefs
          simp only [List.map_cons, countPtr, Env.set_eq, hne, ↓reduceIte, Nat.zero_add]
          exact rootRefs_set_not_mem live env dst (.ptr c) a hdst
        rw [hroot]; exact hzero

/-- **RC Conservation 4 (`rcBalanced_dropLeafVar`)**:
    Dropping a live variable `v` holding a scalar/unit or leaf RC pointer (`fields = []`)
    preserves `RcBalanced` exactly. -/
theorem rcBalanced_dropLeafVar (h h' : Heap) (v : VarId) (rest : List VarId) (env : Env)
    (hleaf : ∀ a obj, env v = .ptr a → h.cells a = some obj → obj.fields = [])
    (hdrop : dropVal h (env v) = some h')
    (hbal : RcBalanced h (v :: rest) env) :
    RcBalanced h' rest env := by
  cases hv : env v with
  | scalar _ =>
    rw [hv] at hdrop; simp [dropVal] at hdrop; subst hdrop
    refine ⟨hbal.fresh, ?_, ?_⟩
    · intro a obj hca
      rcases hbal.live_exact a obj hca with ⟨hrc1, hrcEq⟩
      refine ⟨hrc1, ?_⟩
      simp only [rootRefs, List.map_cons, hv, countPtr, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hrcEq
      exact hrcEq
    · intro a hca
      have hzero := hbal.dead_zero a hca
      simp only [rootRefs, List.map_cons, hv, countPtr, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hzero
      exact hzero
  | unit =>
    rw [hv] at hdrop; simp [dropVal] at hdrop; subst hdrop
    refine ⟨hbal.fresh, ?_, ?_⟩
    · intro a obj hca
      rcases hbal.live_exact a obj hca with ⟨hrc1, hrcEq⟩
      refine ⟨hrc1, ?_⟩
      simp only [rootRefs, List.map_cons, hv, countPtr, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hrcEq
      exact hrcEq
    · intro a hca
      have hzero := hbal.dead_zero a hca
      simp only [rootRefs, List.map_cons, hv, countPtr, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hzero
      exact hzero
  | ptr c =>
    rw [hv] at hdrop
    have hfresh' := rcDropLeaf_preserves_fresh h h' c hbal.fresh hdrop
    unfold dropVal Heap.rcDropLeaf at hdrop
    cases hcc : h.cells c with
    | none => simp [hcc] at hdrop
    | some objc =>
      have hempty : objc.fields = [] := hleaf c objc hv hcc
      simp only [hcc] at hdrop
      split at hdrop
      · contradiction
      · rename_i hrc0
        split at hdrop
        · rename_i hrc1
          injection hdrop with hEq; subst hEq
          refine ⟨hfresh', ?_, ?_⟩
          · intro a obj hca
            have hac : a ≠ c := by intro h; subst h; simp [freeCell_eq] at hca
            rw [freeCell_ne h c a hac] at hca
            rw [heapFieldRefs_freeLeaf h c a objc hcc hempty]
            rcases hbal.live_exact a obj hca with ⟨h1, hEq⟩
            have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
            simp only [rootRefs, List.map_cons, hv, countPtr, hne, ↓reduceIte, Nat.zero_add] at hEq
            exact ⟨h1, hEq⟩
          · intro a hca
            rw [heapFieldRefs_freeLeaf h c a objc hcc hempty]
            by_cases hac : a = c
            · subst hac
              rcases hbal.live_exact a objc hcc with ⟨_, hEq⟩
              unfold rootRefs at hEq ⊢
              simp only [List.map_cons, hv, countPtr, ↓reduceIte] at hEq
              omega
            · rw [freeCell_ne h c a hac] at hca
              have hzero := hbal.dead_zero a hca
              have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
              simp only [rootRefs, List.map_cons, hv, countPtr, hne, ↓reduceIte, Nat.zero_add] at hzero
              exact hzero
        · rename_i hrc1
          injection hdrop with hEq; subst hEq
          refine ⟨hfresh', ?_, ?_⟩
          · intro a obj hca
            rw [heapFieldRefs_setCell_same_fields h c a objc (objc.rc - 1) hcc]
            by_cases hac : a = c
            · subst hac
              simp only [setCell_eq, Option.some.injEq] at hca; subst hca
              rcases hbal.live_exact a objc hcc with ⟨h1, hEq⟩
              unfold rootRefs at hEq ⊢
              simp only [List.map_cons, hv, countPtr, ↓reduceIte] at hEq
              dsimp only
              exact ⟨by omega, by omega⟩
            · rw [setCell_ne h c a _ hac] at hca
              rcases hbal.live_exact a obj hca with ⟨h1, hEq⟩
              have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
              simp only [rootRefs, List.map_cons, hv, countPtr, hne, ↓reduceIte, Nat.zero_add] at hEq
              exact ⟨h1, hEq⟩
          · intro a hca
            rw [heapFieldRefs_setCell_same_fields h c a objc (objc.rc - 1) hcc]
            have hac : a ≠ c := by intro h; subst h; simp [setCell_eq] at hca
            rw [setCell_ne h c a _ hac] at hca
            have hzero := hbal.dead_zero a hca
            have hne : (.ptr c : Val) ≠ .ptr a := by intro h; injection h with h; exact hac h.symm
            simp only [rootRefs, List.map_cons, hv, countPtr, hne, ↓reduceIte, Nat.zero_add] at hzero
            exact hzero

/-- **RC Conservation 5 (`rcBalanced_freeUniqueBox_unbox_step`)**:
    When a uniquely-owned (`rc = 1`) box `b` at `a_box` is unboxed into its field values
    (removing `b` from `live`, freeing `a_box`, and transferring ownership of `obj.fields`
    directly to scalarized registers `slotVars`), `RcBalanced` is **EXACTLY CONSERVED**
    with zero heap mutations on any child object! -/
theorem rcBalanced_freeUniqueBox_unbox_step (h : Heap) (b : VarId) (rest slotVars : List VarId)
    (env envU : Env) (a_box : Addr) (obj : HeapObj)
    (hb : env b = .ptr a_box)
    (hcell : h.cells a_box = some obj)
    (huniq : obj.rc = 1)
    (hslots : slotVars.map envU = obj.fields)
    (hrestEq : ∀ x, x ∈ rest → envU x = env x)
    (hbal : RcBalanced h (b :: rest) env) :
    RcBalanced (h.freeCell a_box) (slotVars ++ rest) envU := by
  have hlt : a_box < h.nextAddr := by
    cases Nat.lt_or_ge a_box h.nextAddr with
    | inl hlt => exact hlt
    | inr hge =>
      have := hbal.fresh a_box hge
      rw [this] at hcell; contradiction
  have hfresh' : (h.freeCell a_box).Fresh := by
    intro a ha
    change h.nextAddr ≤ a at ha
    have hne : a ≠ a_box := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ha)
    rw [freeCell_ne h a_box a hne]
    exact hbal.fresh a ha
  have hrestRefs : ∀ a, rootRefs rest envU a = rootRefs rest env a := by
    intro a
    unfold rootRefs
    rw [List.map_congr_left hrestEq]
  refine ⟨hfresh', ?_, ?_⟩
  · intro a o hca
    have hab : a ≠ a_box := by intro h; subst h; simp [freeCell_eq] at hca
    rw [freeCell_ne h a_box a hab] at hca
    rcases hbal.live_exact a o hca with ⟨h1, hEq⟩
    have hneVal : (.ptr a_box : Val) ≠ .ptr a := by intro h; injection h with h; exact hab h.symm
    have hhf := heapFieldRefs_freeBox h a_box a obj hlt hcell
    rw [rootRefs_append, hrestRefs]
    unfold rootRefs at hEq ⊢
    simp only [List.map_cons, hb, countPtr, hneVal, ↓reduceIte, Nat.zero_add] at hEq
    rw [hslots]
    exact ⟨h1, by omega⟩
  · intro a hca
    by_cases hab : a = a_box
    · subst hab
      rcases hbal.live_exact a obj hcell with ⟨_, hEq⟩
      have hhf := heapFieldRefs_freeBox h a a obj hlt hcell
      rw [rootRefs_append, hrestRefs]
      unfold rootRefs at hEq ⊢
      simp only [List.map_cons, hb, countPtr, ↓reduceIte] at hEq
      rw [hslots]
      omega
    · rw [freeCell_ne h a_box a hab] at hca
      have hzero := hbal.dead_zero a hca
      have hneVal : (.ptr a_box : Val) ≠ .ptr a := by intro h; injection h with h; exact hab h.symm
      have hhf := heapFieldRefs_freeBox h a_box a obj hlt hcell
      rw [rootRefs_append, hrestRefs]
      unfold rootRefs at hzero ⊢
      simp only [List.map_cons, hb, countPtr, hneVal, ↓reduceIte, Nat.zero_add] at hzero
      rw [hslots]
      omega

-- ============================================================================
-- Section 5: Low-ZIR SROA/FIP Instruction Set & Operational Semantics
-- ============================================================================

/-- Concrete Low-ZIR-style instructions covering aggregate allocation, field projection,
    FIP field stealing, FIP in-place update, Perceus RC ops, scalar arithmetic, and
    escaping calls. -/
inductive SroaOp where
  | constScalar (dst : VarId) (n : Int)
  | mov (dst src : VarId)
  | scalarAdd (dst a b : VarId)
  | allocBox (dst : VarId) (fieldVars : List VarId)
  | projField (dst : VarId) (box : VarId) (idx : FieldIdx) (isRc : Bool)
  | stealField (dst : VarId) (box : VarId) (idx : FieldIdx)
  | updateField (box : VarId) (idx : FieldIdx) (valVar : VarId)
  | dropBox (box : VarId)
  | rcDupVar (v : VarId)
  | rcDropVar (v : VarId)
  | escapeCall (arg : VarId)
  deriving DecidableEq, Repr

/-- Execution state: Perceus heap + SSA register file. -/
structure ExecState where
  heap : Heap
  env : Env

/-- Single-instruction operational semantics. Traps return `none`. -/
def stepOp (st : ExecState) : SroaOp → Option ExecState
  | .constScalar dst n =>
      some { st with env := st.env.set dst (.scalar n) }
  | .mov dst src =>
      some { st with env := st.env.set dst (st.env src) }
  | .scalarAdd dst a b =>
      match st.env a, st.env b with
      | .scalar x, .scalar y => some { st with env := st.env.set dst (.scalar (x + y)) }
      | _, _ => none
  | .allocBox dst fieldVars =>
      let (h', a) := st.heap.alloc (fieldVars.map st.env)
      some { heap := h', env := st.env.set dst (.ptr a) }
  | .projField dst box idx isRc =>
      match st.env box with
      | .ptr a =>
          match st.heap.cells a with
          | some obj =>
              if obj.rc = 0 then none
              else
                match obj.fields[idx]? with
                | some fv =>
                    if isRc then
                      match dupVal st.heap fv with
                      | some h' => some { heap := h', env := st.env.set dst fv }
                      | none => none
                    else
                      some { st with env := st.env.set dst fv }
                | none => none
          | none => none
      | _ => none
  | .stealField dst box idx =>
      match st.env box with
      | .ptr a =>
          match st.heap.cells a with
          | some obj =>
              if obj.rc = 1 then
                match obj.fields[idx]? with
                | some fv =>
                    match dropVals (st.heap.freeCell a) (obj.fields.eraseIdx idx) with
                    | some h' => some { heap := h', env := st.env.set dst fv }
                    | none => none
                | none => none
              else none
          | none => none
      | _ => none
  | .updateField box idx valVar =>
      match st.env box with
      | .ptr a =>
          match st.heap.cells a with
          | some obj =>
              if obj.rc = 1 then
                match obj.fields[idx]? with
                | some oldv =>
                    let newv := st.env valVar
                    let newFields := obj.fields.set idx newv
                    let hUpd := st.heap.setCell a (some { obj with fields := newFields })
                    match dropVal hUpd oldv with
                    | some h' => some { st with heap := h' }
                    | none => none
                | none => none
              else none
          | none => none
      | _ => none
  | .dropBox box =>
      match st.env box with
      | .ptr a =>
          match st.heap.rcDropBox a with
          | some h' => some { st with heap := h' }
          | none => none
      | _ => none
  | .rcDupVar v =>
      match dupVal st.heap (st.env v) with
      | some h' => some { st with heap := h' }
      | none => none
  | .rcDropVar v =>
      match dropVal st.heap (st.env v) with
      | some h' => some { st with heap := h' }
      | none => none
  | .escapeCall _ =>
      some st

/-- Multi-step execution of an instruction sequence. -/
def execOps (st : ExecState) : List SroaOp → Option ExecState
  | [] => some st
  | op :: ops =>
      match stepOp st op with
      | some st' => execOps st' ops
      | none => none

theorem execOps_append (st : ExecState) (p1 p2 : List SroaOp) :
    execOps st (p1 ++ p2) =
      match execOps st p1 with
      | some st1 => execOps st1 p2
      | none => none := by
  induction p1 generalizing st with
  | nil => simp [execOps]
  | cons op ops ih =>
    simp only [List.cons_append, execOps]
    cases stepOp st op with
    | none => rfl
    | some st' => exact ih st'

-- ============================================================================
-- Section 6: SROA Aggregate Unboxing Rewrite Pass & Fail-Closed Gates
-- ============================================================================

/-- A function body with `@cryptosafe` attribute flag. -/
structure SroaFunc where
  isCryptoSafe : Bool
  ops : List SroaOp
  deriving DecidableEq, Repr

/-- Plan targeting one candidate non-escaping aggregate variable `boxVar` of fixed arity
    `slotVars.length`, lowered into fresh scalarized registers `slotVars`. -/
structure SroaUnboxPlan where
  boxVar : VarId
  slotVars : List VarId
  deriving DecidableEq, Repr

/-- Variables read or written by a single instruction. -/
def opVars : SroaOp → List VarId
  | .constScalar dst _ => [dst]
  | .mov dst src => [dst, src]
  | .scalarAdd dst a b => [dst, a, b]
  | .allocBox dst fs => dst :: fs
  | .projField dst box _ _ => [dst, box]
  | .stealField dst box _ => [dst, box]
  | .updateField box _ val => [box, val]
  | .dropBox box => [box]
  | .rcDupVar v => [v]
  | .rcDropVar v => [v]
  | .escapeCall arg => [arg]

/-- Emit sequential `mov slot_i init_i` pairs for unboxing `allocBox`. -/
def emitInitMoves : List VarId → List VarId → List SroaOp
  | s :: ss, v :: vs => .mov s v :: emitInitMoves ss vs
  | _, _ => []

/-- Emit sequential `rcDropVar s` for a list of scalarized slot registers. -/
def emitSlotDrops (slots : List VarId) : List SroaOp :=
  slots.map SroaOp.rcDropVar

/-- Rewrite a single instruction under a verified `SroaUnboxPlan`. -/
def rewriteOp (plan : SroaUnboxPlan) (op : SroaOp) : List SroaOp :=
  match op with
  | .allocBox dst fieldVars =>
      if dst = plan.boxVar then emitInitMoves plan.slotVars fieldVars else [op]
  | .projField dst box idx isRc =>
      if box = plan.boxVar then
        match plan.slotVars[idx]? with
        | some s =>
            if isRc then [.mov dst s, .rcDupVar dst] else [.mov dst s]
        | none => [op]
      else [op]
  | .stealField dst box idx =>
      if box = plan.boxVar then
        match plan.slotVars[idx]? with
        | some s => .mov dst s :: emitSlotDrops (plan.slotVars.eraseIdx idx)
        | none => [op]
      else [op]
  | .updateField box idx valVar =>
      if box = plan.boxVar then
        match plan.slotVars[idx]? with
        | some s => [.rcDropVar s, .mov s valVar]
        | none => [op]
      else [op]
  | .dropBox box =>
      if box = plan.boxVar then emitSlotDrops plan.slotVars else [op]
  | _ => [op]

/-- Rewrite an instruction list by flat-mapping `rewriteOp`. -/
def rewriteOps (plan : SroaUnboxPlan) (ops : List SroaOp) : List SroaOp :=
  ops.flatMap (rewriteOp plan)

/-- Check pairwise distinctness of a `List VarId`. -/
def allDistinct : List VarId → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && allDistinct xs

/-- Check that no slot variable appears anywhere in `ops` and `boxVar ∉ slotVars`. -/
def slotsFresh (plan : SroaUnboxPlan) (ops : List SroaOp) : Bool :=
  allDistinct plan.slotVars &&
  !(plan.boxVar ∈ plan.slotVars) &&
  ops.all (fun op => (opVars op).all (fun v => !(v ∈ plan.slotVars)))

/-- Strict non-escaping unique-owner single-box SROA lifecycle checker:
    - `phase = 0` (pre-alloc): no mention of `boxVar` until `allocBox boxVar fs` with `fs.length = arity`.
    - `phase = 1` (live unique box): `boxVar` used ONLY in `projField`, `updateField`,
      `stealField` (→ phase 2), or `dropBox` (→ phase 2); never aliased, duplicated, or escaped.
    - `phase = 2` (consumed): no further mention of `boxVar`. -/
def checkSingleBoxRegion (boxVar : VarId) (arity : Nat) : Nat → List SroaOp → Bool
  | _, [] => true
  | phase, op :: rest =>
      match op with
      | .allocBox dst fs =>
          dst == boxVar && phase == 0 && fs.length == arity && !(boxVar ∈ fs) &&
            checkSingleBoxRegion boxVar arity 1 rest
      | .projField dst box idx _ =>
          if box = boxVar then
            phase == 1 && dst != boxVar && idx < arity &&
              checkSingleBoxRegion boxVar arity 1 rest
          else
            dst != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .stealField dst box idx =>
          if box = boxVar then
            phase == 1 && dst != boxVar && idx < arity &&
              checkSingleBoxRegion boxVar arity 2 rest
          else
            dst != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .updateField box idx valVar =>
          if box = boxVar then
            phase == 1 && valVar != boxVar && idx < arity &&
              checkSingleBoxRegion boxVar arity 1 rest
          else
            valVar != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .dropBox box =>
          if box = boxVar then
            phase == 1 && checkSingleBoxRegion boxVar arity 2 rest
          else
            checkSingleBoxRegion boxVar arity phase rest
      | .constScalar dst _ =>
          dst != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .mov dst src =>
          dst != boxVar && src != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .scalarAdd dst a b =>
          dst != boxVar && a != boxVar && b != boxVar &&
            checkSingleBoxRegion boxVar arity phase rest
      | .rcDupVar v =>
          v != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .rcDropVar v =>
          v != boxVar && checkSingleBoxRegion boxVar arity phase rest
      | .escapeCall arg =>
          arg != boxVar && checkSingleBoxRegion boxVar arity phase rest

/-- Single-instruction lifecycle phase transition. -/
@[simp] def stepPhase (boxVar : VarId) (phase : Nat) : SroaOp → Nat
  | .allocBox dst _ => if dst = boxVar then 1 else phase
  | .stealField _ box _ => if box = boxVar then 2 else phase
  | .dropBox box => if box = boxVar then 2 else phase
  | _ => phase

/-- Final lifecycle phase after executing `ops` starting from `phase`. -/
def endPhase (boxVar : VarId) : Nat → List SroaOp → Nat
  | phase, [] => phase
  | phase, op :: rest => endPhase boxVar (stepPhase boxVar phase op) rest

/-- Fail-closed SROA unboxing eligibility gate:
    - Rejects `@cryptosafe` functions.
    - Requires fresh, pairwise-distinct `slotVars` disjoint from `boxVar` and all program vars.
    - Requires strict non-escaping unique-owner lifecycle (`checkSingleBoxRegion`). -/
def sroaRegionEligible (fn : SroaFunc) (plan : SroaUnboxPlan) : Bool :=
  !fn.isCryptoSafe &&
  slotsFresh plan fn.ops &&
  checkSingleBoxRegion plan.boxVar plan.slotVars.length 0 fn.ops

/-- **Top-Level SROA Aggregate Scalar Unboxing Pass (`sroaUnboxFunc`)**:
    Fail-closed: returns `fn` unchanged whenever `sroaRegionEligible fn plan = false`. -/
def sroaUnboxFunc (fn : SroaFunc) (plan : SroaUnboxPlan) : SroaFunc :=
  if sroaRegionEligible fn plan then
    { fn with ops := rewriteOps plan fn.ops }
  else
    fn

/-- Fail-closed `@cryptosafe` syntactic identity. -/
theorem sroa_cryptosafe_identity (fn : SroaFunc) (plan : SroaUnboxPlan)
    (hc : fn.isCryptoSafe = true) :
    sroaUnboxFunc fn plan = fn := by
  simp [sroaUnboxFunc, sroaRegionEligible, hc]

/-- Fail-closed eligibility rejection syntactic identity. -/
theorem sroa_ineligible_identity (fn : SroaFunc) (plan : SroaUnboxPlan)
    (hin : sroaRegionEligible fn plan = false) :
    sroaUnboxFunc fn plan = fn := by
  simp [sroaUnboxFunc, hin]

-- ============================================================================
-- Section 7: Exact Heap-Erasure Simulation Relation & Multi-Step Bisimulation
-- ============================================================================

/-- Well-formed environment: no register holds a pointer at or above `h.nextAddr`. -/
def EnvWellFormed (h : Heap) (env : Env) : Prop :=
  ∀ v x, h.nextAddr ≤ x → env v ≠ .ptr x

/-- Non-aliasing & acyclicity isolation for the live unboxed aggregate `a_box`:
    - No register other than `boxVar` holds `.ptr a_box`.
    - No live heap cell has `.ptr a_box` in its fields. -/
def BoxIsolated (a_box : Addr) (boxVar : VarId) (h : Heap) (env : Env) : Prop :=
  (∀ v, v ≠ boxVar → env v ≠ .ptr a_box) ∧
  (∀ c obj, h.cells c = some obj → .ptr a_box ∉ obj.fields)

/-- **SROA Heap-Erasure Simulation Invariant (`SroaInv`)**:
    Relates a boxed state `stB` and an unboxed state `stU` at lifecycle `phase ∈ {0, 1, 2}`:
    - `phase = 0`: `stB.heap.cells = stU.heap.cells`, `stB.heap.WellFormed`,
      `EnvWellFormed stB.heap stB.env`, and register parity outside `slotVars`.
    - `phase = 1`: `a_box` is allocated with `rc = 1` in `stB`, completely absent
      (`none`) in `stU`, every non-`a_box` cell is identical in `stB` and `stU`,
      `obj.fields = slotVars.map stU.env`, `BoxIsolated a_box boxVar stB.heap stB.env`,
      and register parity outside `{boxVar} ∪ slotVars`.
    - `phase = 2`: **total heap equality** `stB.heap.cells = stU.heap.cells` and
      register parity outside `{boxVar} ∪ slotVars`. -/
def SroaInv (plan : SroaUnboxPlan) (phase : Nat) (stB stU : ExecState) : Prop :=
  match phase with
  | 0 =>
      stB.heap.cells = stU.heap.cells ∧
      stB.heap.WellFormed ∧
      EnvWellFormed stB.heap stB.env ∧
      (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB.env v = stU.env v)
  | 1 =>
      ∃ a_box fs,
        stB.env plan.boxVar = .ptr a_box ∧
        stB.heap.cells a_box = some { rc := 1, fields := fs } ∧
        stU.heap.cells a_box = none ∧
        (∀ a, a ≠ a_box → stB.heap.cells a = stU.heap.cells a) ∧
        fs = plan.slotVars.map stU.env ∧
        BoxIsolated a_box plan.boxVar stB.heap stB.env ∧
        (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB.env v = stU.env v)
  | _ =>
      stB.heap.cells = stU.heap.cells ∧
      (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB.env v = stU.env v)

/-- Helper: `emitInitMoves` writes `vs` into pairwise-distinct `slots` without touching
    any variable outside `slots`, and does not mutate the heap. -/
theorem execOps_emitInitMoves (st : ExecState) (slots vs : List VarId)
    (hlen : slots.length = vs.length)
    (hdist : allDistinct slots = true)
    (hdisj : ∀ v, v ∈ vs → v ∉ slots) :
    ∃ env', execOps st (emitInitMoves slots vs) = some { heap := st.heap, env := env' } ∧
      slots.map env' = vs.map st.env ∧
      (∀ x, x ∉ slots → env' x = st.env x) := by
  induction slots generalizing vs st with
  | nil =>
    cases vs with
    | nil => exact ⟨st.env, rfl, rfl, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hdist
      rcases hdist with ⟨hsNotIn, hdist'⟩
      have hdisj' : ∀ w, w ∈ vs' → w ∉ ss := fun w hw hmem =>
        hdisj w (List.mem_cons_of_mem v hw) (List.mem_cons_of_mem s hmem)
      simp only [emitInitMoves, execOps, stepOp]
      let st1 : ExecState := { heap := st.heap, env := st.env.set s (st.env v) }
      rcases ih st1 vs' hlen hdist' hdisj' with ⟨env', hexec, hmap, hother⟩
      refine ⟨env', hexec, ?_, ?_⟩
      · simp only [List.map_cons]
        have hsVal : env' s = st.env v := by
          rw [hother s hsNotIn]
          simp [st1]
        have hvsEq : vs'.map st1.env = vs'.map st.env := by
          apply List.map_congr_left
          intro w hw
          have hws : w ≠ s := fun h =>
            hdisj w (List.mem_cons_of_mem v hw) (h ▸ List.mem_cons_self)
          simp [st1, hws]
        rw [hsVal, hmap, hvsEq]
      · intro x hx
        have hxs : x ≠ s := fun h => hx (h ▸ List.mem_cons_self)
        have hxss : x ∉ ss := fun h => hx (List.mem_cons_of_mem s h)
        rw [hother x hxss]
        simp [st1, hxs]

/-- Helper: `emitSlotDrops` executes `dropVals` on `slots.map st.env` without modifying `st.env`. -/
theorem execOps_emitSlotDrops (st : ExecState) (slots : List VarId) :
    execOps st (emitSlotDrops slots) =
      match dropVals st.heap (slots.map st.env) with
      | some h' => some { heap := h', env := st.env }
      | none => none := by
  induction slots generalizing st with
  | nil => simp [emitSlotDrops, execOps, dropVals]
  | cons s ss ih =>
    simp only [emitSlotDrops, List.map_cons, execOps, stepOp, dropVals]
    cases hd : dropVal st.heap (st.env s) with
    | none => rfl
    | some h1 => exact ih { heap := h1, env := st.env }

/-- Helper: `List.eraseIdx` commutes with `List.map`. -/
theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih]

/-- Helper: updating `s = slots[idx]` in pairwise-distinct `slots` updates `slots.map env` at `idx`. -/
theorem map_set_at_slot (slots : List VarId) (env : Env) (idx : Nat) (s : VarId) (val : Val)
    (hdist : allDistinct slots = true)
    (hget : slots[idx]? = some s) :
    slots.map (env.set s val) = (slots.map env).set idx val := by
  induction slots generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hdist
    rcases hdist with ⟨hxNotIn, hdist'⟩
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.map_cons, Env.set_eq, List.set_cons_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro y hy
      have hyx : y ≠ x := fun h => hxNotIn (h ▸ hy)
      exact Env.set_ne env x y val hyx
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hxs : x ≠ s := by
        intro h; subst h
        exact hxNotIn (List.mem_of_getElem? hget)
      simp only [List.map_cons, Env.set_ne env s x val hxs, List.set_cons_succ, List.cons.injEq,
        true_and]
      exact ih k hdist' hget

/-- Helper: `dupVal` preserves non-`a_box` cell parity when `v ≠ .ptr a_box`. -/
theorem dupVal_nonbox_congr (hB hU : Heap) (a_box : Addr) (v : Val)
    (hvNe : v ≠ .ptr a_box)
    (hUbox : hU.cells a_box = none)
    (hother : ∀ a, a ≠ a_box → hB.cells a = hU.cells a) :
    match dupVal hB v, dupVal hU v with
    | some hB', some hU' =>
        hB'.cells a_box = hB.cells a_box ∧
        hU'.cells a_box = none ∧
        (∀ a, a ≠ a_box → hB'.cells a = hU'.cells a)
    | none, none => True
    | _, _ => False := by
  cases v with
  | scalar _ => exact ⟨rfl, hUbox, hother⟩
  | unit => exact ⟨rfl, hUbox, hother⟩
  | ptr c =>
    have hcb : c ≠ a_box := fun h => hvNe (by rw [h])
    simp only [dupVal, Heap.rcDup]
    rw [hother c hcb]
    cases hU.cells c with
    | none => trivial
    | some obj =>
      by_cases h0 : obj.rc = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        refine ⟨setCell_ne hB c a_box _ (Ne.symm hcb), ?_, ?_⟩
        · rw [setCell_ne hU c a_box _ (Ne.symm hcb)]; exact hUbox
        · intro a ha
          by_cases hac : a = c
          · subst hac; simp [setCell_eq]
          · rw [setCell_ne hB c a _ hac, setCell_ne hU c a _ hac]
            exact hother a ha

/-- Helper: `dropVal` preserves non-`a_box` cell parity when `v ≠ .ptr a_box`. -/
theorem dropVal_nonbox_congr (hB hU : Heap) (a_box : Addr) (v : Val)
    (hvNe : v ≠ .ptr a_box)
    (hUbox : hU.cells a_box = none)
    (hother : ∀ a, a ≠ a_box → hB.cells a = hU.cells a) :
    match dropVal hB v, dropVal hU v with
    | some hB', some hU' =>
        hB'.cells a_box = hB.cells a_box ∧
        hU'.cells a_box = none ∧
        (∀ a, a ≠ a_box → hB'.cells a = hU'.cells a)
    | none, none => True
    | _, _ => False := by
  cases v with
  | scalar _ => exact ⟨rfl, hUbox, hother⟩
  | unit => exact ⟨rfl, hUbox, hother⟩
  | ptr c =>
    have hcb : c ≠ a_box := fun h => hvNe (by rw [h])
    simp only [dropVal, Heap.rcDropLeaf]
    rw [hother c hcb]
    cases hU.cells c with
    | none => trivial
    | some obj =>
      by_cases h0 : obj.rc = 0
      · simp [h0]
      · by_cases h1 : obj.rc = 1
        · simp only [h1, ↓reduceIte]
          refine ⟨freeCell_ne hB c a_box (Ne.symm hcb), ?_, ?_⟩
          · rw [freeCell_ne hU c a_box (Ne.symm hcb)]; exact hUbox
          · intro a ha
            by_cases hac : a = c
            · subst hac; simp [freeCell_eq]
            · rw [freeCell_ne hB c a hac, freeCell_ne hU c a hac]
              exact hother a ha
        · simp only [h0, h1, ↓reduceIte]
          refine ⟨setCell_ne hB c a_box _ (Ne.symm hcb), ?_, ?_⟩
          · rw [setCell_ne hU c a_box _ (Ne.symm hcb)]; exact hUbox
          · intro a ha
            by_cases hac : a = c
            · subst hac; simp [setCell_eq]
            · rw [setCell_ne hB c a _ hac, setCell_ne hU c a _ hac]
              exact hother a ha

/-- Helper: `dropVals` preserves non-`a_box` cell parity when `.ptr a_box ∉ vs`. -/
theorem dropVals_nonbox_congr (hB hU : Heap) (a_box : Addr) (vs : List Val)
    (hnot : .ptr a_box ∉ vs)
    (hUbox : hU.cells a_box = none)
    (hother : ∀ a, a ≠ a_box → hB.cells a = hU.cells a) :
    match dropVals hB vs, dropVals hU vs with
    | some hB', some hU' =>
        hB'.cells a_box = hB.cells a_box ∧
        hU'.cells a_box = none ∧
        (∀ a, a ≠ a_box → hB'.cells a = hU'.cells a)
    | none, none => True
    | _, _ => False := by
  induction vs generalizing hB hU with
  | nil => exact ⟨rfl, hUbox, hother⟩
  | cons v vs ih =>
    have hvNe : v ≠ .ptr a_box := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : .ptr a_box ∉ vs := fun h => hnot (List.mem_cons_of_mem v h)
    simp only [dropVals]
    have hstep := dropVal_nonbox_congr hB hU a_box v hvNe hUbox hother
    cases hdB : dropVal hB v with
    | none =>
      cases hdU : dropVal hU v with
      | none => trivial
      | some _ => simp [hdB, hdU] at hstep
    | some hB1 =>
      cases hdU : dropVal hU v with
      | none => simp [hdB, hdU] at hstep
      | some hU1 =>
        simp only [hdB, hdU] at hstep ⊢
        rcases hstep with ⟨hboxEq, hUbox', hother'⟩
        have hrec := ih hB1 hU1 hnot' hUbox' hother'
        cases hdrB : dropVals hB1 vs with
        | none =>
          cases hdrU : dropVals hU1 vs with
          | none => trivial
          | some _ => simp [hdrB, hdrU] at hrec
        | some hB2 =>
          cases hdrU : dropVals hU1 vs with
          | none => simp [hdrB, hdrU] at hrec
          | some hU2 =>
            simp only [hdrB, hdrU] at hrec ⊢
            exact ⟨hrec.1.trans hboxEq, hrec.2.1, hrec.2.2⟩

/-- Helper: `dupVal` preserves `BoxIsolated`. -/
theorem dupVal_preserves_boxIsolated (h h' : Heap) (a_box : Addr) (boxVar : VarId) (env : Env)
    (v : Val) (hiso : BoxIsolated a_box boxVar h env) (hdup : dupVal h v = some h') :
    BoxIsolated a_box boxVar h' env := by
  cases v with
  | scalar _ => simp [dupVal] at hdup; subst hdup; exact hiso
  | unit => simp [dupVal] at hdup; subst hdup; exact hiso
  | ptr c =>
    refine ⟨hiso.1, ?_⟩
    unfold dupVal Heap.rcDup at hdup
    cases hcc : h.cells c with
    | none => simp [hcc] at hdup
    | some objc =>
      simp only [hcc] at hdup
      split at hdup
      · contradiction
      · injection hdup with hEq; subst hEq
        intro d obj hcd
        by_cases hdc : d = c
        · subst hdc; simp only [setCell_eq, Option.some.injEq] at hcd; subst hcd
          exact hiso.2 d objc hcc
        · rw [setCell_ne h c d _ hdc] at hcd
          exact hiso.2 d obj hcd

/-- Helper: `dropVal` preserves `BoxIsolated`. -/
theorem dropVal_preserves_boxIsolated (h h' : Heap) (a_box : Addr) (boxVar : VarId) (env : Env)
    (v : Val) (hiso : BoxIsolated a_box boxVar h env) (hdrop : dropVal h v = some h') :
    BoxIsolated a_box boxVar h' env := by
  cases v with
  | scalar _ => simp [dropVal] at hdrop; subst hdrop; exact hiso
  | unit => simp [dropVal] at hdrop; subst hdrop; exact hiso
  | ptr c =>
    refine ⟨hiso.1, ?_⟩
    unfold dropVal Heap.rcDropLeaf at hdrop
    cases hcc : h.cells c with
    | none => simp [hcc] at hdrop
    | some objc =>
      simp only [hcc] at hdrop
      split at hdrop
      · contradiction
      · split at hdrop
        · injection hdrop with hEq; subst hEq
          intro d obj hcd
          have hdc : d ≠ c := by intro h; subst h; simp [freeCell_eq] at hcd
          rw [freeCell_ne h c d hdc] at hcd
          exact hiso.2 d obj hcd
        · injection hdrop with hEq; subst hEq
          intro d obj hcd
          by_cases hdc : d = c
          · subst hdc; simp only [setCell_eq, Option.some.injEq] at hcd; subst hcd
            exact hiso.2 d objc hcc
          · rw [setCell_ne h c d _ hdc] at hcd
            exact hiso.2 d obj hcd

/-- Helper: `dropVals` preserves `BoxIsolated`. -/
theorem dropVals_preserves_boxIsolated (h h' : Heap) (a_box : Addr) (boxVar : VarId) (env : Env)
    (vs : List Val) (hiso : BoxIsolated a_box boxVar h env) (hdrops : dropVals h vs = some h') :
    BoxIsolated a_box boxVar h' env := by
  induction vs generalizing h with
  | nil => simp [dropVals] at hdrops; subst hdrops; exact hiso
  | cons v vs ih =>
    simp only [dropVals] at hdrops
    cases hd : dropVal h v with
    | none => simp [hd] at hdrops
    | some h1 =>
      simp only [hd] at hdrops
      exact ih h1 (dropVal_preserves_boxIsolated h h1 a_box boxVar env v hiso hd) hdrops

/-- Helper: `List.mem` in `List.set`. -/
theorem not_mem_set {α : Type} (l : List α) (i : Nat) (x y : α)
    (h1 : y ∉ l) (h2 : y ≠ x) : y ∉ l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons z zs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons, not_or]
      exact ⟨h2, fun h => h1 (List.mem_cons_of_mem z h)⟩
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons, not_or]
      exact ⟨fun h => h1 (h ▸ List.mem_cons_self),
             ih k (fun h => h1 (List.mem_cons_of_mem z h))⟩

/-- Helper: single-step preservation for `phase = 0` or `phase = 2` on a non-`allocBox` op. -/
theorem step_phase02_preserves (plan : SroaUnboxPlan) (phase : Nat) (op : SroaOp)
    (stB stU stB' : ExecState)
    (hphase : phase = 0 ∨ phase = 2)
    (hinv : SroaInv plan phase stB stU)
    (hnoSlot : (opVars op).all (fun v => !(v ∈ plan.slotVars)) = true)
    (hchk : match op with
      | .allocBox _ _ => False
      | .projField dst box _ _ => dst ≠ plan.boxVar ∧ box ≠ plan.boxVar
      | .stealField dst box _ => dst ≠ plan.boxVar ∧ box ≠ plan.boxVar
      | .updateField box _ val => box ≠ plan.boxVar ∧ val ≠ plan.boxVar
      | .dropBox box => box ≠ plan.boxVar
      | .constScalar dst _ => dst ≠ plan.boxVar
      | .mov dst src => dst ≠ plan.boxVar ∧ src ≠ plan.boxVar
      | .scalarAdd dst a b => dst ≠ plan.boxVar ∧ a ≠ plan.boxVar ∧ b ≠ plan.boxVar
      | .rcDupVar v => v ≠ plan.boxVar
      | .rcDropVar v => v ≠ plan.boxVar
      | .escapeCall arg => arg ≠ plan.boxVar)
    (hstepB : stepOp stB op = some stB') :
    ∃ stU', execOps stU (rewriteOp plan op) = some stU' ∧
      SroaInv plan phase stB' stU' := by
  have getNoSlot : ∀ v, v ∈ opVars op → v ∉ plan.slotVars := fun v hv => by
    have := List.all_eq_true.mp hnoSlot v hv; simpa using this
  -- Extract common facts from `SroaInv`
  have hcells : stB.heap.cells = stU.heap.cells := by
    rcases hphase with rfl | rfl <;> exact hinv.1
  have hreg : ∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB.env v = stU.env v := by
    rcases hphase with rfl | rfl
    · exact hinv.2.2.2
    · exact hinv.2
  -- Rewrite `rewriteOp plan op = [op]` for all non-target ops
  have hrew : rewriteOp plan op = [op] := by
    cases op with
    | allocBox _ _ => exact False.elim hchk
    | constScalar _ _ => rfl
    | mov _ _ => rfl
    | scalarAdd _ _ _ => rfl
    | projField _ box _ _ => simp [rewriteOp, hchk.2]
    | stealField _ box _ => simp [rewriteOp, hchk.2]
    | updateField box _ _ => simp [rewriteOp, hchk.1]
    | dropBox box => simp [rewriteOp, hchk]
    | rcDupVar _ => rfl
    | rcDropVar _ => rfl
    | escapeCall _ => rfl
  rw [hrew]
  -- Helper to close `SroaInv` given step results
  have finish : ∀ (stU' : ExecState),
      stepOp stU op = some stU' →
      stB'.heap.cells = stU'.heap.cells →
      (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB'.env v = stU'.env v) →
      (stB.heap.WellFormed → EnvWellFormed stB.heap stB.env →
        stB'.heap.WellFormed ∧ EnvWellFormed stB'.heap stB'.env) →
      ∃ stU'', execOps stU [op] = some stU'' ∧ SroaInv plan phase stB' stU'' := by
    intro stU' hsu hc' hr' hwf'
    refine ⟨stU', by simp [execOps, hsu], ?_⟩
    rcases hphase with rfl | rfl
    · rcases hwf' hinv.2.1 hinv.2.2.1 with ⟨hwf1, hewf1⟩
      exact ⟨hc', hwf1, hewf1, hr'⟩
    · exact ⟨hc', hr'⟩
  cases op with
  | allocBox _ _ => exact False.elim hchk
  | constScalar dst n =>
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    apply finish { stU with env := stU.env.set dst (.scalar n) } rfl hcells
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hreg v hvb hvs]
    · intro hwf hewf
      refine ⟨hwf, fun v x hx => ?_⟩
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hewf v x hx]
  | mov dst src =>
    rcases hchk with ⟨_, hsB⟩
    have heqSrc : stB.env src = stU.env src := hreg src hsB (getNoSlot src (by simp [opVars]))
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    apply finish { stU with env := stU.env.set dst (stU.env src) } rfl hcells
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp [heqSrc]
      · simp [hvd, hreg v hvb hvs]
    · intro hwf hewf
      refine ⟨hwf, fun v x hx => ?_⟩
      by_cases hvd : v = dst
      · subst hvd; simp [hewf src x hx]
      · simp [hvd, hewf v x hx]
  | scalarAdd dst a b =>
    rcases hchk with ⟨_, haB, hbB⟩
    have heqA := hreg a haB (getNoSlot a (by simp [opVars]))
    have heqB := hreg b hbB (getNoSlot b (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hEa : stB.env a <;> cases hEb : stB.env b <;> simp [hEa, hEb] at hstepB
    subst hstepB
    rename_i x y
    apply finish { stU with env := stU.env.set dst (.scalar (x + y)) }
      (by simp [stepOp, ← heqA, ← heqB, hEa, hEb]) hcells
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hreg v hvb hvs]
    · intro hwf hewf
      refine ⟨hwf, fun v z hz => ?_⟩
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hewf v z hz]
  | projField dst box idx isRc =>
    rcases hchk with ⟨_, hbxB⟩
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    by_cases hrc0 : obj.rc = 0
    · simp [hrc0] at hstepB
    · simp only [hrc0] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i fv
      have hfvMem : fv ∈ obj.fields := List.mem_of_getElem? hget
      by_cases hisRc : isRc = true
      · subst hisRc
        simp only [↓reduceIte] at hstepB
        cases hdB : dupVal stB.heap fv <;> simp [hdB] at hstepB
        rename_i hB'
        subst hstepB
        have hcon := dupVal_cells_congr stB.heap stU.heap fv hcells
        rw [hdB] at hcon
        cases hdU : dupVal stU.heap fv with
        | none => simp [hdU] at hcon
        | some hU' =>
          simp only [hdU] at hcon
          apply finish { heap := hU', env := stU.env.set dst fv }
            (by simp [stepOp, ← heqBox, hE, ← hcells, hca, hrc0, hget, hdU]) hcon
          · intro v hvb hvs
            by_cases hvd : v = dst
            · subst hvd; simp
            · simp [hvd, hreg v hvb hvs]
          · intro hwf hewf
            rcases dupVal_preserves_wellFormed stB.heap hB' fv hwf hdB with ⟨hwf', hnext⟩
            refine ⟨hwf', fun v x hx => ?_⟩
            rw [hnext] at hx
            by_cases hvd : v = dst
            · subst hvd; simp only [Env.set_eq]
              intro hfx; rw [hfx] at hfvMem
              exact hwf.2 a obj hca x hx hfvMem
            · simp [hvd, hewf v x hx]
      · simp only [hisRc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstepB
        subst hstepB
        apply finish { stU with env := stU.env.set dst fv }
          (by simp [stepOp, ← heqBox, hE, ← hcells, hca, hrc0, hget, hisRc]) hcells
        · intro v hvb hvs
          by_cases hvd : v = dst
          · subst hvd; simp
          · simp [hvd, hreg v hvb hvs]
        · intro hwf hewf
          refine ⟨hwf, fun v x hx => ?_⟩
          by_cases hvd : v = dst
          · subst hvd; simp only [Env.set_eq]
            intro hfx; rw [hfx] at hfvMem
            exact hwf.2 a obj hca x hx hfvMem
          · simp [hvd, hewf v x hx]
  | stealField dst box idx =>
    rcases hchk with ⟨_, hbxB⟩
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    by_cases hrc1 : obj.rc = 1
    · simp only [hrc1] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i fv
      have hfvMem : fv ∈ obj.fields := List.mem_of_getElem? hget
      cases hdB : dropVals (stB.heap.freeCell a) (obj.fields.eraseIdx idx) <;> simp [hdB] at hstepB
      rename_i hB'
      subst hstepB
      have hfreeEq : (stB.heap.freeCell a).cells = (stU.heap.freeCell a).cells := by
        funext x; by_cases hxa : x = a <;> simp [Heap.freeCell, Heap.setCell, hxa, hcells]
      have hcon := dropVals_cells_congr _ _ (obj.fields.eraseIdx idx) hfreeEq
      rw [hdB] at hcon
      cases hdU : dropVals (stU.heap.freeCell a) (obj.fields.eraseIdx idx) with
      | none => simp [hdU] at hcon
      | some hU' =>
        simp only [hdU] at hcon
        apply finish { heap := hU', env := stU.env.set dst fv }
          (by simp [stepOp, ← heqBox, hE, ← hcells, hca, hrc1, hget, hdU]) hcon
        · intro v hvb hvs
          by_cases hvd : v = dst
          · subst hvd; simp
          · simp [hvd, hreg v hvb hvs]
        · intro hwf hewf
          have hwfFree : (stB.heap.freeCell a).WellFormed := by
            refine ⟨fun x hx => ?_, fun c o hcc x hx => ?_⟩
            · by_cases hxa : x = a
              · subst hxa; simp [freeCell_eq]
              · rw [freeCell_ne _ _ _ hxa]; exact hwf.1 x hx
            · have hca' : c ≠ a := by intro h; subst h; simp [freeCell_eq] at hcc
              rw [freeCell_ne _ _ _ hca'] at hcc
              exact hwf.2 c o hcc x hx
          rcases dropVals_preserves_wellFormed _ hB' _ hwfFree hdB with ⟨hwf', hnext⟩
          refine ⟨hwf', fun v x hx => ?_⟩
          rw [hnext] at hx
          by_cases hvd : v = dst
          · subst hvd; simp only [Env.set_eq]
            intro hfx; rw [hfx] at hfvMem
            exact hwf.2 a obj hca x hx hfvMem
          · simp [hvd, hewf v x hx]
    · simp [hrc1] at hstepB
  | updateField box idx valVar =>
    rcases hchk with ⟨hbxB, hvalB⟩
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    have heqVal := hreg valVar hvalB (getNoSlot valVar (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    by_cases hrc1 : obj.rc = 1
    · simp only [hrc1] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i oldv
      have hstepB' : (match dropVal (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })) oldv with
          | some h' => some { stB with heap := h' }
          | none => none) = some stB' := by rw [hrc1]; exact hstepB
      cases hdB : dropVal (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })) oldv with
      | none => simp [hdB] at hstepB'
      | some hB' =>
      simp only [hdB, Option.some.injEq] at hstepB'
      subst hstepB'
      have hupdEq : (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })).cells =
          (stU.heap.setCell a (some { obj with fields := obj.fields.set idx (stU.env valVar) })).cells := by
        funext x; by_cases hxa : x = a <;> simp [Heap.setCell, hxa, hcells, heqVal]
      have hcon := dropVal_cells_congr _ _ oldv hupdEq
      rw [hdB] at hcon
      cases hdU : dropVal (stU.heap.setCell a (some { obj with fields := obj.fields.set idx (stU.env valVar) })) oldv with
      | none => simp [hdU] at hcon
      | some hU' =>
        simp only [hdU] at hcon
        apply finish { stU with heap := hU' }
          (by simp only [stepOp, ← heqBox, hE, ← hcells, hca, hrc1, ↓reduceIte, hget]; rw [← hrc1, hdU]) hcon hreg
        · intro hwf hewf
          have hwfUpd : (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })).WellFormed := by
            refine ⟨fun x hx => ?_, fun c o hcc x hx => ?_⟩
            · have hxa : x ≠ a := by
                intro h; subst h; have := hwf.1 x hx; rw [this] at hca; contradiction
              rw [setCell_ne _ _ _ _ hxa]; exact hwf.1 x hx
            · by_cases hca' : c = a
              · subst hca'
                simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
                exact not_mem_set obj.fields idx (stB.env valVar) (.ptr x)
                  (hwf.2 c obj hca x hx) (Ne.symm (hewf valVar x hx))
              · rw [setCell_ne _ _ _ _ hca'] at hcc
                exact hwf.2 c o hcc x hx
          rcases dropVal_preserves_wellFormed _ hB' oldv hwfUpd hdB with ⟨hwf', hnext⟩
          exact ⟨hwf', fun v x hx => hewf v x (hnext ▸ hx)⟩
    · simp [hrc1] at hstepB
  | dropBox box =>
    have heqBox := hreg box hchk (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    cases hdB : stB.heap.rcDropBox a <;> simp [hdB] at hstepB
    rename_i hB'
    subst hstepB
    unfold Heap.rcDropBox at hdB
    cases hca : stB.heap.cells a with
    | none => simp [hca] at hdB
    | some obj =>
      simp only [hca] at hdB
      by_cases hrc0 : obj.rc = 0
      · simp [hrc0] at hdB
      · by_cases hrc1 : obj.rc = 1
        · simp only [hrc1, Nat.one_ne_zero, ↓reduceIte] at hdB
          have hfreeEq : (stB.heap.freeCell a).cells = (stU.heap.freeCell a).cells := by
            funext x; by_cases hxa : x = a <;> simp [Heap.freeCell, Heap.setCell, hxa, hcells]
          have hcon := dropVals_cells_congr _ _ obj.fields hfreeEq
          rw [hdB] at hcon
          cases hdU : dropVals (stU.heap.freeCell a) obj.fields with
          | none => simp [hdU] at hcon
          | some hU' =>
            simp only [hdU] at hcon
            have hdropU : stU.heap.rcDropBox a = some hU' := by
              unfold Heap.rcDropBox; rw [← hcells, hca]; simp [hrc1, hdU]
            apply finish { stU with heap := hU' }
              (by simp [stepOp, ← heqBox, hE, hdropU]) hcon hreg
            · intro hwf hewf
              have hwfFree : (stB.heap.freeCell a).WellFormed := by
                refine ⟨fun x hx => ?_, fun c o hcc x hx => ?_⟩
                · by_cases hxa : x = a
                  · subst hxa; simp [freeCell_eq]
                  · rw [freeCell_ne _ _ _ hxa]; exact hwf.1 x hx
                · have hca' : c ≠ a := by intro h; subst h; simp [freeCell_eq] at hcc
                  rw [freeCell_ne _ _ _ hca'] at hcc
                  exact hwf.2 c o hcc x hx
              rcases dropVals_preserves_wellFormed _ hB' _ hwfFree hdB with ⟨hwf', hnext⟩
              exact ⟨hwf', fun v x hx => hewf v x (hnext ▸ hx)⟩
        · simp only [hrc0, hrc1, ↓reduceIte, Option.some.injEq] at hdB
          subst hdB
          let hU' := stU.heap.setCell a (some { obj with rc := obj.rc - 1 })
          have hdropU : stU.heap.rcDropBox a = some hU' := by
            unfold Heap.rcDropBox; rw [← hcells, hca]; simp [hrc0, hrc1, hU']
          have hcon : (stB.heap.setCell a (some { obj with rc := obj.rc - 1 })).cells = hU'.cells := by
            funext x; by_cases hxa : x = a <;> simp [hU', Heap.setCell, hxa, hcells]
          apply finish { stU with heap := hU' }
            (by simp [stepOp, ← heqBox, hE, hdropU]) hcon hreg
          · intro hwf hewf
            refine ⟨⟨fun x hx => ?_, fun c o hcc x hx => ?_⟩, hewf⟩
            · have hxa : x ≠ a := by
                intro h; subst h; have := hwf.1 x hx; rw [this] at hca; contradiction
              rw [setCell_ne _ _ _ _ hxa]; exact hwf.1 x hx
            · by_cases hca' : c = a
              · subst hca'; simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
                exact hwf.2 c obj hca x hx
              · rw [setCell_ne _ _ _ _ hca'] at hcc; exact hwf.2 c o hcc x hx
  | rcDupVar v =>
    have heqV := hreg v hchk (getNoSlot v (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hdB : dupVal stB.heap (stB.env v) <;> simp [hdB] at hstepB
    rename_i hB'
    subst hstepB
    have hcon := dupVal_cells_congr stB.heap stU.heap (stB.env v) hcells
    rw [hdB] at hcon
    cases hdU : dupVal stU.heap (stB.env v) with
    | none => simp [hdU] at hcon
    | some hU' =>
      simp only [hdU] at hcon
      apply finish { stU with heap := hU' }
        (by simp [stepOp, ← heqV, hdU]) hcon hreg
      · intro hwf hewf
        rcases dupVal_preserves_wellFormed stB.heap hB' _ hwf hdB with ⟨hwf', hnext⟩
        exact ⟨hwf', fun w x hx => hewf w x (hnext ▸ hx)⟩
  | rcDropVar v =>
    have heqV := hreg v hchk (getNoSlot v (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hdB : dropVal stB.heap (stB.env v) <;> simp [hdB] at hstepB
    rename_i hB'
    subst hstepB
    have hcon := dropVal_cells_congr stB.heap stU.heap (stB.env v) hcells
    rw [hdB] at hcon
    cases hdU : dropVal stU.heap (stB.env v) with
    | none => simp [hdU] at hcon
    | some hU' =>
      simp only [hdU] at hcon
      apply finish { stU with heap := hU' }
        (by simp [stepOp, ← heqV, hdU]) hcon hreg
      · intro hwf hewf
        rcases dropVal_preserves_wellFormed stB.heap hB' _ hwf hdB with ⟨hwf', hnext⟩
        exact ⟨hwf', fun w x hx => hewf w x (hnext ▸ hx)⟩
  | escapeCall arg =>
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    exact finish stU rfl hcells hreg (fun hwf hewf => ⟨hwf, hewf⟩)

/-- Helper: single-step preservation for `phase = 1` on any non-target instruction. -/
theorem step_phase1_other_preserves (plan : SroaUnboxPlan) (op : SroaOp)
    (stB stU stB' : ExecState)
    (hinv : SroaInv plan 1 stB stU)
    (hnoSlot : (opVars op).all (fun v => !(v ∈ plan.slotVars)) = true)
    (hchk : match op with
      | .allocBox _ _ => False
      | .projField dst box _ _ => dst ≠ plan.boxVar ∧ box ≠ plan.boxVar
      | .stealField dst box _ => dst ≠ plan.boxVar ∧ box ≠ plan.boxVar
      | .updateField box _ val => box ≠ plan.boxVar ∧ val ≠ plan.boxVar
      | .dropBox box => box ≠ plan.boxVar
      | .constScalar dst _ => dst ≠ plan.boxVar
      | .mov dst src => dst ≠ plan.boxVar ∧ src ≠ plan.boxVar
      | .scalarAdd dst a b => dst ≠ plan.boxVar ∧ a ≠ plan.boxVar ∧ b ≠ plan.boxVar
      | .rcDupVar v => v ≠ plan.boxVar
      | .rcDropVar v => v ≠ plan.boxVar
      | .escapeCall arg => arg ≠ plan.boxVar)
    (hstepB : stepOp stB op = some stB') :
    ∃ stU', execOps stU (rewriteOp plan op) = some stU' ∧
      SroaInv plan 1 stB' stU' := by
  rcases hinv with ⟨a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩
  have getNoSlot : ∀ v, v ∈ opVars op → v ∉ plan.slotVars := fun v hv => by
    have := List.all_eq_true.mp hnoSlot v hv; simpa using this
  have hrew : rewriteOp plan op = [op] := by
    cases op with
    | allocBox _ _ => exact False.elim hchk
    | constScalar _ _ => rfl
    | mov _ _ => rfl
    | scalarAdd _ _ _ => rfl
    | projField _ box _ _ => simp [rewriteOp, hchk.2]
    | stealField _ box _ => simp [rewriteOp, hchk.2]
    | updateField box _ _ => simp [rewriteOp, hchk.1]
    | dropBox box => simp [rewriteOp, hchk]
    | rcDupVar _ => rfl
    | rcDropVar _ => rfl
    | escapeCall _ => rfl
  rw [hrew]
  -- Helper: setting a non-slot variable `dst` doesn't change `plan.slotVars.map stU.env`
  have mapSetNonSlot : ∀ dst val, dst ∉ plan.slotVars →
      plan.slotVars.map (stU.env.set dst val) = plan.slotVars.map stU.env := by
    intro dst val hns
    apply List.map_congr_left
    intro s hs
    have hsd : s ≠ dst := fun h => hns (h ▸ hs)
    exact Env.set_ne stU.env dst s val hsd
  cases op with
  | allocBox _ _ => exact False.elim hchk
  | constScalar dst n =>
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    have hdS := getNoSlot dst (by simp [opVars])
    refine ⟨{ stU with env := stU.env.set dst (.scalar n) }, rfl, a_box, fs, ?_, hBbox, hUbox, hother, ?_, ?_, ?_⟩
    · simp [Env.set_ne _ _ _ _ (Ne.symm hchk), hboxEnv]
    · rw [mapSetNonSlot dst _ hdS]; exact hfs
    · refine ⟨fun v hvb => ?_, hiso.2⟩
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hiso.1 v hvb]
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hreg v hvb hvs]
  | mov dst src =>
    rcases hchk with ⟨hdB, hsB⟩
    have hdS := getNoSlot dst (by simp [opVars])
    have heqSrc := hreg src hsB (getNoSlot src (by simp [opVars]))
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    refine ⟨{ stU with env := stU.env.set dst (stU.env src) }, rfl, a_box, fs, ?_, hBbox, hUbox, hother, ?_, ?_, ?_⟩
    · simp [Env.set_ne _ _ _ _ (Ne.symm hdB), hboxEnv]
    · rw [mapSetNonSlot dst _ hdS]; exact hfs
    · refine ⟨fun v hvb => ?_, hiso.2⟩
      by_cases hvd : v = dst
      · subst hvd; simp [hiso.1 src hsB]
      · simp [hvd, hiso.1 v hvb]
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp [heqSrc]
      · simp [hvd, hreg v hvb hvs]
  | scalarAdd dst a b =>
    rcases hchk with ⟨hdB, haB, hbB⟩
    have hdS := getNoSlot dst (by simp [opVars])
    have heqA := hreg a haB (getNoSlot a (by simp [opVars]))
    have heqB := hreg b hbB (getNoSlot b (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hEa : stB.env a <;> cases hEb : stB.env b <;> simp [hEa, hEb] at hstepB
    subst hstepB
    rename_i x y
    refine ⟨{ stU with env := stU.env.set dst (.scalar (x + y)) },
      by simp [execOps, stepOp, ← heqA, ← heqB, hEa, hEb],
      a_box, fs, ?_, hBbox, hUbox, hother, ?_, ?_, ?_⟩
    · simp [Env.set_ne _ _ _ _ (Ne.symm hdB), hboxEnv]
    · rw [mapSetNonSlot dst _ hdS]; exact hfs
    · refine ⟨fun v hvb => ?_, hiso.2⟩
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hiso.1 v hvb]
    · intro v hvb hvs
      by_cases hvd : v = dst
      · subst hvd; simp
      · simp [hvd, hreg v hvb hvs]
  | projField dst box idx isRc =>
    rcases hchk with ⟨hdB, hbxB⟩
    have hdS := getNoSlot dst (by simp [opVars])
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    have hab : a ≠ a_box := by
      intro h; subst h; exact hiso.1 box hbxB hE
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    have hcaU : stU.heap.cells a = some obj := by rw [← hother a hab]; exact hca
    by_cases hrc0 : obj.rc = 0
    · simp [hrc0] at hstepB
    · simp only [hrc0] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i fv
      have hfvNe : fv ≠ .ptr a_box := fun h =>
        hiso.2 a obj hca (h ▸ List.mem_of_getElem? hget)
      by_cases hisRc : isRc = true
      · subst hisRc
        simp only [↓reduceIte] at hstepB
        cases hdB' : dupVal stB.heap fv <;> simp [hdB'] at hstepB
        rename_i hB'
        subst hstepB
        have hcon := dupVal_nonbox_congr stB.heap stU.heap a_box fv hfvNe hUbox hother
        rw [hdB'] at hcon
        cases hdU : dupVal stU.heap fv with
        | none => simp [hdU] at hcon
        | some hU' =>
          simp only [hdU] at hcon
          rcases hcon with ⟨hBbox', hUbox', hother'⟩
          have hiso' := dupVal_preserves_boxIsolated stB.heap hB' a_box plan.boxVar stB.env fv hiso hdB'
          refine ⟨{ heap := hU', env := stU.env.set dst fv },
            by simp [execOps, stepOp, ← heqBox, hE, hcaU, hrc0, hget, hdU],
            a_box, fs, ?_, hBbox'.trans hBbox, hUbox', hother', ?_, ?_, ?_⟩
          · simp [Env.set_ne _ _ _ _ (Ne.symm hdB), hboxEnv]
          · rw [mapSetNonSlot dst _ hdS]; exact hfs
          · refine ⟨fun v hvb => ?_, hiso'.2⟩
            by_cases hvd : v = dst
            · subst hvd; simp [hfvNe]
            · simp [hvd, hiso'.1 v hvb]
          · intro v hvb hvs
            by_cases hvd : v = dst
            · subst hvd; simp
            · simp [hvd, hreg v hvb hvs]
      · simp only [hisRc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstepB
        subst hstepB
        refine ⟨{ stU with env := stU.env.set dst fv },
          by simp [execOps, stepOp, ← heqBox, hE, hcaU, hrc0, hget, hisRc],
          a_box, fs, ?_, hBbox, hUbox, hother, ?_, ?_, ?_⟩
        · simp [Env.set_ne _ _ _ _ (Ne.symm hdB), hboxEnv]
        · rw [mapSetNonSlot dst _ hdS]; exact hfs
        · refine ⟨fun v hvb => ?_, hiso.2⟩
          by_cases hvd : v = dst
          · subst hvd; simp [hfvNe]
          · simp [hvd, hiso.1 v hvb]
        · intro v hvb hvs
          by_cases hvd : v = dst
          · subst hvd; simp
          · simp [hvd, hreg v hvb hvs]
  | stealField dst box idx =>
    rcases hchk with ⟨hdB, hbxB⟩
    have hdS := getNoSlot dst (by simp [opVars])
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    have hab : a ≠ a_box := by
      intro h; subst h; exact hiso.1 box hbxB hE
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    have hcaU : stU.heap.cells a = some obj := by rw [← hother a hab]; exact hca
    by_cases hrc1 : obj.rc = 1
    · simp only [hrc1] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i fv
      have hfvNe : fv ≠ .ptr a_box := fun h =>
        hiso.2 a obj hca (h ▸ List.mem_of_getElem? hget)
      have hnotErase : .ptr a_box ∉ obj.fields.eraseIdx idx := fun h =>
        hiso.2 a obj hca (List.mem_of_mem_eraseIdx h)
      cases hdB' : dropVals (stB.heap.freeCell a) (obj.fields.eraseIdx idx) <;> simp [hdB'] at hstepB
      rename_i hB'
      subst hstepB
      have hUboxFree : (stU.heap.freeCell a).cells a_box = none := by
        rw [freeCell_ne stU.heap a a_box (Ne.symm hab)]; exact hUbox
      have hotherFree : ∀ x, x ≠ a_box → (stB.heap.freeCell a).cells x = (stU.heap.freeCell a).cells x := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa; simp [freeCell_eq]
        · rw [freeCell_ne _ _ _ hxa, freeCell_ne _ _ _ hxa]; exact hother x hx
      have hcon := dropVals_nonbox_congr _ _ a_box _ hnotErase hUboxFree hotherFree
      rw [hdB'] at hcon
      cases hdU : dropVals (stU.heap.freeCell a) (obj.fields.eraseIdx idx) with
      | none => simp [hdU] at hcon
      | some hU' =>
        simp only [hdU] at hcon
        rcases hcon with ⟨hBbox', hUbox', hother'⟩
        have hisoFree : BoxIsolated a_box plan.boxVar (stB.heap.freeCell a) stB.env := by
          refine ⟨hiso.1, fun c o hcc => ?_⟩
          have hca' : c ≠ a := by intro h; subst h; simp [freeCell_eq] at hcc
          rw [freeCell_ne _ _ _ hca'] at hcc
          exact hiso.2 c o hcc
        have hiso' := dropVals_preserves_boxIsolated _ hB' a_box plan.boxVar stB.env _ hisoFree hdB'
        refine ⟨{ heap := hU', env := stU.env.set dst fv },
          by simp [execOps, stepOp, ← heqBox, hE, hcaU, hrc1, hget, hdU],
          a_box, fs, ?_, ?_, hUbox', hother', ?_, ?_, ?_⟩
        · simp [Env.set_ne _ _ _ _ (Ne.symm hdB), hboxEnv]
        · rw [hBbox', freeCell_ne _ _ _ (Ne.symm hab)]; exact hBbox
        · rw [mapSetNonSlot dst _ hdS]; exact hfs
        · refine ⟨fun v hvb => ?_, hiso'.2⟩
          by_cases hvd : v = dst
          · subst hvd; simp [hfvNe]
          · simp [hvd, hiso'.1 v hvb]
        · intro v hvb hvs
          by_cases hvd : v = dst
          · subst hvd; simp
          · simp [hvd, hreg v hvb hvs]
    · simp [hrc1] at hstepB
  | updateField box idx valVar =>
    rcases hchk with ⟨hbxB, hvalB⟩
    have heqBox := hreg box hbxB (getNoSlot box (by simp [opVars]))
    have heqVal := hreg valVar hvalB (getNoSlot valVar (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    have hab : a ≠ a_box := by
      intro h; subst h; exact hiso.1 box hbxB hE
    cases hca : stB.heap.cells a <;> simp [hca] at hstepB
    rename_i obj
    have hcaU : stU.heap.cells a = some obj := by rw [← hother a hab]; exact hca
    by_cases hrc1 : obj.rc = 1
    · simp only [hrc1] at hstepB
      cases hget : obj.fields[idx]? <;> simp [hget] at hstepB
      rename_i oldv
      have holdNe : oldv ≠ .ptr a_box := fun h =>
        hiso.2 a obj hca (h ▸ List.mem_of_getElem? hget)
      have hstepB' : (match dropVal (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })) oldv with
          | some h' => some { stB with heap := h' }
          | none => none) = some stB' := by rw [hrc1]; exact hstepB
      cases hdB' : dropVal (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })) oldv with
      | none => simp [hdB'] at hstepB'
      | some hB' =>
      simp only [hdB', Option.some.injEq] at hstepB'
      subst hstepB'
      have hUboxUpd : (stU.heap.setCell a (some { obj with fields := obj.fields.set idx (stU.env valVar) })).cells a_box = none := by
        rw [setCell_ne stU.heap a a_box _ (Ne.symm hab)]; exact hUbox
      have hotherUpd : ∀ x, x ≠ a_box →
          (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })).cells x =
          (stU.heap.setCell a (some { obj with fields := obj.fields.set idx (stU.env valVar) })).cells x := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa; simp [setCell_eq, heqVal]
        · rw [setCell_ne _ _ _ _ hxa, setCell_ne _ _ _ _ hxa]; exact hother x hx
      have hcon := dropVal_nonbox_congr _ _ a_box oldv holdNe hUboxUpd hotherUpd
      rw [hdB'] at hcon
      cases hdU : dropVal (stU.heap.setCell a (some { obj with fields := obj.fields.set idx (stU.env valVar) })) oldv with
      | none => simp [hdU] at hcon
      | some hU' =>
        simp only [hdU] at hcon
        rcases hcon with ⟨hBbox', hUbox', hother'⟩
        have hisoUpd : BoxIsolated a_box plan.boxVar
            (stB.heap.setCell a (some { obj with fields := obj.fields.set idx (stB.env valVar) })) stB.env := by
          refine ⟨hiso.1, fun c o hcc => ?_⟩
          by_cases hca' : c = a
          · subst hca'; simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
            exact not_mem_set obj.fields idx (stB.env valVar) (.ptr a_box)
              (hiso.2 c obj hca) (Ne.symm (hiso.1 valVar hvalB))
          · rw [setCell_ne _ _ _ _ hca'] at hcc; exact hiso.2 c o hcc
        have hiso' := dropVal_preserves_boxIsolated _ hB' a_box plan.boxVar stB.env oldv hisoUpd hdB'
        refine ⟨{ stU with heap := hU' },
          by simp only [execOps, stepOp, ← heqBox, hE, hcaU, hrc1, ↓reduceIte, hget]; rw [← hrc1, hdU],
          a_box, fs, hboxEnv, ?_, hUbox', hother', hfs, hiso', hreg⟩
        rw [hBbox', setCell_ne _ _ _ _ (Ne.symm hab)]; exact hBbox
    · simp [hrc1] at hstepB
  | dropBox box =>
    have heqBox := hreg box hchk (getNoSlot box (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hE : stB.env box <;> simp [hE] at hstepB
    rename_i a
    have hab : a ≠ a_box := by
      intro h; subst h; exact hiso.1 box hchk hE
    cases hdB' : stB.heap.rcDropBox a <;> simp [hdB'] at hstepB
    rename_i hB'
    subst hstepB
    unfold Heap.rcDropBox at hdB'
    cases hca : stB.heap.cells a with
    | none => simp [hca] at hdB'
    | some obj =>
      have hcaU : stU.heap.cells a = some obj := by rw [← hother a hab]; exact hca
      simp only [hca] at hdB'
      by_cases hrc0 : obj.rc = 0
      · simp [hrc0] at hdB'
      · by_cases hrc1 : obj.rc = 1
        · simp only [hrc1, Nat.one_ne_zero, ↓reduceIte] at hdB'
          have hUboxFree : (stU.heap.freeCell a).cells a_box = none := by
            rw [freeCell_ne stU.heap a a_box (Ne.symm hab)]; exact hUbox
          have hotherFree : ∀ x, x ≠ a_box →
              (stB.heap.freeCell a).cells x = (stU.heap.freeCell a).cells x := by
            intro x hx
            by_cases hxa : x = a
            · subst hxa; simp [freeCell_eq]
            · rw [freeCell_ne _ _ _ hxa, freeCell_ne _ _ _ hxa]; exact hother x hx
          have hcon := dropVals_nonbox_congr _ _ a_box obj.fields (hiso.2 a obj hca) hUboxFree hotherFree
          rw [hdB'] at hcon
          cases hdU : dropVals (stU.heap.freeCell a) obj.fields with
          | none => simp [hdU] at hcon
          | some hU' =>
            simp only [hdU] at hcon
            rcases hcon with ⟨hBbox', hUbox', hother'⟩
            have hdropU : stU.heap.rcDropBox a = some hU' := by
              unfold Heap.rcDropBox; rw [hcaU]; simp [hrc1, hdU]
            have hisoFree : BoxIsolated a_box plan.boxVar (stB.heap.freeCell a) stB.env := by
              refine ⟨hiso.1, fun c o hcc => ?_⟩
              have hca' : c ≠ a := by intro h; subst h; simp [freeCell_eq] at hcc
              rw [freeCell_ne _ _ _ hca'] at hcc; exact hiso.2 c o hcc
            have hiso' := dropVals_preserves_boxIsolated _ hB' a_box plan.boxVar stB.env _ hisoFree hdB'
            refine ⟨{ stU with heap := hU' },
              by simp [execOps, stepOp, ← heqBox, hE, hdropU],
              a_box, fs, hboxEnv, ?_, hUbox', hother', hfs, hiso', hreg⟩
            rw [hBbox', freeCell_ne _ _ _ (Ne.symm hab)]; exact hBbox
        · simp only [hrc0, hrc1, ↓reduceIte, Option.some.injEq] at hdB'
          subst hdB'
          let hU' := stU.heap.setCell a (some { obj with rc := obj.rc - 1 })
          have hdropU : stU.heap.rcDropBox a = some hU' := by
            unfold Heap.rcDropBox; rw [hcaU]; simp [hrc0, hrc1, hU']
          have hiso' : BoxIsolated a_box plan.boxVar
              (stB.heap.setCell a (some { obj with rc := obj.rc - 1 })) stB.env := by
            refine ⟨hiso.1, fun c o hcc => ?_⟩
            by_cases hca' : c = a
            · subst hca'; simp only [setCell_eq, Option.some.injEq] at hcc; subst hcc
              exact hiso.2 c obj hca
            · rw [setCell_ne _ _ _ _ hca'] at hcc; exact hiso.2 c o hcc
          refine ⟨{ stU with heap := hU' },
            by simp [execOps, stepOp, ← heqBox, hE, hdropU],
            a_box, fs, hboxEnv, ?_, ?_, ?_, hfs, hiso', hreg⟩
          · rw [setCell_ne _ _ _ _ (Ne.symm hab)]; exact hBbox
          · rw [setCell_ne _ _ _ _ (Ne.symm hab)]; exact hUbox
          · intro x hx
            by_cases hxa : x = a
            · subst hxa; simp [hU', setCell_eq]
            · rw [setCell_ne _ _ _ _ hxa, setCell_ne _ _ _ _ hxa]; exact hother x hx
  | rcDupVar v =>
    have heqV := hreg v hchk (getNoSlot v (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hdB' : dupVal stB.heap (stB.env v) <;> simp [hdB'] at hstepB
    rename_i hB'
    subst hstepB
    have hcon := dupVal_nonbox_congr stB.heap stU.heap a_box (stB.env v) (hiso.1 v hchk) hUbox hother
    rw [hdB'] at hcon
    cases hdU : dupVal stU.heap (stB.env v) with
    | none => simp [hdU] at hcon
    | some hU' =>
      simp only [hdU] at hcon
      rcases hcon with ⟨hBbox', hUbox', hother'⟩
      have hiso' := dupVal_preserves_boxIsolated stB.heap hB' a_box plan.boxVar stB.env _ hiso hdB'
      refine ⟨{ stU with heap := hU' },
        by simp [execOps, stepOp, ← heqV, hdU],
        a_box, fs, hboxEnv, hBbox'.trans hBbox, hUbox', hother', hfs, hiso', hreg⟩
  | rcDropVar v =>
    have heqV := hreg v hchk (getNoSlot v (by simp [opVars]))
    simp only [stepOp] at hstepB
    cases hdB' : dropVal stB.heap (stB.env v) <;> simp [hdB'] at hstepB
    rename_i hB'
    subst hstepB
    have hcon := dropVal_nonbox_congr stB.heap stU.heap a_box (stB.env v) (hiso.1 v hchk) hUbox hother
    rw [hdB'] at hcon
    cases hdU : dropVal stU.heap (stB.env v) with
    | none => simp [hdU] at hcon
    | some hU' =>
      simp only [hdU] at hcon
      rcases hcon with ⟨hBbox', hUbox', hother'⟩
      have hiso' := dropVal_preserves_boxIsolated stB.heap hB' a_box plan.boxVar stB.env _ hiso hdB'
      refine ⟨{ stU with heap := hU' },
        by simp [execOps, stepOp, ← heqV, hdU],
        a_box, fs, hboxEnv, hBbox'.trans hBbox, hUbox', hother', hfs, hiso', hreg⟩
  | escapeCall arg =>
    simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
    exact ⟨stU, rfl, a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩

/-- **Multi-Step SROA Aggregate Scalar Unboxing Bisimulation (`sroa_unbox_ops_bisim`)**:
    For any instruction list `ops` passing `checkSingleBoxRegion` and `slotsFresh`,
    if boxed execution succeeds (`execOps stB ops = some stB'`), then unboxed execution
    (`execOps stU (rewriteOps plan ops)`) ALSO succeeds with `stU'` satisfying `SroaInv`
    at `endPhase plan.boxVar phase ops`. -/
theorem sroa_unbox_ops_bisim (plan : SroaUnboxPlan) (ops : List SroaOp) (phase : Nat)
    (stB stU stB' : ExecState)
    (hphase : phase = 0 ∨ phase = 1 ∨ phase = 2)
    (hdist : allDistinct plan.slotVars = true)
    (_hboxNotSlot : plan.boxVar ∉ plan.slotVars)
    (hfv : ops.all (fun op => (opVars op).all (fun v => !(v ∈ plan.slotVars))) = true)
    (hlife : checkSingleBoxRegion plan.boxVar plan.slotVars.length phase ops = true)
    (hinv : SroaInv plan phase stB stU)
    (hexecB : execOps stB ops = some stB') :
    ∃ stU', execOps stU (rewriteOps plan ops) = some stU' ∧
      SroaInv plan (endPhase plan.boxVar phase ops) stB' stU' := by
  induction ops generalizing phase stB stU with
  | nil =>
    simp only [execOps, Option.some.injEq] at hexecB; subst hexecB
    exact ⟨stU, rfl, hinv⟩
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hfv
    rcases hfv with ⟨hnoSlot, hfvRest⟩
    simp only [execOps] at hexecB
    cases hstepB : stepOp stB op with
    | none => simp [hstepB] at hexecB
    | some stB1 =>
      simp only [hstepB] at hexecB
      simp only [rewriteOps, List.flatMap_cons, execOps_append]
      -- Helper to advance induction after one step
      have advance : ∀ (p1 : Nat) (stU1 : ExecState),
          (p1 = 0 ∨ p1 = 1 ∨ p1 = 2) →
          p1 = stepPhase plan.boxVar phase op →
          execOps stU (rewriteOp plan op) = some stU1 →
          checkSingleBoxRegion plan.boxVar plan.slotVars.length p1 rest = true →
          SroaInv plan p1 stB1 stU1 →
          ∃ stU', (match execOps stU (rewriteOp plan op) with
            | some st1 => execOps st1 (rest.flatMap (rewriteOp plan))
            | none => none) = some stU' ∧
            SroaInv plan (endPhase plan.boxVar phase (op :: rest)) stB' stU' := by
        intro p1 stU1 hp1 hp1Eq hrewExec hlife1 hinv1
        rw [hrewExec]
        simp only [endPhase, ← hp1Eq]
        exact ih p1 stB1 stU1 hp1 hfvRest hlife1 hinv1 hexecB
      cases op with
      | allocBox dst fieldVars =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hlife
        rcases hlife with ⟨⟨⟨⟨hdstEq, hph0⟩, hlen⟩, hboxNotIn⟩, hlife1⟩
        subst hdstEq; subst hph0
        rcases hinv with ⟨hcells, hwf, hewf, hreg⟩
        simp only [stepOp, Option.some.injEq] at hstepB; subst hstepB
        have hdisj : ∀ v, v ∈ fieldVars → v ∉ plan.slotVars := fun v hv => by
          have := List.all_eq_true.mp hnoSlot v (by simp [opVars, hv])
          simpa using this
        have hrew : rewriteOp plan (.allocBox plan.boxVar fieldVars) =
            emitInitMoves plan.slotVars fieldVars := by
          simp [rewriteOp]
        rcases execOps_emitInitMoves stU plan.slotVars fieldVars hlen.symm hdist hdisj with
          ⟨envU1, hexecU1, hmapU1, hotherU1⟩
        have hmapEq : fieldVars.map stB.env = fieldVars.map stU.env := by
          apply List.map_congr_left
          intro v hv
          have hvb : v ≠ plan.boxVar := fun h => hboxNotIn (h ▸ hv)
          exact hreg v hvb (hdisj v hv)
        let a_box := stB.heap.nextAddr
        apply advance 1 { heap := stU.heap, env := envU1 } (Or.inr (Or.inl rfl)) (by simp)
          (by rw [hrew]; exact hexecU1) hlife1
        refine ⟨a_box, fieldVars.map stB.env, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Heap.alloc, a_box]
        · simp [Heap.alloc, a_box]
        · rw [← hcells]; exact hwf.1 a_box (Nat.le_refl _)
        · intro a ha; simp [Heap.alloc, a_box, ha, hcells]
        · rw [hmapU1, hmapEq]
        · refine ⟨fun v hvb => ?_, fun c obj hcc => ?_⟩
          · dsimp only; rw [Env.set_ne _ _ _ _ hvb]; exact hewf v a_box (Nat.le_refl _)
          · by_cases hca : c = a_box
            · subst hca
              simp only [Heap.alloc, a_box, ↓reduceIte, Option.some.injEq] at hcc
              subst hcc
              intro hmem
              rcases List.mem_map.mp hmem with ⟨v, _, hvEq⟩
              exact hewf v a_box (Nat.le_refl _) hvEq
            · simp only [Heap.alloc, a_box, hca, ↓reduceIte] at hcc
              exact hwf.2 c obj hcc a_box (Nat.le_refl _)
        · intro v hvb hvs
          dsimp only
          rw [Env.set_ne _ _ _ _ hvb, hotherU1 v hvs]
          exact hreg v hvb hvs
      | projField dst box idx isRc =>
        by_cases hbx : box = plan.boxVar
        · subst hbx
          simp only [checkSingleBoxRegion, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne, decide_eq_true_eq] at hlife
          rcases hlife with ⟨⟨⟨hph1, hdNe⟩, hidxLt⟩, hlife1⟩
          subst hph1
          rcases hinv with ⟨a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩
          have hdS : dst ∉ plan.slotVars := by
            have := List.all_eq_true.mp hnoSlot dst (by simp [opVars]); simpa using this
          have hslotSome : ∃ s, plan.slotVars[idx]? = some s :=
            ⟨plan.slotVars[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
          rcases hslotSome with ⟨s, hsGet⟩
          have hfsGet : fs[idx]? = some (stU.env s) := by
            rw [hfs, List.getElem?_map, hsGet]; rfl
          have hfvNe : stU.env s ≠ .ptr a_box := by
            have hmem : stU.env s ∈ fs := List.mem_of_getElem? hfsGet
            intro h; exact hiso.2 a_box { rc := 1, fields := fs } hBbox (h ▸ hmem)
          have hmapSet : plan.slotVars.map (stU.env.set dst (stU.env s)) = fs := by
            rw [hfs]
            apply List.map_congr_left
            intro x hx
            exact Env.set_ne _ _ _ _ (fun h => hdS (h ▸ hx))
          simp only [stepOp, hboxEnv, hBbox, Nat.one_ne_zero, ↓reduceIte, hfsGet] at hstepB
          by_cases hisRc : isRc = true
          · subst hisRc
            simp only [↓reduceIte] at hstepB
            cases hdB' : dupVal stB.heap (stU.env s) <;> simp [hdB'] at hstepB
            rename_i hB'
            subst hstepB
            have hcon := dupVal_nonbox_congr stB.heap stU.heap a_box (stU.env s) hfvNe hUbox hother
            rw [hdB'] at hcon
            cases hdU : dupVal stU.heap (stU.env s) with
            | none => simp [hdU] at hcon
            | some hU' =>
              simp only [hdU] at hcon
              rcases hcon with ⟨hBbox', hUbox', hother'⟩
              have hrew : rewriteOp plan (.projField dst plan.boxVar idx true) =
                  [.mov dst s, .rcDupVar dst] := by
                simp [rewriteOp, hsGet]
              have hexU : execOps stU (rewriteOp plan (.projField dst plan.boxVar idx true)) =
                  some { heap := hU', env := stU.env.set dst (stU.env s) } := by
                rw [hrew]; simp [execOps, stepOp, hdU]
              have hiso' := dupVal_preserves_boxIsolated stB.heap hB' a_box plan.boxVar stB.env _ hiso hdB'
              apply advance 1 { heap := hU', env := stU.env.set dst (stU.env s) }
                (Or.inr (Or.inl rfl)) (by simp) hexU hlife1
              refine ⟨a_box, fs, ?_, hBbox'.trans hBbox, hUbox', hother', hmapSet.symm, ?_, ?_⟩
              · simp [Env.set_ne _ _ _ _ (Ne.symm hdNe), hboxEnv]
              · refine ⟨fun v hvb => ?_, hiso'.2⟩
                by_cases hvd : v = dst
                · subst hvd; simp [hfvNe]
                · simp [hvd, hiso'.1 v hvb]
              · intro v hvb hvs
                by_cases hvd : v = dst
                · subst hvd; simp
                · simp [hvd, hreg v hvb hvs]
          · simp only [hisRc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstepB
            subst hstepB
            have hrew : rewriteOp plan (.projField dst plan.boxVar idx isRc) = [.mov dst s] := by
              simp [rewriteOp, hsGet, hisRc]
            have hexU : execOps stU (rewriteOp plan (.projField dst plan.boxVar idx isRc)) =
                some { stU with env := stU.env.set dst (stU.env s) } := by
              rw [hrew]; simp [execOps, stepOp]
            apply advance 1 { stU with env := stU.env.set dst (stU.env s) }
              (Or.inr (Or.inl rfl)) (by simp) hexU hlife1
            refine ⟨a_box, fs, ?_, hBbox, hUbox, hother, hmapSet.symm, ?_, ?_⟩
            · simp [Env.set_ne _ _ _ _ (Ne.symm hdNe), hboxEnv]
            · refine ⟨fun v hvb => ?_, hiso.2⟩
              by_cases hvd : v = dst
              · subst hvd; simp [hfvNe]
              · simp [hvd, hiso.1 v hvb]
            · intro v hvb hvs
              by_cases hvd : v = dst
              · subst hvd; simp
              · simp [hvd, hreg v hvb hvs]
        · simp only [checkSingleBoxRegion, hbx, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hlife
          rcases hlife with ⟨hdNe, hlife1⟩
          rcases hphase with rfl | rfl | rfl
          · rcases step_phase02_preserves plan 0 (.projField dst box idx isRc) stB stU stB1
              (Or.inl rfl) hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
          · rcases step_phase1_other_preserves plan (.projField dst box idx isRc) stB stU stB1
              hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
          · rcases step_phase02_preserves plan 2 (.projField dst box idx isRc) stB stU stB1
              (Or.inr rfl) hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | stealField dst box idx =>
        by_cases hbx : box = plan.boxVar
        · subst hbx
          simp only [checkSingleBoxRegion, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne, decide_eq_true_eq] at hlife
          rcases hlife with ⟨⟨⟨hph1, hdNe⟩, hidxLt⟩, hlife1⟩
          subst hph1
          rcases hinv with ⟨a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩
          have hdS : dst ∉ plan.slotVars := by
            have := List.all_eq_true.mp hnoSlot dst (by simp [opVars]); simpa using this
          have hslotSome : ∃ s, plan.slotVars[idx]? = some s :=
            ⟨plan.slotVars[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
          rcases hslotSome with ⟨s, hsGet⟩
          have hfsGet : fs[idx]? = some (stU.env s) := by
            rw [hfs, List.getElem?_map, hsGet]; rfl
          simp only [stepOp, hboxEnv, hBbox, ↓reduceIte, hfsGet] at hstepB
          cases hdB' : dropVals (stB.heap.freeCell a_box) (fs.eraseIdx idx) <;> simp [hdB'] at hstepB
          rename_i hB'
          subst hstepB
          -- Key identity: `(stB.heap.freeCell a_box).cells = stU.heap.cells`!
          have hfreeEq : (stB.heap.freeCell a_box).cells = stU.heap.cells := by
            funext x
            by_cases hxa : x = a_box
            · subst hxa; simp [freeCell_eq, hUbox]
            · rw [freeCell_ne _ _ _ hxa]; exact hother x hxa
          have hcon := dropVals_cells_congr _ _ (fs.eraseIdx idx) hfreeEq
          rw [hdB'] at hcon
          cases hdU : dropVals stU.heap (fs.eraseIdx idx) with
          | none => simp [hdU] at hcon
          | some hU' =>
            simp only [hdU] at hcon
            have hrew : rewriteOp plan (.stealField dst plan.boxVar idx) =
                .mov dst s :: emitSlotDrops (plan.slotVars.eraseIdx idx) := by
              simp [rewriteOp, hsGet]
            have hmapErase : (plan.slotVars.eraseIdx idx).map (stU.env.set dst (stU.env s)) =
                fs.eraseIdx idx := by
              rw [map_eraseIdx, hfs]
              congr 1
              apply List.map_congr_left
              intro x hx
              exact Env.set_ne _ _ _ _ (fun h => hdS (h ▸ hx))
            have hexU : execOps stU (rewriteOp plan (.stealField dst plan.boxVar idx)) =
                some { heap := hU', env := stU.env.set dst (stU.env s) } := by
              rw [hrew]
              simp only [execOps, stepOp]
              rw [execOps_emitSlotDrops, hmapErase, hdU]
            apply advance 2 { heap := hU', env := stU.env.set dst (stU.env s) }
              (Or.inr (Or.inr rfl)) (by simp) hexU hlife1
            refine ⟨hcon, fun v hvb hvs => ?_⟩
            by_cases hvd : v = dst
            · subst hvd; simp
            · simp [hvd, hreg v hvb hvs]
        · simp only [checkSingleBoxRegion, hbx, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hlife
          rcases hlife with ⟨hdNe, hlife1⟩
          rcases hphase with rfl | rfl | rfl
          · rcases step_phase02_preserves plan 0 (.stealField dst box idx) stB stU stB1
              (Or.inl rfl) hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 0 stU1 (Or.inl rfl) (by simp [hbx]) hexU hlife1 hinv1
          · rcases step_phase1_other_preserves plan (.stealField dst box idx) stB stU stB1
              hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp [hbx]) hexU hlife1 hinv1
          · rcases step_phase02_preserves plan 2 (.stealField dst box idx) stB stU stB1
              (Or.inr rfl) hinv hnoSlot ⟨hdNe, hbx⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp [hbx]) hexU hlife1 hinv1
      | updateField box idx valVar =>
        by_cases hbx : box = plan.boxVar
        · subst hbx
          simp only [checkSingleBoxRegion, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne, decide_eq_true_eq] at hlife
          rcases hlife with ⟨⟨⟨hph1, hvalNe⟩, hidxLt⟩, hlife1⟩
          subst hph1
          rcases hinv with ⟨a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩
          have hvalS : valVar ∉ plan.slotVars := by
            have := List.all_eq_true.mp hnoSlot valVar (by simp [opVars]); simpa using this
          have heqVal : stB.env valVar = stU.env valVar := hreg valVar hvalNe hvalS
          have hslotSome : ∃ s, plan.slotVars[idx]? = some s :=
            ⟨plan.slotVars[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
          rcases hslotSome with ⟨s, hsGet⟩
          have hsMem : s ∈ plan.slotVars := List.mem_of_getElem? hsGet
          have hfsGet : fs[idx]? = some (stU.env s) := by
            rw [hfs, List.getElem?_map, hsGet]; rfl
          have holdNe : stU.env s ≠ .ptr a_box := fun h =>
            hiso.2 a_box { rc := 1, fields := fs } hBbox (h ▸ List.mem_of_getElem? hfsGet)
          simp only [stepOp, hboxEnv, hBbox, ↓reduceIte, hfsGet] at hstepB
          let newFs := fs.set idx (stB.env valVar)
          let hBUpd := stB.heap.setCell a_box (some { rc := 1, fields := newFs })
          cases hdB' : dropVal hBUpd (stU.env s) <;> simp [hBUpd, newFs, hdB'] at hstepB
          rename_i hB'
          subst hstepB
          have hotherUpd : ∀ a, a ≠ a_box → hBUpd.cells a = stU.heap.cells a := by
            intro a ha; rw [setCell_ne _ _ _ _ ha]; exact hother a ha
          have hcon := dropVal_nonbox_congr hBUpd stU.heap a_box (stU.env s) holdNe hUbox hotherUpd
          rw [hdB'] at hcon
          cases hdU : dropVal stU.heap (stU.env s) with
          | none => simp [hdU] at hcon
          | some hU' =>
            simp only [hdU] at hcon
            rcases hcon with ⟨hBbox', hUbox', hother'⟩
            have hrew : rewriteOp plan (.updateField plan.boxVar idx valVar) =
                [.rcDropVar s, .mov s valVar] := by
              simp [rewriteOp, hsGet]
            have hexU : execOps stU (rewriteOp plan (.updateField plan.boxVar idx valVar)) =
                some { heap := hU', env := stU.env.set s (stU.env valVar) } := by
              rw [hrew]; simp [execOps, stepOp, hdU]
            have hisoUpd : BoxIsolated a_box plan.boxVar hBUpd stB.env := by
              refine ⟨hiso.1, fun c o hcc => ?_⟩
              by_cases hca' : c = a_box
              · subst hca'; simp only [hBUpd, setCell_eq, Option.some.injEq] at hcc; subst hcc
                exact not_mem_set fs idx (stB.env valVar) (.ptr c)
                  (hiso.2 c { rc := 1, fields := fs } hBbox) (Ne.symm (hiso.1 valVar hvalNe))
              · rw [setCell_ne _ _ _ _ hca'] at hcc; exact hiso.2 c o hcc
            have hiso' := dropVal_preserves_boxIsolated hBUpd hB' a_box plan.boxVar stB.env _ hisoUpd hdB'
            apply advance 1 { heap := hU', env := stU.env.set s (stU.env valVar) }
              (Or.inr (Or.inl rfl)) (by simp) hexU hlife1
            refine ⟨a_box, newFs, hboxEnv, ?_, hUbox', hother', ?_, hiso', ?_⟩
            · rw [hBbox']; simp [hBUpd]
            · rw [map_set_at_slot plan.slotVars stU.env idx s (stU.env valVar) hdist hsGet,
                  ← hfs, ← heqVal]
            · intro v hvb hvs
              have hvs' : v ≠ s := fun h => hvs (h ▸ hsMem)
              dsimp only
              rw [Env.set_ne _ _ _ _ hvs']
              exact hreg v hvb hvs
        · simp only [checkSingleBoxRegion, hbx, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hlife
          rcases hlife with ⟨hvalNe, hlife1⟩
          rcases hphase with rfl | rfl | rfl
          · rcases step_phase02_preserves plan 0 (.updateField box idx valVar) stB stU stB1
              (Or.inl rfl) hinv hnoSlot ⟨hbx, hvalNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
          · rcases step_phase1_other_preserves plan (.updateField box idx valVar) stB stU stB1
              hinv hnoSlot ⟨hbx, hvalNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
          · rcases step_phase02_preserves plan 2 (.updateField box idx valVar) stB stU stB1
              (Or.inr rfl) hinv hnoSlot ⟨hbx, hvalNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | dropBox box =>
        by_cases hbx : box = plan.boxVar
        · subst hbx
          simp only [checkSingleBoxRegion, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hlife
          rcases hlife with ⟨hph1, hlife1⟩
          subst hph1
          rcases hinv with ⟨a_box, fs, hboxEnv, hBbox, hUbox, hother, hfs, hiso, hreg⟩
          simp only [stepOp, hboxEnv, Heap.rcDropBox, hBbox, Nat.one_ne_zero, ↓reduceIte] at hstepB
          cases hdB' : dropVals (stB.heap.freeCell a_box) fs <;> simp [hdB'] at hstepB
          rename_i hB'
          subst hstepB
          have hfreeEq : (stB.heap.freeCell a_box).cells = stU.heap.cells := by
            funext x
            by_cases hxa : x = a_box
            · subst hxa; simp [freeCell_eq, hUbox]
            · rw [freeCell_ne _ _ _ hxa]; exact hother x hxa
          have hcon := dropVals_cells_congr _ _ fs hfreeEq
          rw [hdB'] at hcon
          cases hdU : dropVals stU.heap fs with
          | none => simp [hdU] at hcon
          | some hU' =>
            simp only [hdU] at hcon
            have hrew : rewriteOp plan (.dropBox plan.boxVar) = emitSlotDrops plan.slotVars := by
              simp [rewriteOp]
            have hexU : execOps stU (rewriteOp plan (.dropBox plan.boxVar)) =
                some { stU with heap := hU' } := by
              rw [hrew, execOps_emitSlotDrops, ← hfs, hdU]
            apply advance 2 { stU with heap := hU' } (Or.inr (Or.inr rfl)) (by simp) hexU hlife1
            exact ⟨hcon, hreg⟩
        · simp only [checkSingleBoxRegion, hbx, ↓reduceIte] at hlife
          rcases hphase with rfl | rfl | rfl
          · rcases step_phase02_preserves plan 0 (.dropBox box) stB stU stB1
              (Or.inl rfl) hinv hnoSlot hbx hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 0 stU1 (Or.inl rfl) (by simp [hbx]) hexU hlife hinv1
          · rcases step_phase1_other_preserves plan (.dropBox box) stB stU stB1
              hinv hnoSlot hbx hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp [hbx]) hexU hlife hinv1
          · rcases step_phase02_preserves plan 2 (.dropBox box) stB stU stB1
              (Or.inr rfl) hinv hnoSlot hbx hstepB with ⟨stU1, hexU, hinv1⟩
            exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp [hbx]) hexU hlife hinv1
      | constScalar dst n =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨hdNe, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.constScalar dst n) stB stU stB1
            (Or.inl rfl) hinv hnoSlot hdNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.constScalar dst n) stB stU stB1
            hinv hnoSlot hdNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.constScalar dst n) stB stU stB1
            (Or.inr rfl) hinv hnoSlot hdNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | mov dst src =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨⟨hdNe, hsNe⟩, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.mov dst src) stB stU stB1
            (Or.inl rfl) hinv hnoSlot ⟨hdNe, hsNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.mov dst src) stB stU stB1
            hinv hnoSlot ⟨hdNe, hsNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.mov dst src) stB stU stB1
            (Or.inr rfl) hinv hnoSlot ⟨hdNe, hsNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | scalarAdd dst a b =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨⟨⟨hdNe, haNe⟩, hbNe⟩, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.scalarAdd dst a b) stB stU stB1
            (Or.inl rfl) hinv hnoSlot ⟨hdNe, haNe, hbNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.scalarAdd dst a b) stB stU stB1
            hinv hnoSlot ⟨hdNe, haNe, hbNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.scalarAdd dst a b) stB stU stB1
            (Or.inr rfl) hinv hnoSlot ⟨hdNe, haNe, hbNe⟩ hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | rcDupVar v =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨hvNe, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.rcDupVar v) stB stU stB1
            (Or.inl rfl) hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.rcDupVar v) stB stU stB1
            hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.rcDupVar v) stB stU stB1
            (Or.inr rfl) hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | rcDropVar v =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨hvNe, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.rcDropVar v) stB stU stB1
            (Or.inl rfl) hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.rcDropVar v) stB stU stB1
            hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.rcDropVar v) stB stU stB1
            (Or.inr rfl) hinv hnoSlot hvNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1
      | escapeCall arg =>
        simp only [checkSingleBoxRegion, Bool.and_eq_true, bne_iff_ne] at hlife
        rcases hlife with ⟨haNe, hlife1⟩
        rcases hphase with rfl | rfl | rfl
        · rcases step_phase02_preserves plan 0 (.escapeCall arg) stB stU stB1
            (Or.inl rfl) hinv hnoSlot haNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 0 stU1 (Or.inl rfl) (by simp) hexU hlife1 hinv1
        · rcases step_phase1_other_preserves plan (.escapeCall arg) stB stU stB1
            hinv hnoSlot haNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 1 stU1 (Or.inr (Or.inl rfl)) (by simp) hexU hlife1 hinv1
        · rcases step_phase02_preserves plan 2 (.escapeCall arg) stB stU stB1
            (Or.inr rfl) hinv hnoSlot haNe hstepB with ⟨stU1, hexU, hinv1⟩
          exact advance 2 stU1 (Or.inr (Or.inr rfl)) (by simp) hexU hlife1 hinv1

/-- **End-to-End Function Unboxing Bisimulation (`sroa_unbox_func_sound`)**:
    For ANY function `fn`, ANY `plan`, and ANY well-formed initial state `st0`,
    running `(sroaUnboxFunc fn plan).ops` from `st0` produces a state `stU'` satisfying
    `SroaInv` at `endPhase plan.boxVar 0 fn.ops`. In particular:
    - If `sroaRegionEligible fn plan = false`, `sroaUnboxFunc fn plan = fn` (exact identity).
    - If `sroaRegionEligible fn plan = true` and the box is consumed (`endPhase = 2`),
      then `stB'.heap.cells = stU'.heap.cells` everywhere (exact RC & zero-leak parity!)
      and `stB'.env v = stU'.env v` for every observable variable `v ≠ boxVar, v ∉ slotVars`. -/
theorem sroa_unbox_func_sound (fn : SroaFunc) (plan : SroaUnboxPlan)
    (st0 stB' : ExecState)
    (hwf : st0.heap.WellFormed)
    (hewf : EnvWellFormed st0.heap st0.env)
    (hexecB : execOps st0 fn.ops = some stB') :
    ∃ stU', execOps st0 (sroaUnboxFunc fn plan).ops = some stU' ∧
      (sroaRegionEligible fn plan = false → stU' = stB') ∧
      (sroaRegionEligible fn plan = true →
        SroaInv plan (endPhase plan.boxVar 0 fn.ops) stB' stU') := by
  by_cases helig : sroaRegionEligible fn plan = true
  · have helig' := helig
    simp only [sroaUnboxFunc, helig, ↓reduceIte]
    simp only [sroaRegionEligible, slotsFresh, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at helig'
    rcases helig' with ⟨⟨_, ⟨⟨hdist, hboxNotSlot⟩, hfv⟩⟩, hlife⟩
    have hinv0 : SroaInv plan 0 st0 st0 := ⟨rfl, hwf, hewf, fun _ _ _ => rfl⟩
    rcases sroa_unbox_ops_bisim plan fn.ops 0 st0 st0 stB' (Or.inl rfl)
        hdist hboxNotSlot hfv hlife hinv0 hexecB with ⟨stU', hexU, hinv'⟩
    exact ⟨stU', hexU, fun h => by contradiction, fun _ => hinv'⟩
  · have hfalse : sroaRegionEligible fn plan = false := by
      cases h : sroaRegionEligible fn plan <;> simp [h] at helig ⊢
    simp only [sroaUnboxFunc, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact ⟨stB', hexecB, fun _ => rfl, fun h => False.elim h⟩

/-- **Exact Post-Consumption Zero-Leak & Total Heap Equality Corollary**:
    Whenever an eligible SROA-unboxed function consumes its aggregate box (`endPhase = 2`),
    the boxed and unboxed final heaps have identical cells everywhere, and
    `stB'.heap.ZeroLeak ↔ stU'.heap.ZeroLeak`. -/
theorem sroa_unbox_zero_leak_equiv (fn : SroaFunc) (plan : SroaUnboxPlan)
    (st0 stB' : ExecState)
    (hwf : st0.heap.WellFormed)
    (hewf : EnvWellFormed st0.heap st0.env)
    (helig : sroaRegionEligible fn plan = true)
    (hcons : endPhase plan.boxVar 0 fn.ops = 2)
    (hexecB : execOps st0 fn.ops = some stB') :
    ∃ stU', execOps st0 (sroaUnboxFunc fn plan).ops = some stU' ∧
      stB'.heap.cells = stU'.heap.cells ∧
      (stB'.heap.ZeroLeak ↔ stU'.heap.ZeroLeak) ∧
      (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB'.env v = stU'.env v) := by
  rcases sroa_unbox_func_sound fn plan st0 stB' hwf hewf hexecB with ⟨stU', hexU, _, hinv⟩
  have h2 := hinv helig
  rw [hcons] at h2
  rcases h2 with ⟨hcells, hreg⟩
  refine ⟨stU', hexU, hcells, ?_, hreg⟩
  constructor
  · intro hz a; rw [← hcells]; exact hz a
  · intro hz a; rw [hcells]; exact hz a

-- ============================================================================
-- Section 8: Constructive Negative-Control Counterexample / Refutation Theorems
-- ============================================================================

/-- **Negative Control 1 (`neg_ctrl_1_aliased_box_steal_unsound`)**:
    Relaxing uniqueness (`rc = 2`, aliased box): attempting FIP `stealField` on an
    aliased box (`rc = 2`) traps (`none`), and a broken optimizer that forces a box
    free + field drop on an aliased box destroys the live alias (`cells 0 = none`)
    while the true Perceus `rcDropBox` keeps `cells 0 = some { rc := 1, ... }`. -/
theorem neg_ctrl_1_aliased_box_steal_unsound :
    let h0 : Heap :=
      { cells := fun a =>
          if a = 0 then some { rc := 2, fields := [.scalar 42] } else none
        nextAddr := 1 }
    let env0 : Env := fun v => if v = 1 then .ptr 0 else .unit
    let st0 : ExecState := { heap := h0, env := env0 }
    -- (a) Strict FIP steal traps on `rc = 2`
    stepOp st0 (.stealField 2 1 0) = none ∧
    -- (b) True Perceus `dropBox` decrements `rc` from 2 to 1 (keeps box alive for alias)
    (∃ h1, h0.rcDropBox 0 = some h1 ∧ h1.cells 0 = some { rc := 1, fields := [.scalar 42] }) ∧
    -- (c) Forcing an unboxed/unique free would prematurely set `cells 0 = none`
    (h0.freeCell 0).cells 0 = none := by
  intro h0 env0 st0
  exact ⟨rfl, ⟨h0.setCell 0 (some { rc := 1, fields := [.scalar 42] }), rfl, rfl⟩, rfl⟩

/-- **Negative Control 2 (`neg_ctrl_2_missing_rc_dup_on_proj_uaf`)**:
    Projecting an RC-managed child pointer (`.ptr 0`, `rc = 1`) from a box with
    `isRc = false` (omitting `rcDup`) and then dropping the box frees address `0`,
    causing a subsequent `rcDropVar` on the projected variable to trap (`none` = UAF),
    whereas projecting with `isRc = true` succeeds with exact zero-leak! -/
theorem neg_ctrl_2_missing_rc_dup_on_proj_uaf :
    let h0 : Heap :=
      { cells := fun a =>
          if a = 0 then some { rc := 1, fields := [] }
          else if a = 1 then some { rc := 1, fields := [.ptr 0] }
          else none
        nextAddr := 2 }
    let env0 : Env := fun v => if v = 10 then .ptr 1 else .unit
    let st0 : ExecState := { heap := h0, env := env0 }
    -- Broken projection (`isRc = false`): `projField; dropBox; rcDropVar` traps (UAF!)
    execOps st0 [.projField 11 10 0 false, .dropBox 10, .rcDropVar 11] = none ∧
    -- Correct projection (`isRc = true`): succeeds with exact zero-leak!
    ∃ stEnd, execOps st0 [.projField 11 10 0 true, .dropBox 10, .rcDropVar 11] = some stEnd ∧
      stEnd.heap.ZeroLeak := by
  intro h0 env0 st0
  refine ⟨rfl, ⟨_, rfl, ?_⟩⟩
  intro a
  by_cases ha0 : a = 0
  · subst ha0; rfl
  · by_cases ha1 : a = 1
    · subst ha1; rfl
    · change (if a = 0 then none else if a = 0 then _ else if a = 1 then none else if a = 0 then _ else h0.cells a) = none
      simp [ha0, ha1, h0]

/-- **Negative Control 3 (`neg_ctrl_3_missing_deferred_drop_causes_leak`)**:
    Eliminating `allocBox` + `dropBox` on an RC-bearing aggregate without emitting
    the deferred `rcDropVar` for the scalarized slot leaks child `0` (`rc = 1 ≠ 0`),
    whereas `sroaUnboxFunc` emits the deferred `rcDropVar` and achieves exact zero-leak! -/
theorem neg_ctrl_3_missing_deferred_drop_causes_leak :
    let h0 : Heap :=
      { cells := fun a => if a = 0 then some { rc := 1, fields := [] } else none
        nextAddr := 1 }
    let env0 : Env := fun v => if v = 1 then .ptr 0 else .unit
    let st0 : ExecState := { heap := h0, env := env0 }
    let plan : SroaUnboxPlan := { boxVar := 2, slotVars := [100] }
    let fn : SroaFunc := { isCryptoSafe := false, ops := [.allocBox 2 [1], .dropBox 2] }
    -- Broken unbox (omits deferred `rcDropVar 100`): leaks child 0 (`rc = 1`)!
    (∃ stLeak, execOps st0 [.mov 100 1] = some stLeak ∧
      stLeak.heap.cells 0 = some { rc := 1, fields := [] }) ∧
    -- Verified `sroaUnboxFunc`: emits `[.mov 100 1, .rcDropVar 100]` and achieves zero-leak!
    (∃ stClean, execOps st0 (sroaUnboxFunc fn plan).ops = some stClean ∧
      stClean.heap.ZeroLeak) := by
  intro h0 env0 st0 plan fn
  refine ⟨⟨_, rfl, rfl⟩, ?_⟩
  have hrew : (sroaUnboxFunc fn plan).ops = [.mov 100 1, .rcDropVar 100] := by decide
  rw [hrew]
  refine ⟨_, rfl, ?_⟩
  intro a
  by_cases ha0 : a = 0
  · subst ha0; rfl
  · change (if a = 0 then none else h0.cells a) = none
    simp [ha0, h0]

/-- **Negative Control 4 (`neg_ctrl_4_steal_missing_sibling_drop_leaks`)**:
    In a 2-field aggregate `[.ptr 0, .ptr 1]`, stealing field 0 without dropping sibling
    field 1 leaks child `1` (`rc = 1`), whereas verified FIP `stealField` (and its
    SROA-unboxed lowering `[.mov dst s0, .rcDropVar s1]`) drops sibling `1` to `none`
    while transferring ownership of `0` with zero `rcDup`. -/
theorem neg_ctrl_4_steal_missing_sibling_drop_leaks :
    let h0 : Heap :=
      { cells := fun a =>
          if a = 0 then some { rc := 1, fields := [] }
          else if a = 1 then some { rc := 1, fields := [] }
          else none
        nextAddr := 2 }
    let env0 : Env := fun v => if v = 1 then .ptr 0 else if v = 2 then .ptr 1 else .unit
    let st0 : ExecState := { heap := h0, env := env0 }
    let plan : SroaUnboxPlan := { boxVar := 3, slotVars := [100, 101] }
    let fn : SroaFunc :=
      { isCryptoSafe := false
        ops := [.allocBox 3 [1, 2], .stealField 4 3 0, .rcDropVar 4] }
    -- Broken unbox (omits sibling drop `.rcDropVar 101`): leaks child 1 (`rc = 1`)!
    (∃ stLeak, execOps st0 [.mov 100 1, .mov 101 2, .mov 4 100, .rcDropVar 4] = some stLeak ∧
      stLeak.heap.cells 1 = some { rc := 1, fields := [] }) ∧
    -- Verified `sroaUnboxFunc`: drops sibling 101 AND stolen 4 → exact zero-leak!
    (∃ stClean, execOps st0 (sroaUnboxFunc fn plan).ops = some stClean ∧
      stClean.heap.ZeroLeak) := by
  intro h0 env0 st0 plan fn
  constructor
  · exact ⟨_, rfl, rfl⟩
  · have hrew : (sroaUnboxFunc fn plan).ops =
        [.mov 100 1, .mov 101 2, .mov 4 100, .rcDropVar 101, .rcDropVar 4] := by decide
    rw [hrew]
    refine ⟨_, rfl, ?_⟩
    intro a
    by_cases ha0 : a = 0
    · subst ha0; rfl
    · by_cases ha1 : a = 1
      · subst ha1; rfl
      · change (if a = 0 then none else if a = 1 then none else h0.cells a) = none
        simp [ha0, ha1, h0]

/-- **Negative Control 5 (`neg_ctrl_5_cryptosafe_fail_closed_blocks_unboxing`)**:
    On a `@cryptosafe` function, `sroaUnboxFunc` is strictly the syntactic identity,
    whereas the identical non-`@cryptosafe` function is unboxed. -/
theorem neg_ctrl_5_cryptosafe_fail_closed_blocks_unboxing :
    let plan : SroaUnboxPlan := { boxVar := 2, slotVars := [100] }
    let ops : List SroaOp := [.allocBox 2 [1], .projField 3 2 0 false, .dropBox 2]
    let fnCrypto : SroaFunc := { isCryptoSafe := true, ops := ops }
    let fnPlain : SroaFunc := { isCryptoSafe := false, ops := ops }
    sroaUnboxFunc fnCrypto plan = fnCrypto ∧
    sroaUnboxFunc fnPlain plan ≠ fnPlain := by
  constructor
  · exact sroa_cryptosafe_identity _ _ rfl
  · decide

/-- **Negative Control 6 (`neg_ctrl_6_escaping_box_rejected_fail_closed`)**:
    If `boxVar` escapes via `escapeCall boxVar`, the eligibility gate returns `false`
    and `sroaUnboxFunc` refuses to unbox (syntactic identity). -/
theorem neg_ctrl_6_escaping_box_rejected_fail_closed :
    let plan : SroaUnboxPlan := { boxVar := 2, slotVars := [100] }
    let fnEscape : SroaFunc :=
      { isCryptoSafe := false
        ops := [.allocBox 2 [1], .escapeCall 2, .dropBox 2] }
    sroaRegionEligible fnEscape plan = false ∧
    sroaUnboxFunc fnEscape plan = fnEscape := by
  constructor
  · decide
  · exact sroa_ineligible_identity _ _ (by decide)

-- ============================================================================
-- Section 9: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem (`sroa_scalar_agg_unbox_rc_master_sound`)**:
    Combines all six pillars of SROA/FIP aggregate scalar unboxing and exact Perceus
    reference-count balance conservation:
    1. Exact RC cancellation identity (`rcDup_rcDropLeaf_cancel`).
    2. FIP field-stealing algebraic equivalence (`dupVal_dropVals_eraseIdx`).
    3. Exact Perceus RC balance conservation (`RcBalanced`) across `allocBox`,
       scalar `projField`, RC `projField`, `dropLeafVar`, and unique-box unboxing.
    4. Full multi-step SROA unboxing bisimulation (`sroa_unbox_func_sound`) and
       post-consumption total heap equality / zero-leak equivalence (`sroa_unbox_zero_leak_equiv`).
    5. Fail-closed `@cryptosafe` and eligibility-rejection syntactic identity.
    6. Constructive negative-control refutations proving necessity of uniqueness,
       projection `rcDup`, deferred drops, sibling drops, `@cryptosafe`, and escape checks. -/
theorem sroa_scalar_agg_unbox_rc_master_sound :
    -- (1) Exact Perceus RC dup/drop cancellation
    (∀ (h h1 : Heap) (a : Addr), h.rcDup a = some h1 → h1.rcDropLeaf a = some h) ∧
    -- (2) FIP field-stealing algebraic equivalence (zero-rcDup steal = dup + full drop)
    (∀ fs idx v h h1 h2, fs[idx]? = some v →
      (∀ a, v = .ptr a → ∃ obj, h.cells a = some obj ∧ countPtr a fs ≤ obj.rc) →
      dupVal h v = some h1 → dropVals h1 fs = some h2 →
      dropVals h (fs.eraseIdx idx) = some h2) ∧
    -- (3) Exact Perceus RC balance conservation across alloc, scalar/RC proj, and unique unbox
    (∀ h rest fieldVars env dst, dst ∉ rest →
      RcBalanced h (fieldVars ++ rest) env →
      RcBalanced (h.alloc (fieldVars.map env)).1 (dst :: rest)
        (env.set dst (.ptr (h.alloc (fieldVars.map env)).2))) ∧
    (∀ h live env dst v, v.isHeapPtr = false → dst ∉ live →
      RcBalanced h live env → RcBalanced h (dst :: live) (env.set dst v)) ∧
    (∀ h h' live env dst c, dst ∉ live → h.rcDup c = some h' →
      RcBalanced h live env → RcBalanced h' (dst :: live) (env.set dst (.ptr c))) ∧
    (∀ h b rest slotVars env envU a_box obj,
      env b = .ptr a_box → h.cells a_box = some obj → obj.rc = 1 →
      slotVars.map envU = obj.fields → (∀ x, x ∈ rest → envU x = env x) →
      RcBalanced h (b :: rest) env →
      RcBalanced (h.freeCell a_box) (slotVars ++ rest) envU) ∧
    -- (4) Full multi-step SROA unboxing bisimulation & exact post-consumption zero-leak parity
    (∀ fn plan st0 stB', st0.heap.WellFormed → EnvWellFormed st0.heap st0.env →
      sroaRegionEligible fn plan = true → endPhase plan.boxVar 0 fn.ops = 2 →
      execOps st0 fn.ops = some stB' →
      ∃ stU', execOps st0 (sroaUnboxFunc fn plan).ops = some stU' ∧
        stB'.heap.cells = stU'.heap.cells ∧
        (stB'.heap.ZeroLeak ↔ stU'.heap.ZeroLeak) ∧
        (∀ v, v ≠ plan.boxVar → v ∉ plan.slotVars → stB'.env v = stU'.env v)) ∧
    -- (5) Fail-closed `@cryptosafe` & eligibility identity
    (∀ fn plan, fn.isCryptoSafe = true → sroaUnboxFunc fn plan = fn) ∧
    (∀ fn plan, sroaRegionEligible fn plan = false → sroaUnboxFunc fn plan = fn) := by
  exact ⟨ rcDup_rcDropLeaf_cancel
        , dupVal_dropVals_eraseIdx
        , rcBalanced_allocBox
        , rcBalanced_projField_scalar
        , rcBalanced_projField_rc
        , rcBalanced_freeUniqueBox_unbox_step
        , sroa_unbox_zero_leak_equiv
        , sroa_cryptosafe_identity
        , sroa_ineligible_identity ⟩

#print axioms sroa_scalar_agg_unbox_rc_master_sound

end ZedVerify.SroaScalarAggUnboxSound
